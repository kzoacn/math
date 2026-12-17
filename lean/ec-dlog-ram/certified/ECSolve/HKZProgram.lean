import ECSolve.HKZPath
import ECSolve.IntegralPack
import ECSolve.DetBasic

/-!
# Dense matrix operations for the uniform reduction program

All dimensions here vary with the input family. A rational matrix is a
list of rows of reduced fractions. The polynomial state bounds below
use only its encoded binary width and the rank.
-/

namespace ECSolve.HKZ

open Matrix ECSolve.TraceCRT.BinaryPT
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid)
open ECSolve.Integral (matrixWidth vectorWidth)
open ECSolve.Integral.Program

variable {n d p h : ℕ}

def qWidth (n b : ℕ) := matrixWidth n n ((b+5)+(b+2)+1)
def zWidth (n b : ℕ) := matrixWidth n n (b+5)

theorem qWidth_mono {n' h' : ℕ} (hn : n ≤ n') (he : h ≤ h') :
    qWidth n h ≤ qWidth n' h' := by
  unfold qWidth matrixWidth vectorWidth
  gcongr

theorem zWidth_mono {n' h' : ℕ} (hn : n ≤ n') (he : h ≤ h') :
    zWidth n h ≤ zWidth n' h' := by
  unfold zWidth matrixWidth vectorWidth
  gcongr

theorem inverseBits_mono {n' d' p' h' : ℕ} (hn : n ≤ n') (hd : d ≤ d')
    (hp : p ≤ p') (hh : h ≤ h') : inverseBits n d p h ≤ inverseBits n' d' p' h' := by
  unfold inverseBits
  gcongr

theorem IntegerBits.width {M : ZMat n} (hb : IntegerBits M h) :
    (encode M).width ≤ zWidth n h :=
  ECSolve.Integral.fin_matrix_width M fun i j => ECSolve.Integral.width_int_of_bound (hb i j)

theorem Height.width {G : QMat n} (hs : Height G d p h) :
    (encode G).width ≤ qWidth n (p+d+h) :=
  ECSolve.Integral.fin_matrix_width G fun i j =>
    ECSolve.Integral.width_rat_of_bound (hs.entries i j).1 (hs.entries i j).2

theorem height_of_width {G : QMat n} (hg : Valid G) :
    Height G ((encode G).width*n*n) 0 (encode G).width := by
  apply height_of_entries hg
  intro i j
  have h := (ECSolve.Integral.RatBound.of_width (G i j)).mono
    (ECSolve.Integral.fin_matrix_entry_width G i j)
  refine ⟨?_, h.den⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast h.num

namespace Program

open DLog.GramMatrix (change)

variable {I : Type} {X : I → Tree} {r s a b c d : I → ℕ}
    {G H : ∀ i, QMat (r i)} {M N : ∀ i, ZMat (r i)}

theorem growth_mono (hr : Small X (fun i => (r i+2)^(r i+1))) (hs : ∀ i, s i ≤ r i) :
    Small X (fun i => (s i+2)^(s i+1)) := by
  apply hr.mono
  intro i
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right (hs i) 2) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_right (hs i) 1))

theorem qWidth_small (hr : Small X r) (hb : Small X b) :
    Small X (fun i => qWidth (r i) (b i)) :=
  matrixWidth_small hr hr ((hb.add (Small.const X 5)).add (hb.add (Small.const X 2))).succ

theorem zWidth_small (hr : Small X r) (hb : Small X b) :
    Small X (fun i => zWidth (r i) (b i)) :=
  matrixWidth_small hr hr (hb.add (Small.const X 5))

theorem inverseBits_small (hr : Small X r) (ha : Small X a) (hb : Small X b)
    (hc : Small X c) : Small X (fun i => inverseBits (r i) (a i) (b i) (c i)) :=
  (hb.add (ha.mul hr)).add ((hr.mul hr).add (hc.mul hr))

theorem stepBits_small (hr : Small X r) : Small X (fun i => stepBits (r i)) :=
  ((Small.const X 2).mul hr).add ((((Small.const X 4).mul hr).add (Small.const X 4)).mul
    (hr.add (Small.const X 2)))

theorem pathDiag_small (hr : Small X r) (hh : Small X b) :
    Small X (fun i => pathDiag (r i) (b i)) :=
  hh.add (hr.mul (stepBits_small hr))

theorem pathScale_small (hr : Small X r) (hd : Small X d) (hp : Small X a) (hh : Small X b) :
    Small X (fun i => pathScale (r i) (d i) (a i) (b i)) :=
  hp.add (hr.mul (hd.add (pathDiag_small hr hh)))

theorem zero (X : I → Tree) (r : I → ℕ) : P X (fun i => (0 : Fin (r i+1))) :=
  P.const X (0:ℕ)

theorem one (X : I → Tree) (r : I → ℕ) : P X (fun i => (1 : Fin (r i+2))) :=
  P.const X (1:ℕ)

theorem fsucc {j : ∀ i, Fin (r i)} (hj : P X j) : P X (fun i => (j i).succ) :=
  hj.finVal.succ

theorem eye (hr : P X r) (hs : Small X r) : P X (fun i => (1 : ZMat (r i))) := by
  apply fin_matrix hr hs hr hs
  intro J Y σ _ i j hi hj
  exact ((hi.eq hj).ite (P.const Y (1:ℤ)) (P.const Y (0:ℤ))).congr fun t =>
    (Matrix.one_apply (i := i t) (j := j t)).symm

theorem imul (hr : P X r) (hs : Small X r) (hM : P X M) (hN : P X N) :
    P X (fun i => M i * N i) :=
  fin_matrix hr hs hr hs (ECSolve.Det.imul (M := M) (N := N) hr hs
    (fin_matrix_entries hM) (fin_matrix_entries hN))

theorem qmul (hr : P X r) (hs : Small X r) (hG : P X G) (hH : P X H) :
    P X (fun i => G i * H i) :=
  fin_matrix hr hs hr hs (ECSolve.Det.qmul (M := G) (N := H) hr hs
    (fin_matrix_entries hG) (fin_matrix_entries hH))

theorem rebase (hr : P X r) (hs : Small X r) (hG : P X G) (hM : P X M) :
    P X (fun i => change (G i) (M i)) := by
  let A := fun i => (M i).map (Int.castRingHom ℚ)
  have ha : P X A := by
    apply fin_matrix hr hs hr hs
    intro J Y σ hσ u v hu hv
    exact (fin_matrix_entries hM hσ hu hv).qint
  have ht : P X (fun i => (A i)ᵀ) := by
    apply fin_matrix hr hs hr hs
    intro J Y σ hσ u v hu hv
    exact fin_matrix_entries ha hσ hv hu
  apply (qmul hr hs (qmul hr hs ht hG) ha).congr
  intro i
  simp only [change, DLog.FastMatrix.tabulate_eq]
  rfl

theorem project (hr : P X r) (hs : Small X r) {G : ∀ i, QMat (r i+1)} (hg : P X G) :
    P X (fun i => DLog.Kannan.project (G i)) := by
  apply fin_matrix hr hs hr hs
  intro J Y σ hσ u v hu hv
  have hf : PF₂ X (fun i a b => G i a b) := fin_matrix_entries hg
  have hz := zero Y (fun j => r (σ j))
  have ht := (hf hσ (fsucc hu) (fsucc hv)).qsub
    (((hf hσ (fsucc hu) hz).qmul (hf hσ hz (fsucc hv))).qdiv (hf hσ hz hz))
  apply ht.congr
  intro j
  simp only [DLog.Kannan.project, DLog.FastMatrix.tabulate_eq, Matrix.of_apply]

theorem leading (hs : P X s) (ht : Small X s) (hg : P X G) (hle : ∀ i, s i ≤ r i) :
    P X (fun i => (G i).submatrix (Fin.castLE (hle i)) (Fin.castLE (hle i))) := by
  apply fin_matrix hs ht hs ht
  intro J Y σ hσ u v hu hv
  apply fin_matrix_entries hg hσ
  · exact hu
  · exact hv

end Program
end ECSolve.HKZ
