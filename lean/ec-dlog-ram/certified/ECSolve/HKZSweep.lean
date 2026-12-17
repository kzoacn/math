import ECSolve.HKZPass

/-!
# Computing the full size-reduction pass in polynomial bit time

The binary loop starts with the empty suffix and reconstructs a pass
by adjoining one coordinate on the left. A step recomputes its Gram
block using the projection loop. The integer matrix of every partial
pass has a polynomial bit bound independent of earlier corrections.
-/

namespace ECSolve.HKZ

open Matrix ECSolve.TraceCRT.BinaryPT
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
open DLog.RationalLLL (sweep readTable sizeReduce)

variable {n d p h : ℕ}

theorem Diag.size_reduce {G : QMat n} (hh : Diag G h) (hg : Valid G) :
    Diag (change G (sizeReduce G)) (n+h) := by
  obtain ⟨R, hr, he⟩ := gram_triangular hg
  exact (orthDiag_input hh he).shear hr he

theorem pass_matrix {G : QMat n} (hs : Height G d p h) (δ : ℚ) :
    IntegerBits (passData δ G).1 (n+h+inverseBits n d p h+1) := by
  change IntegerBits (readTable (sweep δ G).cols) _
  rw [sweep_cols_eq]
  exact hs.basis (hs.diag.size_reduce hs.valid)

def passWidth (n d p h : ℕ) :=
  zWidth n (n+h+inverseBits n d p h+1) + ((n+1)+(n+1)+1+2) + 1

private theorem pair_width (v : Option (Fin n × Fin n)) :
    (encode v).width ≤ (n+1)+(n+1)+1+2 := by
  cases v with
  | none => rw [width_encode_none]; omega
  | some v =>
    rw [width_encode_some, width_encode_prod, width_encode_fin, width_encode_fin]
    have h (i : Fin n) : i.val.size ≤ n :=
      Nat.size_le.mpr (i.isLt.trans Nat.lt_two_pow_self)
    have := h v.1
    have := h v.2
    omega

theorem pass_width {G : QMat n} (hs : Height G d p h) (δ : ℚ) :
    (encode (passData δ G)).width ≤ passWidth n d p h := by
  rw [width_encode_prod]
  exact Nat.succ_le_succ (Nat.add_le_add (pass_matrix hs δ).width (pair_width _))

theorem passWidth_mono {n' p' : ℕ} (hn : n ≤ n') (hp : p ≤ p') :
    passWidth n d p h ≤ passWidth n' d p' h := by
  unfold passWidth
  have hi := inverseBits_mono (d:=d) (h:=h) hn le_rfl hp le_rfl
  apply Nat.succ_le_succ
  exact Nat.add_le_add (zWidth_mono hn (by omega)) (by omega)

private theorem pass_zero (δ : ℚ) (G : QMat 0) :
    passData δ G = ((1:ZMat 0), (none : Option (Fin 0 × Fin 0))) := by
  simp only [passData, sweep, DLog.RationalLLL.read_store]

namespace Program

variable {I : Type} {X : I → Tree} {r a b c : I → ℕ} {δ : I → ℚ} {G : ∀ i, QMat (r i)}

theorem passWidth_small (hr : Small X r) (ha : Small X a) (hb : Small X b)
    (hc : Small X c) : Small X (fun i => passWidth (r i) (a i) (b i) (c i)) :=
  ((zWidth_small hr ((hr.add hc).add (inverseBits_small hr ha hb hc)).succ).add
    ((hr.succ.add hr.succ).succ.add (Small.const X 2))).succ

theorem sweep_program (hr : P X r) (hs : Small X r) (hd : P X δ) (hG : P X G)
    (hv : ∀ i, Valid (G i)) : P X (fun i => passData (δ i) (G i)) := by
  let st := fun i j => passData (δ i) (suffix j (G i))
  have hD := (hG.width.mul hs).mul hs
  have hP := (Small.const X 0).add (hs.mul (hD.add hG.width))
  obtain ⟨k, hk⟩ := passWidth_small hs hD hP hG.width
  refine (hr.loop (A := fun _ j => PassData j) hs st ?_ ?_ ?_).congr ?_
  · refine ⟨k, fun i j hj => ?_⟩
    have hh := (height_of_width (hv i)).suffix hj
    exact (pass_width hh (δ i)).trans ((passWidth_mono hj
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)).trans (hk i))
  · exact (P.const X ((1:ZMat 0), (none : Option (Fin 0 × Fin 0)))).congr
      fun i => (pass_zero _ _).symm
  · intro J Y σ hσ j hj hp ht
    have hsj : Small Y j := (hs.pull hσ).mono fun t => (hj t).le
    have hM := suffix_program (hr.pull hσ) (hs.pull hσ) (hG.pull hσ)
      (fun t => hv (σ t)) hp.succ hj
    apply pass_step hp hsj (hd.pull hσ) hM
    apply ht.congr
    intro t
    exact congrArg (passData _) (suffix_project _ (hj t))
  · intro i
    rw [show st i (r i) = passData (δ i) (suffix (r i) (G i)) from rfl, suffix_self]

theorem size_program (hr : P X r) (hs : Small X r) (hG : P X G)
    (hv : ∀ i, Valid (G i)) : P X (fun i => sizeReduce (G i)) :=
  (sweep_program hr hs (P.const X (3/4:ℚ)) hG hv).fst.congr
    fun _ => sweep_cols_eq _ _

end Program
end ECSolve.HKZ
