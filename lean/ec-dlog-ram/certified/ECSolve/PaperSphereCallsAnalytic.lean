import ECSolve.PaperSphereCallsTree
namespace ECSolve.ShortBox.Window
open Gaussian.Gram Gaussian.Gram.RatForm BinaryEC.Duplication Damping Real ECIdentity.ShortWindow
variable {l d n h m N : ℕ}
variable (a : Fin h → Axis) (R : Fin h → Row l m)
    (S : Squares l N) (Q : Quad l)

theorem call_summable {Z : Type} (J : Z → Fin h → ℕ) (u : Z → ℂ) (s : ℕ)
    (hs : 1 ≤ s) (hm : Summable (Damping.mass a π J u))
    (E : Lattice l ≃ Z)
    (hu : ∀ x, u (E x) = factor (S.energy (embed x)) (Q.eval (embed x)))
    (hr : ∀ x j, normRow (embed x) (R j) = J (E x) j) :
    Summable fun x : Lattice l => ‖decay ((join S (rowSquares a R s)).energy (embed x))‖ := by
  let i : Frequency a := 0
  have ht : π ≤ π*s := le_mul_of_one_le_right pi_pos.le (by exact_mod_cast hs)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (E.summable_iff.mpr hm)
  intro x
  have hb : ‖Damping.integrand a (π*s) J u i (E x)‖ ≤ Damping.mass a π J u (E x) := by
    refine (Damping.integrand_bound a _ J u (pi_pos.le.trans ht) i (E x)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith)
      (Damping.energy_nonneg a _))
  rw [integrand_factor a i J u s (E x) _ _ (hu x)] at hb
  rw [join_energy,energy_eq a R _ _ (hr x)]
  simpa only [factor,norm_mul,wave_norm,mul_one,Function.comp_apply] using hb

variable {Z : Type} (u : Z → ℂ) (X Y : Z → Fin d → ℝ)
    (ε D : ℚ) (M : ℕ) (b : Fin d → Bool) (F : Modes d l)
    (E : Lattice l ≃ Variables (d+d) n × Z)
    (e w : ℕ) (a c : Vec (d+d)) (x : Row l (d+d)) (z : Path l (d+d) n)
    (t : Tree (d+d) n) (I : Finset (Fin (d+d))) (p r : ℕ)

include M b in
theorem tree_summable
    (he : 0 ≤ ε) (hs : Summable fun j => ‖u j‖) (hr : ∑' j, ‖u j‖ ≤ 2^r)
    (hu : ∀ v, u (E v).2 = factor (S.energy (embed v)) (Q.eval (embed v)))
    (hx : ∀ v j, (F.X j).eval (embed v) = X (E v).2 j)
    (hy : ∀ v j, (F.Y j).eval (embed v) = Y (E v).2 j)
    (hj : ∀ v j, (F.j j).eval (embed v) = (E v).1.1 (Fin.castAdd d j))
    (hk : ∀ v j, (F.k j).eval (embed v) = (E v).1.1 (Fin.natAdd d j))
    (hv : ∀ v j, (x j).eval (embed v) = (E v).1.1 j)
    (ha : ∀ v j k, ((z j).1 k).eval (embed v) = ((E v).1.2 j).1 k)
    (hb : ∀ v j k, ((z j).2 k).eval (embed v) = ((E v).1.2 j).2 k) :
    Summable fun y : Lattice l =>
      ‖decay ((treeSquares S ε D F a c x z t I e w p r).energy (embed y))‖ := by
  have he' : 0 ≤ (ε:ℝ) := by exact_mod_cast he
  have hm := (atom_mass u X Y ε D M b t e w (start a c I) he' hs r hr).1
  apply call_summable _ _ _ _ _ _ _ _ hm E
    (atom_factor S Q u X Y ε D M b F E hu hx hy hj hk)
  · intro v
    apply fullRows_eq _ _ _ _ _ _ _ _ (hv v) _ (ha v) (hb v)
    intro k
    simp only [shiftRow,Aff.eval_add,Aff.eval_const,hv,start,select]
    split <;> simp [sub_eq_add_neg]
  · unfold precision
    omega
open ECIdentity.HalfGrid (Choices signedWeight selectedX selectedY)
open Windows FineDigits PaperRate TraceCRT.BinaryPT
section
variable {L : Fin d → ℕ} (C : Choices L) (A : Row l d) (v : Fin d → Interval)
  (E : Lattice l ≃ Z) (x : Z → Fin d → ℤ)

def selected (n : ℕ) :=
  let k := span (d+d) n
  modeRows (l:=l) n
    (fun i => extendAff k (leftRow (normalized A v i) (C i)))
    (fun i => extendAff k (rightRow (normalized A v i) (C i)))

def sampleSquares :=
  treeSquares (extendSquares (span (d+d) n) S) ε D (selected C A v n) a c
    (headRow (d+d) n l) (tailRows (d+d) n l) t I e w p r

theorem sample_summable
    (he : 0 ≤ ε) (hs : Summable fun j => ‖u j‖) (hr : ∑' j, ‖u j‖ ≤ 2^r)
    (hu : ∀ y, u (E y) = factor (S.energy (embed y)) (Q.eval (embed y)))
    (hx : ∀ y j, (A j).eval (embed y) = x (E y) j) :
    Summable fun y : Lattice (span (d+d) n+l) =>
      ‖decay ((sampleSquares S ε D e w a c t I p r C A v).energy (embed y))‖ := by
  apply tree_summable _ (extendQuad _ (signPhase C Q)) (signedWeight u C)
    (selectedX (coordsAt v x) C) (selectedY (coordsAt v x) C)
    _ _ 0 (fun _ => false) _ (layout (d+d) n E) _ _ _ _ _ _ _ _ _ _ he
  · simpa only [ECIdentity.HalfGrid.signedWeight_norm] using hs
  · simpa only [ECIdentity.HalfGrid.signedWeight_norm] using hr
  · intro y
    rw [extendSquares_eq,extendQuad_eq,signPhase_eq,signedWeight,← hu]
    rfl
  · intro y j
    simp only [selected,modeRows,extendAff_eq,left_eq,normalized,normalize_eq _ _ _ _ _ (hx _ j)]
    rfl
  · intro y j
    simp only [selected,modeRows,extendAff_eq,right_eq,normalized,normalize_eq _ _ _ _ _ (hx _ j)]
    rfl
  · exact fun y j => headRow_eq E y (j.castAdd d)
  · exact fun y j => headRow_eq E y (Fin.natAdd d j)
  · exact headRow_eq E
  · exact tailRows_left E
  · exact tailRows_right E

def sampleCharge :=
  ∑ i : Frequency (axes t e w), (sampleSquares S ε D e w a c t I p r C A v).charge
    (treePhase (extendQuad (span (d+d) n) (signPhase C Q)) D M b (selected C A v n) a c
      (headRow (d+d) n l) (tailRows (d+d) n l) t I e w i) (treePrec t e w p r)
end
end ECSolve.ShortBox.Window
