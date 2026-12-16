import ECSolve.PaperDampingRational
import ECSolve.GaussSolve

namespace ECSolve.ShortBox.Lifted.Grid
open Finset Windows ECIdentity Scalar Gaussian Gram
open scoped Real
variable {A m g k r ℓ : ℕ} (l : Weights A m) (V : ℕ)

def numerators (p : ℕ) (z : ℚ × ℚ) : ℤ × ℤ :=
  (⌊z.1 * Eval.grid (p+3)⌋,⌊z.2 * Eval.grid (p+3)⌋)

theorem numerator_eq (p : ℕ) (z : ℚ × ℚ) :
    dyadic (p+3) (numerators p z) = toC (roundPair p z) := by
  apply Complex.ext
  · simp [dyadic_re,toC,roundPair,numerators,Eval.quant,Eval.grid]
  · simp [dyadic_im,toC,roundPair,numerators,Eval.quant,Eval.grid]

def weights (g : ℕ) : Fin (g+1) → ℕ → ℚ :=
  Fin.cons (fun _ => 1) (fun _ j => l.weight ⟨min j (cutoff A m),by omega⟩)

theorem weights_eq (i : Fin (g+1)) (j : ℕ) :
    (weights l g i j:ℂ) = (axes l V g i).weight j := by
  cases i using Fin.cases <;> simp [weights,axes]

abbrev Tables (g : ℕ) := ℕ → Damping.Frequency (axes l V g) → ℚ × ℚ

def targetBits (A m V g r ℓ : ℕ) := phaseBits ℓ 1 (widthBits A m V g r)

def answers (r ℓ : ℕ) (s : Tables l V g) : Responses :=
  let p := targetBits A m V g r ℓ
  ⟨fun h j => Gauss.solve (negative ℓ h j) (rootBits ℓ 1 (widthBits A m V g r)),
    fun h => numerators p (Damping.aggregate (axes l V g) (weights l g) p (massBits A m V g) r (s h))⟩

def solve (r ℓ : ℕ) (s : Tables l V g) :=
  (answers l V r ℓ s).decode (generator ℓ) (rootBits ℓ 1 (widthBits A m V g r)+2)
    (targetBits A m V g r ℓ+3)

variable (w : Fin k → Interval) (x : Point m g → Fin k → ℤ) {I : Type} [Fintype I]
  (b : I → ZMod ℓ) (e : Point m g → I → ℤ)

noncomputable def signal (h : ℕ) :=
  Damping.masked (oscillation (Weighted.logPhase b e) (ExactNode.root ℓ) h) w x

def accurate (r : ℕ) (s : Tables l V g) :=
  let p := targetBits A m V g r ℓ
  let u := massBits A m V g
  ∀ h < ℓ-1, ∀ i, ‖toC (s h i) - Damping.response (axes l V g)
    (Damping.damping (g+1) p u r) norms (signal w x b e h) i‖ ≤
    1/(2:ℝ)^Damping.aggregateBits (axes l V g) p u r

theorem solve_correct [Fact ℓ.Prime] (d : Fin m → ℕ) (hr : Small l r) (hb : ∀ i, b i ≠ 0)
    (s : Tables l V g) (hs : accurate l V w x b e r s) :
    solve l V r ℓ s = ∑ y ∈ Free.space A V g d, (side l w x y:ZMod ℓ)*∏ i, b i ^ e y i := by
  let p := targetBits A m V g r ℓ
  let N := massBits A m V g
  have hp := (Fact.out : ℓ.Prime).one_lt
  refine Weighted.decode _ _ b e hb (allowance l d w x hr) (answers l V r ℓ s) _
    (p+3) ?_ ?_
  · intro h hh
    apply Fourier.weight_error (h := h) (Nat.sub_le ℓ 1)
    · intro j _
      unfold Fourier.representatives
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (generator ℓ ^ j).val_lt.le
    · intro j _
      rw [← negative_total hp]
      exact Gauss.valid _ _ (Nat.sub_pos_of_lt hp)
  intro h hh
  have hz := (ExactNode.root_primitive ℓ).norm'_eq_one (Nat.sub_pos_of_lt hp).ne'
  have hm := mass_bound l V (oscillation (Weighted.logPhase b e) (ExactNode.root ℓ) h)
    (fun y => by simp [oscillation,norm_zpow,hz])
  have hle := Damping.masked_le (axes l V g) π norms
    (oscillation (Weighted.logPhase b e) (ExactNode.root ℓ) h) w x
  have hsum := Summable.of_nonneg_of_le (fun y => by unfold Damping.mass; positivity) hle hm.1
  have he := Damping.aggregate_error (axes l V g) (weights l g) norms (signal w x b e h)
    (p:=p) (b:=N) (Nat.succ_pos _) (fun i j _ => weights_eq l V i j)
    (fun i j _ => axis_bound l hr i j) hsum ((hsum.tsum_le_tsum hle hm.1).trans hm.2)
    (s h) (hs h hh)
  unfold signal at he
  rw [damped_grid l d] at he
  let z := Damping.aggregate (axes l V g) (weights l g) p N r (s h)
  have he' : ‖toC z - Weighted.phase (Free.space A V g d) (side l w x)
      (Weighted.logPhase b e) (ExactNode.root ℓ) h‖ ≤ 1/(2:ℝ)^(p+1) := by
    simpa [Weighted.phase,side,oscillation,ite_mul,apply_ite,z] using he
  change ‖dyadic (p+3) (numerators p z) - _‖ ≤ 1/(2:ℝ)^p
  rw [numerator_eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (round_error p z) he').trans ?_)
  rw [pow_add,pow_add]
  field_simp
  norm_num
end ECSolve.ShortBox.Lifted.Grid
