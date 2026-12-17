import ECSolve.PaperSphereArithmeticRoot
import ECSolve.PaperSphereGridMass

noncomputable section
namespace ECSolve.FineDigits.SphereGrid
open ECIdentity Digits Primary ShortBox Lifted Grid Finset Windows Signed.Compress
open Newton.Formula (Coset)
open scoped Classical
variable {A m g k V B a lo hi J : ℕ}
open Scalar Gaussian Gram
open scoped Real
variable {r ℓ : ℕ} (l : Weights A m) (V J B : ℕ) (c : Coset m g) (hlt : lo < hi)

def weights (g : ℕ) : Fin (g+2) → ℕ → ℚ :=
  Fin.cons (fun j => if j = J then 1 else 0) (Grid.weights l g)

theorem weights_eq (i : Fin (g+2)) (j : ℕ) :
    (weights l J g i j:ℂ) = (scales l V J g i).weight j := by
  cases i using Fin.cases
  · simp [weights,scales,apply_ite (Rat.cast : ℚ → ℂ)]
  exact Grid.weights_eq l V _ j

abbrev Tables (g : ℕ) := ℕ → Damping.Frequency (scales l V J g) → ℚ × ℚ

def targetBits (A m V g r B a ℓ : ℕ) := phaseBits ℓ 1 (width A m V g r B a)

def answers (a r ℓ : ℕ) (s : Tables l V J g) : Responses :=
  let p := targetBits A m V g r B a ℓ
  ⟨fun h j => rootPair ℓ h j (rootBits ℓ 1 (width A m V g r B a)),
    fun h => numerators p (Damping.aggregate (scales l V J g) (weights l J g) p (bits A m V J g a) r (s h))⟩

def solve (a r ℓ : ℕ) (s : Tables l V J g) :=
  (answers l V J B a r ℓ s).decode (generator ℓ) (rootBits ℓ 1 (width A m V g r B a)+2)
    (targetBits A m V g r B a ℓ+3)

variable (w : Fin k → Interval) (x : Variables a m g → Fin k → ℤ) {I : Type} [Fintype I]
  (b : I → ZMod ℓ) (e : Variables a m g → I → ℤ)

def oscillation (P : Variables a m g → ℤ) (ζ : ℂ) (h : ℕ) (y : Variables a m g) := (ζ^P y)^h

def signal (h : ℕ) :=
  Damping.masked (oscillation (Weighted.logPhase b e) (ExactNode.root ℓ) h)
    (prepend lo hi hlt w) (augment B x)

def accurate (r : ℕ) (s : Tables l V J g) :=
  let p := targetBits A m V g r B a ℓ
  let u := bits A m V J g a
  ∀ h < ℓ-1, ∀ i, ‖toC (s h i) - Damping.response (scales l V J g)
    (Damping.damping (g+2) p u r) (norms B c) (signal B hlt w x b e h) i‖ ≤
    1/(2:ℝ)^Damping.aggregateBits (scales l V J g) p u r

theorem solve_correct (hJ : J ≤ Sphere.radius B a) [Fact ℓ.Prime] (d : Fin m → ℕ) (hr : Small l r) (hb : ∀ i, b i ≠ 0)
    (s : Tables l V J g) (hs : accurate l V J B c hlt w x b e r s) :
    solve l V J B a r ℓ s = ∑ y ∈ space A V B a lo hi J c d, (side l c w x y:ZMod ℓ)*∏ i, b i ^ e y i := by
  let p := targetBits A m V g r B a ℓ
  let N := bits A m V J g a
  have hp := (Fact.out : ℓ.Prime).one_lt
  refine Weighted.decode _ _ b e hb (allowance l V J B c hr d w x) (answers l V J B a r ℓ s) _
    (p+3) ?_ ?_
  · intro h hh
    apply Fourier.weight_error (h := h) (Nat.sub_le ℓ 1)
    · intro j _
      unfold Fourier.representatives
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (generator ℓ ^ j).val_lt.le
    · intro j _
      rw [← negative_total hp]
      exact rootPair_valid hp (by unfold rootBits; omega) _ _
  intro h hh
  have hz := (ExactNode.root_primitive ℓ).norm'_eq_one (Nat.sub_pos_of_lt hp).ne'
  have hm := mass_bound l V J B c (oscillation (Weighted.logPhase b e) (ExactNode.root ℓ) h)
    (fun y => by simp [oscillation,norm_zpow,hz])
  have hle := Damping.masked_le (scales l V J g) π (norms B c)
    (oscillation (Weighted.logPhase b e) (ExactNode.root ℓ) h) (prepend lo hi hlt w) (augment B x)
  have hsum := Summable.of_nonneg_of_le (fun y => by unfold Damping.mass; positivity) hle hm.1
  have he := Damping.aggregate_error (scales l V J g) (weights l J g) (norms B c) (signal B hlt w x b e h)
    (p:=p) (b:=N) (Nat.succ_pos _) (fun i j _ => weights_eq l V J i j)
    (fun i j _ => axis_bound l V J hr i j) hsum ((hsum.tsum_le_tsum hle hm.1).trans hm.2)
    (s h) (hs h hh)
  unfold signal at he
  rw [damped l c d hJ hlt] at he
  let z := Damping.aggregate (scales l V J g) (weights l J g) p N r (s h)
  have he' : ‖toC z - Weighted.phase (space A V B a lo hi J c d) (side l c w x)
      (Weighted.logPhase b e) (ExactNode.root ℓ) h‖ ≤ 1/(2:ℝ)^(p+1) := by
    simpa [Weighted.phase,side,oscillation,ite_mul,apply_ite,z] using he
  change ‖dyadic (p+3) (numerators p z) - _‖ ≤ 1/(2:ℝ)^p
  rw [numerator_eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (round_error p z) he').trans ?_)
  rw [pow_add,pow_add]
  field_simp
  norm_num


variable (level : Level A m)
def evaluate (a : ℕ) (b : I → ZMod ℓ) (s : Tables (reduced level ℓ) V J g) : ZMod ℓ :=
  if ∀ i, b i ≠ 0 then solve (reduced level ℓ) V J B a (Nat.clog 2 ℓ) ℓ s else 0

theorem evaluate_eq (hJ : J ≤ Sphere.radius B a) [Fact ℓ.Prime] (d : Fin m → ℕ)
    (s : Tables (reduced level ℓ) V J g)
    (hs : (∀ i, b i ≠ 0) → accurate (reduced level ℓ) V J B c hlt w x b e (Nat.clog 2 ℓ) s)
    (he : ∀ y ∈ space A V B a lo hi J c d, accept w (x y) → ∀ i, 0 < e y i) :
    evaluate V J B level a b s = ∑ y ∈ space A V B a lo hi J c d,
      if accept w (x y) then (Grid.coeff level (inflate c y.2):ZMod ℓ) * ∏ i, b i ^ (e y i).toNat else 0 := by
  unfold evaluate
  split
  next hb =>
    rw [solve_correct _ V J B c hlt w x b e hJ d (reduced_small level) hb _ (hs hb)]
    refine sum_congr rfl fun y hy => ?_
    by_cases h : accept w (x y)
    · rw [side,ite_eq_left h,reduced_factor,ite_eq_left h]
      congr 1
      exact prod_congr rfl fun i _ => by rw [← zpow_natCast,Int.toNat_of_nonneg (he y hy h i).le]
    · simp [side,h]
  next hb =>
    obtain ⟨i,hi⟩ := not_forall.mp hb
    symm
    refine sum_eq_zero fun y hy => ?_
    split
    next h =>
      rw [prod_eq_zero (mem_univ i) (by
        have := he y hy h i
        rw [not_ne_iff.mp hi,zero_pow (by omega)]),mul_zero]
    · rfl

end ECSolve.FineDigits.SphereGrid
