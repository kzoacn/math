import ECSolve.PaperSphereWeightRows
namespace ECSolve.FineDigits.SphereGrid
open Gaussian.Gram Gaussian.Gram.RatForm Integral Finset ShortBox Lifted
open Signed.Compress Newton.Formula PaperRate TraceCRT.BinaryPT
variable {a m g n ℓ k H B u : ℕ}

open ECIdentity Digits Signed
variable {A M Y d b : ℕ}

def outputHeight (u g : ℕ) := 2+(2*u+6)*g

theorem output_height (hA : A^2+1 ≤ 2^u) (d : Fin m → ℕ) (f : Grid.Axis m g → Aff n)
    (hf : ∀ i, (f i).Height 2) (i : Fin m) :
    (outputRow A d f i).Height (outputHeight u g) := by
  induction g generalizing d with
  | zero => rw [outputRow]; simpa [outputHeight] using hf (.inr i)
  | succ g ih =>
    have h : RatBound (A:ℚ) u := LLL.rb_nat
      ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans ((Nat.le_succ _).trans hA))
    have h' : RatBound ((A:ℚ)^2+1) u := by simpa using LLL.rb_nat hA
    rw [outputRow]
    dsimp only
    have ht := ih (Grid.lower d)
      (Sum.elim (fun p => f (.inl (p.1.succ,p.2))) (fun j => f (.inr j)))
      (by rintro (x|x) <;> exact hf _)
    split
    · exact ht.mono (by unfold outputHeight; rw [Nat.mul_succ]; omega)
    exact (((hf _).add ((hf _).scale h)).add (ht.scale h')).mono
      (by unfold outputHeight; rw [Nat.mul_succ]; omega)

def testHeight (u g H : ℕ) := 2*H+u*(2*g)+u+8

theorem test_height (hB : B ≤ 2^u) (hM : M ≤ 2^u) (hb : b ≤ 2^u)
    (q : Choice g) (s : Bool) {x y : Aff n} (hx : x.Height H) (hy : y.Height H) :
    (testRow B M b q s x y).Height (testHeight u g H) := by
  have h1 : RatBound 1 0 := by constructor <;> decide
  have h2 : RatBound 2 1 := by constructor <;> decide
  have h8 : RatBound 8 3 := by constructor <;> decide
  unfold testRow testHeight
  split
  · exact ((hy.scale h2).add ((hx.add (Aff.Height.const h1)).scale
      (LLL.rb_neg (LLL.rb_nat hb)))).mono (by omega)
  · dsimp only
    rename_i j
    generalize (if s then j.val else j.val+1) = z
    split
    next hi =>
      have hp {z : ℕ} (hz : z ≤ g) : RatBound ((B:ℚ)^(2*z)) (u*(2*g)) := by
        rw [← Nat.cast_pow]
        apply LLL.rb_nat
        rw [pow_mul 2 u]
        exact (Nat.pow_le_pow_left hB _).trans
          (Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left _ hz))
      exact ((hx.scale (h8.mul (LLL.rb_nat hM))).add (((hy.scale h2).add
        (Aff.Height.const h1)).scale (LLL.rb_neg (hp hi)))).mono (by omega)
    · exact ((hy.scale (LLL.rb_neg h1)).add (Aff.Height.const (LLL.rb_neg h1))).mono (by omega)

variable (w : Word Y d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice g)
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (σ : Fin (Edge.quotientCount w j.val) → Bool) (c : Coset m (2*g))

theorem forms_height (hA : A^2+1 ≤ 2^u) (hM : M ≤ 2^u) (hY : Odd Y) (h : Y ≤ 2^u) (i) :
    (Signed.Compress.forms w j r L σ c a A M i).Height
      (testHeight u g (outputHeight u (2*g))) :=
  test_height hA hM ((Expand.mult_bounds hY j i).2.1.trans h) (r i) (σ i)
    (output_height hA _ _ (gridRow_height a c) _) (output_height hA _ _ (gridRow_height a c) _)

end ECSolve.FineDigits.SphereGrid
