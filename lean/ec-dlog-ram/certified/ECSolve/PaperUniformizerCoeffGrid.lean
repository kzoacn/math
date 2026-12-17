import ECSolve.PaperUniformizerCoeff
import ECSolve.PaperQuotientSplitFlat

/-! Reconstruct the signed quotient exponents directly as integer expressions
on the flattened short grid. -/
namespace ECSolve.FineDigits.Newton.Formula
open ShortBox.Lifted ShortBox.Lifted.Grid
variable {n m g : ℕ}

def shiftAxis : Axis m g → Axis m (g+1)
  | .inl (j,b,i) => .inl (j.succ,b,i)
  | .inr i => .inr i

def coordinate (A : ℕ) : {g : ℕ} → (Axis m g → Fin n) → (Fin m → ℕ) → Fin m → Formula n
  | 0, e, _, i => var (e (.inr i))
  | _+1, e, d, i =>
    let z := coordinate A (e ∘ shiftAxis) (lower d) i
    if d i = 0 then z else
      add (add (var (e (.inl (0,false,i)))) (mul (lit A) (var (e (.inl (0,true,i))))))
        (mul (add (mul (lit A) (lit A)) (lit 1)) z)

theorem coordinate_eval (A : ℕ) (e : Axis m g → Fin n) (d : Fin m → ℕ) (i : Fin m)
    (p : Point m g) (x : Fin n → ℤ) (hx : ∀ j, x (e j) = flat p j) :
    eval x (coordinate A e d i) = output A d p i := by
  induction g generalizing d with
  | zero => exact hx (.inr i)
  | succ g ih =>
    have ht (j : Axis m g) : x ((e ∘ shiftAxis) j) = flat (tail p) j := by
      rcases j with ⟨j,b,k⟩|k
      · cases b
        · exact hx (.inl (j.succ,false,k))
        · exact hx (.inl (j.succ,true,k))
      · exact hx (.inr k)
    have hi := ih (e ∘ shiftAxis) (lower d) (tail p) ht
    simp only [coordinate,output,join]
    split
    · exact hi
    · simp only [eval,hx,hi,flat,pow_two]

def coordWeight (A g : ℕ) := 2+g*(3*A.log2+14)

theorem coordinate_weight (A : ℕ) (e : Axis m g → Fin n) (d : Fin m → ℕ) (i : Fin m) :
    (coordinate A e d i).weight ≤ coordWeight A g := by
  unfold coordWeight
  induction g generalizing d with
  | zero => simp [coordinate,weight]
  | succ g ih =>
    have hi := ih (e ∘ shiftAxis) (lower d)
    rw [Nat.succ_mul]
    simp only [coordinate]
    split <;> simp [weight] <;> omega

def signedDegree (A : ℕ) (e : Axis m g → Fin n) (d : Fin m → ℕ) (i j : Fin m) :=
  energy (coordinate A e d i) (coordinate A e d j)

theorem signedDegree_eval (A : ℕ) (e : Axis m g → Fin n) (d : Fin m → ℕ) (i j : Fin m)
    (p : Point m g) (x : Fin n → ℤ) (hx : ∀ k, x (e k) = flat p k) :
    eval x (signedDegree A e d i j) = Signed.energy (output A d p i) (output A d p j) := by
  rw [signedDegree,energy_eval,coordinate_eval A e d i p x hx,coordinate_eval A e d j p x hx]

theorem signedDegree_weight (A : ℕ) (e : Axis m g → Fin n) (d : Fin m → ℕ) (i j : Fin m) :
    (signedDegree A e d i j).weight ≤ 4*coordWeight A g+6 := by
  rw [signedDegree,energy_weight]
  have := coordinate_weight A e d i
  have := And.intro this (coordinate_weight A e d j)
  omega

end ECSolve.FineDigits.Newton.Formula
