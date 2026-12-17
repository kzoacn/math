import ECSolve.PaperSelectedBounds
import ECSolve.PaperSignedPrime

namespace ECSolve.ShortBox.Lifted.Signed
open ECIdentity Reassembly ECSolve.ShortBox.Theta
variable {X I K : Type} [Field K] {A : ℕ}

/-- Denominator bit allowance for plans made from the executable solver. -/
inductive Built : Plan A X → ℕ → Prop
  | done : Built .done 0
  | step {n t : ℕ} {tail : Plan A X} (target : X → Vec (n+1))
      (next : X → Vec (n+1) → X) (h : Built tail t) :
      Built (Compressed.step target next tail)
        (WeightBounds.bits (cutoff A (n+1)) (n+1) * (cutoff A (n+1)+1) + t)

theorem Built.size {P : Plan A X} {t : ℕ} (h : Built P t) : factor P ≤ 2^t := by
  induction h with
  | done => simp [factor]
  | @step n t tail target next _ ih =>
    rw [Compressed.step,factor,pow_add]
    exact Nat.mul_le_mul (Selection.constructed_size A n).1 ih

theorem built_budget (E : Encoding K) (s : Finset X) (r : Finset I) (J : I → ℕ)
    {P : Plan A X} {t : ℕ} (h : Built P t) :
    budget E s r J P ≤ threshold E r J + 2 +
      (t + Nat.clog 2 s.card + Nat.clog 2 (1+E.m*E.p) * total r J + 4) := by
  unfold budget bits
  have := Nat.clog_le_of_le_pow h.size
  omega

end ECSolve.ShortBox.Lifted.Signed
