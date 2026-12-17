import ECSolve.PrimarySize
import ECSolve.TraceCRTScale

/-!
# Uniform bit-step bounds on explicit curve inputs

The padding is constructed by the machine. Only the original field,
curve and two points occur in its initial binary word. The scaled
budget absorbs the linear width of this word.
-/

namespace ECSolve.Primary

open ECSolve.TraceCRT.BinaryPT StackVM

abbrev scaledWord : CurveInput → Tree := scaled CurveInput.word CurveInput.q

/-- The explicit square-root subexponential budget with a fixed multiplier. -/
def time (q c : ℕ) : ℕ := 2^(scalePower (bitSpan q) * c)

theorem width_scaled (D : CurveInput) :
    D.word.width + scaleBudget D.q + 5 ≤ scaleBudget D.q ^ 8 := by
  have h := Nat.size_le_size (Nat.le_pow_clog (by decide : 1 < 2) D.q)
  rw [Nat.size_pow] at h
  have hspan := bitSpan_le_budget D.q
  unfold bitSpan at hspan
  have hw := D.width_le
  have ht : 2 ≤ scaleBudget D.q := by omega
  calc
    _ ≤ 128 * scaleBudget D.q := by omega
    _ ≤ _ := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht 7)

theorem time_bound (D : CurveInput) (d : ℕ) :
    (D.word.width + scaleBudget D.q + 5)^d ≤ time D.q (8*d) := by
  have h := Nat.pow_le_pow_left (width_scaled D) d
  rw [← pow_mul,scaleBudget,← pow_mul] at h
  exact h

theorem steps_mono {M : Machine} {u v : Store} {i j : ℕ}
    (h : M.step^[i] (some M.start,u) = (none,v)) (hle : i ≤ j) :
    M.step^[j] (some M.start,u) = (none,v) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_comm,Function.iterate_add_apply,h]
  exact Function.iterate_fixed (by rfl) _

variable {A : CurveInput → Type} [∀ D, Pack (A D)] {v : ∀ D, A D}

theorem polynomial_steps (h : P CurveInput.word v) :
    ∃ M : Machine, ∃ d : ℕ, ∀ D : CurveInput,
      M.step^[(84*D.q.size+48)^d] (some M.start,io D.word.bits []) =
        (none,io (encode (v D)).bits []) := by
  obtain ⟨M,d,hm⟩ := h.bitSteps
  exact ⟨M,d,fun D => steps_mono (hm D)
    (Nat.pow_le_pow_left (by have := D.bits_le; omega) d)⟩

theorem scaled_steps (h : P scaledWord v) :
    ∃ M : Machine, ∃ c : ℕ, ∀ D : CurveInput,
      M.step^[time D.q c] (some M.start,io D.word.bits []) =
        (none,io (encode (v D)).bits []) := by
  have hs : P CurveInput.word (fun D => scaleBudget D.q) :=
    (InputBits.order (InputBits.presentation InputBits.input)).scaleBudget
  obtain ⟨M,d,hm⟩ := h.unpad_steps hs
  exact ⟨M,8*d,fun D => steps_mono (hm D) (time_bound D d)⟩

end ECSolve.Primary
