import ECSolve.PaperLLLCost
import ECSolve.PaperFineRate

namespace ECSolve.Gaussian.Gram.RatForm.LLL
open FineDigits PaperRate Primary TraceCRT.BinaryPT BinaryEC.Duplication

private theorem low_div {f : ℕ → ℕ → ℕ} (hf : Low f) (k : ℕ) :
    Low (fun p n => f p n / k) := hf.mono fun _ _ _ => Nat.div_le_self _ _

variable {B : ℕ → ℕ → ℕ}

private theorem low_visit (h : Low B) : Low (fun p n => visitPoly (B p n)) := by
  unfold visitPoly HKZ.fuelBound
  dsimp only
  repeat' first | exact h | apply Low.add | apply Low.mul | apply Low.pow |
    apply low_div | apply Low.const

private theorem low_stage (h : Low B) : Low (fun p n => stagePoly (B p n)) := by
  have ha := (Low.const 4).mul ((h.add (Low.const 1)).pow 2)
  have hu := h.add ((h.mul h).add ha)
  have hl := (h.add ((Low.const 3).mul hu)).add (Low.const 12)
  have hj := h.add ((((h.add (Low.const 1)).add
    ((h.add (Low.const 6)).mul hl)).add h |>.add ha).add (Low.const 12))
  have hp := h.add ((hj.add (Low.const 5)).mul hl)
  have hv := low_visit h
  have hp' := ((Low.const 50).add h).add hp
  have hc := ((Low.const 3).mul (hj.add (Low.const 1))).mul
    (((((((hp'.add hj).pow 6).mul (Low.const 2)).add hv).add hv).add hv).add hv)
  have hq := ((hp'.pow 6).add hv).add ((Low.const 2).mul hc)
  exact ((((((Low.const 50).add h).add h).add h).pow 6).add hq).add hq

theorem solve_low (hB : Low B) (k : ℕ) :
    ∃ c, ∀ p n, 1 < n → ∀ {d : ℕ}, d ≤ k * ceilSqrt n → ∀ (X : Data d) (m : ℕ),
      PositiveImag X.view.τ → (∀ i j, X.C i j = X.C j i) →
      required d (bound X.A) m ≤ B p n →
      Heights X (fuel d (bound X.A) m) (B p n) →
      solveCharge X m ≤ overhead c n := by
  have he := Low.exp (f := fun _ n => 16*k*ceilSqrt n) (k := 16*k) (fun _ _ _ => le_rfl)
  obtain ⟨c,hc⟩ := ((hB.add (Low.const 1)).mul (low_stage hB)).mul he
  refine ⟨c,fun p n hn d hd X m ht hs hr hh =>
    (solve_estimate X m ht hs hr hh).2.trans (le_trans ?_ (hc p n hn))⟩
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (2^8)^(d+d) := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := by
      rw [← pow_mul,mul_assoc 16]
      apply Nat.pow_le_pow_right (by decide)
      omega

end ECSolve.Gaussian.Gram.RatForm.LLL
