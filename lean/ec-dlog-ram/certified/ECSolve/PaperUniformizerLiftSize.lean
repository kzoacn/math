import ECSolve.PaperUniformizerLiftTable
import ECSolve.PaperSelectedBounds

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset ECIdentity Joint FineDigits FineDigits.Signed Lifted Grid
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT
variable {m g A : ℕ}

theorem log_bound {x n : ℕ} (h : x ≤ 2^n) : x.log2 ≤ n := by
  by_cases hx : x = 0
  · simp [hx]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.log2_self_le hx).trans h)

theorem input_size (D : CurveInput) :
    (oddInput D).presentation.degree ≤ bitSpan D.q ∧
    (oddInput D).presentation.p.log2 ≤ bitSpan D.q := by
  let B := (oddInput D).presentation
  have hi : B.q ≤ 2^bitSpan D.q := by
    rw [show B.q = D.q from oddInput_q D]
    exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  exact ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left B.prime_p.two_le B.degree).trans hi),
    log_bound ((Nat.le_self_pow B.degree_pos.ne' _).trans hi)⟩

theorem count_bound (d : Fin m → ℕ) : Free.count g d ≤ g*m := by
  induction g generalizing d with
  | zero => simp [Free.count]
  | succ g ih =>
    have hh : Free.extra d ≤ m := by
      simpa [Free.extra] using card_le_univ ({i | d i = 0} : Finset (Fin m))
    rw [Free.count,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih _) hh

def weightBits (A m : ℕ) := WeightBounds.bits (cutoff A m) m * (cutoff A m+1)

theorem allLevel_bits (A m : ℕ) : (allLevel A m).D ≤ 2^weightBits A m := by
  cases m with
  | zero => exact Nat.one_le_pow _ _ (by decide)
  | succ m => exact (Selection.constructed_size A m).1

def liftBits (A m g : ℕ) := weightBits A m * g + (A^2+1)*(g*m)

theorem mass_bits (d : Fin m → ℕ) :
    (Free.mass (allLevel A m) g d).log2 ≤ liftBits A m g := by
  apply log_bound
  rw [Free.mass,liftBits,pow_add,pow_mul,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (allLevel_bits ..) _)
    ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans
      (Nat.pow_le_pow_right (by positivity) (count_bound d)))

theorem low_bits {u : ℕ → ℕ → ℕ} (hu : Low u) :
    Low (fun p n => liftBits (u p n) (u p n) (u p n)) := by
  have v := (hu.pow 2).add (Low.const 1)
  have h : Low (fun p n => cutoff (u p n) (u p n)) :=
    (((Low.const 4).mul hu).mul (v.pow 2)).mono (fun _ _ _ => Nat.div_le_self _ _)
  have x := h.add (Low.const 1)
  have b := (((Low.const 2).mul h).add (Low.const 1)).mul hu
  have t := b.add b
  have bits := (x.add t).add ((x.add (x.add (t.add t))).mul x)
  exact (((bits.mul x).mul hu).add (v.mul (hu.mul hu)))

theorem liftBits_mono {u : ℕ} (ha : A ≤ u) (hm : m ≤ u) (hg : g ≤ u) :
    liftBits A m g ≤ liftBits u u u := by
  have h : cutoff A m ≤ cutoff u u := by
    unfold cutoff
    gcongr
  unfold liftBits weightBits WeightBounds.bits
  dsimp only
  gcongr

end ECSolve.ShortBox.Teich.RAM
