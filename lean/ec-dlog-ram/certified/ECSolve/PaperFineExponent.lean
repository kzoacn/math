import ECSolve.PaperFineDigits

/-! Mixed-radix version of the pullback bounds in ECIdentity.Pullback. -/
namespace ECSolve.FineDigits
open ECIdentity Digits Finset Pullback
attribute [local instance] Pullback.colOrder
variable {B a Y d : ℕ}

/-- An absolute bound on every coordinate of the collapsed exponent. -/
def externalLimit (Y d : ℕ) (L : Col a → ℤ) (H : ℤ) (a : Label (Col a)) :=
  (((d*Y^2+4*d : ℕ) : ℤ)) * limit L H a

theorem externalLimit_sum (d : ℕ) {H : ℤ} {L : Col a → ℤ} (hL : ∀ i, 0 ≤ L i)
    (hH : (∑ i, L i) ≤ H) (hN : 0 < Y) :
    (∑ a, externalLimit Y d L H a) ≤ 20 * (d:ℤ) * (Y:ℤ)^2 * H^2 := by
  unfold externalLimit
  rw [← mul_sum]
  have hN' : 1 ≤ Y^2 := pow_pos hN _
  have hc : ((d*Y^2+4*d : ℕ) : ℤ) ≤ ((5*d*Y^2:ℕ):ℤ) := by
    apply Int.ofNat_le.mpr
    have he := Nat.mul_le_mul_left d hN'
    nlinarith
  have h₁ : 0 ≤ H := (sum_nonneg fun i _ => hL i).trans hH
  have h₂ : 0 ≤ ∑ a, limit L H a := sum_nonneg fun a _ => limit_nonneg hL h₁ a
  apply (mul_le_mul hc (limit_sum hL hH) h₂ (Int.natCast_nonneg _)).trans_eq
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

section Bound

variable {α β : Type*} {a : α} {K : ℤ} {q r : α → ℤ} {m n : ℕ}

private def BoundedAt (a : α) (K : ℤ) (n : ℕ) (q : α → ℤ) : Prop :=
  |q a| ≤ (n:ℤ)*K

private theorem BoundedAt.one (hq : |q a| ≤ K) : BoundedAt a K 1 q := by
  simpa [BoundedAt] using hq

private theorem BoundedAt.add (hq : BoundedAt a K m q) (hr : BoundedAt a K n r) :
    BoundedAt a K (m+n) (q+r) := by
  rw [BoundedAt, Pi.add_apply, Nat.cast_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hq hr)

private theorem BoundedAt.mono (hq : BoundedAt a K m q) (hK : 0 ≤ K) (hm : m ≤ n) :
    BoundedAt a K n q :=
  le_trans hq (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hm) hK)

private theorem BoundedAt.scale (hq : BoundedAt a K 1 q) (n : ℕ) :
    BoundedAt a K n (n • q) := by
  simp only [BoundedAt, Pi.smul_apply, nsmul_eq_mul, abs_mul, Nat.cast_one,
    one_mul, abs_of_nonneg (Int.natCast_nonneg n)] at *
  exact mul_le_mul_of_nonneg_left hq (Int.natCast_nonneg _)

private theorem BoundedAt.sum {s : Finset β} {f : β → α → ℤ}
    (hf : ∀ i ∈ s, BoundedAt a K n (f i)) :
    BoundedAt a K (s.card*n) (∑ i ∈ s, f i) := by
  rw [BoundedAt, Finset.sum_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  have he := sum_le_card_nsmul s (fun i => |f i a|) ((n:ℤ)*K) hf
  simpa only [nsmul_eq_mul, Nat.cast_mul, mul_assoc] using he

end Bound

/-- Uniform bounds hold for every word in every box, even though
only a subset of the coefficients is used in each summand. -/
theorem external_le {L : Col a → ℤ} {H : ℤ} {w : Word Y d} {v : Forms B a}
    {z : Word B a} {j : ℕ} (hj : j < (schedule w).length)
    (hv : ∀ m u, Admissible w m u → ∀ i, |v m u z i| ≤ L i)
    (hH : (∑ i, L i) ≤ H) (a : Label (Col a)) :
    |external w v z j a| ≤ externalLimit Y d L H a := by
  let K := limit L H a
  have hq (m u : ℕ) (hm : Admissible w m u) :
      BoundedAt a K 1 (exponent (v m u z)) :=
    BoundedAt.one (exponent_le (hv _ _ hm) hH a)
  have hm : Admissible w (endpoint w (j+1) + endpoint w j) 2 :=
    Or.inr (Or.inl ⟨j,rfl,rfl⟩)
  have hs (i) : Admissible w (endpoint w i) 1 := Or.inl ⟨i,rfl,rfl⟩
  have hK : 0 ≤ K := (abs_nonneg _).trans (exponent_le (hv _ _ hm) hH a)
  obtain ⟨hh,hk⟩ := quotient_admissible hj
  have h₁ := ((hq _ _ hh).scale ((piece w j).1^2-1)).mono hK
    ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left (piece_bound hj).2.2.1.le 2))
  have h₂ := BoundedAt.sum (s:=range (piece w j).2)
    (f:=fun k => (Y^2-1) • exponent (v (Y^k) 0 z))
    (fun k h => ((hq _ _ (hk k h)).scale (Y^2-1)).mono hK (Nat.sub_le _ _))
  have h₃ := hq _ _ hm
  have h₄ := BoundedAt.sum (s:=Telescope.rest (schedule w).length j)
    (f:=fun i => (2:ℕ) • exponent (v (endpoint w i) 1 z))
    (fun i _ => (hq _ _ (hs i)).scale 2)
  apply (((h₁.add h₂).add h₃).add h₄).mono hK
  have hm₁ : 1 + (range (piece w j).2).card ≤ d := by
    rw [piece_eq hj, card_range]
    exact quotient_count _ hj
  have hm₂ := Nat.mul_le_mul_right (Y^2) hm₁
  rw [add_mul, one_mul] at hm₂
  have hm₃ := ordinary_count w hj
  omega


def budget (Y d B : ℕ) (ha : 0 < a) :=
  externalLimit Y d (coordinateLimit B ha) (Hbound B a)

theorem budget_sum (d : ℕ) (ha : 0 < a) (hb : 0 < B) (hy : 0 < Y) :
    (∑ i, budget Y d B ha i) ≤ 20 * (d:ℤ) * (Y:ℤ)^2 * (Hbound B a)^2 :=
  externalLimit_sum d (fun _ => Int.natCast_nonneg _) (coordinateLimit_sum ha hb) hy

theorem total_budget {ha : 0 < a} {w : Word Y d} {v : Forms B a} {h : Col a → ℕ}
    (hv : ∀ m u, Admissible w m u → Represents ha h m u (v m u))
    (z : Word B a) {j : ℕ} (hj : j < (schedule w).length) (i : Label (Col a)) :
    |external w v z j i| ≤ budget Y d B ha i := by
  have hb := (Nat.zero_le _).trans_lt (z ⟨0,ha⟩).isLt
  exact external_le hj (fun _ _ hm => (hv _ _ hm).2.1 z) (coordinateLimit_sum ha hb) i

theorem total_quadratic {ha : 0 < a} {w : Word Y d} {v : Forms B a} {h : Col a → ℕ}
    (hv : ∀ m u, Admissible w m u → Represents ha h m u (v m u))
    {j : ℕ} (hj : j < (schedule w).length) (a : Label (Col a)) :
    Quadratic (fun z => external w v z j a) := by
  have hq (m u : ℕ) (hm : Admissible w m u) :
      Quadratic (fun z => exponent (v m u z) a) :=
    exponent_quadratic (hv _ _ hm).1 a
  have hm : Admissible w (endpoint w (j+1) + endpoint w j) 2 :=
    Or.inr (Or.inl ⟨j,rfl,rfl⟩)
  have hs (i) : Admissible w (endpoint w i) 1 := Or.inl ⟨i,rfl,rfl⟩
  obtain ⟨hh,hk⟩ := quotient_admissible hj
  have h₁ := (hq _ _ hh).nsmul ((piece w j).1^2-1)
  have h₂ := Quadratic.sum (s:=range (piece w j).2)
    (f:=fun k z => (Y^2-1) • exponent (v (Y^k) 0 z) a)
    (fun k h => (hq _ _ (hk k h)).nsmul _)
  have h₃ := hq _ _ hm
  have h₄ := Quadratic.sum (s:=Telescope.rest (schedule w).length j)
    (f:=fun i z => (2:ℕ) • exponent (v (endpoint w i) 1 z) a)
    (fun i _ => (hq _ _ (hs i)).nsmul 2)
  simp only [external, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
  exact ((h₁.add h₂).add h₃).add h₄

end ECSolve.FineDigits
