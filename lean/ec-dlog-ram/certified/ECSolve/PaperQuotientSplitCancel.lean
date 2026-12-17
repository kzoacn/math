import ECSolve.PaperQuotientSplitParity

namespace ECSolve.FineDigits.Signed
open ECIdentity Boxes Finset ShortBox Lifted Grid Grid.Free
variable {R : Type*} [CommRing R] {A m V g : ℕ}

def halfIndex (L : ℤ) := (L+1)/2

theorem half_flip {L : ℤ} (h : Odd L) : halfIndex (-L) = 1 - halfIndex L := by
  rw [Int.odd_iff] at h
  unfold halfIndex
  omega

def full (t : R) (z : Rˣ) (b : ℕ) (L w : ℤ) :=
  if L % 2 = 1 then geomPiece t z b (halfIndex L) w else 0

def unpaired (t : R) (z : Rˣ) (b : ℕ) (L w : ℤ) :=
  if L % 2 = 1 ∧ w < b*(1-halfIndex L) then geomPiece t z b (halfIndex L) w else 0

theorem paired (t : R) (z : Rˣ) (b : ℕ) (L w : ℤ) :
    (full t z b L w - unpaired t z b L w) +
    (full t z b (-L) w - unpaired t z b (-L) w) = 0 := by
  by_cases h : L % 2 = 1
  · have hn : -L % 2 = 1 := by omega
    simp only [full,unpaired,geomPiece,h,hn,true_and,ite_true,
      half_flip (Int.odd_iff.mpr h),sub_sub_cancel,B_reflect]
    split_ifs <;> first | omega | ring
  simp [full,unpaired,h]

theorem cancel (l : Level A m) (d : Fin m → ℕ) (i j : Fin m) (hij : i ≠ j)
    (t : R) (z : Rˣ) (b : ℕ) (F : Vec m → R) (hf : ∀ x, F (Free.flip i x) = F x) :
    Free.enumerate l V g d (fun x => F x * full t z b (x i) (x j)) =
    Free.enumerate l V g d (fun x => F x * unpaired t z b (x i) (x j)) := by
  rw [Free.flatten,Free.flatten,← sub_eq_zero,← sum_sub_distrib]
  apply sum_involution (fun p _ => Free.reflect i p)
  · intro p _
    rw [reflect_coeff,reflect_out,hf]
    simp only [Free.flip,ite_true,ite_eq_right hij,← mul_sub,← mul_add,paired,mul_zero]
  · intro p _ hn he
    have hv := reflect_out (A := A) (d := d) i p
    rw [he] at hv
    have hz := congrFun hv i
    simp only [Free.flip,ite_true] at hz
    have h₀ : output A d p i = 0 := by omega
    exact hn (by simp [h₀,full,unpaired])
  · intro p hp
    exact (reflect_mem _ _).mpr hp
  · intro p _
    exact reflect_invol _ _


theorem unpaired_support {M b Y D : ℕ} {t : R} {z : Rˣ} {L w : ℤ}
    (ht : t^(M+1) = 0) (hY : 0 < Y) (hb : b ≤ Y) (hc : M ≤ D*Y^2)
    (hn : unpaired t z b L w ≠ 0) :
    L.natAbs ≤ Y*(2*Slope.slack 1 D+1) ∧
    w.natAbs ≤ Y^2*(2*Slope.slack 1 D+1) := by
  unfold unpaired geomPiece at hn
  split at hn
  next h =>
    split at hn
    next h₀ =>
      have hl : Duplication.degree (halfIndex L) ≤ M := by
        by_contra! he
        apply hn
        rw [Boxes.B_quadratic]
        have hz := pow_eq_zero_of_le he ht
        unfold Duplication.degree at hz
        rw [hz,mul_zero,zero_mul]
      have hh : (halfIndex L).natAbs ≤ Y*(4*D+3) := by
        have hsq : (halfIndex L).natAbs^2 ≤ 4*M+1 := by
          rw [← Int.natAbs_pow,← Int.ofNat_le,Int.natAbs_of_nonneg (sq_nonneg _)]
          have ht' := Duplication.twice_degree (halfIndex L)
          zify at hl
          push_cast
          nlinarith [sq_nonneg (halfIndex L-1)]
        by_contra! hbig
        have hs := Nat.pow_lt_pow_left hbig (by decide : 2 ≠ 0)
        rw [mul_pow] at hs
        have hd : 4*D+1 ≤ (4*D+3)^2 := by nlinarith
        nlinarith [Nat.mul_le_mul_left (Y^2) hd]
      have he : L = 2*halfIndex L - 1 := by unfold halfIndex; omega
      unfold Slope.slack
      constructor
      · rw [show Y*(2*(1+4*D+2)+1) = 2*(Y*(4*D+3))+Y by ring]; omega
      · have hn₁ : (halfIndex L).natAbs ≤ Y * (1+4*D+2) := by rw [show 1+4*D+2 = 4*D+3 by omega]; exact hh
        rw [← Int.ofNat_le,Int.natCast_natAbs,abs_le]
        have hm := Nat.mul_le_mul hb hn₁
        zify at hm hb hY
        rw [abs_eq_max_neg] at hm
        push_cast
        have hh₁ := mul_le_mul_of_nonneg_left (le_max_left (halfIndex L) (-halfIndex L)) (Int.natCast_nonneg b)
        have hh₂ := mul_le_mul_of_nonneg_left (le_max_right (halfIndex L) (-halfIndex L)) (Int.natCast_nonneg b)
        constructor <;> nlinarith [h.2]
    · contradiction
  · contradiction

end ECSolve.FineDigits.Signed
