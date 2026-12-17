import ECSolve.PaperQuotientSplitBall
import ECSolve.PaperNewtonNode

namespace ECSolve.FineDigits.Slope
open ECIdentity Joint Finset Duplication ShortBox.Lifted
variable {A H g h k n d V : ℕ}

theorem deg_square (l : ℤ) : degree l ≤ l.natAbs^2 := by
  rw [← Int.natAbs_pow,← Int.ofNat_le,Int.natAbs_of_nonneg (sq_nonneg _)]
  have h := twice_degree l
  rcases le_or_gt 0 l with hl|hl
  · nlinarith
  · nlinarith [show l ≤ -1 by omega]

def exponentLimit (A H g h k V : ℕ) :=
  ((A^2+1)^g)^2 * ((h+k)*(2*(V.sqrt + carry A H)+3)^2)

theorem shell_exponent (ha : 0 < A) {s : Mode k} {u : Fin k → Fin (g+2)}
    {p : Point n d h k} {z : Axis h k → ℤ}
    (hz : ∀ i, Chain A H (depths s u i) (coordinate p i) (z i))
    (ht : ∑ i, (z i)^2 ≤ (V:ℤ)) :
    ExplicitPowers.T s p ≤ exponentLimit A H g h k V := by
  let Y := (A^2+1)^g
  let L := V.sqrt + carry A H
  have hy : 1 ≤ Y := Nat.pow_pos (by omega)
  have hl (i) (hi : depths s u i ≤ g) : (coordinate p i).natAbs ≤ Y*L :=
    (from_ball ha hz ht i).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hi))
  have ho (i : Fin h) : degree (p.2.1 i) ≤ Y^2*(2*L+3)^2 := by
    apply (deg_square _).trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left ((hl (.inl i) le_rfl).trans (Nat.mul_le_mul_left _ (by omega))) _
  have hq (j : Fin k) : tExp (s j) (p.2.2 j) ≤ Y^2*(2*L+3)^2 := by
    let x := p.2.2 j
    have hd : lowDepth g (s j) (u j) ≤ g := by unfold lowDepth; split <;> omega
    have h1 : x.1.natAbs ≤ Y*L := hl (.inr (j,0)) le_rfl
    have h2 : x.2.1 ≤ Y*L := hl (.inr (j,1)) hd
    rw [tExp]
    split
    · apply (deg_square _).trans
      rw [Int.natAbs_neg,← mul_pow]
      apply Nat.pow_le_pow_left
      change (jIndex (s j) x).natAbs ≤ _
      unfold jIndex
      rw [mul_add,mul_left_comm]
      omega
    · have h3 : x.2.1*x.2.2 ≤ Y^2*L^2 := by
        have hp := product_bound (g := g) ha hz ht (.inr (j,1)) (.inr (j,2))
          (by change lowDepth g (s j) (u j) + (2*g-lowDepth g (s j) (u j)) ≤ _; omega)
        rw [Int.natAbs_mul] at hp
        exact hp
      have ha1 := (deg_square _).trans (Nat.pow_le_pow_left h1 2)
      have ha2 := deg_square (-(x.2.1:ℤ))
      rw [Int.natAbs_neg,Int.natAbs_natCast] at ha2
      have ha3 := ha2.trans (Nat.pow_le_pow_left h2 2)
      apply (Nat.add_le_add (Nat.add_le_add ha1 ha3) h3).trans
      rw [mul_pow]
      nlinarith [Nat.mul_le_mul_left (Y^2) (show 3*L^2 ≤ (2*L+3)^2 by nlinarith)]
  apply (Nat.add_le_add (sum_le_sum (fun i _ => ho i)) (sum_le_sum (fun j _ => hq j))).trans
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  unfold exponentLimit
  change _ ≤ Y^2*((h+k)*(2*L+3)^2)
  exact le_of_eq (by ring)
end ECSolve.FineDigits.Slope
