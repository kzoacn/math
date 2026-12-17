import ECSolve.PaperUniformizerCoeffDigits

namespace ECSolve.FineDigits.Newton.Formula
open ECIdentity Joint Digits Finset
attribute [local instance] Pullback.colOrder
variable {B a n Y d j : ℕ} {ha : 0 < a} {h : Col a → ℕ} {w : Word Y d}
  {v : Pullback.Forms B a}

def scalarBits (Y d B a : ℕ) :=
  20*d + 2*(Y.log2+1) + 2*(100*(a+1)^3*B^2)

private theorem coordBits {f : Col a → ℤ} (hf : (∑ i, |f i|) ≤ Pullback.Hbound B a)
    (Y d : ℕ) (i : Col a) : (f i).natAbs ≤ 2^scalarBits Y d B a := by
  have hi : |f i| ≤ Pullback.Hbound B a :=
    (single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans hf
  rw [← Int.natCast_natAbs,Pullback.Hbound,Int.ofNat_le] at hi
  apply hi.trans
  refine le_trans (b := scalarBits Y d B a) ?_ Nat.lt_two_pow_self.le
  unfold scalarBits
  omega

theorem external_bits (hv : RepresentsAll ha h w v) (hj : j < (schedule w).length)
    (i : Fin (Edge.labelCount a)) (z : Word B a) :
    (externalForm w j v 0 i z).natAbs ≤ 2^scalarBits Y d B a := by
  have hb := (Nat.zero_le _).trans_lt (z ⟨0,ha⟩).isLt
  have hd : 0 < d := by
    by_contra! he
    have : d = 0 := by omega
    subst d
    simp [schedule] at hj
  have hy := (Nat.zero_le _).trans_lt (w ⟨0,hd⟩).isLt
  have hp (i) (_ : i ∈ univ) : 0 ≤ budget Y d B ha i :=
    (abs_nonneg _).trans (total_budget hv z hj i)
  have hu := ((external_bound hv hj i z).trans (single_le_sum hp (mem_univ _))).trans
    (budget_sum d ha hb hy)
  rw [← Int.natCast_natAbs,Pullback.Hbound] at hu
  norm_cast at hu
  apply hu.trans
  rw [scalarBits,pow_add,pow_add,mul_comm 2 (Y.log2+1),pow_mul 2 (Y.log2+1),
    mul_comm 2 (100*_ * _),pow_mul 2 (100*_ * _) 2]
  exact Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le
    (Nat.pow_le_pow_left Nat.lt_log2_self.le _)) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

noncomputable section
def ordinaryDigits (hb : 2 < B) (w : Word Y d) (j : ℕ) (v : Pullback.Forms B a)
    (X : Fin a → Formula n) (i : Fin (Edge.ordinaryCount w j)) (u : Col a) :=
  affine hb (fun z => ordinaryForm w j v i z u) X

def quotientDigits (hb : 2 < B) (w : Word Y d) (j : ℕ) (v : Pullback.Forms B a)
    (X : Fin a → Formula n) (i : Fin (Edge.quotientCount w j)) (u : Col a) :=
  affine hb (fun z => quotientForm w j v i z u) X

def externalDigits (hb : 2 < B) (w : Word Y d) (j : ℕ) (v : Pullback.Forms B a)
    (X : Fin a → Formula n) (i : Fin (Edge.labelCount a)) :=
  quad hb (externalForm w j v 0 i) X

theorem digits_eval (hb : 2 < B) (hv : RepresentsAll ha h w v) (hj : j < (schedule w).length)
    (X : Fin a → Formula n) (x : Fin n → ℤ) (z : Word B a)
    (hx : ∀ i, eval x (X i) = digitsVec z i) :
    (∀ i u, eval x (ordinaryDigits hb w j v X i u) = ordinaryForm w j v i z u) ∧
    (∀ i u, eval x (quotientDigits hb w j v X i u) = quotientForm w j v i z u) ∧
    (∀ i, eval x (externalDigits hb w j v X i) = externalForm w j v 0 i z) :=
  ⟨fun i u => affine_eq hb (FineDigits.ordinary_affine hv j i u) X x z hx,
   fun i u => affine_eq hb (FineDigits.quotient_affine hv hj i u) X x z hx,
   fun i => quad_eq hb (external_poly hv hj 0 i) X x z hx⟩

theorem digits_weight (hb : 2 < B) (hv : RepresentsAll ha h w v) (hj : j < (schedule w).length)
    (X : Fin a → Formula n) {u : ℕ} (hx : ∀ i, (X i).weight ≤ u) (hu : scalarBits Y d B a ≤ u) :
    (∀ i r, (ordinaryDigits hb w j v X i r).weight ≤ affineWeight a u) ∧
    (∀ i r, (quotientDigits hb w j v X i r).weight ≤ affineWeight a u) ∧
    (∀ i, (externalDigits hb w j v X i).weight ≤ quadWeight a u) := by
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hu
  exact ⟨fun i r => affine_weight hb (fun z =>
      (coordBits (ordinary_bound hv j i z) Y d r).trans hh) X hx,
    fun i r => affine_weight hb (fun z =>
      (coordBits (quotient_bound hv hj i z) Y d r).trans hh) X hx,
    fun i => quad_weight hb (fun z => (external_bits hv hj i z).trans hh) X hx⟩

end
end ECSolve.FineDigits.Newton.Formula
