import ECSolve.PrimaryField
import Mathlib.Data.Nat.Prime.Basic

/-!
# Splitting an annihilator without factoring it

Remove all factors of two, then all factors of the characteristic p.
Running the second pass even at p = 2 leaves its power equal to one.
Each pass uses at most the binary length of the dividend many divisions.
-/

namespace ECSolve.Primary

open ECSolve.TraceCRT.BinaryPT

variable {l p n k : ℕ}

/-- Both the exponent so far and the current quotient are explicit. -/
def stripLoop (l n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,n)
  | k+1 =>
    let s := stripLoop l n k
    if s.2 % l = 0 then (s.1+1,s.2/l) else s

def strip (l n : ℕ) : ℕ × ℕ := stripLoop l n n.size

theorem stripLoop_bounds (l n k : ℕ) :
    (stripLoop l n k).1 ≤ k ∧ (stripLoop l n k).2 ≤ n := by
  induction k with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ k ih =>
    rw [stripLoop]
    (try dsimp only); split
    · exact ⟨Nat.succ_le_succ ih.1,(Nat.div_le_self _ _).trans ih.2⟩
    exact ⟨ih.1.trans k.le_succ,ih.2⟩

theorem stripLoop_spec (l n k : ℕ) :
    let s := stripLoop l n k
    l^s.1 * s.2 = n ∧ (s.1 = k ∨ ¬l ∣ s.2) := by
  induction k with
  | zero => simp [stripLoop]
  | succ k ih =>
    dsimp only at ih ⊢
    rw [stripLoop]
    (try dsimp only); split
    next hd =>
      have hv := Nat.dvd_iff_mod_eq_zero.mpr hd
      exact ⟨by simpa only [pow_succ,Nat.mul_assoc,Nat.mul_div_cancel' hv] using ih.1,
        Or.inl (congrArg Nat.succ (ih.2.resolve_right (not_not.mpr hv)))⟩
    next hd => exact ⟨ih.1,.inr (mt Nat.dvd_iff_mod_eq_zero.mp hd)⟩

theorem strip_spec (hl : l.Prime) (hn : 0 < n) :
    let s := strip l n
    l^s.1 * s.2 = n ∧ 0 < s.2 ∧ Nat.Coprime l s.2 := by
  obtain ⟨he,hk⟩ := stripLoop_spec l n n.size
  have hd : 0 < (strip l n).2 := Nat.pos_of_dvd_of_pos ⟨_,(Nat.mul_comm _ _).trans he |>.symm⟩ hn
  refine ⟨he,hd,hl.coprime_iff_not_dvd.mpr ?_⟩
  intro hv
  have hz := hk.resolve_right (not_not.mpr hv)
  rw [hz] at he
  have hle : l^n.size ≤ n := Nat.le_of_dvd hn ⟨_,he.symm⟩
  exact (Nat.lt_size_self n).not_ge ((Nat.pow_le_pow_left hl.two_le _).trans hle)

theorem strip_bound (l n : ℕ) : (strip l n).1 ≤ n.size ∧ (strip l n).2 ≤ n :=
  stripLoop_bounds ..

/-- The two exponents and the remaining odd annihilator, in that order. -/
def splitOrder (p n : ℕ) : ℕ × ℕ × ℕ :=
  let u := strip 2 n
  (u.1,strip p u.2)

structure Split (p n a b m : ℕ) : Prop where
  product : 2^a * p^b * m = n
  positive : 0 < m
  odd : Odd m
  primeFree : Nat.Coprime p m
  ab : Nat.Coprime (2^a) (p^b)
  am : Nat.Coprime (2^a) m
  bm : Nat.Coprime (p^b) m

theorem split_spec (hp : p.Prime) (hn : 0 < n) :
    let u := splitOrder p n
    Split p n u.1 u.2.1 u.2.2 := by
  obtain ⟨e₁,h₁,c₁⟩ := strip_spec Nat.prime_two hn
  obtain ⟨e₂,h₂,c₂⟩ := strip_spec hp h₁
  rw [← e₂] at c₁
  obtain ⟨c₃,c₄⟩ := Nat.coprime_mul_iff_right.mp c₁
  refine ⟨?_,h₂,c₄.odd_of_left,c₂,c₃.pow_left _,c₄.pow_left _,c₂.pow_left _⟩
  dsimp only [splitOrder]
  rw [Nat.mul_assoc,e₂,e₁]

theorem split_bound (p n : ℕ) :
    let u := splitOrder p n
    u.1 ≤ n.size ∧ u.2.1 ≤ n.size ∧ u.2.2 ≤ n := by
  have h := strip_bound 2 n
  have k := strip_bound p (strip 2 n).2
  exact ⟨h.1,k.1.trans (Nat.size_le_size h.2),k.2.trans h.2⟩

namespace Program

variable {I : Type} {X : I → Tree} {l n p : I → ℕ}

theorem strip (hl : P X l) (hn : P X n) : P X (fun i => Primary.strip (l i) (n i)) := by
  refine hn.size.loop hn.bitSize (fun i j => stripLoop (l i) (n i) j) ?_
    ((P.const X 0).pair hn) ?_
  · obtain ⟨d,hd⟩ := (hn.size.width.add hn.width).succ
    refine ⟨d,fun i j hj => le_trans ?_ (hd i)⟩
    have hb := stripLoop_bounds (l i) (n i) j
    exact Nat.succ_le_succ (Nat.add_le_add (Nat.succ_le_succ (Nat.size_le_size (hb.1.trans hj)))
      (Nat.succ_le_succ (Nat.size_le_size hb.2)))
  intro J Y σ s j _ _ hu
  have hd := hl.pull s
  exact ((hu.snd.nmod hd).eq (P.const Y 0)).ite (hu.fst.succ.pair (hu.snd.ndiv hd)) hu

theorem splitOrder (hp : P X p) (hn : P X n) :
    P X (fun i => Primary.splitOrder (p i) (n i)) :=
  let u := strip (P.const X 2) hn
  u.fst.pair (strip hp u.snd)

end Program
end ECSolve.Primary
