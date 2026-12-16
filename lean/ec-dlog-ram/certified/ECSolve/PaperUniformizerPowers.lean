import ECSolve.PaperNewtonNode
import ECSolve.PaperUniformizerPreparation

/-! Counted Newton bases from a unit jet and a signed integer. Share
each binary half power, and compute the inverse of the resulting jet
before either polynomial is evaluated in the scalar field. -/
namespace ECSolve.Jet.Cell
open PowerSeries
variable {K : Type*} [Field K] {M : ℕ} {x : Cell K M} {f : K⟦X⟧}

def binary (x : Cell K M) : ℕ → ℕ → Cell K M
  | 0,_ => lit M 1
  | b+1,n =>
    let t := binary x b (n/2)
    let y := t.reg.mul t.reg
    let z := if n%2 = 0 then y else y.mul x
    (z.charge t.cost).tick

theorem Rep.binary (h : x.Rep f) (b n : ℕ) (hn : n < 2^b) :
    (x.binary b n).Rep (f^n) := by
  induction b generalizing n with
  | zero =>
    rw [pow_zero] at hn
    rw [show n = 0 by omega,pow_zero]
    exact rep_one _ _
  | succ b ih =>
    rw [pow_succ] at hn
    have ht := ih (n/2) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hn)
    rw [Cell.binary]
    dsimp only
    apply Rep.tick
    apply Rep.charge
    split
    next he =>
      rw [show f^n = f^(n/2)*f^(n/2) by rw [← pow_add]; congr 1; omega]
      exact ht.reg.mul ht.reg
    next he =>
      rw [show f^n = f^(n/2)*f^(n/2)*f by rw [← pow_add,← pow_succ]; congr 1; omega]
      exact (ht.reg.mul ht.reg).mul h

theorem binary_bound (h : x.Bound 1) (b n : ℕ) : (x.binary b n).Bound (1+6*b) := by
  induction b generalizing n with
  | zero => exact bound_lit _ _
  | succ b ih =>
    have ht := ih (n/2)
    have hy := bound_reg (x.binary b (n/2))
    rw [binary]
    dsimp only
    split
    · exact (((hy.mul hy).charge (m := 1+6*b) ht).tick).weaken (by omega)
    · exact ((((hy.mul hy).mul h).charge (m := 1+6*b) ht).tick).weaken (by omega)

end ECSolve.Jet.Cell

namespace ECSolve.FineDigits.Newton
open TraceRead Jet Expand.Dense
variable {K : Type*} [Field K] {M n : ℕ} {U : (PowerSeries K)ˣ} {xs : List K}

abbrev Pair (K : Type*) := List K × List K

def powers (M : ℕ) (xs : List K) (c : ℤ) : Run (Pair K) :=
  let t := (Cell.load M xs).binary (c.natAbs.log2+1) c.natAbs
  let y := t.reg.inverse
  ⟨if c < 0 then (y.val,t.val) else (t.val,y.val),t.cost+y.cost+16⟩

def powerWork (M b : ℕ) :=
  (1+6*(b+1))*rate M + (1+8*(M+1))*rate M + 16

theorem powers_cost (M : ℕ) (xs : List K) (c : ℤ) {b : ℕ} (hb : c.natAbs.log2 ≤ b) :
    (powers M xs c).cost ≤ powerWork M b := by
  have h := Cell.binary_bound (Cell.bound_load M xs) (c.natAbs.log2+1) c.natAbs
  exact Nat.add_le_add_right (Nat.add_le_add (h.weaken (by omega : 1+6*(c.natAbs.log2+1) ≤
    1+6*(b+1))) (Cell.bound_reg _).inverse) _

theorem powers_size (M : ℕ) (xs : List K) (c : ℤ) :
    (powers M xs c).val.1.length ≤ M+1 ∧ (powers M xs c).val.2.length ≤ M+1 := by
  unfold powers
  dsimp only
  split <;> exact ⟨Cell.small _,Cell.small _⟩

theorem powers_eq (h : Dense.decode xs = PowerSeries.trunc (M+1) U.val) (c : ℤ) :
    Dense.decode (powers M xs c).val.1 = PowerSeries.trunc (M+1) (U^c).val ∧
    Dense.decode (powers M xs c).val.2 = PowerSeries.trunc (M+1) ((U^c)⁻¹).val := by
  have hx : (Cell.load M xs).Rep U.val := by
    apply (Cell.rep_load _ _).congr
    rw [h]
    exact (ECIdentity.Flatten.cut_iff_trunc _ _ _).mpr (PowerSeries.trunc_trunc_of_le _ le_rfl)
  have ht := hx.binary _ _ (Nat.lt_log2_self (n := c.natAbs))
  rw [← Units.val_pow_eq_pow_val] at ht
  have hy := ht.reg.unit_inverse
  unfold powers
  dsimp only
  cases c with
  | ofNat l =>
    rw [Int.ofNat_eq_natCast,ite_eq_right (by omega),zpow_natCast]
    exact ⟨ht.decode,hy.decode⟩
  | negSucc l =>
    rw [ite_eq_left (by omega),zpow_negSucc,inv_inv]
    exact ⟨hy.decode,ht.decode⟩

def specialize (z : K) (p : Pair K) : Run (K × K) :=
  let x := horner z p.1
  let y := horner z p.2
  ⟨(x.val,y.val),x.cost+y.cost+3⟩

theorem specialize_cost (z : K) (M : ℕ) (xs : List K) (c : ℤ) :
    (specialize z (powers M xs c).val).cost ≤ 14*(M+1)+7 := by
  obtain ⟨ha,hb⟩ := powers_size M xs c
  simp only [specialize,horner_cost]
  omega

theorem specialize_eq (h : Dense.decode xs = PowerSeries.trunc (M+1) U.val)
    (z : K) (v : (Fin n → ℤ) → ℤ) (i : Index n) :
    (specialize z (powers M xs (coeff v i)).val).val =
      (base z M U v i,dual z M U v i) := by
  simp only [specialize,horner_val,(powers_eq h _).1,(powers_eq h _).2,base,dual]

end ECSolve.FineDigits.Newton
