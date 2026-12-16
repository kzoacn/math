import ECSolve.PaperUniformizerLiftJet

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset TraceRead ECIdentity Uniqueness
variable (B : Presentation) (N M : ℕ) {q : ℕ}

def geom (q M : ℕ) (x : Buffer) : ℕ → Buffer
  | 0 => unit
  | n+1 => addJet B.degree q M (mulJet B q M x (geom q M x n)) unit

def inverse (q M : ℕ) (u : Buffer) (c : Word) :=
  let a := const c
  let x := addJet B.degree q M unit (negJet B.degree q M (mulJet B q M u a))
  mulJet B q M (geom B q M x M) a

variable (hq : q = precision B N)
include hq

theorem geom_eq (x : Buffer) (n : ℕ) :
    readJet B N M (geom B q M x n) = ∑ i ∈ range (n+1), readJet B N M x ^ i := by
  induction n with
  | zero => simp [geom,unit_eq]
  | succ n ih =>
    rw [geom,addJet_eq B N M hq,mulJet_eq B N M hq,unit_eq,ih,
      sum_range_succ' _ (n+1),mul_sum,pow_zero]
    simp only [pow_succ']

theorem inverse_eq (u : Buffer) (c : Word) (V : (PowerSeries B.K)ˣ)
    (hu : readJet B N M u = (unitJet B N M V).val)
    (hc : value B N c = lift B N (PowerSeries.constantCoeff V.val)⁻¹) :
    readJet B N M (inverse B q M u c) = ((unitJet B N M V)⁻¹).val := by
  let t := series B N V.val
  let v := (unitJet B N M V).val
  let a := PowerSeries.C (value B N c)
  have hv : v = cut _ M t := rfl
  have hn : PowerSeries.constantCoeff (1 - t*a) = 0 := by
    have hz := (V.isUnit.map PowerSeries.constantCoeff).ne_zero
    unfold a t
    rw [map_sub,map_one,map_mul,PowerSeries.constantCoeff_C,hc,series,
      PowerSeries.constantCoeff_mk,PowerSeries.coeff_zero_eq_constantCoeff,← map_mul,
      mul_inv_cancel₀ hz,map_one,sub_self]
  have hx : (1 - v*cut _ M a)^(M+1) = 0 := by
    simpa only [hv,map_sub,map_one,map_mul] using cut_nilpotent _ hn M
  unfold inverse
  dsimp only
  rw [mulJet_eq B N M hq,geom_eq B N M hq,addJet_eq B N M hq,unit_eq,
    negJet_eq B N M hq,mulJet_eq B N M hq,hu,const_eq,← sub_eq_add_neg]
  apply Units.eq_inv_of_mul_eq_one_left
  have hh := geom_sum_mul_neg (1-v*cut _ M a) (M+1)
  rw [hx,sub_zero,sub_sub_cancel] at hh
  rw [← mul_assoc,mul_comm v,mul_assoc]
  exact hh

def pair (q e M : ℕ) (x : ℕ → B.K) (c : ℤ) :=
  let u := liftJet B q e M x
  let v := inverse B q M u (liftWord B q e (x 0)⁻¹)
  let f := powJet B q M u (c.natAbs.log2+1) c.natAbs
  let g := powJet B q M v (c.natAbs.log2+1) c.natAbs
  if c < 0 then (g,f) else (f,g)

theorem pair_eq (x : ℕ → B.K) (c : ℤ) {V : (PowerSeries B.K)ˣ}
    (hx : ∀ i < M+1, x i = PowerSeries.coeff i V.val) :
    let p := pair B q (B.p^(height B N)) M x c
    readJet B N M p.1 = (unitJet B N M V ^ c).val ∧
    readJet B N M p.2 = ((unitJet B N M V ^ c)⁻¹).val := by
  have hu := liftJet_eq B N M hq x hx
  have hc : value B N (liftWord B q (B.p^(height B N)) (x 0)⁻¹) =
      lift B N (PowerSeries.constantCoeff V.val)⁻¹ := by
    rw [lift_value B N hq,hx 0 (by omega),PowerSeries.coeff_zero_eq_constantCoeff]
  have hi := inverse_eq B N M hq _ _ V hu hc
  simp only [pair]
  split
  · simp only [powJet_eq B N M hq _ _ _ Nat.lt_log2_self,hu,hi,← Units.val_pow_eq_pow_val,
      inv_zpow,← zpow_natCast,show (c.natAbs:ℤ) = -c by omega,zpow_neg,inv_inv,and_self]
  · simp only [powJet_eq B N M hq _ _ _ Nat.lt_log2_self,hu,hi,← Units.val_pow_eq_pow_val,
      inv_zpow,← zpow_natCast,show (c.natAbs:ℤ) = c by omega,and_self]

end ECSolve.ShortBox.Teich.RAM
