import ECSolve.PaperQuotientSplitNewtonTable
import ECSolve.PaperNewtonFactors

noncomputable section
namespace ECSolve.FineDigits.Signed.Compress
open ECIdentity Primary ShortBox Teich Uniqueness Finset Polynomial Newton Joint Digits
variable (B : Presentation) (N M : ℕ) {n a : ℕ} {K : Type*} [Field K]
  (f : Polynomial ℤ →+* K) (y : K)

def oneSide (U : (J B N M)ˣ) (v : (Fin n → ℤ) → ℤ) (i : Index n) :=
  eval₂ f y (encode B N M (U^Newton.coeff v i).val)

def otherSide (U : (J B N M)ˣ) (v : (Fin n → ℤ) → ℤ) (i : Index n) :=
  eval₂ f y (encode B N M ((U^Newton.coeff v i)⁻¹).val)

theorem pack_eval (L : ℕ) (U : (J B N M)ˣ) (v : (Fin n → ℤ) → ℤ) (x : Fin n → ℤ) :
    eval₂RingHom f y (packPower B N M L U v x) =
      scalar (L^2+2) (oneSide B N M f y U v) (otherSide B N M f y U v) x := by
  simp only [packPower,map_prod,map_mul,map_pow,coe_eval₂RingHom,scalar,oneSide,otherSide]

attribute [local instance] Pullback.colOrder
variable (s : ℕ) (V : (PowerSeries B.K)ˣ) (C : Inputs (J B N M) a)
  (F : Option (Edge.Tag a) → Formula n)

def factors (i : Slot (Col a) (Edge.labelCount a) n) : K :=
  match i.1 with
  | none => Newton.pair (fun j => y^((s:ℤ)*Newton.coeff (F none).value j))
      (fun j => (y^((s:ℤ)*Newton.coeff (F none).value j))⁻¹) i.2
  | some none => Newton.pair (oneSide B N M f y (unitJet B N M V) (F none).value)
      (otherSide B N M f y (unitJet B N M V) (F none).value) i.2
  | some (some j) => Newton.pair (oneSide B N M f y (bases C j) (F (some j)).value)
      (otherSide B N M f y (bases C j) (F (some j)).value) i.2

theorem factor_eval (hy : y ≠ 0) (hf : ∀ i, Formula.Degree 2 (F i))
    {L : ℕ} (x : Fin n → ℤ) (hx : ∀ i, (x i).natAbs ≤ L) (hd : 0 ≤ (F none).value x) :
    eval₂RingHom f y (vector B N M L s V C F x) =
      ∏ i, factors B N M f y s V C F i ^ power L x i.2 := by
  rw [vector,map_mul,map_mul,map_pow,map_prod,Fintype.prod_prod_type,Fintype.prod_option,
    Fintype.prod_option]
  simp only [pack_eval,factors,pair_prod,← Newton.monomial hy s L (hf none) hx]
  rw [coe_eval₂RingHom,eval₂_X,← zpow_natCast,Nat.cast_mul,Int.toNat_of_nonneg hd,mul_assoc]

end ECSolve.FineDigits.Signed.Compress
