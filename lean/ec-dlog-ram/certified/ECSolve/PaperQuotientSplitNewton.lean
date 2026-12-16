import ECSolve.PaperQuotientSplitDirect
import ECSolve.PaperUniformizerOrder

noncomputable section
namespace ECSolve.FineDigits.Signed.Compress
open ECIdentity Primary ShortBox Teich Uniqueness Finset Polynomial Newton
variable (B : Presentation) (N M : ℕ) {n : ℕ}

abbrev Bi := Polynomial (Polynomial ℤ)
abbrev J := Jet (RingAt B N) M

def project : Bi →+* J B N M :=
  (cut _ M).comp (Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom (proj B N)))

theorem project_coeff (P : Bi) (i : Fin (M+1)) :
    proj B N (P.coeff i.val) = jetCoeff B i (project B N M P) := by
  have he := (cut_eq M _ _).mp (cut_repr M (project B N M P)) i.val i.isLt
  change PowerSeries.coeff i.val (reprSeries M (project B N M P)) =
    PowerSeries.coeff i.val (P.map (proj B N) : PowerSeries (RingAt B N)) at he
  rw [Polynomial.coeff_coe,coeff_map] at he
  exact he.symm

def encode (x : J B N M) : Bi :=
  PowerSeries.trunc (M+1) (PowerSeries.mk fun i =>
    reprPoly B N (PowerSeries.coeff i (reprSeries M x)))

theorem project_encode (x : J B N M) : project B N M (encode B N M x) = x := by
  trans cut _ M (reprSeries M x)
  · change cut _ M (((encode B N M x).map (proj B N)) : PowerSeries (RingAt B N)) = _
    apply (cut_eq M _ _).mpr
    intro i hi
    rw [Polynomial.coeff_coe,coeff_map,encode,PowerSeries.coeff_trunc,ite_eq_left hi,
      PowerSeries.coeff_mk,proj_repr]
  exact cut_repr _ _

def packPower (L : ℕ) (U : (J B N M)ˣ) (v : (Fin n → ℤ) → ℤ) (x : Fin n → ℤ) : Bi :=
  ∏ i, encode B N M (U ^ Newton.coeff v i).val ^ (basis x i + (L^2+2:ℕ)).toNat *
    encode B N M ((U ^ Newton.coeff v i)⁻¹).val ^ (L^2+2)

theorem packPower_eq {L : ℕ} (U : (J B N M)ˣ) {v : (Fin n → ℤ) → ℤ}
    (hv : Joint.Poly id 2 v) {x : Fin n → ℤ} (hx : ∀ i, (x i).natAbs ≤ L) :
    project B N M (packPower B N M L U v x) = (U^v x).val := by
  have he (i : Index n) :
      (U^Newton.coeff v i).val ^ (basis x i + (L^2+2:ℕ)).toNat *
      ((U ^ Newton.coeff v i)⁻¹).val ^ (L^2+2) =
      (U^(Newton.coeff v i * basis x i)).val := by
    have hi := basis_bound hx i
    rw [← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,← Units.val_mul,
      ← zpow_natCast,Int.toNat_of_nonneg (by omega),zpow_add,zpow_natCast,
      mul_assoc,inv_pow,mul_inv_cancel,mul_one,zpow_mul]
  simp only [packPower,map_prod,map_mul,map_pow,project_encode,he]
  rw [← formula hv x]
  generalize (univ : Finset (Index n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi,sum_insert hi,zpow_add,Units.val_mul,ih]


open ExplicitPowers Joint
attribute [local instance] Pullback.colOrder
variable {a : ℕ}

theorem lift_shift (s : ℕ) (V : (PowerSeries B.K)ˣ) :
    cut _ M (series B N (PowerSeries.X^s * V.val)) =
      project B N M X ^ s * (unitJet B N M V).val := by
  have he : series B N (PowerSeries.X^s * V.val) = PowerSeries.X^s * series B N V.val := by
    ext i
    simp only [series,PowerSeries.coeff_mk,PowerSeries.coeff_X_pow_mul']
    split <;> simp
  have hx : project B N M X = cut _ M PowerSeries.X := by simp [project]
  rw [he,hx,map_mul,map_pow]
  rfl

def vector (L s : ℕ) (V : (PowerSeries B.K)ˣ)
    (C : Inputs (J B N M) a)
    (F : Option (Edge.Tag a) → Formula n) (x : Fin n → ℤ) : Bi :=
  X^(s * ((F none).value x).toNat) *
    packPower B N M L (unitJet B N M V) (F none).value x *
    ∏ i, packPower B N M L (bases C i) (F (some i)).value x

theorem vector_eq {L : ℕ} (s : ℕ) (V : (PowerSeries B.K)ˣ)
    (C : Inputs (J B N M) a) (F : Option (Edge.Tag a) → Formula n)
    (hf : ∀ i, Formula.Degree 2 (F i))
    (x : Fin n → ℤ) (hx : ∀ i, (x i).natAbs ≤ L) (hd : 0 ≤ (F none).value x) :
    project B N M (vector B N M L s V C F x) =
      Formula.signedValue C (cut _ M (series B N (PowerSeries.X^s * V.val))) F x := by
  simp only [vector,map_mul,map_pow,map_prod,packPower_eq B N M _ (hf _) hx,
    Formula.signedValue,lift_shift,mul_pow,← pow_mul,← Units.val_pow_eq_pow_val,
    mon,Boxes.zp]
  rw [← zpow_natCast,Int.toNat_of_nonneg (show 0 ≤ Formula.eval x (F none) from hd)]
  rfl

end ECSolve.FineDigits.Signed.Compress
