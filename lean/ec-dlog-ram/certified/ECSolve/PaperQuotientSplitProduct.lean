import ECSolve.PaperQuotientSplitSigned

namespace ECSolve.FineDigits.Signed
open ECIdentity Boxes Joint Scales Finset Digits
variable {R : Type*} [CommRing R] {M B g : ℕ} {t : R}

abbrev Pick (g : ℕ) := Option (Fin (g+1) × Bool)

def testSum (M B g : ℕ) (t : R) (z : Rˣ) (b : ℕ) : Pick g → R
  | none => ∑ l ∈ spanIdx M, ∑ w ∈ wide b M, geomPiece t z b l w
  | some (i,sign) =>
    let f := ∑ ν ∈ Icc (-(M:ℤ)) (M:ℤ), ∑ k ∈ Icc (-(M:ℤ)-1) (M:ℤ),
      half B M g (if sign then i.val else i.val+1) ν k (mono t z ν k)
    theta M t z b * (if sign then f else -f)

theorem four_sep (ht : t^(M+1) = 0) (hM : 0 < M) (z : Rˣ)
    {b : ℕ} (hb : 0 < b) (B g : ℕ) :
    fourBoxes M t z b = ∑ q : Pick g, testSum M B g t z b q := by
  rw [signed_four ht hM z hb B g,Fintype.sum_option,Fintype.sum_prod_type,sum_range]
  simp only [Fintype.sum_bool,testSum,ite_true,Bool.false_eq_true,ite_false,band,
    mul_sum,mul_add,sub_eq_add_neg,mul_neg,sum_add_distrib,sum_neg_distrib]

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {a k : ℕ}

def single (M B g : ℕ) (t : R) (A : Bases R ι a) (b : ℕ) (v : ι → ℤ) (q : Pick g) :=
  (quotientScale b v A.g A.U A.x A.y).val *
    ((A.lam⁻¹).val * testSum M B g t (argument v A.U) b q)

theorem quotient_sep (ht : t^(M+1) = 0) (hM : 0 < M) (A : Bases R ι a)
    (hl : A.lam.val = jacobi M t) {b : ℕ} (hb : 0 < b) (v : ι → ℤ) (B g : ℕ) :
    quotient ht A b v = ∑ q : Pick g, single M B g t A b v q := by
  have hq : normalized ht (argument v A.U) b =
      (A.lam⁻¹).val * fourBoxes M t (argument v A.U) b := by
    apply A.lam.isUnit.mul_right_cancel
    rw [mul_right_comm (A.lam⁻¹).val, Units.inv_mul, one_mul, hl, normalized_mul_jacobi]
  rw [quotient,hq,four_sep ht hM _ hb B g]
  simp only [single,mul_sum]

theorem product_sep (ht : t^(M+1) = 0) (hM : 0 < M) (A : Bases R ι a)
    (hl : A.lam.val = jacobi M t) (b : Fin k → ℕ) (hb : ∀ j, 0 < b j)
    (v : Fin k → ι → ℤ) (B g : ℕ) :
    ∏ j, quotient ht A (b j) (v j) =
      ∑ q : Fin k → Pick g, ∏ j, single M B g t A (b j) (v j) (q j) := by
  rw [← Fintype.prod_sum (fun j => single M B g t A (b j) (v j))]
  exact prod_congr rfl fun j _ => quotient_sep ht hM A hl (hb j) _ B g

theorem pick_bound {Y d j : ℕ} {w : Word Y d} (hj : j < (schedule w).length) (g : ℕ) :
    Fintype.card (Fin (Edge.quotientCount w j) → Pick g) ≤ (2*g+3)^d := by
  simp only [Pick,Fintype.card_fun,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,show (g+1)*2+1 = 2*g+3 by omega]
  exact Nat.pow_le_pow_right (by positivity) (Edge.counts hj).2.1

open ECIdentity.Uniqueness (cut)
open Expand
attribute [local instance] Pullback.colOrder

variable {Y d n : ℕ} {L : Type*} [Field L] (T : Family.Data (Col a) L)
  (c : Edge.Label a → Lˣ) (ε : Degree.Signs a) (w : Word Y d)
  (v : Pullback.Forms n a) (u : Word n a)

theorem branch_sep (hY : Odd Y) (hM : 0 < M) (B g : ℕ) :
    let t := ((T.path ε).main (T.seed ε)).t
    let A := branchBases (T.path ε) (T.seed ε) c
    let t' := cut L M t
    let A' := Flatten.mapBases (cut L M) A
    cut L M ((heightPrefix T c w v u).2 ε) =
      ∑ l : Fin a, ∑ j : Edge.Step w, ∑ x ∈ box u l,
        (∏ i, ordinary M t' A' (ordinaryForm w j.val v i x)) *
        (∑ q : Fin (Edge.quotientCount w j.val) → Pick g, ∏ i,
          single M B g t' A' (Edge.multiplier w j.val i) (quotientForm w j.val v i x) (q i)) *
        Joint.external A' (fun i => externalForm w j.val v 0 i x) := by
  intro t A t' A'
  have ht := ((T.path ε).main (T.seed ε)).ht
  have hl := path_lam (T.path ε) (T.seed ε) (liftUnits c ∘ Edge.label a)
  rw [branch T c w hY,← prefixList_original,prefixList]
  simp only [map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [← map_sum]
  change cut L M (Flatten.weightedSeries t A (Edge.multiplier w j.val)
    (ordinaryForm w j.val v) (quotientForm w j.val v) (externalForm w j.val v 0) u l) = _
  rw [Flatten.cut_weightedSeries ht,Flatten.weighted]
  refine sum_congr rfl fun x _ => ?_
  have hb (i) : 0 < Edge.multiplier w j.val i := (Edge.multiplier_bounds hY j.isLt i).1
  rw [product_sep _ hM _ (Flatten.cut_lam ht A hl M) _ hb _ B g]

end ECSolve.FineDigits.Signed
