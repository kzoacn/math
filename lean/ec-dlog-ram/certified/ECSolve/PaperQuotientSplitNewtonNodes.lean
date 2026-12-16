import ECSolve.PaperQuotientSplitNewtonScalar
import ECSolve.PaperQuotientSplitOuterDegree

noncomputable section
namespace ECSolve.FineDigits.Signed.Compress
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Uniqueness Newton Joint Digits Polynomial
attribute [local instance] Pullback.colOrder
variable (B : Presentation) (N M : ℕ) {n a : ℕ}

def atNode (y : RingAt B N) (U : J B N M) :=
  eval₂ (proj B N) y (encode B N M U)

def choose {R : Type*} (f g : Index n → R) (i : Index n × Bool) :=
  if i.2 then f i.1 else g i.1

def pairAt (y : RingAt B N) (U : (J B N M)ˣ) (v : (Fin n → ℤ) → ℤ) :=
  choose (fun i => atNode B N M y (U^Newton.coeff v i).val)
    (fun i => atNode B N M y ((U^Newton.coeff v i)⁻¹).val)

theorem pair_eq (L : ℕ) (y : RingAt B N) (U : (J B N M)ˣ) (v : (Fin n → ℤ) → ℤ)
    (x : Fin n → ℤ) :
    (∏ i, pairAt B N M y U v i ^ power L x i) =
      eval₂RingHom (proj B N) y (packPower B N M L U v x) := by
  simp only [pairAt,choose,atNode,power,Fintype.prod_prod_type,Fintype.prod_bool,
    ite_true,Bool.false_eq_true,ite_false,packPower,map_prod,map_mul,map_pow,coe_eval₂RingHom]

def monPair (y : (RingAt B N)ˣ) (s : ℕ) (v : (Fin n → ℤ) → ℤ) :=
  choose (fun i => (y^((s:ℤ)*Newton.coeff v i)).val)
    (fun i => ((y^((s:ℤ)*Newton.coeff v i))⁻¹).val)

theorem mon_eq (y : (RingAt B N)ˣ) (s : ℕ) (v : (Fin n → ℤ) → ℤ)
    (hv : Poly id 2 v) {L : ℕ} (x : Fin n → ℤ)
    (hx : ∀ i, (x i).natAbs ≤ L) (hd : 0 ≤ v x) :
    (∏ i, monPair B N y s v i ^ power L x i) = y.val ^ (s*(v x).toNat) := by
  have he (i : Index n) :
      (y^((s:ℤ)*Newton.coeff v i)).val ^ (basis x i + (L^2+2:ℕ)).toNat *
      ((y^((s:ℤ)*Newton.coeff v i))⁻¹).val ^ (L^2+2) =
      (y^((s:ℤ)*(Newton.coeff v i * basis x i))).val := by
    have hi := basis_bound hx i
    rw [← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,← Units.val_mul,
      ← zpow_natCast,Int.toNat_of_nonneg (by omega),zpow_add,zpow_natCast,
      mul_assoc,inv_pow,mul_inv_cancel,mul_one,← mul_assoc,← zpow_mul]
  simp only [Fintype.prod_prod_type,Fintype.prod_bool,monPair,choose,power,ite_true,
    Bool.false_eq_true,ite_false,he]
  rw [← Units.val_pow_eq_pow_val,← zpow_natCast,Nat.cast_mul,Int.toNat_of_nonneg hd,
    ← formula hv x,mul_sum]
  generalize (univ : Finset (Index n)) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [prod_insert hi,sum_insert hi,zpow_add,Units.val_mul,ih]


variable (s : ℕ) (V : (PowerSeries B.K)ˣ) (C : Inputs (J B N M) a)
  (F : Option (Edge.Tag a) → Formula n)

def nodeBases (y : (RingAt B N)ˣ) (i : Slot (Col a) (Edge.labelCount a) n) :=
  match i.1 with
  | none => monPair B N y s (F none).value i.2
  | some none => pairAt B N M y.val (unitJet B N M V) (F none).value i.2
  | some (some j) => pairAt B N M y.val (bases C j) (F (some j)).value i.2

theorem node_eval (y : (RingAt B N)ˣ) (hf : ∀ i, Formula.Degree 2 (F i))
    {L : ℕ} (x : Fin n → ℤ) (hx : ∀ i, (x i).natAbs ≤ L) (hd : 0 ≤ (F none).value x) :
    eval₂RingHom (proj B N) y.val (vector B N M L s V C F x) =
      ∏ i, nodeBases B N M s V C F y i ^ power L x i.2 := by
  rw [vector,map_mul,map_mul,map_pow,map_prod,Fintype.prod_prod_type,Fintype.prod_option,
    Fintype.prod_option]
  simp only [nodeBases,pair_eq,mon_eq B N y s _ (hf none) _ hx hd,mul_assoc]
  rw [coe_eval₂RingHom,eval₂_X]

def nodePoly (y : (RingAt B N)ˣ) (L : ℕ) (x : Fin n → ℤ) :=
  ∏ i, reprPoly B N (nodeBases B N M s V C F y i) ^ power L x i.2

theorem proj_nodePoly (y : (RingAt B N)ˣ) (hf : ∀ i, Formula.Degree 2 (F i))
    {L : ℕ} (x : Fin n → ℤ) (hx : ∀ i, (x i).natAbs ≤ L) (hd : 0 ≤ (F none).value x) :
    proj B N (nodePoly B N M s V C F y L x) =
      eval₂RingHom (proj B N) y.val (vector B N M L s V C F x) := by
  rw [node_eval _ _ _ _ _ _ _ _ hf _ hx hd]
  simp only [nodePoly,map_prod,map_pow,proj_repr]

def massBound (a n L : ℕ) := Newton.limit (Col a) (Edge.labelCount a) n L

theorem node_small (y : (RingAt B N)ˣ)
    {L : ℕ} (x : Fin n → ℤ) (hx : ∀ i, (x i).natAbs ≤ L) :
    let P := nodePoly B N M s V C F y L x
    P.natDegree ≤ massBound a n L * (B.degree-1) ∧
    Reassembly.size P ≤ (B.degree*precision B N)^massBound a n L := by
  intro P
  have he : ∑ i : Slot (Col a) (Edge.labelCount a) n, power L x i.2 ≤ massBound a n L :=
    Newton.mass hx
  constructor
  · refine (natDegree_prod_le _ _).trans ?_
    apply le_trans _ (Nat.mul_le_mul_right _ he)
    rw [sum_mul]
    exact sum_le_sum fun i _ => natDegree_pow_le.trans
      (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (compact_degree _ _ _)))
  · refine (Reassembly.size_prod _ _).trans ?_
    have hp := Nat.mul_pos B.degree_pos (prec_pos B N)
    apply le_trans _ (Nat.pow_le_pow_right hp he)
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun i _ => (Reassembly.size_pow _ _).trans
      (Nat.pow_le_pow_left (compact_size _ _ _) _))

end ECSolve.FineDigits.Signed.Compress
