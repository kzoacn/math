import ECSolve.PaperQuotientSplitNewtonNodes

noncomputable section
namespace ECSolve.FineDigits.Signed.Compress
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Uniqueness Newton.Formula Digits Polynomial
attribute [local instance] Pullback.colOrder
variable {A M g m D Y d n a : ℕ}
    (B : Presentation) (w : Word Y d) (j : Edge.Step w) (v : Pullback.Forms n a)
    (r : Fin (Edge.quotientCount w j.val) → Choice g)
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (l : Level A m) (hb : 2 < n) (s : ℕ) (V : (PowerSeries B.K)ˣ)
    (C : Inputs (PowerSeries B.K) a) (S : Finset (Word n a))
local notation "N₁" => Free.mass l (2*g) (levels L r)
local notation "b₁" => Expand.mult w j

def outer (M D : ℕ) : Polynomial (RingAt B N₁) :=
  ∑ p ∈ points r L A D, Polynomial.C (signWeight r b₁ L l M p:RingAt B N₁) *
    ∑ z ∈ S, (poly B w j v r L l M D hb s V C z p).map (proj B N₁)

theorem outer_coeff (i : Fin (M+1)) :
    (outer B w j v r L l hb s V C S M D).coeff i.val =
      ∑ p ∈ points r L A D, (signWeight r b₁ L l M p:RingAt B N₁) *
        proj B N₁ (batch B w j v r L l M D hb s V C S i p) := by
  simp only [outer,batch,finsetSum_coeff,coeff_C_mul,coeff_map,map_sum]

def heightLimit (n M a A m g D : ℕ) :=
  Newton.bound (axes a m (2*g)) (Fintype.card (Edge.Tag a)) M (limit n A m D)
    (((A^2+1)^g)^2 * outerFactor A m D)

theorem pack_degree {N k H : ℕ} (U : (J B N M)ˣ) (f : (Fin k → ℤ) → ℤ)
    (x : Fin k → ℤ) (hx : ∀ i, (x i).natAbs ≤ H) :
    (packPower B N M H U f x).natDegree ≤ (k+k*k+1)*(3*(H^2+2)*M) := by
  have hu (x : J B N M) : (encode B N M x).natDegree ≤ M :=
    Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _)
  unfold packPower
  refine (natDegree_prod_le _ _).trans ?_
  trans ∑ _ : Newton.Index k, 3*(H^2+2)*M
  · refine sum_le_sum fun i _ => natDegree_mul_le.trans ?_
    have hi := Newton.basis_bound hx i
    exact (Nat.add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul
      (by omega : (Newton.basis x i + (H^2+2:ℕ)).toNat ≤ 2*(H^2+2)) (hu _)))
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hu _)))).trans_eq (by ring)
  simp [Newton.Index,Fintype.card_option]

theorem outer_bound (M D : ℕ) (hs : s ≤ 5) (hA : 0 < A) :
    (outer B w j v r L l hb s V C S M D).natDegree ≤ heightLimit n M a A m g D := by
  refine natDegree_sum_le_of_forall_le _ _ fun p hp =>
    (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun z _ =>
      natDegree_map_le.trans ?_)
  have hx := assignment_bound z p (le_max_left n _)
    (fun i => (Free.coord_bound hp i).trans (le_max_right _ _))
  have hd := outer_degree w j v r L hb z p s hs hA hp
  unfold poly vector heightLimit Newton.bound limit
  refine natDegree_mul_le.trans ((Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (le_trans (le_of_eq (natDegree_X_pow _)) hd)
      (pack_degree B _ _ _ hx)))
    ((natDegree_prod_le _ _).trans (sum_le_sum (s := univ) fun i _ =>
      pack_degree B _ _ _ hx))).trans_eq ?_)
  simp only [sum_const,card_univ,smul_eq_mul]
  ring


def nodeBatch (M D : ℕ) (y : (RingAt B N₁)ˣ) (p : Grid.Point m (2*g)) :=
  ∑ z ∈ S, nodePoly B N₁ M s V (lifted B N₁ M C)
    (gridVector w j v r L A hb (Newton.Formula.residue p)) y (limit n A m D) (assignment z p)

def aux (M D : ℕ) (y : (RingAt B N₁)ˣ) :=
  ∑ p ∈ points r L A D, Polynomial.C (signWeight r b₁ L l M p) *
    nodeBatch B w j v r L l hb s V C S M D y p

theorem aux_eval (M D : ℕ) (y : (RingAt B N₁)ˣ) :
    proj B N₁ (aux B w j v r L l hb s V C S M D y) =
      (outer B w j v r L l hb s V C S M D).eval y.val := by
  rw [aux,map_sum,outer,eval_finsetSum]
  refine sum_congr rfl fun p hp => ?_
  have he (z : ℤ) : proj B N₁ (Polynomial.C z) = (z:RingAt B N₁) :=
    DFunLike.congr_fun (RingHom.ext_int ((proj B N₁).comp Polynomial.C) (Int.castRingHom _)) z
  rw [map_mul,he,eval_mul,eval_C]
  by_cases hg : multiplier r b₁ L A M p = 0
  · simp [signWeight,hg]
  rw [nodeBatch,map_sum,eval_finsetSum]
  apply congrArg ((signWeight r b₁ L l M p:RingAt B N₁) * ·)
  refine sum_congr rfl fun z _ => ?_
  rw [Polynomial.eval_map,← coe_eval₂RingHom]
  exact proj_nodePoly B N₁ M s V _ _ y (gridVector_poly _ _ _ _ _ _ _ _)
    _ (assignment_bound z p (le_max_left _ _) (fun i => (Free.coord_bound hp i).trans
      (le_max_right _ _))) (nonneg w j v r L hb z p hg)

def exponentLimit (n a A m D g : ℕ) := massBound a (axes a m (2*g)) (limit n A m D)

def maxWeight (D : ℕ) := (points r L A D).sup fun p => (Grid.coeff l p).natAbs

def auxSize (D : ℕ) :=
  (points r L A D).card * (maxWeight w j r L l D *
    (S.card * (B.degree*precision B N₁)^exponentLimit n a A m D g))

theorem aux_bound (M D : ℕ) (y : (RingAt B N₁)ˣ) :
    let P := aux B w j v r L l hb s V C S M D y
    P.natDegree ≤ exponentLimit n a A m D g * (B.degree-1) ∧
    Reassembly.size P ≤ auxSize B w j r L l S D := by
  intro P
  have h (p) (hp : p ∈ points r L A D) (z : Word n a) :=
    node_small B N₁ M s V (lifted B N₁ M C)
      (gridVector w j v r L A hb (Newton.Formula.residue p)) y (assignment z p)
      (assignment_bound z p (le_max_left _ _) (fun i => (Free.coord_bound hp i).trans
        (le_max_right _ _)))
  constructor
  · exact natDegree_sum_le_of_forall_le _ _ fun p hp => (natDegree_C_mul_le _ _).trans
      (natDegree_sum_le_of_forall_le _ _ fun z _ => (h p hp z).1)
  · unfold P aux auxSize
    rw [← smul_eq_mul (points r L A D).card,← sum_const]
    apply (Reassembly.size_sum _ _).trans
    refine sum_le_sum fun p hp => (Reassembly.size_mul _ _).trans (Nat.mul_le_mul ?_ ?_)
    · rw [← monomial_zero_left,Reassembly.size_monomial]
      exact (multiplier_bound r b₁ L l p).trans (le_sup (f := fun p => (Grid.coeff l p).natAbs) hp)
    · rw [← smul_eq_mul S.card,← sum_const]
      exact (Reassembly.size_sum _ _).trans (sum_le_sum fun z _ => (h p hp z).2)

end ECSolve.FineDigits.Signed.Compress
