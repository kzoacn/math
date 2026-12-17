import ECSolve.PaperFineProjection

/-! Mixed-radix adaptation of the slot enumerations from ECIdentity.Edge. -/
noncomputable section
namespace ECSolve.FineDigits
open ECIdentity Digits Finset
open Edge (ordinaryArg ordinaryArgs ordinaryCount OrdinarySlot quotientArg quotientArgs
  quotientCount QuotientSlot enumerate label labelCount Label multiplier Values
  external_product ordinary_admissible quadratic_poly)
attribute [local instance] Pullback.colOrder
variable {Y d B a j : ℕ} {R : Type*} [CommRing R]

def ordinaryForm (w : Word Y d) (j : ℕ) (v : Pullback.Forms B a)
    (i : Fin (ordinaryCount w j)) :=
  v (ordinaryArg w j i).1 (ordinaryArg w j i).2

def quotientForm (w : Word Y d) (j : ℕ) (v : Pullback.Forms B a)
    (i : Fin (quotientCount w j)) :=
  v (Y^(quotientArg w j i).2) 0

def externalForm (w : Word Y d) (j : ℕ) (v : Pullback.Forms B a)
    (δ : Label a → ℤ) (i : Fin (labelCount a)) (z : Word B a) :=
  external w v z j (label a i) + δ (label a i)
def summand (D : Values R a) (w : Word Y d) (j : ℕ) (v : Pullback.Forms B a)
    (δ : Label a → ℤ) (z : Word B a) :=
  term w D.W D.C v z j * Pullback.evaluate D.c (external w v z j + δ)

def listed (D : Values R a) (w : Word Y d) (j : ℕ) (v : Pullback.Forms B a)
    (δ : Label a → ℤ) (z : Word B a) :=
  (∏ i, D.W (ordinaryForm w j v i z)) *
    (∏ i, D.C (multiplier w j i) (quotientForm w j v i z)) *
    ∏ i, Boxes.zp (D.c (label a i)) (externalForm w j v δ i z)

theorem ordinary_product (W : (Col a → ℤ) → R) (w : Word Y d) (j : ℕ)
    (v : Pullback.Forms B a) (z : Word B a) :
    (∏ i, W (ordinaryForm w j v i z)) =
      W (v (endpoint w (j+1) + endpoint w j) 2 z) *
        ∏ k ∈ Telescope.rest (schedule w).length j, W (v (endpoint w k) 1 z)^2 := by
  let f (p : OrdinarySlot w j) := W (v (ordinaryArgs w j p).1 (ordinaryArgs w j p).2 z)
  refine ((enumerate (OrdinarySlot w j)).prod_comp f).trans ?_
  rw [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_prod_type]
  simp only [f, ordinaryArgs, Sum.elim_inl, Sum.elim_inr, Fintype.prod_bool, ← sq]
  exact congrArg (_ * ·) (prod_coe_sort _ (fun k => W (v (endpoint w k) 1 z)^2))

theorem quotient_product (C : ℕ → (Col a → ℤ) → R) (w : Word Y d) (j : ℕ)
    (v : Pullback.Forms B a) (z : Word B a) :
    (∏ i, C (multiplier w j i) (quotientForm w j v i z)) =
      C (piece w j).1 (v (Y^(piece w j).2) 0 z) *
        ∏ k ∈ range (piece w j).2, C Y (v (Y^k) 0 z) := by
  let f (p : QuotientSlot w j) :=
    C (quotientArgs w j p).1 (v (Y^(quotientArgs w j p).2) 0 z)
  refine ((enumerate (QuotientSlot w j)).prod_comp f).trans ?_
  rw [Fintype.prod_sum_type, Fintype.prod_unique]
  exact congrArg (_ * ·) (prod_coe_sort _ (fun k => C Y (v (Y^k) 0 z)))

theorem listed_eq (D : Values R a) (w : Word Y d) (j : ℕ) (v : Pullback.Forms B a)
    (δ : Label a → ℤ) (z : Word B a) :
    listed D w j v δ z = summand D w j v δ z := by
  rw [listed, ordinary_product, quotient_product]
  have he : (∏ i, Boxes.zp (D.c (label a i)) (externalForm w j v δ i z)) =
      Pullback.evaluate D.c (external w v z j + δ) :=
    external_product D.c (external w v z j + δ)
  rw [he, summand, term]
  ring

theorem listed_original (D : Values R a) (w : Word Y d) (j : ℕ)
    (v : Pullback.Forms B a) (z : Word B a) :
    listed D w j v 0 z =
      term w D.W D.C v z j * Pullback.evaluate D.c (external w v z j) := by
  rw [listed_eq, summand, add_zero]

def RepresentsAll (ha : 0 < a) (h : Col a → ℕ) (w : Word Y d)
    (v : Pullback.Forms B a) : Prop :=
  ∀ m u, Admissible w m u → Represents ha h m u (v m u)

variable {w : Word Y d} {v : Pullback.Forms B a} {ha : 0 < a} {h : Col a → ℕ}

theorem ordinary_affine (hv : RepresentsAll ha h w v) (j : ℕ)
    (i : Fin (ordinaryCount w j)) (r : Col a) :
    IntAffine (fun z => ordinaryForm w j v i z r) :=
  (hv _ _ (ordinary_admissible w j i)).1 r

theorem quotient_affine (hv : RepresentsAll ha h w v) (hj : j < (schedule w).length)
    (i : Fin (quotientCount w j)) (r : Col a) :
    IntAffine (fun z => quotientForm w j v i z r) :=
  (hv _ _ (Edge.quotient_admissible hj i)).1 r

theorem ordinary_bound (hv : RepresentsAll ha h w v) (j : ℕ)
    (i : Fin (ordinaryCount w j)) (z : Word B a) :
    (∑ r, |ordinaryForm w j v i z r|) ≤ Pullback.Hbound B a :=
  (hv _ _ (ordinary_admissible w j i)).2.2.1 z

theorem quotient_bound (hv : RepresentsAll ha h w v) (hj : j < (schedule w).length)
    (i : Fin (quotientCount w j)) (z : Word B a) :
    (∑ r, |quotientForm w j v i z r|) ≤ Pullback.Hbound B a :=
  (hv _ _ (Edge.quotient_admissible hj i)).2.2.1 z
theorem external_poly (hv : RepresentsAll ha h w v) (hj : j < (schedule w).length)
    (δ : Label a → ℤ) (i : Fin (labelCount a)) :
    Joint.Poly Joint.digitsVec 2 (externalForm w j v δ i) :=
  (quadratic_poly (total_quadratic hv hj (label a i))).add
    (Joint.Poly.const (δ (label a i)))

/-- The three lists have global extensions of the required degrees.
The polynomial predicate includes integrality away from the digit box. -/
theorem global_extensions (hv : RepresentsAll ha h w v) (hj : j < (schedule w).length)
    (δ : Label a → ℤ) :
    (∀ i r, ∃ F : (Fin a → ℤ) → ℤ, Joint.Poly id 1 F ∧
      ∀ z, F (Joint.digitsVec z) = ordinaryForm w j v i z r) ∧
    (∀ i r, ∃ F : (Fin a → ℤ) → ℤ, Joint.Poly id 1 F ∧
      ∀ z, F (Joint.digitsVec z) = quotientForm w j v i z r) ∧
    (∀ i, ∃ F : (Fin a → ℤ) → ℤ, Joint.Poly id 2 F ∧
      ∀ z, F (Joint.digitsVec z) = externalForm w j v δ i z) :=
  ⟨fun i r => (Joint.digits_affine (ordinary_affine hv j i r)).extend,
   fun i r => (Joint.digits_affine (quotient_affine hv hj i r)).extend,
   fun i => (external_poly hv hj δ i).extend⟩

theorem external_bound (hv : RepresentsAll ha h w v) (hj : j < (schedule w).length)
    (i : Fin (labelCount a)) (z : Word B a) :
    |externalForm w j v 0 i z| ≤ budget Y d B ha (label a i) := by
  simp only [externalForm, Pi.zero_apply, add_zero]
  exact total_budget hv z hj _

/-- The fixed shift used for external bases on a lifted family. -/
theorem shifted_bound (hv : RepresentsAll ha h w v) (hj : j < (schedule w).length)
    (i : Fin (labelCount a)) (z : Word B a) :
    0 ≤ externalForm w j v (budget Y d B ha) i z ∧
      externalForm w j v (budget Y d B ha) i z ≤ 2*budget Y d B ha (label a i) := by
  have he := abs_le.mp (total_budget hv z hj (label a i))
  unfold externalForm
  omega

def prefixList (D : Values R a) (w : Word Y d) (v : Pullback.Forms B a)
    (δ : Label a → ℤ) (u : Word B a) :=
  ∑ l : Fin a, ∑ j ∈ range (schedule w).length, ∑ z ∈ box u l, listed D w j v δ z

theorem prefixList_original (D : Values R a) (w : Word Y d) (v : Pullback.Forms B a)
    (u : Word B a) : prefixList D w v 0 u = ringBoxes D w v u := by
  simp only [prefixList,ringBoxes,listed_original]

theorem sumBoxes_eq {K : Type*} [Field K] (D : Values K a) (w : Word Y d)
    (v : Pullback.Forms B a) (u : Word B a) :
    sumBoxes D w v u = prefixList D w v 0 u :=
  (prefixList_original D w v u).symm

theorem shifted_mass (hv : RepresentsAll ha h w v) (hj : j < (schedule w).length)
    (hy : 0 < Y) (z : Word B a) :
    (∑ i, externalForm w j v (budget Y d B ha) i z) ≤
      40 * (d:ℤ) * (Y:ℤ)^2 * (Pullback.Hbound B a)^2 := by
  have hp := (Nat.zero_le _).trans_lt (z ⟨0,ha⟩).isLt
  apply (sum_le_sum fun i _ => (shifted_bound hv hj i z).2).trans
  rw [← mul_sum, (label a).sum_comp (budget Y d B ha)]
  apply (mul_le_mul_of_nonneg_left (budget_sum d ha hp hy) (by decide : (0:ℤ) ≤ 2)).trans_eq
  ring

theorem prefixList_shift (D : Values R a) (w : Word Y d) (v : Pullback.Forms B a)
    (δ : Label a → ℤ) (u : Word B a) :
    prefixList D w v δ u = ringBoxes D w v u * Pullback.evaluate D.c δ := by
  simp only [prefixList,ringBoxes,listed_eq,summand,Pullback.evaluate_add,sum_mul,mul_assoc]

end ECSolve.FineDigits
