import ECIdentity.Joint
import ECIdentity.Pullback

/-!
# From a digit edge to the four-mode joint boxes

The combinatorial lists below refer only to integer arguments, digit
words and external labels. An evaluation of these lists in the target
ring and one on a truncated Tate branch may have entirely different
values. No map between the two coefficient rings is presumed.

An ordinary square contributes two slots. The leading multiple and
every link of its radix chain each contribute one quotient slot.

The main theorem `prefix_interface` connects the original sum and the
branch expansion to these same lists. `Branch.fromProducts` constructs
the geometric input from regular Euler-product identities. The optional
`Branch.fromOrdinary` uses stronger invertibility hypotheses instead.
Evaluation costs and reconstruction across rings are outside this file.
-/

namespace ECIdentity.Edge

noncomputable section

open Finset Digits

attribute [local instance] Pullback.colOrder

variable {B d j M : ℕ} {R S : Type*} [CommRing R] [CommRing S]

/-! ## Lists independent of the coefficient ring -/

abbrev Label (d : ℕ) := Pullback.Label (Col d)

abbrev OrdinarySlot (w : Word B d) (j : ℕ) :=
  Unit ⊕ (↥(Telescope.rest (schedule w).length j) × Bool)

abbrev QuotientSlot (w : Word B d) (j : ℕ) :=
  Unit ⊕ ↥(range (piece w j).2)

def ordinaryCount (w : Word B d) (j : ℕ) := Fintype.card (OrdinarySlot w j)

def quotientCount (w : Word B d) (j : ℕ) := Fintype.card (QuotientSlot w j)

def labelCount (d : ℕ) := Fintype.card (Label d)

def enumerate (α : Type*) [Fintype α] := (Fintype.equivFin α).symm

theorem ordinaryCount_eq (w : Word B d) (j : ℕ) :
    ordinaryCount w j = 1 + 2 * (Telescope.rest (schedule w).length j).card := by
  rw [ordinaryCount, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit,
    Fintype.card_coe, Fintype.card_bool, mul_comm]

theorem quotientCount_eq (w : Word B d) (j : ℕ) :
    quotientCount w j = 1 + (piece w j).2 := by
  rw [quotientCount, Fintype.card_sum, Fintype.card_unit, Fintype.card_coe, card_range]

theorem labelCount_eq (d : ℕ) : labelCount d = (3*d-1) + (3*d-1)^2 := by
  rw [labelCount, Pullback.label_count, column_count]

theorem counts {w : Word B d} (hj : j < (schedule w).length) :
    ordinaryCount w j ≤ 4*d-1 ∧ quotientCount w j ≤ d ∧
      labelCount d ≤ 3*d + (3*d)^2 := by
  rw [ordinaryCount_eq, quotientCount_eq, piece_eq hj]
  exact ⟨ordinary_count w hj, quotient_count w hj, Pullback.labels_card d⟩

/-- The ordinary arguments are given by the two scalar parameters
of the affine forms constructed in `Digits`. -/
def ordinaryArgs (w : Word B d) (j : ℕ) : OrdinarySlot w j → ℕ × ℕ :=
  Sum.elim (fun _ => (endpoint w (j+1) + endpoint w j, 2))
    (fun p => (endpoint w p.1.val, 1))

/-- The pair consists of the small multiplier and the radix exponent.
The corresponding form is v(B^k,0). -/
def quotientArgs (w : Word B d) (j : ℕ) : QuotientSlot w j → ℕ × ℕ :=
  Sum.elim (fun _ => piece w j) (fun k => (B, k.val))

def ordinaryArg (w : Word B d) (j : ℕ) (i : Fin (ordinaryCount w j)) :=
  ordinaryArgs w j (enumerate (OrdinarySlot w j) i)

def quotientArg (w : Word B d) (j : ℕ) (i : Fin (quotientCount w j)) :=
  quotientArgs w j (enumerate (QuotientSlot w j) i)

def multiplier (w : Word B d) (j : ℕ) (i : Fin (quotientCount w j)) :=
  (quotientArg w j i).1

def ordinaryForm (w : Word B d) (j : ℕ) (v : Pullback.Forms B d)
    (i : Fin (ordinaryCount w j)) :=
  v (ordinaryArg w j i).1 (ordinaryArg w j i).2

def quotientForm (w : Word B d) (j : ℕ) (v : Pullback.Forms B d)
    (i : Fin (quotientCount w j)) :=
  v (B^(quotientArg w j i).2) 0

def label (d : ℕ) : Fin (labelCount d) ≃ Label d := enumerate _

def externalForm (w : Word B d) (j : ℕ) (v : Pullback.Forms B d)
    (δ : Label d → ℤ) (i : Fin (labelCount d)) (z : Word B d) :=
  Pullback.total w v z j (label d i) + δ (label d i)

theorem ordinary_admissible (w : Word B d) (j : ℕ) (i : Fin (ordinaryCount w j)) :
    Admissible w (ordinaryArg w j i).1 (ordinaryArg w j i).2 := by
  unfold ordinaryArg
  cases enumerate (OrdinarySlot w j) i with
  | inl u => exact Or.inr (Or.inl ⟨j,rfl,rfl⟩)
  | inr p => exact Or.inl ⟨p.1.val,rfl,rfl⟩

theorem quotient_admissible {w : Word B d} (hj : j < (schedule w).length)
    (i : Fin (quotientCount w j)) : Admissible w (B^(quotientArg w j i).2) 0 := by
  unfold quotientArg
  cases enumerate (QuotientSlot w j) i with
  | inl u => exact (Digits.quotient_admissible hj).1
  | inr p => exact (Digits.quotient_admissible hj).2 p.val p.property

theorem multiplier_bounds {w : Word B d} (hB : Odd B) (hj : j < (schedule w).length)
    (i : Fin (quotientCount w j)) :
    1 ≤ multiplier w j i ∧ multiplier w j i ≤ B ∧ Odd (multiplier w j i) := by
  obtain ⟨⟨ha,hb,hc⟩,⟨hd,he⟩,_⟩ := factor_sizes hB hj
  unfold multiplier quotientArg
  cases enumerate (QuotientSlot w j) i with
  | inl u => exact ⟨ha,hb.le,hc⟩
  | inr p => exact ⟨hd,le_rfl,he⟩

/-! ## The actual product with multiplicities -/

structure Values (R : Type*) [CommRing R] (d : ℕ) where
  W : (Col d → ℤ) → R
  C : ℕ → (Col d → ℤ) → R
  c : Label d → Rˣ

def summand (D : Values R d) (w : Word B d) (j : ℕ) (v : Pullback.Forms B d)
    (δ : Label d → ℤ) (z : Word B d) :=
  affineTerm w D.W D.C v z j * Pullback.evaluate D.c (Pullback.total w v z j + δ)

def listed (D : Values R d) (w : Word B d) (j : ℕ) (v : Pullback.Forms B d)
    (δ : Label d → ℤ) (z : Word B d) :=
  (∏ i, D.W (ordinaryForm w j v i z)) *
    (∏ i, D.C (multiplier w j i) (quotientForm w j v i z)) *
    ∏ i, Boxes.zp (D.c (label d i)) (externalForm w j v δ i z)

theorem ordinary_product (W : (Col d → ℤ) → R) (w : Word B d) (j : ℕ)
    (v : Pullback.Forms B d) (z : Word B d) :
    (∏ i, W (ordinaryForm w j v i z)) =
      W (v (endpoint w (j+1) + endpoint w j) 2 z) *
        ∏ k ∈ Telescope.rest (schedule w).length j, W (v (endpoint w k) 1 z)^2 := by
  let f (p : OrdinarySlot w j) := W (v (ordinaryArgs w j p).1 (ordinaryArgs w j p).2 z)
  refine ((enumerate (OrdinarySlot w j)).prod_comp f).trans ?_
  rw [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_prod_type]
  simp only [f, ordinaryArgs, Sum.elim_inl, Sum.elim_inr, Fintype.prod_bool, ← sq]
  exact congrArg (_ * ·) (prod_coe_sort _ (fun k => W (v (endpoint w k) 1 z)^2))

theorem quotient_product (C : ℕ → (Col d → ℤ) → R) (w : Word B d) (j : ℕ)
    (v : Pullback.Forms B d) (z : Word B d) :
    (∏ i, C (multiplier w j i) (quotientForm w j v i z)) =
      C (piece w j).1 (v (B^(piece w j).2) 0 z) *
        ∏ k ∈ range (piece w j).2, C B (v (B^k) 0 z) := by
  let f (p : QuotientSlot w j) :=
    C (quotientArgs w j p).1 (v (B^(quotientArgs w j p).2) 0 z)
  refine ((enumerate (QuotientSlot w j)).prod_comp f).trans ?_
  rw [Fintype.prod_sum_type, Fintype.prod_unique]
  exact congrArg (_ * ·) (prod_coe_sort _ (fun k => C B (v (B^k) 0 z)))

theorem external_product (c : Label d → Rˣ) (q : Label d → ℤ) :
    (∏ i, Boxes.zp (c (label d i)) (q (label d i))) = Pullback.evaluate c q := by
  rw [Pullback.evaluate_prod]
  refine ((label d).prod_comp (fun a => Boxes.zp (c a) (q a))).trans ?_
  exact (map_prod (Units.coeHom R) (fun a => c a ^ q a) univ).symm

theorem listed_eq (D : Values R d) (w : Word B d) (j : ℕ) (v : Pullback.Forms B d)
    (δ : Label d → ℤ) (z : Word B d) :
    listed D w j v δ z = summand D w j v δ z := by
  rw [listed, ordinary_product, quotient_product]
  have he : (∏ i, Boxes.zp (D.c (label d i)) (externalForm w j v δ i z)) =
      Pullback.evaluate D.c (Pullback.total w v z j + δ) :=
    external_product D.c (Pullback.total w v z j + δ)
  rw [he, summand, affineTerm]
  ring

theorem listed_original (D : Values R d) (w : Word B d) (j : ℕ)
    (v : Pullback.Forms B d) (z : Word B d) :
    listed D w j v 0 z =
      affineTerm w D.W D.C v z j * Pullback.evaluate D.c (Pullback.total w v z j) := by
  rw [listed_eq, summand, add_zero]

theorem summand_shift (D : Values R d) (w : Word B d) (j : ℕ)
    (v : Pullback.Forms B d) (δ : Label d → ℤ) (z : Word B d) :
    summand D w j v δ z = summand D w j v 0 z * Pullback.evaluate D.c δ := by
  rw [summand, summand, add_zero, Pullback.evaluate_add, mul_assoc]

/-! ## Whole-lattice degree certificates -/

/-- These are exactly the representations supplied by
`Pullback.canonical_prefix`, before the slots are enumerated. -/
def RepresentsAll (hd : 0 < d) (h : Col d → ℕ) (w : Word B d)
    (v : Pullback.Forms B d) : Prop :=
  ∀ m u, Admissible w m u → Represents hd h m u (v m u)

variable {w : Word B d} {v : Pullback.Forms B d} {hd : 0 < d} {h : Col d → ℕ}

theorem ordinary_affine (hv : RepresentsAll hd h w v) (j : ℕ)
    (i : Fin (ordinaryCount w j)) (r : Col d) :
    IntAffine (fun z => ordinaryForm w j v i z r) :=
  (hv _ _ (ordinary_admissible w j i)).1 r

theorem quotient_affine (hv : RepresentsAll hd h w v) (hj : j < (schedule w).length)
    (i : Fin (quotientCount w j)) (r : Col d) :
    IntAffine (fun z => quotientForm w j v i z r) :=
  (hv _ _ (quotient_admissible hj i)).1 r

theorem ordinary_bound (hv : RepresentsAll hd h w v) (j : ℕ)
    (i : Fin (ordinaryCount w j)) (z : Word B d) :
    (∑ r, |ordinaryForm w j v i z r|) ≤ Pullback.Hbound B d :=
  (hv _ _ (ordinary_admissible w j i)).2.2.1 z

theorem quotient_bound (hv : RepresentsAll hd h w v) (hj : j < (schedule w).length)
    (i : Fin (quotientCount w j)) (z : Word B d) :
    (∑ r, |quotientForm w j v i z r|) ≤ Pullback.Hbound B d :=
  (hv _ _ (quotient_admissible hj i)).2.2.1 z

/-- Convert the affine-times-digit presentation to a rational
polynomial that takes integer values on the whole integer lattice. -/
theorem quadratic_poly {f : Word B d → ℤ} (hf : Pullback.Quadratic f) :
    Joint.Poly Joint.digitsVec 2 f := by
  obtain ⟨c,a,hc,ha,he⟩ := hf
  rw [show f = fun z => c z + ∑ i, a i z * Joint.digitsVec z i from funext he]
  exact ((Joint.digits_affine hc).mono (by decide : 1 ≤ 2)).add
    (Joint.Poly.sum (p:=fun i z => a i z * Joint.digitsVec z i)
      (fun i => (Joint.digits_affine (ha i)).mul (Joint.Poly.coord i)))

theorem external_poly (hv : RepresentsAll hd h w v) (hj : j < (schedule w).length)
    (δ : Label d → ℤ) (i : Fin (labelCount d)) :
    Joint.Poly Joint.digitsVec 2 (externalForm w j v δ i) :=
  (quadratic_poly (Pullback.total_quadratic hv hj (label d i))).add
    (Joint.Poly.const (δ (label d i)))

/-- The three lists have global extensions of the required degrees.
The polynomial predicate includes integrality away from the digit box. -/
theorem global_extensions (hv : RepresentsAll hd h w v) (hj : j < (schedule w).length)
    (δ : Label d → ℤ) :
    (∀ i r, ∃ F : (Fin d → ℤ) → ℤ, Joint.Poly id 1 F ∧
      ∀ z, F (Joint.digitsVec z) = ordinaryForm w j v i z r) ∧
    (∀ i r, ∃ F : (Fin d → ℤ) → ℤ, Joint.Poly id 1 F ∧
      ∀ z, F (Joint.digitsVec z) = quotientForm w j v i z r) ∧
    (∀ i, ∃ F : (Fin d → ℤ) → ℤ, Joint.Poly id 2 F ∧
      ∀ z, F (Joint.digitsVec z) = externalForm w j v δ i z) :=
  ⟨fun i r => (Joint.digits_affine (ordinary_affine hv j i r)).extend,
   fun i r => (Joint.digits_affine (quotient_affine hv hj i r)).extend,
   fun i => (external_poly hv hj δ i).extend⟩

theorem external_bound (hv : RepresentsAll hd h w v) (hj : j < (schedule w).length)
    (i : Fin (labelCount d)) (z : Word B d) :
    |externalForm w j v 0 i z| ≤ Pullback.budget B hd (label d i) := by
  simp only [externalForm, Pi.zero_apply, add_zero]
  exact Pullback.total_budget hv z hj _

/-- The fixed shift used for external bases on a lifted family. -/
theorem shifted_bound (hv : RepresentsAll hd h w v) (hj : j < (schedule w).length)
    (i : Fin (labelCount d)) (z : Word B d) :
    0 ≤ externalForm w j v (Pullback.budget B hd) i z ∧
      externalForm w j v (Pullback.budget B hd) i z ≤ 2*Pullback.budget B hd (label d i) := by
  have he := abs_le.mp (Pullback.total_budget hv z hj (label d i))
  unfold externalForm
  omega

theorem shifted_mass (hv : RepresentsAll hd h w v) (hj : j < (schedule w).length)
    (z : Word B d) :
    (∑ i, externalForm w j v (Pullback.budget B hd) i z) ≤
      40 * (d:ℤ) * (B:ℤ)^2 * (Pullback.Hbound B d)^2 := by
  have hp := (Nat.zero_le _).trans_lt (w ⟨0,hd⟩).isLt
  apply (sum_le_sum fun i _ => (shifted_bound hv hj i z).2).trans
  rw [← mul_sum, (label d).sum_comp (Pullback.budget B hd)]
  apply (mul_le_mul_of_nonneg_left (Pullback.budget_sum hd hp) (by decide : (0:ℤ) ≤ 2)).trans_eq
  ring

/-! ## Size of one joint family -/

abbrev Mode (w : Word B d) (j : ℕ) := Joint.Mode (quotientCount w j)

abbrev Axis (w : Word B d) (j : ℕ) := Joint.Axis d (ordinaryCount w j) (quotientCount w j)

abbrev Tag (d : ℕ) := Joint.Tag (Col d) (labelCount d)

def flatBox (M : ℕ) (w : Word B d) (j : ℕ) (s : Mode w j) (u : Word B d) (l : Fin d) :=
  Joint.flatBox M (ordinaryCount w j) (multiplier w j) s u l

theorem dimension (hj : j < (schedule w).length) :
    Fintype.card (Axis w j) ≤ 8*d-1 :=
  Joint.dimension_bound (counts hj).1 (counts hj).2.1

theorem mode_count (w : Word B d) (j : ℕ) :
    Fintype.card (Mode w j) = 4^(1+(piece w j).2) := by
  rw [Joint.mode_count, quotientCount_eq]

theorem mode_bound (hj : j < (schedule w).length) :
    Fintype.card (Mode w j) ≤ 4^d :=
  (Joint.mode_count _).trans_le (Nat.pow_le_pow_right (by decide) (counts hj).2.1)

theorem branch_bound (hj : j < (schedule w).length) :
    Fintype.card ((Col d → Bool) × Mode w j) ≤ 2^(5*d) := by
  rw [Joint.branch_count]
  exact Joint.branch_bound _ _ _ column_count.le (counts hj).2.1

theorem tag_count (d : ℕ) :
    Fintype.card (Tag d) = 3 + 3*(3*d-1) + 2*(3*d-1)^2 := by
  rw [Joint.base_count, labelCount_eq, column_count]
  ring

theorem side_bound (hB : Odd B) (hj : j < (schedule w).length)
    (M : ℕ) (s : Mode w j) (u : Word B d) (l : Fin d) (i : Axis w j) :
    (Joint.interval (Joint.limits M (ordinaryCount w j) (multiplier w j) s u l i)).card ≤
      2*M + B + 2 :=
  Joint.side_bound (fun i => (multiplier_bounds hB hj i).2.1) M s u l i

/-! ## Geometric input on one truncated branch -/

/-- The only analytic identifications concern a single bounded net
argument or a single bounded odd quotient. They do not assert a
product formula or any equality of sums. The external labels are
inserted separately from the values in this branch. -/
structure Branch (D : Values R d) (B M : ℕ) where
  t : R
  nilpotent : t^(M+1) = 0
  data : Joint.Bases R (Col d) 0
  jacobi : (data.lam : R) = Boxes.jacobi M t
  net : ∀ q : Col d → ℤ, (∑ r, |q r|) ≤ Pullback.Hbound B d →
    D.W q = Joint.ordinary M t data q
  quotient : ∀ n : ℕ, 1 ≤ n → n ≤ B → Odd n →
    ∀ q : Col d → ℤ, (∑ r, |q r|) ≤ Pullback.Hbound B d →
      D.C n q = Joint.quotient nilpotent data n q

variable {D : Values R d}

def Branch.bases (T : Branch D B M) : Joint.Bases R (Col d) (labelCount d) where
  g := T.data.g
  lam := T.data.lam
  U := T.data.U
  x := T.data.x
  y := T.data.y
  c := fun i => D.c (label d i)

def thetaProduct (T : Branch D B M) (w : Word B d) (j : ℕ)
    (v : Pullback.Forms B d) (δ : Label d → ℤ) (z : Word B d) :=
  (∏ i, Joint.ordinary M T.t T.bases (ordinaryForm w j v i z)) *
    (∏ i, Joint.quotient T.nilpotent T.bases (multiplier w j i)
      (quotientForm w j v i z)) *
    Joint.external T.bases (fun i => externalForm w j v δ i z)

theorem listed_theta (T : Branch D B M) (hB : Odd B) (hv : RepresentsAll hd h w v)
    (hj : j < (schedule w).length) (δ : Label d → ℤ) (z : Word B d) :
    listed D w j v δ z = thetaProduct T w j v δ z := by
  rw [listed, thetaProduct, Joint.external]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) rfl
  · exact prod_congr rfl fun i _ => T.net _ (ordinary_bound hv j i z)
  · refine prod_congr rfl fun i _ => ?_
    obtain ⟨hp,hb,ho⟩ := multiplier_bounds hB hj i
    exact T.quotient _ hp hb ho _ (quotient_bound hv hj i z)

/-- All parameter and unit exponents are supplied on the full integer
lattice. The unit index set is common to every mode. -/
structure Exponents (w : Word B d) (j : ℕ) where
  t : Mode w j → (Axis w j → ℤ) → ℤ
  e : Mode w j → Tag d → (Axis w j → ℤ) → ℤ
  t_poly : ∀ s, Joint.Poly id 2 (t s)
  e_poly : ∀ s a, Joint.Poly id 2 (e s a)

def Exponents.Nonnegative (p : Exponents w j) (M : ℕ) : Prop :=
  ∀ s (u : Word B d) l, ∀ a ∈ flatBox M w j s u l, 0 ≤ p.t s a

/-- Each mode selects one of the four boxes for every small quotient. -/
def flatSum (T : Branch D B M) (p : Exponents w j) (u : Word B d) (l : Fin d) :=
  ∑ s : Mode w j, ∑ a ∈ flatBox M w j s u l,
    T.t^(p.t s a).toNat * ∏ i : Tag d, Boxes.zp (Joint.bases T.bases i) (p.e s i a)

/-- Simultaneous equality for every radix box. One choice of global
polynomials serves all these boxes. -/
theorem branch_flat (T : Branch D B M) (hB : Odd B) (hv : RepresentsAll hd h w v)
    (hj : j < (schedule w).length) (δ : Label d → ℤ) :
    ∃ p : Exponents w j, p.Nonnegative M ∧
      ∀ (u : Word B d) (l : Fin d),
        (∑ z ∈ box u l, summand D w j v δ z) = flatSum T p u l := by
  obtain ⟨t,e,pt,pe,hn,hs⟩ := Joint.flat_quadratic T.nilpotent T.bases T.jacobi
    (multiplier w j) (v:=ordinaryForm w j v) (w:=quotientForm w j v)
    (Q:=externalForm w j v δ) (ordinary_affine hv j) (quotient_affine hv hj)
    (external_poly hv hj δ)
  refine ⟨⟨t,e,pt,pe⟩,hn,fun u l => ?_⟩
  refine (sum_congr rfl fun z _ => ?_).trans (hs u l)
  exact (listed_eq D w j v δ z).symm.trans (listed_theta T hB hv hj δ z)

theorem original_flat (T : Branch D B M) (hB : Odd B) (hv : RepresentsAll hd h w v)
    (hj : j < (schedule w).length) :
    ∃ p : Exponents w j, p.Nonnegative M ∧
      ∀ (u : Word B d) (l : Fin d),
        (∑ z ∈ box u l, affineTerm w D.W D.C v z j *
          Pullback.evaluate D.c (Pullback.total w v z j)) = flatSum T p u l := by
  simpa only [summand, add_zero] using branch_flat T hB hv hj 0

/-- The family shift can instead be inserted directly in the outer
exponents. All original digit-summand coefficients are preserved. -/
theorem shifted_flat (T : Branch D B M) (hB : Odd B) (hv : RepresentsAll hd h w v)
    (hj : j < (schedule w).length) (δ : Label d → ℤ) :
    ∃ p : Exponents w j, p.Nonnegative M ∧
      ∀ (u : Word B d) (l : Fin d),
        (∑ z ∈ box u l, affineTerm w D.W D.C v z j *
          Pullback.evaluate D.c (Pullback.total w v z j)) *
          Pullback.evaluate D.c δ = flatSum T p u l := by
  obtain ⟨p,hp,he⟩ := branch_flat T hB hv hj δ
  refine ⟨p,hp,fun u l => ?_⟩
  rw [← he, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [summand_shift, summand, add_zero]

/-! ## Simultaneous reduction of all edges and branches -/

abbrev Step (w : Word B d) := Fin (schedule w).length

abbrev Family (w : Word B d) := (j : Step w) → Exponents w j.val

abbrev Sign (d : ℕ) := Col d → Bool

/-- One label per joint integer box, including the prefix digit, edge,
vertical-coordinate branch and quotient modes. -/
abbrev BoxLabel (w : Word B d) :=
  Fin d × (Σ i : Step w, Sign d × Mode w i.val)

theorem box_count (w : Word B d) :
    Fintype.card (BoxLabel w) ≤ 2*d^2*2^(5*d) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
  have he : (∑ i : Step w, Fintype.card (Sign d × Mode w i.val)) ≤
      (schedule w).length * 2^(5*d) := by
    have he := sum_le_card_nsmul (univ : Finset (Step w))
      (fun i => Fintype.card (Sign d × Mode w i.val)) (2^(5*d))
      (fun i _ => branch_bound (w:=w) i.isLt)
    simpa only [card_univ, Step, Fintype.card_fin, smul_eq_mul] using he
  apply (Nat.mul_le_mul_left d he).trans
  apply (Nat.mul_le_mul_left d (Nat.mul_le_mul_right _ (schedule_length w))).trans_eq
  ring

def prefixList (D : Values R d) (w : Word B d) (v : Pullback.Forms B d)
    (δ : Label d → ℤ) (u : Word B d) :=
  ∑ l : Fin d, ∑ i : Step w, ∑ z ∈ box u l, listed D w i.val v δ z

def originalPrefix (D : Values R d) (w : Word B d) (v : Pullback.Forms B d)
    (u : Word B d) :=
  ∑ l : Fin d, ∑ j ∈ range (schedule w).length, ∑ z ∈ box u l,
    affineTerm w D.W D.C v z j * Pullback.evaluate D.c (Pullback.total w v z j)

theorem prefixList_original (D : Values R d) (w : Word B d) (v : Pullback.Forms B d)
    (u : Word B d) :
    prefixList D w v 0 u = originalPrefix D w v u := by
  rw [prefixList, originalPrefix]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_range]
  exact sum_congr rfl fun i _ => sum_congr rfl fun z _ => listed_original _ _ _ _ _

theorem prefixList_shift (D : Values R d) (w : Word B d) (v : Pullback.Forms B d)
    (δ : Label d → ℤ) (u : Word B d) :
    prefixList D w v δ u = originalPrefix D w v u * Pullback.evaluate D.c δ := by
  rw [← prefixList_original, prefixList, prefixList]
  simp only [listed_eq, summand_shift D w _ v δ, sum_mul]

def flatPrefix (T : Branch D B M) (p : Family w) (u : Word B d) :=
  ∑ l : Fin d, ∑ i : Step w, flatSum T (p i) u l

theorem all_edges (T : Branch D B M) (hB : Odd B) (hv : RepresentsAll hd h w v)
    (δ : Label d → ℤ) :
    ∃ p : Family w, (∀ i, (p i).Nonnegative M) ∧
      ∀ u, prefixList D w v δ u = flatPrefix T p u := by
  choose p hp he using fun i : Step w => branch_flat T hB hv i.isLt δ
  refine ⟨p,hp,fun u => ?_⟩
  rw [prefixList, flatPrefix]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
  simp only [listed_eq]
  exact he i u l

variable {aux : Sign d → Values R d}

theorem all_branches (T : ∀ η, Branch (aux η) B M) (hB : Odd B)
    (hv : RepresentsAll hd h w v) (δ : Label d → ℤ) :
    ∃ p : Sign d → Family w, (∀ η i, (p η i).Nonnegative M) ∧
      ∀ η u, originalPrefix (aux η) w v u * Pullback.evaluate (aux η).c δ =
        flatPrefix (T η) (p η) u := by
  choose p hp he using fun η => all_edges (T η) hB hv δ
  refine ⟨p,hp,fun η u => ?_⟩
  rw [← prefixList_shift, he]

/-- A single box contribution uses the data of just one branch. -/
def boxContribution (T : ∀ η, Branch (aux η) B M) (p : Sign d → Family w)
    (u : Word B d) (weight : Sign d → R) (a : BoxLabel w) :=
  let l := a.1
  let i := a.2.1
  let η := a.2.2.1
  let s := a.2.2.2
  weight η * ∑ x ∈ flatBox M w i.val s u l,
    (T η).t^((p η i).t s x).toNat *
      ∏ r : Tag d, Boxes.zp (Joint.bases (T η).bases r) ((p η i).e s r x)

theorem branch_fubini (T : ∀ η, Branch (aux η) B M) (p : Sign d → Family w)
    (u : Word B d) (weight : Sign d → R) :
    ∑ η, weight η * flatPrefix (T η) (p η) u =
      ∑ a : BoxLabel w, boxContribution T p u weight a := by
  rw [Fintype.sum_prod_type]
  simp only [flatPrefix, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun η _ => ?_
  rw [flatSum, mul_sum]
  rfl

/-- The extraction weights are arbitrary scalars in the auxiliary ring.
They multiply the branch values after the common external shift. -/
theorem weighted_branches (T : ∀ η, Branch (aux η) B M) (hB : Odd B)
    (hv : RepresentsAll hd h w v) (δ : Label d → ℤ) :
    ∃ p : Sign d → Family w, (∀ η i, (p η i).Nonnegative M) ∧
      ∀ (u : Word B d) (weight : Sign d → R),
        (∑ η, weight η * (originalPrefix (aux η) w v u *
          Pullback.evaluate (aux η).c δ)) =
        ∑ a : BoxLabel w, boxContribution T p u weight a := by
  obtain ⟨p,hp,he⟩ := all_branches T hB hv δ
  refine ⟨p,hp,fun u weight => ?_⟩
  simp_rw [he]
  exact branch_fubini T p u weight

/-! ## The original specialized net and the auxiliary branch family -/

theorem unshifted_prefix (T : Branch D B M) (hB : Odd B) (hv : RepresentsAll hd h w v) :
    ∃ p : Family w, (∀ i, (p i).Nonnegative M) ∧
      ∀ u, originalPrefix D w v u = flatPrefix T p u := by
  obtain ⟨p,hp,he⟩ := all_edges T hB hv 0
  exact ⟨p,hp,fun u => (prefixList_original D w v u).symm.trans (he u)⟩

/-- The induced net, its regular quotients and its actual external
bases on the target points from `Pullback.canonical_prefix`. -/
def targetValues {A : Type*} [AddCommGroup A] {W : A → S} {t : Col d → A}
    (b : Pullback.Bases W t) (hd : 0 < d) (x₀ : S) (c : ℕ → ℕ → S) : Values S d where
  W := Pullback.induced b
  C := Pullback.regular (Pullback.induced b) (Pullback.basis (first hd)) x₀ c
  c := b.value

/-- Auxiliary values may be supplied after the original column shifts
and integer forms have been fixed. Each branch may use its own Tate
parameters, units, and external base values. -/
def ExpandsOver (K : Type*) [CommRing K] (w : Word B d) (v : Pullback.Forms B d) : Prop :=
  ∀ (M : ℕ) (Y : Sign d → Values K d) (T : ∀ η, Branch (Y η) B M) (δ : Label d → ℤ),
    ∃ p : Sign d → Family w, (∀ η i, (p η i).Nonnegative M) ∧
      (∀ η u, prefixList (Y η) w v δ u = flatPrefix (T η) (p η) u) ∧
      (∀ η u, originalPrefix (Y η) w v u * Pullback.evaluate (Y η).c δ =
        flatPrefix (T η) (p η) u) ∧
      ∀ (u : Word B d) (weight : Sign d → K),
        (∑ η, weight η * (originalPrefix (Y η) w v u * Pullback.evaluate (Y η).c δ)) =
        ∑ a : BoxLabel w, boxContribution T p u weight a

theorem expands_over (K : Type*) [CommRing K] (hB : Odd B) (hv : RepresentsAll hd h w v) :
    ExpandsOver K w v := by
  intro M Y T δ
  obtain ⟨p,hp,he⟩ := all_branches T hB hv δ
  refine ⟨p,hp,?_,he,?_⟩
  · intro η u
    rw [prefixList_shift, he]
  · intro u weight
    simp_rw [he]
    exact branch_fubini T p u weight

/-- The target equality uses only the target evaluation. In any
auxiliary ring the *same integral lists* have a four-mode expansion
whenever the individual Tate identifications hold in that ring.
The same-ring corollary requires those identifications for the target
evaluation itself. This theorem does not assert a cross-ring equality
or perform the separate interpolation and reconstruction step. -/
theorem prefix_interface {κ E : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup E]
    [IsDomain R] {W : (κ → ℤ) → R} {C : ℕ → (κ → ℤ) → R} {e₁ : κ → ℤ}
    (e₂ : κ → ℤ) (π : (κ → ℤ) →+ E)
    (hd : 0 < d) (hB : Odd B) (w : Word B d)
    (hp : 12*d+6 < addOrderOf (π e₁))
    (hw : Telescope.NetLaw W e₁) (hW : ∀ a, a ≠ 0 → W a ≠ 0)
    (hC : ∀ n a, W (n • a) = W a * C n a)
    (hzero : ∀ n, C n 0 = (n:R))
    (x₀ : R) (c : ℕ → ℕ → R)
    (hc : ∀ n, Odd n → ∀ a, C n a = Pullback.regular W e₁ x₀ c n a)
    (σ : R →+* S) (hsupp : ∀ a, π a ≠ 0 → IsUnit (σ (W a))) :
    ∃ h : Col d → ℕ, h (first hd) = 0 ∧ (∀ i, h i ≤ 6*d+2) ∧
      Separated univ (Pullback.shifted B hd (π e₁) (π e₂) h) ∧
      ∃ (b : Pullback.Bases (σ ∘ W) (Pullback.shifted B hd e₁ e₂ h))
        (v : Pullback.Forms B d),
        let D := targetValues b hd (σ x₀) (fun n k => σ (c n k))
        Telescope.NetLaw D.W (Pullback.basis (first hd)) ∧
        (∀ n, Odd n → ∀ q, D.W (n • q) = D.W q * D.C n q) ∧
        RepresentsAll hd h w v ∧
        (∀ m (hm : m < B^d), Pullback.sourcePrefix σ W C e₁ e₂ w m =
          prefixList D w v 0 (digits B d m hm)) ∧
        (∀ (M : ℕ) (T : Branch D B M),
          ∃ p : Family w, (∀ i, (p i).Nonnegative M) ∧
            ∀ m (hm : m < B^d), Pullback.sourcePrefix σ W C e₁ e₂ w m =
              flatPrefix T p (digits B d m hm)) ∧
        (∀ (K : Type*) [CommRing K], ExpandsOver K w v) := by
  obtain ⟨h,hr,hh,hs,b,v,hn,hm,hv,_,_,_,he⟩ :=
    Pullback.canonical_prefix e₂ π hd hB w hp hw hW hC hzero x₀ c hc σ hsupp
  let D := targetValues b hd (σ x₀) (fun n k => σ (c n k))
  have hrp : RepresentsAll hd h w v := hv
  have ht (m : ℕ) (hlt : m < B^d) :
      Pullback.sourcePrefix σ W C e₁ e₂ w m = originalPrefix D w v (digits B d m hlt) :=
    he m hlt
  refine ⟨h,hr,hh,hs,b,v,?_⟩
  refine ⟨hn,hm,hrp,?_,?_,?_⟩
  · intro m hlt
    exact (ht m hlt).trans (prefixList_original D w v _).symm
  · intro M T
    obtain ⟨p,hp,hs⟩ := unshifted_prefix T hB hrp
    exact ⟨p,hp,fun m hlt => (ht m hlt).trans (hs _)⟩
  · intro K _
    exact expands_over K hB hrp

/-! ## Inputs in Tate product notation

These lemmas construct the branch data from the ordinary Euler-product
formula and a cross-multiplied regular quotient formula. The latter
uses the Euler factors left after the geometric polynomial has removed
the linear factor. No invertibility of 1−Z at variable indices is used.
-/

/-- Use the lexicographic linear order of Pullback and Joint explicitly.
The underlying sum type also carries a different partial order. -/
def precedes (i k : Col d) : Prop := (Pullback.colOrder d).lt i k

local instance (i k : Col d) : Decidable (precedes i k) :=
  (Pullback.colOrder d).toDecidableLT i k

structure Parameters (R : Type*) [CommRing R] (d M : ℕ) where
  t : R
  nilpotent : t^(M+1) = 0
  γ : Rˣ
  U : Col d → Rˣ
  single : ∀ i, IsUnit (1 - (U i : R))
  pair : ∀ i k, precedes i k → IsUnit (1 - (↑(U i * U k) : R))

theorem theta_unit {t : R} (ht : t^(M+1) = 0) (z : Rˣ) (hz : IsUnit (1-(z:R))) :
    IsUnit (Boxes.theta M t z 1) := by
  rw [← Boxes.geomTheta_cancel]
  exact hz.mul (Boxes.geomTheta_unit ht z)

theorem paired_unit {t : R} (ht : t^(M+1) = 0) (z : Rˣ) :
    IsUnit (Boxes.pairedEuler M t z) := by
  have he := Boxes.geomTheta_unit ht z
  rw [Boxes.jacobi_regular ht z] at he
  exact isUnit_of_mul_isUnit_left he

namespace Parameters

variable (P : Parameters R d M)

def data : Joint.Bases R (Col d) 0 where
  lam := (Boxes.jacobi_unit P.nilpotent).unit
  g := P.γ * (Boxes.jacobi_unit P.nilpotent).unit
  U := P.U
  x i := (theta_unit P.nilpotent _ (P.single i)).unit
  y i k := if h : precedes i k then (theta_unit P.nilpotent _ (P.pair i k h)).unit else 1
  c _ := 1

theorem data_lam : (P.data.lam : R) = Boxes.jacobi M P.t :=
  (Boxes.jacobi_unit P.nilpotent).unit_spec

theorem data_scale : (P.data.g : R) =
    (P.γ : R) * (∏ i ∈ range M, (1-P.t^(i+1)))^3 := by
  rw [← Boxes.jacobi_product P.nilpotent, ← P.data_lam]
  rfl

theorem data_single (i : Col d) :
    (P.data.x i : R) = Boxes.theta M P.t (P.U i) 1 :=
  (theta_unit P.nilpotent _ (P.single i)).unit_spec

theorem data_pair {i k : Col d} (hik : precedes i k) :
    (P.data.y i k : R) = Boxes.theta M P.t (P.U i * P.U k) 1 := by
  simp only [data, dif_pos hik, IsUnit.unit_spec]

def Z (q : Col d → ℤ) := Scales.argument q P.U

def scale (q : Col d → ℤ) :=
  (Scales.thetaScale q P.data.g P.U P.data.x P.data.y).val

def netProduct (q : Col d → ℤ) :=
  P.scale q * ((1 - (P.Z q : R)) * (Boxes.pairedEuler M P.t (P.Z q) * Boxes.euler P.t M))

theorem netProduct_eq (q : Col d → ℤ) :
    P.netProduct q = Joint.ordinary M P.t P.data q := by
  rw [Joint.ordinary, Scales.value, Boxes.jacobi_theta P.nilpotent]
  rfl

def regularRelation (n : ℕ) (q : Col d → ℤ) (y : R) : Prop :=
  y * (P.scale q * Boxes.pairedEuler M P.t (P.Z q)) =
    P.scale (Scales.dilate (n:ℤ) q) *
      ((∑ i ∈ range n, Boxes.zp (P.Z q) i) * Boxes.pairedEuler M P.t (P.Z q ^ n))

theorem regularRelation_iff (n : ℕ) (q : Col d → ℤ) (y : R) :
    P.regularRelation n q y ↔ y = Joint.quotient P.nilpotent P.data n q := by
  have he := (Boxes.normalized_product_iff P.nilpotent (P.Z q) n
    (Boxes.normalized P.nilpotent (P.Z q) n)).mp rfl
  exact (Scales.regular_iff (n:ℤ) q P.data.g P.U P.data.x P.data.y
    (paired_unit P.nilpotent (P.Z q)) he y).symm

end Parameters

/-- Geometric data at bounded indices are enough. The Jacobi unit,
the theta denominators and the regular quotient are derived. -/
def Branch.fromProducts (P : Parameters R d M)
    (hw : ∀ q : Col d → ℤ, (∑ r, |q r|) ≤ Pullback.Hbound B d → D.W q = P.netProduct q)
    (hc : ∀ n, 1 ≤ n → n ≤ B → Odd n → ∀ q : Col d → ℤ,
      (∑ r, |q r|) ≤ Pullback.Hbound B d → P.regularRelation n q (D.C n q)) :
    Branch D B M where
  t := P.t
  nilpotent := P.nilpotent
  data := P.data
  jacobi := P.data_lam
  net q hq := (hw q hq).trans (P.netProduct_eq q)
  quotient n hn hb ho q hq := (P.regularRelation_iff n q _).mp (hc n hn hb ho q hq)

/-! ## A second geometric input criterion

On a branch where each nonzero bounded index has 1−Z invertible,
one may derive the regular quotient identification from the ordinary
formula and the multiplication law. At the zero vector its prescribed
value is used instead. This criterion is optional. The product
criterion above applies also in the presence of further collisions.
-/

theorem theta_substitute (M : ℕ) (t : R) (z : Rˣ) (n : ℕ) :
    Boxes.theta M t z n = Boxes.theta M t (z^(n:ℤ)) 1 := by
  simp only [Boxes.theta, Boxes.zp, Nat.cast_one, one_mul, zpow_mul]

theorem dilate_eq (q : Col d → ℤ) (n : ℕ) : Scales.dilate (n:ℤ) q = n • q := by
  funext i
  simp [Scales.dilate]

theorem quotient_law {t : R} (ht : t^(M+1) = 0) {a : ℕ}
    (A : Joint.Bases R (Col d) a) (q : Col d → ℤ) (n : ℕ) :
    Joint.quotient ht A n q * Joint.ordinary M t A q = Joint.ordinary M t A (n • q) := by
  rw [← dilate_eq]
  exact Scales.theta_quotient (n:ℤ) q A.g A.U A.x A.y (fun z => Boxes.theta M t z 1)
    (fun z => Boxes.normalized ht z n)
    (fun z => (Boxes.normalized_mul_theta ht z n).trans (theta_substitute M t z n))

theorem quotient_zero {t : R} (ht : t^(M+1) = 0) {a : ℕ}
    (A : Joint.Bases R (Col d) a) (n : ℕ) :
    Joint.quotient ht A n 0 = (n:R) := by
  change (Scales.quotientScale (n:ℤ) (fun _ => 0) A.g A.U A.x A.y).val *
    Boxes.normalized ht (Scales.argument (fun _ => 0) A.U) n = _
  rw [Scales.quotient_zero, Units.val_one, one_mul]
  simp only [Scales.argument, zpow_zero, prod_const_one, Boxes.normalized_at_one]

theorem ordinary_unit (P : Parameters R d M) (q : Col d → ℤ)
    (hz : IsUnit (1-(P.Z q : R))) : IsUnit (Joint.ordinary M P.t P.data q) :=
  (Scales.thetaScale q P.data.g P.U P.data.x P.data.y).isUnit.mul
    (theta_unit P.nilpotent (P.Z q) hz)

theorem degree_bound_mul {n : ℕ} (hn : n ≤ B) {q : Col d → ℤ}
    (hq : (∑ r, |q r|) ≤ Pullback.Hbound B d) :
    (∑ r, |(n • q) r|) ≤ (B:ℤ) * Pullback.Hbound B d := by
  simp only [Pi.smul_apply, nsmul_eq_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg n),
    ← mul_sum]
  exact mul_le_mul (Int.ofNat_le.mpr hn) hq (sum_nonneg fun _ _ => abs_nonneg _)
    (Int.natCast_nonneg B)

def Branch.fromOrdinary (P : Parameters R d M) (hB : 1 ≤ B)
    (hw : ∀ q : Col d → ℤ, (∑ r, |q r|) ≤ (B:ℤ) * Pullback.Hbound B d →
      D.W q = P.netProduct q)
    (hz : ∀ q : Col d → ℤ, q ≠ 0 → (∑ r, |q r|) ≤ Pullback.Hbound B d →
      IsUnit (1-(P.Z q : R)))
    (hc : ∀ n, 1 ≤ n → n ≤ B → Odd n → ∀ q : Col d → ℤ,
      (∑ r, |q r|) ≤ Pullback.Hbound B d → D.C n q * D.W q = D.W (n • q))
    (hzero : ∀ n, 1 ≤ n → n ≤ B → Odd n → D.C n 0 = (n:R)) :
    Branch D B M := by
  have hnet (q : Col d → ℤ) (hq : (∑ r, |q r|) ≤ Pullback.Hbound B d) :
      D.W q = Joint.ordinary M P.t P.data q := by
    have ht := degree_bound_mul hB hq
    rw [one_smul] at ht
    exact (hw q ht).trans (P.netProduct_eq q)
  refine ⟨P.t,P.nilpotent,P.data,P.data_lam,hnet,?_⟩
  intro n hp hb ho q hq
  by_cases hq₀ : q = 0
  · subst q
    rw [hzero n hp hb ho, quotient_zero]
  · apply (ordinary_unit P q (hz q hq₀ hq)).mul_right_cancel
    rw [quotient_law, ← hnet q hq, hc n hp hb ho q hq, hw _ (degree_bound_mul hb hq),
      P.netProduct_eq]

/-! ## Sums in the unexpanded theta notation -/

/-- The weighted box supplied to a subsequent summation plan. -/
def thetaWeighted (T : Branch D B M) (w : Word B d) (j : ℕ)
    (v : Pullback.Forms B d) (δ : Label d → ℤ) (u : Word B d) (l : Fin d) :=
  ∑ z ∈ box u l, thetaProduct T w j v δ z

theorem thetaWeighted_eq (T : Branch D B M) (hB : Odd B) (hv : RepresentsAll hd h w v)
    (hj : j < (schedule w).length) (δ : Label d → ℤ) (u : Word B d) (l : Fin d) :
    thetaWeighted T w j v δ u l =
      ∑ z ∈ box u l, affineTerm w D.W D.C v z j *
        Pullback.evaluate D.c (Pullback.total w v z j + δ) := by
  refine sum_congr rfl fun z _ => ?_
  exact (listed_theta T hB hv hj δ z).symm.trans (listed_eq D w j v δ z)

theorem thetaWeighted_prefix (T : Branch D B M) (hB : Odd B)
    (hv : RepresentsAll hd h w v) (δ : Label d → ℤ) (u : Word B d) :
    (∑ i : Step w, ∑ l : Fin d, thetaWeighted T w i.val v δ u l) =
      originalPrefix D w v u * Pullback.evaluate D.c δ := by
  rw [← prefixList_shift, prefixList, sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun z _ => ?_
  exact (listed_theta T hB hv i.isLt δ z).symm


#print axioms ordinaryCount_eq
#print axioms quotientCount_eq
#print axioms labelCount_eq
#print axioms counts
#print axioms ordinary_admissible
#print axioms quotient_admissible
#print axioms multiplier_bounds
#print axioms ordinary_product
#print axioms quotient_product
#print axioms external_product
#print axioms listed_eq
#print axioms listed_original
#print axioms summand_shift
#print axioms ordinary_affine
#print axioms quotient_affine
#print axioms ordinary_bound
#print axioms quotient_bound
#print axioms quadratic_poly
#print axioms external_poly
#print axioms global_extensions
#print axioms external_bound
#print axioms shifted_bound
#print axioms shifted_mass
#print axioms dimension
#print axioms mode_count
#print axioms mode_bound
#print axioms branch_bound
#print axioms tag_count
#print axioms side_bound
#print axioms listed_theta
#print axioms branch_flat
#print axioms original_flat
#print axioms shifted_flat
#print axioms box_count
#print axioms prefixList_original
#print axioms prefixList_shift
#print axioms all_edges
#print axioms all_branches
#print axioms branch_fubini
#print axioms weighted_branches
#print axioms unshifted_prefix
#print axioms expands_over
#print axioms prefix_interface
#print axioms theta_unit
#print axioms paired_unit
#print axioms Parameters.data_lam
#print axioms Parameters.data_scale
#print axioms Parameters.data_single
#print axioms Parameters.data_pair
#print axioms Parameters.netProduct_eq
#print axioms Parameters.regularRelation_iff
#print axioms Branch.fromProducts
#print axioms theta_substitute
#print axioms dilate_eq
#print axioms quotient_law
#print axioms quotient_zero
#print axioms ordinary_unit
#print axioms degree_bound_mul
#print axioms Branch.fromOrdinary
#print axioms thetaWeighted_eq
#print axioms thetaWeighted_prefix

end
end ECIdentity.Edge

