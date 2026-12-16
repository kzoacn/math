import ECIdentity.MixedRecovery
import ECIdentity.ExactNode

/-!
# From one original-field mixed sum to rounded quadratic sums

For a radix box with bounded affine index vectors, the theorem chooses
an exponent budget *before* the auxiliary primes and branches. At every
eligible prime and branch it selects one node set, a generator and a
family of integral quadratic phases. Accurate numerical inputs to these
phases suffice for exact reconstruction of the original field sum.

The hypotheses include the specialized geometric formulas for individual
net and regular factors on each branch. They do not prescribe a value for
a sum over a box, a node or an interpolated polynomial. The theorem is
algebraic and analytic in this sense. It is not a running-time theorem.
-/

noncomputable section

namespace ECIdentity.Synthesis

open Finset Digits Joint Reassembly MixedRecovery
open Flatten (Jet)
open Uniqueness (cut)

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {B d h k a K ℓ : ℕ}

abbrev Product (ι : Type*) [Fintype ι] (B d h k : ℕ) :=
  Mixed ι (Word B d) (Fin h) (Fin k)

abbrev Ext (B d a : ℕ) := Word B d → Fin a → ℤ

/-- The index assumptions here are properties of integer forms, independent
of all auxiliary rings. -/
structure Layout (M : Product ι B d h k) (q : Ext B d a) (J : Fin a → ℕ)
    (u : Word B d) (l : Fin d) : Prop where
  box : M.box = Digits.box u l
  hv : ∀ i r, IntAffine (fun z => M.v z i r)
  hw : ∀ j r, IntAffine (fun z => M.w z j r)
  hq : ∀ i, Joint.Poly digitsVec 2 (fun z => q z i)
  bound : ∀ z ∈ M.box, ∀ i ∈ univ, |q z i| ≤ (J i : ℤ)
  sizeW : h ≤ 4*d-1
  sizeC : k ≤ d
  mult : ∀ j, M.b j ≤ B

/-- The branch supplies the Tate identities for each individual factor.
The external bases are precisely the reductions of their separate lifts. -/
structure Model (M : Product ι B d h k) (K ℓ : ℕ) (x : JetHeight.Var ι → Polynomial ℤ)
    (c : Fin a → Polynomial ℤ) where
  frame : Mixed.Frame M K ℓ x
  t : Jet (ZMod ℓ) K
  tn : t ≠ 0
  ht : t^(K+1) = 0
  A : (ι → Bool) → Joint.Bases (Jet (ZMod ℓ) K) ι a
  jac : ∀ ε, (A ε).lam.val = Boxes.jacobi K t
  ord : ∀ ε z, z ∈ M.box → ∀ i,
    (frame.fib ε).φ (JetSpecialize.signedValue (M.v z i)) =
      Joint.ordinary K t (A ε) (M.v z i)
  reg : ∀ ε z, z ∈ M.box → ∀ j,
    (frame.fib ε).φ (JetQuotient.quotient M.first (M.b j) (M.w z j)) =
      Joint.quotient ht (A ε) (M.b j) (M.w z j)
  ext : ∀ ε i, ((A ε).c i).val = cut (ZMod ℓ) K (jetMap ℓ (c i))

variable {M : Product ι B d h k} {x : JetHeight.Var ι → Polynomial ℤ}
variable {c : Fin a → Polynomial ℤ}
variable {q : Ext B d a} {J : Fin a → ℕ} {u : Word B d} {l : Fin d}

def fullExp (q : Ext B d a) (J : Fin a → ℕ) (i : Fin a) (z : Word B d) : ℤ :=
  q z i + J i

omit [LinearOrder ι] in
theorem Layout.exp (L : Layout M q J u l) (i : Fin a) :
    Joint.Poly digitsVec 2 (fullExp q J i) :=
  (L.hq i).add (Joint.Poly.const _)

theorem ext_value (P : Model M K ℓ x c) (L : Layout M q J u l)
    (ε : ι → Bool) (z : Word B d) (hz : z ∈ M.box) :
    Joint.external (P.A ε) (fun i => fullExp q J i z) =
      ∏ i, (cut (ZMod ℓ) K (jetMap ℓ (c i))) ^ shifted q J z i := by
  refine prod_congr rfl fun i hi => ?_
  have hn : 0 ≤ q z i + (J i : ℤ) := by
    obtain ⟨hl,_⟩ := abs_le.mp (L.bound z hz i hi)
    omega
  rw [← P.ext ε i, shifted, ← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg hn]
  rfl

theorem weighted_eq (P : Model M K ℓ x c) (L : Layout M q J u l) (ε : ι → Bool) :
    Flatten.weighted P.ht (P.A ε) M.b (fun i z => M.v z i)
        (fun j z => M.w z j) (fullExp q J) u l =
      M.sumAt (P.frame.fib ε) univ (cut (ZMod ℓ) K ∘ jetMap ℓ ∘ c) (shifted q J) := by
  rw [Flatten.weighted, ← L.box, Mixed.sumAt]
  refine sum_congr rfl fun z hz => ?_
  simp only [Mixed.value, map_mul, map_prod, P.ord ε z hz, P.reg ε z hz,
    ext_value P L ε z hz, Function.comp_apply]

/-- A finite collection of integer-valued phase polynomials at the
nodes. This is an existence statement about inputs to numerical queries.
The collection need not be stored in memory as a table. -/
structure Table (ℓ d h k : ℕ) where
  nodes : Finset (ZMod ℓ)
  generator : ZMod ℓ
  phase : Mode k → ZMod ℓ → MvPolynomial (Axis d h k) ℚ

structure Approx (d h k : ℕ) where
  root : ℚ → ℂ
  phase : Mode k → MvPolynomial (Axis d h k) ℚ → ℂ

namespace Table

def evaluate (T : Table ℓ d h k) (hp : ℓ.Prime) (K : ℕ) (A : Approx d h k) :
    Jet (ZMod ℓ) K :=
  letI : Fact ℓ.Prime := ⟨hp⟩
  ExactNode.assemble K T.nodes T.generator T.phase A.root A.phase

def valid (T : Table ℓ d h k) (hp : ℓ.Prime) (M : Product ι B d h k)
    (K N : ℕ) (u : Word B d) (l : Fin d) : Prop :=
  letI : Fact ℓ.Prime := ⟨hp⟩
  ExactNode.PhaseTable (fun s => flatBox K h M.b s u l) K N T.nodes T.generator T.phase

def accurate (T : Table ℓ d h k) (M : Product ι B d h k)
    (K : ℕ) (u : Word B d) (l : Fin d) (A : Approx d h k) : Prop :=
  ExactNode.RootsAccurate ℓ (2*K+B+2) (8*d-1) A.root ∧
    ∀ s z, z ∈ T.nodes → ExactNode.PhaseAccurate ℓ (2*K+B+2) (8*d-1)
      (flatBox K h M.b s u l) (A.phase s) (T.phase s z)

end Table

abbrev Batch (ι : Type*) (ℓ d h k : ℕ) := (ι → Bool) → Table ℓ d h k
abbrev Replies (ι : Type*) (d h k : ℕ) := (ι → Bool) → Approx d h k

def Model.combine (P : Model M K ℓ x c) (hp : ℓ.Prime)
    (T : Batch ι ℓ d h k) (A : Replies ι d h k) : Mixed.Local M K ℓ x :=
  ⟨P.frame,fun ε => (T ε).evaluate hp K (A ε)⟩

/-- N is fixed before any auxiliary prime or branch is selected. -/
def Certified (M : Product ι B d h k) (q : Ext B d a) (J : Fin a → ℕ)
    (u : Word B d) (l : Fin d) (K N : ℕ) : Prop :=
    ∀ (ℓ : ℕ) (hp : ℓ.Prime),
      K*N + K*(1+2*Fintype.card (Tag ι a)) < ℓ →
      ∀ (x : JetHeight.Var ι → Polynomial ℤ) (c : Fin a → Polynomial ℤ)
        (P : Model M K ℓ x c),
      ∃ T : Batch ι ℓ d h k,
        (∀ ε, (T ε).valid hp M K N u l) ∧
        ∀ A : Replies ι d h k, (∀ ε, (T ε).accurate M K u l (A ε)) →
          (P.combine hp T A).exact univ c (shifted q J)

theorem with_budget (L : Layout M q J u l) {N : ℕ} {Z : Tag ι a → ℕ}
    (F : Flatten.Family.{0} K M.b (fun i z => M.v z i)
        (fun j z => M.w z j) (fullExp q J))
    (hF : F.Bound Z N) : Certified M q J u l K N := by
  intro ℓ hp hcard x c P
  letI : Fact ℓ.Prime := ⟨hp⟩
  have good (ε : ι → Bool) :
      ExactNode.AtPrecision (fun s => flatBox K h M.b s u l) N (2*K+B+2) (8*d-1)
        (M.sumAt (P.frame.fib ε) univ (cut (ZMod ℓ) K ∘ jetMap ℓ ∘ c) (shifted q J)) := by
    rw [← weighted_eq P L ε]
    have hplan := F.box_plan (𝕜 := ZMod ℓ) hF (by simpa only [ZMod.card] using hcard)
      P.tn P.ht (P.A ε) (P.jac ε) u l
    exact ExactNode.at_precision hplan
      (fun s => ExactNode.flat_precision L.mult L.sizeW L.sizeC K s u l)
  have ex (ε : ι → Bool) : ∃ t : Table ℓ d h k,
      t.valid hp M K N u l ∧ ∀ A, t.accurate M K u l A →
      t.evaluate hp K A =
        M.sumAt (P.frame.fib ε) univ (cut (ZMod ℓ) K ∘ jetMap ℓ ∘ c) (shifted q J) := by
    obtain ⟨nodes,g,f,hf,he⟩ := good ε
    exact ⟨⟨nodes,g,f⟩,hf,fun A hA => he A.root A.phase hA.1 hA.2⟩
  choose T hT using ex
  exact ⟨T,fun ε => (hT ε).1,fun A hA ε => (hT ε).2 (A ε) (hA ε)⟩

theorem one_prime (K : ℕ) (L : Layout M q J u l) :
    ∃ N : ℕ, Certified M q J u l K N := by
  obtain ⟨F⟩ := Flatten.uniform_flat.{0} K M.b
    (v := fun i z => M.v z i) (w := fun j z => M.w z j) (Q := fullExp q J)
    L.hv L.hw L.exp
  exact ⟨_,with_budget L F F.canonical_bound⟩

/-- The phase tables work for every collection of replies at the stated
precision. In this definition the right-hand side is the original
finite-field weighted sum, while the left-hand side uses just the
finite phase tables, the ordinate branches, and explicit arithmetic. -/
def RecoveryOf {F : Type*} [Field F] (E : Encoding F)
    {y : JetHeight.Var ι → F} (T : Fibre y)
    (M : Product ι B d h k) (J : Fin a → ℕ)
    (u : Word B d) (l : Fin d) (b : Fin a → F) (c₀ : ι → ℤ)
    (N : ℕ) (S : Finset ℕ) (hS : ∀ i ∈ S, i.Prime) (answer : F) : Prop :=
    let K := M.truncation E univ J
      ∀ P : ∀ i : ℕ, i ∈ S → Model M K i (E.family c₀ y) (fun j => E.lift 1 (b j)),
      ∃ G : ∀ i : ℕ, i ∈ S → Batch ι i d h k,
        (∀ i hi ε, (G i hi ε).valid (hS i hi) M K N u l) ∧
        ∀ A : ∀ i : ℕ, i ∈ S → Replies ι d h k,
          (∀ i hi ε, (G i hi ε).accurate M K u l (A i hi ε)) →
          let data := Mixed.allData
            (fun i hi => (P i hi).combine (hS i hi) (G i hi) (A i hi))
          readValue K S (fun i => join K (data i)) E.α /
              (T.φ (JetQuotient.delta ι)^M.exponent * ∏ j, b j ^ J j) =
            answer

def Reconstruction {F : Type*} [Field F] (E : Encoding F)
    {y : JetHeight.Var ι → F} (T : Fibre y)
    (M : Product ι B d h k) (q : Ext B d a) (J : Fin a → ℕ)
    (u : Word B d) (l : Fin d) (b : Fin a → F) (c₀ : ι → ℤ)
    (N : ℕ) (S : Finset ℕ) (hS : ∀ i ∈ S, i.Prime) : Prop :=
  RecoveryOf E T M J u l b c₀ N S hS (∑ z ∈ M.box, T.φ (M.value z) * ∏ j, b j ^ q z j)

theorem finish {F : Type*} [Field F] (E : Encoding F)
    {y : JetHeight.Var ι → F} (T : Fibre y) (L : Layout M q J u l)
    (b : Fin a → F) (c₀ : ι → ℤ) {C N : ℕ}
    (hC : 1 + E.m*E.p ≤ C) (hc : ∀ i, (c₀ i).natAbs + E.m*E.p ≤ C)
    (hb : ∀ i, b i ≠ 0) (hN : Certified M q J u l (M.truncation E univ J) N)
    (S : Finset ℕ) (hS : ∀ i ∈ S, i.Prime) (hbits : M.bits univ J C + 4 ≤ S.card)
    (hbound : ∀ i ∈ S,
      M.truncation E univ J*N + M.truncation E univ J*(1+2*Fintype.card (Tag ι a)) < i) :
    Reconstruction E T M q J u l b c₀ N S hS := by
  intro P
  choose G hg using fun i hi => hN i (hS i hi) (hbound i hi) _ _ (P i hi)
  refine ⟨G,fun i hi => (hg i hi).1,?_⟩
  intro A hA data
  exact M.exact_mixed E T univ b q J c₀ hC hc (fun i _ => hb i)
    L.bound hS hbits (fun i hi => (P i hi).combine (hS i hi) (G i hi) (A i hi))
    (fun i hi => (hg i hi).2 (A i hi) (hA i hi))

/-- Accuracy implication for one simultaneous product in the actual
target field. The input branches are independent over different primes.
Clearing the whole product takes place before specialization. The only
division in the target field is by the fixed nonzero denominator. -/
theorem exact_box {F : Type*} [Field F] (E : Encoding F)
    {y : JetHeight.Var ι → F} (T : Fibre y) (L : Layout M q J u l)
    (b : Fin a → F) (c₀ : ι → ℤ) {C : ℕ}
    (hC : 1 + E.m*E.p ≤ C) (hc : ∀ i, (c₀ i).natAbs + E.m*E.p ≤ C)
    (hb : ∀ i, b i ≠ 0) :
    let K := M.truncation E univ J
    ∃ N : ℕ, ∀ (S : Finset ℕ) (hS : ∀ i ∈ S, i.Prime),
      M.bits univ J C + 4 ≤ S.card →
      (∀ i ∈ S, K*N + K*(1+2*Fintype.card (Tag ι a)) < i) →
      Reconstruction E T M q J u l b c₀ N S hS := by
  intro K
  obtain ⟨N,hN⟩ := one_prime K L
  exact ⟨N,finish E T L b c₀ hC hc hb hN⟩

end ECIdentity.Synthesis

#print axioms ECIdentity.Synthesis.Layout.exp
#print axioms ECIdentity.Synthesis.ext_value
#print axioms ECIdentity.Synthesis.weighted_eq
#print axioms ECIdentity.Synthesis.with_budget
#print axioms ECIdentity.Synthesis.one_prime
#print axioms ECIdentity.Synthesis.finish
#print axioms ECIdentity.Synthesis.exact_box

