import ECSolve.ScalarPPhase
import ECSolve.ScalarSolve
import ECSolve.PrimaryField

/-!
# Program inputs for finite-field sums

No array indexed by all lattice points is an input. An exponent
evaluator needs to run only inside its box, on a supplied coordinate
vector. The slot enumeration, field access and side lengths are
uniform over the entire input family.
-/

namespace ECSolve.Scalar

open ECSolve.TraceCRT.BinaryPT ECIdentity.Reassembly

variable {I J : Type} {X : I → Tree} {Y : J → Tree} {ι : J → I}
    {d : I → ℕ} {σ β K : I → Type}

structure PEncoding (X : I → Tree) {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
    (E : ∀ i, Encoding (K i)) : Prop where
  field : PField X K
  characteristic : P X (fun i => (E i).p)
  dimension : P X (fun i => (E i).m)
  small : Small X (fun i => (E i).m)
  alpha : P X (fun i => (E i).α)
  digits : PF₂ X (fun i => (E i).digits)

theorem PEncoding.pull [∀ i, Field (K i)] [∀ i, Pack (K i)]
    {E : ∀ i, Encoding (K i)} (h : PEncoding X E) (s : Sub X Y ι) :
    PEncoding Y (fun j => E (ι j)) where
  field := h.field.pull s
  characteristic := h.characteristic.pull s
  dimension := h.dimension.pull s
  small := h.small.pull s
  alpha := h.alpha.pull s
  digits := fun {_ _ _} t {_ _} ha hb => h.digits (s.trans t) ha hb

structure PDomain (X : I → Tree) {d : I → ℕ} {σ : I → Type}
    (B : ∀ i, Domain (σ i) (d i)) : Prop where
  dim : P X d
  small : Small X d
  length : PF X (fun i => (B i).length)

variable {B : ∀ i, Domain (σ i) (d i)}

theorem PDomain.pull (h : PDomain X B) (s : Sub X Y ι) :
    PDomain Y (fun j => B (ι j)) where
  dim := h.dim.pull s
  small := h.small.pull s
  length := fun {_ _ _} t {_} ha => h.length (s.trans t) ha

def PEnumerable (X : I → Tree) (β : I → Type) [∀ i, Pack (β i)] : Prop :=
  ∃ xs : ∀ i, List (β i), P X xs ∧ ∀ i, (xs i).Nodup ∧ ∀ a, a ∈ xs i

variable [∀ i, Pack (β i)]

theorem PEnumerable.pull (h : PEnumerable X β) (s : Sub X Y ι) :
    PEnumerable Y (fun j => β (ι j)) := by
  obtain ⟨xs,hxs,hs⟩ := h
  exact ⟨fun j => xs (ι j),hxs.pull s,fun j => hs (ι j)⟩

def PExponent (X : I → Tree) {d : I → ℕ} {σ β : I → Type} [∀ i, Pack (β i)]
    (B : ∀ i, Domain (σ i) (d i)) (p : ∀ i, β i → (σ i → ℤ) → ℤ) : Prop :=
  ∀ {J : Type} {Y : J → Tree} {ι : J → I}, Sub X Y ι →
    ∀ {a : ∀ j, β (ι j)} {x : ∀ j, Fin (d (ι j)) → ℤ}, P Y a → PF Y x →
      (∀ j, (B (ι j)).Inside (x j)) →
      P Y (fun j => p (ι j) (a j) ((B (ι j)).point (x j)))

variable {p : ∀ i, β i → (σ i → ℤ) → ℤ}

theorem PExponent.pull (hp : PExponent X B p) (s : Sub X Y ι) :
    PExponent Y (fun j => B (ι j)) (fun j => p (ι j)) :=
  fun {_ _ _} t {_ _} ha hx hi => hp (s.trans t) ha hx hi

theorem PExponent.shift {n : I → ℕ} (hp : PExponent X B p) (hn : P X n) :
    PExponent X B (fun i => Scalar.shift (n i) (p i)) :=
  fun {_ _ _} s {_ _} ha hx hi => (hp s ha hx hi).iadd (hn.pull s).intCast

end ECSolve.Scalar
