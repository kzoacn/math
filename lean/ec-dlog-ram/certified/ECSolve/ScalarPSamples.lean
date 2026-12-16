import ECSolve.ScalarPIterate

/-!
# Sampling and translating exponent programs

Each call evaluates a combined exponent at a single in-box point.
The short-side mask is computed before calling the exponent program.
-/

namespace ECSolve.Scalar

open ECSolve.TraceCRT.BinaryPT ECIdentity

variable {I J : Type} {X : I → Tree} {Y : J → Tree} {ι : J → I}
    {d : I → ℕ} {σ β : I → Type} {B : ∀ i, Domain (σ i) (d i)}
    {f : ∀ i, (σ i → ℤ) → ℤ} {x : ∀ i, Fin (d i) → ℤ}

def PValues (X : I → Tree) {d : I → ℕ} {σ : I → Type} (B : ∀ i, Domain (σ i) (d i))
    (f : ∀ i, (σ i → ℤ) → ℤ) : Prop :=
  ∀ {J : Type} {Y : J → Tree} {ι : J → I}, Sub X Y ι →
    ∀ {x : ∀ j, Fin (d (ι j)) → ℤ}, PF Y x → (∀ j, (B (ι j)).Inside (x j)) →
      P Y (fun j => f (ι j) ((B (ι j)).point (x j)))

theorem PValues.pull (hf : PValues X B f) (s : Sub X Y ι) :
    PValues Y (fun j => B (ι j)) (fun j => f (ι j)) :=
  fun {_ _ _} t {_} hx hi => hf (s.trans t) hx hi

theorem combined_bits [∀ i, Pack (β i)] [∀ i, Fintype (β i)]
    {a : ∀ i, β i → ℕ} {p : ∀ i, β i → (σ i → ℤ) → ℤ}
    (e : PEnumerable X β) (ha : PF X a) (hp : PExponent X B p) :
    PValues X B (fun i => ExactNode.combined (a i) (p i)) := by
  intro J Y ι s x hx hi
  unfold ExactNode.combined
  refine (e.pull s).sum ?_ list_isum
  intro J' Z κ t k hk
  exact (ha (s.trans t) hk).intCast.imul (hp (s.trans t) hk
    (x := fun r => x (κ r)) (fun {_ _ _} u {_} hl => hx (t.trans u) hl) (fun r => hi (κ r)))

theorem inside_bits (hB : PDomain X B) (hx : PF X x) :
    P X (fun i => decide ((B i).Inside (x i))) := by
  refine (PEnumerable.fin hB.dim hB.small).all
    (q := fun i j => 0 ≤ x i j ∧ x i j < (B i).length j) ?_
  intro J Y ι s j hj
  have hv := hx s hj
  exact (((P.const Y (0 : ℤ)).ile hv).band
    (hv.ilt (hB.length s hj).intCast)).congr fun _ => by simp

theorem read_bits (hB : PDomain X B) (hf : PValues X B f) (hx : PF X x) :
    P X (fun i => (B i).read (f i) (x i)) := by
  apply (inside_bits hB hx).branch
  · let q (i : I) := decide ((B i).Inside (x i)) = true
    have hs := Sub.restrict X q
    have hi (j : Subtype q) : (B j.val).Inside (x j.val) := of_decide_eq_true j.property
    have h := hf hs (x := fun j => x j.val)
      (fun {_ _ _} t {_} hj => hx (hs.trans t) hj) hi
    exact h.congr fun j => (if_pos (hi j)).symm
  · exact (P.const _ (0 : ℤ)).congr fun j =>
      (if_neg (of_decide_eq_false j.property)).symm

theorem step_bits {a : ∀ i, Fin (d i)} (ha : P X a) : PF X (fun i => step (a i)) := by
  intro J Y ι s b hb
  exact ((ha.pull s).eq hb).ite (P.const Y (1 : ℤ)) (P.const Y 0)

theorem pair_bits {a b : ∀ i, Fin (d i)} (ha : P X a) (hb : P X b) :
    PF X (fun i => step (a i) + step (b i)) :=
  fun {_ _ _} s {_} hc => (step_bits ha s hc).iadd (step_bits hb s hc)

theorem read_zero_bits (hB : PDomain X B) (hf : PValues X B f) :
    P X (fun i => (B i).read (f i) 0) :=
  read_bits (x := fun _ => 0) hB hf (fun {_ Y _} _ {_} _ => P.const Y (0 : ℤ))

theorem second_bits (hB : PDomain X B) (hf : PValues X B f)
    {a b : ∀ i, Fin (d i)} (ha : P X a) (hb : P X b) :
    P X (fun i => Newton.second ((B i).read (f i)) (a i) (b i)) := by
  have h₂ := read_bits hB hf (x := fun i => step (a i) + step (b i)) (pair_bits ha hb)
  have ha' := read_bits hB hf (x := fun i => step (a i)) (step_bits ha)
  have hb' := read_bits hB hf (x := fun i => step (b i)) (step_bits hb)
  exact ((h₂.iadd (read_zero_bits hB hf)).isub ha').isub hb'

theorem first_bits (hB : PDomain X B) (hf : PValues X B f)
    {a : ∀ i, Fin (d i)} (ha : P X a) :
    P X (fun i => Newton.first ((B i).read (f i)) (a i)) := by
  have ha' := read_bits hB hf (x := fun i => step (a i)) (step_bits ha)
  exact ((P.const X (2 : ℤ)).imul (ha'.isub (read_zero_bits hB hf))).isub (second_bits hB hf ha ha)

end ECSolve.Scalar
