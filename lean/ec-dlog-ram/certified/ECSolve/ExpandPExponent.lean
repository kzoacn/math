import ECSolve.ExpandPTags
import ECSolve.ScalarProgram

/-!
# Uniform integer exponent access for the scalar phase solver

The exponent reader runs on individual offset vectors. All internal
sums use the digit, factor or column indices. This supplies the program
hypotheses of the scalar reduction with a dimension at most 8d.
-/

namespace ECSolve.Expand.Bits

open ECSolve.TraceCRT.BinaryPT ECIdentity ECIdentity.Digits
open ECIdentity.Joint ECIdentity.ExplicitPowers

attribute [local instance] Pullback.colOrder

variable {I : Type} {X : I → Tree} {B d K : I → ℕ} {w u : ∀ i, Word (B i) (d i)}
    {v : ∀ i, Pullback.Forms (B i) (d i)} {r : ∀ i, Request (w i)}

theorem ordinary_entry {q : ∀ i, Col (d i) → ℤ} {t : ∀ i, Edge.Tag (d i)} {l : I → ℤ}
    (hd : P X d) (hs : Small X d) (hq : PF X q) (hl : P X l) (ht : P X t) :
    P X (fun i => ordinaryE (q i) (l i) (t i)) :=
  ordinaryTag (a := fun i => Edge.labelCount (d i)) (v := q) hd hs hq hl (.self X) ht

theorem quotient_entry {q : ∀ i, Col (d i) → ℤ} {t : ∀ i, Edge.Tag (d i)} {b : I → ℕ}
    {s : I → Fin 4} {p : I → Triple} (hd : P X d) (hs : Small X d) (hq : PF X q)
    (hb : P X b) (hm : P X s) (hp : P X p) (ht : P X t) :
    P X (fun i => quotientE (q i) (b i) (s i) (p i) (t i)) :=
  quotientTag (a := fun i => Edge.labelCount (d i)) (v := q) hd hs hq hb hm hp (.self X) ht

theorem ext_entry {q : ∀ i, Fin (Edge.labelCount (d i)) → ℤ} {t : ∀ i, Edge.Tag (d i)}
    (hq : PF X q) (ht : P X t) : P X (fun i => externalE (q i) (t i)) :=
  externalTag (d := d) (q := q) hq (.self X) ht

namespace Entry

variable (a : Entry X K w u v r) {x : ∀ i, Fin (dimension (r i)) → ℤ}

include a

theorem parameter_power (hx : PF X x) :
    P X (fun i => T (r i).2.2
      (readPoint (u i) ((boxDomain (K i) (u i) (r i)).point (x i)))) := by
  unfold T
  apply P.nadd
  · apply Columns.Bits.sumFinNat a.hCount a.hSmall
    intro J Y σ s j hj
    exact triangle (a.read_ordinary hx s hj)
  · apply Columns.Bits.sumFinNat a.kCount a.kSmall
    intro J Y σ s j hj
    exact parameter (a.mode s hj) (a.read_quotient hx s hj)

theorem unit_power {t : ∀ i, Edge.Tag (d i)} (ht : P X t) (hx : PF X x) :
    P X (fun i => E (mult (w i) (r i).2.1)
      (ordinaryIndex (w i) (r i).2.1 (v i))
      (quotientIndex (w i) (r i).2.1 (v i))
      (extIndex (w i) (r i).2.1 (v i)) (r i).2.2 (t i)
      (readPoint (u i) ((boxDomain (K i) (u i) (r i)).point (x i)))) := by
  unfold E
  apply P.iadd
  · apply P.iadd
    · apply Columns.Bits.sumFinInt a.hCount a.hSmall
      intro J Y σ s j hj
      have b := a.pull s
      have hv : PF Y (fun i => ordinaryIndex (w (σ i)) (r (σ i)).2.1 (v (σ i))
          (j i) (readPoint (u (σ i))
            ((boxDomain (K (σ i)) (u (σ i)) (r (σ i))).point (x (σ i)))).1) :=
        b.ordinary_index (z := fun i => (readPoint (u (σ i))
          ((boxDomain (K (σ i)) (u (σ i)) (r (σ i))).point (x (σ i)))).1)
          hj (b.read_digits (x := fun i => x (σ i)) (hx.pull s))
      exact ordinary_entry b.pd b.sd hv (a.read_ordinary hx s hj) (ht.pull s)
    · apply Columns.Bits.sumFinInt a.kCount a.kSmall
      intro J Y σ s j hj
      have b := a.pull s
      have hv : PF Y (fun i => quotientIndex (w (σ i)) (r (σ i)).2.1 (v (σ i))
          (j i) (readPoint (u (σ i))
            ((boxDomain (K (σ i)) (u (σ i)) (r (σ i))).point (x (σ i)))).1) :=
        b.quotient_index (z := fun i => (readPoint (u (σ i))
          ((boxDomain (K (σ i)) (u (σ i)) (r (σ i))).point (x (σ i)))).1)
          hj (b.read_digits (x := fun i => x (σ i)) (hx.pull s))
      exact quotient_entry b.pd b.sd hv (a.multiplier s hj) (a.mode s hj)
        (a.read_quotient hx s hj) (ht.pull s)
  · let z := fun i => (readPoint (u i) ((boxDomain (K i) (u i) (r i)).point (x i))).1
    exact ext_entry (d := d) (q := fun i j => extIndex (w i) (r i).2.1 (v i) j (z i))
      (a.ext_index (z := z) (a.read_digits (x := x) hx)) ht

theorem shifted {i : ∀ t, EdgeSlot (d t)} (hi : P X i) (hx : PF X x) :
    P X (fun t => explicitExponent (v t) (K t) (u t) (r t) (i t)
      ((boxDomain (K t) (u t) (r t)).point (x t))) := by
  apply hi.sumCases
  · intro J Y σ s j he _
    exact ((a.parameter_power hx).intCast.pull s).congr fun t => by rw [he]; rfl
  · intro J Y σ s j he hj
    apply hj.sumCases
    · intro U Z τ t k hf hk
      have st := s.trans t
      have hq := (a.pull st).unit_power (x := fun i => x (σ (τ i))) hk (hx.pull st)
      exact (hq.iadd (a.toInput.shift.intCast.pull st)).congr fun t => by rw [he, hf]; rfl
    · intro U Z τ t k hf _
      exact (a.toInput.shift.intCast.pull (s.trans t)).congr fun t => by rw [he, hf]; rfl

theorem exponent :
    Scalar.PExponent X (fun i => boxDomain (K i) (u i) (r i))
      (fun i => explicitExponent (v i) (K i) (u i) (r i)) := by
  intro J Y σ s j y hj hy _
  exact (a.pull s).shifted hj hy

omit a in
theorem len_bound (K : ℕ) {B d : ℕ} {w : Word B d} (u : Word B d) (r : Request w)
    (i : Edge.Axis w r.2.1.val) : (boxDomain K u r).len i ≤ 2*K+B+2 := by
  have hb (j : Fin (Edge.quotientCount w r.2.1.val)) : mult w r.2.1 j ≤ B := by
    unfold mult quotientArg
    cases quotientOrder w r.2.1 j with
    | inl _ => exact (piece_bound r.2.1.isLt).2.2.1.le
    | inr _ => exact le_rfl
  exact len_le hb K _ r.2.2 u r.1 i

omit a in
theorem dim_width (sd : Small X (fun i => (d i+1)^(d i+1))) :
    Small X (fun i => (dimension (r i)+1)^(dimension (r i)+1)) := by
  have c : Small X (fun i => 8^(d i+1)) := Scalar.PowerSmall.const sd 8
  refine ((c.mul sd).pow 8).mono ?_
  intro i
  have h : dimension (r i)+1 ≤ 8*(d i+1) := by have := dimension_le (r i); omega
  rw [← mul_pow, ← pow_mul, mul_comm (d i+1) 8]
  exact (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by omega) h)

theorem reply {L : I → Type} [∀ i, Field (L i)] [∀ i, Pack (L i)]
    {enc : ∀ i, Reassembly.Encoding (L i)} {run : Scalar.Solver}
    {b : ∀ i, EdgeSlot (d i) → L i}
    (e : Scalar.PEncoding X enc) (sd : Small X (fun i => (d i+1)^(d i+1)))
    (hr : Scalar.PolynomialSolver run) (hb : PF X b) :
    P X (fun i => explicitReply run (enc i) (v i) (K i) (u i) (b i) (r i)) :=
  Scalar.node_program a.domain e (slotEnumerable a.pd a.sd) hb a.exponent
    a.toInput.degree a.toInput.degreeSmall a.toInput.side a.toInput.sideSmall
    (dim_width sd) hr (fun i => len_bound (K i) (u i) (r i))

end Entry
end ECSolve.Expand.Bits
