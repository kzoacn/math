import ECSolve.ScalarPOrdinary

/-!
# Uniform signed and nonnegative power-sum programs

The programs require an enumerator for the bases, an in-box exponent
program and a phase program for the explicit range of queries. Only
the numerical exponent budget, dimension, presentation degree and
number of bases need to fit the polynomial range of the input tree.
The sides and characteristic can be exponentially larger.
-/

namespace ECSolve.Scalar

open ECSolve.TraceCRT.BinaryPT ECIdentity.Reassembly

variable {I : Type} {X : I → Tree} {d H L J : I → ℕ}
    {σ β K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)] {E : ∀ i, Encoding (K i)}
    [∀ i, Fintype (β i)] [∀ i, Pack (β i)] {B : ∀ i, Domain (σ i) (d i)}
    {b : ∀ i, β i → K i} {p : ∀ i, β i → (σ i → ℤ) → ℤ} {run : Solver}

theorem shifted_bits (hB : PDomain X B) (hE : PEncoding X E)
    (e : PEnumerable X β) (hb : PF X b) (hp : PExponent X B p)
    (hh : P X H) (sh : Small X H) (hl : P X L) (hj : P X J) (sj : Small X J)
    (hsol : Supplied X d L
      (fun i => cap (E i) (d i) (H i + Fintype.card (β i) * J i) (L i)) run)
    (hw : ∀ i j, (B i).len j ≤ L i) :
    P X (fun i => (B i).shifted run (E i) (J i) (H i) (L i) (b i) (p i)) := by
  have h := hh.nadd (e.size.1.nmul hj)
  have hs := sh.add (e.size.2.mul sj)
  refine hE.field.div (ordinary_bits hB hE e hb (PExponent.shift hp hj) h hs hl hsol hw) ?_
  refine e.prod ?_ (fun xs => hE.field.prod xs)
  intro R Z ι s j hval
  exact (hE.field.pull s).pow (hb s hval) (hj.pull s)

theorem signed_bits (hB : PDomain X B) (hE : PEncoding X E)
    (e : PEnumerable X β) (hb : PF X b) (hp : PExponent X B p)
    (hh : P X H) (sh : Small X H) (hl : P X L)
    (hsol : Supplied X d L
      (fun i => cap (E i) (d i) (H i + Fintype.card (β i) * (H i + 1)) (L i)) run)
    (hw : ∀ i j, (B i).len j ≤ L i) :
    P X (fun i => (B i).signed run (E i) (H i) (L i) (b i) (p i)) :=
  shifted_bits hB hE e hb hp hh sh hl hh.succ sh.succ hsol hw

theorem node_bits (hB : PDomain X B) (hE : PEncoding X E)
    (e : PEnumerable X β) (hb : PF X b) (hp : PExponent X B p)
    (hh : P X H) (sh : Small X H) (hl : P X L)
    (hsol : Supplied X d L
      (fun i => cap (E i) (d i) (H i + Fintype.card (β i)) (L i)) run)
    (hw : ∀ i j, (B i).len j ≤ L i) :
    P X (fun i => (B i).node run (E i) (H i) (L i) (b i) (p i)) := by
  refine shifted_bits hB hE e hb hp hh sh hl (P.const X 1) (Small.const X 1) ?_ hw
  simp only [mul_one]
  exact hsol

end ECSolve.Scalar
