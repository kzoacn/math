import ECSolve.ScalarSpan

/-!
# Uniform program closure with the phase range discharged

All cap computations use the numerical budget and binary field
coordinates. An explicit bound on the bit lengths of the supplied
exponent coefficients is unnecessary once their samples are readable.
-/

namespace ECSolve.Scalar

open ECSolve.TraceCRT.BinaryPT ECIdentity.Reassembly

variable {I : Type} {X : I → Tree} {d H L : I → ℕ}
    {σ β K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)] {E : ∀ i, Encoding (K i)}
    [∀ i, Fintype (β i)] [∀ i, Pack (β i)] {B : ∀ i, Domain (σ i) (d i)}
    {b : ∀ i, β i → K i} {p : ∀ i, β i → (σ i → ℤ) → ℤ} {run : Solver}

theorem signed_program (hB : PDomain X B) (hE : PEncoding X E)
    (e : PEnumerable X β) (hb : PF X b) (hp : PExponent X B p)
    (hh : P X H) (sh : Small X H) (hl : P X L) (sl : Small X L)
    (sd : Small X (fun i => (d i + 1)^(d i + 1)))
    (hr : PolynomialSolver run) (hw : ∀ i j, (B i).len j ≤ L i) :
    P X (fun i => (B i).signed run (E i) (H i) (L i) (b i) (p i)) := by
  refine signed_bits hB hE e hb hp hh sh hl ?_ hw
  have hn := cap_small hE hB.dim (hh.nadd (e.size.1.nmul hh.succ)) hl hB.small
    (sh.add (e.size.2.mul sh.succ))
  intro J Y ι s d' z t hz ht hz' ht'
  exact supplied hr sd hn sl s hz ht hz' ht'

theorem node_program (hB : PDomain X B) (hE : PEncoding X E)
    (e : PEnumerable X β) (hb : PF X b) (hp : PExponent X B p)
    (hh : P X H) (sh : Small X H) (hl : P X L) (sl : Small X L)
    (sd : Small X (fun i => (d i + 1)^(d i + 1)))
    (hr : PolynomialSolver run) (hw : ∀ i j, (B i).len j ≤ L i) :
    P X (fun i => (B i).node run (E i) (H i) (L i) (b i) (p i)) := by
  refine node_bits hB hE e hb hp hh sh hl ?_ hw
  have hn := cap_small hE hB.dim (hh.nadd e.size.1) hl hB.small (sh.add e.size.2)
  intro J Y ι s d' z t hz ht hz' ht'
  exact supplied hr sd hn sl s hz ht hz' ht'

end ECSolve.Scalar
