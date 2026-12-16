import ECSolve.ScalarPQuery
import ECSolve.ScalarPPrimes

/-!
# Integer decoding and scalar evaluation by uniform binary programs

The two summation indices of the Fourier average each have a
polynomial range in the padded input. Growth of signed accumulators
is controlled by the list-fold bounds.
-/

namespace ECSolve.Scalar

open Finset ECSolve.TraceCRT.BinaryPT ECIdentity ECIdentity.Reassembly

variable {I : Type} {X : I → Tree} {ℓ d r s L M T : I → ℕ} {t : I → Responses}

theorem realProduct_bits {a : I → ℤ} {u v : I → ℤ × ℤ} (ha : P X a)
    (hu : P X u) (hv : P X v) : P X (fun i => realProduct (a i) (u i) (v i)) :=
  ha.imul ((hu.fst.imul hv.fst).isub (hu.snd.imul hv.snd))

theorem denominator_bits (hm : P X ℓ) (hr : P X r) (hs : P X s)
    (h₁ : Small X r) (h₂ : Small X s) :
    P X (fun i => Responses.denominator (ℓ i) (r i) (s i)) :=
  ((P.const X 2).npow (hr.nadd hs) (h₁.add h₂)).nmul (hm.nsub (P.const X 1))

variable [∀ i, NeZero (ℓ i)] {g : ∀ i, ZMod (ℓ i)}

theorem numerator_bits (hm : P X ℓ) (hs : Small X ℓ)
    (hg : P X g) (ht : PResponses X t) : P X (fun i => (t i).numerator (g i)) := by
  unfold Responses.numerator
  have hu := hm.nsub (P.const X 1)
  have hv := hs.sub (fun _ => 1)
  refine sum_range_bits hu hv list_isum ?_
  intro J Y ι u h hh _
  refine sum_range_bits (hu.pull u) (hv.pull u) list_isum ?_
  intro J' Z κ v j hj _
  have w := u.trans v
  exact realProduct_bits ((hm.pull w).zpow (hg.pull w) hj).zval.intCast
    (ht.roots w (hh.pull v) hj) (ht.phase w (hh.pull v))

theorem decode_bits (hm : P X ℓ) (hs : Small X ℓ) (hg : P X g) (ht : PResponses X t)
    (hr : P X r) (hu : P X s) (h₁ : Small X r) (h₂ : Small X s) :
    P X (fun i => (t i).decode (g i) (r i) (s i)) := by
  have hn := numerator_bits hm hs hg ht
  have hd := denominator_bits hm hr hu h₁ h₂
  exact hm.zintCast ((((P.const X (2 : ℤ)).imul hn).iadd hd.intCast).idivNat
    ((P.const X 2).nmul hd))

variable {σ β : I → Type} [∀ i, Fintype (β i)] [∀ i, Pack (β i)]
    {B : ∀ i, Domain (σ i) (d i)} {b : ∀ i, β i → ZMod (ℓ i)}
    {p : ∀ i, β i → (σ i → ℤ) → ℤ} {run : Solver}

theorem primeNode_bits (hB : PDomain X B) (e : PEnumerable X β)
    (hb : PF X b) (hp : PExponent X B p)
    (hm : P X ℓ) (hs : Small X ℓ) (hl : P X L) (hsol : PSolver X d L M T run)
    (hℓ : ∀ i, 1 < ℓ i) (hM : ∀ i, 2*(ℓ i - 1) ≤ M i)
    (ht : ∀ i, rootBits (ℓ i) (L i) (d i) ≤ T i) (hw : ∀ i j, (B i).len j ≤ L i) :
    P X (fun i => (B i).primeNode run (L i) (b i) (p i)) := by
  have hg := generator_bits hm hs
  have ha : PF X (fun i => Domain.logs (b i)) :=
    fun {_ _ _} u {_} hj => shortLog_bits (hm.pull u) (hs.pull u) (hg.pull u) (hb u hj)
  let f := fun i => ExactNode.combined (Domain.logs (b i)) (p i)
  have hf : PValues X B f := combined_bits e (a := fun i => Domain.logs (b i)) ha hp
  have hq := query_bits (f := f) hB hf hm hl hsol hℓ hM ht hw
  have htest : P X (fun i => decide (∀ j, b i j ≠ 0)) := by
    refine e.all (q := fun i j => b i j ≠ 0) ?_
    intro J Y ι u j hj
    exact ((hb u hj).eq (hm.zzero.pull u)).bnot.congr fun _ => by simp
  have h₂ := P.const X 2
  have s₂ := Small.const X 2
  exact htest.ite (decode_bits hm hs hg hq
    ((rootBits_program hm hl hB.dim).nadd h₂) ((phaseBits_program hm hl hB.dim).nadd h₂)
    ((rootBits_small hm hl hB.small).add s₂) ((phaseBits_small hm hl hB.small).add s₂)) hm.zzero

end ECSolve.Scalar
