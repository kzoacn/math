import ECSolve.ScalarPRound
import ECSolve.ScalarPCRT

/-!
# Composing the phase and CRT programs

For an ordinary exponent budget H the prime scan is bounded by
`cap E d H L`. Its value is polynomial in H, d, the degree of the
field presentation and the binary lengths of L and the characteristic.
-/

namespace ECSolve.Scalar

open Finset ECSolve.TraceCRT.BinaryPT ECIdentity.Reassembly

variable {I : Type} {X : I → Tree} {d H L M T ℓ n : I → ℕ}
    {σ β K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)] {E : ∀ i, Encoding (K i)}

def cap {F : Type*} [Field F] (E : Encoding F) (d H L : ℕ) :=
  scanLimit (degree E H) (heightBits E d H L)

theorem degree_program (hE : PEncoding X E) (hh : P X H) :
    P X (fun i => degree (E i) (H i)) := hh.nmul hE.dimension

theorem degree_small (hE : PEncoding X E) (hs : Small X H) :
    Small X (fun i => degree (E i) (H i)) := hs.mul hE.small

theorem heightBits_program (hE : PEncoding X E) (hd : P X d) (hh : P X H) (hl : P X L) :
    P X (fun i => heightBits (E i) (d i) (H i) (L i)) :=
  (hl.clog_two.nmul hd).nadd
    (((P.const X 1).nadd (hE.dimension.nmul hE.characteristic)).clog_two.nmul hh)

theorem heightBits_small (hE : PEncoding X E) (hd : Small X d) (hs : Small X H) (hl : P X L) :
    Small X (fun i => heightBits (E i) (d i) (H i) (L i)) :=
  (hl.small_clog_two.mul hd).add
    (((P.const X 1).nadd (hE.dimension.nmul hE.characteristic)).small_clog_two.mul hs)

theorem cap_program (hE : PEncoding X E) (hd : P X d) (hh : P X H) (hl : P X L) :
    P X (fun i => cap (E i) (d i) (H i) (L i)) :=
  limit_bits (degree_program hE hh) (heightBits_program hE hd hh hl)

theorem cap_small (hE : PEncoding X E) (hd : P X d) (hh : P X H) (hl : P X L)
    (sd : Small X d) (sh : Small X H) :
    Small X (fun i => cap (E i) (d i) (H i) (L i)) :=
  limit_small (degree_program hE hh) (heightBits_program hE hd hh hl)
    (degree_small hE sh) (heightBits_small hE sd sh hl)

theorem rootBits_mono {a b : ℕ} (h : a ≤ b) (L d : ℕ) : rootBits a L d ≤ rootBits b L d := by
  unfold rootBits phaseBits ECIdentity.Fourier.precision
  have := Nat.clog_mono_right 2 h
  omega

variable [∀ i, Fintype (β i)] [∀ i, Pack (β i)] {B : ∀ i, Domain (σ i) (d i)}
    {b : ∀ i, β i → K i} {p : ∀ i, β i → (σ i → ℤ) → ℤ} {run : Solver}

theorem residue_bits [∀ i, NeZero (ℓ i)] (hB : PDomain X B) (hE : PEncoding X E)
    (e : PEnumerable X β) (hb : PF X b) (hp : PExponent X B p)
    (hm : P X ℓ) (hs : Small X ℓ) (hl : P X L) (hn : P X n)
    (hsol : PSolver X d L M T run)
    (hℓ : ∀ i, 1 < ℓ i) (hM : ∀ i, 2*(ℓ i - 1) ≤ M i)
    (ht : ∀ i, rootBits (ℓ i) (L i) (d i) ≤ T i) (hw : ∀ i j, (B i).len j ≤ L i) :
    P X (fun i => (B i).residue run (E i) (L i) (b i) (p i) (n i) (ℓ i)) := by
  unfold Domain.residue
  apply hm.zneg
  have hu := hm.nsub (P.const X 1)
  refine sum_range_bits hu (hs.sub _) (fun xs => hm.zsum xs) ?_
  intro J Y ι s j hj _
  have mx := hm.pull s
  have hx := mx.znatCast hj.succ
  refine mx.zmul (mx.zpow hx ((hu.pull s).nsub (hn.pull s))) ?_
  refine primeNode_bits (hB.pull s) (e.pull s) ?_
    (PExponent.pull hp s) mx (hs.pull s) (hl.pull s) (PSolver.pull hsol s)
    (fun _ => hℓ _) (fun _ => hM _) (fun _ => ht _) (fun _ => hw _)
  intro J' Z κ t k hk
  exact digitEval_bits (hE.pull (s.trans t)) (mx.pull t) (hb (s.trans t) hk) (hx.pull t)

def Supplied (X : I → Tree) (d L N : I → ℕ) (run : Solver) : Prop :=
  PSolver X d L (fun i => 2*N i) (fun i => rootBits (N i) (L i) (d i)) run

theorem ordinary_bits (hB : PDomain X B) (hE : PEncoding X E)
    (e : PEnumerable X β) (hb : PF X b) (hp : PExponent X B p)
    (hh : P X H) (sh : Small X H) (hl : P X L)
    (hsol : Supplied X d L (fun i => cap (E i) (d i) (H i) (L i)) run)
    (hw : ∀ i j, (B i).len j ≤ L i) :
    P X (fun i => (B i).ordinary run (E i) (H i) (L i) (b i) (p i)) := by
  unfold Supplied at hsol
  have hd := degree_program hE hh
  have ht := heightBits_program hE hB.dim hh hl
  have sd := degree_small hE sh
  have st := heightBits_small hE hB.small sh hl
  have sc := limit_small hd ht sd st
  unfold Domain.ordinary
  refine sum_range_bits hd.succ sd.succ (fun xs => hE.field.sum xs) ?_
  intro J Y ι s n hn _
  have hf := hE.field.pull s
  refine hf.mul (hf.intCast (reconstruct_bits (hd.pull s) (ht.pull s)
    (sd.pull s) (st.pull s) ?_)) (hf.pow (hE.alpha.pull s) hn)
  intro J' Z κ t ℓ hm hmem
  have w := s.trans t
  have hpr (j : J') := (primes_spec (hmem j)).1
  have hup (j : J') := (primes_spec (hmem j)).2.2
  haveI : ∀ j, NeZero (ℓ j) := fun j => ⟨(hpr j).ne_zero⟩
  have sm : Small Z ℓ := (sc.pull w).mono hup
  exact residue_bits (hB.pull w) (hE.pull w) (e.pull w)
    (fun {_ _ _} u {_} hj => hb (w.trans u) hj) (PExponent.pull hp w)
    hm sm (hl.pull w) (hn.pull t) (PSolver.pull (M := fun i => 2 * cap (E i) (d i) (H i) (L i))
      (T := fun i => rootBits (cap (E i) (d i) (H i) (L i)) (L i) (d i)) hsol w)
    (fun j => (hpr j).one_lt) (fun j => Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (hup j)))
    (fun j => rootBits_mono (hup j) _ _) (fun _ => hw _)

end ECSolve.Scalar
