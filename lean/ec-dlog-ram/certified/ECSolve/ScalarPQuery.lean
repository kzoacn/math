import ECSolve.ScalarPSamples

/-!
# Programs constructing the phase calls

Frequency normalization keeps the coefficient magnitudes below the
modulus. All phases have zero lower endpoints. Root calls use dimension
zero and the positive calls preserve the side lengths.
-/

namespace ECSolve.Scalar

open ECSolve.TraceCRT.BinaryPT ECIdentity

variable {I J : Type} {X : I → Tree} {Y : J → Tree} {ι : J → I}
    {d ℓ h j L M T : I → ℕ} {σ : I → Type} {B : ∀ i, Domain (σ i) (d i)}
    {f : ∀ i, (σ i → ℤ) → ℤ} {run : Solver}

theorem PPhase.reduce {p : ∀ i, Phase (d i)} (hp : PPhase X p) (hh : P X h) :
    PPhase X (fun i => (p i).reduce (h i)) where
  dim := hp.dim
  dsmall := hp.dsmall
  modulus := hp.modulus
  lo := hp.lo
  len := hp.len
  linear := fun {_ _ _} s {_} hx =>
    ((hh.pull s).intCast.imul (hp.linear s hx)).imod (hp.modulus.pull s).intCast
  quadratic := fun {_ _ _} s {_ _} hx hy =>
    ((hh.pull s).intCast.imul (hp.quadratic s hx hy)).imod (hp.modulus.pull s).intCast
  constant := (hh.intCast.imul hp.constant).imod hp.modulus.intCast

theorem doubled_bits (hB : PDomain X B) (hf : PValues X B f) (hm : P X M) :
    PPhase X (fun i => (B i).doubled (f i) (M i)) where
  dim := hB.dim
  dsmall := hB.small
  modulus := hm
  lo := fun {_ Y _} _ {_} _ => P.const Y (0 : ℤ)
  len := hB.length
  linear := fun {_ _ _} s {_} hx => first_bits (hB.pull s) (PValues.pull hf s) hx
  quadratic := fun {_ _ _} s {_ _} hx hy => second_bits (hB.pull s) (PValues.pull hf s) hx hy
  constant := (P.const X (2 : ℤ)).imul (read_zero_bits hB hf)

theorem positive_bits (hB : PDomain X B) (hf : PValues X B f) (hm : P X ℓ) (hh : P X h) :
    PPhase X (fun i => (B i).positive (f i) (ℓ i) (h i)) :=
  (doubled_bits hB hf ((P.const X 2).nmul (hm.nsub (P.const X 1)))).reduce hh

theorem negative_bits (hm : P X ℓ) (hh : P X h) (hj : P X j) :
    PPhase X (fun i => negative (ℓ i) (h i) (j i)) where
  dim := P.const X 0
  dsmall := Small.const X 0
  modulus := hm.nsub (P.const X 1)
  lo := fun {_ Y _} _ {_} _ => P.const Y (0 : ℤ)
  len := fun {_ Y _} _ {_} _ => P.const Y (0 : ℕ)
  linear := fun {_ Y _} _ {_} _ => P.const Y (0 : ℤ)
  quadratic := fun {_ Y _} _ {_ _} _ _ => P.const Y (0 : ℤ)
  constant := (hh.intCast.ineg.imul hj.intCast).imod (hm.nsub (P.const X 1)).intCast

theorem phaseBits_program (hm : P X ℓ) (hl : P X L) (hd : P X d) :
    P X (fun i => phaseBits (ℓ i) (L i) (d i)) :=
  ((P.const X 10).nadd ((P.const X 2).nmul hm.clog_two)).nadd
    (hd.nmul ((P.const X 2).nmul hl).clog_two)

theorem rootBits_program (hm : P X ℓ) (hl : P X L) (hd : P X d) :
    P X (fun i => rootBits (ℓ i) (L i) (d i)) :=
  ((phaseBits_program hm hl hd).nadd ((P.const X 2).nmul hm.clog_two)).nadd (P.const X 4)

theorem phaseBits_small (hm : P X ℓ) (hl : P X L) (hs : Small X d) :
    Small X (fun i => phaseBits (ℓ i) (L i) (d i)) :=
  ((Small.const X 10).add ((Small.const X 2).mul hm.small_clog_two)).add
    (hs.mul ((P.const X 2).nmul hl).small_clog_two)

theorem rootBits_small (hm : P X ℓ) (hl : P X L) (hs : Small X d) :
    Small X (fun i => rootBits (ℓ i) (L i) (d i)) :=
  ((phaseBits_small hm hl hs).add ((Small.const X 2).mul hm.small_clog_two)).add (Small.const X 4)

structure PResponses (X : I → Tree) (t : I → Responses) : Prop where
  roots : PF₂ X (fun i => (t i).roots)
  phase : PF X (fun i => (t i).phase)

theorem query_bits (hB : PDomain X B) (hf : PValues X B f)
    (hm : P X ℓ) (hl : P X L) (hsol : PSolver X d L M T run)
    (hℓ : ∀ i, 1 < ℓ i) (hM : ∀ i, 2*(ℓ i - 1) ≤ M i)
    (ht : ∀ i, rootBits (ℓ i) (L i) (d i) ≤ T i) (hw : ∀ i j, (B i).len j ≤ L i) :
    PResponses X (fun i => (B i).query (f i) (ℓ i) (L i) run) := by
  constructor
  · intro J Y ι s a b ha hb
    refine hsol s (negative_bits (hm.pull s) ha hb)
      ((rootBits_program hm hl hB.dim).pull s) ?_ (fun j => ht (ι j))
    intro j
    refine ⟨Nat.zero_le _,rfl,fun _ => Nat.zero_le _,Nat.sub_pos_of_lt (hℓ _),?_,
      negative_reduced (hℓ _) _ _⟩
    exact (show ℓ (ι j)-1 ≤ 2*(ℓ (ι j)-1) by omega).trans (hM _)
  · intro J Y ι s a ha
    refine hsol s (positive_bits (hB.pull s) (PValues.pull hf s) (hm.pull s) ha)
      ((phaseBits_program hm hl hB.dim).pull s) ?_ ?_
    · intro j
      refine ⟨le_rfl,rfl,fun k => hw (ι j) ((B (ι j)).axis.symm k),
        Nat.mul_pos (by decide : 0 < 2) (Nat.sub_pos_of_lt (hℓ _)),hM _,
        Domain.positive_reduced _ _ (hℓ _) _⟩
    · intro j
      apply le_trans _ (ht (ι j))
      unfold rootBits
      omega

end ECSolve.Scalar
