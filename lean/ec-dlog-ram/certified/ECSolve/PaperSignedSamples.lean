import ECSolve.PaperSignedCRT
import Mathlib.LinearAlgebra.Lagrange

/-! Auxiliary node evaluation from shifted powers of the digit polynomials.
The direct sum below specifies the values required from the faster lattice
routine. The interpolation proof uses no extension-field inverses. -/
namespace ECSolve.ShortBox.Lifted.Signed
open ECIdentity Reassembly Finset Polynomial
variable {X I K : Type} [Field K] {A ℓ : ℕ}
variable (E : Encoding K) (s : Finset X) (r : Finset I) (b : I → K)
  (q : X → I → ℤ) (J : I → ℕ) (sign : X → ℤ) (P : Plan A X)

def digitValue (u : K) (t : ZMod ℓ) :=
  ∑ i : Fin E.m, (E.digits u i : ZMod ℓ) * t^i.val

def sample (t : ZMod ℓ) :=
  ∑ x ∈ s, (factor P : ZMod ℓ) * ((sign x:ZMod ℓ) *
    ∏ i ∈ r, digitValue E (b i) t ^ shifted q J x i)

theorem sample_correct (t : ZMod ℓ) :
    ((expanded E s r b q J sign P).map (Int.castRingHom (ZMod ℓ))).eval t =
      sample E s r b q J sign P t := by
  let φ := eval₂RingHom (Int.castRingHom (ZMod ℓ)) t
  have hpoly (u : K) : φ (E.poly u) = digitValue E u t := by
    rw [Encoding.poly, map_sum]
    refine sum_congr rfl fun j _ => ?_
    simp [φ,eval₂_monomial]
  rw [eval_map,← coe_eval₂RingHom]
  unfold expanded term sample
  have hD : φ (C (factor P:ℤ)) = (factor P:ZMod ℓ) := by
    rw [show φ = _ from rfl,coe_eval₂RingHom,eval₂_C]
    simp
  change φ _ = _
  simp only [map_sum,expand_eq,map_mul,map_prod,map_pow,map_intCast,hD,hpoly]

noncomputable def residues (d : ℕ) (v : ZMod d → ZMod d) : (ZMod d)[X] :=
  if h : d.Prime then
    letI : Fact d.Prime := ⟨h⟩
    Lagrange.interpolate univ id v
  else 0

theorem from_samples [CharP K E.p] (S : Finset ℕ)
    (v : ∀ d : ℕ, ZMod d → ZMod d)
    (hb : ∀ i ∈ r, b i ≠ 0)
    (hq : ∀ x ∈ s, ∀ i ∈ r, |q x i| ≤ (J i:ℤ))
    (hs : ∀ x ∈ s, (sign x).natAbs ≤ 1)
    (hS : ∀ d ∈ S, d.Prime) (hc : bits E s r J P + 4 ≤ S.card)
    (hd : ∀ d ∈ S, total r J * (E.m-1) < d)
    (hv : ∀ d ∈ S, ∀ t, v d t = sample E s r b q J sign P t) :
    recover E r b J P S (fun d => residues d (v d)) =
      ∑ x ∈ s, (sign x:K) * ∏ i ∈ r, b i ^ q x i := by
  refine recover_correct E s r b q J sign P S _ hb hq hs hS hc ?_
  intro d h
  let : Fact d.Prime := ⟨hS d h⟩
  have hdeg : (expanded E s r b q J sign P).natDegree < d := by
    unfold expanded
    simp_rw [expand_eq]
    rw [← mul_sum]
    exact (natDegree_C_mul_le _ _).trans_lt ((degree_bound E s r b q J sign hq).trans_lt (hd d h))
  rw [residues,dite_eq_left (hS d h)]
  symm
  apply Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _)
  · refine degree_le_natDegree.trans_lt ?_
    rw [card_univ,ZMod.card]
    exact_mod_cast natDegree_map_le.trans_lt hdeg
  · exact fun t _ => (sample_correct E s r b q J sign P t).trans (hv d h t).symm

end ECSolve.ShortBox.Lifted.Signed
