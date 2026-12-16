import ECSolve.TraceReadProgram
import ECSolve.CountTorsion

/-!
# A deterministic residue computation for the Frobenius relation

The implementation takes dense coefficients of `Count.torsion W ℓ`.
It works in the input field and never calls a splitting or root oracle.
The algebraically closed extension occurs only in the correctness proof.
-/

namespace ECSolve.TraceRead

open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] [DecidableEq K]

theorem readResidue_eq (W : Affine K) (q ℓ : ℕ) (g : List K)
    (hΔ : W.Δ ≠ 0) (hℓ : ℓ.Prime) (hl : 2 < ℓ) (hq : q % ℓ ≠ 0)
    (hc : (ℓ : K) ≠ 0) (hg : Dense.decode g = Count.torsion W ℓ)
    {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L] [DecidableEq L]
    (F : (W.baseChange L).toAffine.Point →+ (W.baseChange L).toAffine.Point)
    (hs : ∀ {x y : L} (h : (W.baseChange L).toAffine.Nonsingular x y),
      ∃ h' : (W.baseChange L).toAffine.Nonsingular (x^q) (y^q), F (.some x y h) = .some _ _ h')
    (n : ℕ) (hn : ∀ P, F (F P) + q • P + n • F P = (q+1) • F P) :
    (readResidue W q ℓ g).val = n % ℓ := by
  obtain ⟨hne,hpos,_⟩ := Count.torsion_bounds hΔ (by omega : 1 < ℓ) hc
  let S : Surface K := ⟨W,g,hg.trans_ne hne⟩
  have hp : 0 < (Dense.decode S.g).natDegree := by
    change 0 < (Dense.decode g).natDegree
    rwa [hg]
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have ho (P : Sample S L) : addOrderOf P.pt = ℓ := by
    apply addOrderOf_eq_prime _ P.pt_ne
    apply (Count.torsion_root hΔ ℓ P.point).mp
    rw [← hg]
    exact P.root
  let D : Law S L q ℓ n := ⟨hΔ,hℓ,hl,hq,Sample.exists_sample L hΔ hp,ho,F,hs,hn⟩
  exact D.read_eq

end ECSolve.TraceRead
