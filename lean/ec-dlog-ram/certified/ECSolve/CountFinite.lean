import ECSolve.CountQuadratic
import Mathlib.FieldTheory.Finite.Basic

/-!
# A bounded annihilator characterized on geometric points

The residue computation uses the geometric relation in this file. No
curve order or point order is among the hypotheses.
-/

noncomputable section
namespace ECSolve.Count

open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] [Fintype K] (W : Affine K)
  (L : Type*) [Field L] [Algebra K L] [DecidableEq L]

/-- Frobenius on geometric points. -/
def powerMap : (W.baseChange L).toAffine.Point →+ (W.baseChange L).toAffine.Point :=
  Point.map (W' := W) (FiniteField.frobeniusAlgHom K L)

lemma powerMap_spec : Frobenius (powerMap W L) (Fintype.card K) := by
  intro x y h
  exact ⟨_,Point.map_some (W' := W) (FiniteField.frobeniusAlgHom K L) h⟩

lemma powerMap_injective : Function.Injective (powerMap W L) :=
  Point.map_injective (W' := W) (FiniteField.frobeniusAlgHom K L)

def Relation (n : ℕ) : Prop :=
  ∀ P : (W.baseChange L).toAffine.Point,
    powerMap W L (powerMap W L P) + Fintype.card K • P + n • powerMap W L P =
      (Fintype.card K+1) • powerMap W L P

variable {W L} [DecidableEq K]

lemma Relation.kills {n : ℕ} (hr : Relation W L n) (P : W.Point) : n • P = 0 := by
  let e : W.Point →+ (W.baseChange L).toAffine.Point := Point.baseChange K L (W' := W)
  have hi : Function.Injective e :=
    Point.map_injective (W' := W) (Algebra.ofId K L)
  have he : powerMap W L (e P) = e P :=
    Point.map_baseChange (W' := W) (FiniteField.frobeniusAlgHom K L) P
  have h := hr (e P)
  rw [he,he,add_nsmul,one_smul,add_comm (e P) (Fintype.card K • e P)] at h
  apply hi
  rw [map_nsmul,map_zero]
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem finite_annihilator (L : Type*) [Field L] [Algebra K L] [DecidableEq L] [IsAlgClosed L]
    (hΔ : W.Δ ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 2*(Fintype.card K+1) ∧
      (∀ P : W.Point, n • P = 0) ∧ Relation W L n := by
  obtain ⟨n,hn,hb,hr⟩ :=
    Frobenius.annihilator (powerMap_spec W L) (smooth_base hΔ) Fintype.one_lt_card
  exact ⟨n,hn,hb,Relation.kills (W := W) (L := L) hr,hr⟩

end ECSolve.Count
