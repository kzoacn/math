import ECSolve.CountFinite
import ECSolve.CountDenseCost
import ECSolve.TraceRead
import ECSolve.TraceCRT

/-!
# Computing a bounded annihilator by the Frobenius relation

Only the Weierstrass coefficients and q are used at runtime. For each
requested small prime, form the torsion denominator in the input field
and identify the residue on its geometric zero set. The CRT scan uniquely
recovers the bounded integer.
-/

namespace ECSolve.Count

open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] [DecidableEq K]

def residue (W : Affine K) (q ℓ : ℕ) : ℕ :=
  (TraceRead.readResidue W q ℓ (torsionDense W ℓ).val).val

def recover (W : Affine K) (q : ℕ) : ℕ :=
  TraceCRT.recover q (residue W q)

variable [Fintype K] {W : Affine K}

theorem residue_eq {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L] [DecidableEq L]
    {n : ℕ} (hΔ : W.Δ ≠ 0) (hr : Relation W L n) {ℓ : ℕ}
    (hp : ℓ.Prime) (ho : 2 < ℓ) (hc : (ℓ : K) ≠ 0) :
    residue W (Fintype.card K) ℓ = n % ℓ := by
  have hh := TraceCRT.usable_iff.mp (TraceCRT.field_usable_iff.mpr ⟨hp,ho,hc⟩)
  have hm : Fintype.card K % ℓ ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr hh.2.2
  exact TraceRead.readResidue_eq W _ _ _ hΔ hp ho hm hc (decode_torsionDense W ℓ)
    (powerMap W L) (powerMap_spec W L) n hr

theorem recover_spec (hΔ : W.Δ ≠ 0) :
    let q := Fintype.card K
    0 < recover W q ∧ recover W q ≤ 2*(q+1) ∧ ∀ P : W.Point, recover W q • P = 0 := by
  classical
  obtain ⟨n,hn,hb,hp,hr⟩ := finite_annihilator (AlgebraicClosure K) hΔ
  have he : recover W (Fintype.card K) = n :=
    TraceCRT.recover_eq hb _ (fun _ h₁ h₂ h₃ => residue_eq hΔ hr h₁ h₂ h₃)
  dsimp only
  rw [he]
  exact ⟨hn,hb,hp⟩

end ECSolve.Count
