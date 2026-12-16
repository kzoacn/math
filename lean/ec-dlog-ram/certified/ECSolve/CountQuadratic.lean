import ECSolve.CountFrobenius
import ECSolve.CountTorsion

/-!
# The quadratic relation for Frobenius

Write I for the identity, F for Frobenius and G for its square. Starting
from the degree of F-I we know the degrees of G-I and G+F by composition.
Differential addition gives the degrees of 2G, 2G+I, 2G+F and 2G+I+F.
These four values determine the quadratic on the whole translate
2G + ℤ I + ℤ F. The zero of this quadratic gives the relation, with a
factor of two removed using surjectivity of doubling on geometric points.
-/

noncomputable section
namespace ECSolve.Count

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K] {W : Affine K}

lemma mul_surjective (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 0 < n) (Q : W.Point) :
    ∃ P : W.Point, n • P = Q := by
  cases Q with
  | zero => exact ⟨0,smul_zero _⟩
  | some x y hq =>
    let A := Coord.multiple W n
    have h : Coord.Multiplies W A n := Coord.multiple_ok hΔ n
    have hx : 0 < (A.num-C x*A.den).degree := by
      rw [degree_sub_eq_left_of_degree_lt (Coord.const_mul_lt x h.good.pole),
        ← natDegree_pos_iff_degree_pos,h.size]
      exact pow_pos hn _
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ hx.ne'
    obtain ⟨v,hp⟩ := ordinate hΔ z
    have e : A.num.eval z = x * A.den.eval z := by
      rwa [IsRoot,eval_sub,eval_mul,eval_C,sub_eq_zero] at hz
    have hd : A.den.eval z ≠ 0 := by
      intro he
      exact coprime_eval_ne h.good.cop z ⟨by rw [e,he,mul_zero],he⟩
    have hr : A.At z (.some _ _ hq) := (represents_some hq).mpr ⟨hd,e.trans (mul_comm _ _)⟩
    rcases Represents.same (h.all hp) hr with he|he
    · exact ⟨_,he⟩
    · exact ⟨-Point.some _ _ hp,by rw [smul_neg,he,neg_neg]⟩

lemma cancel_doubling (hΔ : W.Δ ≠ 0) {f : W.Point →+ W.Point} (h : f+f = 0) : f = 0 := by
  ext P
  obtain ⟨Q,rfl⟩ := mul_surjective hΔ (show 0 < 2 by decide) P
  rw [two_smul,map_add]
  exact DFunLike.congr_fun h Q

namespace HasDegree

variable {F G I : W.Point →+ W.Point} {q t : ℤ}

/-- The mixed term is recovered from F+I and F-I. -/
lemma translated (hΔ : W.Δ ≠ 0) (hi : HasDegree I 1) (hf : HasDegree F q)
    (hg : HasDegree G (q^2))
    (hm : HasDegree (F-I) (q+1-t))
    (h₁ : HasDegree (G-I) ((q+1+t)*(q+1-t)))
    (h₂ : HasDegree (G+F) ((q+1+t)*q)) (u v : ℤ) :
    HasDegree (G+G+u•I+v•F)
      (4*q^2+u^2+v^2*q+2*u*(t^2-2*q)+2*v*q*t+u*v*t) := by
  have h₀ := twice hΔ hg
  have hg₁ := add hΔ hg hi h₁
  have hj := add hΔ hg₁ hg (c := 1) (by rw [add_sub_cancel_left]; exact hi)
  rw [show G+I+G = G+G+I by abel] at hj
  have hk := add hΔ h₂ hg (c := q) (by rw [add_sub_cancel_left]; exact hf)
  rw [show G+F+G = G+G+F by abel] at hk
  have hl := add hΔ hg₁ h₂ (c := q+1-t) (by
    rw [show G+I-(G+F) = -(F-I) by abel]
    exact hm.neg)
  rw [show G+I+(G+F) = G+G+F+I by abel] at hl
  have hh := line hΔ h₀ hi hj u
  have hu := line hΔ hk hi hl u
  rw [show G+G+F+u•I = G+G+u•I+F by abel] at hu
  have hd := line hΔ hh hf hu v
  convert hd using 1
  ring

lemma quadratic (hΔ : W.Δ ≠ 0) (hf : HasDegree F q) (hq : 0 < q)
    (hp : HasDegree (F+AddMonoidHom.id W.Point) (q+1+t))
    (hm : HasDegree (F-AddMonoidHom.id W.Point) (q+1-t)) (hn : 0 < q+1-t) :
    F.comp F + q • AddMonoidHom.id W.Point - t • F = 0 := by
  let I := AddMonoidHom.id W.Point
  let G := F.comp F
  have hg : HasDegree G (q^2) := by rw [sq]; exact hf.comp hf hq
  have h₁ : HasDegree (G-I) ((q+1+t)*(q+1-t)) := by
    have he : (F+I).comp (F-I) = G-I := by
      ext P
      simp only [I,G,AddMonoidHom.comp_apply,AddMonoidHom.add_apply,AddMonoidHom.id_apply,
        AddMonoidHom.sub_apply,map_sub]
      abel
    rw [← he]
    exact hp.comp hm hn
  have h₂ : HasDegree (G+F) ((q+1+t)*q) := by
    have he : (F+I).comp F = G+F := by
      ext P
      rfl
    rw [← he]
    exact hp.comp hf hq
  have hv := translated hΔ id hf hg hm h₁ h₂ (2*q) (-(2*t))
  have hz : HasDegree (G+G+(2*q)•I+(-(2*t))•F) 0 := by
    convert hv using 1
    ring
  have he := eq_zero hΔ hz
  apply cancel_doubling hΔ
  change G+q•I-t•F+(G+q•I-t•F) = 0
  rw [neg_smul,mul_smul,mul_smul,two_zsmul,two_zsmul] at he
  rw [← he]
  abel

end HasDegree

variable {F : W.Point →+ W.Point} {q : ℕ}

/-- A positive annihilator of the rational subgroup, together with the
relation used to identify its residues on the small torsion groups. -/
theorem Frobenius.annihilator (hf : Frobenius F q) (hΔ : W.Δ ≠ 0) (hq : 1 < q) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 2*(q+1) ∧
      ∀ P : W.Point, F (F P) + q • P + n • F P = (q+1) • F P := by
  obtain ⟨n,hn,hb,hm,hp⟩ := hf.first_degrees hΔ hq
  refine ⟨n,hn,hb,?_⟩
  let t := (q:ℤ)+1-n
  have et : (q:ℤ)+1-t = n := by unfold t; ring
  have eu : (q:ℤ)+1+t = 2*((q:ℤ)+1)-n := by unfold t; ring
  have he := HasDegree.quadratic hΔ (hf.degree (by omega)) (by omega) (t := t)
    (by rw [eu]; exact hp) (by rw [et]; exact hm) (by omega)
  intro P
  have e : F (F P) + (q:ℤ) • P - t • F P = 0 := DFunLike.congr_fun he P
  unfold t at e
  rw [sub_eq_zero,sub_smul,← Nat.cast_add_one,natCast_zsmul,natCast_zsmul,natCast_zsmul] at e
  exact eq_sub_iff_add_eq.mp e

end ECSolve.Count
