import ECSolve.PresentField
import ECSolve.PresentPoints
import ECSolve.PrimaryFull

/-!
# Coverage of the explicit curve input

A single field presentation works for every smooth long Weierstrass
equation over the given finite field, and for every pair of rational
points. Transport preserves the point group, the entire set of hitting
indices, and the solver's output, including negative membership answers.
-/

namespace ECSolve.Present
open ECSolve.Primary ECIdentity.Search WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] {W : Affine K} {F : Presentation}

/-- Given a field identification, the explicit input is obtained by
applying its inverse to the five coefficients and the point coordinates. -/
def input (e : F.K ≃+* K) (hd : W.Δ ≠ 0) (P Q : W.Point) : CurveInput where
  presentation := F
  W := W.map e.symm.toRingHom
  smooth := smooth e.symm.toRingHom hd
  P := push e.symm.toRingHom P
  Q := push e.symm.toRingHom Q

variable [DecidableEq K] {P Q : W.Point} {D : CurveInput}

/-- The point equivalence agrees with the same field isomorphism used
for the curve coefficients, including at every affine point. -/
structure Cover (D : CurveInput) (P Q : W.Point) where
  field : D.K ≃+* K
  curve : D.W.map field.toRingHom = W
  group : D.W.Point ≃+ W.Point
  coordinates : ∀ {x y : D.K} (h : D.W.Nonsingular x y),
    ∃ h' : W.Nonsingular (field x) (field y),
      group (.some x y h) = .some (field x) (field y) h'
  base : group D.P = P
  target : group D.Q = Q

def cover (e : F.K ≃+* K) (hd : W.Δ ≠ 0) (P Q : W.Point) :
    Cover (input e hd P Q) P Q where
  field := e
  curve := by
    change (W.map e.symm.toRingHom).map e.toRingHom = W
    ext <;> simp only [map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,hom_apply,RingEquiv.apply_symm_apply]
  group := (points W e.symm).symm
  coordinates h := ⟨preimage e.symm h,rfl⟩
  base := (points W e.symm).symm_apply_apply P
  target := (points W e.symm).symm_apply_apply Q

namespace Cover

variable (h : Cover D P Q)

include h

theorem size [Fintype K] : D.q = Fintype.card K := cardinality h.field

theorem characteristic : CharP K D.p :=
  charP_of_injective_ringHom h.field.toRingHom.injective D.p

theorem infinity : h.group 0 = 0 := map_zero _

theorem multiples (n : ℕ) : h.group (n • D.P) = n • P := by rw [map_nsmul,h.base]

theorem hits (n : ℕ) : n • D.P = D.Q ↔ n • P = Q := by
  rw [← h.group.injective.eq_iff,h.multiples,h.target]

theorem signed_hits (n : ℤ) : n • D.P = D.Q ↔ n • P = Q := by
  rw [← h.group.injective.eq_iff,map_zsmul,h.base,h.target]

theorem kill_base (n : ℕ) : n • D.P = 0 ↔ n • P = 0 := by
  rw [← h.group.injective.eq_iff,h.multiples,h.infinity]

theorem kill_target (n : ℕ) : n • D.Q = 0 ↔ n • Q = 0 := by
  rw [← h.group.injective.eq_iff,map_nsmul,h.target,h.infinity]

theorem period : addOrderOf D.P = addOrderOf P := by
  rw [← h.base,h.group.addOrderOf_eq]

theorem absent : (¬ ∃ n : ℕ, n • D.P = D.Q) ↔ ¬ ∃ n : ℕ, n • P = Q := by
  simp only [h.hits]

theorem valid (z : Option ℕ) : Valid D.P D.Q z ↔ Valid P Q z := by
  cases z <;> simp only [Valid,h.hits,h.period]

theorem correct (z : Answer) : Correct D.P D.Q z ↔ Correct P Q z := by
  rw [Correct,Correct,h.valid,h.period]

theorem solved : Correct P Q (reference D) :=
  (h.correct _).mp (reference_correct D)

theorem none_iff : result D = none ↔ ¬ ∃ n : ℕ, n • P = Q :=
  h.solved.none_iff

theorem some_iff (n : ℕ) :
    result D = some n ↔ n • P = Q ∧ ∀ i : ℕ, i • P = Q → n ≤ i :=
  h.solved.some_iff n

/-- Two presentations of the same input give identical numerical answers. -/
theorem independent {D' : CurveInput} (h' : Cover D' P Q) :
    reference D = reference D' := h.solved.unique h'.solved

end Cover

theorem exists_input [Fintype K] (hd : W.Δ ≠ 0) (P Q : W.Point) :
    ∃ D : CurveInput, D.q = Fintype.card K ∧ CharP K D.p ∧ Nonempty (Cover D P Q) ∧
      (∀ n : ℕ, n • D.P = D.Q ↔ n • P = Q) ∧ Correct P Q (reference D) := by
  obtain ⟨F,_,⟨e⟩⟩ := presentation K
  let r := cover e hd P Q
  exact ⟨input e hd P Q,r.size,r.characteristic,⟨r⟩,r.hits,r.solved⟩

omit [DecidableEq K] in
/-- The presentation depends only on the coefficient field. It works
uniformly with every choice of an equality decision on that field. -/
theorem universal (K : Type*) [Field K] [Fintype K] :
    ∃ F : Presentation, F.q = Fintype.card K ∧ CharP K F.p ∧
      ∃ e : F.K ≃+* K, ∀ (W : Affine K) (hd : W.Δ ≠ 0) (P Q : W.Point)
        [DecidableEq K],
        let D := input e hd P Q
        Nonempty (Cover D P Q) ∧ (∀ n : ℕ, n • D.P = D.Q ↔ n • P = Q) ∧
        Correct P Q (reference D) ∧
        (result D = none ↔ ¬ ∃ n : ℕ, n • P = Q) ∧
        ∀ n : ℕ, result D = some n ↔ n • P = Q ∧ ∀ i : ℕ, i • P = Q → n ≤ i := by
  obtain ⟨F,hq,hp,⟨e⟩⟩ := exists_field K
  refine ⟨F,hq,hp,e,?_⟩
  intro W hd P Q _
  let h := cover e hd P Q
  exact ⟨⟨h⟩,h.hits,h.solved,h.none_iff,h.some_iff⟩

end ECSolve.Present
