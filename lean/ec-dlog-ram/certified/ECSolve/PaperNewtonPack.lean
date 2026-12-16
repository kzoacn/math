import ECSolve.PaperNewtonJoint

/-! Quadratic exponents survive affine reconstruction of the theta indices. -/
noncomputable section
namespace ECSolve.FineDigits.Newton
open ECIdentity Joint Digits ExplicitPowers Finset Polynomial
open Uniqueness (cut)
open scoped PowerSeries
variable {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι]
  {d h k a B n : ℕ}

theorem affine {Y Z σ τ : Type*} [Fintype σ] {L : Y → σ → ℤ} {P : Z → τ → ℤ}
    {f : Y → ℤ} (hf : Poly L 2 f) (read : Z → Y)
    (ha : ∀ i, Poly P 1 (fun z => L (read z) i)) : Poly P 2 (fun z => f (read z)) := by
  let e := Fintype.equivFin σ
  let x := fun z => L (read z) ∘ e.symm
  obtain ⟨u,hu,eu⟩ := (renumber e hf).extend
  have hb (i : Index (Fintype.card σ)) : Poly P 2 (fun z => basis (x z) i) := by
    rcases i with _|i
    · exact Poly.const _
    rcases i with i|⟨i,j⟩
    · exact (ha _).mono (by decide)
    · simp only [basis]
      split
      · exact (ha _).choose
      split
      · exact (ha _).mul (ha _)
      · exact Poly.const _
  have he : (fun z => f (read z)) = fun z => ∑ i, coeff u i * basis (x z) i :=
    funext fun z => by rw [formula hu]; exact (eu _).symm
  rw [he]
  exact Poly.sum fun i => (hb i).const_mul _

variable (A : Bases (PowerSeries K) ι a) (b : Fin k → ℕ)
  {v : Fin h → Word B d → ι → ℤ} {w : Fin k → Word B d → ι → ℤ}
  {Q : Fin a → Word B d → ℤ} (s : Mode k)

theorem packed {Z : Type*} (read : Z → Point B d h k) (pack : Z → Fin n → ℤ)
    (ha : ∀ i, Poly pack 1 (fun z => jointVec (read z) i))
    (hv : ∀ l r, IntAffine (fun z => v l z r))
    (hw : ∀ j r, IntAffine (fun z => w j z r))
    (hQ : ∀ i, Poly digitsVec 2 (Q i))
    (V : (PowerSeries K)ˣ) (r M L D : ℕ) (S : Finset Z)
    (hx : ∀ z ∈ S, ∀ i, (pack z i).natAbs ≤ L)
    (hd : ∀ z ∈ S, r*T s (read z) ≤ D) :
    ∃ (u : (Fin n → ℤ) → ℤ) (e : Tag ι a → (Fin n → ℤ) → ℤ), Poly id 2 u ∧ (∀ i, Poly id 2 (e i)) ∧ (∀ z, u (pack z) = ↑(T s (read z))) ∧ let P := ∑ z ∈ S, term A V r M L u e (pack z)
           P.natDegree ≤ bound n (Fintype.card (Tag ι a)) M L D ∧
           cut K M (P : PowerSeries K) = cut K M
             (∑ z ∈ S, jointTerm (PowerSeries.X^r * V.val) A b v w Q s (read z)) := by
  obtain ⟨u,hu,eu⟩ := (affine (T_poly s) read ha).extend
  choose e hp ep using fun i => (affine (E_poly b hv hw hQ s i) read ha).extend
  refine ⟨u,e,hu,hp,eu, natDegree_sum_le_of_forall_le _ _ (fun p h => degree _ _ _ _ _ _ _ _ _
    (hx p h) (by simpa [eu] using hd p h)),?_⟩
  rw [← Polynomial.coeToPowerSeries.ringHom_apply,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun p h => ?_
  rw [term,map_mul,map_mul,map_prod,map_mul,map_mul,map_prod]
  simp_rw [Polynomial.coeToPowerSeries.ringHom_apply,rep_cut M V hu (hx p h)]
  have hrep (i : Tag ι a) := rep_cut M (bases A i) (hp i) (hx p h)
  simp_rw [hrep,ep,eu,Int.toNat_natCast]
  rw [joint_eq,mul_pow,← pow_mul]
  simp [Boxes.zp,map_prod]
end ECSolve.FineDigits.Newton
