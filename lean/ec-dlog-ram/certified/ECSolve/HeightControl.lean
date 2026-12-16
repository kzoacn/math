import ECSolve.SmallColumns
import ECSolve.DegreeFamily

/-!
# A uniform degree bound for the actual digit plan

The common multiplier works for every bounded argument and has nonzero
destination value. Its existence suffices for recovering the answer by a
simultaneous numerator and denominator interpolation.
-/

noncomputable section
namespace ECSolve
open Height ECIdentity ECIdentity.Digits

namespace Family.Data
variable {ι K G : Type*} [Fintype ι] [LinearOrder ι] [Field K] [AddCommGroup G]
    (T : Data ι K)

omit [Fintype ι] in
theorem escape_of_kernel (φ : (ι → ℤ) →+ G)
    (hk : ∀ v, T.F.W v = 0 ↔ φ v = 0) (s : ι → ℤ) (hs : T.F.W s ≠ 0) (v : ι → ℤ) :
    T.F.W v ≠ 0 ∨ T.F.W (v+s) ≠ 0 := by
  by_cases hv : T.F.W v = 0
  · right
    rw [Ne, hk, map_add, (hk v).mp hv,zero_add,← hk]
    exact hs
  exact Or.inl hv

omit [Fintype ι] in
theorem positions_of_kernel (φ : (ι → ℤ) →+ G)
    (hk : ∀ v, T.F.W v = 0 ↔ φ v = 0) (hx : Function.Injective T.x)
    (hp : ∀ i j, i ≠ j → T.F.W (Uniqueness.axis i + Uniqueness.axis j) = 1) :
    T.Positions where
  distinct := hx
  pair := hp
  escape := T.escape_of_kernel φ hk _ (by rw [← T.anchor,T.F.one];exact one_ne_zero)
  escape₂ := T.escape_of_kernel φ hk _ (by rw [← T.anchor,two_nsmul,T.F.two];exact T.F.ha)

theorem common (h : T.Positions) (H : ℕ) (hp : 1 ≤ H) :
    let L := QuotientHalve.budget (cap (4*Fintype.card ι+6)) (Fintype.card ι) H
    ∃ D : Project.Ring ι K, D.1 ≠ 0 ∧ Poly T.vars L D ∧
      ∀ v, (∀ i, (v i).natAbs ≤ H) → Poly T.vars L (D * T.frame.W v) :=
  QuotientHalve.common (σ := dst ι K) T.frame_e h.escape₂ h.low hp

end Family.Data

namespace Degree
attribute [local instance] Pullback.colOrder

variable {A G K : Type*} [AddCommGroup A] [AddCommGroup G] [Field K]
    {B d : ℕ} {F : Frame A K} {π : A →+ G} {a : A} {hd : 0 < d}
    {w : Word B d} {z : Col d → K}

/-- One budget for every prefix, all digit endpoints and both searches. -/
def netBudget (B d : ℕ) :=
  QuotientHalve.budget (cap (4*(3*d-1)+6)) (3*d-1) (radius B d+1)

theorem positions (p : Columns.Plan F π a hd w) (hz : Chart.Seeds z (first hd))
    (hk : ∀ v, F.W v = 0 ↔ π v = 0) : (family p hz).Positions := by
  apply (family p hz).positions_of_kernel (π.comp (Pullback.matrix p.t)) _ (p.x_injective hk)
  · intro i j h
    rw [← Columns.axis_col,← Columns.axis_col]
    exact p.two_axes h
  intro v
  exact (Columns.zero_iff F p.b p.anchor v).trans (hk _)

theorem has_control (p : Columns.Plan F π a hd w) (hz : Chart.Seeds z (first hd))
    (hk : ∀ v, F.W v = 0 ↔ π v = 0) :
    ∃ D : Product d K, D.1 ≠ 0 ∧ Control (family p hz) B (netBudget B d) D := by
  have h := (family p hz).common (positions p hz hk) (radius B d+1) (Nat.succ_pos _)
  rw [column_count] at h
  obtain ⟨D,hD,hl,hw⟩ := h
  exact ⟨D,hD,hl,hw⟩

end Degree
end ECSolve
