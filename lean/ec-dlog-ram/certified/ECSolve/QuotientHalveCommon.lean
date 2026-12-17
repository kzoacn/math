import ECSolve.QuotientHalve
import ECSolve.RationalHeight
import Mathlib.Data.Int.Interval

/-!
# From individual short entries to a common denominator

The list of short indices has one interval of length thirteen and all
other intervals of length three. The polynomial budget for the complete
box is quadratic in its radius, independently of the number of entries.
-/

namespace ECSolve.QuotientHalve

open Finset ECSolve.Height ECIdentity.Uniqueness

variable {ι K R : Type*} [Fintype ι] [DecidableEq ι] [Field K] [CommRing R]
  {o : ι} {V : Vars ι K R} {σ : R →+* K} {F : Frame (ι → ℤ) R} {d H : ℕ}

def shorts (o : ι) : Finset (ι → ℤ) :=
  Fintype.piFinset (fun i => if i = o then Icc (-6 : ℤ) 6 else Icc (-1 : ℤ) 1)

theorem mem_shorts {v : ι → ℤ} : v ∈ shorts o ↔ Short o v := by
  rw [shorts,Fintype.mem_piFinset]
  constructor
  · intro h
    constructor
    · intro i hi
      have hx := h i
      rw [if_neg hi,mem_Icc] at hx
      omega
    · have hx := h o
      rw [if_pos rfl,mem_Icc] at hx
      omega
  · intro h i
    by_cases hi : i = o
    · rw [if_pos hi,hi,mem_Icc]
      have := h.2
      omega
    · rw [if_neg hi,mem_Icc]
      have := h.1 i hi
      omega

theorem card_shorts (o : ι) :
    (shorts o).card = 13 * 3^(Fintype.card ι - 1) := by
  rw [shorts,Fintype.card_piFinset,← mul_prod_erase _ _ (mem_univ o),if_pos rfl,Int.card_Icc]
  have he : ∏ i ∈ univ.erase o, (if i = o then Icc (-6 : ℤ) 6 else Icc (-1 : ℤ) 1).card =
      ∏ _i ∈ univ.erase o, (3 : ℕ) := by
    apply prod_congr rfl
    intro i hi
    rw [if_neg (ne_of_mem_erase hi),Int.card_Icc]
    rfl
  rw [he,prod_const,card_erase_of_mem (mem_univ o),card_univ]
  rfl

/-- Common budget for the denominator and all cleared net entries. -/
def budget (d r H : ℕ) : ℕ :=
  2 * d * (13 * 3^(r - 1)) * (8 * H^2)

/-- All powers use the same short denominator. Its evaluated value
remains nonzero at every radius. -/
theorem common_powers (he : F.e = axis o)
    (hnz : ∀ v, σ (F.W v) ≠ 0 ∨ σ (F.W (v + 2 • F.e)) ≠ 0)
    (hw : ∀ v, Short o v → Bdd V σ d (F.W v)) :
    ∃ D : R, σ D ≠ 0 ∧ Poly V (2 * d * (13 * 3^(Fintype.card ι - 1))) D ∧
      ∀ H : ℕ, 1 ≤ H → ∀ v, (∀ i, (v i).natAbs ≤ H) →
        Poly V (budget d (Fintype.card ι) H) (D^(8 * H^2) * F.W v) := by
  obtain ⟨D,hD,hP,hW,hm⟩ := Bdd.common (shorts o) F.W
    (fun v hv => hw v (mem_shorts.mp hv))
  rw [card_shorts] at hP hW hm
  exact ⟨D,hD,hP,fun _ hH => all_poly he hnz hP (fun v hv => hW v (mem_shorts.mpr hv))
    (fun v hv => hm v (mem_shorts.mpr hv)) hH⟩

theorem common (he : F.e = axis o)
    (hnz : ∀ v, σ (F.W v) ≠ 0 ∨ σ (F.W (v + 2 • F.e)) ≠ 0)
    (hw : ∀ v, Short o v → Bdd V σ d (F.W v)) (hH : 1 ≤ H) :
    ∃ D : R, σ D ≠ 0 ∧ Poly V (budget d (Fintype.card ι) H) D ∧
      ∀ v, (∀ i, (v i).natAbs ≤ H) → Poly V (budget d (Fintype.card ι) H) (D * F.W v) := by
  obtain ⟨D,hD,hP,hW⟩ := common_powers he hnz hw
  exact ⟨D^(8 * H^2),by rw [map_pow];exact pow_ne_zero _ hD,hP.pow _,hW H hH⟩

end ECSolve.QuotientHalve
