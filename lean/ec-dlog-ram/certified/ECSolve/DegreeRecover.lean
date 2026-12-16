import ECSolve.DegreeRows

/-!
# Recovery without evaluating the clearing denominator

Normalize the unknown denominator only at the destination. Any solution
of the linear equations gives the same answer there. The proof multiplies
the candidate numerator by the true denominator and conversely, so even
branches on which both denominators vanish cause no problem.
-/

namespace ECSolve.Degree.System

open Finset ECSolve.Height
open ECIdentity.Uniqueness (cut)

variable {ι K : Type*} [Field K] [Fintype ι] {k : ℕ}
    {y₀ : ι → K} {Y : ι → Bool → PowerSeries K} {L N : ι → Polynomial K}
    {f D : Project.Ring ι K}

/-- The required hypothesis about degree is existential. Only the
destination value of the witness must be nonzero. -/
def Recoverable (y₀ : ι → K) (Y : ι → Bool → PowerSeries K) (k : ℕ)
    (f : Project.Ring ι K) : Prop :=
  ∃ D, D.1 ≠ 0 ∧ Poly (Project.vars y₀ Y) k D ∧ Poly (Project.vars y₀ Y) k (D*f)

theorem consistent (h : Project.Valid y₀ Y L N) (hf : Recoverable y₀ Y k f) :
    ∃ x : Col ι k → K, Solves y₀ Y f.2 x := by
  obtain ⟨D,hD,hp,hq⟩ := hf
  let V := Project.vars y₀ Y
  let a := V.C (D.1)⁻¹
  obtain ⟨b,hb⟩ := exists_synth (quadratic h) (hp.mul_const (Poly.const (D.1)⁻¹))
  obtain ⟨c,hc⟩ := exists_synth (quadratic h) (hq.mul_const (Poly.const (D.1)⁻¹))
  let x : Col ι k → K := fun j => if j.1 then b j.2 else c j.2
  have h₁ : value y₀ Y x true = D*a := hb
  have h₀ : value y₀ Y x false = D*f*a := hc
  refine ⟨x, (solves_iff _ _ _ _).mpr ⟨?_, ?_⟩⟩
  · rw [h₁]
    exact mul_inv_cancel₀ hD
  intro ε
  rw [h₁, h₀, mul_right_comm D f a]
  rfl

variable [DecidableEq ι]

theorem destination_eq (h : Project.Valid y₀ Y L N)
    {g : Project.Ring ι K} (hf : Poly (Project.vars y₀ Y) k f)
    (hg : Poly (Project.vars y₀ Y) k g)
    (he : ∀ ε, cut K k (f.2 ε) = cut K k (g.2 ε)) :
    f.1 = g.1 := by
  let w := fun ε => cut K k (Project.weight y₀ Y ε)
  let u := fun ε => cut K k (f.2 ε)
  have hf' := h.recover (w := w) (u := u) hf le_rfl (fun _ => rfl) (fun _ => rfl)
  have hg' := h.recover (w := w) (u := u) hg le_rfl (fun _ => rfl) he
  exact hf'.symm.trans hg'

/-- Agreement of the first 2k+1 coefficients on each branch is sufficient
even when no common denominator has a unit constant term. -/
theorem correct (h : Project.Valid y₀ Y L N) (hf : Recoverable y₀ Y k f)
    {x : Col ι k → K} (hx : Solves y₀ Y f.2 x) : read y₀ x = f.1 := by
  obtain ⟨D,hD,hp,hq⟩ := hf
  obtain ⟨h₁,hc⟩ := (solves_iff _ _ _ _).mp hx
  have hn := hp.mul (value_poly y₀ Y x false)
  have hd := hq.mul (value_poly y₀ Y x true)
  rw [← two_mul] at hn hd
  have ht : (D * value y₀ Y x false).1 = (D * f * value y₀ Y x true).1 := by
    apply destination_eq h hn hd
    intro ε
    simp only [Prod.snd_mul, Pi.mul_apply, map_mul]
    have he := hc ε
    rw [map_mul] at he
    rw [← he]
    ring
  rw [Prod.fst_mul, Prod.fst_mul, Prod.fst_mul, h₁, mul_one] at ht
  rw [read_eq y₀ Y]
  exact mul_left_cancel₀ hD ht

end ECSolve.Degree.System
