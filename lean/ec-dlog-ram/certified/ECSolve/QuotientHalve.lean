import ECSolve.QuotientHalveStep

/-!
# A common denominator for a box of arbitrary net indices

Start with short entries and complements for the short divisors that
are nonzero at the destination. Each polar step multiplies the identity
by one complement. Every equality holds in the original commutative
ring, even if the divisor vanishes on another branch.
-/

namespace ECSolve.QuotientHalve

open ECSolve.Height ECIdentity.Uniqueness

variable {ι K R : Type*} [CommRing K] [CommRing R]
  {V : Vars ι K R} {L H E : ℕ} {D : R}

theorem extend {E' : ℕ} {x : R} (hD : Poly V L D)
    (hx : Poly V (L * E) (D^E * x)) (he : E ≤ E') :
    Poly V (L * E') (D^E' * x) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [Nat.mul_add,pow_add,mul_right_comm]
  exact hx.mul (hD.pow k)

section Polar

variable {A : Type*} [AddCommGroup A] {F : Frame A R}

def Adjacent (V : Vars ι K R) (L E : ℕ) (D : R) (F : Frame A R) (p : A) : Prop :=
  Poly V (L * E) (D^E * F.W p) ∧
  Poly V (L * E) (D^E * F.W (p+F.e)) ∧
  Poly V (L * E) (D^E * F.W (p-F.e))

/-- Clearing denominators in one polar step uses four copies of the
previous power and one short complement. -/
theorem polar_poly {p q : A} {m : R} (hd : F.W (p-q) * m = D) (hm : Poly V L m)
    (hp : Adjacent V L E D F p) (hq : Adjacent V L E D F q) :
    Poly V (L * (4 * E + 1)) (D^(4 * E + 1) * F.W (p+q)) := by
  obtain ⟨hp,hp₁,hp₂⟩ := hp
  obtain ⟨hq,hq₁,hq₂⟩ := hq
  have h := ((((hq₁.mul hq₂).neg.mul (hp.pow 2)).sub
    ((hp₁.mul hp₂).neg.mul (hq.pow 2))).mul hm)
  convert h using 1
  · ring
  · calc
      D^(4 * E + 1) * F.W (p+q) =
          (D^E)^4 * (F.W (p+q) * F.W (p-q)) * m := by
        rw [pow_succ,mul_comm 4 E,pow_mul,← hd]
        ring
      _ = _ := by rw [F.polar,Frame.X,Frame.X]; ring

end Polar

variable [DecidableEq ι] {o : ι} {σ : R →+* K} {F : Frame (ι → ℤ) R}

theorem layer (he : F.e = axis o)
    (hnz : ∀ v, σ (F.W v) ≠ 0 ∨ σ (F.W (v + 2 • F.e)) ≠ 0)
    (hW : ∀ v, Short o v → Poly V L (D * F.W v))
    (hm : ∀ v, Short o v → σ (F.W v) ≠ 0 → ∃ m, F.W v * m = D ∧ Poly V L m)
    (n : ℕ) (v : ι → ℤ) (hv : Box o (2^n) v) :
    Poly V (L * exponent n) (D^exponent n * F.W v) := by
  induction n generalizing v with
  | zero =>
    rw [exponent,pow_one,mul_one]
    exact hW v hv
  | succ n ih =>
    rw [pow_succ',exponent] at *
    have h := hnz (bits v)
    rw [he] at h
    obtain ⟨p,q,hv',hd,hn,hp,hq⟩ := split hv (fun w => σ (F.W w) ≠ 0) h
    obtain ⟨m,hdm,hm'⟩ := hm _ hd hn
    have adj (w : ι → ℤ) (hw : Inner o (2^n) w) : Adjacent V L (exponent n) D F w := by
      obtain ⟨hw,h₁,h₂⟩ := hw.neighbors
      rw [← he] at h₁ h₂
      exact ⟨ih _ hw,ih _ h₁,ih _ h₂⟩
    rw [hv']
    exact polar_poly hdm hm' (adj p hp) (adj q hq)

/-- The common exponent can be increased at will once the denominator
itself is represented. -/
theorem of_exponent (he : F.e = axis o)
    (hnz : ∀ v, σ (F.W v) ≠ 0 ∨ σ (F.W (v + 2 • F.e)) ≠ 0)
    (hD : Poly V L D) (hW : ∀ v, Short o v → Poly V L (D * F.W v))
    (hm : ∀ v, Short o v → σ (F.W v) ≠ 0 → ∃ m, F.W v * m = D ∧ Poly V L m)
    (hE : exponent (Nat.clog 2 H) ≤ E) (v : ι → ℤ) (hv : ∀ i, (v i).natAbs ≤ H) :
    Poly V (L * E) (D^E * F.W v) := by
  apply extend hD _ hE
  apply layer he hnz hW hm
  have h := Nat.le_pow_clog (by decide : 1 < 2) H
  exact ⟨fun i _ => (hv i).trans h,(hv o).trans (h.trans (Nat.le_add_right _ _))⟩

/-- One quadratic exponent suffices for the entire index box. -/
theorem all_poly (he : F.e = axis o)
    (hnz : ∀ v, σ (F.W v) ≠ 0 ∨ σ (F.W (v + 2 • F.e)) ≠ 0)
    (hD : Poly V L D) (hW : ∀ v, Short o v → Poly V L (D * F.W v))
    (hm : ∀ v, Short o v → σ (F.W v) ≠ 0 → ∃ m, F.W v * m = D ∧ Poly V L m)
    (hH : 1 ≤ H) (v : ι → ℤ) (hv : ∀ i, (v i).natAbs ≤ H) :
    Poly V (L * (8 * H^2)) (D^(8 * H^2) * F.W v) := by
  apply of_exponent he hnz hD hW hm _ v hv
  have := exponent_bound hH
  omega

end ECSolve.QuotientHalve
