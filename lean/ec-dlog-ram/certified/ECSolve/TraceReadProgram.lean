import ECSolve.TraceReadBranch

/-!
# Reading an annihilator residue from the Frobenius relation

The only runtime inputs are the Weierstrass coefficients, field size,
small prime and one dense polynomial. The geometric data in `Law` are
used solely in the proof. The candidate is the residue of the annihilator
itself. Its complementary trace residue is used as a scalar.
-/

namespace ECSolve.TraceRead

open WeierstrassCurve WeierstrassCurve.Affine

def traceDigit (q ℓ m : ℕ) := (q % ℓ + 1 + ℓ - m) % ℓ

variable {K : Type*} [Field K] [DecidableEq K]

namespace Surface

def check (S : Surface K) (q ℓ m : ℕ) : Run Bool :=
  let A : XY S := XY.second q
  let B := (XY.start (S := S)).times (q % ℓ)
  let t := traceDigit q ℓ m
  if t = 0 then
    let r := A.checksInverse B.val
    ⟨r.val, A.cost + B.cost + r.cost + 20⟩
  else
    let C := (XY.first (S := S) q).times t
    let r := A.checksSum B.val C.val
    ⟨r.val, A.cost + B.cost + C.cost + r.cost + 22⟩

def scan (S : Surface K) (q ℓ : ℕ) : ℕ → Run ℕ
  | 0 => ⟨0, 3⟩
  | m+1 =>
    let t := S.scan q ℓ m
    let r := S.check q ℓ m
    ⟨if r.val then m else t.val, t.cost + r.cost + 7⟩

end Surface

/-- The zero polynomial is rejected before constructing a coefficient
algebra. Its fallback result is never used for a valid prime. -/
def readResidue (W : Affine K) (q ℓ : ℕ) (g : List K) : Run ℕ :=
  let r := Dense.lead g
  if h : r.val = none then ⟨0, r.cost + 4⟩
  else
    let S : Surface K := ⟨W,g,mt (Dense.lead_none _).mpr h⟩
    let t := S.scan q ℓ ℓ
    ⟨t.val, r.cost + t.cost + 6⟩

structure Law (S : Surface K) (L : Type*) [Field L] [Algebra K L] [DecidableEq L]
    (q ℓ n : ℕ) where
  smooth : S.W.Δ ≠ 0
  prime : ℓ.Prime
  large : 2 < ℓ
  cop : q % ℓ ≠ 0
  existsPt : Nonempty (Sample S L)
  ord : ∀ P : Sample S L, addOrderOf P.pt = ℓ
  F : (S.curve L).Point →+ (S.curve L).Point
  coord : ∀ {x y : L} (h : (S.curve L).Nonsingular x y),
    ∃ h' : (S.curve L).Nonsingular (x^q) (y^q), F (.some x y h) = .some _ _ h'
  rel : ∀ P, F (F P) + q • P + n • F P = (q+1) • F P

namespace Law

variable {S : Surface K} {L : Type*} [Field L] [Algebra K L] [DecidableEq L]
  {q ℓ n : ℕ} (D : Law S L q ℓ n)

omit [DecidableEq K] in
theorem nonzero_double (P : Sample S L) (D : Law S L q ℓ n) : P.pt + P.pt ≠ 0 :=
  not_two (D.ord P) D.large

theorem first (P : Sample S L) : XY.Reps P true (XY.first q) (D.F P.pt) := by
  obtain ⟨h,hf⟩ := D.coord P.point
  rw [Sample.pt, hf]
  exact XY.reps_ofCells P _ _ (by simp) (by simp) h

theorem second (P : Sample S L) : XY.Reps P true (XY.second q) (D.F (D.F P.pt)) := by
  obtain ⟨h,hf⟩ := D.coord P.point
  obtain ⟨h',hf'⟩ := D.coord h
  rw [Sample.pt, hf, hf']
  exact XY.reps_ofCells P _ _ (by simp) (by simp) h'

omit [DecidableEq K] in
theorem ord_map {P : (S.curve L).Point} (ho : addOrderOf P = ℓ) :
    addOrderOf (D.F P) = ℓ := by
  haveI : Fact ℓ.Prime := ⟨D.prime⟩
  apply addOrderOf_eq_prime
  · rw [← map_nsmul, addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho), map_zero]
  cases P with
  | zero =>
    change addOrderOf (0 : (S.curve L).Point) = ℓ at ho
    rw [addOrderOf_zero] at ho
    have := D.large
    omega
  | some _ _ h =>
    obtain ⟨h',hf⟩ := D.coord h
    rw [hf]
    exact Point.some_ne_zero h'

omit [DecidableEq K] in
theorem target (P : Sample S L) {m : ℕ} (hm : m < ℓ) :
    D.F (D.F P.pt) + (q % ℓ) • P.pt = (traceDigit q ℓ m) • D.F P.pt ↔ m = n % ℓ := by
  have ho := D.ord_map (D.ord P)
  have ht : traceDigit q ℓ m • D.F P.pt + m • D.F P.pt = (q+1) • D.F P.pt := by
    rw [traceDigit, mod_smul ho, ← add_nsmul, Nat.sub_add_cancel (by omega : m ≤ q % ℓ + 1 + ℓ),
      add_nsmul, addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho), add_zero,
      succ_nsmul, mod_smul ho, succ_nsmul]
  have he : n • D.F P.pt = m • D.F P.pt ↔ m = n % ℓ := by
    rw [nsmul_eq_nsmul_iff_modEq, ho, Nat.ModEq, Nat.mod_eq_of_lt hm, eq_comm]
  rw [mod_smul (D.ord P), ← he]
  have hr := (D.rel P.pt).trans ht.symm
  constructor
  · intro h
    rw [h] at hr
    exact add_left_cancel hr
  intro h
  rw [h] at hr
  exact add_right_cancel hr

variable [IsAlgClosed L]

include D in
theorem check_iff {m : ℕ} (hm : m < ℓ) : (S.check q ℓ m).val = true ↔ m = n % ℓ := by
  letI := D.existsPt
  have hb (P : Sample S L) := (XY.reps_start P).times (D.ord P) (Nat.pos_of_ne_zero D.cop)
    (Nat.mod_lt q D.prime.pos)
  have hd (P : Sample S L) := not_two (D.ord_map (D.ord_map (D.ord P))) D.large
  have h₂ (P : Sample S L) := D.nonzero_double P
  simp only [Surface.check]
  split
  next ht =>
    apply XY.checksInverse_iff D.smooth h₂ D.second hb
    intro P
    simpa only [ht, zero_smul] using D.target P hm
  next ht =>
    have hc (P : Sample S L) := (D.first P).times (D.ord_map (D.ord P))
      (Nat.pos_of_ne_zero ht) (Nat.mod_lt _ D.prime.pos)
    exact XY.checksSum_iff D.smooth h₂ D.second hb hc hd (fun P => D.target P hm)

include D in
theorem scan_eq (k : ℕ) (hk : k ≤ ℓ) (h : n % ℓ < k) :
    (S.scan q ℓ k).val = n % ℓ := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [Surface.scan]
    split
    next he => exact (D.check_iff hk).mp he
    next he =>
      have hne := mt (D.check_iff hk).mpr he
      exact ih (by omega) (by omega)

include D in
theorem read_eq : (readResidue S.W q ℓ S.g).val = n % ℓ := by
  have h : (Dense.lead S.g).val ≠ none := mt (Dense.lead_none _).mp S.hg
  simp only [readResidue, dif_neg h]
  exact D.scan_eq ℓ le_rfl (Nat.mod_lt _ D.prime.pos)

end Law
end ECSolve.TraceRead
