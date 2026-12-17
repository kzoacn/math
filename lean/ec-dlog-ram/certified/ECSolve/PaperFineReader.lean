import ECSolve.PaperFineChart

namespace ECSolve.FineDigits
open ECIdentity Digits Finset PaperRate PaperRate.LiftedSearch Normalize Primary
open TraceCRT.BinaryPT

/-- A digit evaluator receives computed columns and the two word types.
The endpoint has d places in radix Y and the prefix has a places in radix B. -/
abbrev Engine := (F : Presentation) → (Y d B a : ℕ) → 0 < a →
  Word Y d → F.K → F.K → F.K → Columns.Payload F.K a → Word B a → F.K × Batch

def ValidAt (solve : Engine) (F : Presentation) (Y d B a : ℕ) (ha : 0 < a) : Prop :=
  ∀ (C : Chart.Input F.K) (hΔ : C.curve.Δ ≠ 0) (hp : Long C.P)
    (hq : 9 ≤ Fintype.card F.K) (m : ℕ) (hsize : m < B^a)
    (u : Fin 2 → ℤ) (p : Columns.RankPlan C hΔ hp hq ha hsize u)
    (D : Columns.Payload F.K a), D.Realizes p →
    Odd Y → 1 < Y → Y^d ≤ B^a → ∀ (w : Word Y d) (z : Word B a),
      (solve F Y d B a ha w C.a C.r C.s D z).1 =
        sumBoxes ⟨p.net.W,p.net.C,D.c⟩ w (forms B ha D.h) z

def read (solve : Engine) (F : Presentation) (Y d B a : ℕ) (ha : 0 < a)
    (w : Word Y d) (C : Chart.Input F.K) (u : Fin 2 → ℤ) (N : ℕ) : F.K × Batch :=
  if hN : N < B^a then
    solve F Y d B a ha w C.a C.r C.s (Columns.prepare C B ha u) (digits B a N hN)
  else (0,⟨0,[]⟩)

def get (solve : Engine) (F : Presentation) (Y d B a : ℕ) (ha : 0 < a)
    (w : Word Y d) (C : Chart.Input F.K) : Driver.Request → F.K × Batch
  | .base N => read solve F Y d B a ha w C 0 N
  | .mark N => read solve F Y d B a ha w C Chart.Input.second N

theorem computes {solve : Engine} {F : Presentation} {Y d B a m : ℕ} {ha : 0 < a}
    (ok : ValidAt solve F Y d B a ha) (hy : 1 < Y) (hY : Odd Y)
    (hb : 0 < B) (cap : Y^d ≤ B^a) (hsize : m < Y^d) (hm : Odd m) :
    ComputesAt a (prefixes (get solve F Y d B a ha (digits Y d m hsize))) hsize := by
  intro C hΔ hp hq hP hQ hord
  have h (u : Fin 2 → ℤ) (N : ℕ) (hN : N ≤ m+1) :
      (read solve F Y d B a ha (digits Y d m hsize) C u N).1 =
      ∑ i ∈ range N, C.weights hq Y d m hsize u i := by
    obtain ⟨p,H,h⟩ := chart C hΔ hp hq ha hb hy hY cap hsize hm hP hQ hord u
    rw [read,dite_eq_left ((hN.trans_lt (Columns.next_lt hY hm hsize)).trans_le cap),h N hN]
    exact ok C hΔ hp hq _ _ _ p _ H hY hy cap _ _
  exact ⟨h 0,fun n hn => h Chart.Input.second n (hn.trans (Nat.le_succ _))⟩

def radix (D : CurveInput) :=
  Admissible.base (selector D.presentation.p) (bitSpan D.q)

theorem capacity (D : CurveInput) : (input D).B ^ (input D).d = radix D ^ width D := by
  rw [width,pow_mul]
  rfl

theorem width_pos (D : CurveInput) : 0 < width D := by
  have h := (input D).cap
  change oddModulus D + 1 < (input D).B ^ (input D).d at h
  rw [capacity] at h
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,pow_zero] at h
  omega

def reader (solve : Engine) (D : CurveInput) : Reader D :=
  get solve (oddInput D).presentation (input D).B (input D).d (radix D) (width D)
    (width_pos D) (digits _ _ _ (capacity' D))

theorem run_correct (solve : Engine) (D : CurveInput)
    (ok : room D → ValidAt solve (oddInput D).presentation (input D).B
      (input D).d (radix D) (width D) (width_pos D)) :
    let z := LiftedSearch.run D (reader solve D)
    Specification.correctPair D z.1.1 z.1.2 ∧
    z.2.length ≤ overhead 4 (bitSpan D.q) ∧
    ∀ b ∈ z.2, ∃ C q, Driver.Within (oddModulus D) q ∧ b = (reader solve D C q).2 := by
  apply run_spec
  intro hr
  have h := (input D).cap
  change oddModulus D + 1 < (input D).B ^ (input D).d at h
  have hy : 1 < (input D).B := by
    by_contra! ht
    have hu := Nat.pow_le_pow_left ht (input D).d
    rw [one_pow] at hu
    omega
  have hb : 0 < radix D := by
    rw [capacity] at h
    exact Nat.pos_of_ne_zero fun hz => by rw [hz,zero_pow (width_pos D).ne'] at h; omega
  exact computes (ok hr) hy (input D).hb hb (capacity D).le (capacity' D) (projected_ready D).odd

end ECSolve.FineDigits
