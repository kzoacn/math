import ECSolve.TraceReadChain

/-!
# One global branch for an unknown torsion point

If two abscissas agree on the whole fiber, a nonzero sum requires
equal points and the tangent computes it. Otherwise there is a witness
where the secant is valid. The test checks secant identities everywhere.
Completeness still holds at exceptional points by weak representation.
Soundness only needs the witness because the target predicate does not
depend on the chosen torsion point.
-/

namespace ECSolve.TraceRead.XY

variable {K : Type*} [Field K] [DecidableEq K] {S : Surface K}

/-- The charge is for the test on three already stored arguments. -/
def checksSum (A B C : XY S) : Run Bool :=
  let a := A.load
  let b := B.load
  let c := C.load
  let x := a.x.same b.x
  if x.val then
    let y := a.same b
    let z := a.double.same c
    ⟨y.val && z.val, x.cost + y.cost + z.cost + 22⟩
  else
    let z := (a.chord b).same c
    ⟨z.val, x.cost + z.cost + 18⟩

def checksInverse (A B : XY S) : Run Bool :=
  let z := A.load.same B.load.neg
  ⟨z.val, z.cost + 12⟩

theorem cost_checksSum (A B C : XY S) : (checksSum A B C).cost ≤ 1050000*S.fee := by
  have hx := Ratio.cost_same A.load.x B.load.x
  have hy := cost_same A.load B.load
  have ht := cost_same A.load.double C.load
  have hs := cost_same (A.load.chord B.load) C.load
  have hd := cost_double_load A
  have hv := cost_chord_load A B
  have hl := S.fee_lower
  rw [show A.load.x.cost = 2 from rfl,show B.load.x.cost = 2 from rfl] at hx
  simp only [cost_load] at hy ht hs
  simp only [checksSum]
  split <;> simp only <;> omega

theorem cost_checksInverse (A B : XY S) : (checksInverse A B).cost ≤ 74*S.fee := by
  have h := cost_same A.load B.load.neg
  have h' := cost_neg_load B
  have hl := S.fee_lower
  rw [cost_load] at h
  simp only [checksInverse]
  omega

variable {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L] [DecidableEq L]
  [Nonempty (Sample S L)] {A B C : XY S} {U V Z : Sample S L → (S.curve L).Point}

theorem checksSum_iff
    (hΔ : S.W.Δ ≠ 0) (h₂ : ∀ P : Sample S L, P.pt + P.pt ≠ 0)
    (hA : ∀ P, Reps P true A (U P)) (hB : ∀ P, Reps P true B (V P))
    (hC : ∀ P, Reps P true C (Z P)) (hU : ∀ P, U P + U P ≠ 0)
    {φ : Prop} (hφ : ∀ P, U P + V P = Z P ↔ φ) : (checksSum A B C).val = true ↔ φ := by
  have ha (P : Sample S L) := (hA P).load
  have hb (P : Sample S L) := (hB P).load
  have hc (P : Sample S L) := (hC P).load
  have he : (A.load.x.same B.load.x).val = true ↔ ∀ P, U P = V P ∨ U P = -V P := by
    rw [Ratio.same_iff L hΔ h₂]
    exact forall_congr' fun P => (ha P).x_iff (hb P)
  simp only [checksSum]
  split
  next hx =>
    simp only [Bool.and_eq_true, same_iff L hΔ h₂]
    have hd (P : Sample S L) := (ha P).double (hU P)
    constructor
    · rintro ⟨hv,hw⟩
      obtain ⟨P⟩ := ‹Nonempty (Sample S L)›
      apply (hφ P).mp
      rw [← ((ha P).matches_iff (hb P)).mp (hv P)]
      exact ((hd P).matches_iff (hc P)).mp (hw P)
    intro h
    have hv (P : Sample S L) : U P = V P := by
      refine (he.mp hx P).resolve_right (fun hp => (hc P).ne ?_)
      rw [← (hφ P).mpr h, hp, neg_add_cancel]
    constructor
    · intro P
      exact ((ha P).matches_iff (hb P)).mpr (hv P)
    intro P
    apply ((hd P).matches_iff (hc P)).mpr
    rw [show U P + U P = U P + V P by rw [hv P]]
    exact (hφ P).mpr h
  next hx =>
    simp only [same_iff L hΔ h₂]
    constructor
    · intro h
      obtain ⟨P,hP⟩ := not_forall.mp (mt he.mpr hx)
      have hn : U P + V P ≠ 0 := fun hz => hP (.inr (add_eq_zero_iff_eq_neg.mp hz))
      have hw := (ha P).chord (b := true) (hb P) hn (fun _ hu => hP (.inl hu))
      exact (hφ P).mp ((hw.matches_iff (hc P)).mp (h P))
    intro h P
    have hn : U P + V P ≠ 0 := ((hφ P).mpr h).trans_ne (hc P).ne
    have hw := (ha P).chord (b := false) (hb P) hn (by simp)
    rw [(hφ P).mpr h] at hw
    exact hw.matches ((hc P).weaken false)

theorem checksInverse_iff
    (hΔ : S.W.Δ ≠ 0) (h₂ : ∀ P : Sample S L, P.pt + P.pt ≠ 0)
    (hA : ∀ P, Reps P true A (U P)) (hB : ∀ P, Reps P true B (V P))
    {φ : Prop} (hφ : ∀ P, U P + V P = 0 ↔ φ) : (checksInverse A B).val = true ↔ φ := by
  simp only [checksInverse, same_iff L hΔ h₂]
  have he (P : Sample S L) := ((hA P).load.matches_iff (hB P).load.neg).trans
    (add_eq_zero_iff_eq_neg.symm.trans (hφ P))
  constructor
  · intro h
    obtain ⟨P⟩ := ‹Nonempty (Sample S L)›
    exact (he P).mp (h P)
  exact fun h P => (he P).mpr h

end ECSolve.TraceRead.XY
