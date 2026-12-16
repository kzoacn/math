import ECSolve.Columns

/-!
# Deterministic selection of distinct abscissas

A trial uses four values of the original net. Its first value tests
whether the projected point is affine. Once it is affine, the abscissa
alone tests collision with either sign of a previously chosen point.
The algorithm receives neither the order nor a homomorphism as data.
-/

namespace ECSolve.Columns
open ECIdentity ECIdentity.Digits Finset

variable {A G K ι : Type*} [AddCommGroup A] [AddCommGroup G] [Field K] {d : ℕ}

theorem x_criterion (F : Frame A K) (π : A →+ G) (hk : ∀ v, F.W v = 0 ↔ π v = 0)
    {u v : A} (hu : π u ≠ 0) (hv : π v ≠ 0) :
    F.x u ≠ F.x v ↔ π u ≠ π v ∧ π u ≠ -π v := by
  have h₁ := mt (hk u).mp hu
  have h₂ := mt (hk v).mp hv
  have hh := F.polar_affine u v h₁ h₂
  have hz : F.W (u+v) * F.W (u-v) ≠ 0 ↔ F.x u ≠ F.x v := by
    rw [hh]
    simp only [ne_eq, mul_eq_zero, (pow_ne_zero 2 h₁), (pow_ne_zero 2 h₂), or_false,
      sub_eq_zero, eq_comm (a := F.x v)]
  rw [← hz, ne_eq, mul_eq_zero, hk, hk, map_add, map_sub, sub_eq_zero,
    ← eq_neg_iff_add_eq_zero, not_or, and_comm]

/-- The two coordinate formulas give affine coordinates when w is nonzero. -/
structure Entry (K : Type*) where
  w : K
  x : K
  y : K

def samples (a z up down up₂ : K) : Entry K :=
  let z₂ := z*z
  ⟨z, -(up*down) / z₂, up₂*(down*down) / (a*(z₂*z))⟩

def entry (W : A → K) (e : A) (a : K) (v : A) : Entry K :=
  samples a (W v) (W (v+e)) (W (v-e)) (W (v+e+e))

theorem entry_eq (F : Frame A K) (v : A) :
    entry F.W F.e F.a v = ⟨F.W v, F.x v, F.y v⟩ := by
  simp only [entry, samples, Frame.x, Frame.X, Frame.y, Frame.Y,
    pow_succ, pow_zero, one_mul]

abbrev Trial (d : ℕ) := Fin (6*d+3)

def holds (F : Frame A K) (T : ι → A) (r : ι) (rows : ι → Trial d → Entry K) : Prop :=
  ∀ i k, rows i k = entry F.W F.e F.a (T i + k.val • T r)

section Algorithm

variable [DecidableEq K]

def accepts (p : Entry K) (old : List K) : Bool :=
  decide (p.w ≠ 0) && old.all (fun x => decide (p.x ≠ x))

def pick (row : Trial d → Entry K) (old : List K) : Trial d :=
  ((List.finRange (6*d+3)).find? fun k => accepts (row k) old).getD 0

theorem pick_ok (row : Trial d → Entry K) (old : List K)
    (h : ∃ k, accepts (row k) old = true) : accepts (row (pick row old)) old = true := by
  unfold pick
  cases he : (List.finRange (6*d+3)).find? (fun k => accepts (row k) old) with
  | none =>
    obtain ⟨k,hk⟩ := h
    exact ((List.find?_eq_none.mp he) k (List.mem_finRange _) hk).elim
  | some k => exact List.find?_some (p := fun k => accepts (row k) old) he

variable [DecidableEq ι]

def offset : List (ι × Trial d) → ι → Trial d
  | [], _ => 0
  | (i,k)::xs, j => if j = i then k else offset xs j

def test (rows : ι → Trial d → Entry K) (i : ι) (old : List ι) (v : ι → Trial d) :=
  pick (rows i) (old.map fun j => (rows j (v j)).x)

/-- On a list omitting the anchor, its offset defaults to zero. Each step
solves the tail once, then tests one row against the retained abscissas. -/
def select (rows : ι → Trial d → Entry K) (r : ι) : List ι → List (ι × Trial d)
  | [] => []
  | i::xs =>
    let a := select rows r xs
    let k := test rows i (r::xs) (offset a)
    (i,k)::a

def shifts (rows : ι → Trial d → Entry K) (r : ι) (xs : List ι) (i : ι) :=
  (offset (select rows r xs) i).val

theorem shifts_le (rows : ι → Trial d → Entry K) (r : ι) (xs : List ι) (i : ι) :
    shifts rows r xs i ≤ 6*d+2 :=
  Nat.le_of_lt_succ (offset (select rows r xs) i).isLt

theorem shifts_cons (rows : ι → Trial d → Entry K) (r i j : ι) (xs : List ι) :
    shifts rows r (i::xs) j =
      if j = i then (test rows i (r::xs) (offset (select rows r xs))).val
      else shifts rows r xs j := by
  simp only [shifts, select, offset]
  split <;> rfl

end Algorithm

section Proof

variable (F : Frame A K) (π : A →+ G) (hk : ∀ v, F.W v = 0 ↔ π v = 0)
    [DecidableEq K] [DecidableEq ι] {T : ι → A} {r : ι}
    {rows : ι → Trial d → Entry K} (hr : holds F T r rows)

include hk hr in
theorem accepts_iff (i : ι) (old : List ι) (v : ι → Trial d)
    (hs : Separated old.toFinset (π ∘ shift T r (fun j => (v j).val))) (k : Trial d) :
    accepts (rows i k) (old.map fun j => (rows j (v j)).x) = true ↔
    π (T i + k.val • T r) ≠ 0 ∧
      ∀ j ∈ old.toFinset, π (T i + k.val • T r) ≠ π (T j + (v j).val • T r) ∧
        π (T i + k.val • T r) ≠ -π (T j + (v j).val • T r) := by
  unfold holds at hr
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.mem_toFinset, hr, entry_eq,
    ne_eq, hk]
  refine and_congr_right fun hi => forall_congr' fun j => forall_congr' fun hj => ?_
  exact x_criterion F π hk hi (hs.1 j (List.mem_toFinset.mpr hj))

include hk hr in
theorem test_ok (hp : 12*d+6 < addOrderOf (π (T r))) (i : ι)
    (old : List ι) (v : ι → Trial d)
    (hs : Separated old.toFinset (π ∘ shift T r (fun j => (v j).val)))
    (hc : old.toFinset.card ≤ 3*d-2) :
    let k := test rows i old v
    π (T i + k.val • T r) ≠ 0 ∧
      ∀ j ∈ old.toFinset, π (T i + k.val • T r) ≠ π (T j + (v j).val • T r) ∧
        π (T i + k.val • T r) ≠ -π (T j + (v j).val • T r) := by
  apply (accepts_iff F π hk hr i old v hs _).mp
  apply pick_ok
  obtain ⟨a,ha,hz,hc'⟩ := choose_one (π (T r)) (π (T i)) hp old.toFinset
    (π ∘ shift T r (fun j => (v j).val)) hc
  let k : Trial d := ⟨a, by omega⟩
  refine ⟨k, (accepts_iff F π hk hr i old v hs k).mpr ?_⟩
  rw [map_add, map_nsmul]
  exact ⟨hz,hc'⟩

include hk hr in
theorem shifts_ok [Fintype ι] (hp : 12*d+6 < addOrderOf (π (T r)))
    (hc : Fintype.card ι ≤ 3*d-1) (xs : List ι) (hn : xs.Nodup) (hz : r ∉ xs) :
    shifts rows r xs r = 0 ∧ Separated (insert r xs.toFinset) (π ∘ shift T r (shifts rows r xs)) := by
  induction xs with
  | nil =>
    have hp' : π (T r) ≠ 0 := by
      intro he
      rw [he, addOrderOf_zero] at hp
      omega
    refine ⟨rfl,?_⟩
    simp [Separated, shift, shifts, select, offset, hp']
  | cons i xs ih =>
    obtain ⟨hi,hn'⟩ := List.nodup_cons.mp hn
    have ⟨hri,hz'⟩ := not_or.mp (mt List.mem_cons.mpr hz)
    obtain ⟨h0,hs⟩ := ih hn' hz'
    have hnot : i ∉ (r::xs).toFinset := by simp [hi, Ne.symm hri]
    have hcard : (r::xs).toFinset.card ≤ 3*d-2 := by
      have he := card_le_univ (insert i (r::xs).toFinset)
      rw [card_insert_of_notMem hnot] at he
      omega
    rw [← List.toFinset_cons] at hs
    have he := test_ok F π hk hr hp i (r::xs) (offset (select rows r xs)) hs hcard
    refine ⟨by rw [shifts_cons, if_neg hri, h0],?_⟩
    rw [List.toFinset_cons, insert_comm, ← List.toFinset_cons]
    refine hs.extend ?_ ?_ ?_
    · intro j hj
      have hji : j ≠ i := fun h => hnot (h ▸ hj)
      simp only [Function.comp_apply, shift, shifts_cons, if_neg hji]
    · simp only [Function.comp_apply, shift, shifts_cons]
      exact he.1
    · intro j hj
      simp only [Function.comp_apply, shift, shifts_cons]
      exact he.2 j hj

end Proof

end ECSolve.Columns
