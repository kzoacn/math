/- Copyright (c) 2026 Kaiyi Zhang. MIT license, see lean437/LICENSE.
Adapted to Lean 4.37 from kzoacn/math at c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d,
lean/ec-dlog/research/ShortWindow.lean. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite short-window expansion of products of half-line indicators

The coordinates lie in a linearly ordered commutative ring. The values
of the indicators and the summation weights may lie in any commutative
ring. A separate constant on each open ray suffices, and the value at
the origin is arbitrary.

The difference factors determine a single quadratic window. It is
inserted before expanding those differences. After expansion, each
signed summand still has one half-line factor per original coordinate.
We also bound the energy of the next set of coordinates.
-/

namespace ECIdentity.ShortWindow

open Finset

variable {α R ι : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]

/-- Values on each open half-line are constant. -/
def RayConstant (f : α → R) : Prop := ∀ x v, 0 < x*v → f x = f v

def H (R : Type*) [CommRing R] (x : α) : R := if 0 ≤ x then 1 else 0

def Hstrict (R : Type*) [CommRing R] (x : α) : R := if 0 < x then 1 else 0

theorem ray_H (R : Type*) [CommRing R] : RayConstant (H (α := α) R) := by
  intro x v hx
  rcases mul_pos_iff.mp hx with ⟨hx,hv⟩ | ⟨hx,hv⟩
  · simp [H, hx.le, hv.le]
  · simp [H, hx.not_ge, hv.not_ge]

theorem ray_Hstrict (R : Type*) [CommRing R] : RayConstant (Hstrict (α := α) R) := by
  intro x v hx
  rcases mul_pos_iff.mp hx with ⟨hx,hv⟩ | ⟨hx,hv⟩
  · simp [Hstrict, hx, hv]
  · simp [Hstrict, hx.not_gt, hv.not_gt]

variable {B x v δ : α}

/-- A crossing controls both coordinates. This includes the cases x = 0
and v = 0 and allows the degenerate scale B = 0. -/
theorem crossing {f : α → R} (hf : RayConstant f) (hB : 0 ≤ B)
    (hx : x = B*v+δ) (hne : f x ≠ f v) :
    x*v ≤ 0 ∧ x^2 + B^2*v^2 ≤ δ^2 := by
  have hc := le_of_not_gt (fun h => hne (hf x v h))
  refine ⟨hc, ?_⟩
  have hd : δ = x-B*v := by rw [hx, add_sub_cancel_left]
  rw [hd]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hB hc]

theorem crossing_window {f : α → R} (hf : RayConstant f) (hB : 0 ≤ B)
    (hx : x = B*v+δ) (hne : f x ≠ f v) : x^2 ≤ δ^2 := by
  have h := (crossing hf hB hx hne).2
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg B) (sq_nonneg v))) h

variable [CommRing R]

theorem one_step {f : α → R} (hf : RayConstant f) (hB : 0 ≤ B)
    (hx : x = B*v+δ) :
    f x = f v + (if x^2 ≤ δ^2 then 1 else 0) * (f x - f v) := by
  split
  · ring
  · next h =>
    have he : f x = f v := by_contra fun hn => h (crossing_window hf hB hx hn)
    simp [he]

theorem half_line (R : Type*) [CommRing R] (hB : 0 ≤ B) (hx : x = B*v+δ) :
    H R x = H R v + (if x^2 ≤ δ^2 then 1 else 0) * (H R x - H R v) :=
  one_step (ray_H R) hB hx

/-! ## Joint support before sign expansion -/

section Products

variable {S I J : Finset ι} {D : α} {X V Δ : ι → α} {F : ι → α → R}

/-- No nonzero product of differences can escape this combined window.
The same result applies with a different scale in each coordinate. -/
theorem difference_energy {b : ι → α}
    (hf : ∀ i ∈ I, RayConstant (F i)) (hb : ∀ i ∈ I, 0 ≤ b i)
    (hx : ∀ i ∈ I, X i = b i*V i+Δ i)
    (hne : (∏ i ∈ I, (F i (X i)-F i (V i))) ≠ 0) :
    (∑ i ∈ I, ((X i)^2 + (b i)^2*(V i)^2)) ≤ ∑ i ∈ I, (Δ i)^2 := by
  refine sum_le_sum fun i hi => ?_
  refine (crossing (hf i hi) (hb i hi) (hx i hi) ?_).2
  intro he
  exact hne (prod_eq_zero hi (sub_eq_zero.mpr he))

theorem joint_window (hI : I ⊆ S)
    (hf : ∀ i ∈ S, RayConstant (F i)) (hB : 0 ≤ B)
    (hx : ∀ i ∈ S, X i = B*V i+Δ i)
    (hd : (∑ i ∈ S, (Δ i)^2) ≤ D)
    (hne : (∏ i ∈ I, (F i (X i)-F i (V i))) ≠ 0) :
    (∑ i ∈ I, (X i)^2) ≤ D := by
  have he := difference_energy (b := fun _ => B)
    (fun i hi => hf i (hI hi)) (fun _ _ => hB) (fun i hi => hx i (hI hi)) hne
  apply le_trans _ (he.trans ((sum_le_sum_of_subset_of_nonneg hI
    (fun i _ _ => sq_nonneg (Δ i))).trans hd))
  exact sum_le_sum fun i _ =>
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

variable [DecidableEq ι]

def differenceTerm (S I : Finset ι) (F : ι → α → R) (X V : ι → α) : R :=
  (∏ i ∈ I, (F i (X i)-F i (V i))) * ∏ i ∈ S \ I, F i (V i)

/-- One aggregate indicator for the chosen difference set. It can be
inserted for the unexpanded product even over rings with zero divisors. -/
theorem insert_window (hI : I ⊆ S)
    (hf : ∀ i ∈ S, RayConstant (F i)) (hB : 0 ≤ B)
    (hx : ∀ i ∈ S, X i = B*V i+Δ i) (hd : (∑ i ∈ S, (Δ i)^2) ≤ D) :
    differenceTerm S I F X V =
      (if (∑ i ∈ I, (X i)^2) ≤ D then 1 else 0) * differenceTerm S I F X V := by
  split
  · rw [one_mul]
  · next hout =>
    have hz : (∏ i ∈ I, (F i (X i)-F i (V i))) = 0 := by
      by_contra h
      exact hout (joint_window hI hf hB hx hd h)
    simp [differenceTerm, hz]

theorem product_windows (S : Finset ι)
    (hf : ∀ i ∈ S, RayConstant (F i)) (hB : 0 ≤ B)
    (hx : ∀ i ∈ S, X i = B*V i+Δ i) (hd : (∑ i ∈ S, (Δ i)^2) ≤ D) :
    (∏ i ∈ S, F i (X i)) =
      ∑ I ∈ S.powerset, (if (∑ i ∈ I, (X i)^2) ≤ D then 1 else 0) *
        differenceTerm S I F X V := by
  have h := Finset.prod_add (fun i => F i (X i)-F i (V i)) (fun i => F i (V i)) S
  simp only [sub_add_cancel] at h
  rw [h]
  exact sum_congr rfl fun I hi => insert_window (mem_powerset.mp hi) hf hB hx hd


/-- J indexes the negative choices in the expanded differences. Thus
X is used precisely on I ∖ J and V is used everywhere else. -/
def select (I J : Finset ι) (X V : ι → α) (i : ι) : α :=
  if i ∈ I \ J then X i else V i

omit [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] in
theorem selected_product (hI : I ⊆ S) (hJ : J ⊆ I)
    (F : ι → α → R) (X V : ι → α) :
    (∏ i ∈ S, F i (select I J X V i)) =
      (∏ i ∈ S \ I, F i (V i)) * ((∏ i ∈ I \ J, F i (X i)) * ∏ i ∈ J, F i (V i)) := by
  let g := fun i => F i (select I J X V i)
  have ho : (∏ i ∈ S \ I, g i) = ∏ i ∈ S \ I, F i (V i) := by
    refine prod_congr rfl fun i hi => ?_
    simp [g, select, (mem_sdiff.mp hi).2]
  have hx : (∏ i ∈ I \ J, g i) = ∏ i ∈ I \ J, F i (X i) := by
    refine prod_congr rfl fun i hi => ?_
    exact congrArg (F i) (ite_eq_left hi)
  have hv : (∏ i ∈ J, g i) = ∏ i ∈ J, F i (V i) := by
    refine prod_congr rfl fun i hi => ?_
    simp [g, select, hi]
  rw [← ho, ← hx, ← hv, prod_sdiff hJ, prod_sdiff hI]

omit [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] in
theorem expand_difference (hI : I ⊆ S) (F : ι → α → R) (X V : ι → α) :
    differenceTerm S I F X V =
      ∑ J ∈ I.powerset, (-1:R)^J.card * ∏ i ∈ S, F i (select I J X V i) := by
  rw [differenceTerm, Finset.prod_sub, sum_mul]
  refine sum_congr rfl fun J hj => ?_
  rw [selected_product hI (mem_powerset.mp hj)]
  ring

/-- After expansion the same window occurs for every J within I. The
sign is explicit and there remains just one factor for each i in S. -/
theorem short_window (S : Finset ι)
    (hf : ∀ i ∈ S, RayConstant (F i)) (hB : 0 ≤ B)
    (hx : ∀ i ∈ S, X i = B*V i+Δ i) (hd : (∑ i ∈ S, (Δ i)^2) ≤ D) :
    (∏ i ∈ S, F i (X i)) =
      ∑ I ∈ S.powerset, (if (∑ i ∈ I, (X i)^2) ≤ D then 1 else 0) *
        ∑ J ∈ I.powerset, (-1:R)^J.card * ∏ i ∈ S, F i (select I J X V i) := by
  rw [product_windows S hf hB hx hd]
  refine sum_congr rfl fun I hi => ?_
  rw [expand_difference (mem_powerset.mp hi)]

theorem half_line_product (R : Type*) [CommRing R] (S : Finset ι) (hB : 0 ≤ B)
    (hx : ∀ i ∈ S, X i = B*V i+Δ i) (hd : (∑ i ∈ S, (Δ i)^2) ≤ D) :
    (∏ i ∈ S, H R (X i)) =
      ∑ I ∈ S.powerset, (if (∑ i ∈ I, (X i)^2) ≤ D then 1 else 0) *
        ∑ J ∈ I.powerset, (-1:R)^J.card * ∏ i ∈ S, H R (select I J X V i) :=
  short_window (F := fun _ => H R) S (fun _ _ => ray_H R) hB hx hd

/-- The bounds are only needed on the support of the summation weight.
A whole family of coupled finite sums can therefore use the expansion. -/
theorem weighted_short_window {Z : Type*} (Ω : Finset Z) (S : Finset ι) (w : Z → R)
    (X V Δ : Z → ι → α) (hf : ∀ i ∈ S, RayConstant (F i)) (hB : 0 ≤ B)
    (hx : ∀ z ∈ Ω, w z ≠ 0 → ∀ i ∈ S, X z i = B*V z i+Δ z i)
    (hd : ∀ z ∈ Ω, w z ≠ 0 → (∑ i ∈ S, (Δ z i)^2) ≤ D) :
    (∑ z ∈ Ω, w z * ∏ i ∈ S, F i (X z i)) =
      ∑ I ∈ S.powerset, ∑ J ∈ I.powerset, (-1:R)^J.card *
        ∑ z ∈ Ω with (∑ i ∈ I, (X z i)^2) ≤ D,
          w z * ∏ i ∈ S, F i (select I J (X z) (V z) i) := by
  calc
    _ = ∑ z ∈ Ω, ∑ I ∈ S.powerset, ∑ J ∈ I.powerset, (-1:R)^J.card *
          (if (∑ i ∈ I, (X z i)^2) ≤ D then
            w z * ∏ i ∈ S, F i (select I J (X z) (V z) i) else 0) := by
      refine sum_congr rfl fun z hz => ?_
      by_cases hw : w z = 0
      · simp [hw]
      rw [short_window S hf hB (hx z hz hw) (hd z hz hw), mul_sum]
      refine sum_congr rfl fun I _ => ?_
      by_cases hc : (∑ i ∈ I, (X z i)^2) ≤ D
      · simp only [ite_eq_left hc, one_mul, mul_sum]
        refine sum_congr rfl fun J _ => ?_
        ring
      · simp [hc]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun I _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun J _ => ?_
      rw [sum_filter, mul_sum]

end Products

/-- Three choices per index, including all terms even if some vanish. -/
theorem branch_count (S : Finset ι) :
    (∑ I ∈ S.powerset, I.powerset.card) = 3^S.card := by
  classical
  simpa [card_powerset] using (Finset.prod_add (fun _ => (2:ℕ)) (fun _ => 1) S).symm


/-! ## Energy inequalities for one level of the recursion -/

section Energy

variable {S I : Finset ι} {A C D M W K : α} {X V Δ r s : ι → α}

omit [LinearOrder α] [IsStrictOrderedRing α] in
theorem rotation_identity (S : Finset ι) (A C : α) (r s : ι → α) :
    (∑ i ∈ S, (C*r i+A*s i)^2) + (∑ i ∈ S, (A*r i-C*s i)^2) =
      (A^2+C^2) * ∑ i ∈ S, ((r i)^2+(s i)^2) := by
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem rotation_bound (hd : ∀ i ∈ S, Δ i = C*r i+A*s i)
    (hm : (∑ i ∈ S, ((r i)^2+(s i)^2)) ≤ M) :
    (∑ i ∈ S, (Δ i)^2) ≤ (A^2+C^2)*M := by
  have he : (∑ i ∈ S, (Δ i)^2) = ∑ i ∈ S, (C*r i+A*s i)^2 :=
    sum_congr rfl fun i hi => by rw [hd i hi]
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [← rotation_identity]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem delta_bound (hB : B = A^2+1) (hd : ∀ i ∈ S, Δ i = r i+A*s i)
    (hm : (∑ i ∈ S, ((r i)^2+(s i)^2)) ≤ M) :
    (∑ i ∈ S, (Δ i)^2) ≤ B*M := by
  rw [hB]
  simpa only [one_pow] using rotation_bound (C := 1) (A := A)
    (Δ := Δ) (fun i hi => by rw [one_mul, hd i hi]) hm

omit [LinearOrder α] [IsStrictOrderedRing α] in
theorem coarse_identity (S : Finset ι) (hx : ∀ i ∈ S, X i = B*V i+Δ i) :
    B^2 * (∑ i ∈ S, (V i)^2) + (∑ i ∈ S, (X i+Δ i)^2) =
      2*((∑ i ∈ S, (X i)^2) + ∑ i ∈ S, (Δ i)^2) := by
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [hx i hi]
  ring

theorem coarse_bound (hx : ∀ i ∈ S, X i = B*V i+Δ i)
    (hw : (∑ i ∈ S, (X i)^2) ≤ W) (hd : (∑ i ∈ S, (Δ i)^2) ≤ D) :
    B^2 * (∑ i ∈ S, (V i)^2) ≤ 2*(W+D) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hw hd) zero_le_two)
  rw [← coarse_identity S hx]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem recursion_bound (hB : B = A^2+1) (hd : ∀ i ∈ S, Δ i = r i+A*s i)
    (hm : (∑ i ∈ S, ((r i)^2+(s i)^2)) ≤ M)
    (hx : ∀ i ∈ S, X i = B*V i+Δ i) {h : ℕ}
    (hw : (∑ i ∈ S, (X i)^2) ≤ (h:α)*K^2) :
    B^2 * (∑ i ∈ S, (V i)^2) ≤ 2*((h:α)*K^2+B*M) :=
  coarse_bound hx hw (delta_bound hB hd hm)

theorem box_energy (hw : ∀ i ∈ S, |X i| ≤ K) :
    (∑ i ∈ S, (X i)^2) ≤ (S.card:α)*K^2 := by
  have h := sum_le_sum (s := S) (f := fun i => (X i)^2) (g := fun _ => K^2)
    (fun i hi => sq_le_sq.mpr ((hw i hi).trans (le_abs_self K)))
  simpa only [sum_const, nsmul_eq_mul] using h

variable [DecidableEq ι]

/-- After the differences have been expanded, each mixed vector has
energy bounded by the short-window energy plus the coarse energy.
This uses only membership in the window retained on the branch. -/
theorem selected_energy (hI : I ⊆ S) (J : Finset ι) (X V : ι → α) :
    (∑ i ∈ S, (select I J X V i)^2) ≤
      (∑ i ∈ I, (X i)^2) + ∑ i ∈ S, (V i)^2 := by
  have hi : S.filter (fun i => i ∈ I) = I := by
    ext i
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun h => hI h
  have h : (∑ i ∈ I, (X i)^2) = ∑ i ∈ S, if i ∈ I then (X i)^2 else 0 := by
    rw [← sum_filter, hi]
  rw [h, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h' : i ∈ I
  · rw [ite_eq_left h', select]
    split
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  · simp [select, h']

theorem child_bound (hI : I ⊆ S) (J : Finset ι)
    (hx : ∀ i ∈ S, X i = B*V i+Δ i) (hw : (∑ i ∈ S, (X i)^2) ≤ W)
    (hd : (∑ i ∈ S, (Δ i)^2) ≤ D) (hi : (∑ i ∈ I, (X i)^2) ≤ D) :
    B^2 * (∑ i ∈ S, (select I J X V i)^2) ≤ B^2*D + 2*(W+D) := by
  refine (mul_le_mul_of_nonneg_left (selected_energy hI J X V) (sq_nonneg B)).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left hi (sq_nonneg _)) (coarse_bound hx hw hd)

end Energy


/-! ## Direct half-line form with one constraint per branch -/

section HalfLines

variable {S I : Finset ι} {A M W : α} {X V Δ r s : ι → α}

omit [IsStrictOrderedRing α] in
theorem half_line_value (R : Type*) [CommRing R] (S : Finset ι) (X : ι → α) :
    (∏ i ∈ S, H R (X i)) = if ∀ i ∈ S, 0 ≤ X i then 1 else 0 := by
  split
  · next h => exact prod_eq_one (fun i hi => ite_eq_left (h i hi))
  · next h =>
    obtain ⟨i,hi,hn⟩ : ∃ i ∈ S, ¬ 0 ≤ X i := by
      simpa only [not_forall, exists_prop] using h
    exact prod_eq_zero hi (ite_eq_right hn)

variable [DecidableEq ι]

/-- Combine the rotation estimate, the signed expansion and the mixed
energy bound. The latter applies even where a difference cancels. -/
theorem recursive_window (R : Type*) [CommRing R] (hB : B = A^2+1)
    (hd : ∀ i ∈ S, Δ i = r i+A*s i)
    (hm : (∑ i ∈ S, ((r i)^2+(s i)^2)) ≤ M)
    (hx : ∀ i ∈ S, X i = B*V i+Δ i) (hw : (∑ i ∈ S, (X i)^2) ≤ W) :
    ((∏ i ∈ S, H R (X i)) =
      ∑ I ∈ S.powerset with (∑ i ∈ I, (X i)^2) ≤ B*M,
        ∑ J ∈ I.powerset, (-1:R)^J.card *
          (if ∀ i ∈ S, 0 ≤ select I J X V i then (1:R) else 0)) ∧
    (∀ I ∈ S.powerset, (∑ i ∈ I, (X i)^2) ≤ B*M → ∀ J ∈ I.powerset,
      B^2 * (∑ i ∈ S, (select I J X V i)^2) ≤ B^2*(B*M)+2*(W+B*M)) := by
  have hb : 0 ≤ B := hB.symm ▸ add_nonneg (sq_nonneg A) zero_le_one
  have he := delta_bound hB hd hm
  constructor
  · rw [half_line_product R S hb hx he, sum_filter]
    refine sum_congr rfl fun I _ => ?_
    split
    · rw [one_mul]
      refine sum_congr rfl fun J _ => ?_
      rw [half_line_value]
    · rw [zero_mul]
  · intro I hi h J _
    exact child_bound (mem_powerset.mp hi) J hx hw he h

end HalfLines

/-! ## A dimension-independent radius update

Write U for W^(2/5). The hypotheses use only polynomial comparisons so
the estimates hold in ordered rings without a division operation.
-/

section Radius

variable {U M W A L N : α}

/-- Rounding a fifth root up to the next even integer adds at most 2. -/
theorem scale_range {q : α} (hq : 1 ≤ q) (hlo : q ≤ A) (hhi : A ≤ q+2) :
    q^2 ≤ A^2+1 ∧ A^2+1 ≤ 10*q^2 := by
  have hp := zero_le_one.trans hq
  have h1 := (sq_le_sq₀ hp (hp.trans hlo)).mpr hlo
  have h2 := (sq_le_sq₀ (hp.trans hlo) ((hp.trans hlo).trans hhi)).mpr hhi
  constructor
  · exact h1.trans (le_add_of_nonneg_right zero_le_one)
  · nlinarith only [hq,h2,sq_nonneg (q-1)]

/-- All constants are exact. N is the number of half-lines, L is the
new squared norm, and M is the rotation-shell cutoff. -/
theorem radius_bound (hn : 0 ≤ N) (hu : 1 ≤ U) (hw : W^2 ≤ U^5)
    (hlo : U ≤ B) (hhi : B ≤ 10*U) (hm : 3*M ≤ 4*N*B^2)
    (he : B^2*L ≤ B^2*(B*M)+2*(N*W^2+B*M)) :
    L ≤ 1362*N*U^3 := by
  have hp : 0 < U := zero_lt_one.trans_le hu
  have hb := hp.trans_le hlo
  have hb2 := sq_pos_of_pos hb
  have h3 : B^3 ≤ 1000*U^3 := by
    have hh := pow_le_pow_left₀ hb.le hhi 3
    linarith only [hh]
  have h1 : B ≤ 10*U^3 := by
    have hu3 := pow_le_pow_right₀ hu (show 1 ≤ 3 by decide)
    rw [pow_one] at hu3
    linarith only [hhi,hu3]
  have h5 : W^2 ≤ B^2*U^3 := by
    have hh := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hp.le hlo 2) (pow_nonneg hp.le 3)
    linarith only [hw,hh]
  have hN := mul_nonneg hn hb2.le
  have hm1 := mul_le_mul_of_nonneg_left hm (pow_nonneg hb.le 3)
  have hm2 := mul_le_mul_of_nonneg_left hm hb.le
  have ha := mul_le_mul_of_nonneg_left h3 hN
  have hc := mul_le_mul_of_nonneg_left h1 hN
  have hd := mul_le_mul_of_nonneg_left h5 hn
  apply le_of_mul_le_mul_left _ hb2
  linarith only [he, hm1, hm2, ha, hc, hd]

theorem next_radius {W' : α}
    (hn : 0 ≤ N) (hu : 1 ≤ U) (hw : W^2 ≤ U^5)
    (hlo : U ≤ B) (hhi : B ≤ 10*U) (hm : 3*M ≤ 4*N*B^2)
    (he : B^2*L ≤ B^2*(B*M)+2*(N*W^2+B*M))
    (hr : 40^2*U^3 ≤ W'^2) :
    L ≤ N*W'^2 := by
  have h := radius_bound hn hu hw hlo hhi hm he
  have hp := mul_nonneg hn (pow_nonneg (zero_le_one.trans hu) 3)
  linarith only [h, hp, mul_le_mul_of_nonneg_left hr hn]

end Radius


/-! ## The initial box and the terminal test -/

section Ends

theorem interval_value (R : Type*) [CommRing R] {a b : α} (hab : a ≤ b) (x : α) :
    (if a ≤ x ∧ x < b then (1:R) else 0) = H R (x-a) - H R (x-b) := by
  by_cases h : x < b
  · simp [H, sub_nonneg, h, h.not_ge]
  · have hb := le_of_not_gt h
    simp [H, sub_nonneg, h, hb, hab.trans hb]

theorem interval_product [DecidableEq ι] (R : Type*) [CommRing R] (S : Finset ι)
    (a b X : ι → α) (hab : ∀ i ∈ S, a i ≤ b i) :
    (∏ i ∈ S, if a i ≤ X i ∧ X i < b i then (1:R) else 0) =
      ∑ J ∈ S.powerset, (-1:R)^J.card *
        ∏ i ∈ S, H R (select S J (fun i => X i-a i) (fun i => X i-b i) i) := by
  rw [← expand_difference (F := fun _ => H R) (Subset.refl S)]
  rw [differenceTerm, show S \ S = ∅ by simp, prod_empty, mul_one]
  exact prod_congr rfl fun i hi => interval_value R (hab i hi) (X i)

/-- After splitting the interval indicator the common input ball
remains in force. Individual coordinate bounds on X are unnecessary. -/
theorem initial_radius {S : Finset ι} {X e : ι → α}
    (hx : (∑ i ∈ S, (X i)^2) ≤ (S.card:α)*B^2) (he : ∀ i ∈ S, |e i| ≤ B) :
    (∑ i ∈ S, (X i-e i)^2) ≤ (S.card:α)*(2*B)^2 := by
  have h := coarse_bound (B := 1) (V := fun i => X i-e i)
    (fun i _ => by ring) hx (box_energy he)
  rw [one_pow, one_mul] at h
  linarith only [h]

/-- A shell representation determines the coarse integer vector uniquely.
There is no restriction on the rank and no finiteness assumption here. -/
theorem congruence_lift {A B : ℤ} (hB : B ≠ 0) (X r s : ι → ℤ) :
    (∀ i, r i + A*s i ≡ X i [ZMOD B]) ↔
      ∃! V : ι → ℤ, ∀ i, r i = X i - B*V i - A*s i := by
  simp only [Int.modEq_iff_dvd, dvd_def]
  constructor
  · intro h
    choose V hV using h
    refine ⟨V, fun i => ?_, fun W hW => ?_⟩
    · linarith only [hV i]
    · funext i
      apply mul_left_cancel₀ hB
      linarith only [hW i, hV i]
  · rintro ⟨V,hV,_⟩ i
    exact ⟨V i, by linarith only [hV i]⟩

theorem equality_test (S : Finset ι) (X Y : ι → α) :
    (∑ i ∈ S, (X i-Y i)^2) ≤ 0 ↔ ∀ i ∈ S, X i = Y i := by
  constructor
  · intro h i hi
    have hn := (single_le_sum (f := fun j => (X j-Y j)^2)
      (fun _ _ => sq_nonneg _) hi).trans h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _)))
  · intro h
    exact le_of_eq (sum_eq_zero (fun i hi => by simp [h i hi]))

variable [Fintype ι] [DecidableEq ι]

def terminalPoints (ι : Type*) [Fintype ι] [DecidableEq ι] (D : ℤ) : Finset (ι → ℤ) :=
  (Fintype.piFinset (fun _ : ι => Icc 0 D)).filter (fun Y => (∑ i, (Y i)^2) ≤ D)

theorem mem_terminal {D : ℤ} {Y : ι → ℤ} :
    Y ∈ terminalPoints ι D ↔ (∀ i, 0 ≤ Y i) ∧ (∑ i, (Y i)^2) ≤ D := by
  simp only [terminalPoints, mem_filter, Fintype.mem_piFinset, mem_Icc]
  constructor
  · exact fun h => ⟨fun i => (h.1 i).1, h.2⟩
  rintro ⟨h,he⟩
  refine ⟨fun i => ⟨h i, ?_⟩,he⟩
  have hi := (single_le_sum (f := fun j => (Y j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans he
  by_cases hz : Y i = 0
  · simpa only [hz, sq, zero_mul] using hi
  · have h1 : 1 ≤ Y i := by have := h i; omega
    nlinarith only [h1,hi]

/-- The last half-line product can be replaced by one square-sum
equality for each point of the nonnegative integer ball. -/
theorem terminal_value (R : Type*) [CommRing R] {D : ℤ} {X : ι → ℤ}
    (hx : (∑ i, (X i)^2) ≤ D) :
    (∏ i, H R (X i)) =
      ∑ Y ∈ terminalPoints ι D, if (∑ i, (X i-Y i)^2) ≤ 0 then (1:R) else 0 := by
  classical
  have h (Y : ι → ℤ) : (∑ i, (X i-Y i)^2) ≤ 0 ↔ X = Y := by
    rw [equality_test]
    simp [funext_iff]
  simp only [half_line_value, mem_univ, forall_const, h]
  rw [sum_ite_eq]
  simp only [mem_terminal, and_iff_left hx]

end Ends


/-- Direct one-layer radius estimate for every child selected by the
joint test, including branches where the signed terms later cancel. -/
theorem branch_radius [DecidableEq ι] {S I : Finset ι} (J : Finset ι)
    {A M U W W' : α} {X V Δ r s : ι → α}
    (hB : B = A^2+1) (hI : I ⊆ S)
    (hd : ∀ i ∈ S, Δ i = r i+A*s i)
    (hm : (∑ i ∈ S, ((r i)^2+(s i)^2)) ≤ M)
    (hx : ∀ i ∈ S, X i = B*V i+Δ i)
    (hw : (∑ i ∈ S, (X i)^2) ≤ (S.card:α)*W^2)
    (hi : (∑ i ∈ I, (X i)^2) ≤ B*M)
    (hu : 1 ≤ U) (hW : W^2 ≤ U^5) (hlo : U ≤ B) (hhi : B ≤ 10*U)
    (hM : 3*M ≤ 4*(S.card:α)*B^2) (hr : 40^2*U^3 ≤ W'^2) :
    (∑ i ∈ S, (select I J X V i)^2) ≤ (S.card:α)*W'^2 :=
  next_radius (Nat.cast_nonneg _) hu hW hlo hhi hM
    (child_bound hI J hx hw (delta_bound hB hd hm) hi) hr

end ECIdentity.ShortWindow

#print axioms ECIdentity.ShortWindow.ray_H
#print axioms ECIdentity.ShortWindow.ray_Hstrict
#print axioms ECIdentity.ShortWindow.crossing
#print axioms ECIdentity.ShortWindow.crossing_window
#print axioms ECIdentity.ShortWindow.one_step
#print axioms ECIdentity.ShortWindow.half_line
#print axioms ECIdentity.ShortWindow.difference_energy
#print axioms ECIdentity.ShortWindow.joint_window
#print axioms ECIdentity.ShortWindow.insert_window
#print axioms ECIdentity.ShortWindow.product_windows
#print axioms ECIdentity.ShortWindow.selected_product
#print axioms ECIdentity.ShortWindow.expand_difference
#print axioms ECIdentity.ShortWindow.short_window
#print axioms ECIdentity.ShortWindow.half_line_product
#print axioms ECIdentity.ShortWindow.weighted_short_window
#print axioms ECIdentity.ShortWindow.branch_count
#print axioms ECIdentity.ShortWindow.rotation_identity
#print axioms ECIdentity.ShortWindow.rotation_bound
#print axioms ECIdentity.ShortWindow.delta_bound
#print axioms ECIdentity.ShortWindow.coarse_identity
#print axioms ECIdentity.ShortWindow.coarse_bound
#print axioms ECIdentity.ShortWindow.recursion_bound
#print axioms ECIdentity.ShortWindow.box_energy
#print axioms ECIdentity.ShortWindow.selected_energy
#print axioms ECIdentity.ShortWindow.child_bound
#print axioms ECIdentity.ShortWindow.half_line_value
#print axioms ECIdentity.ShortWindow.recursive_window
#print axioms ECIdentity.ShortWindow.scale_range
#print axioms ECIdentity.ShortWindow.radius_bound
#print axioms ECIdentity.ShortWindow.next_radius
#print axioms ECIdentity.ShortWindow.interval_value
#print axioms ECIdentity.ShortWindow.interval_product
#print axioms ECIdentity.ShortWindow.initial_radius
#print axioms ECIdentity.ShortWindow.congruence_lift
#print axioms ECIdentity.ShortWindow.equality_test
#print axioms ECIdentity.ShortWindow.mem_terminal
#print axioms ECIdentity.ShortWindow.terminal_value
#print axioms ECIdentity.ShortWindow.branch_radius
