import ECSolve.PaperSphereRate
import ECSolve.PaperUniformizerLiftParams
import ECSolve.PaperQuotientSplitSolveSet

namespace ECSolve.FineDigits.Sphere
open ECIdentity Digits Primary TraceCRT.BinaryPT PaperRate PaperRate.LiftedSearch
open Signed.Compress Newton.Formula ShortBox.Teich Filter Finset

def baseA (p n : ℕ) := Admissible.choose p (Admissible.start n) + 1

theorem baseA_bounds (p n : ℕ) :
    Admissible.base p n ≤ baseA p n ^ 2 + 1 ∧
    baseA p n ^ 2 + 1 ≤ 4 * Admissible.base p n := by
  unfold baseA Admissible.base
  generalize Admissible.choose p (Admissible.start n) = x
  split <;> constructor <;> nlinarith [Nat.zero_le x]

variable (D : CurveInput)

def A := baseA (selector D.presentation.p) (bitSpan D.q)
def depth := ceilQuot (ceilSqrt (bitSpan D.q)) (input D).d
def size := alphabet (radix D) (width D)
def truncation := 2 * order (input D).B (input D).d (size D) (width D)
def top := 2 * ((Degree.netBudget (size D) (width D) + 1) * (5*(input D).d))

theorem size_gt : 2 < size D := (radix_gt_two D).trans_le (large (width_pos D))

theorem depth_bound : (input D).d * depth D ≤ 5 * ceilSqrt (bitSpan D.q) := by
  rw [mul_comm]
  exact places_bound (bitSpan_gt_one _)

theorem spans : (input D).B ≤ (A D ^ 2 + 1)^depth D :=
  Nat.pow_le_pow_left (baseA_bounds _ _).1 _

theorem top_bound : truncation D ≤ top D * ((A D ^ 2+1)^depth D)^2 := by
  unfold truncation top
  rw [mul_assoc 2]
  exact Nat.mul_le_mul_left 2 ((order_bound (input D).hb.pos _ _ _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (spans D) 2)))

theorem span_upper :
    let n := bitSpan D.q
    (A D ^ 2+1)^depth D ≤ overhead 7 n * radixY (PaperRate.dimension n) n := by
  intro n
  refine (Nat.pow_le_pow_left (baseA_bounds (selector D.presentation.p) n).2 (depth D)).trans ?_
  rw [mul_pow]
  have h : 4^depth D ≤ overhead 2 n := by
    unfold overhead
    rw [← pow_mul,mul_comm, pow_mul]
    exact Nat.pow_le_pow_right (by decide) (ceilQuot_le _ _)
  refine (Nat.mul_le_mul h (Admissible.grouped_bounds (selector D.presentation.p) n).2).trans_eq ?_
  unfold overhead
  rw [← mul_assoc,← pow_add]

def degreeAt (m : ℕ) :=
  heightLimit (size D) (truncation D) (width D) (A D) m (depth D) (top D)

def degree := (range (7*(input D).d+1)).sup (degreeAt D)

theorem enough (w : Word (input D).B (input D).d) :
    Enough w (size D) (width D) (A D) (truncation D) (top D) (depth D) (degree D) := by
  intro j r
  have hk := (Edge.counts j.isLt).2.1
  have ho := (Edge.counts j.isLt).1
  have hm := Setup.dim_le (Edge.ordinaryCount w j.val) r
  exact le_sup (f := degreeAt D) (mem_range.mpr (show
    Setup.dim (Edge.ordinaryCount w j.val) r < 7*(input D).d+1 by omega))

def Y (n : ℕ) := radixY (PaperRate.dimension n) n

theorem limits : ∃ k, ∀ D : CurveInput,
    let n := bitSpan D.q
    let H := overhead k n
    size D ≤ H ∧ width D ≤ H ∧ A D ≤ H ∧ 7*(input D).d ≤ H ∧ depth D ≤ H ∧
    top D ≤ H ∧ truncation D ≤ H * Y n ^ 2 ∧ (A D ^ 2+1)^depth D ≤ H * Y n := by
  have hu : Low Admissible.base := ⟨7,fun p _ hn => radix_bound p hn⟩
  have ha : Low baseA := ((Low.const 4).mul hu).mono fun p n _ =>
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      ((Nat.le_succ _).trans (baseA_bounds p n).2)
  have hg : Low (fun _ n => ceilQuot (ceilSqrt n) (PaperRate.dimension n)) :=
    ⟨1,fun _ n _ => by rw [overhead,pow_one]; exact (ceilQuot_le _ _).trans Nat.lt_two_pow_self.le⟩
  have ht := (Low.const 2).mul (((Low.net_of_low alphabet_low).add (Low.const 1)).mul
    ((Low.const 5).mul Low.dim_low))
  obtain ⟨c,hc⟩ := order_le
  have hc' : Low (fun _ n => 2*overhead c n) :=
    (Low.const 2).mul (g := fun _ n => overhead c n) ⟨c,fun _ _ _ => le_rfl⟩
  have h7 : Low (fun _ n => overhead 7 n) := ⟨7,fun _ _ _ => le_rfl⟩
  obtain ⟨k,hk⟩ := ((((((alphabet_low.add Low.width_low).add ha).add
    ((Low.const 7).mul Low.dim_low)).add hg).add ht).add hc').add h7
  refine ⟨k,fun D => ?_⟩
  intro n H
  have h : size D + width D + A D + 7*(input D).d + depth D + top D +
      2*overhead c n + overhead 7 n ≤ H :=
    hk (selector D.presentation.p) n (bitSpan_gt_one _)
  dsimp only [H,n] at h ⊢
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
  · refine (Nat.mul_le_mul_left 2 (hc D)).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (show 2*overhead c (bitSpan D.q) ≤ overhead k (bitSpan D.q) by omega)
  · exact (span_upper D).trans (Nat.mul_le_mul_right _ (show overhead 7 (bitSpan D.q) ≤ overhead k (bitSpan D.q) by omega))

theorem degree_bound : ∃ k, ∀ D : CurveInput,
    degree D ≤ overhead k (bitSpan D.q) * Y (bitSpan D.q)^2 := by
  obtain ⟨k,hk⟩ := limits
  obtain ⟨j,hj⟩ := heightLimit_uniform k
  refine ⟨j,fun D => Finset.sup_le fun m hm => ?_⟩
  obtain ⟨hs,hw,ha,hm',hg,ht,hM,hY⟩ := hk D
  exact hj (bitSpan_gt_one _) hs hw ha ((Nat.le_of_lt_succ (mem_range.mp hm)).trans hm') hg ht hM hY

def fits := degree D + 1 < (oddInput D).q

instance : Decidable (fits D) := by unfold fits; infer_instance

theorem fits_eventually : ∀ᶠ q in atTop, ∀ D : CurveInput, D.q = q → fits D := by
  obtain ⟨k,hk⟩ := limits
  filter_upwards [RAM.eta_room k] with q hq
  intro D he
  subst q
  obtain ⟨hs,hw,ha,hm,hg,ht,hM,hY⟩ := hk D
  have h (m : ℕ) (h : m ≤ 7*(input D).d) : degreeAt D m+1 < (oddInput D).q :=
    hq (oddInput D).presentation (oddInput_q D) (bitSpan_gt_one _) hs hw ha
      (h.trans hm) hg ht hM hY
  obtain ⟨m,hmem,eq⟩ := Finset.exists_mem_eq_sup (range (7*(input D).d+1))
    (nonempty_range_iff.mpr (by omega)) (degreeAt D)
  unfold fits degree
  rw [eq]
  exact h m (Nat.le_of_lt_succ (mem_range.mp hmem))

end ECSolve.FineDigits.Sphere
