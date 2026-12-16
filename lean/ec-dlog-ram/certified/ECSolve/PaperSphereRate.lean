import ECSolve.PaperSphereReader
import ECSolve.PaperFineRate

namespace ECSolve.FineDigits.Sphere
open PaperRate PaperRate.LiftedSearch Primary TraceCRT.BinaryPT Normalize Normalize.Driver

theorem radius_low : Low (fun p n => radius (Admissible.base p n) (places n)) :=
  Low.width_low.mul ((Low.pow (f := fun p n => Admissible.base p n / 2)
    ⟨7,fun p _ hn => (Nat.div_le_self _ _).trans (radix_bound p hn)⟩ 2))

theorem alphabet_low : Low (fun p n => alphabet (Admissible.base p n) (places n)) :=
  ((Low.const 2).mul radius_low).add (Low.const 1)

theorem repetitions : ∃ k, ∀ D : CurveInput,
    radius (radix D) (width D)+1 ≤ overhead k (bitSpan D.q) := by
  obtain ⟨k,hk⟩ := radius_low.add (Low.const 1)
  exact ⟨k,fun D => hk (selector D.presentation.p) _ (bitSpan_gt_one _)⟩

theorem uniform_order : ∃ k, ∀ p n, 1 < n →
    order (Admissible.grouped p n) (PaperRate.dimension n)
      (alphabet (Admissible.base p n) (places n)) (places n)
      ≤ overhead k n * radixY (PaperRate.dimension n) n ^ 2 := by
  obtain ⟨k,hk⟩ := ((Low.net_of_low alphabet_low).add (Low.const 1)).mul
    ((Low.const 5).mul Low.dim_low)
  refine ⟨k+5*2,fun p n hn => ?_⟩
  have hy := ((radix_rate tuning).pos n hn).trans_le (Admissible.grouped_bounds p n).1
  apply (order_bound hy _ _ _).trans
  apply (Nat.mul_le_mul (hk p n hn) (Nat.pow_le_pow_left (Admissible.grouped_bounds p n).2 2)).trans
  rw [mul_pow,← mul_assoc,overhead,overhead,overhead,pow_add,pow_mul _ 5]

theorem order_le : ∃ k, ∀ D : CurveInput,
    let n := bitSpan D.q
    order (input D).B (input D).d (alphabet (radix D) (width D)) (width D)
      ≤ overhead k n * radixY (PaperRate.dimension n) n ^ 2 := by
  obtain ⟨k,hk⟩ := uniform_order
  exact ⟨k,fun D => hk (selector D.presentation.p) _ (bitSpan_gt_one _)⟩

def PerSphere (D : CurveInput) (f : Eval D) (L : ℕ) :=
  ∀ C u lo hi J, lo ≤ 1 → hi ≤ oddModulus D+1 → J ≤ radius (radix D) (width D) →
    (f C (Columns.prepare C (radix D) (width_pos D) u) lo hi J).2.work ≤ L

theorem reader_cost {D : CurveInput} {f : Eval D} {L : ℕ} (h : PerSphere D f L)
    (C : Chart.Input (oddInput D).K) (q : Request) (hq : Within (oddModulus D) q) :
    (reader D f C q).2.work ≤ 1 + (radius (radix D) (width D)+1)*(3+L) := by
  have aux (u : Fin 2 → ℤ) (lo hi : ℕ) (hl : lo ≤ 1) (hh : hi ≤ oddModulus D+1) :
      (read D f C u lo hi).2.work ≤ 1 + (radius (radix D) (width D)+1)*(3+L) := by
    rw [read,scanAll_work]
    apply Nat.add_le_add_left
    refine (Finset.sum_le_sum (fun j hj =>
      Nat.add_le_add_left (h C u lo hi j hl hh (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) 3)).trans ?_
    simp
  cases q with
  | base n => exact aux 0 1 n le_rfl hq
  | mark n => exact aux Chart.Input.second 0 n (by decide) (Nat.le_succ_of_le hq)

theorem adaptive_cost {D : CurveInput} {f : Eval D} {L : ℕ} (ok : room D → Valid D f)
    (h : PerSphere D f L) :
    let z := LiftedSearch.run D (reader D f)
    (z.2.map Batch.work).sum ≤ overhead 4 (bitSpan D.q) *
      (1+(radius (radix D) (width D)+1)*(3+L)) := by
  intro z
  obtain ⟨_,hl,hz⟩ := solver D f ok
  let t := 1+(radius (radix D) (width D)+1)*(3+L)
  have hmem (b : Batch) (hb : b ∈ z.2) : b.work ≤ t := by
    obtain ⟨C,q,hq,rfl⟩ := hz b hb
    exact reader_cost h C q hq
  refine le_trans (b := z.2.length*t) ?_ (Nat.mul_le_mul_right _ hl)
  generalize z.2 = bs at hmem ⊢
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun x hx => hmem x (by simp [hx]))) (hmem b (by simp))

open scoped Real

theorem adaptive_rate (k r : ℕ) :
    ∃ t : ℕ → ℕ, Specification.rate t (√12) ∧
      ∀ (D : CurveInput) (f : Eval D), (room D → Valid D f) →
        PerSphere D f (PaperRate.budget dimension k r (bitSpan D.q)) →
        ((LiftedSearch.run D (reader D f)).2.map Batch.work).sum ≤ t D.q := by
  obtain ⟨j,hj⟩ := repetitions
  refine ⟨fun q => PaperRate.budget dimension (4+(3+(j+k))) r (bitSpan q),
    clock_rate _ _,fun D f ok hs => (adaptive_cost ok hs).trans ?_⟩
  let n := bitSpan D.q
  have hn : 1 < n := bitSpan_gt_one _
  have hp : 1 ≤ PaperRate.budget dimension k r n := (budget_rate tuning k r).pos n hn
  have hj' : 1 ≤ overhead j n := (overhead_rate j).pos n hn
  have hd : 5 ≤ overhead 3 n := by
    unfold overhead
    rw [← pow_mul]
    exact (by decide : 5 ≤ 2^3).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (small_pos hn)))
  have hb (a b : ℕ) : PaperRate.budget dimension (a+b) r n =
      overhead a n * PaperRate.budget dimension b r n := by
    unfold PaperRate.budget overhead
    rw [pow_add,mul_assoc]
  change _ ≤ PaperRate.budget dimension (4+(3+(j+k))) r n
  rw [hb,hb 3,hb j]
  apply Nat.mul_le_mul_left
  refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hj D)) 1).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right _ hd)
  change 1 + overhead j n * (3 + PaperRate.budget dimension k r n) ≤ _
  nlinarith [Nat.mul_le_mul_left (overhead j n) hp]

end ECSolve.FineDigits.Sphere
