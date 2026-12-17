import ECSolve.PaperSearch

/-! Admissible shell parameters for §5.1, uniform in the characteristic. -/
namespace ECSolve.PaperRate.Admissible
open Real Filter ECIdentity.Rate SizeRate TraceCRT.BinaryPT Primary

def start (n : ℕ) := 2 ^ ceilQuot (ceilQuot n (ceilSqrt n)) 2

def choose (p x : ℕ) :=
  if p = 2 then x + (3 - x%3)%3
  else if p ∣ x^2+1 then x+2 else x

def base (p n : ℕ) :=
  let a := choose p (start n)
  if p = 2 then a^2+a+1 else a^2+1

theorem shift {p x : ℕ} (hp : p.Prime) (hne : p ≠ 2) (h : p ∣ x^2+1) :
    ¬ p ∣ (x+2)^2+1 := by
  have ht : ¬ p ∣ 2 := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  intro he
  have hd : p ∣ 2^2*(x+1) := by
    apply (Nat.dvd_add_iff_right h).mpr
    convert he using 1
    ring
  have hx := (hp.dvd_mul.mp hd).resolve_left (fun h => ht (hp.dvd_of_dvd_pow h))
  apply ht
  apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hx (x+1))).mpr
  convert dvd_add h (dvd_mul_of_dvd_right hx 2) using 1
  ring

theorem bounds (p x : ℕ) : x ≤ choose p x ∧ choose p x ≤ x+2 := by
  unfold choose
  split_ifs <;> omega

theorem start_even {n : ℕ} (hn : 1 < n) : Even (start n) := by
  have h := Tuned.covers (n := n) (small_pos hn)
  apply even_two.pow_of_ne_zero
  intro he
  have hh := Tuned.covers (n := ceilQuot n (ceilSqrt n)) (by decide : 0 < 2)
  rw [he, zero_mul] at hh
  rw [Nat.eq_zero_of_le_zero hh, zero_mul] at h
  omega

theorem admissible {p n : ℕ} (hp : p.Prime) (hn : 1 < n) :
    Odd (base p n) ∧ (p = 2 → 3 ∣ choose p (start n)) ∧
    (p ≠ 2 → Even (choose p (start n))) ∧
    ¬ p ∣ (if p = 2 then 3 else 4) * base p n := by
  by_cases h : p = 2
  · subst p
    have ho : Odd (base 2 n) := by
      simp only [base, ite_true, Nat.odd_iff, sq]
      generalize choose 2 (start n) = a
      rw [Nat.add_mod (a*a+a), Nat.add_mod (a*a), Nat.mul_mod a a]
      rcases Nat.mod_two_eq_zero_or_one a with ha|ha <;> simp [ha]
    refine ⟨ho, ?_, by simp, ?_⟩
    · simp only [choose, ite_true]
      omega
    · simp only [ite_true, hp.dvd_mul]
      rw [Nat.odd_iff] at ho
      omega
  · have ev : Even (choose p (start n)) := by
      have hx := start_even hn
      simp only [choose, ite_eq_right h]
      split
      · exact hx.add (by decide : Even (2:ℕ))
      · exact hx
    refine ⟨?_, by simp [h], fun _ => ev, ?_⟩
    · simp only [base, ite_eq_right h]
      exact (ev.pow_of_ne_zero (by decide : 2 ≠ 0)).add_one
    · have hf : ¬ p ∣ 4 := fun hd => h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2^2 from hd)))
      simp only [base, ite_eq_right h, hp.dvd_mul, hf, false_or, choose]
      split
      · exact shift hp h (by assumption)
      · assumption

theorem base_bounds (p n : ℕ) :
    Tuned.base n (ceilSqrt n) ≤ base p n ∧
    base p n ≤ 32 * Tuned.base n (ceilSqrt n) := by
  let e := ceilQuot n (ceilSqrt n)
  have hl : 2^e ≤ start n ^ 2 := by
    unfold start
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Tuned.covers (by decide : 0 < 2))
  have hu : start n ^ 2 ≤ 2^e * 2 := by
    unfold start
    rw [← pow_mul, ← pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    change ceilQuot e 2 * 2 ≤ e+1
    unfold ceilQuot
    omega
  have ⟨ha,hb⟩ := bounds p (start n)
  have hc := Nat.pow_le_pow_left ha 2
  have hd := Nat.pow_le_pow_left hb 2
  have he : start n ≤ start n ^ 2 := Nat.le_self_pow (by decide) _
  change 2^e + 1 ≤ _ ∧ _ ≤ 32*(2^e+1)
  unfold base
  split <;> constructor <;> nlinarith

def grouped (p n : ℕ) := base p n ^ ceilQuot (ceilSqrt n) (dimension n)

theorem grouped_bounds (p n : ℕ) :
    radixY (dimension n) n ≤ grouped p n ∧
    grouped p n ≤ overhead 5 n * radixY (dimension n) n := by
  obtain ⟨hl,hu⟩ := base_bounds p n
  refine ⟨Nat.pow_le_pow_left hl _, (Nat.pow_le_pow_left hu _).trans ?_⟩
  rw [mul_pow]
  apply Nat.mul_le_mul_right
  unfold overhead
  rw [← pow_mul, mul_comm, pow_mul]
  exact Nat.pow_le_pow_right (by decide) (ceilQuot_le _ _)

def job (D : CurveInput) : Tuned.Job where
  D := D
  d := dimension (bitSpan D.q)
  B := grouped D.presentation.p (bitSpan D.q)
  hd := tuning.dim_pos (bitSpan_gt_one _)
  hb := (admissible D.presentation.prime.out (bitSpan_gt_one _)).1.pow
  cap := (PaperRate.job D).cap.trans_le
    (Nat.pow_le_pow_left (grouped_bounds D.presentation.p (bitSpan D.q)).1 _)

def solve (D : CurveInput) := Tuned.Job.run Tuned.improved (job D)

theorem correct (D : CurveInput) :
    Specification.correctPair D (solve D).1 (solve D).2 := by
  unfold solve
  rw [Tuned.improved_run_eq]
  exact Algorithm.pair_correct D

theorem inflate {G Y W y : ℕ} (hg : 1 ≤ G) (hy : y ≤ G*Y) :
    y^6 * W + y^12 ≤ G^12 * (Y^6 * W + Y^12) := by
  rw [mul_add, ← mul_assoc]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_right
    refine (Nat.pow_le_pow_left hy 6).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hg (by decide))
  · simpa only [mul_pow] using Nat.pow_le_pow_left hy 12

def accounted (k r : ℕ) (D : CurveInput) (z : Trace) :=
  let n := bitSpan D.q
  Charges z (overhead k n) (grouped D.presentation.p n) (windows r (dimension n) n)

theorem work_le_grouped {D : CurveInput} {k r p : ℕ} {z : Trace}
    (hz : Charges z (overhead k (bitSpan D.q)) (grouped p (bitSpan D.q))
      (windows r (dimension (bitSpan D.q)) (bitSpan D.q))) :
    z.work ≤ clock (k+15) r D.q := by
  let n := bitSpan D.q
  have hn : 1 < n := bitSpan_gt_one _
  obtain ⟨hl,hu⟩ := grouped_bounds p n
  have hy := ((radix_rate tuning).pos n hn).trans_le hl
  have hh := (overhead_rate k).pos n hn
  refine (hz.bound.trans (total_le hh hy)).trans ?_
  refine (Nat.mul_le_mul_left _ (inflate ((overhead_rate 5).pos n hn) hu)).trans_eq ?_
  change 3 * overhead k n ^ 4 * (overhead 5 n ^ 12 * _) =
    3 * (overhead (4*(k+15)) n * _)
  have eq : overhead k n ^ 4 * overhead 5 n ^ 12 = overhead (4*(k+15)) n := by
    unfold overhead
    rw [← pow_mul _ k 4, ← pow_mul _ 5 12, ← pow_add]
    congr 1
    ring
  rw [← eq]
  simp only [mul_assoc, n]

theorem work_le {D : CurveInput} {k r : ℕ} {z : Trace} (hz : accounted k r D z) :
    z.work ≤ clock (k+15) r D.q :=
  work_le_grouped (D := D) hz

theorem search_work {k r : ℕ} (trace : CurveInput → Trace)
    (h : ∀ D, accounted k r D (trace D)) :
    ∃ time : ℕ → ℕ, Specification.rate time (√12) ∧
      ∀ D, Specification.correctPair D (solve D).1 (solve D).2 ∧
        (trace D).work ≤ time D.q :=
  ⟨clock (k+15) r, rate _ _, fun D => ⟨correct D, work_le (h D)⟩⟩

theorem first {n p a : ℕ} (hn : 1 < n) (ha : start n ≤ a)
    (good : if p = 2 then 3 ∣ a else Even a ∧ ¬ p ∣ a^2+1) :
    choose p (start n) ≤ a := by
  have hx := start_even hn
  unfold choose
  split_ifs with h hd
  · rw [ite_eq_left h] at good
    omega
  · rw [ite_eq_right h] at good
    have ne : start n ≠ a := fun e => good.2 (e ▸ hd)
    have he := good.1
    rw [Nat.even_iff] at he hx
    omega
  · exact ha

theorem capacity {n : ℕ} (p : ℕ) (hn : 1 < n) :
    2^n < base p n ^ ceilSqrt n :=
  (Tuned.fits (small_pos hn)).trans_le (Nat.pow_le_pow_left (base_bounds p n).1 _)

end ECSolve.PaperRate.Admissible
