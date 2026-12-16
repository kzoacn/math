import ECSolve.PaperLLLSource

namespace ECSolve.Gaussian.Gram.RatForm.LLL
open FineDigits PaperRate Primary TraceCRT.BinaryPT BinaryEC.Duplication
variable {d H m K : ℕ → ℕ → ℕ} {k : ℕ}

theorem low_dual (hd : Low d) (hr : ∀ p n, 1 < n → d p n ≤ k*ceilSqrt n)
    (hh : Low H) : Low (fun p n => dualSize (d p n) (H p n)) := by
  have he : Low (fun p n => 32^d p n) := by
    refine (Low.exp (f := fun p n => 5*d p n) (k := 5*k) ?_).mono ?_
    · intro p n hn
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (hr p n hn)
    · intro p n _
      rw [pow_mul]
      exact le_rfl
  exact (he.mul (hd.add (Low.const 3))).mul (hh.add (Low.const 4))

theorem low_query (hd : Low d) (hr : ∀ p n, 1 < n → d p n ≤ k*ceilSqrt n)
    (hh : Low H) (hk : Low K) : Low (fun p n => queryHeight (d p n) (H p n) (K p n)) := by
  have hc := (hh.mul hd).mul hd
  have he := ((hh.add hc).add (hh.add hc)).add (Low.const 1)
  have hw := ((he.add (Low.const 5)).add (he.add (Low.const 2))).add (Low.const 1)
  have hv {f : ℕ → ℕ → ℕ} (hf : Low f) :=
    (hd.mul (hf.add (Low.const 1))).add (Low.const 1)
  have hb := hd.add (low_dual hd hr hh)
  have ht := ((Low.const 1).add hc).add
    (((((hh.add hh).add (Low.const 1)).add (hk.add (Low.const 5))).add (Low.const 1)).mul hd)
  exact ((hv (hv hw)).add hb).add (hd.add (ht.add (ht.mul hd)))

theorem low_src (hd : Low d) (hr : ∀ p n, 1 < n → d p n ≤ k*ceilSqrt n)
    (hh : Low H) (hm : Low m) : Low (fun p n => sourceBudget (d p n) (H p n) (m p n)) := by
  have hb := hd.add (low_dual hd hr hh)
  have hf := (Low.const 4).mul (((hd.add hb).add hm).add (Low.const 8))
  have hw := hf.add (((((Low.const 2).mul (hm.add (hf.mul (hd.add (Low.const 6))))).add
    ((Low.const 2).mul hd)).add (Low.const 10)).add (hb.mul hd))
  have hc := hh.add ((Low.const 2).mul hf)
  have hs := hc.add (hf.mul (((hc.add (Low.const 1)).mul hd).add (Low.const 4)))
  have hu := low_dual hd hr ((Low.const 1).add hs)
  have hp {f g : ℕ → ℕ → ℕ} (h : Low f) (l : Low g) :=
    (((((h.add l).add l).add (Low.const 1)).mul hd).add (Low.const 1)).mul hd
  have ht := ((hp ((Low.const 1).add hs) (Low.const 0)).add
    (hp (hu.add hu) ((Low.const 2).add hs))).add (Low.const 1)
  have ha := (hs.add hs).add (Low.const 1)
  have hg := (((Low.const 2).add (((hs.add ha).add (Low.const 1)).mul hd)).add
    (((ha.add (Low.const 0)).add (Low.const 1)).add (Low.const 1))).add (Low.const 1)
  have hr' (p n) (hn : 1 < n) : d p n+d p n ≤ (k+k)*ceilSqrt n := by
    rw [add_mul]
    exact Nat.add_le_add (hr p n hn) (hr p n hn)
  exact hw.add (low_query (hd.add hd) hr' ht hg)

theorem budget_mono {d d' H m m' : ℕ} (hd : d ≤ d') (hm : m ≤ m') :
    sourceBudget d H m ≤ sourceBudget d' H m' := by
  have hb : d + dualSize d H ≤ d' + dualSize d' H := by
    unfold dualSize
    gcongr
  have hf : fuel d (d + dualSize d H) m ≤ fuel d' (d' + dualSize d' H) m' := by
    unfold fuel
    gcongr
  unfold sourceBudget
  dsimp only
  apply Nat.add_le_add
  · unfold required
    dsimp only
    gcongr
  · generalize fuel d (d + dualSize d H) m = f at *
    generalize fuel d' (d' + dualSize d' H) m' = g at *
    have hs : stateHeight d H f ≤ stateHeight d' H g := by
      unfold stateHeight core
      gcongr
    unfold sourceHeight
    dsimp only
    generalize stateHeight d H f = s at *
    generalize stateHeight d' H g = t at *
    have ht : formHeight d s ≤ formHeight d' t := by
      unfold formHeight pullHeight dualSize
      dsimp only
      gcongr
    have hc : centerHeight d s ≤ centerHeight d' t := by
      unfold centerHeight
      gcongr
    generalize formHeight d s = u at *
    generalize formHeight d' t = v at *
    unfold queryHeight
    apply Nat.add_le_add
    · apply Nat.add_le_add
      · apply HKZ.qWidth_mono (Nat.add_le_add hd hd)
        unfold entryHeight
        gcongr
      · unfold dualSize
        gcongr
    · unfold targetHeight coeffHeight
      dsimp only
      gcongr

/-- The only size hypotheses concern the original rational coefficients,
rank and requested precision. No intermediate height hypothesis remains. -/
theorem solve_source_low (hH : Low H) (hm : Low m) (k : ℕ) :
    ∃ c, ∀ p n, 1 < n → ∀ {r : ℕ}, r ≤ k * ceilSqrt n → ∀ (X : Data r) (t : ℕ),
      PositiveImag X.view.τ → (∀ i j, X.C i j = X.C j i) →
      Source X (H p n) → t ≤ m p n →
      ‖toC (solve X t) - X.view.value‖ ≤ 1/(2:ℝ)^t ∧
      solveCharge X t ≤ overhead c n := by
  let R := fun (_ n : ℕ) => k*ceilSqrt n
  have hr (_ n : ℕ) (_ : 1 < n) : R 0 n ≤ k*ceilSqrt n := le_rfl
  have hd : Low R := (Low.exp (f := R) (k := k) hr).mono fun _ _ _ => Nat.lt_two_pow_self.le
  obtain ⟨c,hc⟩ := solve_low (low_src hd (k := k) hr hH hm) k
  refine ⟨c,fun p n hn r h X t ht hs hx hy => ⟨solve_error X t ht hs,?_⟩⟩
  obtain ⟨ha,hb⟩ := source_spec X ht hx t
  have he := budget_mono (H := H p n) h hy
  exact hc p n hn h X t ht hs (ha.trans he) (heights_mono X hb le_rfl he)

end ECSolve.Gaussian.Gram.RatForm.LLL
