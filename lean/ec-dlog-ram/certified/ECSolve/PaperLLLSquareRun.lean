import ECSolve.PaperLLLSquare

/-! Rational Gaussian with explicit linear and constant terms. -/
namespace ECSolve.Gaussian.Gram.RatForm.PolyInput
open BinaryEC.Duplication Integral LLL FineDigits PaperRate TraceCRT.BinaryPT
variable {d H : ℕ} (X : PolyInput d)

def prefPrec (t : ℕ) := t+2+massBits X.A

def evaluate (t : ℕ) :=
  let s := realDecay (X.prefPrec t) X.minimum
  let z := solve X.centered (t+2)
  (s*z.1,s*z.2)

theorem evaluate_eq (t : ℕ) :
    toC (X.evaluate t) =
      (realDecay (X.prefPrec t) X.minimum:ℂ) * toC (solve X.centered (t+2)) := by
  apply Complex.ext <;> simp [evaluate,toC]

theorem evaluate_error (t : ℕ) (ht : PositiveImag (period X.A))
    (hs : ∀ i j, X.C i j = X.C j i) (hg : ∀ x, 0 ≤ X.G x) :
    ‖toC (X.evaluate t) - X.value‖ ≤ 1/(2:ℝ)^t := by
  have hn := X.minimum_nonneg ht hg
  let r := realDecay (X.prefPrec t) X.minimum
  have hr : ‖(r:ℂ) - decay X.minimum‖ ≤ 1/(2:ℝ)^X.prefPrec t := by
    rw [norm_sub_rev]
    exact decay_error _ _ hn
  have hu : ‖(r:ℂ)‖ ≤ 2 := by
    have hm : ‖decay X.minimum‖ ≤ 1 := by
      rw [decay_norm,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) (by exact_mod_cast hn)
    have he : 1/(2:ℝ)^X.prefPrec t ≤ 1 := by
      rw [div_le_iff₀ (by positivity),one_mul]
      exact one_le_pow₀ (by norm_num)
    linarith [norm_sub_norm_le (r:ℂ) (decay X.minimum)]
  rw [evaluate_eq,value_eq X ht]
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((r:ℂ)*X.centered.view.value) _).trans
  rw [← mul_sub,← sub_mul,norm_mul,norm_mul]
  apply (add_le_add (mul_le_mul hu (LLL.solve_error X.centered (t+2) ht hs)
    (norm_nonneg _) (by norm_num)) (mul_le_mul hr (X.value_norm ht)
    (norm_nonneg _) (by positivity))).trans
  rw [prefPrec,pow_add _ (t+2),pow_add _ t]
  field_simp
  norm_num

structure Source (H : ℕ) : Prop where
  form : ∀ i j, RatBound (X.A i j) H
  linear : ∀ i, RatBound (X.b i) H
  phase : ∀ i j, RatBound (X.C i j) H
  frequency : ∀ i, RatBound (X.w i) H

def centerBits (d H : ℕ) := H + (dualSize d H + dualSize d H + (H+1) + 1)*d

theorem source_centered (h : X.Source H) : LLL.Source X.centered (centerBits d H) := by
  have hh : H ≤ centerBits d H := Nat.le_add_right _ _
  refine ⟨fun i j => (h.form i j).mono hh,fun i j => (h.phase i j).mono hh,
    fun i => ?_,fun i => (h.frequency i).mono hh⟩
  simp only [centered,Vector.getElem_ofFn]
  exact (rb_sum _ fun j => (dual_rb _ h.form i j).mul
    (rb_half (rb_neg (h.linear j)))).mono (Nat.le_add_left _ _)

def charge (t : ℕ) := solveCharge X.centered (t+2) + (50+d+X.prefPrec t)^6

def extraBudget (d H t : ℕ) :=
  (50+d+(t+2+(d+(d*(d+dualSize d H)+A₀ d))))^6

theorem extra_le (h : X.Source H) (t : ℕ) :
    (50+d+X.prefPrec t)^6 ≤ extraBudget d H t := by
  have := bound_le X.A h.form
  unfold extraBudget prefPrec massBits
  gcongr

theorem evaluate_low {h m : ℕ → ℕ → ℕ} (hh : Low h) (hm : Low m) (k : ℕ) :
    ∃ c, ∀ p n, 1 < n → ∀ {r : ℕ}, r ≤ k * ceilSqrt n → ∀ (Y : PolyInput r) (t : ℕ),
      PositiveImag (period Y.A) → (∀ i j, Y.C i j = Y.C j i) → (∀ x, 0 ≤ Y.G x) →
      Y.Source (h p n) → t ≤ m p n →
      ‖toC (Y.evaluate t) - Y.value‖ ≤ 1/(2:ℝ)^t ∧ Y.charge t ≤ overhead c n := by
  let R := fun (_ n : ℕ) => k*ceilSqrt n
  have hr (_ n : ℕ) (_ : 1 < n) : R 0 n ≤ k*ceilSqrt n := le_rfl
  have hd : Low R := (Low.exp (f := R) (k := k) hr).mono fun _ _ _ => Nat.lt_two_pow_self.le
  have hu := low_dual hd (k := k) hr hh
  have ha : Low (fun p n => centerBits (R p n) (h p n)) :=
    hh.add ((((hu.add hu).add (hh.add (Low.const 1))).add (Low.const 1)).mul hd)
  have he : Low (fun p n => extraBudget (R p n) (h p n) (m p n)) := by
    have hb := hd.add ((hd.mul (hd.add hu)).add ((Low.const 4).mul ((hd.add (Low.const 1)).pow 2)))
    exact (((Low.const 50).add hd).add ((hm.add (Low.const 2)).add hb)).pow 6
  obtain ⟨a,hc⟩ := solve_source_low ha (hm.add (Low.const 2)) k
  have ho : Low (fun _ n => overhead a n) := ⟨a,fun _ _ _ => le_rfl⟩
  obtain ⟨c,hz⟩ := ho.add he
  refine ⟨c,fun p n hn r hR Y t ht hs hg hY ht' =>
    ⟨Y.evaluate_error t ht hs hg,?_⟩⟩
  have hr' : r ≤ R p n := hR
  have hb : centerBits r (h p n) ≤ centerBits (R p n) (h p n) := by
    unfold centerBits dualSize
    gcongr
  have hs' := Y.source_centered hY
  have hc' : LLL.Source Y.centered (centerBits (R p n) (h p n)) :=
    ⟨fun i j => (hs'.form i j).mono hb,fun i j => (hs'.phase i j).mono hb,
      fun i => (hs'.center i).mono hb,fun i => (hs'.freq i).mono hb⟩
  apply le_trans _ (hz p n hn)
  apply Nat.add_le_add (hc p n hn hR Y.centered (t+2) ht hs hc' (by omega)).2
  apply (Y.extra_le hY t).trans
  unfold extraBudget dualSize A₀
  gcongr

end ECSolve.Gaussian.Gram.RatForm.PolyInput
