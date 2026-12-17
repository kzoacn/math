import ECSolve.PaperGramRun

/-! Terminal rule for the quadratic recursion. Coordinatewise rounding
suffices once the real form dominates a suitable Euclidean multiple. -/
noncomputable section
namespace ECSolve.Gaussian.Gram
open BinaryEC.Duplication Finset
open scoped Real
variable {d : ℕ}
local notation "Pt" => BinaryEC.Duplication.Lattice d

def identityForm (d : ℕ) : Period d := fun i j => if i = j then Complex.I else 0

theorem identity_sq (x : Vec d) : sqdist (identityForm d) x = euclidean x := by
  simp [identityForm,sqdist,euclidean,ite_mul,apply_ite Complex.im,sq]

theorem identity_pos (d : ℕ) : PositiveImag (identityForm d) := by
  intro x hx
  rw [identity_sq]
  exact euclidean_positive x hx

theorem identity_sep (d : ℕ) : Separated (identityForm d) := by
  intro x hx
  rw [identity_sq]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  have h : 1 ≤ x i ^ 2 := by have := sq_pos_of_ne_zero hi; omega
  have h' : (1:ℝ) ≤ (embed x i)^2 := by unfold embed; exact_mod_cast h
  exact le_trans (by linarith : (1:ℝ)/2 ≤ (embed x i)^2)
    (single_le_sum (f := fun j => (embed x j)^2) (fun _ _ => sq_nonneg _) (mem_univ _))

def Near (a : Vec d) (p : Pt) := ∀ i, |(p i:ℝ) - a i| ≤ 1/2

theorem rounded_dist {a : Vec d} {p : Pt} (hp : Near a p) (y : Pt) :
    euclidean (embed y) ≤ 4 * euclidean (embed (y+p) - a) := by
  unfold euclidean
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := hp i
  simp only [embed,Pi.add_apply,Pi.sub_apply,Int.cast_add]
  have he : |(y i:ℝ)| ≤ 2 * |(y i:ℝ) + p i - a i| := by
    by_cases hy : y i = 0
    · simp [hy]
    have hn : (1:ℝ) ≤ |(y i:ℝ)| := by exact_mod_cast (show 1 ≤ |y i| by have := abs_pos.mpr hy; omega)
    have ht := abs_sub ((y i:ℝ) + p i - a i) ((p i:ℝ)-a i)
    rw [show (y i:ℝ) + p i - a i - (p i - a i) = y i by ring] at ht
    linarith
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [mul_pow,sq_abs,sq_abs] at hh
  norm_num at hh
  exact hh

def tailPower (d m : ℕ) := A₀ d + (m+1)

def Large (τ : Period d) (m : ℕ) :=
  ∀ x, (tailPower d m:ℝ) * (4 * euclidean x) ≤ sqdist τ x

theorem tail_error {τ : Period d} (ht : PositiveImag τ) {m : ℕ} (hl : Large τ m)
    {a : Vec d} {p : Pt} (hp : Near a p) (Q : Vec d → ℝ) :
    ‖series τ a Q - atom τ a Q p‖ ≤ 1/(2:ℝ)^(m+1) := by
  let R := tailPower d m
  let U := scale ((R:ℝ):ℂ) (identityForm d)
  have hr : 1 ≤ R := by unfold R tailPower; omega
  have hu : PositiveImag U := (identity_pos d).scaled (by exact_mod_cast hr)
  let f := fun y : Pt => atom τ a Q (y+p)
  have hf : Summable (fun y => ‖f y‖) :=
    (Equiv.addRight p).summable_iff.mpr (atom_abs ht a Q)
  have he : series τ a Q = ∑' y, f y := ((Equiv.addRight p).tsum_eq _).symm
  have hw (y : Pt) : ‖f y‖ ≤ wt U y := by
    unfold f
    rw [atom,norm_mul,wave_norm,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_norm,wt,base_norm,base_norm]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr Real.pi_pos.le)
    rw [sqdist_scale,identity_sq]
    exact (mul_le_mul_of_nonneg_left (rounded_dist hp y) (Nat.cast_nonneg _)).trans (hl _)
  have htail : mass U - 1 ≤ 1/(2:ℝ)^(m+1) := by
    have h := (scaled_tail (identity_pos d) (identity_sep d) hr).trans
      (half_mass_bound (identity_pos d) (identity_sep d))
    change 2^R * (mass U - 1) ≤ (2:ℝ)^A₀ d at h
    rw [show R = A₀ d + (m+1) from rfl,pow_add,mul_assoc] at h
    have h' := (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2^A₀ d)).mp
      (h.trans_eq (mul_one _).symm)
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact h'
  rw [he,hf.of_norm.tsum_eq_add_tsum_ite 0,show f 0 = atom τ a Q p by simp [f],
    add_sub_cancel_left]
  have hs : Summable (fun y => if y = 0 then (0:ℝ) else ‖f y‖) := by
    apply hf.of_nonneg_of_le <;> intro y <;> split <;> simp
  have hs' : Summable (fun y => if y = 0 then (0:ℝ) else wt U y) := by
    apply hu.summable_wt.of_nonneg_of_le <;> intro y <;> split <;> simp [wt_nonneg]
  have hm := hu.summable_wt.tsum_eq_add_tsum_ite 0
  rw [wt_zero] at hm
  change (∑' y, wt U y) - 1 ≤ _ at htail
  rw [hm,add_sub_cancel_left] at htail
  refine (norm_tsum_le_tsum_norm (by simpa [apply_ite norm] using hs)).trans ?_
  simp only [apply_ite norm,norm_zero]
  exact (hs.tsum_le_tsum (fun y => by split <;> simp [hw]) hs').trans htail

def fuel (d h m : ℕ) := 4 * (d+h+m+8)

theorem depth_power (d h m : ℕ) :
    2^h * (tailPower d (m + fuel d h m * (d+6)) * 4) ≤ 4^(fuel d h m) := by
  let N := d+h+m+8
  have hn : N ≤ 2^N := Nat.lt_two_pow_self.le
  have hb : tailPower d (m+fuel d h m * (d+6)) * 4 ≤ 2^6 * N^2 := by
    unfold tailPower A₀ fuel N
    nlinarith
  refine (Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left hn 2)))).trans ?_
  rw [← pow_mul,← pow_add,← pow_add,show 4 = 2^2 from rfl,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold N fuel
  omega

theorem large_at_depth {T : Period d} {h : ℕ} (m : ℕ)
    (hl : ∀ x, euclidean x ≤ 2^h * sqdist T x) :
    Large (scale (4^fuel d h m) T) (m + fuel d h m * (d+6)) := by
  intro x
  let n := fuel d h m
  let R := tailPower d (m + n * (d+6))
  have he : 0 ≤ sqdist T x := by
    have h0 : 0 ≤ euclidean x := sum_nonneg (fun _ _ => sq_nonneg _)
    exact nonneg_of_mul_nonneg_right (h0.trans (hl x)) (by positivity)
  have hh : (2:ℝ)^h * ((R:ℝ) * 4) ≤ 4^n := by exact_mod_cast depth_power d h m
  rw [show (4:ℂ)^fuel d h m = ((4^n:ℝ):ℂ) by push_cast; rfl,sqdist_scale]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hl x)
    (by norm_num : (0:ℝ) ≤ 4)) (Nat.cast_nonneg R)).trans
      (by convert mul_le_mul_of_nonneg_right hh he using 1; ring)

end ECSolve.Gaussian.Gram
