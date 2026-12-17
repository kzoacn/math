import Duplication

/-! Normalized Gaussian duplication with one phased input, Appendix A.1–A.3.
The zero-frequency mass and phased table share the same correction weights. -/
noncomputable section
namespace ECSolve.Gaussian
open BinaryEC.Duplication
variable {r : ℕ}

def combine (p x y : Bits r → ℂ) := ∑ i, p i * (x i * y i)

theorem duplicate {τ : Period r} (hτ : PositiveImag τ) (a w : Vec r)
    (b : BinaryEC.Duplication.Lattice r) (u v : Bits r → BinaryEC.Duplication.Lattice r) :
    T τ a 0 b * T τ a w b =
      combine (fun i => weight (-dupGap τ a a b b i (u i) (v i)))
        (fun i => T (scale 2 τ) (plusCenter a a i) w (u i))
        (fun i => T (scale 2 τ) (minusCenter a a i) w (v i)) := by
  simpa [combine,mul_assoc,mul_comm (T τ a w b)] using
    normalized_duplication hτ a a w 0 b b u v

def U (u : ℕ) := (2:ℝ)^u
def loss (r u : ℕ) := r+3*u+12
def factor (r u : ℕ) := (2:ℝ)^(r+8)*(U u+1)^2

theorem unit (u : ℕ) : 1 ≤ U u := one_le_pow₀ (by norm_num)

theorem stable {u : ℕ} {E : ℝ} {p x y p' x' y' : Bits r → ℂ}
    (hE : 0 ≤ E) (he : E ≤ 1)
    (h : ∀ i, ‖p i‖ ≤ 1 ∧ ‖x i‖ ≤ U u ∧ ‖y i‖ ≤ U u ∧
      ‖p' i-p i‖ ≤ E ∧ ‖x' i-x i‖ ≤ E ∧ ‖y' i-y i‖ ≤ E) :
    ‖combine p' x' y' - combine p x y‖ ≤ factor r u * E := by
  apply sum_table_error _ _ hE
  intro i
  obtain ⟨hp,hx,hy,hp',hx',hy'⟩ := h i
  have one : ‖(1:ℂ)‖ ≤ 1 := by simp
  have close : ‖(1:ℂ)-1‖ ≤ E := by simpa
  simpa only [one_mul] using five_factor_error hx hy hp one one hx' hy' hp' close close he

theorem root_error {M S R η D : ℝ} (hm : 1 ≤ M) (hs : 0 ≤ S)
    (he : |S-M^2| ≤ D) (hr : |R-Real.sqrt S| ≤ η) : |R-M| ≤ D+η := by
  have h : |Real.sqrt S - M| ≤ D := by
    apply le_trans _ he
    conv_rhs => rw [← Real.sq_sqrt hs, sq_sub_sq, abs_mul, mul_comm]
    exact le_mul_of_one_le_right (abs_nonneg _) ((by linarith [Real.sqrt_nonneg S] :
      1 ≤ Real.sqrt S + M).trans (le_abs_self _))
  exact (abs_sub_le R (Real.sqrt S) M).trans (by linarith)

theorem quotient_error {M R D η B : ℝ} {Z P Q : ℂ} (hr : 1 ≤ R)
    (hz : ‖Z‖ ≤ B) (he : ‖P-M*Z‖ ≤ D) (hm : |R-M| ≤ D+η)
    (hq : ‖Q-P/R‖ ≤ η) : ‖Q-Z‖ ≤ η + (D + (D+η)*B) := by
  have h₁ : ‖P-R*Z‖ ≤ D + (D+η)*B := by
    refine (norm_sub_le_norm_sub_add_norm_sub P (M*Z) (R*Z)).trans (add_le_add he ?_)
    rw [← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact mul_le_mul hm hz (norm_nonneg _) ((abs_nonneg _).trans hm)
  refine (norm_sub_le_norm_sub_add_norm_sub Q (P/R) Z).trans (add_le_add hq ?_)
  have hn : (R:ℂ) ≠ 0 := by exact_mod_cast (by linarith : R ≠ 0)
  rw [div_sub' hn,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < R)]
  exact (div_le_self (norm_nonneg _) hr).trans h₁

theorem slack (r u : ℕ) : (factor r u+1)*(U u+1) ≤ (2:ℝ)^loss r u := by
  have h := unit u
  have h₁ : 1 ≤ (2:ℝ)^(r+8) := one_le_pow₀ (by norm_num)
  have h₂ : 1 ≤ factor r u := one_le_mul_of_one_le_of_one_le h₁
    (one_le_pow₀ (by linarith))
  calc
    _ ≤ 2 * factor r u * (U u+1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ = 2 * 2^(r+8) * (U u+1)^3 := by unfold factor; ring
    _ ≤ 2 * 2^(r+8) * (2*U u)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity)
    _ = _ := by
      unfold U loss
      rw [show r+3*u+12 = (r+8)+u*3+4 by omega, pow_add _ (r+8+u*3) 4, pow_add _ _ (u*3), pow_mul]
      ring

structure Cell where
  mass : ℝ
  phase : ℂ

def Close (E : ℝ) (a b : Cell) := |b.mass-a.mass| ≤ E ∧ ‖b.phase-a.phase‖ ≤ E

def Sized (u : ℕ) (a : Cell) := 1 ≤ a.mass ∧ a.mass ≤ U u ∧ ‖a.phase‖ ≤ U u

def reals (x : Bits r → Cell) : Bits r → ℂ := fun i => (x i).mass
def phases (x : Bits r → Cell) : Bits r → ℂ := fun i => (x i).phase

/-- One row of the simultaneous real and complex recurrence. -/
theorem step {u : ℕ} {η E S : ℝ} {a b : Cell} {x y x' y' : Bits r → Cell}
    {p p' : Bits r → ℂ} (he : 0 ≤ η) (hle : η ≤ E) (hE : E ≤ 1)
    (ha : Sized u a)
    (h : ∀ i, Sized u (x i) ∧ Sized u (y i) ∧ Close E (x i) (x' i) ∧
      Close E (y i) (y' i) ∧ ‖p i‖ ≤ 1 ∧ ‖p' i-p i‖ ≤ η)
    (hM : ((a.mass^2:ℝ):ℂ) = combine p (reals x) (reals y))
    (hZ : a.mass*a.phase = combine p (phases x) (phases y))
    (hS : (S:ℂ) = combine p' (reals x') (reals y')) (hs : 0 ≤ S)
    (hr : 1 ≤ b.mass) (hR : |b.mass-Real.sqrt S| ≤ η)
    (hQ : ‖b.phase-combine p' (phases x') (phases y')/b.mass‖ ≤ η) :
    Close (2^loss r u * E) a b := by
  have hp := he.trans hle
  have h₁ : |S-a.mass^2| ≤ factor r u * E := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,hS,hM]
    apply stable hp hE
    intro i
    obtain ⟨⟨hx,hx',_⟩,⟨hy,hy',_⟩,⟨ex,_⟩,⟨ey,_⟩,hw,ew⟩ := h i
    simp only [reals,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact ⟨hw,by rwa [abs_of_nonneg (by linarith : 0 ≤ (x i).mass)],
      by rwa [abs_of_nonneg (by linarith : 0 ≤ (y i).mass)],ew.trans hle,ex,ey⟩
  have h₂ : ‖combine p' (phases x') (phases y') - a.mass*a.phase‖ ≤ factor r u * E := by
    rw [hZ]
    apply stable hp hE
    intro i
    obtain ⟨hx,hy,ex,ey,hw,ew⟩ := h i
    exact ⟨hw,hx.2.2,hy.2.2,ew.trans hle,ex.2,ey.2⟩
  have hm := root_error ha.1 hs h₁ hR
  have hz := quotient_error hr ha.2.2 h₂ hm hQ
  have hb : (factor r u * E+η)*(U u+1) ≤ 2^loss r u * E := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (slack r u) hp)
    nlinarith [mul_le_mul_of_nonneg_right hle (by linarith [unit u] : 0 ≤ U u+1)]
  exact ⟨hm.trans ((le_mul_of_one_le_right ((abs_nonneg _).trans hm)
    (by linarith [unit u] : 1 ≤ U u+1)).trans hb),hz.trans (by linarith)⟩

def err (r u t J j : ℕ) := 1 / (2:ℝ)^(t + (J-j+5)*loss r u)

theorem err_step (r u t J j : ℕ) (hj : j < J) :
    2^loss r u * err r u t J j = err r u t J (j+1) := by
  have hh : t + (J-j+5)*loss r u = t + (J-(j+1)+5)*loss r u + loss r u := by
    rw [show J-j+5 = J-(j+1)+5+1 by omega,add_mul,one_mul,add_assoc]
  unfold err
  rw [hh,pow_add _ _ (loss r u)]
  field_simp

variable {ι : Type*}

structure Tables (r : ℕ) (ι : Type*) where
  exactRow : ℕ → ι → Cell
  approx : ℕ → ι → Cell
  left : ℕ → ι → Bits r → ι
  right : ℕ → ι → Bits r → ι
  w : ℕ → ι → Bits r → ℂ
  clipped : ℕ → ι → Bits r → ℂ
  square : ℕ → ι → ℝ

namespace Tables
variable (T : Tables r ι)

def children (row : ℕ → ι → Cell) (go : ℕ → ι → Bits r → ι) (j : ℕ) (i : ι) :=
  fun b => row j (go j i b)

structure Valid (u J : ℕ) (η : ℝ) : Prop where
  init : ∀ i, Close η (T.exactRow 0 i) (T.approx 0 i)
  sized : ∀ j ≤ J, ∀ i, Sized u (T.exactRow j i)
  weights : ∀ j < J, ∀ i b, ‖T.w j i b‖ ≤ 1 ∧ ‖T.clipped j i b - T.w j i b‖ ≤ η
  mass : ∀ j < J, ∀ i, (((T.exactRow (j+1) i).mass^2:ℝ):ℂ) =
    combine (T.w j i) (reals (children T.exactRow T.left j i))
      (reals (children T.exactRow T.right j i))
  phase : ∀ j < J, ∀ i, (T.exactRow (j+1) i).mass * (T.exactRow (j+1) i).phase =
    combine (T.w j i) (phases (children T.exactRow T.left j i))
      (phases (children T.exactRow T.right j i))
  square_sum : ∀ j < J, ∀ i, (T.square j i:ℂ) =
    combine (T.clipped j i) (reals (children T.approx T.left j i))
      (reals (children T.approx T.right j i))
  root : ∀ j < J, ∀ i, 0 ≤ T.square j i ∧ 1 ≤ (T.approx (j+1) i).mass ∧
    |(T.approx (j+1) i).mass-Real.sqrt (T.square j i)| ≤ η
  divide : ∀ j < J, ∀ i, ‖(T.approx (j+1) i).phase -
    combine (T.clipped j i) (phases (children T.approx T.left j i))
      (phases (children T.approx T.right j i)) / (T.approx (j+1) i).mass‖ ≤ η

theorem precision {u t J : ℕ} (h : T.Valid u J (err r u t J 0)) (j : ℕ) (hj : j ≤ J) :
    ∀ i, Close (err r u t J j) (T.exactRow j i) (T.approx j i) := by
  induction j with
  | zero => exact h.init
  | succ j ih =>
    intro i
    rw [← err_step r u t J j hj]
    have he : 0 ≤ err r u t J 0 := by unfold err; positivity
    have hle : err r u t J 0 ≤ err r u t J j := by
      unfold err
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
    have hE : err r u t J j ≤ 1 := by
      unfold err
      exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    obtain ⟨hs,hr,hR⟩ := h.root j hj i
    have hl : j ≤ J := by omega
    exact step he hle hE (h.sized _ hj i)
      (fun b => ⟨h.sized j hl _,h.sized j hl _,ih hl _,ih hl _,h.weights j hj i b⟩)
      (h.mass j hj i) (h.phase j hj i) (h.square_sum j hj i) hs hr hR (h.divide j hj i)

theorem final_error {u t J : ℕ} (h : T.Valid u J (err r u t J 0)) (i : ι) :
    Close (1 / (2:ℝ)^(t+5*loss r u)) (T.exactRow J i) (T.approx J i) := by
  simpa [err] using T.precision h J le_rfl i

theorem restored {u t J : ℕ} (h : T.Valid u J (err r u t J 0)) (i : ι)
    {a a' out : ℂ} (ha : ‖a‖ ≤ 1) (ha' : ‖a'-a‖ ≤ err r u t J 0)
    (hr : ‖out-a'*(T.approx J i).phase‖ ≤ 1/(2:ℝ)^(t+1)) :
    ‖out-a*(T.exactRow J i).phase‖ ≤ 1/(2:ℝ)^t := by
  let E := 1/(2:ℝ)^(t+5*loss r u)
  have hE : E ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have he : err r u t J 0 ≤ E := by
    unfold err E
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
  have hm := approx_mul ha (ha'.trans he) hE (T.final_error h i).2
  have hb : U u + 2 ≤ (2:ℝ)^(5*loss r u - 1) := by
    refine le_trans (b := (2:ℝ)^(u+2)) ?_ (pow_le_pow_right₀ (by norm_num)
      (by unfold loss; omega))
    rw [pow_add]
    unfold U
    have hh := unit u
    unfold U at hh
    linarith
  have hc : E * (U u+2) ≤ 1/(2:ℝ)^(t+1) := by
    refine (mul_le_mul_of_nonneg_left hb (by unfold E; positivity)).trans_eq ?_
    unfold E
    rw [show t+5*loss r u = (t+1)+(5*loss r u-1) by unfold loss; omega,
      pow_add _ (t+1)]
    field_simp
  refine (norm_sub_le_norm_sub_add_norm_sub out (a'*(T.approx J i).phase) _).trans ?_
  have hh : 1/(2:ℝ)^t = 2*(1/(2:ℝ)^(t+1)) := by rw [pow_succ]; field_simp
  rw [hh]
  have hx := mul_le_mul_of_nonneg_left (h.sized J le_rfl i).2.2 (by unfold E; positivity : 0 ≤ E)
  change ‖a'*(T.approx J i).phase - a*(T.exactRow J i).phase‖ ≤
    E*‖(T.exactRow J i).phase‖+(1+1)*E at hm
  linarith

end Tables
end ECSolve.Gaussian
