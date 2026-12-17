import ECSolve.PaperLLLHeight

namespace ECSolve.Gaussian.Gram.RatForm.LLL
open Integral Finset BinaryEC.Duplication Geometry
variable {d H K D E : ℕ} {q p : ℚ}

theorem rb_nat {n : ℕ} (h : n ≤ 2^H) : RatBound (n:ℚ) H := by
  constructor
  · simpa using h
  · simpa using (one_le_pow₀ (n := H) (by decide : 1 ≤ (2:ℕ)))

theorem common_le (A : M d) (ha : ∀ i j, RatBound (A i j) H) :
    common A ≤ 2^(H*d*d) := by
  apply le_trans (b := ∏ _ : Fin d, 2^(H*d))
  · exact prod_le_prod fun i _ => denom_le _ (ha i)
  · simp [pow_mul]

theorem entry_rat (A : M d) (i j) :
    (entry A i j:ℚ) = A i j * common A := by
  apply Rat.cast_injective (α := ℝ)
  push_cast
  exact entry_eq A i j

def entryHeight (d H : ℕ) := H+H*d*d + (H+H*d*d) + 1

theorem bits_le (A : M d) (ha : ∀ i j, RatBound (A i j) H) :
    bits A ≤ HKZ.qWidth d (entryHeight d H) := by
  apply Integral.fin_matrix_width
  intro i j
  apply RatBound.width
  simp only [gram,integral,Matrix.map_apply,Matrix.of_apply,Int.coe_castRingHom,
    Int.cast_add,entry_rat]
  exact ((ha _ _).mul (rb_nat (common_le A ha))).add
    ((ha _ _).mul (rb_nat (common_le A ha)))

theorem scale_eq (A : M d) (ht : PositiveImag (period A)) :
    (basis A).scale = 2 * common A := by
  change 2 * common (safe A) = _
  simp [safe,(positive_iff A).mpr ht]

def coeffHeight (d H K : ℕ) := 1 + H*d*d + (H+H+1+K+1)*d

theorem coeff_bits_le (A : M d) (ht : PositiveImag (period A)) (a : V d)
    (ha : ∀ i j, RatBound (A i j) H) (hv : ∀ i, RatBound (a i) K) :
    (basis A).coeffBits A a ≤ d + (coeffHeight d H K + coeffHeight d H K*d) := by
  let c := (basis A).coeff A a
  have hc (i) : RatBound (c i) (coeffHeight d H K) := by
    simp only [c,Basis.coeff,scale_eq A ht,Nat.cast_mul,Nat.cast_ofNat]
    exact ((show RatBound 2 1 by constructor <;> decide).mul
      (rb_nat (common_le A ha))).mul (rb_sum _ fun j =>
      ((ha i j).add (ha j i)).mul (hv j))
  have he (i) : (cleared c i:ℚ) = c i * denom c := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact cleared_eq c i
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_add]
  apply le_trans (b := ∑ _ : Fin d, 2^(coeffHeight d H K + coeffHeight d H K*d))
  · refine sum_le_sum fun i _ => ?_
    have hk := ((hc i).mul (rb_nat (denom_le c hc)))
    rw [← he] at hk
    simpa [c] using hk.num
  · simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

theorem rb_bit (i : Bits d) (j) : RatBound (bitQ i j) 0 := by
  simp only [bitQ,intBits,Int.cast_natCast]
  exact rb_nat (by have := (i j).isLt; omega)

theorem rb_zero (H : ℕ) : RatBound 0 H :=
  (show RatBound 0 0 by constructor <;> decide).mono (Nat.zero_le _)

theorem rb_half (h : RatBound q H) : RatBound (q/2) (H+1) :=
  rb_div h (by constructor <;> decide)

def targetHeight (d H K : ℕ) :=
  let c := coeffHeight d H (K+5)
  d + (c+c*d)

def queryHeight (d H K : ℕ) :=
  HKZ.qWidth d (entryHeight d H) + (d + dualSize d H) + targetHeight d H K

theorem query_height (Y : Input d) (ht : PositiveImag (period Y.form))
    (ha : ∀ i j, RatBound (Y.form i j) H) (hv : ∀ i, RatBound (Y.a i) K) :
    Height Y (queryHeight d H K) := by
  have he (i : Row d) (j) : RatBound (address Y i j) (K+2) := by
    have hx : RatBound ((if (key i).1 then Y.a else 0) j) K := by
      split
      · exact hv j
      · exact rb_zero _
    exact rb_sub hx (rb_half (rb_bit _ _))
  have hc (a : V d) (h : ∀ i, RatBound (a i) (K+5)) :
      (basis Y.form).coeffBits Y.form a ≤ queryHeight d H K :=
    (coeff_bits_le _ ht a ha h).trans (Nat.le_add_left _ _)
  refine ⟨(bits_le _ ha).trans ?_,(bound_le _ ha).trans ?_,?_,?_⟩
  · unfold queryHeight; omega
  · unfold queryHeight; omega
  · exact fun i => hc _ fun j => (he i j).mono (by omega)
  · exact fun i ν => hc _ fun j =>
      (rb_half (rb_sub (he i j) (rb_bit ν j))).mono (by omega)

theorem rb_four : RatBound 4 2 := by constructor <;> decide
theorem rb_two : RatBound 2 1 := by constructor <;> decide

structure Source (X : Data d) (H : ℕ) : Prop where
  form : ∀ i j, RatBound (X.A i j) H
  phase : ∀ i j, RatBound (X.C i j) H
  center : ∀ i, RatBound (X.a i) H
  freq : ∀ i, RatBound (X.b i) H

def core (H n : ℕ) := H + 2*n
def stateHeight (d H n : ℕ) := core H n + n*((core H n+1)*d+4)

theorem follow_core (X : Data d) (h : Source X H) (path : List (Bits d)) :
    (∀ i j, RatBound ((X.follow path).A i j) (core H path.length)) ∧
    (∀ i j, RatBound ((X.follow path).C i j) (core H path.length)) ∧
    (∀ i, RatBound ((X.follow path).a i) (core H path.length)) := by
  induction path with
  | nil => simpa [Data.follow,core] using And.intro h.form (And.intro h.phase h.center)
  | cons i path ih =>
    rw [Data.follow,List.length_cons]
    unfold core at *
    refine ⟨fun j k => (rb_four.mul (ih.1 j k)).mono (by omega),
      fun j k => (rb_four.mul (ih.2.1 j k)).mono (by omega),fun j => ?_⟩
    exact (rb_half (rb_sub (ih.2.2 j) (rb_bit i j))).mono (by omega)

theorem follow_source (X : Data d) (h : Source X H) (path : List (Bits d))
    (hn : path.length ≤ D) : Source (X.follow path) (stateHeight d H D) := by
  have hc := follow_core X h path
  have he : core H path.length ≤ stateHeight d H D := by unfold stateHeight core; omega
  refine ⟨fun i j => (hc.1 i j).mono he,fun i j => (hc.2.1 i j).mono he,
    fun i => (hc.2.2 i).mono he,?_⟩
  clear he hc
  suffices ∀ j, RatBound ((X.follow path).b j) (core H D + path.length*((core H D+1)*d+4))
    from fun j => (this j).mono (by unfold stateHeight; gcongr)
  induction path with
  | nil =>
    intro j
    exact (h.freq j).mono (by unfold core; omega)
  | cons i path ih =>
    rw [List.length_cons] at hn
    have hh (j k) := ((follow_core X h path).2.1 j k).mono
      (show core H path.length ≤ core H D by unfold core; omega)
    intro j
    have hb (k) : RatBound ((X.follow path).C j k * intBits i k) (core H D) :=
      (hh j k).mul (rb_bit i k)
    rw [Data.follow,List.length_cons,Nat.succ_mul]
    exact ((rb_four.mul (rb_sum _ hb)).add
      (rb_two.mul (ih (by omega) j))).mono (by omega)

def pullHeight (d H K : ℕ) := ((H+K+K+1)*d+1)*d

theorem pull_height (T : M d) (A : Fin d → V D)
    (ht : ∀ i j, RatBound (T i j) H) (ha : ∀ i j, RatBound (A i j) K) (i j) :
    RatBound (pullQ T A i j) (pullHeight d H K) :=
  rb_sum _ fun k => rb_sum _ fun l => ((ht k l).mul (ha k i)).mul (ha l j)

def formHeight (d H : ℕ) :=
  let u := dualSize d (1+H)
  pullHeight d (1+H) 0 + pullHeight d (u+u) (2+H) + 1

theorem form_height (X : Data d) (h : Source X H) (i j ρ : Bits d) (k l) :
    RatBound ((packAt X i j ρ).form k l) (formHeight d H) := by
  have ht (a b) : RatBound (twiceQ X.A a b) (1+H) := rb_two.mul (h.form a b)
  have hu (a b) : RatBound (upperQ d a b) 0 := by
    cases b using Fin.addCases <;> simp only [upperQ,Fin.append_left,Fin.append_right]
    · split <;> constructor <;> decide
    · exact rb_zero _
  have hl (a b) : RatBound (lowerQ X.C a b) (2+H) := by
    cases b using Fin.addCases <;> simp only [lowerQ,Fin.append_left,Fin.append_right]
    · exact (rb_neg rb_four).mul (h.phase _ _)
    · split
      · exact (show RatBound 1 0 by constructor <;> decide).mono (Nat.zero_le _)
      · exact rb_zero _
  exact (pull_height _ _ ht hu k l).add
    (pull_height _ _ (dual_rb _ ht) hl k l)

def centerHeight (d H : ℕ) := 2 + (H+(H+H+1)+1)*d + (H+H+1+0+1+1) + 1

theorem center_height (X : Data d) (h : Source X H) (i j ρ : Bits d)
    (hi : Source (X.next i) H) (hj : Source (X.next j) H) (k) :
    RatBound ((packAt X i j ρ).a k) (centerHeight d H) := by
  have ha (l) := (hi.center l).add (hj.center l)
  have hg (l) := rb_half (rb_sub ((hi.freq l).add (hj.freq l)) (rb_bit ρ l))
  cases k using Fin.addCases <;> simp only [packAt,pack,centerQ,Fin.append_left,Fin.append_right]
  · exact (ha _).mono (by unfold centerHeight; omega)
  · rename_i l
    exact (rb_four.mul (rb_sum _ fun k => (h.phase k l).mul (ha k))).add (hg l)

def sourceHeight (d H D : ℕ) :=
  let s := stateHeight d H D
  queryHeight (d+d) (formHeight d s) (centerHeight d s)

theorem source_heights (X : Data d) (ht : PositiveImag X.view.τ) (h : Source X H) (D : ℕ) :
    Heights X D (sourceHeight d H D) := by
  intro path hp i j ρ
  have h0 := follow_source X h path hp.le
  have h1 (k) : Source ((X.follow path).next k) (stateHeight d H D) :=
    follow_source X h (k::path) (by simpa using hp)
  apply query_height _ _ (form_height _ h0 i j ρ) (center_height _ h0 i j ρ (h1 i) (h1 j))
  unfold packAt
  dsimp only
  rw [← pack_period]
  exact gramPeriod_positive (X.positive_follow ht path) _

theorem heights_mono (X : Data d) (h : Heights X D H) (hd : E ≤ D) (hk : H ≤ K) :
    Heights X E K := by
  intro path hp i j ρ
  have hh := h path (hp.trans_le hd) i j ρ
  exact ⟨hh.gramWidth.trans hk,hh.separation.trans hk,
    fun i => (hh.centers i).trans hk,fun i ν => (hh.cosets i ν).trans hk⟩

def sourceBudget (d H m : ℕ) :=
  let b := d + dualSize d H
  required d b m + sourceHeight d H (fuel d b m)

theorem source_spec (X : Data d) (ht : PositiveImag X.view.τ) (h : Source X H) (m : ℕ) :
    required d (bound X.A) m ≤ sourceBudget d H m ∧
    Heights X (fuel d (bound X.A) m) (sourceBudget d H m) := by
  have hb := bound_le X.A h.form
  have hf : fuel d (bound X.A) m ≤ fuel d (d + dualSize d H) m := by unfold fuel; gcongr
  unfold sourceBudget
  dsimp only
  constructor
  · apply le_trans _ (Nat.le_add_right _ _)
    unfold required
    dsimp only
    gcongr
  · exact heights_mono _ (source_heights X ht h _) hf (Nat.le_add_left _ _)

end ECSolve.Gaussian.Gram.RatForm.LLL
