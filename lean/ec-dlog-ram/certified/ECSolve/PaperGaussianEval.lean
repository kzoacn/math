import ECSolve.PaperGaussian
import Mathlib.Data.Rat.Floor

/-! Executable dyadic square root and complex quotient operations for
the normalized duplication table in Appendix A.3. -/
namespace ECSolve.Gaussian.Eval
open BinaryEC.Duplication

def grid (p : ℕ) : ℚ := 2^p

def root (p : ℕ) (s : ℚ) : ℚ :=
  (Nat.sqrt ⌊s * grid p ^ 2⌋₊ : ℚ) / grid p

theorem root_bounds (p : ℕ) (s : ℚ) (hs : 1 ≤ s) :
    1 ≤ root p s ∧ |(root p s:ℝ) - Real.sqrt s| ≤ 1/(2:ℝ)^p := by
  let a := s * grid p ^ 2
  let N := ⌊a⌋₊
  let k := N.sqrt
  have ha : 0 ≤ a := by unfold a grid; positivity
  have hl : (k:ℚ)^2 ≤ a :=
    (show (k:ℚ)^2 ≤ N by exact_mod_cast (show k^2 ≤ N by rw [sq]; exact Nat.sqrt_le _)).trans
      (Nat.floor_le ha)
  have hu : a < ((k:ℚ)+1)^2 := by
    apply (Nat.lt_floor_add_one a).trans_le
    have hh : N+1 ≤ (k+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
    exact_mod_cast hh
  have hp : 0 < grid p := by unfold grid; positivity
  have h₁ : (grid p)^2 ≤ a := le_mul_of_one_le_left (sq_nonneg _) hs
  have hk : grid p ≤ k := by
    have : (2:ℕ)^p ≤ k := by
      by_contra! he
      have h : (k:ℚ)+1 ≤ grid p := by unfold grid; exact_mod_cast he
      nlinarith
    unfold grid
    exact_mod_cast this
  constructor
  · exact (one_le_div hp).mpr hk
  · have hlo : (root p s)^2 ≤ s := by
      change ((k:ℚ)/grid p)^2 ≤ s
      rw [div_pow,div_le_iff₀ (by positivity)]
      exact hl
    have hhi : s ≤ (root p s + 1/grid p)^2 := by
      change s ≤ ((k:ℚ)/grid p+1/grid p)^2
      rw [← add_div,div_pow,le_div_iff₀ (by positivity)]
      exact hu.le
    have hb : (root p s:ℝ)^2 ≤ (s:ℝ) := by exact_mod_cast hlo
    have hd : (s:ℝ) ≤ ((root p s:ℝ)+1/(2:ℝ)^p)^2 := by
      unfold grid at hhi
      simpa using (Rat.cast_le (K := ℝ)).mpr hhi
    have hn : 0 ≤ (root p s:ℝ) := by unfold root grid; positivity
    have he : (root p s:ℝ) ≤ Real.sqrt s := by
      exact (Real.le_sqrt hn (by exact_mod_cast (by linarith : 0 ≤ s))).mpr hb
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he)]
    linarith [Real.sqrt_le_iff.mpr ⟨by positivity,hd⟩]

def quant (p : ℕ) (x : ℚ) : ℚ := (⌊x*grid p⌋ : ℚ) / grid p

theorem quant_bound (p : ℕ) (x : ℚ) :
    |(quant p x:ℝ) - (x:ℝ)| ≤ 1/(2:ℝ)^p := by
  have hp : 0 < grid p := by unfold grid; positivity
  have hh : |quant p x - x| ≤ 1/grid p := by
    have h : quant p x ≤ x := (div_le_iff₀ hp).mpr (Int.floor_le _)
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),sub_le_iff_le_add]
    unfold quant
    rw [← add_div,le_div_iff₀ hp]
    linarith [Int.lt_floor_add_one (x*grid p)]
  unfold grid at hh
  simpa using (Rat.cast_le (K := ℝ)).mpr hh

structure Entry where
  mass : ℚ
  re : ℚ
  im : ℚ
  deriving Repr

noncomputable def view (e : Entry) : Cell :=
  ⟨e.mass,⟨e.re,e.im⟩⟩

def rounded (p : ℕ) (s a b : ℚ) : Entry :=
  let d := root p s
  ⟨d,quant (p+1) (a/d),quant (p+1) (b/d)⟩

theorem divide (p : ℕ) (s a b : ℚ) :
    ‖(view (rounded p s a b)).phase -
      (⟨(a:ℝ),(b:ℝ)⟩ : ℂ) / (view (rounded p s a b)).mass‖ ≤ 1/(2:ℝ)^p := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,Complex.div_ofReal_re,Complex.div_ofReal_im,
    view,rounded,← Rat.cast_div]
  refine (add_le_add (quant_bound _ _) (quant_bound _ _)).trans_eq ?_
  rw [pow_succ]
  field_simp
  ring

variable {r : ℕ}

def square (w : Bits r → ℚ) (x y : Bits r → Entry) : ℚ :=
  ∑ i, w i * ((x i).mass * (y i).mass)

def realSum (w : Bits r → ℚ) (x y : Bits r → Entry) : ℚ :=
  ∑ i, w i * ((x i).re * (y i).re - (x i).im * (y i).im)

def imagSum (w : Bits r → ℚ) (x y : Bits r → Entry) : ℚ :=
  ∑ i, w i * ((x i).re * (y i).im + (x i).im * (y i).re)

def row (p : ℕ) (w : Bits r → ℚ) (x y : Bits r → Entry) :=
  rounded p (square w x y) (realSum w x y) (imagSum w x y)

theorem square_eq (w : Bits r → ℚ) (x y : Bits r → Entry) :
    ((square w x y:ℝ):ℂ) =
      combine (fun i => (w i:ℂ)) (reals (view ∘ x)) (reals (view ∘ y)) := by
  simp [square,combine,view,reals]

theorem phase_eq (w : Bits r → ℚ) (x y : Bits r → Entry) :
    (⟨(realSum w x y:ℝ),(imagSum w x y:ℝ)⟩ : ℂ) =
      combine (fun i => (w i:ℂ)) (phases (view ∘ x)) (phases (view ∘ y)) := by
  apply Complex.ext <;> simp [combine,view,phases,realSum,imagSum,Complex.re_sum,
    Complex.im_sum,Complex.mul_re,Complex.mul_im]

theorem square_one (w : Bits r → ℚ) (x y : Bits r → Entry)
    (hw : ∀ i, 0 ≤ w i) (h₀ : w 0 = 1)
    (hx : ∀ i, 1 ≤ (x i).mass) (hy : ∀ i, 1 ≤ (y i).mass) :
    1 ≤ square w x y := by
  have hp (i) := one_le_mul_of_one_le_of_one_le (hx i) (hy i)
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => w i * ((x i).mass * (y i).mass))
    (fun i _ => mul_nonneg (hw i) (zero_le_one.trans (hp i))) (Finset.mem_univ 0))
  rw [h₀,one_mul]
  exact hp _

theorem row_mass (p : ℕ) (w : Bits r → ℚ) (x y : Bits r → Entry)
    (hs : 1 ≤ square w x y) :
    0 ≤ (square w x y:ℝ) ∧ 1 ≤ (view (row p w x y)).mass ∧
      |(view (row p w x y)).mass-Real.sqrt (square w x y)| ≤ 1/(2:ℝ)^p := by
  obtain ⟨ha,hb⟩ := root_bounds p _ hs
  exact ⟨by exact_mod_cast zero_le_one.trans hs,
    by simpa only [view,row,rounded,Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr ha,hb⟩

theorem row_phase (p : ℕ) (w : Bits r → ℚ) (x y : Bits r → Entry) :
    ‖(view (row p w x y)).phase -
      combine (fun i => (w i:ℂ)) (phases (view ∘ x)) (phases (view ∘ y)) /
       (view (row p w x y)).mass‖ ≤ 1/(2:ℝ)^p := by
  rw [← phase_eq]
  exact divide _ _ _ _

/-- Finite wiring and arithmetic data. Only the last two tables are
needed. A unit-weight zero branch keeps every mass at least one. -/
structure Input (r n : ℕ) where
  start : Fin n → Entry
  left : ℕ → Fin n → Bits r → Fin n
  right : ℕ → Fin n → Bits r → Fin n
  weight : ℕ → Fin n → Bits r → ℚ

variable {n : ℕ} (d : Input r n)

def run (p : ℕ) : ℕ → Vector Entry n
  | 0 => Vector.ofFn d.start
  | j+1 =>
    let prev := run p j
    Vector.ofFn fun i => row p (d.weight j i)
      (fun b => prev[(d.left j i b).val]) (fun b => prev[(d.right j i b).val])

def entry (p j : ℕ) (i : Fin n) := (run d p j)[i.val]

theorem entry_step (p j : ℕ) (i : Fin n) :
    entry d p (j+1) i = row p (d.weight j i)
      (entry d p j ∘ d.left j i) (entry d p j ∘ d.right j i) := by
  simp [entry,run,Function.comp_def]

structure Positive (d : Input r n) (J : ℕ) : Prop where
  start : ∀ i, 1 ≤ (d.start i).mass
  weight : ∀ j < J, ∀ i b, 0 ≤ d.weight j i b
  unit : ∀ j < J, ∀ i, d.weight j i 0 = 1

theorem entry_pos {J : ℕ} (h : Positive d J) (p j : ℕ) (hj : j ≤ J) (i : Fin n) :
    1 ≤ (entry d p j i).mass := by
  induction j generalizing i with
  | zero => simpa [entry,run] using h.start i
  | succ j ih =>
    rw [entry_step]
    exact (root_bounds p _ (square_one _ _ _ (h.weight _ hj i) (h.unit _ hj i)
      (fun b => ih (by omega) (d.left j i b))
      (fun b => ih (by omega) (d.right j i b)))).1

variable (a : ℕ → Fin n → Cell) (w : ℕ → Fin n → Bits r → ℂ)

noncomputable def tables (p : ℕ) : Tables r (Fin n) where
  exactRow := a
  approx j := view ∘ entry d p j
  left := d.left
  right := d.right
  w := w
  clipped j i b := d.weight j i b
  square j i := square (d.weight j i) (entry d p j ∘ d.left j i) (entry d p j ∘ d.right j i)

open Tables

theorem valid {p u J : ℕ} (hp : Positive d J)
    (hi : ∀ i, Close (1/(2:ℝ)^p) (a 0 i) (view (d.start i)))
    (hs : ∀ j ≤ J, ∀ i, Sized u (a j i))
    (hw : ∀ j < J, ∀ i b, ‖w j i b‖ ≤ 1 ∧ ‖(d.weight j i b:ℂ)-w j i b‖ ≤ 1/(2:ℝ)^p)
    (hm : ∀ j < J, ∀ i, (((a (j+1) i).mass^2:ℝ):ℂ) =
      combine (w j i) (reals (children a d.left j i)) (reals (children a d.right j i)))
    (hz : ∀ j < J, ∀ i, (a (j+1) i).mass * (a (j+1) i).phase =
      combine (w j i) (phases (children a d.left j i)) (phases (children a d.right j i))) :
    (tables d a w p).Valid u J (1/(2:ℝ)^p) := by
  refine ⟨?_,hs,hw,hm,hz,?_,?_,?_⟩
  · simpa [tables,entry,run] using hi
  · intro j _ i
    exact square_eq (d.weight j i) (entry d p j ∘ d.left j i) (entry d p j ∘ d.right j i)
  · intro j hj i
    dsimp only [tables, Function.comp_apply]
    rw [entry_step]
    exact row_mass _ _ _ _ (square_one _ _ _ (hp.weight _ hj i) (hp.unit _ hj i)
      (fun b => entry_pos d hp p j hj.le (d.left j i b))
      (fun b => entry_pos d hp p j hj.le (d.right j i b)))
  · intro j _ i
    dsimp only [tables, Function.comp_apply]
    rw [entry_step]
    exact row_phase p (d.weight j i) (entry d p j ∘ d.left j i) (entry d p j ∘ d.right j i)


private def test : Input 1 1 where
  start _ := ⟨1,1,0⟩
  left _ _ _ := 0
  right _ _ _ := 0
  weight _ _ b := if b 0 = 0 then 1 else 1/2

#guard (let e := entry test 4 1 0
        (e.mass,e.re,e.im)) == ((19/16:ℚ),(5/4:ℚ),(0:ℚ))

end ECSolve.Gaussian.Eval
