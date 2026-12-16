import ECSolve.PaperGramBuildStart

/-! Certified linear table assembly from nearest-point queries and
a doubling bound for separation. -/
namespace ECSolve.Gaussian.Gram.RatForm
open BinaryEC.Duplication
variable {r : ℕ}

namespace Geometry
variable (G : Geometry r) (Y : Input r)

def bounded (k : ℕ) (x : ℚ) := if x = 0 then 1 else max 0 (realDecay k x)

theorem bounded_error (k : ℕ) (x : ℚ) (hx : 0 ≤ x) :
    ‖(bounded k x:ℂ) - weight (-(x:ℝ))‖ ≤ 1/(2:ℝ)^k := by
  have he := decay_error k x hx
  unfold weight
  rw [mul_neg,← neg_mul,← Complex.ofReal_ratCast,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  unfold bounded
  split
  next h => simp [h]
  rw [decay,← Complex.ofReal_ratCast,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_le] at he
  rw [Rat.cast_max,Rat.cast_zero,abs_le]
  have hp := Real.exp_pos (-Real.pi*(x:ℝ))
  constructor
  · linarith [le_max_right (0:ℝ) (realDecay k x:ℝ)]
  rw [sub_le_iff_le_add]
  exact max_le (by positivity) (by linarith)

def size (G : Geometry r) := r + (r*G.b + A₀ r)
def J (s : ℕ) := Eval.depth r G.b s G.size
def precision (s : ℕ) := Eval.precision r G.size s (G.J s)

theorem separated_level (h : G.Good Y) (l : ℕ) :
    Separated (scale (2^G.b) (level Y l)) := by
  have he : scale (2^G.b) (level Y l) =
      scale ((2^l:ℝ):ℂ) (level Y G.b) := by
    simp [level,scale_mul,mul_comm]
  rw [he]
  intro x hx
  rw [sqdist_scale]
  exact (h.separated x hx).trans
    (le_mul_of_one_le_left ((G.level_pos Y h G.b).nonneg _) (one_le_pow₀ (by norm_num)))

theorem exact_size (h : G.Good Y) (l : ℕ) (i : Row r) :
    Sized G.size (G.exact Y l i) := by
  have ht := G.level_pos Y h l
  have hb := table_bound ht (G.separated_level Y h l) (G.closest_level Y h l (address Y i))
  exact ⟨Eval.mass_lower ht (level_imag Y l) _ _,(Complex.re_le_norm _).trans (hb 0),
    hb (vec Y.w)⟩

def input (s : ℕ) : Eval.Input r (keys r).length where
  start i := Eval.start (G.seed Y (G.J s) (G.precision s+1+r) i)
  left _ := left
  right _ _ := right
  weight j i ν := bounded (G.precision s) (G.gap Y (G.J s-(j+1)) i ν)

def kit (s : ℕ) : Kit r :=
  ⟨(keys r).length,G.input Y s,G.J s,origin r,G.size,G.near Y.a⟩

theorem positive (h : G.Good Y) (s : ℕ) : Eval.Positive (G.input Y s) (G.J s) := by
  refine ⟨fun _ => Eval.start_pos _,?_,?_⟩
  · intro j _ i ν
    simp only [input,bounded]
    split
    · exact zero_le_one
    · exact le_max_left _ _
  · intro j _ i
    simp [input,G.gap_zero Y h,bounded]

noncomputable def row (s j : ℕ) := G.exact Y (G.J s-j)
noncomputable def weights (s j : ℕ) := G.W Y (G.J s-(j+1))

theorem kit_correct (h : G.Good Y) (s : ℕ) : (G.kit Y s).Correct Y s := by
  refine ⟨G.row Y s,G.weights Y s,?_,?_⟩
  · apply Eval.valid (G.input Y s) _ _ (p := G.precision s) (G.positive Y h s)
    · intro i
      exact G.start_error Y h s G.size i
    · exact fun j _ i => G.exact_size Y h _ i
    · intro j _ i ν
      have hg := G.gap_pos Y h (G.J s-(j+1)) i ν
      exact ⟨weight_norm (by exact_mod_cast hg),bounded_error _ _ hg⟩
    · intro j hj i
      have he : G.J s - j = G.J s - (j+1) + 1 := by omega
      unfold Tables.children row
      rw [he]
      exact (G.equations Y h (G.J s-(j+1)) i).1
    · intro j hj i
      have he : G.J s - j = G.J s - (j+1) + 1 := by omega
      unfold Tables.children row
      rw [he]
      exact (G.equations Y h (G.J s-(j+1)) i).2
  · simp [row,kit,exact,level,point,address_origin,scale_one]

end Geometry
end ECSolve.Gaussian.Gram.RatForm
