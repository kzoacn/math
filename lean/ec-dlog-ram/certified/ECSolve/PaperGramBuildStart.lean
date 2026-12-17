import ECSolve.PaperGramBuildGeometry

/-! Rational initialization of all linear rows from parity representatives. -/
namespace ECSolve.Gaussian.Gram.RatForm.Geometry
open BinaryEC.Duplication
open scoped Real
variable {r : ℕ}
local notation "Pt" => BinaryEC.Duplication.Lattice r
variable (G : Geometry r) (Y : Input r)

def representative (i : Row r) (ν : Bits r) :=
  G.near (halfQ (address Y i - bitQ ν))

theorem representative_near (h : G.Good Y) (l : ℕ) (i : Row r) (ν : Bits r) :
    NearCoset (level Y l) (vec (address Y i)) ν (G.representative Y i ν) := by
  intro x
  rw [coset_center,coset_center,sqdist_twice,sqdist_twice]
  have he : half (vec (address Y i) - bits ν) = vec (halfQ (address Y i - bitQ ν)) := by
    funext j; simp [vec,halfQ,bits,embed,bitQ,half]
  rw [he]
  exact mul_le_mul_of_nonneg_left (G.closest_level Y h l _ x) (by norm_num)

def leafGap (l : ℕ) (i : Row r) (x : Pt) :=
  2^l * (({Y with a := address Y i} : Input r).energy x - G.distQ Y i)

def leafAngle (i : Row r) (x : Pt) := ∑ j, Y.w j * (x j - address Y i j)

theorem leafGap_eq (l : ℕ) (i : Row r) (x : Pt) :
    (G.leafGap Y l i x:ℝ) = radius (level Y l) (vec (address Y i)) x -
      radius (level Y l) (vec (address Y i)) (G.point Y i) := by
  rw [radius_eq,leafGap,Rat.cast_mul,Rat.cast_sub,Input.energy_eq,radius,radius,level_sq]
  push_cast
  rw [mul_sub]

theorem normalized_eq (l : ℕ) (i : Row r) (x : Pt) (w : Vec r) :
    normalizedTerm (level Y l) (vec (address Y i)) w (G.point Y i) x =
      decay (G.leafGap Y l i x) * wave (dot w (embed x - vec (address Y i))) := by
  rw [normalizedTerm,term,base_real (level_imag _ _),leafGap_eq,decay,decay,
    ← mul_assoc,← Complex.ofReal_mul,← Real.exp_add]
  unfold radius
  ring_nf

def seed (l k : ℕ) (i : Row r) (ν : Bits r) : Eval.Entry :=
  let x := coset ν (G.representative Y i ν)
  let s := G.leafGap Y l i x
  let z := evalAtom k s (leafAngle Y i x)
  ⟨realDecay k s,z.1,z.2⟩

noncomputable def trueSeed (l : ℕ) (i : Row r) (ν : Bits r) : Cell :=
  let x := coset ν (G.representative Y i ν)
  let z := fun w => normalizedTerm (level Y l) (vec (address Y i)) w (G.point Y i) x
  ⟨(z 0).re,z (vec Y.w)⟩

theorem seed_error (h : G.Good Y) (l k : ℕ) (i : Row r) (ν : Bits r) :
    Close (1/2^k) (G.trueSeed Y l i ν) (Eval.view (G.seed Y l k i ν)) := by
  let x := coset ν (G.representative Y i ν)
  have hn : 0 ≤ G.leafGap Y l i x := by
    apply (Rat.cast_nonneg (K := ℝ)).mp
    rw [leafGap_eq]
    exact sub_nonneg.mpr (G.closest_level Y h l _ x)
  have he : (leafAngle Y i x:ℝ) = dot (vec Y.w) (embed x - vec (address Y i)) := by
    simp [leafAngle,dot,vec,embed]
  simp only [trueSeed,normalized_eq]
  constructor
  · have hm := decay_error k _ hn
    rw [norm_sub_rev] at hm
    have hh := (Complex.abs_re_le_norm _).trans hm
    simp only [Complex.sub_re,Complex.ratCast_re] at hh
    simp only [dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,wave_zero,mul_one]
    exact hh
  · have hh := evalAtom_error k _ (leafAngle Y i x) hn
    rw [he] at hh
    exact hh.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega)))

theorem truncate (h : G.Good Y) (s u : ℕ) (i : Row r) (w : Vec r) :
    let J := Eval.depth r G.b s u
    let p := Eval.precision r u s J
    ‖leaf (level Y J) (vec (address Y i)) w (G.point Y i) (G.representative Y i) -
      T (level Y J) (vec (address Y i)) w (G.point Y i)‖ ≤ 1/(2:ℝ)^(p+1) := by
  intro J p
  let R := 2^(ECSolve.Gaussian.extra r G.b (s+1) u)
  have he : level Y J = scale ((R:ℝ):ℂ) (level Y G.b) := by
    simp only [J,Eval.depth,level,scale_mul,R,Nat.cast_pow,Nat.cast_ofNat,
      Complex.ofReal_pow,Complex.ofReal_ofNat,← pow_add,add_comm G.b]
  have hp : p+1+r+A₀ r+8 ≤ R := by
    have hh := enough r G.b (s+1) u
    unfold p J Eval.precision Eval.depth
    unfold R
    convert hh using 1
    ring
  have hn := G.closest_level Y h J (address Y i)
  have hv := G.representative_near Y h J i
  rw [he] at hn hv ⊢
  rw [norm_sub_rev]
  refine (BinaryEC.Duplication.terminal_error (G.level_pos Y h G.b) h.separated hp w hn hv).trans ?_
  rw [zpow_neg,zpow_natCast,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

theorem start_error (h : G.Good Y) (s u : ℕ) (i : Row r) :
    let J := Eval.depth r G.b s u
    let p := Eval.precision r u s J
    Close (1/2^p) (G.exact Y J i) (Eval.view (Eval.start (G.seed Y J (p+1+r) i))) := by
  intro J p
  refine Eval.aggregate (G.trueSeed Y J i) _ _ p
    (Eval.mass_lower (G.level_pos Y h J) (level_imag Y J) _ _) ?_
    (G.seed_error Y h J (p+1+r) i)
  constructor
  · have hm := (Complex.abs_re_le_norm _).trans (G.truncate Y h s u i 0)
    rw [Complex.sub_re,leaf,Complex.re_sum] at hm
    exact hm
  · exact G.truncate Y h s u i (vec Y.w)

end ECSolve.Gaussian.Gram.RatForm.Geometry
