import ECSolve.PaperGramBuildQuery
import ECSolve.PaperGaussianStart

/-! Compress all translated centers to two parity tables. -/
namespace ECSolve.Gaussian.Gram.RatForm
open BinaryEC.Duplication
variable {r : ℕ}

structure Geometry (r : ℕ) where
  b : ℕ
  near : V r → BinaryEC.Duplication.Lattice r

namespace Geometry
variable (G : Geometry r) (Y : Input r)

structure Good : Prop where
  positive : PositiveImag (period Y.form)
  separated : Separated (scale (2^G.b) (period Y.form))
  closest : ∀ a, Nearest (period Y.form) (vec a) (G.near a)

def keys (r : ℕ) := (words r).flatMap fun i => [(true,i),(false,i)]
abbrev Row (r : ℕ) := Fin (keys r).length
def key (i : Row r) := (keys r)[i.val]
def index (x : Bool × Bits r) : Row r :=
  ⟨(keys r).idxOf x,List.idxOf_lt_length_of_mem (by
    obtain ⟨b,i⟩ := x
    exact List.mem_flatMap.mpr ⟨i,words_mem _,by cases b <;> simp⟩)⟩

theorem key_index (x : Bool × Bits r) : key (index x) = x := List.getElem_idxOf _

theorem rows (r : ℕ) : (keys r).length = 2^(r+1) := by
  simp [keys,List.length_flatMap,words_length,pow_succ]

def origin (r : ℕ) := index (true,(0:Bits r))
def left (i : Row r) (ν : Bits r) := index ((key i).1,diff (key i).2 ν)
def right (ν : Bits r) := index (false,ν)
def shiftPoint (i : Row r) (ν : Bits r) := -carryPlus (key i).2 ν
def address (i : Row r) : V r :=
  (if (key i).1 then Y.a else 0) - halfQ (bitQ (key i).2)
def point (i : Row r) := G.near (address Y i)
def up (i : Row r) (ν : Bits r) := G.point Y (left i ν) + shiftPoint i ν
def down (ν : Bits r) := G.point Y (right ν)

theorem address_origin : address Y (origin r) = Y.a := by
  funext i
  simp [address,origin,key_index,halfQ,bitQ,intBits]

theorem address_plus (i : Row r) (ν : Bits r) :
    plusCenter (vec (address Y i)) (vec (address Y i)) ν =
      vec (address Y (left i ν)) + embed (shiftPoint i ν) := by
  funext j
  have h := diff_plus (key i).2 ν j
  simp only [bits,embed] at h
  simp only [address,plusCenter,half,vec,left,key_index,shiftPoint,embed,Pi.add_apply,
    Pi.sub_apply,halfQ,bitQ,bits,Pi.neg_apply]
  push_cast
  linarith

theorem address_minus (i : Row r) (ν : Bits r) :
    minusCenter (vec (address Y i)) (vec (address Y i)) ν = vec (address Y (right ν)) := by
  funext j
  simp [minusCenter,address,right,key_index,vec,half,bits,embed,halfQ,bitQ]
  ring

def distQ (i : Row r) := ({Y with a := address Y i} : Input r).energy (G.point Y i)

noncomputable def level (l : ℕ) := scale (2^l) (period Y.form)

theorem level_pos (h : G.Good Y) (l : ℕ) : PositiveImag (level Y l) := by
  simpa [level] using h.positive.scaled (by positivity : (0:ℝ)<2^l)

theorem level_imag (l : ℕ) (i j) : (level Y l i j).re = 0 := by
  simp [level,scale,period]
  left; norm_cast

theorem level_sq (l : ℕ) (x : Vec r) :
    sqdist (level Y l) x = 2^l * sqdist (period Y.form) x := by
  simpa [level] using sqdist_scale (period Y.form) x (2^l)

theorem level_succ (l : ℕ) : level Y (l+1) = scale 2 (level Y l) := by
  rw [level,level,scale_mul,pow_succ']

theorem closest_level (h : G.Good Y) (l : ℕ) (a : V r) :
    Nearest (level Y l) (vec a) (G.near a) := by
  intro x
  rw [level_sq,level_sq]
  exact mul_le_mul_of_nonneg_left (h.closest a x) (by positivity)

theorem radius_eq (l : ℕ) (i : Row r) :
    radius (level Y l) (vec (address Y i)) (G.point Y i) = 2^l * (G.distQ Y i:ℝ) := by
  unfold distQ
  rw [Input.energy_eq,radius,radius,level_sq]

def gap (l : ℕ) (i : Row r) (ν : Bits r) : ℚ :=
  2^(l+1) * (G.distQ Y (left i ν) + G.distQ Y (right ν) - G.distQ Y i)

theorem gap_eq (l : ℕ) (i : Row r) (ν : Bits r) :
    (G.gap Y l i ν:ℝ) = dupGap (level Y l) (vec (address Y i)) (vec (address Y i))
      (G.point Y i) (G.point Y i) ν (G.up Y i ν) (G.down Y ν) := by
  have he (a : Vec r) (p k : BinaryEC.Duplication.Lattice r) :
      radius (level Y (l+1)) (a+embed k) (p+k) = radius (level Y (l+1)) a p := by
    rw [radius,radius,translated_center]
  rw [dupGap,← level_succ,address_plus,address_minus,up,down,he,
    radius_eq,radius_eq,radius_eq,gap]
  push_cast
  ring

theorem gap_pos (h : G.Good Y) (l : ℕ) (i : Row r) (ν : Bits r) : 0 ≤ G.gap Y l i ν := by
  apply (Rat.cast_nonneg (K := ℝ)).mp
  rw [gap_eq]
  exact dupGap_nonneg (G.closest_level Y h l _) (G.closest_level Y h l _) _ _ _

theorem gap_zero (h : G.Good Y) (l : ℕ) (i : Row r) : G.gap Y l i 0 = 0 := by
  have h1 : left i 0 = index (key i) := by
    have hd (δ : Bits r) : diff δ 0 = δ := by
      funext j; apply Fin.ext; simp [diff,parity,intBits]; omega
    rw [left,hd]
  have h2 : G.distQ Y (left i 0) = G.distQ Y i := by
    simp [h1,distQ,point,address,key_index]
  have h3 : G.distQ Y (right 0) = 0 := by
    have ha : vec (address Y (right 0)) = 0 := by
      funext j; simp [address,right,key_index,vec,halfQ,bitQ,intBits]
    have hn := G.closest_level Y h 0 (address Y (right 0))
    have hh := hn 0
    have he : radius (level Y 0) (vec (address Y (right 0))) (G.point Y (right 0)) = 0 := by
      refine le_antisymm (hh.trans ?_) ((G.level_pos Y h 0).nonneg _)
      simp [ha,embed_zero,sqdist]
    rw [radius_eq] at he
    simpa using he
  rw [gap,h2,h3]; ring

noncomputable def exact (l : ℕ) (i : Row r) :=
  exactCell (level Y l) (vec (address Y i)) (vec Y.w) (G.point Y i)

noncomputable def W (l : ℕ) (i : Row r) (ν : Bits r) := weight (-(G.gap Y l i ν:ℝ))

theorem translate_cell (τ : Period r) (a w : Vec r) (p k : BinaryEC.Duplication.Lattice r) :
    exactCell τ (a + embed k) w (p+k) = exactCell τ a w p := by
  have ht (z : Vec r) : T τ (a + embed k) z (p+k) = T τ a z p := by
    simpa [embed_zero,dot,wave_zero] using T_translate τ a z k 0 p
  simp [exactCell,ht]

theorem equations (h : G.Good Y) (l : ℕ) (i : Row r) :
    let A := G.exact Y l i
    let X := fun ν => G.exact Y (l+1) (left i ν)
    let Z := fun ν => G.exact Y (l+1) (right ν)
    ((A.mass^2:ℝ):ℂ) = combine (G.W Y l i) (reals X) (reals Z) ∧
    A.mass * A.phase = combine (G.W Y l i) (phases X) (phases Z) := by
  have he := Phase.equations (G.level_pos Y h l) (level_imag Y l)
    (vec (address Y i)) (vec Y.w) (G.point Y i) (G.up Y i) (G.down Y)
  dsimp only at he
  simp only [← gap_eq] at he
  simp only [← level_succ,address_plus,address_minus,up,down,translate_cell] at he
  exact he

end Geometry
end ECSolve.Gaussian.Gram.RatForm
