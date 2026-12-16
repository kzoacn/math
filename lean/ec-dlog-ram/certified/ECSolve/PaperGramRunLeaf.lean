import ECSolve.PaperGramRunAtom

/-! The rational state follows the selected parity path. At the leaf its
coordinatewise nearest point supplies both rational exponent inputs. -/
namespace ECSolve.Gaussian.Gram
open BinaryEC.Duplication
variable {d : ℕ}
local notation "Pt" => BinaryEC.Duplication.Lattice d

structure Data (d : ℕ) where
  A : Fin d → Fin d → ℚ
  C : Fin d → Fin d → ℚ
  a : Fin d → ℚ
  b : Fin d → ℚ
  c : ℚ

namespace Data
variable (X : Data d)

noncomputable def view : Instance d :=
  ⟨fun i j => (X.A i j:ℂ)*Complex.I,fun i j => X.C i j,
    fun i => X.a i,fun i => X.b i,X.c⟩

def angle (p : Pt) :=
  (∑ i, ∑ j, X.C i j * p i * p j) + (∑ i, X.b i * p i) + X.c

def energy (p : Pt) :=
  ∑ i, ∑ j, X.A i j * (p i - X.a i) * (p j - X.a j)

def next (i : Bits d) : Data d :=
  ⟨fun j k => 4 * X.A j k,fun j k => 4 * X.C j k,
    fun j => (X.a j - intBits i j) / 2,
    fun j => 4 * (∑ k, X.C j k * intBits i k) + 2 * X.b j,
    X.angle (intBits i)⟩

theorem angle_eq (p : Pt) :
    (X.angle p:ℝ) = parent X.view.C X.view.b X.view.c (embed p) := by
  simp [angle,view,parent,bil,dot,embed]

theorem energy_eq (p : Pt) :
    (X.energy p:ℝ) = sqdist X.view.τ (embed p - X.view.a) := by
  simp [energy,view,sqdist,embed]

theorem view_next (i : Bits d) : (X.next i).view = X.view.next i := by
  simp [next,view,Instance.next,bits,embed,dot,parent,bil,angle,mul_assoc]
  exact ⟨rfl,rfl,rfl⟩

def follow : List (Bits d) → Data d
  | [] => X
  | i::path => (follow path).next i

theorem period_follow (path : List (Bits d)) :
    (X.follow path).view.τ = scale (4^path.length) X.view.τ := by
  induction path with
  | nil => simp [follow,scale_one]
  | cons i path ih =>
    rw [follow,view_next]
    change scale 4 (X.follow path).view.τ = _
    rw [ih,scale_mul,List.length_cons,pow_succ']

def nearest : Pt := fun i => ⌊X.a i + 1/2⌋

theorem nearest_near : Near X.view.a X.nearest := by
  intro i
  have hl : (X.nearest i:ℚ) ≤ X.a i + 1/2 := Int.floor_le _
  have hu : X.a i + 1/2 < (X.nearest i:ℚ)+1 := Int.lt_floor_add_one _
  have he : |(X.nearest i:ℚ) - X.a i| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith
  simpa [view] using (Rat.cast_le (K := ℝ)).mpr he

def terminal (m : ℕ) := evalAtom m (X.energy X.nearest) (X.angle X.nearest)

theorem terminal_error {m : ℕ} (ht : PositiveImag X.view.τ) (hl : Large X.view.τ m) :
    ‖toC (X.terminal m) - X.view.value‖ ≤ 1/(2:ℝ)^m := by
  have hs : 0 ≤ X.energy X.nearest := by
    apply (Rat.cast_nonneg (K := ℝ)).mp
    rw [energy_eq]
    exact ht.nonneg _
  have he := evalAtom_error m _ (X.angle X.nearest) hs
  rw [energy_eq,angle_eq] at he
  have hh := tail_error ht hl X.nearest_near (parent X.view.C X.view.b X.view.c)
  rw [norm_sub_rev,atom,base_norm] at hh
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add he hh).trans_eq (by rw [pow_succ]; field_simp; ring))

abbrev Builder (d : ℕ) :=
  Data d → ℕ → Bits d → Bits d → Bits d → Query (d+d)

variable (build : Builder d) (h : ℕ)

def program : Program d where
  leaf path := (X.follow path).terminal
  scaleBits _ := h*d
  query path := build (X.follow path)

def solve (m : ℕ) := (X.program build h).run (fuel d h m) [] m

/-- Only the selected path needs query certificates. The terminal,
amplitude bound and depth are supplied by the solver. -/
def Ready : ℕ → List (Bits d) → ℕ → Prop
  | 0,_,_ => True
  | n+1,path,m =>
    let Y := X.follow path
    let s := (X.program build h).choose path m
    let ok := fun i j => queriesOK Y.view.τ Y.view.C Y.view.a Y.view.b Y.view.c
      i j (build Y m i j) (2*m+2*d+10) (h*d)
    (∀ j, ok j j) ∧ (cutoff m d < s.2 →
      (∀ j, ok j s.1) ∧ Ready n (s.1 :: path) (m+d+6))

theorem positive_follow (ht : PositiveImag X.view.τ) (path : List (Bits d)) :
    PositiveImag (X.follow path).view.τ := by
  rw [period_follow]
  simpa using ht.scaled (by positivity : (0:ℝ) < 4^path.length)

theorem amplitude_follow (ht : PositiveImag X.view.τ)
    (hl : ∀ x, euclidean x ≤ 2^h * sqdist X.view.τ x) (path : List (Bits d)) :
    ‖amplitude (scale 2 (X.follow path).view.τ)‖ ≤ 2^(h*d) := by
  apply amplitude_le (by simpa using (X.positive_follow ht path).scaled (by norm_num : (0:ℝ) < 2))
  intro x
  rw [period_follow,scale_mul,show (2:ℂ)*4^path.length =
    ((2*4^path.length:ℝ):ℂ) by push_cast; rfl,sqdist_scale]
  exact (hl x).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (ht.nonneg _) (one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ (by norm_num)))) (by positivity))

theorem certified (ht : PositiveImag X.view.τ)
    (hl : ∀ x, euclidean x ≤ 2^h * sqdist X.view.τ x)
    (m n : ℕ) (path : List (Bits d)) (hn : path.length+n = fuel d h m)
    (hr : X.Ready build h n path (m+path.length*(d+6))) :
    (X.program build h).Certified n path (m+path.length*(d+6)) (X.follow path).view := by
  induction n generalizing path with
  | zero =>
    apply (X.follow path).terminal_error (X.positive_follow ht path)
    rw [period_follow,show path.length = fuel d h m by omega]
    exact large_at_depth m hl
  | succ n ih =>
    rw [Program.Certified]
    rw [Ready] at hr
    refine ⟨X.amplitude_follow h ht hl path,hr.1,?_⟩
    intro hc
    obtain ⟨hq,hnext⟩ := hr.2 hc
    refine ⟨hq,?_⟩
    let i := ((X.program build h).choose path (m+path.length*(d+6))).1
    have he : m+(i::path).length*(d+6) = m+path.length*(d+6)+d+6 := by
      rw [List.length_cons,Nat.succ_mul]
      omega
    have hh := ih (i::path) (by rw [List.length_cons]; omega) (by rw [he]; exact hnext)
    rw [he,follow,view_next] at hh
    exact hh

theorem solve_error (ht : PositiveImag X.view.τ)
    (hs : ∀ i j, X.C i j = X.C j i)
    (hl : ∀ x, euclidean x ≤ 2^h * sqdist X.view.τ x)
    (m : ℕ) (hr : X.Ready build h (fuel d h m) [] m) :
    ‖toC (X.solve build h m) - X.view.value‖ ≤ 1/(2:ℝ)^m := by
  apply Program.accurate _ _ _ _ _ ht
  · intro i j
    simp [view,hs i j]
  · simpa [follow] using X.certified build h ht hl m (fuel d h m) [] (by simp) (by simpa using hr)

end Data
end ECSolve.Gaussian.Gram
