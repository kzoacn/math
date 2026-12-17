import ECSolve.PaperGramBuildFactor

/-! From a normalized linear table to all the Gram queries required
by the executable quadratic recursion. -/
namespace ECSolve.Gaussian.Gram.RatForm
open BinaryEC.Duplication
variable {r d : ℕ}

structure Kit (r : ℕ) where
  n : ℕ
  input : Eval.Input r n
  J : ℕ
  row : Fin n
  u : ℕ
  anchor : BinaryEC.Duplication.Lattice r

namespace Kit
variable (K : Kit r)

def prec (s : ℕ) := s+(K.J+5)*loss r K.u

def Correct (Y : Input r) (s : ℕ) :=
  ∃ (rows : ℕ → Fin K.n → Cell) (weights : ℕ → Fin K.n → Bits r → ℂ),
    (Eval.tables K.input rows weights (K.prec s)).Valid K.u K.J (err r K.u s K.J 0) ∧
    rows K.J K.row = exactCell (period Y.form) (vec Y.a) (vec Y.w) K.anchor

def attach (Y : Input r) (t v : ℕ) : Query r :=
  ⟨K.n,K.input,K.J,K.row,K.u,Y.prefactor K.anchor (K.prec (t+v)) v⟩

theorem certified (Y : Input r) (t v : ℕ) (ht : PositiveImag (period Y.form))
    (ha : ‖Y.factor‖ ≤ 2^v) (hk : K.Correct Y (t+v)) :
    (K.attach Y t v).Certified (period Y.form) (vec Y.a) (vec Y.w) Y.factor t v := by
  obtain ⟨rows,weights,hv,he⟩ := hk
  exact ⟨K.anchor,rows,weights,hv,he,Y.prefactor_error ht _ _ _ ha⟩
end Kit

def halfQ (x : V d) : V d := fun i => x i / 2
def bitQ (i : Bits d) : V d := fun j => intBits i j

def packAt (X : Data d) (i j ρ : Bits d) :=
  let Y := X.next i
  let Z := X.next j
  pack X.A X.C Y.a Z.a (halfQ (Y.b-Z.b+bitQ ρ)) (halfQ (Y.b+Z.b-bitQ ρ)) (Y.c-Z.c)

abbrev Factory (r : ℕ) := Input r → ℕ → Kit r
variable (make : Factory (d+d))

def builder (v : ℕ) : Data.Builder d := fun X m i j ρ =>
  let Y := packAt X i j ρ
  let t := 2*m+2*d+10
  (make Y (t+v)).attach Y t v

theorem pack_cert (v t : ℕ) (A C : M d) (a a' f g : V d) (c : ℚ)
    (ht : PositiveImag (period A)) (ha : ‖amplitude (scale 2 (period A))‖ ≤ 2^v)
    (ok : ∀ Y s, PositiveImag (period Y.form) → (make Y s).Correct Y s) :
    let Y := pack A C a a' f g c
    ((make Y (t+v)).attach Y t v).Certified (gramPeriod (period A) (axes C))
      (center (axes C) (vec a) (vec a') (vec g))
      (linear (axes C) (vec a) (vec a') (vec f))
      (gramFactor (period A) (vec a) (vec a') (vec f) c) t v := by
  intro Y
  have hp := gramPeriod_positive ht (axes C)
  rw [pack_period A C a a' f g c] at hp ⊢
  rw [center_eq,linear_eq,pack_factor A C ht]
  apply Kit.certified _ Y _ _ hp _ (ok _ _ hp)
  unfold Y
  rw [← pack_factor A C ht,gramFactor,norm_mul,wave_norm,mul_one]
  exact ha

theorem builder_ok (v m : ℕ) (X : Data d) (i j : Bits d)
    (ht : PositiveImag X.view.τ) (ha : ‖amplitude (scale 2 X.view.τ)‖ ≤ 2^v)
    (ok : ∀ Y s, PositiveImag (period Y.form) → (make Y s).Correct Y s) :
    queriesOK X.view.τ X.view.C X.view.a X.view.b X.view.c i j
      (builder make v X m i j) (2*m+2*d+10) v := by
  intro ρ
  let Y := X.next i
  let Z := X.next j
  have hi := X.view_next i
  have hj := X.view_next j
  have hx : vec Y.a = half (X.view.a-bits i) := congrArg Instance.a hi
  have hy : vec Z.a = half (X.view.a-bits j) := congrArg Instance.a hj
  have hu : vec Y.b = childLinear X.view.C X.view.b i := congrArg Instance.b hi
  have hw : vec Z.b = childLinear X.view.C X.view.b j := congrArg Instance.b hj
  have hs : ((Y.c-Z.c : ℚ):ℝ) =
      parent X.view.C X.view.b X.view.c (bits i) - parent X.view.C X.view.b X.view.c (bits j) := by
    rw [Rat.cast_sub]
    exact congrArg₂ (· - ·) (congrArg Instance.c hi) (congrArg Instance.c hj)
  have hf : vec (halfQ (Y.b-Z.b+bitQ ρ)) = half (vec Y.b-vec Z.b+bits ρ) := by
    funext l; simp [vec,halfQ,bitQ,half,bits,embed]
  have hg : vec (halfQ (Y.b+Z.b-bitQ ρ)) = half (vec Y.b+vec Z.b-bits ρ) := by
    funext l; simp [vec,halfQ,bitQ,half,bits,embed]
  rw [← hx,← hy,← hu,← hw,← hs,← hf,← hg]
  exact pack_cert make v _ X.A X.C Y.a Z.a _ _ _ ht ha ok

theorem ready (X : Data d) (h : ℕ) (ht : PositiveImag X.view.τ)
    (hl : ∀ x, euclidean x ≤ 2^h * sqdist X.view.τ x)
    (ok : ∀ Y s, PositiveImag (period Y.form) → (make Y s).Correct Y s)
    (n : ℕ) (path : List (Bits d)) (m : ℕ) :
    X.Ready (builder make (h*d)) h n path m := by
  induction n generalizing path m with
  | zero => trivial
  | succ n ih =>
    rw [Data.Ready]
    have hc := fun i j => builder_ok make (h*d) m (X.follow path) i j
      (X.positive_follow ht path) (X.amplitude_follow h ht hl path) ok
    exact ⟨fun j => hc j j,fun _ => ⟨fun j => hc j _,ih _ _⟩⟩

theorem solve_error (X : Data d) (h m : ℕ)
    (hs : ∀ i j, X.C i j = X.C j i)
    (hl : ∀ x, euclidean x ≤ 2^h * sqdist X.view.τ x)
    (ok : ∀ Y s, PositiveImag (period Y.form) → (make Y s).Correct Y s) :
    ‖toC (X.solve (builder make (h*d)) h m) - X.view.value‖ ≤ 1/(2:ℝ)^m := by
  have ht : PositiveImag X.view.τ := fun x hx =>
    pos_of_mul_pos_right ((euclidean_positive x hx).trans_le (hl x)) (by positivity)
  exact X.solve_error _ h ht hs hl m (ready make X h ht hl ok _ _ _)

end ECSolve.Gaussian.Gram.RatForm
