import ECSolve.TraceReadRoots
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.Nat.Size

/-!
# Two coefficient lists for the coordinates of an unknown torsion point

For a root `x` of the input polynomial, let `y` satisfy the curve equation.
A cell represents `a(x) + b(x) y`. In every multiplication the equation
eliminates the square of `y` and dense division reduces both components.
Nothing is inverted in this algebra.

Each expression carries a cumulative charge. A stored result passed to the
next iteration is loaded at constant charge and its original charge is added
once by the caller. Within the fixed addition formulae repeated subexpressions
can be charged more than once.
-/

namespace ECSolve.TraceRead

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

structure Surface (K : Type*) [Field K] where
  W : Affine K
  g : List K
  hg : Dense.decode g ≠ 0

variable {K : Type*} [Field K]

namespace Surface

def width (S : Surface K) := S.g.length + 2

theorem width_bound (S : Surface K) : 2 ≤ S.width := Nat.le_add_left _ _

theorem degree_bound (S : Surface K) :
    (Dense.decode S.g).natDegree < S.width :=
  lt_of_lt_of_le ((natDegree_lt_iff_degree_lt S.hg).mpr (Dense.degree_lt_length S.g))
    (Nat.le_add_right _ _)

abbrev curve (S : Surface K) (L : Type*) [Field L] [Algebra K L] : Affine L :=
  (S.W.baseChange L).toAffine

end Surface

structure Sample (S : Surface K) (L : Type*) [Field L] [Algebra K L] where
  x : L
  y : L
  root : aeval x (Dense.decode S.g) = 0
  point : (S.curve L).Nonsingular x y

variable {S : Surface K} {L : Type*} [Field L] [Algebra K L]

namespace Sample

def pt (P : Sample S L) : (S.curve L).Point := Point.some P.x P.y P.point

theorem pt_ne (P : Sample S L) : P.pt ≠ 0 := Point.some_ne_zero P.point

theorem equation (P : Sample S L) : P.y ^ 2 =
    (P.x ^ 3 + algebraMap K L S.W.a₂ * P.x ^ 2 + algebraMap K L S.W.a₄ * P.x +
      algebraMap K L S.W.a₆) - (algebraMap K L S.W.a₁ * P.x + algebraMap K L S.W.a₃) * P.y := by
  have h := (equation_iff _ _).mp P.point.1
  rw [eq_sub_iff_add_eq, add_mul, ← add_assoc]
  exact h

def neg (P : Sample S L) : Sample S L :=
  ⟨P.x, (S.curve L).negY P.x P.y, P.root, (nonsingular_neg ..).mpr P.point⟩

theorem pt_neg (P : Sample S L) : P.neg.pt = -P.pt := rfl

theorem neg_ne (P : Sample S L) [DecidableEq L] (h : P.pt + P.pt ≠ 0) :
    P.y ≠ P.neg.y := fun he => h (Point.add_self_of_Y_eq he)

theorem lift [IsAlgClosed L] (hΔ : S.W.Δ ≠ 0) (x : L) (hx : aeval x (Dense.decode S.g) = 0) :
    ∃ P : Sample S L, P.x = x := by
  let V := S.curve L
  let b := V.a₁ * x + V.a₃
  let c := -(x ^ 3 + V.a₂ * x ^ 2 + V.a₄ * x + V.a₆)
  let f := C (1 : L) * X ^ 2 + C b * X + C c
  have hd : f.degree ≠ 0 := by
    rw [show f.degree = 2 from degree_quadratic one_ne_zero]
    norm_num
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root f hd
  have he : V.Equation x y := by
    rw [equation_iff']
    simp only [f, IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      one_mul, b, c, add_mul, ← add_assoc, ← sub_eq_add_neg] at hy
    exact hy
  have hV : V.Δ ≠ 0 := by
    change (S.W.map (algebraMap K L)).Δ ≠ 0
    rw [map_Δ]
    exact (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr hΔ
  exact ⟨⟨x, y, hx, (equation_iff_nonsingular_of_Δ_ne_zero hV).mp he⟩,rfl⟩

theorem exists_sample (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L]
    (hΔ : S.W.Δ ≠ 0) (hd : 0 < (Dense.decode S.g).natDegree) : Nonempty (Sample S L) := by
  obtain ⟨x,hx⟩ := exists_geometric_root L S.hg hd
  obtain ⟨P,_⟩ := lift hΔ x hx
  exact ⟨P⟩

end Sample

structure Cell (S : Surface K) where
  a : List K
  b : List K
  ha : a.length ≤ S.width
  hb : b.length ≤ S.width
  cost : ℕ

namespace Cell

def const (c : K) : Cell S := ⟨[c], [], (show 1 ≤ 2 by decide).trans S.width_bound,
  Nat.zero_le _, 3⟩

instance : Zero (Cell S) := ⟨const 0⟩
instance : One (Cell S) := ⟨const 1⟩

def varX : Cell S := ⟨[0,1], [], S.width_bound, Nat.zero_le _, 4⟩
def varY : Cell S := ⟨[], [1], Nat.zero_le _, (show 1 ≤ 2 by decide).trans S.width_bound, 3⟩

def load (p : Cell S) : Cell S := {p with cost := 1}
def charge (p : Cell S) (c : ℕ) : Cell S := {p with cost := p.cost + c}

def add (p q : Cell S) : Cell S :=
  let u := Dense.add p.a q.a
  let v := Dense.add p.b q.b
  ⟨u.val, v.val, (Dense.length_add _ _).le.trans (max_le p.ha q.ha),
    (Dense.length_add _ _).le.trans (max_le p.hb q.hb),
    p.cost + q.cost + u.cost + v.cost + 8⟩

def sub (p q : Cell S) : Cell S :=
  let u := Dense.sub p.a q.a
  let v := Dense.sub p.b q.b
  ⟨u.val, v.val, (Dense.length_sub _ _).le.trans (max_le p.ha q.ha),
    (Dense.length_sub _ _).le.trans (max_le p.hb q.hb),
    p.cost + q.cost + u.cost + v.cost + 8⟩

instance : Add (Cell S) := ⟨add⟩
instance : Sub (Cell S) := ⟨sub⟩

noncomputable def ev (P : Sample S L) (p : Cell S) : L :=
  aeval P.x (Dense.decode p.a) + aeval P.x (Dense.decode p.b) * P.y

@[simp] theorem ev_const (P : Sample S L) (a : K) : ev P (const a) = algebraMap K L a := by
  simp [ev, const]

@[simp] theorem ev_zero (P : Sample S L) : ev P 0 = 0 := by
  rw [show (0 : Cell S) = const 0 from rfl, ev_const, map_zero]

@[simp] theorem ev_one (P : Sample S L) : ev P 1 = 1 := by
  rw [show (1 : Cell S) = const 1 from rfl, ev_const, map_one]

@[simp] theorem ev_varX (P : Sample S L) : ev P varX = P.x := by simp [ev, varX]
@[simp] theorem ev_varY (P : Sample S L) : ev P varY = P.y := by simp [ev, varY]

@[simp] theorem ev_load (P : Sample S L) (p : Cell S) : ev P p.load = ev P p := rfl

@[simp] theorem ev_charge (P : Sample S L) (p : Cell S) (c : ℕ) :
    ev P (p.charge c) = ev P p := rfl

@[simp] theorem ev_add (P : Sample S L) (p q : Cell S) : ev P (p + q) = ev P p + ev P q := by
  change ev P (add p q) = _
  simp only [ev, add, Dense.decode_add, _root_.map_add]
  ring

@[simp] theorem ev_sub (P : Sample S L) (p q : Cell S) : ev P (p - q) = ev P p - ev P q := by
  change ev P (sub p q) = _
  simp only [ev, sub, Dense.decode_sub, _root_.map_sub]
  ring

variable [DecidableEq K]

def mul (p q : Cell S) : Cell S :=
  let ac := Dense.mul p.a q.a
  let bd := Dense.mul p.b q.b
  let ad := Dense.mul p.a q.b
  let bc := Dense.mul p.b q.a
  let r := Dense.mul bd.val [S.W.a₆, S.W.a₄, S.W.a₂, 1]
  let s := Dense.mul bd.val [S.W.a₃, S.W.a₁]
  let u := Dense.add ac.val r.val
  let t := Dense.add ad.val bc.val
  let v := Dense.sub t.val s.val
  let a := Dense.rem u.val S.g
  let b := Dense.rem v.val S.g
  ⟨a.val, b.val, (Dense.length_rem _ _ S.hg).trans S.degree_bound.le,
    (Dense.length_rem _ _ S.hg).trans S.degree_bound.le,
    p.cost + q.cost + ac.cost + bd.cost + ad.cost + bc.cost + r.cost + s.cost +
      u.cost + t.cost + v.cost + a.cost + b.cost + 45⟩

instance : Mul (Cell S) := ⟨mul⟩

theorem aeval_rem (P : Sample S L) (p : List K) :
    aeval P.x (Dense.decode (Dense.rem p S.g).val) = aeval P.x (Dense.decode p) := by
  rw [Dense.decode_rem, EuclideanDomain.mod_eq_sub_mul_div, _root_.map_sub,
    _root_.map_mul, P.root, zero_mul, sub_zero]

@[simp] theorem ev_mul (P : Sample S L) (p q : Cell S) : ev P (p * q) = ev P p * ev P q := by
  change ev P (mul p q) = _
  simp only [ev, mul, aeval_rem, Dense.decode_add, Dense.decode_mul, Dense.decode_sub,
    Dense.decode_cons, Dense.decode_nil, _root_.map_add, _root_.map_mul, _root_.map_sub,
    map_one, map_zero, aeval_X, aeval_C]
  linear_combination -(aeval P.x (Dense.decode p.b) * aeval P.x (Dense.decode q.b)) * P.equation

/-- Branch test for the zero value at all points of the fiber. -/
def test (p : Cell S) : Run Bool :=
  let u := Dense.vanishes S.g p.a
  let v := Dense.vanishes S.g p.b
  ⟨u.val && v.val, p.cost + u.cost + v.cost + 6⟩

theorem test_iff (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L] [DecidableEq L]
    (hΔ : S.W.Δ ≠ 0) (h₂ : ∀ P : Sample S L, P.pt + P.pt ≠ 0) (p : Cell S) :
    p.test.val = true ↔ ∀ P : Sample S L, ev P p = 0 := by
  simp only [test, Bool.and_eq_true, Dense.vanishes_iff L _ _ S.hg]
  constructor
  · rintro ⟨ha,hb⟩ P
    rw [ev, ha _ P.root, hb _ P.root, zero_mul, zero_add]
  intro h
  have hw (x : L) (hx : aeval x (Dense.decode S.g) = 0) :
      aeval x (Dense.decode p.a) = 0 ∧ aeval x (Dense.decode p.b) = 0 := by
    obtain ⟨P,rfl⟩ := Sample.lift hΔ x hx
    have hp := h P
    have hn := h P.neg
    have hz : aeval P.x (Dense.decode p.b) * (P.y - P.neg.y) = 0 := by
      rw [ev] at hp hn
      change aeval P.x (Dense.decode p.a) + aeval P.x (Dense.decode p.b) * P.neg.y = 0 at hn
      linear_combination hp - hn
    have hb := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (P.neg_ne (h₂ P)))
    rw [ev, hb, zero_mul, add_zero] at hp
    exact ⟨hp,hb⟩
  exact ⟨fun x hx => (hw x hx).1, fun x hx => (hw x hx).2⟩

end Cell
end ECSolve.TraceRead
