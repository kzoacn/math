import ECSolve.GaussPhase

/-!
# Exact rational periods

Each update evaluates a finite table of complex rationals. The real and
imaginary parts are kept separately in the integer change of basis.
The Schur complement uses complex division at a single pivot.
-/

namespace ECSolve.Gauss
open BinaryEC BinaryEC.ThetaBox BinaryEC.ThetaPoisson BinaryEC.Poisson Matrix

abbrev Cq := ℚ × ℚ

namespace Cq

noncomputable def value (z : Cq) : ℂ := (z.1:ℂ) + (z.2:ℂ) * Complex.I

theorem embed (z : Cq) : Moment.embed (embedPair z) = value z := pair_formula z

@[simp] theorem re (z : Cq) : (value z).re = (z.1 : ℝ) := by simp [value]
@[simp] theorem im (z : Cq) : (value z).im = (z.2 : ℝ) := by simp [value]

def prod (z w : Cq) : Cq :=
  (z.1*w.1-z.2*w.2, z.1*w.2+z.2*w.1)

def quotient (z w : Cq) : Cq :=
  let D := w.1*w.1 + w.2*w.2
  ((z.1*w.1 + z.2*w.2)/D, (z.2*w.1 - z.1*w.2)/D)

theorem prod_val (z w : Cq) : value (prod z w) = value z * value w := by
  apply Complex.ext <;> simp [prod,Complex.mul_re,Complex.mul_im]

theorem quotient_val (z w : Cq) : value (quotient z w) = value z / value w := by
  apply Complex.ext <;> simp [quotient,Complex.div_re,Complex.div_im,Complex.normSq_apply,
    add_div,sub_div]

theorem sub_val (z w : Cq) : value (z-w) = value z - value w := by
  apply Complex.ext <;> simp

@[simp] theorem one : value (1,0) = 1 := by simp [value]
@[simp] theorem neg_one : value (-1,0) = -1 := by simp [value]

end Cq

variable {d : ℕ}

/-- A fixed, executable order for the axes in each lattice search. -/
def order (d : ℕ) : Fin (Fintype.card (Ax d)) ≃ Ax d :=
  (finCongr axes_card).trans (headEquiv d)

theorem order_zero : order d ⟨0,Fintype.card_pos⟩ = .inl () := rfl

@[noinline] def vec {α : Type*} (x : Ax d → α) : Ax d → α :=
  let t := Vector.ofFn (x ∘ order d)
  fun i => t[((order d).symm i).val]

@[simp] theorem vec_eq {α : Type*} (x : Ax d → α) : vec x = x := by
  funext i
  simp [vec]

@[noinline] def tab {α : Type*} (M : Matrix (Ax d) (Ax d) α) : Matrix (Ax d) (Ax d) α :=
  Matrix.of (vec fun i => vec (M i))

@[simp] theorem tab_eq {α : Type*} (M : Matrix (Ax d) (Ax d) α) : tab M = M := by
  simp [tab]
  rfl

abbrev ZMat (d : ℕ) := Matrix (Ax d) (Ax d) ℤ
abbrev RatMat (d : ℕ) := Matrix (Ax d) (Ax d) ℚ
abbrev Table (d : ℕ) := Matrix (Ax d) (Ax d) Cq

def integerMat (M : ZMat d) : RatMat d := M.map (Int.castRingHom ℚ)

noncomputable def realify (M : RatMat d) : Matrix (Ax d) (Ax d) ℝ :=
  M.map (Rat.castHom ℝ)

@[simp] theorem realify_integer (M : ZMat d) :
    realify (integerMat M) = realMat M := by
  ext i j
  simp [realify,integerMat,realMat]

@[simp] theorem realify_mul (A B : RatMat d) :
    realify (A * B) = realify A * realify B := by
  exact Matrix.map_mul

namespace Table

noncomputable def value (M : Table d) : Full (Fin d) := M.map Cq.value

def real (M : Table d) : RatMat d := M.map Prod.fst
def imag (M : Table d) : RatMat d := M.map Prod.snd

@[simp] theorem real_val (M : Table d) : (value M).map Complex.re = realify (real M) := by
  ext i j
  simp [realify,real,value]

@[simp] theorem imag_val (M : Table d) : imPart (value M) = realify (imag M) := by
  ext i j
  simp [realify,imag,value,imPart]

def first (A : ZMat d) (m : ℕ) (b u : Ax d → ℕ) : Table d :=
  tab (Matrix.of fun i j => ((A i j:ℚ)/m,if i=j then ((u j:ℚ)/b j)^2 else 0))

theorem first_val (A : ZMat d) (m : ℕ) (b u : Ax d → ℕ) :
    value (first A m b u) = initial A m b u := by
  ext i j
  apply Complex.ext
  · simpa only [first,tab_eq,value,Matrix.map_apply,Matrix.of_apply,Cq.re,Rat.cast_div,
      Rat.cast_intCast,Rat.cast_natCast] using (initial_entry A m b u i j).1.symm
  · rw [(initial_entry A m b u i j).2]
    by_cases h : i = j <;> simp [first,value,h]

def change (U : ZMat d) (V : RatMat d) : RatMat d :=
  let U' := integerMat U
  tab (tab (U'ᵀ * V) * U')

theorem change_val (U : ZMat d) (V : RatMat d) :
    realify (change U V) = congruence (realify V) U := by
  have he : realify (integerMat U)ᵀ = (realMat U)ᵀ := by
    rw [← realify_integer U]
    rfl
  simp only [change,tab_eq,realify_mul,he,realify_integer,congruence]

def basis (U : ZMat d) (T : Table d) : Table d :=
  let R := change U (real T)
  let S := change U (imag T)
  tab (Matrix.of fun i j => (R i j,S i j))

theorem basis_val (U : ZMat d) (T : Table d) :
    value (basis U T) = (complexMat U)ᵀ * value T * complexMat U := by
  have hi := im_congruence (value T) U
  have hr : ((complexMat U)ᵀ * value T * complexMat U).map Complex.re =
      congruence ((value T).map Complex.re) U := by
    ext i j
    simp only [Matrix.map_apply,Matrix.mul_apply,transpose_apply,complex_entry,
      Complex.re_sum,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
      zero_mul,mul_zero,sub_zero,congruence,realMat]
    rfl
  have hr' : (value (basis U T)).map Complex.re =
      ((complexMat U)ᵀ * value T * complexMat U).map Complex.re := by
    rw [hr,real_val,real_val]
    simp only [basis,tab_eq]
    exact change_val U (real T)
  have hi' : imPart (value (basis U T)) =
      imPart ((complexMat U)ᵀ * value T * complexMat U) := by
    rw [hi,imag_val,imag_val]
    simp only [basis,tab_eq]
    exact change_val U (imag T)
  ext i j
  apply Complex.ext
  · exact congrArg (fun V => V i j) hr'
  · exact congrArg (fun V => V i j) hi'

def translation (T : Table d) : ZMat d :=
  tab (Matrix.of fun i j => round (T i j).1)

theorem translation_val (T : Table d) : translation T = centerMatrix (value T) := by
  ext i j
  simp only [translation,tab_eq,centerMatrix,Matrix.of_apply,value,Matrix.map_apply,
    Cq.re,round_eq]
  rw [← Rat.floor_cast (α:=ℝ) ((T i j).1 + 1 / 2)]
  push_cast
  rfl

def shift (T : Table d) (H : ZMat d) : Table d :=
  tab (Matrix.of fun i j => T i j - ((H i j:ℚ),0))

theorem shift_val (T : Table d) (H : ZMat d) :
    value (shift T H) = value T - complexMat H := by
  ext i j
  simp [value,shift,complex_entry,Cq.value]
  ring

theorem recenter_val (T : Table d) :
    value (shift T (translation T)) = recenter (value T) := by
  rw [shift_val,translation_val,recenter]

def head (T : Table d) : Cq := T (.inl ()) (.inl ())
def tail (T : Table d) (i : Fin d) : Cq := T (.inr i) (.inl ())
def block (T : Table d) : Matrix (Fin d) (Fin d) Cq :=
  T.submatrix Sum.inr Sum.inr

theorem decomp (T : Table d) (hs : (value T)ᵀ = value T) :
    value T = period (Cq.value (head T)) (Cq.value ∘ tail T)
      ((block T).map Cq.value) := by
  ext i j : 1
  cases i <;> cases j
  · rfl
  · rename_i j
    exact (congrArg (fun V => V (.inl ()) (.inr j)) hs).symm
  · rfl
  · rfl

def rotate (T : Table d) : Table d :=
  let z := head T
  let t := tail T
  tab (period (Cq.quotient (-1,0) z) (fun i => Cq.quotient (t i) z)
    (Matrix.of fun i j => block T i j - Cq.quotient (Cq.prod (t i) (t j)) z))

theorem rotate_val (T : Table d) :
    value (rotate T) = after (Cq.value (head T)) (Cq.value ∘ tail T)
      ((block T).map Cq.value) := by
  rw [rotate,tab_eq]
  ext i j : 1
  cases i <;> cases j <;>
    simp [value,after,period,schur,Cq.quotient_val,Cq.prod_val,Cq.sub_val]

theorem head_im (T : Table d) : pivot (value T) = ((head T).2:ℝ) :=
  Cq.im (head T)

theorem stop (T : Table d) :
    1/2 ≤ (head T).2 ↔ 1/2 ≤ pivot (value T) := by
  rw [head_im]
  rw [← Rat.cast_le (K:=ℝ)]
  push_cast
  rfl

end Table

end ECSolve.Gauss
