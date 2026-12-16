import ECSolve.PaperGramRunLeaf

/-! Rational Schur recursion. The product of reciprocal pivots is
retained as a rational square until the final approximation. -/
namespace ECSolve.Gaussian.Gram.RatForm
open BinaryEC.Duplication
abbrev V (d : ℕ) := Fin d → ℚ
abbrev M (d : ℕ) := Fin d → V d
variable {d r : ℕ}

def pivotQ (A : M (d+1)) := A 0 0
def coeffQ (A : M (d+1)) : V d := fun i =>
  (A 0 i.succ + A i.succ 0) / (2 * pivotQ A)
def schurQ (A : M (d+1)) : M d := fun i j =>
  A i.succ j.succ - pivotQ A * coeffQ A i * coeffQ A j
def dualQ (p : ℚ) (l : V d) (U : M d) : M (d+1) :=
  Fin.cons (Fin.cons (1/p + ∑ i, ∑ j, U i j * l i * l j)
    (fun j => -∑ i, U i j * l i))
    (fun i => Fin.cons (-∑ j, U i j * l j) (U i))

/-- Materialize each Schur complement and inverse block once. -/
@[noinline] def materialMatrix (A : M d) : M d :=
  let v := Vector.ofFn fun i => Vector.ofFn (A i)
  fun i j => v[i.val][j.val]

@[simp] theorem materialMatrix_eq (A : M d) : materialMatrix A = A := by
  funext i j
  simp [materialMatrix]

def dualData : {d : ℕ} → M d → M d × ℚ
  | 0, A => (A,1)
  | _+1, A =>
    let z := dualData (materialMatrix (schurQ A))
    (materialMatrix (dualQ (pivotQ A) (coeffQ A) z.1),1 / pivotQ A * z.2)

noncomputable def period (A : M d) : Period d := fun i j => (A i j:ℂ)*Complex.I
noncomputable def vec (a : V d) : Vec d := fun i => a i
noncomputable def axes (B : Fin d → V r) : Fin d → Vec r := fun i => vec (B i)

theorem coeff_eq (A : M (d+1)) : coeff (period A) = vec (coeffQ A) := by
  funext i
  simp [coeff,period,coeffQ,pivot,pivotQ,vec]

theorem schur_eq (A : M (d+1)) : schur (period A) = period (schurQ A) := by
  funext i j
  rw [schur,coeff_eq]
  simp [period,vec,schurQ,pivot,pivotQ,sub_mul]

theorem dual_eq (p : ℚ) (l : V d) (U : M d) :
    dualBlock p (vec l) (period U) = period (dualQ p l U) := by
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [period,dualBlock,dualQ,sqdist,vec]

theorem inverse_eq (A : M d) :
    inversePeriod (period A) = period (dualData A).1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [inversePeriod,schur_eq,ih,coeff_eq,dualData]
    rw [show pivot (period A) = (pivotQ A:ℝ) by simp [pivot,pivotQ,period]]
    simp only [materialMatrix_eq]
    exact dual_eq _ _ _

theorem amplitude_eq (A : M d) (ht : PositiveImag (period A)) :
    0 ≤ (dualData A).2 ∧
      amplitude (period A) = (Real.sqrt ((dualData A).2:ℝ):ℂ) := by
  induction d with
  | zero => simp [amplitude,dualData]
  | succ d ih =>
    have hs := schur_pos ht
    rw [schur_eq] at hs
    obtain ⟨hn,he⟩ := ih (schurQ A) hs
    have hp : 0 < (pivotQ A:ℝ) := by simpa [pivot,pivotQ,period] using pivot_pos ht
    have hq : 0 < pivotQ A := by exact_mod_cast hp
    rw [dualData,amplitude,schur_eq,he,
      show pivot (period A) = (pivotQ A:ℝ) by simp [pivot,pivotQ,period]]
    simp only [materialMatrix_eq]
    constructor
    · positivity
    · push_cast
      rw [Real.sqrt_mul (by positivity),Real.sqrt_div (by positivity),Real.sqrt_one]
      push_cast
      rfl

def upperQ (d : ℕ) (i : Fin d) : V (d+d) :=
  Fin.append (fun j => if j = i then 1 else 0) 0

def lowerQ (C : M d) (i : Fin d) : V (d+d) :=
  Fin.append (fun j => -4 * C j i) (fun j => if j = i then 1 else 0)

def pullQ (T : M d) (A : Fin d → V r) (i j : Fin r) : ℚ :=
  ∑ k, ∑ l, T k l * A k i * A l j

def shearQ (T S C : M d) : M (d+d) := fun i j =>
  pullQ T (upperQ d) i j + pullQ S (lowerQ C) i j

def centerQ (C : M d) (a a' g : V d) :=
  Fin.append (a+a') (fun j => 4 * (∑ i, C i j * (a+a') i) + g j)

def linearQ (C : M d) (a a' f : V d) : V (d+d) := fun j =>
  (∑ i, f i * upperQ d i j) - ∑ i, (a-a') i * lowerQ C i j

theorem upper_eq (d : ℕ) : upper d = axes (upperQ d) := by
  funext i j
  cases j using Fin.addCases <;>
    simp only [upper,axes,vec,upperQ,Fin.append_left,Fin.append_right] <;> simp [apply_ite (Rat.cast : ℚ → ℝ)]

theorem lower_eq (C : M d) : lower (axes C) = axes (lowerQ C) := by
  funext i j
  cases j using Fin.addCases <;>
    simp only [lower,axes,vec,lowerQ,Fin.append_left,Fin.append_right] <;> simp [apply_ite (Rat.cast : ℚ → ℝ)]

theorem shear_eq (T S C : M d) :
    shear (period T) (period S) (axes C) = period (shearQ T S C) := by
  funext i j
  rw [shear,upper_eq,lower_eq]
  simp [shearQ,pull,pullQ,period,axes,vec]

theorem center_eq (C : M d) (a a' g : V d) :
    center (axes C) (vec a) (vec a') (vec g) = vec (centerQ C a a' g) := by
  funext j
  cases j using Fin.addCases <;>
    simp only [center,centerQ,vec,Fin.append_left,Fin.append_right] <;>
    simp [freq,axes,vec]

theorem linear_eq (C : M d) (a a' f : V d) :
    linear (axes C) (vec a) (vec a') (vec f) = vec (linearQ C a a' f) := by
  funext j
  rw [linear,upper_eq,lower_eq]
  simp [linearQ,axes,vec,transposeApply]

structure Input (r : ℕ) where
  form : M r
  a : V r
  w : V r
  amp : ℚ
  phase : ℚ

noncomputable def Input.factor (Y : Input r) : ℂ :=
  (Real.sqrt Y.amp:ℂ) * wave Y.phase

def twiceQ (T : M d) : M d := fun i j => 2 * T i j

theorem twice_eq (T : M d) : scale 2 (period T) = period (twiceQ T) := by
  funext i j
  simp [scale,period,twiceQ,mul_assoc]

def pack (A C : M d) (a a' f g : V d) (c : ℚ) : Input (d+d) :=
  let t := twiceQ A
  let z := dualData t
  ⟨shearQ t z.1 C,centerQ C a a' g,linearQ C a a' f,z.2,
    c + ∑ i, f i * (a+a') i⟩

theorem pack_period (A C : M d) (a a' f g : V d) (c : ℚ) :
    gramPeriod (period A) (axes C) = period (pack A C a a' f g c).form := by
  rw [gramPeriod,twice_eq,inverse_eq,shear_eq]; rfl

theorem pack_factor (A C : M d) (ht : PositiveImag (period A))
    (a a' f g : V d) (c : ℚ) :
    gramFactor (period A) (vec a) (vec a') (vec f) c = (pack A C a a' f g c).factor := by
  have h2 : PositiveImag (period (twiceQ A)) := by
    rw [← twice_eq]
    simpa using ht.scaled (by norm_num : (0:ℝ)<2)
  rw [gramFactor,twice_eq,(amplitude_eq _ h2).2]
  simp [pack,Input.factor,dot,vec]

end ECSolve.Gaussian.Gram.RatForm
