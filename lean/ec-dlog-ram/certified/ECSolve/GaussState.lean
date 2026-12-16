import ECSolve.GaussFrame

/-!
# Rational transport of the center, frequency and scalar phase

The program saves the transformations once in reverse chronological
order. The same list acts on every sample of every rectangle in its
plan. Each step materializes the changed vectors.
-/

namespace ECSolve.Gauss
open BinaryEC BinaryEC.ThetaBox BinaryEC.ThetaPoisson BinaryEC.Poisson Matrix

variable {d : ℕ}

noncomputable def lift (v : Ax d → ℚ) : Ax d → ℝ := fun i => (v i:ℝ)

@[simp] theorem lift_zero : lift (0 : Ax d → ℚ) = 0 := by
  funext i
  simp [lift]

@[simp] theorem lift_add (v w : Ax d → ℚ) :
    lift (v+w) = lift v + lift w := by
  funext i
  simp [lift]

@[simp] theorem lift_sub (v w : Ax d → ℚ) :
    lift (v-w) = lift v - lift w := by
  funext i
  simp [lift]

@[simp] theorem lift_dot (v w : Ax d → ℚ) :
    ((v ⬝ᵥ w:ℚ):ℝ) = lift v ⬝ᵥ lift w := by
  simp [dotProduct,lift]

@[simp] theorem lift_mul (A : RatMat d) (v : Ax d → ℚ) :
    lift (A *ᵥ v) = realify A *ᵥ lift v := by
  funext i
  simp [lift,realify,mulVec,dotProduct]

@[simp] theorem lift_phase (A : RatMat d) (w v : Ax d → ℚ) :
    ((phase A w v:ℚ):ℝ) = phase (realify A) (lift w) (lift v) := by
  simp [phase]

structure QPoint (d : ℕ) where
  a : Ax d → ℚ
  w : Ax d → ℚ
  φ : ℚ

namespace QPoint

noncomputable def value (p : QPoint d) : State (Ax d) :=
  ⟨lift p.a,lift p.w,p.φ⟩

def start (T : Table d) (l a : Ax d → ℚ) : QPoint d :=
  ⟨vec a,vec (l + Table.real T *ᵥ a),phase (Table.real T) l a⟩

theorem start_val (T : Table d) (l a : Ax d → ℚ) :
    value (start T l a) = startState (Table.value T) (lift l) (lift a) := by
  simp only [value,start,startState,vec_eq,lift_add,lift_mul,lift_phase,Table.real_val]

def basis (S : Basis d) (p : QPoint d) : QPoint d :=
  ⟨vec (integerMat S.W *ᵥ p.a),vec ((integerMat S.U)ᵀ *ᵥ p.w),p.φ⟩

theorem basis_val {S : Basis d} (h : S.Valid) (p : QPoint d) :
    value (basis S p) = moveBasis S.U (value p) := by
  have he : realify (integerMat S.U)ᵀ = (realMat S.U)ᵀ := by
    rw [← realify_integer S.U]
    rfl
  simp only [value,basis,moveBasis,vec_eq,lift_mul,he,realify_integer,h.2,real_inverse S.U h.1]

def shift (H : ZMat d) (p : QPoint d) : QPoint d :=
  let X := integerMat H
  let t := vec (X *ᵥ p.a)
  ⟨p.a,vec (p.w + (2:ℚ)⁻¹ • X.diag - t),
    p.φ + (X.diag ⬝ᵥ p.a - p.a ⬝ᵥ t)/2⟩

theorem shift_val (H : ZMat d) (p : QPoint d) :
    value (shift H p) = moveShift H (value p) := by
  have he : lift ((2:ℚ)⁻¹ • (integerMat H).diag) = (2:ℝ)⁻¹ • (realMat H).diag := by
    funext i
    simp [lift,integerMat,realMat]
  have hf : lift (integerMat H).diag = (realMat H).diag := by
    rw [← realify_integer H]
    rfl
  simp only [shift,value,moveShift,shifted,offset,vec_eq,lift_sub,lift_add,he,lift_mul,
    realify_integer,Rat.cast_add,Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat,lift_dot,hf]

def rotate (p : QPoint d) : QPoint d :=
  let i : Ax d := .inl ()
  ⟨vec (pair (p.w i) fun j => p.a (.inr j)),vec (pair (-p.a i) fun j => p.w (.inr j)),
    p.φ-p.a i*p.w i⟩

theorem rotate_val (p : QPoint d) :
    value (rotate p) = turn (value p) := by
  simp only [value,rotate,turn,blockState,vec_eq,Rat.cast_sub,Rat.cast_mul]
  congr 1
  · funext i
    cases i <;> rfl
  · funext i
    cases i with
    | inl => exact Rat.cast_neg _
    | inr => rfl

def delta (p : QPoint d) (y : Ax d → ℤ) : Ax d → ℚ :=
  (fun i => (y i:ℚ)) - p.a

theorem delta_val (p : QPoint d) (y : Ax d → ℤ) :
    lift (delta p y) = realIndex y - (value p).a := by
  funext i
  simp [delta,lift,value,realIndex]

def angleAt (T : Table d) (p : QPoint d) (y : Ax d → ℤ) : ℚ :=
  p.φ + phase (Table.real T) p.w (delta p y)

theorem angle_val (T : Table d) (p : QPoint d) (y : Ax d → ℤ) :
    (angleAt T p y:ℝ) = angle (Table.value T) (value p) y := by
  rw [angleAt,angle,Rat.cast_add,lift_phase,Table.real_val,delta_val]
  rfl

def ellAt (T : Table d) (p : QPoint d) (y : Ax d → ℤ) : ℚ :=
  delta p y ⬝ᵥ Table.imag T *ᵥ delta p y

theorem ell_val (T : Table d) (p : QPoint d) (y : Ax d → ℤ) :
    (ellAt T p y:ℝ) = ell (Table.value T) (value p) y := by
  rw [ellAt,ell,qform,Table.imag_val,lift_dot,lift_mul,delta_val]

def exponentAt (T : Table d) (p₀ p : QPoint d) (y : Ax d → ℤ) (g : ℚ) : Cq :=
  (-ellAt T p y - g,2*(angleAt T p y - angleAt T p₀ y))

theorem exponent_val (T : Table d) (p₀ p : QPoint d) (y : Ax d → ℤ) (g : ℚ) :
    Cq.value (exponentAt T p₀ p y g) =
      exponent (Table.value T) (value p₀) (value p) y g := by
  rw [exponent,← ell_val,← angle_val,← angle_val]
  simp [Cq.value,exponentAt]

end QPoint

inductive Move (d : ℕ)
  | basis (S : Basis d)
  | shift (H : ZMat d)
  | rotate

namespace Move

def apply : Move d → QPoint d → QPoint d
  | .basis S => QPoint.basis S
  | .shift H => QPoint.shift H
  | .rotate => QPoint.rotate

noncomputable def act : Move d → State (Ax d) → State (Ax d)
  | .basis S => moveBasis S.U
  | .shift H => moveShift H
  | .rotate => turn

def Valid : Move d → Prop
  | .basis S => S.Valid
  | .shift _ | .rotate => True

theorem apply_val {m : Move d} (hm : Valid m) (p : QPoint d) :
    QPoint.value (apply m p) = act m (QPoint.value p) := by
  cases m with
  | basis S => exact QPoint.basis_val hm _
  | shift H => exact QPoint.shift_val _ _
  | rotate => exact QPoint.rotate_val _

end Move

def push (path : List (Move d)) (p : QPoint d) : QPoint d :=
  path.foldr Move.apply p

noncomputable def action (path : List (Move d)) (p : State (Ax d)) : State (Ax d) :=
  path.foldr Move.act p

theorem push_val {path : List (Move d)} (h : ∀ m ∈ path, Move.Valid m) (p : QPoint d) :
    QPoint.value (push path p) = action path (QPoint.value p) := by
  induction path with
  | nil => rfl
  | cons m xs ih =>
    change QPoint.value (Move.apply m (push xs p)) = Move.act m (action xs _)
    rw [Move.apply_val (h m List.mem_cons_self),ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

end ECSolve.Gauss
