import ECSolve.Normalize

/-!
# A fixed field program for tangent normalization

Registers 0 through 7 initially contain a₁, a₂, a₃, a₄, xP, yP, xQ, yQ.
The j-th gate writes register 8+j and reads only earlier registers.
The constant coefficient of the curve is used by the correctness proof,
and no numerical evaluation of that coefficient is needed.
-/

namespace ECSolve.Normalize.Circuit
open WeierstrassCurve WeierstrassCurve.Affine

inductive Op
  | add | sub | mul | inv
  deriving DecidableEq, Repr

structure Gate where
  op : Op
  left : ℕ
  right : ℕ
  deriving DecidableEq, Repr

def code : List Gate :=
  [⟨.mul,4,0⟩,   -- 8
   ⟨.add,2,8⟩,
   ⟨.add,5,5⟩,
   ⟨.add,9,10⟩,  -- 11, vertical derivative
   ⟨.add,4,4⟩,
   ⟨.add,12,4⟩,  -- 13, three times the base abscissa
   ⟨.add,1,1⟩,
   ⟨.add,13,14⟩,
   ⟨.mul,15,4⟩,
   ⟨.add,16,3⟩,
   ⟨.mul,0,5⟩,
   ⟨.sub,17,18⟩, -- 19, tangent numerator
   ⟨.inv,11,11⟩,
   ⟨.mul,19,20⟩, -- 21, slope
   ⟨.add,0,21⟩,
   ⟨.add,22,21⟩, -- 23, new linear coefficient
   ⟨.mul,21,22⟩,
   ⟨.add,1,13⟩,
   ⟨.sub,25,24⟩, -- 26, new quadratic coefficient
   ⟨.sub,6,4⟩,   -- 27, marked abscissa
   ⟨.sub,7,5⟩,
   ⟨.mul,21,27⟩,
   ⟨.sub,28,29⟩] -- 30, marked ordinate

def valid : ℕ → List Gate → Bool
  | _,[] => true
  | i,g :: gs => decide (g.left < i ∧ g.right < i) && valid (i+1) gs

def count (op : Op) := code.countP fun g => decide (g.op = op)

theorem profile : valid 8 code = true ∧ code.length = 23 ∧
    count .add = 11 ∧ count .sub = 5 ∧ count .mul = 6 ∧ count .inv = 1 := by decide

variable {K : Type*} [Field K]

def Gate.eval (g : Gate) (v : ℕ → K) : K :=
  match g.op with
  | .add => v g.left + v g.right
  | .sub => v g.left - v g.right
  | .mul => v g.left * v g.right
  | .inv => (v g.left)⁻¹

def run : List Gate → ℕ → (ℕ → K) → (ℕ → K)
  | [],_,v => v
  | g :: gs,n,v =>
    let a := g.eval v
    run gs (n+1) (fun i => if i = n then a else v i)

def init (W : Affine K) (u v x y : K) : ℕ → K
  | 0 => W.a₁
  | 1 => W.a₂
  | 2 => W.a₃
  | 3 => W.a₄
  | 4 => u
  | 5 => v
  | 6 => x
  | 7 => y
  | _ => 0

def output (W : Affine K) (u v x y : K) : K × K × K × K × K :=
  let a := run code 8 (init W u v x y)
  (a 11,a 23,a 26,a 27,a 30)

theorem expand (W : Affine K) (u v x y : K) :
    output W u v x y =
      let a := W.a₃ + u * W.a₁ + (v+v)
      let k := (((u+u+u) + (W.a₂+W.a₂)) * u + W.a₄ - W.a₁*v) * a⁻¹
      (a,W.a₁+k+k,W.a₂+(u+u+u)-k*(W.a₁+k),x-u,y-v-k*(x-u)) := by
  rfl

theorem correct (W : Affine K) (u v x y : K) :
    output W u v x y =
      let T := tangent W u v
      let V := T.target W
      (V.a₃,V.a₁,V.a₂,T.X x,T.Y x y) := by
  have hn : ((u+u+u) + (W.a₂+W.a₂)) * u + W.a₄ - W.a₁*v =
      Shift.numerator W u v := by unfold Shift.numerator; ring
  have hd : W.a₃ + u * W.a₁ + (v+v) = Shift.denominator W u v := by
    unfold Shift.denominator negY
    ring
  rw [expand]
  simp only [hn,hd,← div_eq_mul_inv,Shift.target,tangent,Shift.X,Shift.Y,Prod.mk.injEq]
  have he : Shift.denominator W u v = W.a₃ + u*W.a₁ + 2*v := by rw [← hd]; ring
  exact ⟨he,by ring,by ring,trivial⟩

variable [DecidableEq K] {W : Affine K} {P Q : W.Point}

theorem safe_inverse (h : Ready P Q) :
    run (code.take 12) 8 (init W (xCoord P) (yCoord P) (xCoord Q) (yCoord Q)) 11 ≠ 0 := by
  change W.a₃ + xCoord P * W.a₁ + (yCoord P + yCoord P) ≠ 0
  rw [← two_mul]
  exact h.input.ha

theorem realizes (h : Ready P Q) :
    output W (xCoord P) (yCoord P) (xCoord Q) (yCoord Q) =
      (h.input.a,h.input.r,h.input.s,h.input.x,h.input.y) :=
  correct W _ _ _ _

end ECSolve.Normalize.Circuit
