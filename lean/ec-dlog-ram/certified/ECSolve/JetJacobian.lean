import ECSolve.Chart
import ECSolve.TraceReadDense

/-!
# A finite solver for the three scalar corrections

We evaluate the first variation on the three basis vectors. For each
requested coordinate we form two three by three determinants using six
products each. The nonsingularity proof uses the factorization already
proved for the marked chart. No determinant or linear solver from the
abstract matrix library runs in the program.
-/

namespace ECSolve.Jet

open Chart Matrix

/-- Arithmetic on one field register with the cost of producing it. -/
structure Scalar (L : Type*) where
  val : L
  cost : ℕ

namespace Scalar

variable {L : Type*}

def lit (x : L) : Scalar L := ⟨x,3⟩

variable [Field L]

instance : Add (Scalar L) := ⟨fun x y => ⟨x.val+y.val,x.cost+y.cost+4⟩⟩
instance : Sub (Scalar L) := ⟨fun x y => ⟨x.val-y.val,x.cost+y.cost+4⟩⟩
instance : Mul (Scalar L) := ⟨fun x y => ⟨x.val*y.val,x.cost+y.cost+4⟩⟩
instance : Div (Scalar L) := ⟨fun x y => ⟨x.val/y.val,x.cost+y.cost+5⟩⟩
instance : Neg (Scalar L) := ⟨fun x => ⟨-x.val,x.cost+3⟩⟩
instance : Inv (Scalar L) := ⟨fun x => ⟨x.val⁻¹,x.cost+3⟩⟩

def pow (x : Scalar L) : ℕ → Scalar L
  | 0 => lit 1
  | n+1 => pow x n * x

instance : Pow (Scalar L) ℕ := ⟨pow⟩

def num (L : Type*) [Field L] : ℕ → Scalar L
  | 0 => lit 0
  | n+1 => num L n + lit 1

omit [Field L] in
theorem val_lit (x : L) : (lit x).val = x := rfl
omit [Field L] in
theorem cost_lit (x : L) : (lit x).cost = 3 := rfl
theorem val_add (x y : Scalar L) : (x+y).val = x.val+y.val := rfl
theorem val_sub (x y : Scalar L) : (x-y).val = x.val-y.val := rfl
theorem val_mul (x y : Scalar L) : (x*y).val = x.val*y.val := rfl
theorem val_div (x y : Scalar L) : (x/y).val = x.val/y.val := rfl
theorem val_neg (x : Scalar L) : (-x).val = -x.val := rfl
theorem val_inv (x : Scalar L) : x⁻¹.val = x.val⁻¹ := rfl
theorem cost_add (x y : Scalar L) : (x+y).cost = x.cost+y.cost+4 := rfl
theorem cost_sub (x y : Scalar L) : (x-y).cost = x.cost+y.cost+4 := rfl
theorem cost_mul (x y : Scalar L) : (x*y).cost = x.cost+y.cost+4 := rfl
theorem cost_div (x y : Scalar L) : (x/y).cost = x.cost+y.cost+5 := rfl
theorem cost_neg (x : Scalar L) : (-x).cost = x.cost+3 := rfl
theorem cost_inv (x : Scalar L) : x⁻¹.cost = x.cost+3 := rfl

theorem val_pow (x : Scalar L) (i : ℕ) : (x^i).val = x.val^i := by
  change (pow x i).val = _
  induction i with
  | zero => simp [pow,lit]
  | succ i ih => rw [pow,val_mul,ih,pow_succ]

theorem cost_pow (x : Scalar L) (i : ℕ) : (x^i).cost = 3+i*(x.cost+4) := by
  change (pow x i).cost = _
  induction i with
  | zero => simp [pow,lit]
  | succ i ih => rw [pow,cost_mul,ih,Nat.succ_mul]; omega

theorem val_num (L : Type*) [Field L] (i : ℕ) : (num L i).val = i := by
  induction i with
  | zero => simp [num,lit]
  | succ i ih => rw [num,val_add,ih,Nat.cast_succ,val_lit]

theorem cost_num (L : Type*) [Field L] (i : ℕ) : (num L i).cost = 3+7*i := by
  induction i with
  | zero => simp [num,lit]
  | succ i ih => rw [num,cost_add,ih,cost_lit]; omega

/-- First variation at the origin. All powers are bounded by sixteen. -/
def variation (a : L) (j : ℕ) (v : Triple L) : Scalar L :=
  let x := lit a
  let d := fun i => lit (v i)
  let k := j*(j-1)/2
  let o := lit (1:L)
  let b := x^k * (o-x^j) / (o-x)^(j^2)
  (num L (j^2-1) * d 1 * x^k + num L k * x^(k-1)*d 0)*(o-x^j)
    + x^k * (-(num L j*x^(j-1)*d 0) + ((x^j)^2-(x^j)⁻¹)*d 2)
    - b * (num L (j^2)*(o-x)^(j^2-1)*(-d 0 + (x^2-x⁻¹)*d 2))

theorem val_variation (a : L) (j : ℕ) (v : Triple L) :
    (variation a j v).val = Chart.linear a j v := by
  simp only [variation,val_sub,val_add,val_mul,val_num,val_lit,val_pow,val_neg,
    val_inv,val_div,Chart.linear,Chart.initial,Chart.choose]

theorem cost_variation (a : L) (i : Fin 3) (v : Triple L) :
    (variation a (i.val+2) v).cost ≤ 4096 := by
  simp only [variation,cost_sub,cost_add,cost_mul,cost_num,cost_lit,cost_pow,cost_neg,
    cost_inv,cost_div]
  fin_cases i <;> decide

def entry (a : L) (i j : Fin 3) : Scalar L :=
  let q := variation a (i.val+2) (fun k => if k = j then 1 else 0)
  ⟨q.val,q.cost+96⟩

theorem val_entry {a : L} (h : Seed a) (i j : Fin 3) :
    (entry a i j).val = jac a i j := by
  have he : (fun k : Fin 3 => if k = j then (1:L) else 0) = Pi.single j 1 := by
    funext k
    simp [Pi.single_apply]
  simp only [entry,he,val_variation,jac_apply h.live h.unit,mulVec_single_one,col_apply]

theorem cost_entry (a : L) (i j : Fin 3) : (entry a i j).cost ≤ 4200 :=
  Nat.le_trans (Nat.add_le_add_right (cost_variation a i _) 96) (by decide)

def determinant (M : Fin 3 → Fin 3 → Scalar L) : Scalar L :=
  M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
  M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0

theorem val_determinant {M : Fin 3 → Fin 3 → Scalar L}
    {A : Matrix (Fin 3) (Fin 3) L} (h : ∀ i j, (M i j).val = A i j) :
    (determinant M).val = A.det := by
  simp only [determinant,val_add,val_sub,val_mul,h,det_fin_three]

theorem cost_determinant {M : Fin 3 → Fin 3 → Scalar L}
    (h : ∀ i j, (M i j).cost ≤ 4200) :
    (determinant M).cost ≤ 76000 := by
  simp only [determinant,cost_add,cost_sub,cost_mul]
  have := h 0 0
  have := h 0 1
  have := h 0 2
  have := h 1 0
  have := h 1 1
  have := h 1 2
  have := h 2 0
  have := h 2 1
  have := h 2 2
  omega

def replace (x : L) (b : Triple L) (k i j : Fin 3) :=
  if j = k then lit (b i) else entry x i j

def solve (x : L) (b : Triple L) (k : Fin 3) : Scalar L :=
  let q := determinant (replace x b k) / determinant (entry x)
  ⟨q.val,q.cost+256⟩

theorem cost_solve (x : L) (b : Triple L) (k : Fin 3) :
    (solve x b k).cost ≤ 160000 := by
  have hr : ∀ i j, (replace x b k i j).cost ≤ 4200 := by
    intro i j
    rw [replace]
    split
    · rw [cost_lit]; decide
    · exact cost_entry _ _ _
  have := cost_determinant hr
  have := cost_determinant (cost_entry x)
  simp only [solve,cost_div]
  omega

theorem val_solve {x : L} (hx : Seed x) (b : Triple L) (k : Fin 3) :
    (solve x b k).val = (jac x).cramer b k / (jac x).det := by
  have hr : ∀ i j, (replace x b k i j).val = (jac x).updateCol k b i j := by
    intro i j
    rw [replace,updateCol_apply]
    split
    · rfl
    · exact val_entry hx _ _
  simp only [solve,val_div,val_determinant hr,val_determinant (val_entry hx),cramer_apply]

theorem solves {x : L} (hx : Seed x) (b : Triple L) :
    jac x *ᵥ (fun i => (solve x b i).val) = b := by
  have hd : (jac x).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp
      (mulVec_surjective_iff_isUnit.mp hx.surj))
  have he : (fun i => (solve x b i).val) = (jac x).det⁻¹ • (jac x).cramer b := by
    funext i
    rw [val_solve hx,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  rw [he,mulVec_smul,mulVec_cramer,smul_smul,inv_mul_cancel₀ hd,one_smul]

theorem solve_eq {x : L} (hx : Seed x) {b d : Triple L}
    (h : jac x *ᵥ d = b) (i : Fin 3) : (solve x b i).val = d i := by
  have hinj := mulVec_injective_iff_isUnit.mpr (mulVec_surjective_iff_isUnit.mp hx.surj)
  exact congrFun (hinj ((solves hx b).trans h.symm)) i

end Scalar
end ECSolve.Jet
