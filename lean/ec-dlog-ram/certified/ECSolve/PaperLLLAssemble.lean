import ECSolve.PaperLLLSquarePositive

/-! Assembly of Gaussian sums from rational affine squares and a
general quadratic phase. The input phase matrix need not be symmetric. -/
namespace ECSolve.Gaussian.Gram.RatForm
open BinaryEC.Duplication Finset
variable {d n : ℕ}

structure Aff (d : ℕ) where
  a : V d
  b : ℚ

namespace Aff
variable (u v : Aff d)

noncomputable def eval (x : Vec d) := dot (vec u.a) x + u.b

def const (b : ℚ) : Aff d := ⟨0,b⟩
def coord (i : Fin d) : Aff d := ⟨fun j => if j = i then 1 else 0,0⟩
def add : Aff d := ⟨u.a+v.a,u.b+v.b⟩
def scale (c : ℚ) : Aff d := ⟨fun i => c*u.a i,c*u.b⟩
def sum (f : Fin n → Aff d) : Aff d := ⟨fun i => ∑ j, (f j).a i,∑ j, (f j).b⟩

@[simp] theorem eval_const (b : ℚ) (x : Vec d) : (const b).eval x = b := by
  simp [eval,const,dot,vec]

@[simp] theorem eval_coord (i : Fin d) (x : Vec d) : (coord i).eval x = x i := by
  simp [eval,coord,dot,vec,apply_ite (Rat.cast : ℚ → ℝ),ite_mul]

@[simp] theorem eval_add (x : Vec d) : (u.add v).eval x = u.eval x + v.eval x := by
  simp [eval,add,dot,vec,add_mul,sum_add_distrib]
  ring

@[simp] theorem eval_scale (c : ℚ) (x : Vec d) : (u.scale c).eval x = c*u.eval x := by
  simp [eval,scale,dot,vec,mul_assoc,mul_sum,mul_add]

@[simp] theorem eval_sum (f : Fin n → Aff d) (x : Vec d) :
    (sum f).eval x = ∑ i, (f i).eval x := by
  simp only [sum,eval,dot,vec,Rat.cast_sum,sum_mul,sum_add_distrib]
  rw [sum_comm]

end Aff

structure Quad (d : ℕ) where
  A : M d
  b : V d
  c : ℚ

namespace Quad
variable (P Q : Quad d)

noncomputable def eval (x : Vec d) := parent (axes P.A) (vec P.b) P.c x

def affine (u : Aff d) : Quad d := ⟨0,u.a,u.b⟩

def product (u v : Aff d) : Quad d :=
  ⟨fun i j => u.a i * v.a j,fun i => u.b*v.a i + v.b*u.a i,u.b*v.b⟩

def add : Quad d := ⟨P.A+Q.A,P.b+Q.b,P.c+Q.c⟩
def scale (c : ℚ) : Quad d := ⟨fun i j => c*P.A i j,fun i => c*P.b i,c*P.c⟩
def sum (f : Fin n → Quad d) : Quad d :=
  ⟨fun i j => ∑ l, (f l).A i j,fun i => ∑ l, (f l).b i,∑ l, (f l).c⟩

def symm : Quad d := ⟨fun i j => (P.A i j + P.A j i)/2,P.b,P.c⟩

@[simp] theorem eval_affine (u : Aff d) (x : Vec d) : (affine u).eval x = u.eval x := by
  simp [affine,eval,Aff.eval,parent,bil,axes,vec]

@[simp] theorem eval_product (u v : Aff d) (x : Vec d) :
    (product u v).eval x = u.eval x * v.eval x := by
  have hb : bil (axes (product u v).A) x x = dot (vec u.a) x * dot (vec v.a) x := by
    simp only [bil,dot,axes,vec,product,Rat.cast_mul,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [eval,parent,hb]
  simp [product,Aff.eval,dot,vec,mul_assoc,add_mul,sum_add_distrib,← mul_sum]
  ring

@[simp] theorem eval_add (x : Vec d) : (P.add Q).eval x = P.eval x + Q.eval x := by
  simp [eval,add,parent,bil,axes,vec,dot,add_mul,sum_add_distrib]
  ring

@[simp] theorem eval_scale (c : ℚ) (x : Vec d) : (P.scale c).eval x = c*P.eval x := by
  simp [eval,scale,parent,bil,axes,vec,dot,mul_assoc,mul_sum,mul_add]

@[simp] theorem eval_sum (f : Fin n → Quad d) (x : Vec d) :
    (sum f).eval x = ∑ i, (f i).eval x := by
  simp only [sum,eval,parent,bil,axes,dot,vec,Rat.cast_sum,sum_mul,sum_add_distrib]
  congr 2
  · rw [sum_comm (s := (univ : Finset (Fin n)))]
    exact sum_congr rfl fun i _ => sum_comm
  · rw [sum_comm]

theorem symm_eq (i j) : P.symm.A i j = P.symm.A j i := by simp [symm,add_comm]

@[simp] theorem eval_symm (x : Vec d) : P.symm.eval x = P.eval x := by
  suffices bil (axes P.symm.A) x x = bil (axes P.A) x x by
    rw [eval,eval,parent,parent,this]
    rfl
  let z (i j) := (P.A i j:ℝ) * x i * x j
  calc
    _ = ∑ i, ∑ j, (z i j / 2 + z j i / 2) := by
      unfold bil
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [axes,vec,symm,z,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
      ring
    _ = _ := by
      simp only [sum_add_distrib,← sum_div]
      rw [sum_comm (f := fun i j => z j i)]
      change _ = ∑ i, ∑ j, z i j
      ring
end Quad

structure Squares (d n : ℕ) where
  weight : Fin n → ℚ
  form : Fin n → Aff d

namespace Squares
variable (S : Squares d n) (Q : Quad d)

def polynomial := Quad.sum fun i =>
  (Quad.product (S.form i) (S.form i)).scale (S.weight i)

def assemble : PolyInput d :=
  let P := S.polynomial
  ⟨P.A,P.b,P.c,Q.symm.A,Q.b,Q.c⟩

noncomputable def energy (x : Vec d) := ∑ i, (S.weight i:ℝ) * ((S.form i).eval x)^2
noncomputable def value := ∑' x : BinaryEC.Duplication.Lattice d,
  decay (S.energy (embed x)) * wave (Q.eval (embed x))

theorem assemble_G (x : Vec d) : (S.assemble Q).G x = S.energy x := by
  change S.polynomial.eval x = _
  simp [polynomial,energy,sq]

theorem assemble_Q (x : Vec d) : (S.assemble Q).Q x = Q.eval x := Q.eval_symm x

theorem nonneg (h : ∀ i, 0 ≤ S.weight i) (x : Vec d) : 0 ≤ (S.assemble Q).G x := by
  rw [assemble_G,energy]
  exact sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast h i) (sq_nonneg _)

theorem value_eq : (S.assemble Q).value = S.value Q := by
  simp only [PolyInput.value,value,assemble_G,assemble_Q]

theorem positive (hs : Summable fun x : BinaryEC.Duplication.Lattice d =>
    ‖decay (S.energy (embed x))‖) : PositiveImag (period (S.assemble Q).A) := by
  apply PolyInput.positive_of_summable
  simpa only [assemble_G] using hs

def evaluate (t : ℕ) := (S.assemble Q).evaluate t

theorem evaluate_error (t : ℕ) (h : ∀ i, 0 ≤ S.weight i)
    (hs : Summable fun x : BinaryEC.Duplication.Lattice d => ‖decay (S.energy (embed x))‖) :
    ‖toC (S.evaluate Q t) - S.value Q‖ ≤ 1/(2:ℝ)^t := by
  rw [← value_eq]
  exact (S.assemble Q).evaluate_error t (S.positive Q hs) Q.symm_eq (S.nonneg Q h)
end Squares
end ECSolve.Gaussian.Gram.RatForm
