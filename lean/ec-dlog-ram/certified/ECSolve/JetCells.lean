import ECSolve.TraceReadDenseCost
import ECIdentity.Flatten

/-!
# Arithmetic of finite coefficient lists

Precision `K` includes the constant through degree `K`. Each cell has at
most `K+1` coefficients in increasing order. All executable operations
use field operations and finite data. The power series and polynomial
interpretations appear only in specifications.

The cost unit is the one used in `TraceRead.Dense`. A cell carries the
cost of producing its list, which is added by consumers. For sharing,
`reg` reads an existing cell and `charge` pays for its construction once.
-/

namespace ECSolve.Jet

open ECSolve.TraceRead PowerSeries ECIdentity.Uniqueness ECIdentity.TateAddition

variable {L : Type*} {K n m : ℕ}

structure Cell (L : Type*) (K : ℕ) where
  val : List L
  cost : ℕ
  small : val.length ≤ K+1

/-- Common upper bound on one truncated addition, multiplication or read. -/
def rate (K : ℕ) := 512 * (K+1)^2

theorem rate_linear (K : ℕ) : 200*(K+1) ≤ rate K := by
  unfold rate
  nlinarith

theorem rate_base (K : ℕ) : 100 ≤ rate K := by
  have := rate_linear K
  omega

namespace Cell

def out (x : Cell L K) : Run (List L) := ⟨x.val,x.cost⟩

def reg (x : Cell L K) : Cell L K := { x with cost := 1 }

def charge (x : Cell L K) (c : ℕ) : Cell L K := { x with cost := x.cost + c }

def load (K : ℕ) (p : List L) : Cell L K :=
  let r := Dense.keep p (K+1)
  ⟨r.val, r.cost + 2, Dense.length_keep _ _⟩

def lit (K : ℕ) (a : L) : Cell L K := ⟨[a], 3, Nat.succ_le_succ (Nat.zero_le _)⟩

def Bound (x : Cell L K) (b : ℕ) := x.cost ≤ b * rate K

theorem Bound.weaken {x : Cell L K} (h : x.Bound n) (hn : n ≤ m) : x.Bound m :=
  Nat.le_trans h (Nat.mul_le_mul_right _ hn)

theorem bound_reg (x : Cell L K) : x.reg.Bound 1 := by
  change 1 ≤ 1 * rate K
  have := rate_base K
  omega

theorem Bound.charge {x : Cell L K} (hx : x.Bound n) {c : ℕ} (hc : c ≤ m * rate K) :
    (x.charge c).Bound (n+m) := by
  unfold Bound
  rw [Nat.add_mul]
  exact Nat.add_le_add hx hc

theorem bound_load (K : ℕ) (p : List L) : (load K p).Bound 1 := by
  change (Dense.keep p (K+1)).cost + 2 ≤ 1 * rate K
  have := Dense.cost_keep p (K+1)
  have := rate_linear K
  omega

theorem bound_lit (K : ℕ) (a : L) : (lit K a).Bound 1 := by
  change 3 ≤ 1 * rate K
  have := rate_base K
  omega

variable [Field L]

def add (x y : Cell L K) : Cell L K :=
  let r := Dense.add x.val y.val
  ⟨r.val, x.cost + y.cost + (r.cost + 5), by
    rw [Dense.length_add]
    exact max_le x.small y.small⟩

def sub (x y : Cell L K) : Cell L K :=
  let r := Dense.sub x.val y.val
  ⟨r.val, x.cost + y.cost + (r.cost + 5), by
    rw [Dense.length_sub]
    exact max_le x.small y.small⟩

def mul (x y : Cell L K) : Cell L K :=
  let r := Dense.mul x.val y.val
  let q := Dense.keep r.val (K+1)
  ⟨q.val, x.cost + y.cost + (r.cost + q.cost + 8), Dense.length_keep _ _⟩

def read (x : Cell L K) (i : ℕ) : Run L :=
  let r := Dense.read x.val i
  ⟨r.val, x.cost + (r.cost + 3)⟩

def pow (x : Cell L K) : ℕ → Cell L K
  | 0 => lit K 1
  | n+1 => (pow x n).mul x

/-- Form the coefficient in the prime subfield using additions. -/
def numeral (L : Type*) [Field L] (K : ℕ) : ℕ → Cell L K
  | 0 => lit K 0
  | n+1 => (numeral L K n).add (lit K 1)

def total (f : ℕ → Cell L K) : ℕ → Cell L K
  | 0 => lit K 0
  | n+1 => (total f n).add (f n)

/-- The monomial `c * X^n` stored in ascending order. -/
def monomial (K n : ℕ) (c : L) : Cell L K :=
  ((load K [0,1]).pow n).mul (lit K c)

variable {x y : Cell L K} {f g : L⟦X⟧}

theorem Bound.add (hx : x.Bound n) (hy : y.Bound m) :
    (x.add y).Bound (n+m+1) := by
  unfold Bound
  rw [Nat.add_mul, Nat.add_mul, one_mul]
  refine Nat.add_le_add (Nat.add_le_add hx hy) ?_
  have := x.small
  have := y.small
  have := rate_linear K
  have := Dense.cost_add x.val y.val
  omega

theorem Bound.sub (hx : x.Bound n) (hy : y.Bound m) :
    (x.sub y).Bound (n+m+1) := by
  unfold Bound
  rw [Nat.add_mul, Nat.add_mul, one_mul]
  refine Nat.add_le_add (Nat.add_le_add hx hy) ?_
  have := x.small
  have := y.small
  have := rate_linear K
  have := Dense.cost_sub x.val y.val
  omega

theorem Bound.mul (hx : x.Bound n) (hy : y.Bound m) :
    (x.mul y).Bound (n+m+1) := by
  unfold Bound
  rw [Nat.add_mul, Nat.add_mul, one_mul]
  refine Nat.add_le_add (Nat.add_le_add hx hy) ?_
  have hp := Dense.cost_mul x.val y.val
  have hq := Dense.cost_keep (Dense.mul x.val y.val).val (K+1)
  have hl : x.val.length + y.val.length + 1 ≤ 2*K+3 := by
    have := x.small
    have := y.small
    omega
  have hsq := Nat.pow_le_pow_left hl 2
  unfold rate
  nlinarith

theorem Bound.read (hx : x.Bound n) {i : ℕ} (hi : i ≤ K) :
    (x.read i).cost ≤ (n+1)*rate K := by
  rw [Nat.add_mul, one_mul]
  refine Nat.add_le_add hx ?_
  have := rate_linear K
  have := Dense.cost_read x.val i
  omega

theorem Bound.pow (hx : x.Bound n) (i : ℕ) :
    (x.pow i).Bound (1+i*(n+1)) := by
  induction i with
  | zero => simpa [Cell.pow] using bound_lit K (1:L)
  | succ i ih =>
    rw [Cell.pow]
    exact (ih.mul hx).weaken (by rw [Nat.succ_mul]; omega)

theorem bound_numeral (L : Type*) [Field L] (K i : ℕ) :
    (numeral L K i).Bound (1+2*i) := by
  induction i with
  | zero => simpa [numeral] using bound_lit K (0:L)
  | succ i ih =>
    rw [numeral]
    exact (ih.add (bound_lit _ _)).weaken (by omega)

theorem bound_total {F : ℕ → Cell L K} {N b : ℕ} (h : ∀ i < N, (F i).Bound b) :
    (total F N).Bound (1+N*(b+1)) := by
  induction N with
  | zero => simpa [total] using bound_lit K (0:L)
  | succ N ih =>
    rw [total]
    exact ((ih (fun i hi => h i (by omega))).add (h N (by omega))).weaken
      (by rw [Nat.succ_mul]; omega)

theorem bound_monomial (K n : ℕ) (c : L) :
    (monomial K n c).Bound (3+2*n) :=
  (((bound_load K [0,1]).pow n).mul (bound_lit K c)).weaken (by omega)

def Rep (x : Cell L K) (f : L⟦X⟧) : Prop :=
  cut L K (Dense.decode x.val : L⟦X⟧) = cut L K f

theorem Rep.reg (h : x.Rep f) : x.reg.Rep f := h

theorem Rep.charge (h : x.Rep f) (c : ℕ) : (x.charge c).Rep f := h

theorem Rep.congr (h : x.Rep f) (he : cut L K f = cut L K g) : x.Rep g :=
  Eq.trans h he

theorem Rep.coeff (h : x.Rep f) {i : ℕ} (hi : i ≤ K) :
    (Dense.decode x.val).coeff i = PowerSeries.coeff i f := by
  rw [← Polynomial.coeff_coe]
  exact (cut_eq_iff K _ _).mp h i (Nat.lt_succ_of_le hi)

theorem Rep.read (h : x.Rep f) {i : ℕ} (hi : i ≤ K) :
    (x.read i).val = PowerSeries.coeff i f :=
  (Dense.read_val _ _).trans (h.coeff hi)

theorem Rep.first (h : x.Rep f) : (x.read 0).val = constantCoeff f :=
  (h.read (Nat.zero_le _)).trans (coeff_zero_eq_constantCoeff_apply _)

theorem Rep.decode (h : x.Rep f) : Dense.decode x.val = trunc (K+1) f := by
  ext i
  rw [coeff_trunc]
  split
  next hi => exact h.coeff (by omega)
  next hi => exact Dense.coeff_vanish _ _ (x.small.trans (by omega))

theorem rep_load (K : ℕ) (p : List L) : (load K p).Rep (Dense.decode p : L⟦X⟧) := by
  apply (cut_eq_iff K _ _).mpr
  intro i hi
  rw [Polynomial.coeff_coe, Polynomial.coeff_coe]
  exact Dense.coeff_keep p (K+1) i hi

theorem rep_lit (K : ℕ) (c : L) : (lit K c).Rep (C c) := by
  simp only [Rep, lit, Dense.decode_singleton, Polynomial.coe_C]

theorem rep_zero (L : Type*) [Field L] (K : ℕ) : (lit K (0:L)).Rep 0 := by
  simpa only [map_zero] using rep_lit K (0:L)

theorem rep_one (L : Type*) [Field L] (K : ℕ) : (lit K (1:L)).Rep 1 := by
  simpa only [map_one] using rep_lit K (1:L)

theorem rep_neg_one (L : Type*) [Field L] (K : ℕ) : (lit K (-1:L)).Rep (-1) := by
  simpa only [map_neg,map_one] using rep_lit K (-1:L)

theorem Rep.add (hx : x.Rep f) (hy : y.Rep g) : (x.add y).Rep (f+g) := by
  unfold Rep at *
  simp only [Cell.add, Dense.decode_add, Polynomial.coe_add, map_add, hx, hy]

theorem Rep.sub (hx : x.Rep f) (hy : y.Rep g) : (x.sub y).Rep (f-g) := by
  unfold Rep at *
  simp only [Cell.sub, Dense.decode_sub, Polynomial.coe_sub, map_sub, hx, hy]

theorem Rep.mul (hx : x.Rep f) (hy : y.Rep g) : (x.mul y).Rep (f*g) := by
  refine (rep_load K (Dense.mul x.val y.val).val).congr ?_
  unfold Rep at hx hy
  rw [Dense.decode_mul, Polynomial.coe_mul, map_mul, hx, hy, map_mul]

theorem Rep.pow (hx : x.Rep f) (i : ℕ) : (x.pow i).Rep (f^i) := by
  induction i with
  | zero => rw [Cell.pow, pow_zero]; exact rep_one _ _
  | succ i ih => rw [Cell.pow, pow_succ]; exact ih.mul hx

theorem rep_numeral (L : Type*) [Field L] (K i : ℕ) : (numeral L K i).Rep i := by
  induction i with
  | zero => rw [numeral, Nat.cast_zero]; exact rep_zero _ _
  | succ i ih => rw [numeral, Nat.cast_succ]; exact ih.add (rep_one _ _)

theorem rep_total {F : ℕ → Cell L K} {G : ℕ → L⟦X⟧} {N : ℕ}
    (h : ∀ i < N, (F i).Rep (G i)) :
    (total F N).Rep (∑ i ∈ Finset.range N, G i) := by
  induction N with
  | zero => rw [total, Finset.sum_range_zero]; exact rep_zero _ _
  | succ N ih =>
    rw [total, Finset.sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h N (by omega))

theorem rep_monomial (K n : ℕ) (c : L) : (monomial K n c).Rep (X^n*C c) := by
  have h : (load K [0,1]).Rep (X : L⟦X⟧) := by
    simpa only [Dense.decode_X, Polynomial.coe_X] using rep_load K ([0,1]:List L)
  exact (h.pow n).mul (rep_lit _ _)

end Cell
end ECSolve.Jet
