import ECSolve.DetEliminate

/-!
# Fixed-length elimination and state widths

The loop starts at dimension n and stores both the scalar and the dense
matrix of the current dimension. In dimension zero its scalar alone
equals the input determinant.
-/

namespace ECSolve.Det.Eliminate

open Integral TraceCRT.BinaryPT

variable {n k H : ℕ}

def dimension (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j+1 => dimension n j - 1

theorem dimension_eq (n j : ℕ) : dimension n j = n - j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [dimension, ih, Nat.sub_sub]

def step : {n : ℕ} → State n → State (n-1)
  | 0, s => s
  | _ + 1, s => reduce s

theorem step_value (s : State n) : value (step s) = value s := by
  cases n with
  | zero => rfl
  | succ => exact reduce_value s

theorem Bound.step {s : State n} (hb : Bound s H) : Bound (step s) H := by
  cases n with
  | zero => exact hb
  | succ => exact hb.reduce

def states (M : Square n) : (j : ℕ) → State (dimension n j)
  | 0 => (1, M)
  | j+1 => step (states M j)

theorem states_bound {M : Square n} (hM : ∀ i j, RatBound (M i j) H) (j : ℕ) :
    Bound (states M j) (detBits n H) := by
  induction j with
  | zero => exact initial_bound hM
  | succ j ih => exact ih.step

theorem states_value (M : Square n) (j : ℕ) : value (states M j) = M.det := by
  induction j with
  | zero => exact one_mul M.det
  | succ j ih => exact (step_value _).trans ih

/-- An explicit rational determinant evaluator. -/
def evaluate (M : Square n) : ℚ := (states M n).1

theorem evaluate_eq (M : Square n) : evaluate M = M.det := by
  have h := states_value M n
  have he : (states M n).2.det = 1 := Matrix.det_eq_one_of_card_eq_zero (by simp [dimension_eq])
  rwa [value, he, mul_one] at h

def rationalWidth (H : ℕ) := (H+5) + (H+2) + 1

def stateWidth (n H : ℕ) :=
  rationalWidth H + matrixWidth n n (rationalWidth (H+H)) + 1

theorem stateWidth_mono (hk : k ≤ n) : stateWidth k H ≤ stateWidth n H := by
  unfold stateWidth matrixWidth vectorWidth
  gcongr

theorem Bound.width {s : State n} (hb : Bound s H) : (encode s).width ≤ stateWidth n H := by
  rw [width_encode_prod]
  exact Nat.add_le_add_right (Nat.add_le_add hb.scalar.width
    (fin_matrix_width s.2 fun i j => (hb.entry i j).width)) _

theorem states_width (M : Square n) (j : ℕ) :
    (encode (states M j)).width ≤ stateWidth n (detBits n (encode M).width) := by
  have hM (i j : Fin n) : RatBound (M i j) (encode M).width :=
    (RatBound.of_width _).mono (fin_matrix_entry_width M i j)
  exact (states_bound hM j).width.trans (stateWidth_mono (by
    rw [dimension_eq]
    exact Nat.sub_le _ _))

variable {I : Type} {X : I → Tree} {r h : I → ℕ}

theorem rationalWidth_small (hh : Small X h) : Small X (fun i => rationalWidth (h i)) :=
  ((hh.add (Small.const X 5)).add (hh.add (Small.const X 2))).succ

theorem stateWidth_small (hs : Small X r) (hh : Small X h) :
    Small X (fun i => stateWidth (r i) (h i)) :=
  ((rationalWidth_small hh).add
    (Program.matrixWidth_small hs hs (rationalWidth_small (hh.add hh)))).succ

end ECSolve.Det.Eliminate
