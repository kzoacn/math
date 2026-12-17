import ECSolve.PaperLLLSolve

/-! Unit-cost arithmetic estimates for the LLL Gaussian solver.
The ledger charges rational and integer operations at unit cost. Polynomial
allowances for the scalar kernels and basis updates are model parameters.
The bounds count table entries, measured CVP visits, and LLL passes explicitly.
They do not certify a compiler or an implementation of rational arithmetic. -/
namespace ECSolve.Gaussian.Gram.RatForm.LLL
open BinaryEC.Duplication Geometry Finset
variable {r d N : ℕ}

def visitCharge (A : M r) (a : V r) :=
  (1 + DLog.RationalLLL.fuel (gram A) + ((basis A).measured A a).2) *
    (50 + r + bits A + bound A + (basis A).coeffBits A a)^8

def visitPoly (N : ℕ) :=
  let H := N+N+(N+(N+N))
  (1 + HKZ.fuelBound N N +
   (12*(1+(H+N+2)) + 2*(1+(N+(N+H)))))*(50+N+N+N+N)^8

theorem visit_le (A : M r) (a : V r) (ht : PositiveImag (period A))
    (hr : r ≤ N) (hb : bits A ≤ N) (hu : bound A ≤ N)
    (ha : (basis A).coeffBits A a ≤ N) :
    visitCharge A a ≤ visitPoly N * 24^r := by
  have h1 : 1 + DLog.RationalLLL.fuel (gram A) ≤ (1+HKZ.fuelBound N N)*24^r := by
    refine le_trans (b := 1+HKZ.fuelBound N N) ?_
      (Nat.le_mul_of_pos_right _ (by positivity))
    have := passes A ht
    apply Nat.add_le_add_left
    apply this.trans
    unfold HKZ.fuelBound
    gcongr
  unfold visitCharge visitPoly
  dsimp only
  rw [mul_right_comm _ (_^8),add_mul _ _ (24^r),add_mul (12*_)]
  apply Nat.mul_le_mul _ (by gcongr)
  apply Nat.add_le_add h1
  apply (measured_spec A a ht).2.trans
  unfold cubeHeight
  gcongr
  norm_num

structure Height (Y : Input r) (N : ℕ) : Prop where
  gramWidth : bits Y.form ≤ N
  separation : bound Y.form ≤ N
  centers : ∀ i : Row r, (basis Y.form).coeffBits Y.form (address Y i) ≤ N
  cosets : ∀ (i : Row r) (ν : Bits r),
    (basis Y.form).coeffBits Y.form (halfQ (address Y i - bitQ ν)) ≤ N

def geo (Y : Input r) : Geometry r := ⟨bound Y.form,cvp Y.form⟩

/-- One initial coset and the three centers of a doubling step.
The seed and update sums each have three real components. -/
def cellCharge (Y : Input r) (s : ℕ) (i : Row r) (ν : Bits r) :=
  let c := visitCharge Y.form
  let p := (geo Y).precision s
  3 * ((geo Y).J s + 1) *
    ((50 + r + p + (geo Y).J s)^6 * (2^r + 1) +
     c (address Y i) + c (address Y (left i ν)) + c (address Y (right ν)) +
     c (halfQ (address Y i - bitQ ν)))

def linearCharge (Y : Input r) (s : ℕ) :=
  (50+r+(geo Y).precision s)^6 + visitCharge Y.form Y.a +
    ∑ i : Row r, ∑ ν : Bits r, cellCharge Y s i ν

def uMax (N : ℕ) := N+(N*N+A₀ N)
def jMax (N : ℕ) := Eval.depth N N N (uMax N)
def pMax (N : ℕ) := Eval.precision N (uMax N) N (jMax N)
def cellPoly (N : ℕ) :=
  3*(jMax N + 1)*((50+N+pMax N+jMax N)^6*2 +
    visitPoly N + visitPoly N + visitPoly N + visitPoly N)

theorem levels_le (Y : Input r) (s : ℕ) (h : Height Y N) (hr : r ≤ N) (hs : s ≤ N) :
    (geo Y).J s ≤ jMax N ∧ (geo Y).precision s ≤ pMax N := by
  have hb : (geo Y).b ≤ N := h.separation
  have hu : (geo Y).size ≤ uMax N := by
    unfold Geometry.size uMax A₀
    gcongr
  have hj : (geo Y).J s ≤ jMax N := by
    unfold J jMax Eval.depth extra loss A₀
    gcongr
  refine ⟨hj,?_⟩
  unfold Geometry.precision pMax Eval.precision loss
  gcongr

theorem cell_le (Y : Input r) (s : ℕ) (ht : PositiveImag (period Y.form))
    (h : Height Y N) (hr : r ≤ N) (hs : s ≤ N) (i : Row r) (ν : Bits r) :
    cellCharge Y s i ν ≤ cellPoly N * 24^r := by
  obtain ⟨hj,hp⟩ := levels_le Y s h hr hs
  have hc (k : Row r) := visit_le _ _ ht hr h.gramWidth h.separation (h.centers k)
  have ha := visit_le _ _ ht hr h.gramWidth h.separation (h.cosets i ν)
  have he : 2^r + 1 ≤ 2*24^r := by
    rw [two_mul]
    exact Nat.add_le_add (Nat.pow_le_pow_left (by decide) _) (one_le_pow₀ (by decide))
  unfold cellCharge cellPoly
  dsimp only
  rw [mul_assoc _ _ (24^r)]
  simp only [add_mul _ _ (24^r),mul_assoc _ 2 (24^r)]
  exact Nat.mul_le_mul (by gcongr) (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (by gcongr) he)
      (hc _)) (hc _)) (hc _)) ha)

def linearPoly (N : ℕ) := (50+N+pMax N)^6 + visitPoly N + 2*cellPoly N

theorem linear_le (Y : Input r) (s : ℕ) (ht : PositiveImag (period Y.form))
    (h : Height Y N) (hr : r ≤ N) (hs : s ≤ N) :
    linearCharge Y s ≤ linearPoly N * 96^r := by
  have hp := (levels_le Y s h hr hs).2
  have hc := visit_le _ _ ht hr h.gramWidth h.separation (h.centers (origin r))
  rw [address_origin] at hc
  unfold linearCharge linearPoly
  rw [add_mul _ _ (96^r),add_mul _ _ (96^r)]
  apply Nat.add_le_add
  · refine Nat.add_le_add (le_trans ?_ (Nat.le_mul_of_pos_right _ (by positivity))) (hc.trans ?_)
    · gcongr
    · gcongr
      norm_num
  · refine le_trans (b := ∑ _ : Row r, ∑ _ : Bits r, cellPoly N * 24^r)
      (sum_le_sum fun i _ => sum_le_sum fun ν _ => cell_le Y s ht h hr hs i ν) ?_
    simp only [sum_const,card_univ,Fintype.card_fin,rows,nsmul_eq_mul]
    have he : Fintype.card (Bits r) = 2^r := by simp [Bits]
    rw [he,pow_succ,show 96 = 2*2*24 by decide,mul_pow,mul_pow]
    simp only [Nat.cast_id]
    exact le_of_eq (by ring)

variable (X : Data d) (h : ℕ)

def blockCharge (path : List (Bits d)) (m : ℕ) (col : Bits d → Bits d) :=
  ∑ i : Bits d, ∑ ρ : Bits d,
    linearCharge (packAt (X.follow path) i (col i) ρ) (2*m+2*d+10+h*d)

/-- Covers only actual translated table targets for the possible parity paths. -/
def Heights (depth N : ℕ) :=
  ∀ path : List (Bits d), path.length < depth →
    ∀ i j ρ, Height (packAt (X.follow path) i j ρ) N

theorem block_le {path : List (Bits d)} {m : ℕ}
    (ht : PositiveImag X.view.τ) (hr : d+d ≤ N)
    (hs : 2*m+2*d+10+h*d ≤ N) (col : Bits d → Bits d)
    (hh : ∀ i j ρ, Height (packAt (X.follow path) i j ρ) N) :
    blockCharge X h path m col ≤ linearPoly N * 192^(d+d) := by
  refine le_trans (b := ∑ _ : Bits d, ∑ _ : Bits d, linearPoly N * 96^(d+d)) ?_ ?_
  · refine sum_le_sum fun i _ => sum_le_sum fun ρ _ =>
      linear_le _ _ ?_ (hh i (col i) ρ) hr hs
    unfold packAt
    dsimp only
    rw [← pack_period]
    exact gramPeriod_positive (X.positive_follow ht path) _
  · have he : Fintype.card (Bits d) = 2^d := by simp [Bits]
    simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,he]
    rw [show 192 = 2*96 by decide,mul_pow,pow_add 2]
    exact le_of_eq (by ring)

def frame (d m depth : ℕ) := (50+d+m+depth)^6

/-- The diagonal, optional column, and sole recursive call follow
exactly the guard and child selected by Program.run. -/
def pathCharge : ℕ → List (Bits d) → ℕ → ℕ
  | 0,path,m => frame d m path.length
  | n+1,path,m =>
    let z := (X.program (builder (tables cvp) (h*d)) h).choose path m
    frame d m path.length + blockCharge X h path m id +
    if z.2 ≤ cutoff m d then 0 else
      blockCharge X h path m (fun _ => z.1) + pathCharge n (z.1::path) (m+d+6)

def stagePoly (N : ℕ) := frame N N N + linearPoly N + linearPoly N

theorem path_le (ht : PositiveImag X.view.τ) (hr : d+d ≤ N)
    (n : ℕ) (path : List (Bits d)) (m : ℕ)
    (hs : 2*(m+n*(d+6))+2*d+10+h*d ≤ N)
    (hd : path.length+n ≤ N) (hh : Heights X (path.length+n) N) :
    pathCharge X h n path m ≤ (n+1)*stagePoly N*192^(d+d) := by
  have hf : frame d m path.length ≤ frame N N N * 192^(d+d) := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by positivity))
    unfold frame
    gcongr <;> omega
  induction n generalizing path m with
  | zero =>
    simp only [pathCharge,zero_add,one_mul,stagePoly,add_mul _ _ (192^(d+d))]
    omega
  | succ n ih =>
    rw [Nat.succ_mul n] at hs
    have hb := block_le X h (path := path) (m := m) ht hr (by omega)
    have hc (col) := hb col (hh path (by omega))
    have hrec (i : Bits d) := ih (i::path) (m+d+6) (by omega)
      (by simp only [List.length_cons]; omega) (by
        rw [List.length_cons,show path.length+1+n = path.length+n.succ by omega]
        exact hh) (by
          refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by positivity))
          unfold frame
          simp only [List.length_cons]
          gcongr <;> omega)
    rw [pathCharge,Nat.succ_mul (n+1),add_mul]
    dsimp only
    have he : stagePoly N * 192^(d+d) = frame N N N * 192^(d+d) +
        linearPoly N * 192^(d+d) + linearPoly N * 192^(d+d) := by
      unfold stagePoly
      rw [add_mul,add_mul]
    have := hc id
    split
    · omega
    · let i := ((X.program (builder (tables cvp) (h*d)) h).choose path m).1
      have ha := hc (fun _ => i)
      have hr' := hrec i
      unfold i at ha hr'
      omega

def solveCharge (m : ℕ) :=
  pathCharge X (bound X.A) (fuel d (bound X.A) m) [] m

def required (d h m : ℕ) :=
  let n := fuel d h m
  n + (2*(m+n*(d+6))+2*d+10+h*d)

theorem solve_estimate (m : ℕ) (ht : PositiveImag X.view.τ)
    (hs : ∀ i j, X.C i j = X.C j i)
    (hn : required d (bound X.A) m ≤ N)
    (hh : Heights X (fuel d (bound X.A) m) N) :
    ‖toC (solve X m) - X.view.value‖ ≤ 1/(2:ℝ)^m ∧
    solveCharge X m ≤ (N+1)*stagePoly N*192^(d+d) := by
  refine ⟨solve_error X m ht hs,?_⟩
  unfold required at hn
  dsimp only at hn
  unfold solveCharge
  refine (path_le X _ ht (N := N) (by omega) _ _ _ (by omega)
    (by simp only [List.length_nil]; omega) (by simpa using hh)).trans ?_
  gcongr
  omega

end ECSolve.Gaussian.Gram.RatForm.LLL
