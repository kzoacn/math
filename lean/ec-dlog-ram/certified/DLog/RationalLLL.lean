/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/RationalLLL.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.GramMatrix
import Mathlib.Data.Rat.Floor
/-!
# Exact rational size reduction, LLL and planar Gauss proposals

Each pass projects out the leading direction by a Schur complement. Returning
from the recursion, it rounds the full first row of Gram–Schmidt coefficients
after the suffix transformation. Thus one pass size-reduces all columns and
finds the first adjacent pair failing the requested test. A swap restarts the
pass with the new Gram matrix. Only rational and integer arithmetic is used.
-/

namespace DLog.RationalLLL

open Matrix
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.FastMatrix (tabulate tabulate_eq)

variable {n : ℕ}

abbrev Table (n : ℕ) := Vector (Vector ℤ n) n

@[noinline] def store (M : ZMat n) : Table n :=
  Vector.ofFn fun i => Vector.ofFn (M i)

def readTable (T : Table n) : ZMat n :=
  of fun i j => (T.get i).get j

theorem read_store (M : ZMat n) : readTable (store M) = M := by
  ext i j
  simp [readTable, store]

/-- Projection coefficients of the remaining columns on the leading one. -/
@[noinline] def coefficients (G : QMat (n + 1)) : Vector ℚ n :=
  let a := G 0 0
  Vector.ofFn fun j => G 0 j.succ / a

def project (G : QMat (n + 1)) (u : Vector ℚ n) : QMat n :=
  of fun i j => G i.succ j.succ - G i.succ 0 * u.get j

/-- Apply the already reduced suffix transformation, then round once. -/
@[noinline] def corrections (u : Vector ℚ n) (M : ZMat n) : Vector ℤ n :=
  let indices := List.finRange n
  Vector.ofFn fun j => -round (indices.foldl (fun x i =>
    let z := M i j
    if z = 0 then x else if z = 1 then x + u.get i else x + u.get i * (z : ℚ)) 0)

def extend (c : Vector ℤ n) (M : ZMat n) : ZMat (n + 1) :=
  of (vecCons (vecCons 1 c.get) fun i => vecCons 0 (M i))

abbrev Pair (n : ℕ) := Fin n × Fin n

structure Pass (n : ℕ) where
  cols : Table n
  violation : Option (Pair n)

/-- The first column of the upper unitriangular suffix change is the first
coordinate vector. Hence the new second column is the old second column
plus `c[0]` times the first. Compare its squared norm with `δ * G 0 0`. -/
def firstViolation (δ : ℚ) : {n : ℕ} → QMat (n + 1) → Vector ℤ n →
    Option (Pair n) → Option (Pair (n + 1))
  | 0, _, _, _ => none
  | _ + 1, G, c, next =>
    let z := (c.get 0 : ℚ)
    let b := G 1 1 + z * (2 * G 0 1 + z * G 0 0)
    if b < δ * G 0 0 then some (0, 1)
    else next.map fun p => (p.1.succ, p.2.succ)

/-- One complete size-reduction pass with adjacent tests in projection order. -/
def sweep (δ : ℚ) : {n : ℕ} → QMat n → Pass n
  | 0, _ => ⟨store 1, none⟩
  | _ + 1, G =>
    let u := coefficients G
    let r := sweep δ (tabulate (project G u))
    let M := readTable r.cols
    let c := corrections u M
    ⟨store (extend c M), firstViolation δ G c r.violation⟩

theorem sweep_upper (δ : ℚ) (G : QMat n) :
    let M := readTable (sweep δ G).cols
    M.BlockTriangular id ∧ ∀ i, M i i = 1 := by
  induction n with
  | zero => exact ⟨fun {i} => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨hu, hd⟩ := ih (tabulate (project G (coefficients G)))
    simp only [sweep, read_store]
    constructor
    · intro i j h
      cases i using Fin.cases with
      | zero => exact (Fin.not_lt_zero j h).elim
      | succ i =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact hu (Fin.succ_lt_succ_iff.mp h)
    · intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact hd i

theorem sweep_det (δ : ℚ) (G : QMat n) : (readTable (sweep δ G).cols).det = 1 := by
  obtain ⟨hu, hd⟩ := sweep_upper δ G
  rw [det_of_upperTriangular hu]
  simp [hd]

/-- Full size reduction by nearest-integer shears, without permutations. -/
@[macro_inline] def sizeReduce (G : QMat n) : ZMat n :=
  readTable (sweep (3 / 4) (tabulate G)).cols

theorem sizeReduce_upper (G : QMat n) :
    (sizeReduce G).BlockTriangular id ∧ ∀ i, sizeReduce G i i = 1 :=
  sweep_upper _ _

theorem sizeReduce_det (G : QMat n) : (sizeReduce G).det = 1 := sweep_det _ _

theorem sizeReduce_isUnit (G : QMat n) : IsUnit (sizeReduce G) := by
  rw [isUnit_iff_isUnit_det, sizeReduce_det]
  exact isUnit_one

/-- Clear all denominators by one common positive integer. -/
def denominator (G : QMat n) : ℕ :=
  let indices := List.finRange n
  indices.foldl (fun d i => indices.foldl (fun e j => Nat.lcm e (G i j).den) d) 1

/-- Product of the nonempty leading principal determinants on a positive
definite input. The first pivot occurs once in each leading determinant. -/
def potential : {n : ℕ} → QMat n → ℚ
  | 0, _ => 1
  | n + 1, G =>
    (G 0 0) ^ (n + 1) * potential (tabulate (project G (coefficients G)))

/-- For integral positive definite input the potential is a positive integer
`P`. Its binary length is `ceil(log₂(P+1))`. Each LLL swap multiplies the
potential by less than 3/4, and three such swaps more than halve it. The
extra steps also allow the final Gauss swap and a final size-reduction pass. -/
def fuel (G : QMat n) : ℕ :=
  let d := denominator G
  let p := (potential (tabulate ((d : ℚ) • G))).num.natAbs
  3 * (p.log2 + 1) + 3

theorem swap_isUnit {M : ZMat n} (hm : IsUnit M) (i j : Fin n) :
    IsUnit (M.submatrix id (Equiv.swap i j)) := by
  rw [isUnit_iff_isUnit_det, det_permute']
  simpa only [Int.cast_id] using
    (Equiv.Perm.sign (Equiv.swap i j)).isUnit.mul ((isUnit_iff_isUnit_det _).mp hm)

/-- Later passes often need only a few nonzero entries per column. -/
abbrev Support (n : ℕ) := Vector (Finset (Fin n)) n

@[noinline] def support (M : ZMat n) : Support n :=
  Vector.ofFn fun j => Finset.univ.filter (fun i => M i j ≠ 0)

def sparseMul {R : Type} [Ring R] (A : Matrix (Fin n) (Fin n) R) (M : ZMat n)
    (J : Support n) : Matrix (Fin n) (Fin n) R :=
  of fun i j => ∑ k ∈ J.get j, A i k * (M k j : R)

theorem sparseMul_eq {R : Type} [Ring R] (A : Matrix (Fin n) (Fin n) R) (M : ZMat n) :
    sparseMul A M (support M) = A * M.map (Int.castRingHom R) := by
  ext i j
  simp only [sparseMul, of_apply, support, DLog.FastMatrix.get_ofFn, Matrix.mul_apply,
    Finset.sum_filter, Matrix.map_apply, Int.coe_castRingHom]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : M k j = 0 <;> simp [h]

theorem sparseMul_int (T M : ZMat n) : sparseMul T M (support M) = T * M := by
  rw [sparseMul_eq]
  congr 1

@[macro_inline] def sparseChange (G : QMat n) (M : ZMat n) (J : Support n) : QMat n :=
  let L := tabulate (sparseMul Gᵀ M J)ᵀ
  tabulate (sparseMul L M J)

theorem sparseChange_eq (G : QMat n) (M : ZMat n) :
    sparseChange G M (support M) = GramMatrix.change G M := by
  simp only [sparseChange, GramMatrix.change, tabulate_eq, sparseMul_eq, transpose_mul,
    transpose_transpose]

/-- Keep the cumulative change and the current Gram matrix materialized
across swaps. The zero-fuel case also returns a unimodular change. -/
def iterate (δ : ℚ) : ℕ → QMat n → ZMat n → Table n
  | 0, _, T => store T
  | steps + 1, G, T =>
    let r := sweep δ G
    let M := readTable r.cols
    match r.violation with
    | none => store (sparseMul T M (support M))
    | some (i, j) =>
      let S := tabulate (M.submatrix id (Equiv.swap i j))
      let J := support S
      iterate δ steps (sparseChange G S J) (tabulate (sparseMul T S J))

theorem iterate_isUnit (δ : ℚ) (steps : ℕ) (G : QMat n) (T : ZMat n) (ht : IsUnit T) :
    IsUnit (readTable (iterate δ steps G T)) := by
  induction steps generalizing G T with
  | zero => rwa [iterate, read_store]
  | succ steps ih =>
    have hm : IsUnit (readTable (sweep δ G).cols) := by
      rw [isUnit_iff_isUnit_det, sweep_det]
      exact isUnit_one
    rw [iterate]
    dsimp only
    split
    · rw [read_store, sparseMul_int]
      exact ht.mul hm
    · rw [sparseChange_eq]
      apply ih
      simp only [tabulate_eq, sparseMul_int]
      exact ht.mul (swap_isUnit hm _ _)

@[noinline] def run (δ : ℚ) (G : QMat n) : Table n :=
  let A := tabulate G
  iterate δ (fuel A) A 1

theorem run_isUnit (δ : ℚ) (G : QMat n) : IsUnit (readTable (run δ G)) :=
  iterate_isUnit _ _ _ _ isUnit_one

/-- Exact rational LLL proposal with Lovász parameter 3/4. -/
@[macro_inline] def lll (G : QMat n) : ZMat n := readTable (run (3 / 4) G)

theorem lll_isUnit (G : QMat n) : IsUnit (lll G) := run_isUnit _ _

/-- In dimension two, the threshold 1 exchanges the two columns exactly
when size reduction has made the second strictly shorter than the first. -/
@[macro_inline] def gauss (G : QMat 2) : ZMat 2 := readTable (run 1 G)

theorem gauss_isUnit (G : QMat 2) : IsUnit (gauss G) := run_isUnit _ _

section Realization

open DLog.Triangular (Mat Positive)
open DLog.RationalGeometry (castMatrix)

/-- Split off the first row in the real triangular factor. -/
theorem gram_entry {G : QMat (n + 1)} {R : Mat (n + 1)}
    (hg : castMatrix G = Rᵀ * R) (i j : Fin (n + 1)) :
    (G i j : ℝ) = R 0 i * R 0 j + ∑ k : Fin n, R k.succ i * R k.succ j := by
  change castMatrix G i j = _
  rw [hg, Matrix.mul_apply, Fin.sum_univ_succ]
  rfl

theorem gram_first {G : QMat (n + 1)} {R : Mat (n + 1)}
    (hr : Positive R) (hg : castMatrix G = Rᵀ * R) (j : Fin (n + 1)) :
    (G 0 j : ℝ) = R 0 0 * R 0 j := by
  have hz (i : Fin n) : R i.succ 0 = 0 := hr.upper (Fin.succ_pos i)
  simp only [gram_entry hg, hz, zero_mul, Finset.sum_const_zero, add_zero]

theorem coefficients_cast {G : QMat (n + 1)} {R : Mat (n + 1)}
    (hr : Positive R) (hg : castMatrix G = Rᵀ * R) (j : Fin n) :
    ((coefficients G).get j : ℝ) = R 0 j.succ / R 0 0 := by
  simp only [coefficients, DLog.FastMatrix.get_ofFn, Rat.cast_div, gram_first hr hg]
  exact mul_div_mul_left _ _ (hr.diag 0).ne'

/-- The projected rational Gram is the Gram of the real triangular suffix. -/
theorem project_gram {G : QMat (n + 1)} {R : Mat (n + 1)}
    (hr : Positive R) (hg : castMatrix G = Rᵀ * R) :
    castMatrix (of fun i j : Fin n =>
      G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0) =
    (R.submatrix Fin.succ Fin.succ)ᵀ * R.submatrix Fin.succ Fin.succ := by
  ext i j
  have hz (k : Fin n) : R k.succ 0 = 0 := hr.upper (Fin.succ_pos k)
  have hc : (G i.succ 0 : ℝ) = R 0 i.succ * R 0 0 := by
    simp only [gram_entry hg, hz, mul_zero, Finset.sum_const_zero, add_zero]
  change ((G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0 : ℚ) : ℝ) = _
  rw [Rat.cast_sub, Rat.cast_div, Rat.cast_mul, gram_entry hg i.succ j.succ, hc,
    gram_first hr hg, gram_first hr hg]
  simp only [Matrix.mul_apply, transpose_apply, submatrix_apply]
  have h0 := (hr.diag 0).ne'
  field_simp
  ring

theorem projected_gram {G : QMat (n + 1)} {R : Mat (n + 1)}
    (hr : Positive R) (hg : castMatrix G = Rᵀ * R) :
    castMatrix (project G (coefficients G)) =
    (R.submatrix Fin.succ Fin.succ)ᵀ * R.submatrix Fin.succ Fin.succ := by
  simpa only [project, coefficients, DLog.FastMatrix.get_ofFn, ← mul_div_assoc] using project_gram hr hg

theorem corrections_apply (u : Vector ℚ n) (M : ZMat n) (j : Fin n) :
    (corrections u M).get j = -round (∑ i, u.get i * (M i j : ℚ)) := by
  simp only [corrections, DLog.FastMatrix.get_ofFn, ← List.sum_ofFn, List.ofFn_eq_map,
    List.sum_eq_foldl, List.foldl_map]
  congr 3
  funext x i
  by_cases h : M i j = 0
  · simp [h]
  by_cases g : M i j = 1 <;> simp [h, g]

theorem sizeReduce_succ (G : QMat (n + 1)) :
    let u := coefficients G
    let M := sizeReduce (project G u)
    sizeReduce G = extend (corrections u M) M := by
  simp only [sizeReduce, tabulate_eq, sweep, read_store]

theorem real_succ {R : Mat (n + 1)} (hr : Positive R)
    (ht : Positive (R.submatrix Fin.succ Fin.succ)) :
    let M := SizeReduction.matrix _ ht
    SizeReduction.matrix R hr = extend (Vector.ofFn fun j =>
      -round ((∑ i : Fin n, R 0 i.succ * (M i j : ℝ)) / R 0 0)) M := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [extend, of_apply, cons_val_zero, cons_val_succ, DLog.FastMatrix.get_ofFn] <;> rfl

/-- Exact rational elimination produces the same integral matrix as the
geometric nearest-integer algorithm in any positive QR frame. -/
theorem sizeReduce_eq {G : QMat n} {R : Mat n}
    (hr : Positive R) (hg : castMatrix G = Rᵀ * R) :
    sizeReduce G = SizeReduction.matrix R hr := by
  induction n with
  | zero => ext i; exact Fin.elim0 i
  | succ n ih =>
    have ht : Positive (R.submatrix Fin.succ Fin.succ) :=
      ⟨fun {_ _} h => hr.upper (Fin.succ_lt_succ_iff.mpr h), fun i => hr.diag i.succ⟩
    rw [sizeReduce_succ, real_succ hr ht]
    rw [ih ht (projected_gram hr hg)]
    congr 1
    have hvec {x y : Vector ℤ n} (h : ∀ i : Fin n, x.get i = y.get i) : x = y :=
      Vector.ext fun i hi => h ⟨i, hi⟩
    apply hvec
    intro j
    rw [corrections_apply, DLog.FastMatrix.get_ofFn, ← Rat.round_cast (α := ℝ)]
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, coefficients_cast hr hg,
      Finset.sum_div, div_mul_eq_mul_div]

/-- Size reduction preserves the positive diagonal and every projected
shortest-vector condition while bounding all Gram–Schmidt coefficients. -/
theorem sizeReduce_spec {G : QMat n} {R : Mat n}
    (hr : Positive R) (hg : castMatrix G = Rᵀ * R) :
    let B := R * Realization.castMat (sizeReduce G)
    Positive B ∧ (∀ i, B i i = R i i) ∧ SizeReduction.SizeReduced B ∧
      (Segment.ProjectedShortest R → Segment.ProjectedShortest B) := by
  rw [sizeReduce_eq hr hg]
  exact (SizeReduction.matrix_spec R hr).2.2.2

end Realization

end DLog.RationalLLL
