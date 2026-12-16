import ECSolve.HKZ
import ThetaBits

/-!
# A common denominator through all successive Gram projections

For integer column blocks X and Y with k columns, the determinant
of Xᵀ G Y is integral after multiplication by P D^k. Initially D
clears every entry and P is one. A change of integer coordinates
preserves the same P and D. A Schur projection along the first column
leaves D unchanged and replaces P by P D G₀₀.

This keeps the growth of the denominator exponent additive along a
path of projections. Testing all integer blocks avoids summing minors
of each intermediate change of basis.
-/

namespace ECSolve.HKZ

open Matrix
open DLog.RationalGeometry (QMat)
open DLog.GramMatrix (Valid change)
open DLog.Realization (ZMat)
open DLog.Kannan (project)
open BinaryEC.ThetaBox (FractionBits)

variable {n k m D P h : ℕ}

abbrev Block (n k : ℕ) := Matrix (Fin n) (Fin k) ℤ

def pairing (G : QMat n) (X Y : Block n k) : QMat k :=
  (X.map (Int.castRingHom ℚ))ᵀ * G * Y.map (Int.castRingHom ℚ)

def Integral (G : QMat n) (D : ℕ) : Prop :=
  ∀ i j, ∃ z : ℤ, (D : ℚ) * G i j = z

def MinorScale (G : QMat n) (D P : ℕ) : Prop :=
  ∀ (k : ℕ) (X Y : Block n k), ∃ z : ℤ, P * (D : ℚ)^k * (pairing G X Y).det = z

theorem Integral.minors {G : QMat n} (hi : Integral G D) : MinorScale G D 1 := by
  choose f hf using hi
  let A : ZMat n := Matrix.of f
  have he : (D : ℚ) • G = A.map (Int.castRingHom ℚ) := by
    ext i j
    exact hf i j
  intro k X Y
  have hm : (D : ℚ) • pairing G X Y = (Xᵀ * A * Y).map (Int.castRingHom ℚ) := by
    rw [pairing, ← Matrix.smul_mul, ← Matrix.mul_smul, he, Matrix.map_mul, Matrix.map_mul]
    rfl
  refine ⟨(Xᵀ * A * Y).det, ?_⟩
  have hdet := congrArg Matrix.det hm
  rw [Matrix.det_smul, Fintype.card_fin] at hdet
  rw [Nat.cast_one, one_mul, Int.cast_det]
  exact hdet

theorem MinorScale.pull {G : QMat n} (hi : MinorScale G D P) (U : Block n k) :
    MinorScale (pairing G U U) D P := by
  intro m X Y
  have he : pairing (pairing G U U) X Y = pairing G (U * X) (U * Y) := by
    simp only [pairing, Matrix.map_mul, transpose_mul, Matrix.mul_assoc]
  rw [he]
  exact hi m _ _

theorem MinorScale.change {G : QMat n} (hi : MinorScale G D P) (M : ZMat n) :
    MinorScale (change G M) D P := by
  simp only [DLog.GramMatrix.change, DLog.FastMatrix.tabulate_eq]
  exact hi.pull M

private def select (e : Fin k → Fin n) : Block n k :=
  Matrix.of fun i j => if i = e j then 1 else 0

private theorem pairing_select (G : QMat n) (e f : Fin k → Fin n) :
    pairing G (select e) (select f) = G.submatrix e f := by
  ext i j
  simp [pairing, select, Matrix.mul_apply]

theorem MinorScale.submatrix {G : QMat n} (hi : MinorScale G D P) (e : Fin k → Fin n) :
    MinorScale (G.submatrix e e) D P := by
  rw [← pairing_select]
  exact hi.pull _

theorem MinorScale.integral {G : QMat n} (hi : MinorScale G D P) : Integral G (P*D) := by
  intro i j
  obtain ⟨z, hz⟩ := hi 1 (select (fun _ => i)) (select (fun _ => j))
  rw [pairing_select, det_fin_one, pow_one] at hz
  exact ⟨z, by rw [Nat.cast_mul]; exact hz⟩

theorem MinorScale.det {G : QMat n} (hi : MinorScale G D P) :
    ∃ z : ℤ, P * (D : ℚ)^n * G.det = z := by
  simpa only [pairing_select, Matrix.submatrix_id_id] using hi n (select id) (select id)

theorem gram_head_pos {G : QMat (n+1)} (hg : Valid G) : 0 < G 0 0 := by
  rw [← DLog.GramShortest.normSq_first G]
  exact DLog.GramShortest.normSq_pos hg (DLog.GramShortest.first_ne_zero (Nat.succ_pos n))

private theorem pivot_det (G : QMat (n+1)) (ha : G 0 0 ≠ 0) :
    G.det = G 0 0 * (project G).det := by
  let c := fun i : Fin (n+1) => if i = 0 then 0 else -(G i 0 / G 0 0)
  let B : QMat (n+1) := Matrix.of fun i j => G i j + c i * G 0 j
  have hb : B.det = G.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) (fun _ _ => rfl)
  have hz (i : Fin (n+1)) (hi : i ≠ 0) : B i 0 = 0 := by
    simp [B, c, hi, div_mul_cancel₀ _ ha]
  have hs : B.submatrix Fin.succ Fin.succ = project G := by
    ext i j
    simp [B, c, project, div_mul_eq_mul_div, sub_eq_add_neg]
  rw [← hb, Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · rw [Fin.succAbove_zero, hs]
    simp [B, c]
  · intro i _ hi
    rw [hz i hi, mul_zero, zero_mul]
  · simp

private def extendBlock (X : Block n k) : Block (n+1) (k+1) :=
  Matrix.of (Fin.cases (Matrix.vecCons 1 0) fun i => Matrix.vecCons 0 (X i))

private theorem pairing_head (G : QMat (n+1)) (X Y : Block n k) :
    pairing G (extendBlock X) (extendBlock Y) 0 0 = G 0 0 := by
  simp [pairing, extendBlock, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem pairing_project (G : QMat (n+1)) (X Y : Block n k) :
    project (pairing G (extendBlock X) (extendBlock Y)) = pairing (project G) X Y := by
  ext i j
  simp [project, pairing, extendBlock, Matrix.mul_apply, Fin.sum_univ_succ]
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

theorem MinorScale.project {G : QMat (n+1)} (hi : MinorScale G D P)
    (hg : Valid G) {P' : ℕ} (hp : (P' : ℚ) = P * (D : ℚ) * G 0 0) :
    MinorScale (DLog.Kannan.project G) D P' := by
  intro k X Y
  obtain ⟨z, hz⟩ := hi (k+1) (extendBlock X) (extendBlock Y)
  rw [pivot_det _ (by rw [pairing_head]; exact (gram_head_pos hg).ne'), pairing_head,
    pairing_project, pow_succ] at hz
  exact ⟨z, by rw [hp, ← hz]; ring⟩

theorem MinorScale.next {G : QMat (n+1)} (hi : MinorScale G D P)
    (hg : Valid G) (hd : 0 < D) (hp : 0 < P) :
    ∃ P' : ℕ, 0 < P' ∧ (P' : ℚ) = P * (D : ℚ) * G 0 0 ∧
      MinorScale (DLog.Kannan.project G) D P' := by
  obtain ⟨z, hz⟩ := hi.integral 0 0
  rw [Nat.cast_mul] at hz
  have hpos : 0 < z := Int.cast_pos (R := ℚ) |>.mp (by
    rw [← hz]
    exact mul_pos (by positivity) (gram_head_pos hg))
  have he : (z.toNat : ℚ) = P * (D : ℚ) * G 0 0 := by
    rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg hpos.le]
  exact ⟨z.toNat, by omega, he, hi.project hg he⟩

/-- Entrywise denominator bounds yield a common denominator by multiplication.
The product is needed only once, at the root. -/
theorem common_denominator {G : QMat n} (hf : ∀ i j, FractionBits (G i j) h) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(h*n*n) ∧ Integral G D := by
  let D := ∏ i, ∏ j, (G i j).den
  refine ⟨D, Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (G i j).den_pos, ?_, ?_⟩
  · calc
      _ ≤ ∏ _ : Fin n, ∏ _ : Fin n, 2^h :=
        Finset.prod_le_prod' fun i _ => Finset.prod_le_prod' fun j _ => (hf i j).2
      _ = 2^(h*n*n) := by simp [pow_mul]
  · intro i j
    have hD : (G i j).den ∣ D :=
      dvd_trans (Finset.dvd_prod_of_mem (fun k => (G i k).den) (Finset.mem_univ j))
        (Finset.dvd_prod_of_mem (fun l => ∏ k, (G l k).den) (Finset.mem_univ i))
    obtain ⟨u, hu⟩ := hD
    refine ⟨u * (G i j).num, ?_⟩
    rw [hu, Nat.cast_mul, mul_comm _ (u : ℚ), mul_assoc, Rat.den_mul_eq_num, Int.cast_mul,
      Int.cast_natCast]

end ECSolve.HKZ
