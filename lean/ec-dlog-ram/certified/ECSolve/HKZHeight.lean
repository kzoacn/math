import ECSolve.HKZMinors

/-!
# Height bounds for a positive definite Gram matrix

The three exponents `d p h` bound the initial denominator, the multiplier
of the scaled minors, and the squared lengths of the current generators.
A projection increases the second exponent by at most `d + h`.
-/

namespace ECSolve.HKZ

open Matrix
open DLog.RationalGeometry (QMat castMatrix)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
open DLog.Kannan (project)
open DLog.Triangular (Mat Positive triangularize)
open BinaryEC.ThetaBox (FractionBits Fits Within)
open BinaryEC.Poisson (qform)

variable {n k d p h b e : ℕ}

def Diag (G : QMat n) (h : ℕ) : Prop :=
  ∀ i, G i i ≤ (2 : ℚ)^h

def IntegerBits (M : Block n k) (b : ℕ) : Prop :=
  ∀ i j, |M i j| ≤ (2 : ℤ)^b

structure Height (G : QMat n) (d p h : ℕ) : Prop where
  valid : Valid G
  diag : Diag G h
  scale : ∃ D P : ℕ, 0 < D ∧ D ≤ 2^d ∧ 0 < P ∧ P ≤ 2^p ∧ MinorScale G D P

theorem IntegerBits.mono {M : Block n k} (hb : IntegerBits M b) (he : b ≤ e) :
    IntegerBits M e :=
  fun i j => (hb i j).trans (pow_le_pow_right₀ (by norm_num) he)

theorem Diag.mono {G : QMat n} (ha : Diag G h) (he : h ≤ e) : Diag G e :=
  fun i => (ha i).trans (pow_le_pow_right₀ (by norm_num) he)

theorem Height.mono {G : QMat n} (ha : Height G d p h) {d' p' h' : ℕ}
    (hd : d ≤ d') (hp : p ≤ p') (hh : h ≤ h') : Height G d' p' h' := by
  obtain ⟨D, P, hd₀, hd₁, hp₀, hp₁, hi⟩ := ha.scale
  exact ⟨ha.valid, ha.diag.mono hh, D, P, hd₀,
    hd₁.trans (Nat.pow_le_pow_right (by decide) hd), hp₀,
    hp₁.trans (Nat.pow_le_pow_right (by decide) hp), hi⟩

theorem height_of_entries {G : QMat n} (hg : Valid G) (hf : ∀ i j, FractionBits (G i j) h) :
    Height G (h*n*n) 0 h := by
  obtain ⟨D, hd, hu, hi⟩ := common_denominator hf
  refine ⟨hg, ?_, D, 1, hd, hu, by decide, by simp, hi.minors⟩
  intro i
  have he := (hf i i).1
  have hq : (1 : ℚ) ≤ (G i i).den := by
    exact_mod_cast (show 1 ≤ (G i i).den from (G i i).den_pos)
  calc
    G i i ≤ |G i i| := le_abs_self _
    _ ≤ (G i i).den * |G i i| := le_mul_of_one_le_left (abs_nonneg _) hq
    _ = |((G i i).num : ℚ)| := by
      rw [← Rat.den_mul_eq_num, abs_mul, abs_of_nonneg (show 0 ≤ ((G i i).den : ℚ) by positivity)]
    _ ≤ _ := by exact_mod_cast he

theorem gram_symmetric {G : QMat n} (hg : Valid G) : (castMatrix G)ᵀ = castMatrix G := by
  obtain ⟨F, _, he⟩ := hg
  rw [he, transpose_mul, transpose_transpose]

theorem gram_entry_symm {G : QMat n} (hg : Valid G) (i j : Fin n) : G i j = G j i := by
  have he : (G i j : ℝ) = (G j i : ℝ) := congrArg (fun A : Mat n => A j i) (gram_symmetric hg)
  exact_mod_cast he

theorem gram_unit {G : QMat n} (hg : Valid G) : IsUnit (castMatrix G).det := by
  obtain ⟨F, hf, he⟩ := hg
  rw [he, det_mul, det_transpose]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero hf hf)

theorem gram_nonneg {G : QMat n} (hg : Valid G) (x : Fin n → ℝ) : 0 ≤ qform (castMatrix G) x := by
  obtain ⟨F, _, he⟩ := hg
  rw [qform, he, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem gram_triangular {G : QMat n} (hg : Valid G) :
    ∃ R : Mat n, Positive R ∧ castMatrix G = Rᵀ * R := by
  obtain ⟨F, hf, he⟩ := hg
  obtain ⟨U, hu, ht⟩ := triangularize hf
  exact ⟨U * F, ht, by rw [he, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ,
    hu, Matrix.one_mul]⟩

theorem Diag.entries {G : QMat n} (hh : Diag G h) (hg : Valid G) (i j : Fin n) :
    |G i j| ≤ (2 : ℚ)^h := by
  have hp : (2 : ℝ) * |(G i j : ℝ)| ≤ (G i i : ℝ) + (G j j : ℝ) := by
    obtain ⟨F, _, he⟩ := hg
    change 2 * |castMatrix G i j| ≤ castMatrix G i i + castMatrix G j j
    rw [he, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← Finset.sum_add_distrib]
    apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    simp only [transpose_apply, abs_mul]
    nlinarith only [sq_nonneg (|F u i| - |F u j|), sq_abs (F u i), sq_abs (F u j)]
  have hp' : (2 : ℚ) * |G i j| ≤ G i i + G j j := by exact_mod_cast hp
  linarith only [hp', hh i, hh j]

theorem Diag.within {G : QMat n} (hh : Diag G h) (hg : Valid G) :
    Within (castMatrix G) ((2 : ℝ)^h) := by
  intro i j
  rw [Real.norm_eq_abs]
  change |(G i j : ℝ)| ≤ _
  exact_mod_cast hh.entries hg i j

theorem Height.entries {G : QMat n} (hs : Height G d p h) (i j : Fin n) :
    FractionBits (G i j) (p+d+h) := by
  obtain ⟨D, P, hd, hD, hp, hP, hi⟩ := hs.scale
  obtain ⟨z, hz⟩ := hi.integral i j
  have he : ((P*D : ℕ) : ℝ) * (G i j : ℝ) = (z : ℝ) := by exact_mod_cast hz
  have hPD : P * D ≤ 2^(p+d) := by rw [pow_add]; exact Nat.mul_le_mul hP hD
  apply BinaryEC.ThetaBox.fraction_bits (Nat.mul_pos hp hd)
    (hPD.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))) he
  rw [← he, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), pow_add _ (p+d)]
  exact mul_le_mul (by exact_mod_cast hPD) (by exact_mod_cast hs.diag.entries hs.valid i j)
    (abs_nonneg _) (by positivity)

theorem Height.rebase {G : QMat n} (hs : Height G d p h) {M : ZMat n}
    (hu : IsUnit M) (he : Diag (change G M) e) : Height (change G M) d p e := by
  obtain ⟨D, P, hd, hD, hp, hP, hi⟩ := hs.scale
  exact ⟨hs.valid.change hu, he, D, P, hd, hD, hp, hP, hi.change M⟩

theorem Diag.project {G : QMat (n+1)} (hh : Diag G h) (hg : Valid G) :
    Diag (DLog.Kannan.project G) h := by
  intro i
  simp only [DLog.Kannan.project, DLog.FastMatrix.tabulate_eq, of_apply]
  rw [gram_entry_symm hg 0 i.succ]
  exact (sub_le_self _ (div_nonneg (mul_self_nonneg _) (gram_head_pos hg).le)).trans (hh _)

theorem Height.project {G : QMat (n+1)} (hs : Height G d p h) :
    Height (DLog.Kannan.project G) d (p+d+h) h := by
  obtain ⟨D, P, hd, hD, hp, hP, hi⟩ := hs.scale
  obtain ⟨Q, hq, he, hQ⟩ := hi.next hs.valid hd hp
  refine ⟨DLog.ReductionSpec.project_valid hs.valid, hs.diag.project hs.valid,
    D, Q, hd, hD, hq, ?_, hQ⟩
  have h : (Q : ℚ) ≤ 2^(p+d+h) := by
    rw [he, pow_add, pow_add]
    exact mul_le_mul (mul_le_mul (by exact_mod_cast hP) (by exact_mod_cast hD)
      (by positivity) (by positivity)) (hs.diag 0) (gram_head_pos hs.valid).le (by positivity)
  exact_mod_cast h

/-- A nonzero scaled determinant is an integer of absolute value at least one. -/
theorem Height.det_inverse {G : QMat n} (hs : Height G d p h) :
    ‖(castMatrix G).det‖⁻¹ ≤ (2 : ℝ)^(p+d*n) := by
  obtain ⟨D, P, hd, hD, hp, hP, hi⟩ := hs.scale
  obtain ⟨z, hz⟩ := hi.det
  have hne := (gram_unit hs.valid).ne_zero
  have he : (P : ℝ) * (D : ℝ)^n * (castMatrix G).det = z := by
    rw [← DLog.RationalGeometry.cast_det]
    exact_mod_cast hz
  have hz' : z ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at he
    exact mul_ne_zero (by positivity) hne he
  rw [Real.norm_eq_abs, inv_le_iff_one_le_mul₀ (abs_pos.mpr hne)]
  calc
    (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz'
    _ = (P : ℝ) * (D : ℝ)^n * |(castMatrix G).det| := by
      rw [← he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (P:ℝ) * (D:ℝ)^n)]
    _ ≤ _ := by
      rw [pow_add, pow_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast hP)
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hD) _) (by positivity)
        (by positivity)) (abs_nonneg _)

def inverseBits (n d p h : ℕ) : ℕ := p + d*n + (n*n+h*n)

theorem Height.inverse {G : QMat n} (hs : Height G d p h) :
    Within (castMatrix G)⁻¹ ((2 : ℝ)^(inverseBits n d p h)) := by
  have hi := (hs.diag.within hs.valid).inverse (one_le_pow₀ (by norm_num)) hs.det_inverse
  rw [Fintype.card_fin] at hi
  exact hi.mono ((Fits.pow_two _).mul (Fits.determinant n (Fits.pow_two _))).2

/-- A coordinate bound for arbitrary short vectors, including a search incumbent. -/
theorem Height.short {G : QMat n} (hs : Height G d p h)
    {z : Fin n → ℤ} (hz : DLog.GramShortest.normSq G z ≤ (2:ℚ)^b) (i : Fin n) :
    |z i| ≤ (2:ℤ)^(b+inverseBits n d p h+1) := by
  let x : Fin n → ℝ := fun j => z j
  have hx : qform (castMatrix G) x ≤ (2:ℝ)^b := by
    have he : (DLog.GramShortest.normSq G z : ℝ) = qform (castMatrix G) x := by
      rw [DLog.GramShortest.normSq, DLog.RationalGeometry.cast_dot,
        DLog.RationalGeometry.cast_mulVec, DLog.RationalGeometry.cast_int]
      rfl
    rw [← he]
    exact_mod_cast hz
  have hi := hs.inverse i i
  rw [Real.norm_eq_abs] at hi
  have hc := BinaryEC.ThetaBox.coordinate_bound (gram_symmetric hs.valid)
    (gram_nonneg hs.valid) (gram_unit hs.valid) x i
  have hv : |(z i:ℝ)| ≤ (2:ℝ)^(b+inverseBits n d p h+1) :=
    hc.trans ((add_le_add hx hi).trans ((Fits.pow_two b).add (Fits.pow_two _)).2)
  exact_mod_cast hv

theorem Height.basis {G : QMat n} (hs : Height G d p h) {M : ZMat n}
    (he : Diag (change G M) e) : IntegerBits M (e+inverseBits n d p h+1) := by
  have hd (j) : BinaryEC.ThetaBox.congruence (castMatrix G) M j j ≤ (2:ℝ)^e := by
    change ((DLog.Realization.castMat M)ᵀ * castMatrix G * DLog.Realization.castMat M) j j ≤ _
    rw [← DLog.GramMatrix.cast_change]
    change (change G M j j : ℝ) ≤ _
    exact_mod_cast he j
  have h := BinaryEC.ThetaBox.basis_bound (gram_symmetric hs.valid)
    (gram_nonneg hs.valid) (gram_unit hs.valid) hd hs.inverse
  intro i j
  have hi := h i j
  rw [BinaryEC.ThetaPoisson.complex_entry, Complex.norm_intCast] at hi
  exact_mod_cast hi.trans ((Fits.pow_two e).add (Fits.pow_two _)).2

end ECSolve.HKZ
