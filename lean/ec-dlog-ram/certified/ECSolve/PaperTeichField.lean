import ECSolve.PaperTeich
import ECSolve.ScalarEncoding

noncomputable section
namespace ECSolve.ShortBox.Teich
open Primary TraceCRT BinaryCircle.VectorField BinaryTwo.Synthetic Polynomial Finset
variable {p : ℕ}

def integer (f : (ZMod p)[X]) : ℤ[X] :=
  ∑ i ∈ f.support, monomial i ((f.coeff i).val:ℤ)

theorem integer_coeff (f : (ZMod p)[X]) (i : ℕ) :
    (integer f).coeff i = (f.coeff i).val := by
  rw [integer,finsetSum_coeff,sum_eq_single i]
  · simp
  · intro j _ hj
    simp [coeff_monomial,hj]
  · intro hi
    simp [notMem_support_iff.mp hi]

theorem integer_map [NeZero p] (f : (ZMod p)[X]) :
    (integer f).map (Int.castRingHom (ZMod p)) = f := by
  ext
  simp [coeff_map,integer_coeff]

theorem integer_monic [Fact p.Prime] {f : (ZMod p)[X]} (hf : f.Monic) : (integer f).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one f.natDegree
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      simp [integer_coeff,coeff_eq_zero_of_natDegree_lt hi]
  · rw [integer_coeff,hf.coeff_natDegree,ZMod.val_one]; rfl

variable (B : Presentation)
def modulus := integer (poly B.modulus.cs)

theorem monic : (modulus B).Monic := integer_monic B.modulus.monic

theorem evaluate (f : ℤ[X]) :
    eval₂ (Int.castRingHom B.K) B.modulus.gen f =
      aeval B.modulus.gen (f.map (Int.castRingHom (ZMod B.p))) := by
  rw [aeval_def,eval₂_map,RingHom.ext_int (Int.castRingHom B.K) ((algebraMap (ZMod B.p) B.K).comp (Int.castRingHom (ZMod B.p)))]

def red : AdjoinRoot (modulus B) →+* B.K :=
  AdjoinRoot.lift (Int.castRingHom B.K) B.modulus.gen
    (by rw [evaluate,modulus,integer_map,B.modulus.root])

theorem kernel (x : AdjoinRoot (modulus B)) (hx : red B x = 0) :
    (B.p : AdjoinRoot (modulus B)) ∣ x := by
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [red,AdjoinRoot.lift_mk,evaluate] at hx
  have ht := congrArg value hx
  change value (aeval (gen B.modulus.cs B.degree) _) = _ at ht
  rw [value_aeval,value_zero,AdjoinRoot.mk_eq_zero] at ht
  have he : (f %ₘ modulus B).map (Int.castRingHom (ZMod B.p)) = 0 := by
    rw [map_modByMonic _ (monic B),modulus,integer_map]
    exact (modByMonic_eq_zero_iff_dvd B.modulus.monic).mpr ht
  have hd : C (B.p:ℤ) ∣ f %ₘ modulus B := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa [coeff_map] using congrArg (fun g : (ZMod B.p)[X] => g.coeff i) he
  have h := map_dvd (AdjoinRoot.mk (modulus B)) hd
  rw [← AdjoinRoot.modByMonicHom_mk (monic B),AdjoinRoot.mk_leftInverse (monic B)] at h
  simpa using h

def model : Model (AdjoinRoot (modulus B)) B.K B.p where
  reduce := red B
  lift x := AdjoinRoot.mk _ (integer (poly (List.ofFn x.coeffs)))
  section_eq x := by
    rw [red,AdjoinRoot.lift_mk,evaluate,integer_map,B.modulus.power_basis]
  kernel := kernel B


def divideCoeffs (f : ℤ[X]) (q : ℤ) :=
  ∑ i ∈ f.support, monomial i (f.coeff i / q)

theorem divideCoeffs_mul (q : ℤ) (hq : q ≠ 0) (f : ℤ[X]) :
    divideCoeffs (q • f) q = f := by
  ext i
  rw [divideCoeffs,finsetSum_coeff,sum_eq_single i]
  · simp [Int.mul_ediv_cancel_left _ hq]
  · intro j _ hj
    simp [coeff_monomial,hj]
  · intro hi
    have hh := notMem_support_iff.mp hi
    have he : q * f.coeff i = 0 := by simpa using hh
    simp [(mul_eq_zero.mp he).resolve_left hq]

def recover (D : ℕ) (w : ℤ[X]) :=
  let q := B.p^D.factorization B.p
  (red B (AdjoinRoot.mk (modulus B) (divideCoeffs (w %ₘ modulus B) q))) /
    ((D/q : ℕ) : B.K)

theorem recover_ok {D n : ℕ} (hD : 0 < D)
    (hn : D.factorization B.p ≤ n) (w : ℤ[X]) (y : AdjoinRoot (modulus B))
    (hw : Ideal.Quotient.mk (ideal _ B.p n) (AdjoinRoot.mk _ w) =
      (D : Tower (AdjoinRoot (modulus B)) B.p n) * Ideal.Quotient.mk (ideal _ B.p n) y) :
    recover B D w = red B y := by
  obtain ⟨z,hz,he⟩ := (model B).divide B.prime_p hD hn _ _ hw
  let q := B.p^D.factorization B.p
  have hq : (q:ℤ) ≠ 0 := by
    have hp := B.prime_p.pos
    unfold q
    positivity
  have hs : w %ₘ modulus B = (q:ℤ) • AdjoinRoot.modByMonicHom (monic B) z := by
    rw [← AdjoinRoot.modByMonicHom_mk (monic B),hz,← map_smul]
    simp [q,zsmul_eq_mul]
  dsimp only [recover]
  rw [hs,divideCoeffs_mul _ hq,AdjoinRoot.mk_leftInverse (monic B)]
  exact he
end ECSolve.ShortBox.Teich
