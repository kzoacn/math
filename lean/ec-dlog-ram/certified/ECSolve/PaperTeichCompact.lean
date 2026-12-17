import ECSolve.PaperTeichGrid

noncomputable section
namespace ECSolve.ShortBox.Teich
open Primary Polynomial Finset ECIdentity.Reassembly
variable (B : Presentation) (D : ℕ)

def precision := B.p^(height B D+1)

theorem prec_pos : 0 < precision B D := pow_pos B.prime_p.pos _

def compact (f : ℤ[X]) :=
  integer ((f %ₘ modulus B).map (Int.castRingHom (ZMod (precision B D))))

theorem modulus_degree : (modulus B).natDegree = B.degree := by
  have hh := (monic B).natDegree_map (Int.castRingHom (ZMod B.p))
  rw [modulus,integer_map,B.modulus.degree] at hh
  exact hh.symm

theorem compact_degree (f : ℤ[X]) : (compact B D f).natDegree < B.degree := by
  have h := modulus_degree B
  have hn : modulus B ≠ 1 := fun he => by
    rw [he,natDegree_one] at h
    exact B.degree_pos.ne h
  have hl := natDegree_modByMonic_lt f (monic B) hn
  rw [h] at hl
  apply Nat.lt_of_le_of_lt _ hl
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [compact,integer_coeff,coeff_map,coeff_eq_zero_of_natDegree_lt hi,map_zero]
  simp

theorem compact_size (f : ℤ[X]) :
    size (compact B D f) ≤ B.degree * precision B D := by
  let _ : NeZero (precision B D) := ⟨(prec_pos B D).ne'⟩
  have hs : (compact B D f).support ⊆ range B.degree := fun _ hi =>
    mem_range.mpr ((le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans_lt (compact_degree B D f))
  rw [size_extend _ hs]
  apply (sum_le_sum (s := range B.degree) (g := fun _ => precision B D) ?_).trans
  · simp
  · intro i _
    rw [compact,integer_coeff,Int.natAbs_natCast]
    exact (ZMod.val_lt _).le

theorem compact_proj (f : ℤ[X]) : proj B D (compact B D f) = proj B D f := by
  let _ : NeZero (precision B D) := ⟨(prec_pos B D).ne'⟩
  let q := precision B D
  let r := f %ₘ modulus B
  have hd : C (q:ℤ) ∣ compact B D f - r := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have he : (compact B D f - r).map (Int.castRingHom (ZMod q)) = 0 := by
      rw [Polynomial.map_sub,compact,integer_map]
      exact sub_self _
    simpa [coeff_map] using congrArg (fun h : (ZMod q)[X] => h.coeff i) he
  have hr : AdjoinRoot.mk (modulus B) r = AdjoinRoot.mk (modulus B) f := by
    rw [show r = _ from (AdjoinRoot.modByMonicHom_mk (monic B) f).symm,
      AdjoinRoot.mk_leftInverse (monic B)]
  have hm := map_dvd (AdjoinRoot.mk (modulus B)) hd
  rw [map_sub,hr] at hm
  rw [proj,RingHom.comp_apply,RingHom.comp_apply,Ideal.Quotient.eq,ideal,
    Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  simpa [q,precision] using hm

def fast (f : ℤ[X]) (e : ℕ) : ℤ[X] :=
  if _h : e = 0 then 1 else
    let a := fast f (e/2)
    compact B D (a*a* f^(e%2))
termination_by e

theorem fast_proj (f : ℤ[X]) (e : ℕ) :
    proj B D (fast B D f e) = proj B D f ^ e := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    rw [fast]
    split
    next h => simp [h]
    next h =>
      rw [compact_proj,map_mul,map_mul,map_pow,ih _ (by omega),← pow_add,← pow_add]
      congr 1
      omega

def digit (x : B.K) :=
  compact B D (fast B D (integer (TraceCRT.BinaryTwo.Synthetic.poly (List.ofFn x.coeffs)))
    (B.p^(height B D)))

theorem digit_proj (x : B.K) : proj B D (digit B D x) = lift B D x := by
  rw [digit,compact_proj,fast_proj]
  change _ = Ideal.Quotient.mk (ideal _ B.p (height B D)) ((model B).lift x ^ B.p^(height B D))
  rw [map_pow]
  rfl

def product {I : Type*} [Fintype I] (b : I → B.K) (e : I → ℕ) :=
  ∏ i, digit B D (b i) ^ e i

theorem product_proj {I : Type*} [Fintype I] (b : I → B.K) (e : I → ℕ) :
    proj B D (product B D b e) = lift B D (∏ i, b i ^ e i) := by
  simp [product,map_prod,digit_proj]

theorem product_degree {I : Type*} [Fintype I] (b : I → B.K) (e : I → ℕ) :
    (product B D b e).natDegree ≤ (∑ i, e i) * (B.degree-1) := by
  rw [sum_mul]
  refine (natDegree_prod_le _ _).trans (sum_le_sum fun i _ => natDegree_pow_le.trans
    (Nat.mul_le_mul_left _ ?_))
  exact Nat.le_sub_one_of_lt (compact_degree B D _)

theorem product_size {I : Type*} [Fintype I] (b : I → B.K) (e : I → ℕ) :
    size (product B D b e) ≤ (B.degree * precision B D)^(∑ i, e i) := by
  rw [← prod_pow_eq_pow_sum]
  exact (size_prod _ _).trans (prod_le_prod fun i _ =>
    (size_pow _ _).trans (Nat.pow_le_pow_left (compact_size B D _) _))
end ECSolve.ShortBox.Teich
