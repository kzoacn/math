import ECSolve.ScalarPInput
import ECSolve.PrimaryInput

/-!
# From field presentations to the power coordinates used by CRT

In a degree-one presentation the residue class of X can be zero.
Replacing it by 1 in that case leaves all nontrivial terms unchanged.
The algorithm reads exactly the original coordinate digits.
-/

namespace ECSolve.Scalar

open ECIdentity.Reassembly ECSolve.TraceCRT ECSolve.Primary BinaryPT
open BinaryCircle.VectorField Finset Polynomial

variable (B : Presentation)

theorem vector_sum (x : B.K) :
    (∑ i : Fin B.degree, ((x.coeffs i).val : B.K) * B.modulus.gen^i.val) = x := by
  have h : aeval B.modulus.gen (BinaryCircle.VectorField.repr x) = x := B.modulus.power_basis x
  rw [aeval_eq_sum_range' (repr_degree B.degree_pos x), ← Fin.sum_univ_eq_sum_range] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro i _
  rw [repr_coeff, dif_pos i.isLt, Algebra.smul_def,
    ← map_natCast (algebraMap (ZMod B.p) B.K), ZMod.natCast_zmod_val]

theorem nonconstant_gen (i : Fin B.degree) (hi : i.val ≠ 0) :
    B.modulus.gen ≠ 0 := by
  let x : B.K := ofFn B.modulus.cs (fun j => if j = i then 1 else 0)
  have hx : x.coeffs i = 1 := by simp [x, coeffs_ofFn]
  have h := vector_sum B x
  rw [sum_eq_single_of_mem i (mem_univ i)] at h
  · intro he
    rw [he, zero_pow hi, mul_zero] at h
    rw [← h] at hx
    change (ofFn B.modulus.cs (fun _ : Fin B.degree => (0 : ZMod B.p))).coeffs i = 1 at hx
    rw [coeffs_ofFn] at hx
    exact zero_ne_one hx
  · intro j _ hj
    simp [x, coeffs_ofFn, hj]

def root (B : Presentation) : B.K :=
  if B.modulus.gen = 0 then 1 else B.modulus.gen

theorem root_ne_zero : root B ≠ 0 := by
  unfold root
  split
  · exact one_ne_zero
  · assumption

theorem root_pow (i : Fin B.degree) : root B ^ i.val = B.modulus.gen ^ i.val := by
  by_cases hi : i.val = 0
  · simp only [hi, pow_zero]
  · rw [root, if_neg (nonconstant_gen B i hi)]

def encoding (B : Presentation) : Encoding B.K where
  p := B.p
  m := B.degree
  hm := B.degree_pos
  α := root B
  hα := root_ne_zero B
  digits x i := (x.coeffs i).val
  small _ _ := ZMod.val_lt _
  represents x := by simpa only [root_pow] using vector_sum B x

theorem encoding_bits {I : Type} {X : I → Tree} {F : I → Presentation} (h : P X F) :
    PEncoding X (fun i => encoding (F i)) := by
  have hf := InputBits.field h
  have hg := (PField.zmod (InputBits.prime h)).extensionGen
    (fun i => (F i).modulus) (InputBits.modulus h) (InputBits.degree h) (InputBits.degree_small h)
  refine ⟨hf, InputBits.prime h, InputBits.degree h, InputBits.degree_small h,
    (hf.isZero hg).ite hf.one hg, ?_⟩
  intro J Y ι _ x j hx hj
  exact (hx.vectorCoeff hj).zval

end ECSolve.Scalar
