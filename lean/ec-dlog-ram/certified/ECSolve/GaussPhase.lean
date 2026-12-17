import ECSolve.ScalarPhase
import RawCells
import UnitPhase
import DyadicFactor

/-!
# From a signed coefficient array to a theta box

A fixed coordinate of length one supplies a distinguished pivot in all
dimensions, including dimension zero. The matrix numerator is Q + Qᵀ.
All divisions by two take place in the rational phase, so the modulus
can be even. The precision, interval conversion and final rounding in
this file use integers only.
-/

namespace ECSolve.Gauss
open ECSolve.Scalar BinaryEC BinaryEC.ThetaBox BinaryEC.ThetaPoisson
open BinaryEC.Poisson Matrix

abbrev Ax (d : ℕ) := Axis (Fin d)

variable {d : ℕ} (P : Phase d)

def lower : Ax d → ℤ := pair (-1) (fun i => P.lo i - 1)

def widths : Ax d → ℕ := pair 1 P.len

def numerator : Matrix (Ax d) (Ax d) ℤ :=
  period 0 0 (Matrix.of fun i j => P.Q i j + P.Q j i)

def linear : Ax d → ℚ := pair 0 (fun i => (P.L i:ℚ)/P.m)

def constant : ℚ := (P.c:ℚ)/P.m

def sideBound : ℕ := 2 + ∑ i, P.len i

def working (b : ℕ) : ℕ :=
  100*(1+(b+1)+1+(d+1)*Nat.clog 2 ((sideBound P+2)*(P.m+2)*(1+2)*((d+1)+2)))

theorem axes_card : Fintype.card (Ax d) = d+1 := by
  simp [Ax,Axis,Nat.add_comm]

theorem sideBound_ge : 2 ≤ sideBound P := Nat.le_add_right _ _

theorem widths_le (i : Ax d) : widths P i ≤ sideBound P := by
  cases i with
  | inl => exact le_trans (by decide : 1 ≤ 2) (sideBound_ge P)
  | inr j =>
    exact (Finset.single_le_sum (f:=P.len) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Nat.le_add_left _ _)

theorem widths_pos (hp : ∀ i, 0 < P.len i) (i : Ax d) : 0 < widths P i := by
  cases i with
  | inl => exact Nat.one_pos
  | inr j => exact hp j

theorem numerator_symm : (numerator P)ᵀ = numerator P := by
  ext i j
  cases i <;> cases j <;> try rfl
  exact add_comm _ _

theorem working_eq (b : ℕ) :
    working P b = precision 1 (b+1) (Fintype.card (Ax d)) (sideBound P) P.m := by
  rw [working,precision,axes_card,← Real.natCeil_logb_natCast]
  push_cast
  norm_num

theorem working_spec (b : ℕ) (hm : 0 < P.m) :
    Budget 1 (b+1) (Fintype.card (Ax d)) (sideBound P) P.m (working P b) := by
  rw [working_eq]
  exact precision_spec le_rfl (Nat.succ_pos _) Fintype.card_pos (sideBound_ge P) hm

theorem linear_rat (i : Ax d) : QReal (linear P i) := ⟨linear P i,rfl⟩

private theorem term_eq (z : Fin d → ℤ) :
    (∑ i, ∑ j, (P.Q i j : ℝ) * z i * z j) =
    (∑ i, ∑ j, (P.Q j i : ℝ) * z i * z j) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem quadratic_eq (z : Fin d → ℤ) :
    (realIndex (pair 0 z) ⬝ᵥ (phaseMatrix (numerator P) P.m *ᵥ realIndex (pair 0 z))) / 2 =
      (∑ i, ∑ j, (P.Q i j:ℝ) * z i * z j) / P.m := by
  simp only [dotProduct,mulVec,Fintype.sum_sum_type,Fintype.sum_unique,realIndex,pair,
    Sum.elim_inl,Sum.elim_inr,Int.cast_zero,zero_mul,mul_zero,zero_add]
  have he (i j : Fin d) :
      phaseMatrix (numerator P) P.m (.inr i) (.inr j) =
      ((P.Q i j:ℝ)+(P.Q j i:ℝ))/P.m := by
    change (((P.Q i j + P.Q j i:ℤ):ℝ)/P.m) = _
    rw [Int.cast_add]
  simp_rw [he,Finset.mul_sum]
  have ht (i j : Fin d) :
      (z i:ℝ) * (((P.Q i j:ℝ)+(P.Q j i:ℝ))/P.m * z j) =
      ((P.Q i j:ℝ) * z i * z j + (P.Q j i:ℝ) * z i * z j) / P.m := by ring
  simp_rw [ht,← Finset.sum_div,Finset.sum_add_distrib]
  rw [← term_eq P z]
  ring

theorem character_eq (z : Fin d → ℤ) :
    character (numerator P) P.m (fun i => (linear P i:ℝ)) (constant P) (pair 0 z) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (P.eval z : ℂ) / P.m) := by
  have hl : ((fun i => (linear P i:ℝ)) ⬝ᵥ realIndex (pair 0 z)) =
      (∑ i, (P.L i:ℝ)*z i)/P.m := by
    simp only [dotProduct,Fintype.sum_sum_type,Fintype.sum_unique,realIndex,pair,linear,
      Sum.elim_inl,Sum.elim_inr,Int.cast_zero,mul_zero,zero_add,Rat.cast_div,
      Rat.cast_intCast,Rat.cast_natCast,Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [character,phase,quadratic_eq,hl,ThetaPoisson.E,constant,Phase.eval]
  push_cast
  ring_nf

theorem box_eq :
    P.total = ∑ y ∈ Smoothing.box (lower P) (widths P),
      character (numerator P) P.m (fun i => (linear P i:ℝ)) (constant P) y := by
  refine Finset.sum_bij (fun z _ => pair 0 z) ?_ ?_ ?_ (fun z _ => (character_eq P z).symm)
  · intro z hz
    apply Fintype.mem_piFinset.mpr
    rintro (i|i)
    · change (0:ℤ) ∈ Finset.Ioc (-1) (-1 + ((1:ℕ):ℤ))
      norm_num
    · have hi := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hz i)
      change z i ∈ Finset.Ioc (P.lo i - 1) (P.lo i - 1 + P.len i)
      rw [Finset.mem_Ioc]
      omega
  · intro z _ w _ he
    exact funext (fun i => congrFun he (.inr i))
  · intro y hy
    refine ⟨fun i => y (.inr i),Fintype.mem_piFinset.mpr ?_,?_⟩
    · intro i
      have hi := Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hy (.inr i))
      change P.lo i - 1 < y (.inr i) ∧ y (.inr i) ≤ P.lo i - 1 + P.len i at hi
      change y (.inr i) ∈ Finset.Ico (P.lo i) (P.lo i + P.len i)
      rw [Finset.mem_Ico]
      omega
    · funext j
      cases j with
      | inr i => rfl
      | inl i =>
        have hi := Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hy (.inl i))
        change (-1:ℤ) < y (.inl i) ∧ y (.inl i) ≤ -1 + ((1:ℕ):ℤ) at hi
        change 0 = y (.inl i)
        omega

theorem empty (h : ¬ ∀ i, 0 < P.len i) (b : ℕ) :
    P.Accurate b (0,0) := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hz : P.len i = 0 := by omega
  have he : P.box = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hx i)
    omega
  simp [Phase.Accurate,dyadic,Phase.total,he]

def output (b prec : ℕ) (z : GaussianInt) : ℤ × ℤ :=
  let y := encodeInt (b+1) (2^(prec+1)) z
  (y.re,y.im)

theorem output_eq (b prec : ℕ) (z : GaussianInt) :
    dyadic (b+2) (output b prec z) = rounded (b+1) (decode prec z) := by
  let w : Moment.GaussianQ := ⟨decode prec z,by
    refine ⟨2^(prec+1),by positivity,z,?_⟩
    simp only [decode,Nat.cast_pow,Nat.cast_ofNat]
    field_simp⟩
  have hw : ((2^(prec+1):ℕ):ℂ) * Moment.embed w = GaussianInt.toComplex z := by
    change _ * decode prec z = _
    simp only [decode,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  change _ = decode _ (encode _ (Moment.embed w))
  rw [encode_eq_int _ (by positivity) hw,decode]
  let a := encodeInt (b+1) (2^(prec+1)) z
  change ((a.re:ℂ) + (a.im:ℂ)*Complex.I)/2^(b+2) = (a:ℂ) / _
  rw [GaussianInt.toComplex_def']

theorem output_accurate (b prec : ℕ) (z : GaussianInt)
    (he : ‖P.total - decode prec z‖ < (2:ℝ)^(-((b+1:ℕ):ℝ)-3)) :
    P.Accurate b (output b prec z) := by
  rw [Phase.Accurate,output_eq,norm_sub_rev,← dist_eq_norm_sub]
  apply (dist_triangle _ (decode prec z) _).trans
  rw [dist_eq_norm_sub,dist_eq_norm_sub]
  have hh := he.le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by linarith : -((b+1:ℕ):ℝ)-3 ≤ -((b+1:ℕ):ℝ)))
  refine (add_le_add hh (encode_error _ _)).trans ?_
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,pow_succ]
  field_simp
  norm_num

end ECSolve.Gauss
