import ECSolve.PaperUniformizerCoeffBatch
import ECSolve.PaperFineList

/-! Recover expressions from values on digit words. The extension witness
is used only in the proof, never to select coefficients. -/
namespace ECSolve.FineDigits.Newton.Formula
open ECIdentity Joint Digits Scalar
variable {B a n w : ℕ}

def sample (hb : 2 < B) (f : Word B a → ℤ) (x : Fin a → ℤ) : ℤ :=
  f (fun i => ⟨min (x i).toNat 2,lt_of_le_of_lt (min_le_right _ _) hb⟩)

theorem sample_eq (hb : 2 < B) (f : Word B a → ℤ) (x : Fin a → ℤ)
    {F : (Fin a → ℤ) → ℤ} (hF : ∀ z, F (digitsVec z) = f z)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 2) : sample hb f x = F x := by
  unfold sample
  rw [← hF]
  congr 1
  ext i
  simp only [digitsVec]
  have := hx i
  omega

theorem sample_coeff (hb : 2 < B) (f : Word B a → ℤ)
    {F : (Fin a → ℤ) → ℤ} (hF : ∀ z, F (digitsVec z) = f z) :
    Newton.coeff (sample hb f) = Newton.coeff F := by
  have hz := sample_eq hb f 0 hF (by simp)
  have hs (i : Fin a) := sample_eq hb f (step i) hF (by intro j; unfold step; split <;> decide)
  have hd (i j : Fin a) := sample_eq hb f (step i + step j) hF
    (by intro k; simp only [Pi.add_apply,step]; split <;> split <;> decide)
  funext t
  rcases t with _|i|⟨i,j⟩ <;> simp [Newton.coeff,Scalar.Newton.second,hz,hs,hd]

def affine (hb : 2 < B) (f : Word B a → ℤ) (X : Fin a → Formula n) :=
  let c := Newton.coeff (sample hb f)
  add (lit (c none)) (sigma (Equiv.refl _) fun i => mul (lit (c (some (.inl i)))) (X i))

def quad (hb : 2 < B) (f : Word B a → ℤ) (X : Fin a → Formula n) :=
  let c := Newton.coeff (sample hb f)
  add (affine hb f X) (sigma (Equiv.refl _) fun i => sigma (Equiv.refl _) fun j =>
    mul (lit (c (some (.inr (i,j)))))
      (if i = j then choose (X i) else if i < j then mul (X i) (X j) else lit 0))

theorem affine_eq (hb : 2 < B) {f : Word B a → ℤ} (hf : IntAffine f) (X : Fin a → Formula n)
    (x : Fin n → ℤ) (z : Word B a) (hx : ∀ i, eval x (X i) = digitsVec z i) :
    eval x (affine hb f X) = f z := by
  obtain ⟨c,v,hv⟩ := hf
  let F (u : Fin a → ℤ) := c + ∑ i, v i*u i
  have he (u : Word B a) : F (digitsVec u) = f u := (hv u).symm
  simp only [affine,eval,sigma_eval,sample_coeff hb f he,hx]
  simp [Newton.coeff,F,step,mul_ite,hv,digitsVec]

theorem quad_eq (hb : 2 < B) {f : Word B a → ℤ} (hf : Poly digitsVec 2 f)
    (X : Fin a → Formula n) (x : Fin n → ℤ) (z : Word B a)
    (hx : ∀ i, eval x (X i) = digitsVec z i) : eval x (quad hb f X) = f z := by
  obtain ⟨F,hF,he⟩ := hf.extend
  have eq := formula hF (digitsVec z)
  rw [he,Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_prod_type] at eq
  simp only [quad,affine,sigma_eval,eval,sample_coeff hb f he,hx,apply_ite (eval x),choose]
  simp only [basis,mul_one,← add_assoc] at eq
  exact eq

theorem affine_poly (hb : 2 < B) (f : Word B a → ℤ) (X : Fin a → Formula n)
    (hX : ∀ i, Poly id 1 (X i).value) : Poly id 1 (affine hb f X).value := by
  unfold value
  simp only [affine,eval,sigma_eval]
  exact (Poly.const _).add (Poly.sum fun i => (hX i).const_mul _)

theorem quad_poly (hb : 2 < B) (f : Word B a → ℤ) (X : Fin a → Formula n)
    (hX : ∀ i, Poly id 1 (X i).value) : Poly id 2 (quad hb f X).value := by
  unfold value
  simp only [quad,eval,sigma_eval]
  refine ((affine_poly hb f X hX).mono (by decide : 1 ≤ 2)).add (Poly.sum fun i =>
    Poly.sum fun j => Poly.const_mul ?_ _)
  split_ifs
  · exact (hX i).choose
  · exact (hX i).mul (hX j)
  · exact Poly.const 0

open PaperRate PaperRate.LiftedSearch Normalize Primary TraceCRT.BinaryPT

theorem radix_gt_two (D : CurveInput) : 2 < radix D := by
  let q := bitSpan D.q
  have hp : 0 < Admissible.start q := by unfold Admissible.start; positivity
  obtain ⟨u,hu⟩ := Admissible.start_even (bitSpan_gt_one D.q)
  have hx : 2 ≤ Admissible.start q := by change Admissible.start q = _ at hu; omega
  have hh := hx.trans (Admissible.bounds (selector D.presentation.p) _).1
  unfold radix Admissible.base
  dsimp only
  split <;> nlinarith

private theorem small_coeff {f : (Fin a → ℤ) → ℤ} (hf : ∀ z, (f z).natAbs ≤ 2^w) (t : Index a) :
    (Newton.coeff f t).natAbs ≤ 2^(w+2) := by
  rw [pow_add]
  rcases t with _|i|⟨i,j⟩
  · exact (hf _).trans (Nat.le_mul_of_pos_right _ (by decide))
  · exact (Int.natAbs_sub_le ..).trans ((Nat.add_le_add (hf _) (hf _)).trans (by omega))
  · unfold Newton.coeff Scalar.Newton.second
    refine (Int.natAbs_sub_le ..).trans ((Nat.add_le_add ((Int.natAbs_sub_le ..).trans
      (Nat.add_le_add ((Int.natAbs_add_le ..).trans (Nat.add_le_add (hf _) (hf _))) (hf _)))
      (hf _)).trans ?_)
    omega

theorem sample_weight (hb : 2 < B) {f : Word B a → ℤ} (hf : ∀ z, (f z).natAbs ≤ 2^w)
    (t : Index a) : (lit (n := n) (Newton.coeff (sample hb f) t)).weight ≤ w+3 := by
  have h := small_coeff (f := sample hb f) (w := w) (fun _ => hf _) t
  rw [weight]
  apply Nat.succ_le_succ
  by_cases hz : (Newton.coeff (sample hb f) t).natAbs = 0
  · simp [hz]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.log2_self_le hz).trans h)

def affineWeight (a w : ℕ) := w+3+sumWeight a (w+3+w+1)+1
def quadWeight (a w : ℕ) := affineWeight a w + sumWeight a (sumWeight a (w+3+(2*w+4)+1))+1

theorem affine_weight (hb : 2 < B) {f : Word B a → ℤ} (hf : ∀ z, (f z).natAbs ≤ 2^w)
    (X : Fin a → Formula n) (hX : ∀ i, (X i).weight ≤ w) :
    (affine hb f X).weight ≤ affineWeight a w := by
  exact Nat.add_le_add_right (Nat.add_le_add (sample_weight hb hf _) (sigma_weight _ _
    fun i => Nat.add_le_add_right (Nat.add_le_add (sample_weight hb hf _) (hX i)) _)) _

theorem quad_weight (hb : 2 < B) {f : Word B a → ℤ} (hf : ∀ z, (f z).natAbs ≤ 2^w)
    (X : Fin a → Formula n) (hX : ∀ i, (X i).weight ≤ w) :
    (quad hb f X).weight ≤ quadWeight a w := by
  refine Nat.add_le_add_right (Nat.add_le_add (affine_weight hb hf X hX) (sigma_weight _ _
    fun i => sigma_weight _ _ fun j => Nat.add_le_add_right
      (Nat.add_le_add (sample_weight hb hf _) ?_) _)) _
  have := And.intro (hX i) (hX j)
  split_ifs <;> simp [weight,choose] <;> omega

end ECSolve.FineDigits.Newton.Formula
