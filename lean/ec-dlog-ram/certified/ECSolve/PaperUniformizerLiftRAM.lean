import ECSolve.PaperUniformizerLiftCanonical

namespace ECSolve.ShortBox.Teich.RAM
open Primary Polynomial Finset TraceCRT.BinaryTwo.Synthetic
variable (B : Presentation) (N : ℕ)

abbrev Word := ℕ → ℤ

def store (d q : ℕ) (f : Word) : Word :=
  let t := Vector.ofFn (fun i : Fin d => f i.val % (q:ℤ))
  fun i => if hi : i < d then t[i] else 0

@[simp] theorem store_at (d q i : ℕ) (f : Word) :
    store d q f i = if i < d then f i % (q:ℤ) else 0 := by
  by_cases h : i < d <;> simp [store,h]

noncomputable def polyAt (d : ℕ) (x : Word) : ℤ[X] := ∑ i ∈ range d, C (x i) * X^i
noncomputable def decode (x : Word) := polyAt B.degree x
noncomputable def value (x : Word) := proj B N (decode B x)

theorem coeff_decode (x : Word) (i : ℕ) :
    (decode B x).coeff i = if i < B.degree then x i else 0 := by
  simp [decode,polyAt]

theorem decode_lt (x : Word) : (decode B x).natDegree < B.degree := by
  have hd := B.degree_pos
  have he : (decode B x).natDegree ≤ B.degree-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_decode,ite_eq_right (by omega)]
  omega

theorem decode_store {q : ℕ} (hq : q = precision B N) (x : Word) (f : ℤ[X])
    (hf : f.natDegree < B.degree) (h : ∀ i < B.degree, x i = f.coeff i) :
    decode B (store B.degree q x) = compact B N f := by
  ext i
  rw [coeff_decode,store_at,hq,low_compact_coeff B N _ hf]
  split
  next hi => rw [h _ hi]
  next hi => simp [coeff_eq_zero_of_natDegree_lt (hf.trans_le (le_of_not_gt hi))]

theorem value_store {q : ℕ} (hq : q = precision B N) (x : Word) (f : ℤ[X])
    (hf : f.natDegree < B.degree) (h : ∀ i < B.degree, x i = f.coeff i) :
    value B N (store B.degree q x) = proj B N f := by
  rw [value,decode_store B N hq x f hf h,compact_proj]

def modulusWord : Word := fun i => ((B.modulus.cs[i]?).getD 0).val

theorem modulus_at (i : ℕ) : modulusWord B i = (modulus B).coeff i := by
  rw [modulus,integer_coeff,coeff_poly]
  rfl

def plus (d q : ℕ) (x y : Word) := store d q fun i => x i+y i
def neg (d q : ℕ) (x : Word) := store d q fun i => -x i

variable {q : ℕ} (hq : q = precision B N)
include hq

theorem plus_value (x y : Word) :
    value B N (plus B.degree q x y) = value B N x + value B N y := by
  unfold plus value
  rw [← map_add]
  apply value_store B N hq _ _ ((natDegree_add_le _ _).trans_lt
    (max_lt (decode_lt ..) (decode_lt ..)))
  intro i hi
  simp [coeff_decode,hi]

theorem neg_value (x : Word) :
    value B N (neg B.degree q x) = -value B N x := by
  unfold neg value
  rw [← map_neg]
  apply value_store B N hq _ _ (by rw [natDegree_neg]; exact decode_lt ..)
  intro i hi
  simp [coeff_decode,hi]

omit hq in
theorem zero_value : value B N 0 = 0 := by simp [value,decode,polyAt]

omit hq in
theorem one_value : value B N (fun i => if i = 0 then 1 else 0) = 1 := by
  simp [value,decode,polyAt,apply_ite C,ite_mul,B.degree_pos]

/-- Fused Horner step X*x+c*y modulo the monic modulus.
The highest coefficient is cancelled before storing the result. -/
def step (q : ℕ) (c : ℤ) (x y : Word) : Word :=
  let z := x (B.degree-1)
  store B.degree q fun i =>
    (if i = 0 then 0 else x (i-1)) + c*y i - z*modulusWord B i

omit hq in
theorem step_low (c : ℤ) (x y : Word) :
    (X*decode B x + C c*decode B y - C (x (B.degree-1))*modulus B).natDegree <
      B.degree := by
  have hd := B.degree_pos
  apply Nat.lt_of_le_of_lt _ (show B.degree-1 < B.degree by omega)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  rw [coeff_sub,coeff_add,coeff_X_mul,coeff_C_mul,coeff_C_mul,coeff_decode,coeff_decode]
  by_cases h : j+1 = B.degree
  · rw [show B.degree-1 = j by omega,ite_eq_left (by omega),ite_eq_right (by omega)]
    rw [show j.succ = (modulus B).natDegree by rw [modulus_degree]; exact h,(monic B).coeff_natDegree]
    ring
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [modulus_degree]; omega : (modulus B).natDegree < j+1)]
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    ring

theorem step_decode (c : ℤ) (x y : Word) :
    decode B (step B q c x y) = compact B N
      (X*decode B x + C c*decode B y - C (x (B.degree-1))*modulus B) := by
  unfold step
  dsimp only
  apply decode_store B N hq _ _ (step_low B c x y)
  intro i hi
  rw [coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul,modulus_at,coeff_decode,ite_eq_left hi]
  cases i with
  | zero => simp
  | succ j => simp [coeff_X_mul,coeff_decode,show j < B.degree by omega]

theorem step_value (c : ℤ) (x y : Word) :
    value B N (step B q c x y) = proj B N X * value B N x + proj B N (C c)*value B N y := by
  simp only [value,step_decode B N hq,compact_proj,map_sub,map_add,map_mul,proj_modulus,
    mul_zero,sub_zero]

end ECSolve.ShortBox.Teich.RAM
