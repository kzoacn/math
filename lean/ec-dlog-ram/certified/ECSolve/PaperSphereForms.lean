import ECSolve.PaperSpherePrefix
import ECSolve.PaperFineSumSet

namespace ECSolve.FineDigits.Sphere
open ECIdentity Digits Finset
attribute [local instance] Pullback.colOrder
variable {B a Y d : ℕ}

def origin (B a : ℕ) : Word (alphabet B a) a :=
  fun _ => ⟨radius B a - B/2,by unfold alphabet; omega⟩

theorem large (ha : 0 < a) : B ≤ alphabet B a := by
  have h : B/2 ≤ radius B a := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ ha)
  unfold alphabet
  omega

def offset (B : ℕ) (c : Fin a → ℕ) : Col a → ℤ :=
  Sum.elim (fun k => -(convolution c (origin B a) k : ℤ)) (fun _ => 0)

def translated (B : ℕ) (ha : 0 < a) (m u : ℕ) (z : Word (alphabet B a) a) (i : Col a) :=
  coords ha (coeff B a m) u z i + offset B (coeff B a m) i

def forms (B : ℕ) (ha : 0 < a) (h : Col a → ℕ) : Pullback.Forms (alphabet B a) a :=
  fun m u z => adjust (first ha) h (translated B ha m u z)

theorem bounded (ha : 0 < a) (w : Word Y d) {h : Col a → ℕ} (hh : ∀ i, h i ≤ 6*a+2) :
    BoundedForms ha h w (forms B ha h) := by
  intro m u hm
  have hc (i) := (coeff_bound B a m i).trans (Nat.mul_le_mul_left 2 (large ha))
  have ht (z : Word (alphabet B a) a) (i : Col a) :
      |forms B ha h m u z i| ≤ (envelope (alphabet B a) a (first ha) i : ℤ) := by
    apply adjust_bound _ hh
    intro j
    have hu := (admissible_digits hm).1
    cases j with
    | inr k =>
      simp only [translated,offset,Sum.elim_inr,add_zero]
      exact coords_bound ha hc hu z _
    | inl k =>
      have h₁ := convolution_bound _ hc z k
      have h₂ := convolution_bound _ hc (origin B a) k
      simp only [translated,coords,raw,offset,Sum.elim_inl,pulse,abs_le]
      split <;> omega
  exact ⟨adjust_affine _ _ (fun i => (coords_affine _ _ _ i).add (IntAffine.const _)),ht,
    fun z => norm_bound (by unfold alphabet; omega) column_count.le (ht z)⟩

theorem mixed {N : ℕ} (a : Fin d → ℕ) (z : Word N d) :
    expand B (convolution a z) = expand B a * expand B (fun i => (z i).val) := by
  have term (i j : Fin d) :
      (∑ k : Fin (2*d-1),
        (if i.val + j.val = k.val then a i * (z j).val else 0) * B^k.val) =
        a i * B^i.val * ((z j).val * B^j.val) := by
    let l : Fin (2*d-1) := ⟨i.val+j.val,by omega⟩
    rw [sum_eq_single_of_mem l (mem_univ _), ite_eq_left (by rfl)]
    · dsimp only [l]
      rw [pow_add]
      ring
    · intro k _ hne
      rw [ite_eq_right (fun h => hne (Fin.ext h.symm)), zero_mul]
  rw [expand, expand, expand]
  simp_rw [convolution, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun j _ => term i j

theorem translated_index (ha : 0 < a) (z : Word (alphabet B a) a) :
    index B z = (expand B (fun i => (z i).val):ℤ) -
      (expand B (fun i => (origin B a i).val):ℤ) := by
  have h : B/2 ≤ radius B a := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ ha)
  simp only [index,value,centered,origin,expand,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_sub h,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

variable {G : Type*} [AddCommGroup G] (e₁ e₂ : G)

theorem mixed_raw (B : ℕ) (c : Fin a → ℕ) {N : ℕ} (z : Word N a) :
    combine (columns B a e₁ e₂) (raw c z) =
      expand B c • (expand B (fun i => (z i).val) • e₁ - e₂) := by
  rw [combine, Fintype.sum_sum_type]
  simp only [columns, raw, Sum.elim_inl, Sum.elim_inr, neg_zsmul, natCast_zsmul,
    sum_neg_distrib, ← mul_nsmul', sum_nsmul_assoc]
  change expand B (convolution c z) • e₁ + -(expand B c • e₂) = _
  rw [mixed, mul_nsmul', nsmul_sub, sub_eq_add_neg]

theorem mixed_offset (B : ℕ) (c : Fin a → ℕ) :
    combine (columns B a e₁ e₂) (offset B c) =
      -(expand B c • (expand B (fun i => (origin B a i).val) • e₁)) := by
  rw [combine,Fintype.sum_sum_type]
  simp only [columns,offset,Sum.elim_inl,Sum.elim_inr,neg_zsmul,natCast_zsmul,
    sum_neg_distrib,← mul_nsmul',sum_nsmul_assoc,zero_smul,sum_const_zero,add_zero]
  change -(expand B (convolution c (origin B a)) • e₁) = _
  rw [mixed,mul_nsmul']

theorem combine_forms {ha : 0 < a} {h : Col a → ℕ} (hr : h (first ha) = 0)
    {w : Word Y d} (cap : Y^d ≤ B^a) (hy : 1 < Y)
    {m u : ℕ} (hm : Admissible w m u) (z : Word (alphabet B a) a) :
    combine (shift (columns B a e₁ e₂) (first ha) h) (forms B ha h m u z) =
      m • (index B z • e₁ - e₂) + u • e₁ := by
  have hsum (f g : Col a → ℤ) :
      combine (columns B a e₁ e₂) (fun i => f i + g i) =
      combine (columns B a e₁ e₂) f + combine (columns B a e₁ e₂) g := by
    simp [combine,add_smul,sum_add_distrib]
  rw [forms,adjust_exact _ hr]
  unfold translated
  rw [hsum]
  unfold coords
  rw [combine_pulse,columns_first,
    mixed_raw,mixed_offset,expand_coeff (small hm cap hy),translated_index ha,sub_smul]
  simp only [natCast_zsmul,smul_sub]
  abel

end ECSolve.FineDigits.Sphere
