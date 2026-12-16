import ThetaCoefficientBits

/-!
# Heights of individual Gaussian-rational entries in the moment recurrence

An entry of height H has a positive integer denominator at most 2^H
and a Gaussian integer numerator of absolute value at most 2^H.
The bounds are stable under the arithmetic operations needed for a
triangular solve and for the Taylor values at a vertex.
-/

noncomputable section
namespace BinaryEC.ThetaBox

open Moment

def EntryBits (H : ℕ) (x : GaussianQ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ≤ 2^H ∧ ClearedEntry d H (embed x)

variable {H J : ℕ} {x y : GaussianQ}

namespace EntryBits

theorem mono (hx : EntryBits H x) (h : H ≤ J) : EntryBits J x := by
  obtain ⟨d,hd,hD,hz,hn⟩ := hx
  exact ⟨d,hd,hD.trans (Nat.pow_le_pow_right (by decide) h),hz,
    hn.trans (pow_le_pow_right₀ (by norm_num) h)⟩

theorem natCast {n : ℕ} (hn : n ≤ 2^H) : EntryBits H (n : GaussianQ) := by
  refine ⟨1,by decide,Nat.pow_pos (by decide),?_⟩
  rw [ClearedEntry,map_natCast,Nat.cast_one,one_mul,Complex.norm_natCast]
  exact ⟨natCast_mem _ _, by exact_mod_cast hn⟩

theorem zero (H : ℕ) : EntryBits H 0 := by
  simpa only [Nat.cast_zero] using natCast (H := H) (Nat.zero_le _)

theorem one (H : ℕ) : EntryBits H 1 := by
  simpa only [Nat.cast_one] using natCast (H := H) (show 1 ≤ 2^H from Nat.pow_pos (by decide))

theorem neg (hx : EntryBits H x) : EntryBits H (-x) := by
  obtain ⟨d,hd,hD,hz,hn⟩ := hx
  refine ⟨d,hd,hD,?_⟩
  rw [ClearedEntry,map_neg,mul_neg,norm_neg]
  exact ⟨neg_mem hz,hn⟩

theorem mul (hx : EntryBits H x) (hy : EntryBits J y) : EntryBits (H+J) (x*y) := by
  obtain ⟨d,hd,hD,hx,hX⟩ := hx
  obtain ⟨e,he,hE,hy,hY⟩ := hy
  refine ⟨d*e,Nat.mul_pos hd he,by rw [pow_add]; exact Nat.mul_le_mul hD hE,?_⟩
  rw [ClearedEntry,map_mul,Nat.cast_mul,mul_mul_mul_comm,norm_mul,pow_add]
  exact ⟨mul_mem hx hy,mul_le_mul hX hY (norm_nonneg _) (by positivity)⟩

theorem add (hx : EntryBits H x) (hy : EntryBits J y) : EntryBits (H+J+1) (x+y) := by
  obtain ⟨d,hd,hD,hx,hX⟩ := hx
  obtain ⟨e,he,hE,hy,hY⟩ := hy
  have hd' : (d:ℝ) ≤ 2^H := by exact_mod_cast hD
  have he' : (e:ℝ) ≤ 2^J := by exact_mod_cast hE
  refine ⟨d*e,Nat.mul_pos hd he,?_,?_⟩
  · apply (Nat.mul_le_mul hD hE).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  rw [ClearedEntry,map_add,Nat.cast_mul,mul_add, mul_right_comm (d:ℂ) _ (embed x),
    mul_assoc (d:ℂ) (e:ℂ) (embed y)]
  refine ⟨add_mem (mul_mem hx (natCast_mem _ _)) (mul_mem (natCast_mem _ _) hy),?_⟩
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_natCast,norm_mul (d:ℂ) ((e:ℂ)*embed y),Complex.norm_natCast,
    pow_succ, mul_two,pow_add]
  exact add_le_add (mul_le_mul hX he' (by positivity) (by positivity))
    (mul_le_mul hd' hY (norm_nonneg _) (by positivity))

theorem sub (hx : EntryBits H x) (hy : EntryBits J y) : EntryBits (H+J+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem div_nat (hx : EntryBits H x) {n : ℕ} (hn : 0 < n) (hJ : n ≤ 2^J) :
    EntryBits (H+J) (x / (n:GaussianQ)) := by
  obtain ⟨d,hd,hD,hz,hX⟩ := hx
  refine ⟨d*n,Nat.mul_pos hd hn,by rw [pow_add]; exact Nat.mul_le_mul hD hJ,?_⟩
  rw [ClearedEntry,map_div₀,map_natCast,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _
    (Nat.cast_ne_zero.mpr hn.ne')]
  exact ⟨hz,hX.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))⟩

theorem pow (hx : EntryBits H x) (n : ℕ) : EntryBits (H*n) (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one _
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hx

theorem sum_finset {α : Type*} (s : Finset α) {f : α → GaussianQ}
    (hf : ∀ i ∈ s, EntryBits H (f i)) :
    EntryBits ((H+1)*s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha]
    have h := (hf a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    exact h.mono (by rw [Nat.mul_succ]; omega)

theorem sum {α : Type*} [Fintype α] {f : α → GaussianQ} (hf : ∀ i, EntryBits H (f i)) :
    EntryBits ((H+1)*Fintype.card α) (∑ i, f i) := by
  simpa only [Finset.card_univ] using sum_finset (H := H) (f := f)
    Finset.univ (fun i _ => hf i)

theorem prod_finset {α : Type*} (s : Finset α) {f : α → GaussianQ}
    (hf : ∀ i ∈ s, EntryBits H (f i)) :
    EntryBits (H*s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one _
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.mul_succ,add_comm]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem prod {α : Type*} [Fintype α] {f : α → GaussianQ} (hf : ∀ i, EntryBits H (f i)) :
    EntryBits (H*Fintype.card α) (∏ i, f i) := by
  simpa only [Finset.card_univ] using prod_finset (H := H) (f := f)
    Finset.univ (fun i _ => hf i)

/-- Extract the power of two in a denominator. Its exponent bounds
the minimal scaling used by the modular moment recurrence. -/
theorem height (hx : EntryBits H x) : Moment.height x ≤ H := by
  classical
  obtain ⟨d,hd,hD,hz,_⟩ := hx
  obtain ⟨j,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  have hmp : 0 < m := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn] at he
    simp [he] at hd
  have hj : j ≤ H := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    exact (Nat.le_mul_of_pos_right _ hmp).trans (he ▸ hD)
  have h : OddDen ((2:ℂ)^j * embed x) := by
    refine ⟨m,hm,?_⟩
    rw [he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hz
    rw [← mul_assoc,mul_comm (m:ℂ)]
    exact hz
  exact (Nat.find_min' (oddDen_exists x) h).trans hj

end EntryBits
/-- Denominator growth in the forward recurrence. Each stage adds the
size of e, one addition bit and at most d+2j division bits. -/
def forwardBits (d j H : ℕ) : ℕ := (j+1)*(d+2*j+H+1)

/-- Multiplying j copies of x and dividing by j! costs at most Hj+j² bits. -/
def vertexBits (j H : ℕ) : ℕ := H*j+j^2

theorem forwardBits_mono {d d' j j' : ℕ} (hd : d ≤ d') (hj : j ≤ j') (hH : H ≤ J) :
    forwardBits d j H ≤ forwardBits d' j' J := by
  unfold forwardBits
  gcongr

theorem vertexBits_mono {j j' : ℕ} (hj : j ≤ j') (hH : H ≤ J) :
    vertexBits j H ≤ vertexBits j' J := by
  unfold vertexBits
  gcongr

private theorem indicator_bits (j k : ℕ) : EntryBits 0 (if j = k then 1 else 0) := by
  split
  · exact EntryBits.one _
  · exact EntryBits.zero _

/-- All columns satisfy the same bound, including the initial zero
dimension where division by zero in the field returns zero. -/
theorem forward_bits (d j k : ℕ) {e : GaussianQ} (he : EntryBits H e) :
    EntryBits (forwardBits d j H) (forwardEntry d e j k) := by
  unfold forwardEntry
  induction j with
  | zero =>
    rw [forward]
    by_cases hd : d = 0
    · rw [hd,Nat.cast_zero,div_zero]
      exact EntryBits.zero _
    · exact ((indicator_bits 0 k).div_nat (Nat.pos_of_ne_zero hd)
        (Nat.lt_two_pow_self (n := d)).le).mono (by simp [forwardBits]; omega)
  | succ j ih =>
    rw [forward]
    have hn : 0 < d + 2*(j+1) := by omega
    have hcast : (d:GaussianQ) + 2*((j+1:ℕ):GaussianQ) =
        ((d+2*(j+1):ℕ):GaussianQ) := by push_cast; rfl
    rw [hcast]
    refine (((indicator_bits (j+1) k).add (he.mul ih)).div_nat hn
      (Nat.lt_two_pow_self (n := d+2*(j+1))).le).mono ?_
    unfold forwardBits
    nlinarith

theorem factorial_bits (j : ℕ) : j.factorial ≤ 2^(j^2) := by
  rw [sq,pow_mul]
  exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

theorem vertex_bits (j : ℕ) {x : GaussianQ} (hx : EntryBits H x) :
    EntryBits (vertexBits j H) (x^j / (j.factorial : GaussianQ)) :=
  (hx.pow j).div_nat (Nat.factorial_pos _) (factorial_bits _)

#print axioms EntryBits.height
#print axioms EntryBits.sum
#print axioms forward_bits
#print axioms vertex_bits

end BinaryEC.ThetaBox
