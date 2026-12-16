import ECSolve.ColumnsPayload

/-!
# A linear bound in the radix for the quotient slots

The multiplier in a quotient argument is a single radix power. Its
coefficient vector has entries at most one. In each convolution row
at most one digit contributes, and shifting columns corrects only the
anchor coordinate. The resulting norm bound applies to the actual
computed forms and to every plan realized by a payload.
-/

namespace ECSolve.Columns

open ECIdentity ECIdentity.Digits Finset

variable {B d k : ℕ}

def quotientRadius (B d : ℕ) := 100*(d+1)^3*B

theorem coeff_power (hB : 0 < B) (hd : 0 < d) (hk : k < d) (i : Fin d) :
    coeff B hd (B^k) i ≤ 1 := by
  by_cases ho : B = 1
  · subst B
    simp [coeff]
    split <;> decide
  have hB' : 1 < B := by omega
  have hlt := Nat.pow_lt_pow_right hB' hk
  rw [coeff, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, zero_mul, ite_self, add_zero]
  rcases lt_trichotomy k i.val with h|h|h
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right hB' h), Nat.zero_mod]
    exact Nat.zero_le _
  · rw [h, Nat.div_self (pow_pos hB _), Nat.mod_eq_of_lt hB']
  · have he : B^k = B^i.val * B^(k-i.val) := by
      rw [← pow_add, Nat.add_sub_of_le h.le]
    rw [he, Nat.mul_div_cancel_left _ (pow_pos hB _)]
    have hdvd : B ∣ B^(k-i.val) := dvd_pow_self _ (by omega)
    rw [Nat.mod_eq_zero_of_dvd hdvd]
    exact Nat.zero_le _

theorem sparse_convolution {a : Fin d → ℕ} (ha : ∀ i, a i ≤ 1)
    (z : Word B d) (l : Fin (2*d-1)) : convolution a z l ≤ d*B := by
  have hi (i : Fin d) :
      (∑ j : Fin d, if i.val + j.val = l.val then a i * (z j).val else 0) ≤ B := by
    by_cases hex : ∃ j : Fin d, i.val + j.val = l.val
    · obtain ⟨j,hj⟩ := hex
      rw [sum_eq_single_of_mem j (mem_univ _), if_pos hj]
      · exact (Nat.mul_le_mul (ha i) (z j).isLt.le).trans_eq (one_mul _)
      · intro j' _ hne
        exact if_neg (fun he => hne (Fin.ext (by omega)))
    exact (sum_eq_zero fun j _ => if_neg (fun hj => hex ⟨j,hj⟩)).le.trans (Nat.zero_le _)
  calc
    _ ≤ ∑ _ : Fin d, B := sum_le_sum fun i _ => hi i
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

theorem power_coords (hd : 0 < d) (hk : k < d) (z : Word B d) (i : Col d) :
    |coords hd (coeff B hd (B^k)) 0 z i| ≤ ((d*B : ℕ) : ℤ) := by
  have hB := (Nat.zero_le _).trans_lt (z ⟨0,hd⟩).isLt
  have hc := coeff_power hB hd hk
  simp only [coords, pulse, Nat.cast_zero, ite_self, add_zero]
  cases i with
  | inl l =>
    simp only [raw, Sum.elim_inl, abs_of_nonneg (Int.natCast_nonneg _)]
    exact Int.ofNat_le.mpr (sparse_convolution hc z l)
  | inr j =>
    simp only [raw, Sum.elim_inr, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
    exact Int.ofNat_le.mpr ((hc j).trans (Nat.mul_pos hd hB))

theorem adjustment_mass {v : Col d → ℤ} {h : Col d → ℕ} (r : Col d)
    (hv : ∀ i, |v i| ≤ ((d*B : ℕ) : ℤ)) (hh : ∀ i, h i ≤ 6*d+2) :
    (∑ i, |adjust r h v i|) ≤ (quotientRadius B d : ℤ) := by
  let n := Fintype.card (Col d)
  have hn : n ≤ 3*(d+1) := by unfold n; rw [column_count]; omega
  have ha : (∑ i, |v i|) ≤ ((n*(d*B) : ℕ) : ℤ) := by
    simpa only [n, card_univ, nsmul_eq_mul, Nat.cast_mul] using
      sum_le_card_nsmul (univ : Finset (Col d)) (fun i => |v i|) ((d*B : ℕ) : ℤ)
        (fun i _ => hv i)
  have hb : (∑ i : Col d, |pulse r (-correction h v) i|) ≤
      ((n*(d*B*(6*d+2)) : ℕ) : ℤ) := by
    simp only [abs_pulse, abs_neg]
    simp only [pulse, sum_ite_eq', mem_univ, if_true]
    exact correction_bound hv hh
  refine (sum_le_sum (s := univ) fun i _ => abs_add_le (v i) (pulse r (-correction h v) i)).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add ha hb).trans ?_
  rw [← Nat.cast_add]
  apply Int.ofNat_le.mpr
  calc
    _ = n*(d*B)*(6*d+3) := by ring
    _ ≤ 3*(d+1)*((d+1)*B)*(6*(d+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul hn (Nat.mul_le_mul_right _ (Nat.le_succ _))) (by omega)
    _ = 18*(d+1)^3*B := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 18 ≤ 100))

theorem power_mass (hd : 0 < d) {h : Col d → ℕ} (hh : ∀ i, h i ≤ 6*d+2)
    (hk : k < d) (z : Word B d) :
    (∑ r, |forms B hd h (B^k) 0 z r|) ≤ (quotientRadius B d : ℤ) :=
  adjustment_mass (first hd) (power_coords hd hk z) hh

variable {w : Word B d} {j : ℕ}

theorem quotient_exponent_lt (hj : j < (schedule w).length) (i : Fin (Edge.quotientCount w j)) :
    (Edge.quotientArg w j i).2 < d := by
  have h := (piece_bound hj).2.2.2
  unfold Edge.quotientArg
  cases Edge.enumerate (Edge.QuotientSlot w j) i with
  | inl a => exact h
  | inr k => exact (mem_range.mp k.property).trans h

variable {K : Type*} [Field K] {hd : 0 < d} {D : Payload K d}

theorem payload_quotient_mass (D : Payload K d) (hd : 0 < d)
    (hj : j < (schedule w).length) (i : Fin (Edge.quotientCount w j)) (z : Word B d) :
    (∑ r, |Edge.quotientForm w j (D.v B hd) i z r|) ≤ (quotientRadius B d : ℤ) :=
  power_mass hd D.h_bound (quotient_exponent_lt hj i) z

variable {A G : Type*} [AddCommGroup A] [AddCommGroup G]
    {F : Frame A K} {π : A →+ G} {u : A} {p : Plan F π u hd w}

theorem quotient_mass (H : D.Realizes p) (hj : j < (schedule w).length)
    (i : Fin (Edge.quotientCount w j)) (z : Word B d) :
    (∑ r, |Edge.quotientForm w j p.v i z r|) ≤ (quotientRadius B d : ℤ) := by
  rw [← H.v_eq]
  exact payload_quotient_mass D hd hj i z

theorem quotient_radius (H : D.Realizes p) (hj : j < (schedule w).length)
    (i : Fin (Edge.quotientCount w j)) (z : Word B d) (r : Col d) :
    (Edge.quotientForm w j p.v i z r).natAbs ≤ quotientRadius B d := by
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs]
  exact (single_le_sum (fun _ _ => abs_nonneg _) (mem_univ r)).trans (quotient_mass H hj i z)

end ECSolve.Columns
