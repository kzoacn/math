import ECSolve.Normalize

/-!
# The small-order branch and the field-size test

The scan compares successive points with a fixed target. The first scan
starts at P and stops at the first zero. When this succeeds the order
is known, and a second scan from zero solves the entire problem. When
it fails the first nine positive multiples have distinct abscissas.
-/

namespace ECSolve.Normalize
open WeierstrassCurve WeierstrassCurve.Affine ECIdentity.Search

/-- This cutoff also separates the points needed by the digit columns. -/
def cutoff (d : ℕ) := max 17 (12*d + 6)

section Trial

variable {G : Type*} [AddCommGroup G]

def Beyond (P : G) (d : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ cutoff d → i • P ≠ 0

variable {P Q A : G} {d m n k r : ℕ}

theorem Beyond.long (h : Beyond P d) : Long P :=
  fun i hi ht => h i hi (ht.trans ((show 10 ≤ 17 by decide).trans (le_max_left ..)))

theorem Beyond.order (h : Beyond P d) (hm : 0 < m) (hp : m • P = 0) :
    cutoff d < addOrderOf P := by
  have pos := addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m,hm,hp⟩)
  exact lt_of_not_ge (fun hle => h _ pos hle (addOrderOf_nsmul_eq_zero P))

/-- The two final indices count comparisons of points and additions of points. -/
inductive Trials (P Q : G) : ℕ → G → Option ℕ → ℕ → ℕ → Prop
  | empty (A : G) : Trials P Q 0 A none 0 0
  | found {n : ℕ} {A : G} (hit : A = Q) : Trials P Q (n+1) A (some 0) 1 0
  | step {n t a : ℕ} {A : G} {z : Option ℕ} (miss : A ≠ Q)
      (tail : Trials P Q n (A+P) z t a) :
      Trials P Q (n+1) A (z.map Nat.succ) (t+1) (a+1)

variable {a t : ℕ} {z : Option ℕ}

theorem Trials.bound (h : Trials P Q n A z t a) : a ≤ t ∧ t ≤ n := by
  induction h with
  | empty => exact ⟨le_rfl,le_rfl⟩
  | found => exact ⟨Nat.zero_le _,Nat.succ_le_succ (Nat.zero_le _)⟩
  | step _ _ ih => exact ⟨Nat.succ_le_succ ih.1,Nat.succ_le_succ ih.2⟩

def Earliest (P Q A : G) (n : ℕ) : Option ℕ → Prop
  | none => ∀ i : ℕ, i < n → A + i • P ≠ Q
  | some k => k < n ∧ A + k • P = Q ∧ ∀ i : ℕ, A + i • P = Q → k ≤ i

theorem Trials.earliest (h : Trials P Q n A z t a) : Earliest P Q A n z := by
  induction h with
  | empty => exact fun i hi => (Nat.not_lt_zero _ hi).elim
  | found hit => exact ⟨Nat.succ_pos _,by rw [zero_smul,add_zero,hit],fun _ _ => Nat.zero_le _⟩
  | @step n t a A z miss tail ih =>
    have hs (i : ℕ) : A + (i+1) • P = A+P+i • P := by
      rw [succ_nsmul,add_comm (i • P),add_assoc]
    cases z with
    | none =>
      intro i hi
      cases i with
      | zero => rwa [zero_smul,add_zero]
      | succ i =>
        rw [hs]
        exact ih i (Nat.lt_of_succ_lt_succ hi)
    | some k =>
      refine ⟨Nat.succ_lt_succ ih.1, (hs k).trans ih.2.1,?_⟩
      intro i he
      cases i with
      | zero => exact (miss (by simpa only [zero_smul,add_zero] using he)).elim
      | succ i =>
        rw [hs] at he
        exact Nat.succ_le_succ (ih.2.2 _ he)

variable [DecidableEq G]

def trial (P Q : G) : ℕ → G → Option ℕ
  | 0,_ => none
  | n+1,A => if A = Q then some 0 else (trial P Q n (A+P)).map Nat.succ

theorem trial_runs (P Q A : G) (n : ℕ) : ∃ t a, Trials P Q n A (trial P Q n A) t a := by
  induction n generalizing A with
  | zero => exact ⟨_,_,.empty A⟩
  | succ n ih =>
    rw [trial]
    split
    · exact ⟨_,_,.found ‹_›⟩
    obtain ⟨t,a,hs⟩ := ih (A+P)
    exact ⟨_,_,.step ‹_› hs⟩

theorem trial_spec (P Q A : G) (n : ℕ) : Earliest P Q A n (trial P Q n A) := by
  obtain ⟨_,_,ht⟩ := trial_runs P Q A n
  exact ht.earliest

def shortOrder (P : G) (d : ℕ) : Option ℕ :=
  (trial P 0 (cutoff d) P).map Nat.succ

theorem shortOrder_some (h : shortOrder P d = some r) :
    r = addOrderOf P ∧ 0 < r ∧ r ≤ cutoff d := by
  have hs := trial_spec P 0 P (cutoff d)
  unfold shortOrder at h
  cases ht : trial P 0 (cutoff d) P with
  | none => rw [ht,Option.map_none] at h; contradiction
  | some k =>
    rw [ht,Option.map_some,Option.some.injEq] at h
    subst r
    rw [ht] at hs
    have hz : (k+1) • P = 0 := by rw [succ_nsmul,add_comm]; exact hs.2.1
    have pos := addOrderOf_pos_iff.mpr
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k+1,Nat.succ_pos _,hz⟩)
    have he : P + (addOrderOf P - 1) • P = 0 := by
      rw [add_comm,← succ_nsmul,Nat.sub_add_cancel pos,addOrderOf_nsmul_eq_zero]
    have lo := hs.2.2 _ he
    exact ⟨le_antisymm (by omega) (addOrderOf_le_of_nsmul_eq_zero (Nat.succ_pos _) hz),
      Nat.succ_pos _,hs.1⟩

theorem shortOrder_none (h : shortOrder P d = none) : Beyond P d := by
  have hs := trial_spec P 0 P (cutoff d)
  unfold shortOrder at h
  cases ht : trial P 0 (cutoff d) P with
  | some k => rw [ht,Option.map_some] at h; contradiction
  | none =>
    rw [ht] at hs
    intro i hi hb
    cases i with
    | zero => exact (Nat.lt_irrefl _ hi).elim
    | succ i =>
      rw [succ_nsmul,add_comm]
      exact hs i hb

theorem trial_valid (h : shortOrder P d = some r) (Q : G) : Valid P Q (trial P Q r 0) := by
  obtain ⟨rfl',hr,_⟩ := shortOrder_some h
  subst r
  have hs := trial_spec P Q 0 (addOrderOf P)
  cases ht : trial P Q (addOrderOf P) 0 with
  | none =>
    rw [ht] at hs
    rintro ⟨i,hi⟩
    apply hs (i % addOrderOf P) (Nat.mod_lt _ hr)
    rwa [zero_add,mod_addOrderOf_nsmul]
  | some k =>
    rw [ht] at hs
    exact valid_hit hs.1 (by simpa only [zero_add] using hs.2.1)

end Trial

section Cardinality

variable {K : Type*} [Field K] [DecidableEq K] {W : Affine K} {P : W.Point} {d : ℕ}

theorem Beyond.field [Fintype K] (h : Beyond P d) : 9 ≤ Fintype.card K := by
  let f : Fin 9 → K := fun i => xCoord ((i.val+1) • P)
  have h0 (i : Fin 9) : (i.val+1) • P ≠ 0 :=
    h.long _ (Nat.succ_pos _) (by omega)
  have inj : Function.Injective f := by
    intro i j he
    have hp := (Point.X_eq_iff (h₁ := coordinates (h0 i)) (h₂ := coordinates (h0 j))).mp he
    rw [point_coordinates (h0 i),point_coordinates (h0 j)] at hp
    rcases hp with heq | hneg
    · have hs := h.long.separate (by omega) (by omega) heq
      exact Fin.ext (Nat.succ.inj hs)
    by_contra hne
    have hm : i.val+1+(j.val+1) ≤ cutoff d := by
      apply le_trans _ (show 17 ≤ cutoff d from le_max_left ..)
      omega
    apply h _ (by omega) hm
    rw [add_smul,hneg,neg_add_cancel]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj

end Cardinality
end ECSolve.Normalize
