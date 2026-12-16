import ECSolve.PaperSpherePrefix
import ECSolve.NormalizeDriver

namespace ECSolve.FineDigits.Sphere
open Finset ECIdentity.Search ECIdentity.Support Normalize.Driver
variable {K G : Type*} [Field K] [DecidableEq K] [AddGroup G]
  {P Q : G} {m a B : ℕ} {w₀ w : ℕ → K}

def Replies (B a m : ℕ) (f : Prefixes K) (w₀ w : ℕ → K) : Prop :=
  (∀ u ≤ m, f.base (u+1) ≠ 0 ↔ ∃ J ≤ radius B a, total w₀ B a 1 (u+1) J ≠ 0) ∧
  (∀ u ≤ m, f.mark u ≠ 0 ↔ ∃ J ≤ radius B a, total w B a 0 u J ≠ 0)

omit [DecidableEq K] in
theorem test (hB : Odd B) {lo hi : ℕ} (hc : hi ≤ B^a)
    (uniq : ∀ i ∈ Ico lo hi, w i ≠ 0 → ∀ j ∈ Ico lo hi, w j ≠ 0 → i = j) :
    (∃ J ≤ radius B a, total w B a lo hi J ≠ 0) ↔ (∑ i ∈ Ico lo hi, w i) ≠ 0 := by
  rw [detects w hB hc uniq]
  constructor
  · rintro ⟨i,hi',h⟩
    rw [sum_eq_single_of_mem i hi' (fun j hj hne => by
      by_contra hh
      exact hne (uniq j hj hh i hi' h))]
    exact h
  · intro h
    by_contra! hn
    exact h (sum_eq_zero hn)

omit [DecidableEq K] in
theorem growth {H : ℕ → Prop} {j v : ℕ} {xs : List ℕ} (g : Grow H m j xs v) :
    min (2^j) m ≤ v ∧ ∀ u ∈ xs, u ≤ v := by
  induction g with
  | stop => simp
  | @more j xs V _ _ ih =>
    have h := (min_le_min_right m (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_succ j))).trans ih.1
    exact ⟨h,fun u hu => (List.mem_cons.mp hu).elim (fun he => he ▸ h) (ih.2 _)⟩

theorem run {f : Prefixes K} (hB : Odd B) (hc : m+1 ≤ B^a)
    (hr : Replies B a m f w₀ w) (hm : 0 < m) (hp : m • P = 0)
    (hw₀ : Detects P 0 w₀) (hw : Detects P Q w) :
    Executed P Q m w₀ w (f.run m) := by
  obtain ⟨⟨t,tr,_⟩,cert⟩ := weighted_trajectory hw₀ hw hm hp
  have c := cert t tr
  have bound := c.period.le.trans (addOrderOf_le_of_nsmul_eq_zero hm hp)
  have ht := Nat.clog_mono_right 2 bound
  obtain ⟨v,i,g,b,hi⟩ := tr.1
  obtain ⟨_,skip,⟨_,upper⟩,hsum,hn,_⟩ := first_doubling hw₀ hm hp
  have hit : Positive w₀ (min (2^Nat.clog 2 (addOrderOf P)) m) := by
    unfold Positive
    rw [hsum]
    exact hn
  obtain ⟨_,g',_,_⟩ := Grow.first (H := Positive w₀) (fun j hj h => h (skip j hj)) hit
  have eq := (g.unique g').2
  rw [← eq] at upper hit
  have hv : v ≤ m := eq.le.trans (min_le_right _ _)
  have base (u : ℕ) (hu : u ≤ v) : f.base (u+1) ≠ 0 ↔ Positive w₀ u := by
    have hs : Ico 1 (u+1) = Icc 1 u := by ext; simp
    rw [hr.1 u (by omega),Positive,← hs]
    apply test hB (by omega)
    intro j hj hj' k hk hk'
    rw [mem_Ico] at hj hk
    exact (first_positive_hit hj.1 (by omega) ((hw₀ j).mp hj')).trans
      (first_positive_hit hk.1 (by omega) ((hw₀ k).mp hk')).symm
  have hz : f.base 1 = 0 := by
    by_contra h
    exact (base 0 (Nat.zero_le _)).mp h (by simp)
  have order (u : ℕ) (hu : u ≤ v) :
      orderTest (f.get (.base 1)) (f.get (positive u)) = true ↔ Positive w₀ u := by
    simpa [orderTest,Prefixes.get,positive,hz] using base u hu
  have mark (u : ℕ) (hu : u ≤ t.period) :
      markTest (f.get (.mark u)) = true ↔ Initial w u := by
    rw [markTest,Prefixes.get,decide_eq_true_eq,hr.2 u (hu.trans bound),Initial,← Nat.Ico_zero_eq_range]
    apply test hB (by omega)
    intro j hj hj' k hk hk'
    rw [mem_Ico] at hj hk
    exact unique_in_interval (by rw [zero_add,← c.period]; exact hu) hj.1 hj.2 hk.1 hk.2
      (((hw j).mp hj').trans ((hw k).mp hk').symm)
  have eg := execute_grow positive (orderTest (f.get (.base 1))) f.get g
    (n := Nat.clog 2 m + 1) (by rw [c.growthLength]; omega)
    (fun u hu => order u ((growth g).2 u hu))
  have eb := execute_bisect positive (orderTest (f.get (.base 1))) f.get b
    (c.refinementLength.trans ht) (fun u hu => order u
      ((b.boundary (by simp [Positive]) hit).2.2.2.2 u hu).2.le)
  have et := execute_target Request.mark markTest f.get tr.2
    (c.targetLength.trans (Nat.succ_le_succ ht)) (fun u hu => mark u (c.targetBound u hu))
  have he : f.run m = (t,calls t) := by
    rw [Prefixes.run,program,Plan.execute,Plan.execute_bind,eg]
    simp only [Plan.execute_bind,eb,← hi,et,Plan.execute,List.append_nil]
    rfl
  rw [he]
  exact executed_of_eq tr c bound

end ECSolve.FineDigits.Sphere
