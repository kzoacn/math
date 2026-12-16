import ECSolve.PaperCover
import Mathlib.Data.Rat.Floor

/-! The back substitution estimate for a triangular decomposition with
successive squared orthogonal lengths differing by at most a factor two
in the required direction. -/
namespace ECSolve.Voronoi.Metric
open ShortBox
variable {m : ℕ}

def join (k : ℤ) (x : Vec m) : Vec (m+1) := Fin.cons k x

inductive Tri : {n : ℕ} → (Vec n → ℚ) → ℚ → Prop
  | nil (d : ℚ) (h : 0 < d) : Tri (n := 0) (fun _ => 0) d
  | step {n : ℕ} {F : Vec (n+1) → ℚ} {d d' : ℚ} (c : ℚ) (hd : 0 < d)
      (ratio : d' ≤ 2*d)
      (child : ∀ k : ℤ, Tri (fun x : Vec n => F (join k x) - d*((k:ℚ)-c)^2) d') :
      Tri F d

theorem rounded (c : ℚ) (b : Fin 2) :
    ∃ k : ℤ, k % 2 = (b.val:ℤ) ∧ ((k:ℚ)-c)^2 ≤ 1 := by
  let z := (c - (b.val:ℚ) + 1)/2
  refine ⟨(b.val:ℤ)+2*⌊z⌋,by omega,?_⟩
  push_cast
  have h₁ := Int.floor_le z
  have h₂ := Int.lt_floor_add_one z
  unfold z at *
  have hh : |(b.val:ℚ)+2*⌊z⌋-c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa using pow_le_pow_left₀ (abs_nonneg _) hh 2

theorem Tri.bounds {F : Vec m → ℚ} {d : ℚ} (h : Tri F d) :
    (∀ x, 0 ≤ F x) ∧ ∀ p : Pattern m, ∃ x, parity x = p ∧ F x ≤ (2^m-1)*d := by
  induction h with
  | nil d _ =>
    refine ⟨fun _ => le_rfl, fun p => ⟨0,?_,by simp⟩⟩
    funext i
    exact Fin.elim0 i
  | @step n F d d' c hd ratio child ih =>
    constructor
    · intro x
      have he : join (x 0) (fun i : Fin n => x i.succ) = x := by
        funext i
        cases i using Fin.cases <;> rfl
      have hl := (ih (x 0)).1 (fun i => x i.succ)
      dsimp only at hl
      rw [he] at hl
      exact (mul_nonneg hd.le (sq_nonneg _)).trans (sub_nonneg.mp hl)
    · intro p
      obtain ⟨k,hk,he⟩ := rounded c (p 0)
      obtain ⟨x,hx,hl⟩ := (ih k).2 (fun i => p i.succ)
      refine ⟨join k x,?_,?_⟩
      · funext i
        cases i using Fin.cases with
        | zero => apply Fin.ext; simp [join,parity,hk]
        | succ i => exact congrFun hx i
      · rw [pow_succ]
        have hm : (0:ℚ) ≤ 2^n-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
        linarith [mul_le_mul_of_nonneg_left ratio hm, mul_le_mul_of_nonneg_left he hd.le]

def GoodHead (g : Metric (m+1)) : Prop :=
  ∃ d d' : ℚ, 0 < d ∧ d' ≤ 2*d ∧
    ∀ k : ℤ, Tri (fun x : Vec m => (g.q (join k x):ℚ) - d*(k:ℚ)^2) d'

theorem good_bounded (g : Metric (m+1)) (h : g.GoodHead) :
    g.Bounded (2^(m+1)) := by
  obtain ⟨d,d',hd,hr,hc⟩ := h
  have ht : Tri (fun x => (g.q x:ℚ)) d :=
    .step 0 hd hr (by simpa using hc)
  intro w
  obtain ⟨v,hv,hm⟩ := g.representative (parity w)
  refine ⟨v,hv,hm w rfl,?_⟩
  obtain ⟨u,hu,hle⟩ := ht.bounds.2 (parity w)
  have he : join (v 0) (fun i : Fin m => v i.succ) = v := by
    funext i
    cases i using Fin.cases <;> rfl
  have hl := (hc (v 0)).bounds.1 (fun i => v i.succ)
  rw [he] at hl
  have hvu : (g.q v:ℚ) ≤ g.q u := by exact_mod_cast hm u hu
  have hh : (v 0:ℚ)^2 ≤ 2^(m+1) := by
    apply le_of_mul_le_mul_left _ hd
    linarith
  have hi : (v 0)^2 ≤ (2:ℤ)^(m+1) := by exact_mod_cast hh
  refine (Int.abs_ediv_le_abs _ _).trans ?_
  push_cast
  have ha := sq_abs (v 0)
  have hb : 0 ≤ |v 0| *(|v 0|-1) := by
    by_cases hz : |v 0| = 0
    · simp [hz]
    exact mul_nonneg (abs_nonneg _) (by have := abs_nonneg (v 0); omega)
  nlinarith

def Reduced : {n : ℕ} → Metric n → Prop
  | 0, _ => True
  | _+1, g => g.GoodHead ∧ Reduced g.restrict

def limit (n : ℕ) := 2^n

theorem ready_of_reduced (g : Metric m) (h : g.Reduced) : Ready limit g := by
  induction m with
  | zero => trivial
  | succ n ih =>
    rw [Reduced] at h
    exact ⟨g.good_bounded h.1, ih _ h.2⟩

theorem nearest_reduced (g : Metric m) (h : g.Reduced) (f : Vec m →+ ℤ) :
    ∀ y, g.cost f (g.nearest limit f) ≤ g.cost f y :=
  nearest_correct limit g (g.ready_of_reduced h) f

/-- One prefix query per pattern and offset. The preceding list is
computed once outside the two maps. -/
def calls : ℕ → ℕ
  | 0 => 0
  | n+1 => calls n + (patterns (n+1)).length * (offsets (limit (n+1))).length

theorem calls_le (m : ℕ) : calls m ≤ 4*4^m := by
  induction m with
  | zero => decide
  | succ n ih =>
    rw [calls,patterns_length,offsets,List.length_map,List.length_range,limit]
    have h : 1 ≤ 2^(n+1) := Nat.one_le_pow _ _ (by decide)
    have he : 2^(n+1)*2^(n+1) = 4^(n+1) := by rw [← mul_pow]; rfl
    rw [pow_succ 4] at he ⊢
    nlinarith

end ECSolve.Voronoi.Metric
