import ECSolve.PaperRecursion
import ECSolve.PaperShell
import Mathlib.Data.ZMod.Basic

/-! From truncated two-square coefficient vectors to the actual shell
variables in §7.1. Enumeration here specifies the finite sums. -/
namespace ECSolve.ShortBox
open Finset
variable {m : ℕ} (A H : ℕ)
abbrev Pair (m : ℕ) := Vec m × Vec m
abbrev Label (A m : ℕ) := Fin m → ZMod (A^2+1)

def normSq (z : Pair m) := ∑ i, ((z.1 i)^2 + (z.2 i)^2)

def label (X : Vec m) : Label A m := fun i => (X i : ZMod (A^2+1))

def residue (z : Pair m) := label A (fun i => z.1 i + (A:ℤ)*z.2 i)

def ball (m : ℕ) : Finset (Pair m) :=
  let s := Fintype.piFinset (fun _ : Fin m => Icc (-(H:ℤ)) (H:ℤ))
  (s ×ˢ s).filter fun z => normSq z ≤ H

theorem mem_ball (z : Pair m) : z ∈ ball H m ↔ normSq z ≤ H := by
  simp only [ball, mem_filter, mem_product, Fintype.mem_piFinset, mem_Icc]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  have le (i : Fin m) := (single_le_sum (f := fun j => (z.1 j)^2 + (z.2 j)^2)
    (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ i)).trans h
  have aux (x : ℤ) (hx : x^2 ≤ H) : -(H:ℤ) ≤ x ∧ x ≤ H := by
    have h₁ : 0 ≤ x*(x-1) := by
      rcases le_or_gt x 0 with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have h₂ : 0 ≤ x*(x+1) := by
      rcases le_or_gt 0 x with h|h
      · exact mul_nonneg h (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    constructor <;> linarith
  constructor <;> intro i <;> apply aux <;> nlinarith [le i]

def fiber (b : Label A m) := (ball H m).filter fun z => residue A z = b

def lift (X : Vec m) (z : Pair m) : Pair m :=
  (fun i => (X i - (z.1 i + (A:ℤ)*z.2 i)) / ((A:ℤ)^2+1), z.2)

def residual (X : Vec m) (u : Pair m) : Pair m :=
  (fun i => X i - ((A:ℤ)^2+1)*u.1 i - (A:ℤ)*u.2 i, u.2)

theorem recover (X : Vec m) (z : Pair m) (hz : residue A z = label A X) :
    residual A X (lift A X z) = z := by
  refine Prod.ext (funext fun i => ?_) rfl
  have e := congrFun hz i
  change ((z.1 i + (A:ℤ)*z.2 i : ℤ) : ZMod (A^2+1)) = (X i : ZMod (A^2+1)) at e
  have hd : ((A:ℤ)^2+1) ∣ X i - (z.1 i + (A:ℤ)*z.2 i) := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (A^2+1)).mp
      (show ((X i - (z.1 i + (A:ℤ)*z.2 i) : ℤ) : ZMod (A^2+1)) = 0 by
        rw [Int.cast_sub, e, sub_self])
    push_cast at h
    exact h
  dsimp [residual, lift]
  rw [mul_comm _ (_ / _), Int.ediv_mul_cancel hd]
  ring

def shells (X : Vec m) := (fiber A H (label A X)).image (lift A X)

def index (z : Pair m) : Fin (H+1) := ⟨min (normSq z).toNat H, by omega⟩

def counts (K : Type) [Field K] (b : Label A m) (j : Fin (H+1)) : K :=
  ↑(#{z ∈ fiber A H b | index H z = j})

def Relations (K : Type) [Field K] (m : ℕ) : Prop :=
  ∀ b : Label A m → K, (∀ j, ∑ z, counts A H K z j * b z = 0) → ∑ z, b z = 0

theorem mem_shells (X : Vec m) (u : Pair m) :
    u ∈ shells A H X ↔ normSq (residual A X u) ≤ H := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hb,he⟩ := mem_filter.mp hz
    rw [recover A X z he]
    exact (mem_ball H z).mp hb
  · intro h
    refine mem_image.mpr ⟨residual A X u, mem_filter.mpr ⟨(mem_ball H _).mpr h, ?_⟩, ?_⟩
    · funext i
      simp only [residue, label, residual, sub_add_cancel]
      rw [Int.cast_sub, sub_eq_self, ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact dvd_mul_right _ _
    · refine Prod.ext (funext fun i => ?_) rfl
      dsimp [lift, residual]
      rw [sub_add_cancel, sub_sub_cancel, Int.mul_ediv_cancel_left _ (by positivity)]

variable {K : Type} [Field K]

theorem normalized (hr : Relations A H K m) :
    ∃ c : Fin (H+1) → K, ∀ X : Vec m,
      ∑ u ∈ shells A H X, c (index H (residual A X u)) = 1 := by
  obtain ⟨c,hc⟩ := Shell.partition (counts A H K (m := m)) hr id
    (fiber A H) (fun _ => index H) (fun _ _ => rfl)
  refine ⟨c, fun X => ?_⟩
  have inv : Set.LeftInvOn (residual A X) (lift A X) ↑(fiber A H (label A X)) :=
    fun z hz => recover A X z (mem_filter.mp hz).2
  rw [shells, sum_image inv.injOn, ← hc (label A X)]
  exact sum_congr rfl fun z hz => by rw [inv hz]

def cutoff (m : ℕ) := 4*m*(A^2+1)^2 / 3

theorem layer_exists {W U N : ℤ} (hu : 1 ≤ U) (hw : W^2 ≤ U^5)
    (hl : U ≤ (A:ℤ)^2+1) (hh : (A:ℤ)^2+1 ≤ 10*U) (hn : 40^2*U^3 ≤ N^2)
    (hr : Relations A (cutoff A m) K m) :
    ∃ l : Layer K m W, l.next = N ∧ l.A = A ∧ l.M = cutoff A m ∧
      l.shells = shells A (cutoff A m) := by
  obtain ⟨c,hc⟩ := normalized A _ hr
  have hm : 3*(cutoff A m : ℤ) ≤ 4*(m:ℤ)*((A:ℤ)^2+1)^2 := by
    exact_mod_cast Nat.mul_div_le (4*m*(A^2+1)^2) 3
  exact ⟨⟨A, cutoff A m, U, N, hu, hw, hl, hh, hm, hn, shells A (cutoff A m),
    fun X u => c (index _ (residual A X u)), hc,
    fun X u h => (mem_shells A _ X u).mp h⟩, rfl, rfl, rfl, rfl⟩

end ECSolve.ShortBox
