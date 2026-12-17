import ECSolve.PaperQuotientSplitRead
import ECSolve.PaperEndpoint
import ECSolve.PaperFieldWeights

namespace ECSolve.ShortBox.Window
open Finset Lifted FineDigits.Signed
variable {m : ℕ}

def radix (e : ℕ) := 2^rootExp e

def layer (K : Type) [Field K] [CharZero K] (m e : ℕ) : Layer K m (width e) := by
  let A := radix e
  let l := allLevel A m
  have heq : (A:ℤ) = width (rootExp e) := by simp [width,A,radix]
  have hp : 1 ≤ (A:ℤ)^2 := by rw [heq]; exact one_le_pow₀ (one_le_pow₀ (by decide))
  refine ⟨A,cutoff A m,(A:ℤ)^2,width (advance e),hp,?_,by omega,by omega,?_,?_,
    shells A (cutoff A m),fun X u => l.fieldWeight K (index _ (residual A X u)),?_,
    fun X u h => (mem_shells _ _ _ _).mp h⟩
  · rw [heq]
    unfold width
    simp only [← pow_mul]
    apply pow_le_pow_right₀ (by decide)
    unfold rootExp
    omega
  · exact_mod_cast Nat.mul_div_le (4*m*(A^2+1)^2) 3
  · rw [heq]
    change 40^2*(((2:ℤ)^rootExp e) ^ 2)^3 ≤ ((2:ℤ)^(6+3*rootExp e))^2
    rw [pow_add,mul_pow]
    simp only [← pow_mul]
    rw [show rootExp e*2*3 = 3*rootExp e*2 by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · intro X
    have inv : Set.LeftInvOn (residual A X) (lift A X) ↑(fiber A (cutoff A m) (label A X)) :=
      fun z hz => recover A X z (mem_filter.mp hz).2
    rw [shells,sum_image inv.injOn,← l.field_mass K (p:=0) (by simp [l.pos.ne']) (label A X)]
    exact sum_congr rfl fun z hz => by rw [inv hz]

def build (K : Type) [Field K] [CharZero K] (m : ℕ) : (n e : ℕ) → Plan K m (width e)
  | 0, e => .stop (width e)
  | n+1,e => .step (layer K m e) (build K m n (advance e))

variable (K : Type) [Field K] [CharZero K]

theorem structure_spec (m n e : ℕ) (he : 0 < e) :
    fromShells (build K m n e) ∧ depth (build K m n e) = n := by
  induction n generalizing e with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    have h := ih (advance e) (by unfold advance; omega)
    have hx : 0 < rootExp e := by unfold rootExp; omega
    have ha : 2 ≤ radix e := by
      simpa [radix] using Nat.pow_le_pow_right (by decide : 0 < 2) hx
    exact ⟨⟨⟨_,even_two.pow_of_ne_zero hx.ne',ha,rfl,rfl,rfl⟩,h.1⟩,congrArg Nat.succ h.2⟩

theorem terminal (m k e : ℕ) (he : e ≤ 32+2^k) :
    1 ≤ terminalWidth (build K m (2*k) e) ∧ terminalWidth (build K m (2*k) e) ≤ width 33 := by
  induction k generalizing e with
  | zero =>
    exact ⟨one_le_pow₀ (by decide : (1:ℤ) ≤ 2),
      pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show e ≤ 33 by omega)⟩
  | succ k ih =>
    rw [pow_succ'] at he
    rw [Nat.mul_succ]
    exact ih _ (halve he)

noncomputable def schedule (d e : ℕ) : Plan ℂ (d+d) (2*width e) :=
  (show width (e+1) = 2*width e by unfold width; rw [pow_succ']) ▸
    build ℂ (d+d) (2*Nat.clog 2 (e+1)) (e+1)

theorem scheduled (d e : ℕ) : Endpoint.Scheduled (schedule d e) := by
  let k := Nat.clog 2 (e+1)
  let m := d+d
  let p := build ℂ m (2*k) (e+1)
  obtain ⟨hs,hd⟩ := structure_spec ℂ m (2*k) (e+1) (by omega)
  obtain ⟨hl,hu⟩ := terminal ℂ m k (e+1)
    ((Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.le_add_left _ _))
  have hw : 2^m * paths p ≤ 2^Endpoint.pathBits d e := by
    have ht := paths_le p hl hu
    unfold p at ht
    rw [hd] at ht
    refine (Nat.mul_le_mul_left (2^m) ht).trans ?_
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) m) (2*k)))).trans_eq ?_
    rw [show 4*2^33 = 2^35 by decide]
    simp only [← pow_mul, ← pow_add]
    congr 1
    unfold Endpoint.pathBits k m
    ring
  have hc (w : ℤ) (h : width (e+1) = w) :
      fromShells (h ▸ p : Plan ℂ m w) ∧
      2^m * paths (h ▸ p : Plan ℂ m w) ≤ 2^Endpoint.pathBits d e := by
    subst w
    exact ⟨hs,hw⟩
  exact hc _ (by unfold width; rw [pow_succ'])
end ECSolve.ShortBox.Window
