import ECSolve.PaperSphereFinish

namespace ECSolve.FineDigits.Sphere
open Primary ECIdentity PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT

namespace FinishRate

def Bounded (f : CurveInput → ℕ) (e : ℕ) :=
  ∃ k, ∀ D, f D ≤ overhead k (bitSpan D.q) * Y (bitSpan D.q)^e

namespace Bounded
variable {f g : CurveInput → ℕ} {e r : ℕ}

theorem raise (h : Bounded f e) (he : e ≤ r) : Bounded f r := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun D => (hk D).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (pow_pos (Nat.succ_pos _) _) he))⟩

theorem const (c : ℕ) : Bounded (fun _ => c) 0 := by
  obtain ⟨k,hk⟩ := Low.const c
  exact ⟨k,fun D => by simpa using hk 0 (bitSpan D.q) (bitSpan_gt_one _)⟩

theorem add (h : Bounded f e) (i : Bounded g r) :
    Bounded (fun D => f D+g D) (max e r) := by
  obtain ⟨k,hk⟩ := h.raise (le_max_left e r)
  obtain ⟨l,hl⟩ := i.raise (le_max_right e r)
  have hk' : Low (fun _ n => overhead k n) := ⟨k,fun _ _ _ => le_rfl⟩
  have hl' : Low (fun _ n => overhead l n) := ⟨l,fun _ _ _ => le_rfl⟩
  obtain ⟨a,ha⟩ := hk'.add hl'
  refine ⟨a,fun D => (Nat.add_le_add (hk D) (hl D)).trans ?_⟩
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (ha 0 _ (bitSpan_gt_one _))

theorem mul (h : Bounded f e) (i : Bounded g r) :
    Bounded (fun D => f D*g D) (e+r) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := i
  refine ⟨k+l,fun D => (Nat.mul_le_mul (hk D) (hl D)).trans_eq ?_⟩
  unfold overhead
  rw [pow_add,pow_add,mul_mul_mul_comm]

theorem sq (h : Bounded f e) : Bounded (fun D => f D^2) (e+e) := by
  simpa only [pow_two] using h.mul h

end Bounded

theorem cols : Bounded (fun D => 3*width D-1) 0 := by
  obtain ⟨k,hk⟩ := (Low.const 3).mul Low.width_low
  refine ⟨k,fun D => ?_⟩
  rw [pow_zero,mul_one]
  exact (Nat.sub_le _ _).trans (hk 0 _ (bitSpan_gt_one _))

theorem branches : Bounded (fun D => 2^(3*width D-1)) 0 := by
  refine ⟨15,fun D => ?_⟩
  rw [pow_zero,mul_one,overhead,← pow_mul]
  have h : width D ≤ 5*ceilSqrt (bitSpan D.q) := places_bound (bitSpan_gt_one _)
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem order : Bounded layers 2 := by
  obtain ⟨k,hk⟩ := limits
  exact ⟨k,fun D => (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (hk D).2.2.2.2.2.2.1⟩

open Bounded
theorem cubic : Bounded (fun D =>
    Cubic.work (3*width D-1) (layers D) 0 (2^(3*width D-1))) 6 := by
  have one := const 1
  have two := const 2
  have three := const 3
  have ds := (cols.add one).sq
  have dest := (three.add (cols.mul (const 8))).add (((const 24).mul ds).add (const 12))
  have len := (two.mul order).add one
  have block := (const 1536).mul len.sq
  have cell := (((((dest.add three).add (cols.mul ((one.add block).add (const 7)))).add three).add
    block).add (((const 4).mul (two.mul order)).add three)).add (const 4)
  have r := one.add (branches.mul len)
  have n := two.mul ((order.add one).mul branches)
  have m := branches.mul n
  have u := (n.add one).add one
  have row := ((const 64).mul u).mul u
  have output := three.add (((order.add one).mul branches).mul (dest.add (const 10)))
  have access₁ := (((m.add one).mul (branches.add one)).mul (const 32)).mul ds
  have access₂ := ((((((m.add one).mul (const 32)).mul ds).add ((const 8).mul order)).add
    three).add dest).add (const 16)
  have access := access₁.add (((r.add one).mul (n.add one)).mul access₂)
  exact ((((const 0).add (two.add (m.mul ((cell.add three).add (const 6))))).add
    ((r.add two).mul row)).add output).add access

end FinishRate

theorem finish_rate : ∃ k, ∀ (D : CurveInput) (setup : ℕ),
    Cubic.work (3*width D-1) (layers D) setup (2^(3*width D-1)) ≤
      setup + overhead k (bitSpan D.q) * Y (bitSpan D.q)^6 := by
  obtain ⟨k,hk⟩ := FinishRate.cubic
  refine ⟨k,fun D setup => ?_⟩
  have h := hk D
  unfold Cubic.work at h ⊢
  dsimp only at h ⊢
  omega

end ECSolve.FineDigits.Sphere
