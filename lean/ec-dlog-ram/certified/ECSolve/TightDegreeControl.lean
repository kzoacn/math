import ECSolve.TightDegree
import ECSolve.TightColumns
import ECSolve.DegreeBoxes

/-!
# Two radii for a common clearing factor

Use the denominator of the short-index box at both radii. Ordinary
factors take the larger power directly. Each regular quotient starts
at the smaller power and is padded to the larger power after homogeneous
evaluation. No cancellation in the product ring is used.
-/

namespace ECSolve.TightDegree

open Finset ECIdentity ECIdentity.Digits ECSolve.Height
open ECSolve.Degree (Product Cleared)

attribute [local instance] Pullback.colOrder

variable {K : Type*} [Field K] {B d b : ℕ} {T : Family.Data (Col d) K} {D : Product d K}

structure Powers (T : Family.Data (Col d) K) (D : Product d K) : Prop where
  nonzero : D.1 ≠ 0
  denominator : Poly T.vars (base d) D
  value : ∀ H : ℕ, 1 ≤ H → ∀ q : Col d → ℤ, (∀ i, (q i).natAbs ≤ H) →
    Poly T.vars (base d * (8*H^2)) (D^(8*H^2) * T.frame.W q)

theorem has_powers (h : T.Positions) : ∃ D : Product d K, Powers T D := by
  letI : DecidableEq (Col d) := (Pullback.colOrder d).toDecidableEq
  have he := QuotientHalve.common_powers (σ := Family.Data.dst (Col d) K)
    T.frame_e h.escape₂ h.low
  rw [column_count] at he
  obtain ⟨D,hD,hp,hq⟩ := he
  exact ⟨D,hD,hp,hq⟩

theorem quotient_radius (hB : Odd B) (d : ℕ) :
    Columns.quotientRadius B d + 1 ≤ coefficient d * B := by
  rw [coefficient, add_mul, one_mul]
  exact Nat.add_le_add_left hB.pos _

theorem ordinary_radius (B d : ℕ) : Degree.radius B d ≤ coefficient d * B^2 :=
  Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem Powers.ordinary (p : Powers T D) (hB : Odd B) {q : Col d → ℤ}
    (hq : ∑ i, |q i| ≤ Pullback.Hbound B d) :
    Cleared T.vars D (base d+1) (slotPower B d) (T.frame.W q) := by
  have h := p.value (coefficient d * B^2)
    (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hB.pos)) q
    (fun i => (Degree.coordinate hq i).trans (ordinary_radius B d))
  rw [ordinary_power] at h
  exact h.mono (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem Powers.quotient (p : Powers T D) (hB : Odd B) (hb : Odd b) (hbB : b ≤ B)
    {q : Col d → ℤ} (hq : ∀ i, (q i).natAbs ≤ Columns.quotientRadius B d) :
    Cleared T.vars D (base d+1) (slotPower B d)
      (Division.regular T.frame.curve T.frame.W T.frame.e 0 b q) := by
  let H := coefficient d * B
  let n := 8*H^2
  have hH : 1 ≤ H := Nat.mul_pos (Nat.succ_pos _) hB.pos
  have hn : 1 ≤ n := Nat.mul_pos (by decide : 0 < 8) (Nat.pow_pos hH)
  have he (i : Col d) : (T.frame.e i).natAbs ≤ 1 := by
    rw [T.frame_e]
    exact @Degree.axis_bound (Col d) (Pullback.colOrder d).toDecidableEq T.o i
  have hu (i : Col d) := (Nat.succ_le_succ (hq i)).trans (quotient_radius hB d)
  have hp := p.value H hH (q + T.frame.e) fun i =>
    (Int.natAbs_add_le (q i) (T.frame.e i)).trans
      ((Nat.add_le_add_left (he i) _).trans (hu i))
  have hm := p.value H hH (q - T.frame.e) fun i => by
    rw [Pi.sub_apply, sub_eq_add_neg]
    have hneg : (-(T.frame.e i)).natAbs ≤ 1 := by rw [Int.natAbs_neg]; exact he i
    exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add_left hneg _).trans (hu i))
  have hf := Degree.frame_regular (F := T.frame) T.poly_a T.poly_r T.poly_s hb
    (p.value H hH q (fun i => (Nat.le_succ _).trans (hu i))) hp hm
  have hr : Cleared T.vars D (base d+1) (n*(b^2-1))
      (Division.regular T.frame.curve T.frame.W T.frame.e 0 b q) := by
    unfold Cleared
    rw [pow_mul, ← mul_assoc, add_mul, one_mul]
    exact hf.mono (Nat.mul_le_mul_right _ (Nat.add_le_add_left hn _))
  apply hr.mono (p.denominator.mono (Nat.le_succ _))
  rw [← quotient_power]
  exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left hbB 2))

variable {w : Word B d} {hd : 0 < d} {v : Pullback.Forms B d} {h : Col d → ℕ}

def ShortQuotients (w : Word B d) (v : Pullback.Forms B d) : Prop :=
  ∀ {j : ℕ}, j < (schedule w).length → ∀ (i : Fin (Edge.quotientCount w j)) (z : Word B d)
    (r : Col d), (Edge.quotientForm w j v i z r).natAbs ≤ Columns.quotientRadius B d

theorem Powers.listed (p : Powers T D) (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    (hq : ShortQuotients w v) (c : Edge.Label d → Kˣ) {j : ℕ}
    (hj : j < (schedule w).length) (δ : Edge.Label d → ℤ) (z : Word B d) :
    Cleared T.vars D (base d+1) (5*d*slotPower B d)
      (Edge.listed (Degree.data T c) w j v δ z) := by
  let U := Degree.data T c
  have i₁ := Cleared.prod_fin (f := fun i => U.W (Edge.ordinaryForm w j v i z))
    (fun i => p.ordinary hB (Edge.ordinary_bound hv j i z))
  have i₂ := Cleared.prod_fin
    (f := fun i => U.C (Edge.multiplier w j i) (Edge.quotientForm w j v i z))
    (fun i => p.quotient hB (Edge.multiplier_bounds hB hj i).2.2
      (Edge.multiplier_bounds hB hj i).2.1 (hq hj i z))
  rw [Edge.listed]
  apply Cleared.mul_const
  · apply (i₁.mul i₂).mono (p.denominator.mono (Nat.le_succ _))
    rw [← add_mul]
    apply Nat.mul_le_mul_right
    obtain ⟨ha,hb,_⟩ := Edge.counts hj
    omega
  · have h₀ := Poly.prod (s := univ)
      (w := fun i => Boxes.zp (U.c (Edge.label d i)) (Edge.externalForm w j v δ i z))
      (fun i _ => Degree.external T.vars (c _) _)
    rwa [zero_mul] at h₀

theorem Powers.recoverable (p : Powers T D) (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    (hq : ShortQuotients w v) (c : Edge.Label d → Kˣ) (δ : Edge.Label d → ℤ) (u : Word B d) :
    Degree.System.Recoverable T.y₀ T.Y (order B d)
      (Edge.prefixList (Degree.data T c) w v δ u) := by
  let n := 5*d*slotPower B d
  refine ⟨D^n, ?_, (p.denominator.mono (Nat.le_succ _)).pow _, ?_⟩
  · change Degree.dest (D^n) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ p.nonzero
  change Cleared T.vars D (base d+1) n _
  rw [Edge.prefixList]
  apply Cleared.sum
  intro l _
  apply Cleared.sum
  intro j _
  exact Cleared.sum (fun z _ => p.listed hB hv hq c j.isLt δ z)

variable {A G : Type*} [AddCommGroup A] [AddCommGroup G] {F : Frame A K} {π : A →+ G}
    {a : A} {P : Columns.Payload K d} {plan : Columns.Plan F π a hd w} {z : Col d → K}

theorem recoverable (H : P.Realizes plan) (hz : Chart.Seeds z (first hd))
    (hk : ∀ v, F.W v = 0 ↔ π v = 0) (hB : Odd B) (u : Word B d) :
    let T := Degree.family plan hz
    Degree.System.Recoverable T.y₀ T.Y (order B d)
      (Edge.prefixList (Degree.data T plan.data.c) w plan.v 0 u) := by
  obtain ⟨_,hp⟩ := has_powers (Degree.positions plan hz hk)
  exact hp.recoverable hB plan.represents (fun hj => Columns.quotient_radius H hj)
    plan.data.c 0 u

end ECSolve.TightDegree
