import ECSolve.DegreeClear
import ECIdentity.Edge

/-!
# One degree bound for the digit prefix

All ordinary factors use one copy of D. An odd quotient of multiplier
b uses b² − 1 copies. Uniform padding by D makes the bound independent
of all digit indices, the length of the sum and the external exponents.
-/

namespace ECSolve.Degree

open Finset ECSolve.Height ECIdentity ECIdentity.Digits

attribute [local instance] Pullback.colOrder

variable {ι K R : Type*} [CommRing K] [CommRing R] {V : Vars ι K R}

theorem external (V : Vars ι K R) (c : Kˣ) (z : ℤ) :
    Poly V 0 (Boxes.zp (Units.map V.C.toMonoidHom c) z) := by
  rw [Boxes.zp, ← map_zpow]
  exact Poly.const (V := V) ((c^z).val)

/-- Radius for individual coordinates of unshifted forms. -/
def radius (B d : ℕ) := 100*(d+1)^3*B^2

/-- A common exponent for all prefix lengths, edges and shifts. -/
def exponent (B d : ℕ) := 4*d + d*B^2

variable {B d L : ℕ} {D : R} {w : Word B d} {v : Pullback.Forms B d}
    {hd : 0 < d} {h : Col d → ℕ}

theorem coordinate {q : Col d → ℤ} (hq : ∑ i, |q i| ≤ Pullback.Hbound B d)
    (i : Col d) : (q i).natAbs ≤ radius B d := by
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs]
  exact (single_le_sum (f := fun j => |q j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans hq

theorem axis_bound {α : Type*} [DecidableEq α] (o i : α) :
    (Uniqueness.axis o i).natAbs ≤ 1 := by
  by_cases h : i = o <;> simp [Uniqueness.axis, Pi.single_apply, h]

/-- Inputs are required on a componentwise box enlarged by one. -/
structure Bounds (V : Vars ι K R) (D : R) (L B : ℕ) (U : Edge.Values R d)
    (E : WeierstrassCurve R) (e : Col d → ℤ) : Prop where
  denominator : Poly V L D
  curve : Curve V E 1
  shift : ∀ i, (e i).natAbs ≤ 1
  ordinary : ∀ q : Col d → ℤ, (∀ i, (q i).natAbs ≤ radius B d + 1) →
    Poly V L (D * U.W q)
  quotient : ∀ b, Odd b → ∀ q, U.C b q = Division.regular E U.W e 0 b q
  external : ∀ i z, Poly V 0 (Boxes.zp (U.c i) z)

namespace Bounds

variable {U : Edge.Values R d} {E : WeierstrassCurve R} {e : Col d → ℤ}
    (p : Bounds V D L B U E e)
include p

theorem net {q : Col d → ℤ} (hq : ∑ i, |q i| ≤ Pullback.Hbound B d) :
    Cleared V D (L+1) 1 (U.W q) :=
  Cleared.single ((p.ordinary q fun i => (coordinate hq i).trans (Nat.le_succ _)).mono
    (Nat.le_succ _))

theorem regular {q : Col d → ℤ} (hq : ∑ i, |q i| ≤ Pullback.Hbound B d)
    {b : ℕ} (hb : Odd b) :
    Cleared V D (L+1) (b^2-1) (U.C b q) := by
  rw [p.quotient b hb]
  apply p.curve.regular hb
  · exact p.ordinary q fun i => (coordinate hq i).trans (Nat.le_succ _)
  · apply p.ordinary
    intro i
    rw [Pi.add_apply]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (coordinate hq i) (p.shift i))
  · apply p.ordinary
    intro i
    rw [Pi.sub_apply, sub_eq_add_neg]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add (coordinate hq i) ?_)
    rw [Int.natAbs_neg]
    exact p.shift i

theorem listed (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    {j : ℕ} (hj : j < (schedule w).length) (δ : Edge.Label d → ℤ) (z : Word B d) :
    Cleared V D (L+1) (exponent B d) (Edge.listed U w j v δ z) := by
  have hD := p.denominator.mono (Nat.le_succ _)
  have ho := Cleared.prod_fin (f := fun i => U.W (Edge.ordinaryForm w j v i z))
    (fun i => p.net (Edge.ordinary_bound hv j i z))
  have hq := Cleared.prod_fin (n := B^2)
    (f := fun i => U.C (Edge.multiplier w j i) (Edge.quotientForm w j v i z))
    (fun i => (p.regular (Edge.quotient_bound hv hj i z)
      (Edge.multiplier_bounds hB hj i).2.2).mono hD
        ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left (Edge.multiplier_bounds hB hj i).2.1 2)))
  rw [Edge.listed]
  apply Cleared.mul_const
  · apply (ho.mul hq).mono hD
    rw [mul_one]
    exact Nat.add_le_add ((Edge.counts hj).1.trans (Nat.sub_le _ _))
      (Nat.mul_le_mul_right _ (Edge.counts hj).2.1)
  · have hx := Poly.prod (s := univ)
      (w := fun i => Boxes.zp (U.c (Edge.label d i)) (Edge.externalForm w j v δ i z))
      (fun i _ => p.external _ _)
    rwa [zero_mul] at hx

theorem prefixList (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    (δ : Edge.Label d → ℤ) (u : Word B d) :
    Cleared V D (L+1) (exponent B d) (Edge.prefixList U w v δ u) := by
  rw [Edge.prefixList]
  apply Cleared.sum
  intro l _
  apply Cleared.sum
  intro j _
  exact Cleared.sum (fun z _ => p.listed hB hv j.isLt δ z)

end Bounds

/-- Prefix theorem for arbitrary commutative coefficient rings. The external
units arise from any base ring and their integer exponents need no bound. -/
theorem prefixList {F : Frame (Col d → ℤ) R} {U : Edge.Values R d}
    (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    (hD : Poly V L D) (ha : Poly V 1 F.a) (hr : Poly V 1 F.r) (hs : Poly V 1 F.s)
    (he : ∀ i, (F.e i).natAbs ≤ 1)
    (hW : ∀ q : Col d → ℤ, (∀ i, (q i).natAbs ≤ radius B d + 1) →
      Poly V L (D * U.W q))
    (hC : ∀ b, Odd b → ∀ q, U.C b q = Division.regular F.curve U.W F.e 0 b q)
    {c : Edge.Label d → Kˣ} (hc : U.c = Units.map V.C.toMonoidHom ∘ c)
    (δ : Edge.Label d → ℤ) (u : Word B d) :
    Poly V ((L+1)*exponent B d) (D^exponent B d * Edge.prefixList U w v δ u) := by
  have p : Bounds V D L B U F.curve F.e :=
    ⟨hD, frame_curve ha hr hs, he, hW, hC, by
      intro i z
      rw [hc, Function.comp_apply]
      exact external V _ _⟩
  exact p.prefixList hB hv δ u

end ECSolve.Degree
