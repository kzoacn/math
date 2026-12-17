import ECSolve.ExpandBox
import ECIdentity.PowerBudget

/-!
# Exponents of a mixed product with signed external weights

The shift is applied to all unit slots, including external units.
For each unit the compensating inverse is taken before truncation.
The nonunit parameter always has a nonnegative exponent.
-/

noncomputable section
namespace ECSolve.Expand

open Finset ECIdentity ECIdentity.Joint ECIdentity.Digits ECIdentity.ExplicitPowers
open ECIdentity.PowerBudget (ordinaryE_sharp quotientE_sharp ordinaryT_sharp quotientT_sharp)

variable {ι : Type*} {B d h k a H U K R D : ℕ}

/-- The integer data are independent of the scalar field and the branch. -/
structure Factors (ι : Type*) (B d h k a : ℕ) where
  b : Fin k → ℕ
  v : Fin h → Word B d → ι → ℤ
  w : Fin k → Word B d → ι → ℤ
  Q : Fin a → Word B d → ℤ
  hv : ∀ i r, IntAffine (fun z => v i z r)
  hw : ∀ i r, IntAffine (fun z => w i z r)
  hQ : ∀ i, Poly digitsVec 2 (Q i)

def shiftSize (B h k H U K : ℕ) := (h+k)*(1+B*H+K)^2 + U

def degreeLimit (tags R : ℕ) := (2+3*tags)*R

abbrev Slots (ι : Type*) (a : ℕ) := Flatten.Slot (Tag ι a)

theorem shiftSize_mono {h' k' : ℕ} (hh : h ≤ h') (hk : k ≤ k') :
    shiftSize B h k H U K ≤ shiftSize B h' k' H U K :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add hh hk)) _

namespace Factors

variable [Fintype ι] (F : Factors ι B d h k a)

structure Bounded (H U : ℕ) : Prop where
  radix : 1 ≤ B
  multiplier : ∀ j, 1 ≤ F.b j ∧ F.b j ≤ B
  ordinary : ∀ i z, ∑ r, (F.v i z r).natAbs ≤ H
  quotient : ∀ j z, ∑ r, (F.w j z r).natAbs ≤ H
  external : ∀ i z, (F.Q i z).natAbs ≤ U

omit [Fintype ι] in
private theorem nat_sum_limit {n : ℕ} {x : Fin n → ℕ} {C : ℕ} (hx : ∀ i, x i ≤ C) :
    ∑ i, x i ≤ n*C := by
  simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using
    sum_le_card_nsmul univ x C (fun i _ => hx i)

omit [Fintype ι] in
private theorem int_sum_limit {n : ℕ} {x : Fin n → ℤ} {C : ℕ} (hx : ∀ i, (x i).natAbs ≤ C) :
    (∑ i, x i).natAbs ≤ n*C :=
  (Int.natAbs_sum_le _ _).trans (nat_sum_limit hx)

variable [LinearOrder ι]

theorem bounds (hb : F.Bounded H U) {s : Mode k} {p : Point B d h k}
    {Ω : Finset (Word B d)} (hp : p ∈ jointBox K h F.b s Ω) :
    T s p ≤ 2 * shiftSize B h k H U K ∧
    ∀ i, (E F.b F.v F.w F.Q s i p).natAbs ≤ shiftSize B h k H U K := by
  obtain ⟨ho,hq⟩ := mem_product.mp (mem_product.mp hp).2
  have ov := Fintype.mem_piFinset.mp ho
  have qv := Fintype.mem_piFinset.mp hq
  constructor
  · rw [T]
    refine (Nat.add_le_add (nat_sum_limit (fun i => ordinaryT_sharp B H (ov i)))
      (nat_sum_limit (fun j => quotientT_sharp B H (qv j)))).trans ?_
    unfold shiftSize
    linarith only [Nat.zero_le U, Nat.zero_le (h*(1+B*H+K)^2)]
  · intro i
    have he : (externalE (fun r => F.Q r p.1) i).natAbs ≤ U := by
      rcases i with i|i|i|i|i
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact hb.external i p.1
    rw [E, shiftSize, add_mul]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ he)
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add
      (int_sum_limit (fun j => ordinaryE_sharp hb.radix (hb.ordinary j p.1) (ov j) i))
      (int_sum_limit (fun j => quotientE_sharp (hb.multiplier j).1
        (hb.multiplier j).2 (hb.quotient j p.1) (qv j) i)))

/-- It is useful to inflate the bounds to share a node set among products. -/
theorem fits (hb : F.Bounded H U) (hR : shiftSize B h k H U K ≤ R)
    (hD : degreeLimit (Fintype.card (Tag ι a)) R ≤ D) :
    Fits K F.b F.v F.w F.Q (fun _ => R) D := by
  intro s u l p hp
  obtain ⟨ht,he⟩ := F.bounds hb hp
  constructor
  · intro i
    have := (he i).trans hR
    change -(R:ℤ) ≤ _
    omega
  · have hsum : ∑ i, (E F.b F.v F.w F.Q s i p + 2*(R:ℤ)) ≤
        (Fintype.card (Tag ι a) : ℤ) * (3*R) := by
      calc
        _ ≤ ∑ _i : Tag ι a, 3*(R:ℤ) := by
          refine sum_le_sum fun i _ => ?_
          have := (he i).trans hR
          omega
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    refine (add_le_add (Int.ofNat_le.mpr (ht.trans (Nat.mul_le_mul_left 2 hR))) hsum).trans ?_
    apply le_trans _ (Int.ofNat_le.mpr hD)
    unfold degreeLimit
    push_cast
    exact le_of_eq (by ring)

/-- Extension to the whole integer lattice. Its values on the actual
box are given by the explicit formula in 'exponent_read'. -/
def exponent (R : ℕ) (s : Mode k) (i : Slots ι a) : (Axis d h k → ℤ) → ℤ :=
  Classical.choose (shiftedE_poly F.b F.hv F.hw F.hQ (fun _ => R) s i).extend

theorem exponent_poly (R : ℕ) (s : Mode k) (i : Slots ι a) :
    Poly id 2 (F.exponent R s i) :=
  (Classical.choose_spec (shiftedE_poly F.b F.hv F.hw F.hQ (fun _ => R) s i).extend).1

theorem exponent_joint (R : ℕ) (s : Mode k) (i : Slots ι a) (p : Point B d h k) :
    F.exponent R s i (jointVec p) = shiftedE F.b F.v F.w F.Q (fun _ => R) s i p :=
  (Classical.choose_spec (shiftedE_poly F.b F.hv F.hw F.hQ (fun _ => R) s i).extend).2 p

theorem exponent_read (R : ℕ) (s : Mode k) (i : Slots ι a) (u : Word B d) (l : Fin d)
    {z : Axis d h k → ℤ} (hz : z ∈ flatBox K h F.b s u l) :
    F.exponent R s i z =
      shiftedE F.b F.v F.w F.Q (fun _ => R) s i (readPoint u z) := by
  rw [← F.exponent_joint, joint_read K F.b s u l z hz]

/-- The extension is only required to be nonnegative on the box. -/
theorem exponent_bound (hf : Fits K F.b F.v F.w F.Q (fun _ => R) D)
    (s : Mode k) (u : Word B d) (l : Fin d) {z : Axis d h k → ℤ}
    (hz : z ∈ flatBox K h F.b s u l) :
    (∀ i, 0 ≤ F.exponent R s i z) ∧ ∑ i, (F.exponent R s i z).toNat ≤ D := by
  obtain ⟨p,hp,rfl⟩ := flat_preimage K F.b s u l z hz
  simp only [F.exponent_joint]
  exact hf.powers s hp

end Factors
end ECSolve.Expand

