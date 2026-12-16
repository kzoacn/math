import ECSolve.PaperUniformizerCoeffLayout

namespace ECSolve.FineDigits.Newton.Formula
open ShortBox.Lifted.Grid Signed ECIdentity Digits Finset
variable {m g a B Y d : ℕ}

abbrev Coset (m g : ℕ) := Axis m g → Bool

def residue (p : Point m g) : Coset m g := fun i => decide (flat p i % 2 = 1)
def offset (s : Coset m g) : Point m g :=
  (fun j => (fun i => (s (.inl (j,false,i))).toNat,fun i => (s (.inl (j,true,i))).toNat),
    fun i => (s (.inr i)).toNat)

theorem flat_offset (s : Coset m g) (i : Axis m g) :
    flat (offset s) i = (s i).toNat := by
  rcases i with ⟨i,_|_,j⟩|j <;> rfl

theorem offset_bound (s : Coset m g) (i : Axis m g) :
    (flat (offset s) i).natAbs ≤ 1 := by
  rw [flat_offset]
  cases s i <;> decide

theorem offset_eq (p : Point m g) : offset (residue p) = parity p := by
  apply flat_inj
  funext i
  rw [flat_offset,parity,flat_remap,residue]
  by_cases h : flat p i % 2 = 1 <;> simp [h]; omega

theorem coset_sum {R : Type*} [AddCommMonoid R] (S : Finset (Point m g))
    (f : Point m g → Point m g → R) :
    (∑ s : Coset m g, ∑ p ∈ S with residue p = s, f (offset s) (high p)) =
      ∑ p ∈ S, f (parity p) (high p) := by
  rw [← sum_fiberwise S residue (fun p => f (parity p) (high p))]
  refine sum_congr rfl fun s _ => sum_congr rfl fun p hp => ?_
  rw [← (mem_filter.mp hp).2,offset_eq]

theorem high_inj (s : Coset m g) : Set.InjOn high {p : Point m g | residue p = s} := by
  intro p hp r hr he
  have hs : parity p = parity r := by
    rw [← offset_eq,← offset_eq,show residue p = s from hp,show residue r = s from hr]
  apply flat_inj
  funext i
  have h₁ := congrArg (fun t => flat t i) hs
  have h₂ := congrArg (fun t => flat t i) he
  simp only [parity,high,flat_remap] at h₁ h₂
  omega

def axes (a m g : ℕ) := a+(g*(2*m)+m)
def labels (a m g : ℕ) : Fin (axes a m g) ≃ Fin a ⊕ Axis m g :=
  Expand.sumOrder (Equiv.refl _) (Expand.sumOrder (Expand.prodOrder (Equiv.refl _)
    (Expand.prodOrder finTwoEquiv (Equiv.refl _))) (Equiv.refl _))

def digitLabels (a m g : ℕ) (i : Fin a) : Formula (axes a m g) :=
  var ((labels a m g).symm (.inl i))

def gridLabels (a m g : ℕ) (i : Axis m g) := (labels a m g).symm (.inr i)

def assignment (z : Word B a) (p : Point m g) : Fin (axes a m g) → ℤ :=
  Sum.elim (Joint.digitsVec z) (flat (high p)) ∘ labels a m g

theorem assignment_digit (z : Word B a) (p : Point m g) (i : Fin a) :
    eval (assignment z p) (digitLabels a m g i) = Joint.digitsVec z i := by
  simp [assignment,digitLabels,eval]

theorem assignment_grid (z : Word B a) (p : Point m g) (i : Axis m g) :
    assignment z p (gridLabels a m g i) = flat (high p) i := by
  simp [assignment,gridLabels]

theorem assignment_bound {H : ℕ} (z : Word B a) (p : Point m g) (hb : B ≤ H)
    (hp : ∀ i, (flat p i).natAbs ≤ H) (i : Fin (axes a m g)) :
    (assignment z p i).natAbs ≤ H := by
  unfold assignment
  rw [Function.comp_apply]
  rcases labels a m g i with j|j
  · simpa [Joint.digitsVec] using (z j).isLt.le.trans hb
  · simp only [Sum.elim_inr,high,flat_remap]
    exact (Int.natAbs_ediv_le_natAbs ..).trans (hp _)

open PaperRate Primary TraceCRT.BinaryPT
theorem coset_card (m g : ℕ) : Fintype.card (Coset m g) = 2^((2*g+1)*m) := by
  rw [Fintype.card_fun,Fintype.card_bool,ShortBox.Lifted.Grid.dimension]

theorem coset_budget {w : Word Y d} (j : Edge.Step w)
    (q : Fin (Edge.quotientCount w j.val) → Choice g)
    (L : Layout (Slots (Edge.ordinaryCount w j.val) q) (Fin (Edge.quotientCount w j.val)) m)
    {n : ℕ} (hd : d ≤ 4*ceilSqrt n) (hg : d*g ≤ 5*ceilSqrt n) :
    Fintype.card (Coset m (2*g)) ≤ overhead 168 n := by
  have hm := Signed.dimension q L
  have ho := (Edge.counts j.isLt).1
  have hk := (Edge.counts j.isLt).2.1
  have h₁ : m ≤ 7*d := by omega
  have h₂ : g*m ≤ 7*(d*g) := by nlinarith
  rw [coset_card,overhead,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

end ECSolve.FineDigits.Newton.Formula
