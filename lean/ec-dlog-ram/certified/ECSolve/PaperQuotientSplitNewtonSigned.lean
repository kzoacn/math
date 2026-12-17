import ECSolve.PaperQuotientSplitNewtonFinish

noncomputable section
namespace ECSolve.FineDigits.Signed.Compress
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Uniqueness Newton.Formula Digits Polynomial
attribute [local instance] Pullback.colOrder
variable {A M g m D Y d n a : ℕ}
    (B : Presentation) (w : Word Y d) (j : Edge.Step w) (v : Pullback.Forms n a)
    (r : Fin (Edge.quotientCount w j.val) → Choice g)
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (l : Level A m) (hb : 2 < n) (s : ℕ) (V : (PowerSeries B.K)ˣ)
    (C : Inputs (PowerSeries B.K) a) (S : Finset (Word n a))
local notation "N₁" => Free.mass l (2*g) (levels L r)
local notation "b₁" => Expand.mult w j

def polarity (b : Bool) : ℤ := if b then 1 else -1

def test (B M b : ℕ) (q : Choice g) (s : Bool) (x y : ℤ) :=
  match q with
  | none => 2*y - (b:ℤ)*(x+1)
  | some j =>
    let i := if s then j.val else j.val+1
    if i ≤ g then 8*M*x - (B:ℤ)^(2*i)*(2*y+1) else -y-1

theorem gate_sum (B M b : ℕ) (q : Choice g) (x y : ℤ) :
    (gate B M b q (x,y) : ℤ) =
      if q = none ∧ x%2 ≠ 1 then 0 else
        ∑ s ∈ signs q, if 0 ≤ test B M b q s x y then polarity s else 0 := by
  cases q with
  | none =>
    simp only [gate,signs,Option.isSome_none,Bool.false_eq_true,ite_false,sum_singleton,
      polarity,ite_true,test,true_and]
    by_cases h : x%2 = 1
    · have he : 2*halfIndex x = x+1 := by unfold halfIndex; omega
      rw [← he]
      simp only [h,true_and,ne_eq,not_true_eq_false,ite_false]
      split_ifs <;> first | rfl | linarith
    simp [h]
  | some i =>
    simp [gate,signs,band,Signed.half,slope,test,polarity,sub_eq_add_neg]
    split_ifs <;> first | rfl | omega

def coord (A : ℕ) (p : Grid.Point m (2*g)) :=
  ((pack L).symm (output A (levels L r) p)).2

def admissible (A : ℕ) (c : Coset m (2*g)) :=
  ∀ i, r i = none → (coord w j r L A (offset c) i).1 % 2 = 1

theorem parity_eq (p : Grid.Point m (2*g)) (i) :
    (coord w j r L A (offset (Newton.Formula.residue p)) i).1 % 2 =
      (coord w j r L A p i).1 % 2 := by
  rw [offset_eq]
  change output A (levels L r) (parity p) (L (.inr (i,false))) % 2 = _
  have he := output_decompose A (levels L r) p (L (.inr (i,false)))
  change _ = output A (levels L r) p (L (.inr (i,false))) % 2
  omega

def choices := Fintype.piFinset fun i => signs (r i)
def allowed (A M : ℕ) (p : Grid.Point m (2*g)) (σ : Fin (Edge.quotientCount w j.val) → Bool) :=
  ∀ i, 0 ≤ test (A^2+1) M (b₁ i) (r i) (σ i) (coord w j r L A p i).1 (coord w j r L A p i).2

open scoped Classical in
theorem weight (M : ℕ) (p : Grid.Point m (2*g)) :
    signWeight r b₁ L l M p =
      if admissible w j r L A (Newton.Formula.residue p) then
        ∑ σ ∈ choices w j r, if allowed w j r L A M p σ then
          (∏ i, polarity (σ i)) * Grid.coeff l p else 0
      else 0 := by
  classical
  unfold signWeight multiplier gates
  split
  next h =>
    have he (i) : (gate (A^2+1) M (b₁ i) (r i) (coord w j r L A p i) : ℤ) =
        ∑ s ∈ signs (r i), if 0 ≤ test (A^2+1) M (b₁ i) (r i) s
          (coord w j r L A p i).1 (coord w j r L A p i).2 then polarity s else 0 := by
      have he := gate_sum (A^2+1) M (b₁ i) (r i) (coord w j r L A p i).1 (coord w j r L A p i).2
      refine he.trans (ite_eq_right ?_)
      exact fun hi => hi.2 ((parity_eq w j r L p i).symm.trans (h i hi.1))
    change _ * (∏ i, (gate (A^2+1) M (b₁ i) (r i) (coord w j r L A p i) : ℤ)) = _
    simp_rw [he]
    rw [prod_univ_sum,mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    split
    next hσ => simp [show ∀ i, _ from hσ,mul_comm]
    next hσ =>
      unfold allowed at hσ
      push Not at hσ
      obtain ⟨i,hi⟩ := hσ
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (ite_eq_right (not_le.mpr hi)))
  next h =>
    unfold admissible at h
    push Not at h
    obtain ⟨i,hi,hx⟩ := h
    rw [parity_eq] at hx
    apply mul_eq_zero_of_right
    apply prod_eq_zero (mem_univ i)
    rw [hi]
    exact ite_eq_right (fun hh => hx hh.1)


abbrev SlotsFor (a m g : ℕ) := Newton.Slot (Col a) (Edge.labelCount a) (axes a m (2*g))

def wave {ℓ : ℕ} (A D : ℕ) (b : SlotsFor a m g → ZMod ℓ)
    (p : Grid.Point m (2*g)) (z : Word n a) :=
  ∏ i, b i ^ Newton.power (limit n A m D) (assignment z p) i.2

open scoped Classical in
def separatedNode {ℓ : ℕ} (M D : ℕ) (c : Coset m (2*g))
    (b : SlotsFor a m g → ZMod ℓ) :=
  if admissible w j r L A c ∧ ∀ i, b i ≠ 0 then
    ∑ σ ∈ choices w j r, (∏ i, polarity (σ i) : ℤ) *
      (∑ p ∈ points r L A D with Newton.Formula.residue p = c ∧ allowed w j r L A M p σ,
        (Grid.coeff l p:ZMod ℓ) * ∑ z ∈ S, wave A D b p z)
  else 0

theorem separated_eq {ℓ : ℕ} (M D : ℕ) (c : Coset m (2*g))
    (b : SlotsFor a m g → ZMod ℓ) :
    separatedNode w j r L l S M D c b =
      ∑ p ∈ points r L A D with Newton.Formula.residue p = c,
        (signWeight r b₁ L l M p:ZMod ℓ) * ∑ z ∈ S, wave A D b p z := by
  classical
  unfold separatedNode
  split
  next he =>
    simp only [sum_filter,mul_sum (s := points r L A D)]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    by_cases hc : Newton.Formula.residue p = c
    · simp only [hc,true_and,ite_true,weight,ite_eq_left he.1,Int.cast_sum,sum_mul]
      refine sum_congr rfl fun σ _ => ?_
      split <;> simp [mul_assoc]
    · simp [hc]
  next he =>
    symm
    refine sum_eq_zero fun p hp => ?_
    rw [weight,(mem_filter.mp hp).2]
    split
    next h =>
      push Not at he
      obtain ⟨i,hi⟩ := he h
      apply mul_eq_zero_of_right
      refine sum_eq_zero fun z _ => prod_eq_zero (mem_univ i) ?_
      have hx := assignment_bound z p (le_max_left n _)
        (fun x => (Free.coord_bound (mem_filter.mp hp).1 x).trans (le_max_right _ _))
      rw [hi,limit,zero_pow (Newton.power_bound hx i.2).1.ne']
    · simp

theorem local_split (M D : ℕ) (y : (RingAt B N₁)ˣ) (ℓ : ℕ) (x : ZMod ℓ) :
    localSample B w j v r L l hb s V C S M D y ℓ x =
      ∑ c : Coset m (2*g), separatedNode w j r L l S M D c
        (localBases B w j v r L l hb s V C M y c x) := by
  unfold localSample
  exact sum_congr rfl fun c _ => (separated_eq w j r L l S M D c _).symm

end ECSolve.FineDigits.Signed.Compress
