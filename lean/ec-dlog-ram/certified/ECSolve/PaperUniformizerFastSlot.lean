import ECSolve.PaperUniformizerFast

namespace ECSolve.Jet

open PowerSeries ECIdentity ECIdentity.TateAddition ECIdentity.Joint TraceRead

variable {ι L : Type*} [Field L] {K : ℕ} {z : ι → L} {o : ι}
    {A : Input ι L} {P : Chart.Path z o}

namespace Block

def quickArg (p : Block L K) (A : Input ι L) (z : ι → L) (i : ι) :=
  (p.reg 2).quickParameter (p.target (A.ξ i)) (z i)

def quickSingle (p : Block L K) (A : Input ι L) (z : ι → L) (i : ι) :=
  (p.reg 2).theta (p.quickArg A z i)

def quickPair [LinearOrder ι] (p : Block L K) (A : Input ι L) (z : ι → L) (i j : ι) :=
  if i < j then (p.reg 2).theta ((p.quickArg A z i).mul (p.quickArg A z j)) else Cell.lit K 1

variable {x : L} {b : Chart.Triple L⟦X⟧} {p : Block L K} {D : Chart.Model x b}
    {hs : Chart.Seeds z o}

theorem Models.quickArg (h : p.Models (P.main hs)) (ha : A.Rep P K) (i : ι) :
    (p.quickArg A z i).Rep (P.arg hs i).val :=
  h.t.quickParameter (h.target ha i) (P.main hs).ht (P.arg_start hs i) (P.arg_X hs i) (hs.neg i)

theorem Models.quickSingle (h : p.Models (P.main hs)) (ha : A.Rep P K) (i : ι) :
    (p.quickSingle A z i).Rep (P.single hs i).val := by
  rw [P.single_eq]
  exact h.t.theta (h.quickArg ha i) (P.main hs).ht

theorem Models.quickPair [LinearOrder ι] (h : p.Models (P.main hs)) (ha : A.Rep P K) (i j : ι) :
    (p.quickPair A z i j).Rep (P.pair hs i j).val := by
  unfold Block.quickPair
  split
  next hij =>
    rw [P.pair_eq hs hij]
    have hu : ((p.quickArg A z i).mul (p.quickArg A z j)).Rep (P.arg hs i * P.arg hs j).val := by
      rw [Units.val_mul]
      exact (h.quickArg ha i).mul (h.quickArg ha j)
    exact h.t.theta hu (P.main hs).ht
  next hij =>
    rw [Chart.Path.pair, ite_eq_right hij]
    exact Cell.rep_one L K

theorem bound_quickArg (p : Block L K) (A : Input ι L) (z : ι → L) (i : ι) :
    (p.quickArg A z i).Bound (400*(K+1)^4) := by
  refine ((p.bound_reg 2).quickParameter (p.bound_target (A.ξ i)) (z i)).weaken ?_
  nlinarith [Nat.zero_le (K^4),Nat.zero_le (K^3),Nat.zero_le (K^2)]

theorem bound_quickSingle (p : Block L K) (A : Input ι L) (z : ι → L) (i : ι) :
    (p.quickSingle A z i).Bound (500*(K+1)^4) := by
  refine ((p.bound_reg 2).theta (p.bound_quickArg A z i)).weaken ?_
  nlinarith [Nat.zero_le (K^4),Nat.zero_le (K^3),Nat.zero_le (K^2)]

theorem bound_quickPair [LinearOrder ι] (p : Block L K) (A : Input ι L) (z : ι → L) (i j : ι) :
    (p.quickPair A z i j).Bound (900*(K+1)^4) := by
  rw [quickPair]
  split
  · refine ((p.bound_reg 2).theta ((p.bound_quickArg A z i).mul (p.bound_quickArg A z j))).weaken ?_
    nlinarith [Nat.zero_le (K^4),Nat.zero_le (K^3),Nat.zero_le (K^2)]
  · exact (Cell.bound_lit _ _).weaken (by have : 1 ≤ (K+1)^4 := Nat.one_le_pow _ _ (by omega); omega)

end Block


variable [LinearOrder ι] {a : ℕ} {hs : Chart.Seeds z o}
namespace Block

def quickTag (p : Block L K) (A : Input ι L) (z : ι → L) (c : Fin a → L) :
    Tag ι a → Cell L K :=
  Sum.elim (fun i : Fin 3 =>
    if i.val = 0 then Cell.lit K (-1) else if i.val = 1 then p.reg 1 else p.lam)
    (Sum.elim (p.quickArg A z) (Sum.elim (p.quickSingle A z)
      (Sum.elim (fun ij => p.quickPair A z ij.1 ij.2) (fun i => Cell.lit K (c i)))))

def quickSlot (p : Block L K) (A : Input ι L) (z : ι → L) (c : Fin a → L) :
    Expand.Slots ι a → Cell L K :=
  Sum.elim (fun _ => p.reg 2)
    (Sum.elim (p.quickTag A z c) (fun i => (p.quickTag A z c i).inverse))

theorem Models.quickTag {p : Block L K} (h : p.Models (P.main hs))
    (ha : A.Rep P K) (c : Fin a → Lˣ) (i : Tag ι a) :
    (p.quickTag A z (fun j => (c j).val) i).Rep
      (bases (Expand.pathBases P hs (unitMap C ∘ c)) i).val := by
  rcases i with i | i | i | ⟨i,j⟩ | i
  · fin_cases i
    · exact Cell.rep_neg_one L K
    · exact h.g
    · exact h.lam
  · exact h.quickArg ha i
  · exact h.quickSingle ha i
  · exact h.quickPair ha i j
  · exact Cell.rep_lit K (c i).val

theorem Models.quickSlot {p : Block L K} (h : p.Models (P.main hs))
    (ha : A.Rep P K) (c : Fin a → Lˣ) (i : Expand.Slots ι a) :
    (p.quickSlot A z (fun j => (c j).val) i).Rep
      (Expand.slotSeries (P.main hs).t (Expand.pathBases P hs (unitMap C ∘ c)) i) := by
  rcases i with _ | i | i
  · exact h.t
  · exact h.quickTag ha c i
  · exact (h.quickTag ha c i).unit_inverse

theorem bound_quickTag (p : Block L K) (A : Input ι L) (z : ι → L) (c : Fin a → L)
    (i : Tag ι a) : (p.quickTag A z c i).Bound (900*(K+1)^4) := by
  have ht : 1 ≤ (K+1)^4 := Nat.one_le_pow _ _ (by omega)
  have hq : (K+1)^3 ≤ (K+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  rcases i with i | i | i | ⟨i,j⟩ | i
  · fin_cases i
    · exact (Cell.bound_lit K (-1:L)).weaken (by omega)
    · exact (p.bound_reg 1).weaken (by omega)
    · exact p.bound_lam.weaken (by omega)
  · exact (p.bound_quickArg A z i).weaken (by omega)
  · exact (p.bound_quickSingle A z i).weaken (by omega)
  · exact p.bound_quickPair A z i j
  · exact (Cell.bound_lit K (c i)).weaken (by omega)

theorem bound_quickSlot (p : Block L K) (A : Input ι L) (z : ι → L) (c : Fin a → L)
    (i : Expand.Slots ι a) : (p.quickSlot A z c i).Bound (1000*(K+1)^4) := by
  have h : K+1 ≤ (K+1)^4 := Nat.le_self_pow (by decide) _
  rcases i with _ | i | i
  · exact (p.bound_reg 2).weaken (by omega)
  · exact (p.bound_quickTag A z c i).weaken (by omega)
  · exact (p.bound_quickTag A z c i).inverse.weaken (by omega)

end Block

namespace Input

def quickSlot (A : Input ι L) (z : ι → L) (o : ι) (c : Fin a → L) (K : ℕ)
    (i : Expand.Slots ι a) :=
  let p := A.main K (z o)
  ((p.quickSlot A z c i).charge p.cost).tick

def quickRaw (A : Input ι L) (z : ι → L) (o : ι) (c : Fin a → L) (K : ℕ)
    (i : Expand.Slots ι a) : Run (List L) :=
  (A.quickSlot z o c K i).out

def quickGuarded (A : Input ι L) (z : ι → L) (o : ι) (c : Fin a → L) (K : ℕ)
    (i : Expand.Slots ι a) : Run (List L) :=
  (A.quickSlot z o c K i).guard

theorem Rep.quickSlot (h : A.Rep P K) (hs : Chart.Seeds z o)
    (c : Fin a → Lˣ) (i : Expand.Slots ι a) :
    (A.quickSlot z o (fun j => (c j).val) K i).Rep
      (Expand.slotSeries (P.main hs).t (Expand.pathBases P hs (unitMap C ∘ c)) i) :=
  (((h.main hs).quickSlot h c i).charge _).tick

theorem Rep.quickRaw (h : A.Rep P K) (hs : Chart.Seeds z o)
    (c : Fin a → Lˣ) (i : Expand.Slots ι a) :
    Dense.decode (A.quickRaw z o (fun j => (c j).val) K i).val =
      trunc (K+1) (Expand.slotSeries (P.main hs).t
        (Expand.pathBases P hs (unitMap C ∘ c)) i) :=
  (h.quickSlot hs c i).decode

theorem Rep.quickGuarded (h : A.Rep P K) (hs : Chart.Seeds z o)
    (c : Fin a → Lˣ) (i : Expand.Slots ι a) :
    Dense.decode (A.quickGuarded z o (fun j => (c j).val) K i).val =
      Expand.slotPolys (P.main hs).t (Expand.pathBases P hs (unitMap C ∘ c)) K i :=
  (h.quickSlot hs c i).guard

theorem bound_quickSlot (A : Input ι L) (z : ι → L) (o : ι) (c : Fin a → L) (K : ℕ)
    (i : Expand.Slots ι a) :
    (A.quickSlot z o c K i).Bound (13000*(K+1)^4) := by
  have ht : 1 ≤ (K+1)^4 := Nat.one_le_pow _ _ (by omega)
  exact ((((A.main K (z o)).bound_quickSlot A z c i).charge
    (A.bound_block K (z o))).tick).weaken (by omega)

theorem quickRaw_cost (A : Input ι L) (z : ι → L) (o : ι) (c : Fin a → L) (K : ℕ)
    (i : Expand.Slots ι a) : (A.quickRaw z o c K i).cost ≤ 7000000*(K+1)^6 := by
  refine Nat.le_trans (A.bound_quickSlot z o c K i) ?_
  unfold rate
  rw [show 13000*(K+1)^4*(512*(K+1)^2) = 6656000*(K+1)^6 by ring]
  omega

theorem quickGuarded_cost (A : Input ι L) (z : ι → L) (o : ι) (c : Fin a → L) (K : ℕ)
    (i : Expand.Slots ι a) : (A.quickGuarded z o c K i).cost ≤ 7000000*(K+1)^6 := by
  refine ((A.bound_quickSlot z o c K i).guard).trans ?_
  have h : 1 ≤ (K+1)^4 := Nat.one_le_pow _ _ (by omega)
  refine (Nat.mul_le_mul_right (rate K) (show 13000*(K+1)^4+1 ≤ 13001*(K+1)^4 by omega)).trans ?_
  unfold rate
  rw [show 13001*(K+1)^4*(512*(K+1)^2) = 6656512*(K+1)^6 by ring]
  omega

end Input
end ECSolve.Jet
