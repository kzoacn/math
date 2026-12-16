import ECSolve.JetPath
import ECSolve.ExpandPrefix

/-!
# Computing a complete marked-path slot

The slot index selects the formal parameter, a base or its reciprocal.
The final optional guard appends a unit term at degree `K+1`, including
when the formal parameter itself has zero truncation.
-/

namespace ECSolve.Jet

open TraceRead PowerSeries ECIdentity ECIdentity.Joint ECIdentity.TateAddition

variable {ι L : Type*} [Field L] {K a : ℕ}

namespace Cell

def guard (x : Cell L K) : Run (List L) :=
  let u := List.replicate (K+1) (0:L) ++ [1]
  let y := Dense.add x.val u
  ⟨y.val, x.cost + (y.cost + 16*(K+1) + 24)⟩

theorem decode_guard_term (L : Type*) [Field L] (n : ℕ) :
    Dense.decode (List.replicate n (0:L) ++ [1]) = Polynomial.X^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,Dense.decode_cons,map_zero,zero_add,ih,pow_succ']

theorem Rep.guard {x : Cell L K} {f : L⟦X⟧} (h : x.Rep f) :
    Dense.decode x.guard.val = Expand.guard K f := by
  simp only [Cell.guard,Dense.decode_add,decode_guard_term,h.decode,Expand.guard]

theorem length_guard (x : Cell L K) : x.guard.val.length ≤ K+2 := by
  simp only [guard,Dense.length_add,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]
  have := x.small
  omega

theorem Bound.guard {x : Cell L K} {b : ℕ} (h : x.Bound b) :
    x.guard.cost ≤ (b+1)*rate K := by
  rw [Nat.add_mul,one_mul]
  refine Nat.add_le_add h ?_
  have hu := Dense.cost_add x.val (List.replicate (K+1) (0:L) ++ [1])
  simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil] at hu
  have := x.small
  have := rate_linear K
  omega

end Cell

variable [LinearOrder ι] {z : ι → L} {o : ι} {A : Input ι L} {P : Chart.Path z o}
  {hs : Chart.Seeds z o}

namespace Block

def tag (p : Block L K) (A : Input ι L) (z : ι → L) (c : Fin a → L) :
    Tag ι a → Cell L K :=
  Sum.elim (fun i : Fin 3 =>
    if i.val = 0 then Cell.lit K (-1) else if i.val = 1 then p.reg 1 else p.lam)
    (Sum.elim (p.arg A z) (Sum.elim (p.single A z)
      (Sum.elim (fun ij => p.pair A z ij.1 ij.2) (fun i => Cell.lit K (c i)))))

def slot (p : Block L K) (A : Input ι L) (z : ι → L) (c : Fin a → L) :
    Expand.Slots ι a → Cell L K :=
  Sum.elim (fun _ => p.reg 2)
    (Sum.elim (p.tag A z c) (fun i => (p.tag A z c i).inverse))

theorem Models.tag {p : Block L K} (h : p.Models (P.main hs))
    (ha : A.Rep P K) (c : Fin a → Lˣ) (i : Tag ι a) :
    (p.tag A z (fun j => (c j).val) i).Rep
      (bases (Expand.pathBases P hs (unitMap C ∘ c)) i).val := by
  rcases i with i | i | i | ⟨i,j⟩ | i
  · fin_cases i
    · exact Cell.rep_neg_one L K
    · exact h.g
    · exact h.lam
  · exact h.arg ha i
  · exact h.single ha i
  · exact h.pair ha i j
  · exact Cell.rep_lit K (c i).val

theorem Models.slot {p : Block L K} (h : p.Models (P.main hs))
    (ha : A.Rep P K) (c : Fin a → Lˣ) (i : Expand.Slots ι a) :
    (p.slot A z (fun j => (c j).val) i).Rep
      (Expand.slotSeries (P.main hs).t (Expand.pathBases P hs (unitMap C ∘ c)) i) := by
  rcases i with _ | i | i
  · exact h.t
  · exact h.tag ha c i
  · exact (h.tag ha c i).unit_inverse

theorem bound_tag (p : Block L K) (A : Input ι L) (z : ι → L) (c : Fin a → L)
    (i : Tag ι a) : (p.tag A z c i).Bound (900*(K+1)^5) := by
  have ht : 1 ≤ (K+1)^5 := Nat.one_le_pow _ _ (by omega)
  have hq : (K+1)^3 ≤ (K+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  rcases i with i | i | i | ⟨i,j⟩ | i
  · fin_cases i
    · exact (Cell.bound_lit K (-1:L)).weaken (by omega)
    · exact (p.bound_reg 1).weaken (by omega)
    · exact p.bound_lam.weaken (by omega)
  · exact (p.bound_arg A z i).weaken (by omega)
  · exact (p.bound_single A z i).weaken (by omega)
  · exact p.bound_pair A z i j
  · exact (Cell.bound_lit K (c i)).weaken (by omega)

theorem bound_slot (p : Block L K) (A : Input ι L) (z : ι → L) (c : Fin a → L)
    (i : Expand.Slots ι a) : (p.slot A z c i).Bound (1000*(K+1)^5) := by
  have h : K+1 ≤ (K+1)^5 := Nat.le_self_pow (by decide) _
  rcases i with _ | i | i
  · exact (p.bound_reg 2).weaken (by omega)
  · exact (p.bound_tag A z c i).weaken (by omega)
  · exact (p.bound_tag A z c i).inverse.weaken (by omega)

end Block

namespace Input

def slot (A : Input ι L) (z : ι → L) (o : ι) (c : Fin a → L) (K : ℕ)
    (i : Expand.Slots ι a) :=
  let p := A.main K (z o)
  ((p.slot A z c i).charge p.cost).tick

def raw (A : Input ι L) (z : ι → L) (o : ι) (c : Fin a → L) (K : ℕ)
    (i : Expand.Slots ι a) : Run (List L) :=
  (A.slot z o c K i).out

def guarded (A : Input ι L) (z : ι → L) (o : ι) (c : Fin a → L) (K : ℕ)
    (i : Expand.Slots ι a) : Run (List L) :=
  (A.slot z o c K i).guard

theorem Rep.slot (h : A.Rep P K) (hs : Chart.Seeds z o)
    (c : Fin a → Lˣ) (i : Expand.Slots ι a) :
    (A.slot z o (fun j => (c j).val) K i).Rep
      (Expand.slotSeries (P.main hs).t (Expand.pathBases P hs (unitMap C ∘ c)) i) :=
  (((h.main hs).slot h c i).charge _).tick

theorem Rep.raw (h : A.Rep P K) (hs : Chart.Seeds z o)
    (c : Fin a → Lˣ) (i : Expand.Slots ι a) :
    Dense.decode (A.raw z o (fun j => (c j).val) K i).val =
      trunc (K+1) (Expand.slotSeries (P.main hs).t
        (Expand.pathBases P hs (unitMap C ∘ c)) i) :=
  (h.slot hs c i).decode

theorem Rep.guarded (h : A.Rep P K) (hs : Chart.Seeds z o)
    (c : Fin a → Lˣ) (i : Expand.Slots ι a) :
    Dense.decode (A.guarded z o (fun j => (c j).val) K i).val =
      Expand.slotPolys (P.main hs).t (Expand.pathBases P hs (unitMap C ∘ c)) K i :=
  (h.slot hs c i).guard

theorem bound_slot (A : Input ι L) (z : ι → L) (o : ι) (c : Fin a → L) (K : ℕ)
    (i : Expand.Slots ι a) :
    (A.slot z o c K i).Bound (13000*(K+1)^5) := by
  have hq : (K+1)^4 ≤ (K+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have ht : 1 ≤ (K+1)^5 := Nat.one_le_pow _ _ (by omega)
  exact ((((A.main K (z o)).bound_slot A z c i).charge
    (A.bound_block K (z o))).tick).weaken (by omega)

theorem raw_length (A : Input ι L) (z : ι → L) (o : ι) (c : Fin a → L) (K : ℕ)
    (i : Expand.Slots ι a) :
    (A.raw z o c K i).val.length ≤ K+1 :=
  (A.slot z o c K i).small

theorem guarded_length (A : Input ι L) (z : ι → L) (o : ι) (c : Fin a → L) (K : ℕ)
    (i : Expand.Slots ι a) :
    (A.guarded z o c K i).val.length ≤ K+2 :=
  (A.slot z o c K i).length_guard

theorem raw_cost (A : Input ι L) (z : ι → L) (o : ι) (c : Fin a → L) (K : ℕ)
    (i : Expand.Slots ι a) :
    (A.raw z o c K i).cost ≤ 7000000*(K+1)^7 := by
  refine Nat.le_trans (A.bound_slot z o c K i) ?_
  unfold rate
  rw [show 13000*(K+1)^5*(512*(K+1)^2) = 6656000*(K+1)^7 by ring]
  omega

theorem guarded_cost (A : Input ι L) (z : ι → L) (o : ι) (c : Fin a → L) (K : ℕ)
    (i : Expand.Slots ι a) :
    (A.guarded z o c K i).cost ≤ 7000000*(K+1)^7 := by
  refine Nat.le_trans (A.bound_slot z o c K i).guard ?_
  have ht : 1 ≤ (K+1)^5 := Nat.one_le_pow _ _ (by omega)
  refine Nat.le_trans (Nat.mul_le_mul_right _ (show 13000*(K+1)^5+1 ≤ 13001*(K+1)^5 by omega)) ?_
  unfold rate
  rw [show 13001*(K+1)^5*(512*(K+1)^2) = 6656512*(K+1)^7 by ring]
  omega

end Input
end ECSolve.Jet
