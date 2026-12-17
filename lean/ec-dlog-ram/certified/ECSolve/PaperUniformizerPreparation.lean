import ECSolve.PaperUniformizerFastSlot
import ECSolve.PaperUniformizerRate
import ECSolve.PaperIntegrationMoreSetup

/-! Raw slot and ordinate tables for the mixed schedule. The external
labels are supplied in the order used by the caller. The fixed input
allowance covers the three two-term lines, the abscissa lookup and the
sign-update chain on each slot request. -/
namespace ECSolve.Uniformizer
open TraceRead ECIdentity ECIdentity.Digits Expand Expand.Dense
attribute [local instance] Pullback.colOrder
variable {L : Type*} [Field L] {a : ℕ}

def ordinates (M : ℕ) (o : Col a) (A R S : L) (x z : Col a → L) :=
  tabulate (fun p : Col a × Bool =>
    let y := Family.rows o A R S x z M p.1 p.2
    ⟨(p,y.val),y.cost+2⟩) (Degree.System.pairs (Columns.indices a))

def slotsAt (M : ℕ) (o : Col a) (A R S : L) (x z : Col a → L)
    (c : Fin (Edge.labelCount a) → Lˣ) (ε : Degree.Signs a) :=
  let I := Family.input o A R S x z
  tabulate (fun i =>
    let t := I.quickRaw (Family.signs o z ε) o (fun j => (c j).val) M i
    ⟨t.val,t.cost+4096*(a+1)^2⟩) (slots a).list

def allSlots (M : ℕ) (o : Col a) (A R S : L) (x z : Col a → L)
    (c : Fin (Edge.labelCount a) → Lˣ) :=
  let s := Integration.signedOrder a
  let t := tabulate (fun ε =>
    let v := slotsAt M o A R S x z c ε
    ⟨(ε,v.val),v.cost+4⟩) s.val
  (⟨t.val,s.cost+t.cost⟩ : Run _)

theorem slotsAt_eq (M : ℕ) (T : Family.Data (Col a) L)
    (c : Fin (Edge.labelCount a) → Lˣ) (ε : Degree.Signs a) :
    (slotsAt M T.o T.F.a T.F.r T.F.s T.x T.z c ε).val.map TraceRead.Dense.decode =
      (slots a).list.map (fun i => PowerSeries.trunc (M+1)
        (slotSeries ((T.path ε).main (T.seed ε)).t
          (pathBases (T.path ε) (T.seed ε) (TateAddition.unitMap PowerSeries.C ∘ c)) i)) := by
  simp only [slotsAt,tabulate_val,List.map_map]
  exact congrArg (fun f => (slots a).list.map f)
    (funext ((T.input_rep ε M).quickRaw (T.seed ε) c))

def ordWork (a M : ℕ) := 2+(3*a-1)*2*(25600*(M+1)^2*(M.log2+1)+2+6)

def slotWork (a M : ℕ) := 2+edgeSlots a*(7000000*(M+1)^6+4096*(a+1)^2+6)

def allWork (a M : ℕ) := Integration.orderWork a+(2+2^(3*a-1)*(slotWork a M+4+6))

theorem ordinates_cost (M : ℕ) (o : Col a) (A R S : L) (x z : Col a → L) :
    (ordinates M o A R S x z).cost ≤ ordWork a M := by
  have h : (Degree.System.pairs (Columns.indices a)).length = (3*a-1)*2 := by
    rw [Degree.System.pairs,List.length_product,Columns.indices_length]
    rfl
  unfold ordWork
  rw [← h]
  apply tabulate_cost
  exact fun p _ => Nat.add_le_add_right (Family.rows_cost _ _ _ _ _ _ _ p.1 p.2) _

theorem slotsAt_cost (M : ℕ) (o : Col a) (A R S : L) (x z : Col a → L)
    (c : Fin (Edge.labelCount a) → Lˣ) (ε : Degree.Signs a) :
    (slotsAt M o A R S x z c ε).cost ≤ slotWork a M := by
  unfold slotWork
  rw [← edge_slot_count,← (slots a).length]
  apply tabulate_cost
  exact fun i _ => Nat.add_le_add_right (Jet.Input.quickRaw_cost _ _ _ _ _ i) _

theorem allSlots_cost (M : ℕ) (o : Col a) (A R S : L) (x z : Col a → L)
    (c : Fin (Edge.labelCount a) → Lˣ) :
    (allSlots M o A R S x z c).cost ≤ allWork a M := by
  have h : (Integration.signedOrder a).val.length = 2^(3*a-1) := by
    rw [(Integration.order_spec a).1,Project.branches_length,Columns.indices_length]
  unfold allWork
  rw [← h]
  apply Nat.add_le_add (Integration.order_spec a).2
  apply tabulate_cost
  exact fun ε _ => Nat.add_le_add_right (slotsAt_cost M o A R S x z c ε) _

end ECSolve.Uniformizer

namespace ECSolve.Uniformizer
open FineDigits PaperRate PaperRate.LiftedSearch Primary TraceCRT.BinaryPT Expand

def factorCost (a : ℕ) :=
  6000000 + (2+3*a*2*(25600+2+6)) +
  (22*2^(3*a)+32*a+12 + (2+2^(3*a)*((2+edgeSlots a*(7000000+4096*(a+1)^2+6))+4+6)))

def setup (a M : ℕ) := computeWork M + ordWork a M + allWork a M

theorem setup_le (a M : ℕ) : setup a M ≤ factorCost a * (M+6)^6 := by
  let W := (M+6)^6
  have hw : 1 ≤ W := by unfold W; exact Nat.one_le_pow _ _ (by omega)
  have mul (n : ℕ) := Nat.le_mul_of_pos_right n hw
  have h₁ : (M+1)^6 ≤ W := Nat.pow_le_pow_left (by omega) _
  have h₂ : computeWork M ≤ 6000000*W := by
    have ht : (M+6)^2 ≤ W := Nat.pow_le_pow_right (by omega) (by decide)
    unfold computeWork Jet.rate W
    unfold W at ht
    nlinarith only [ht,Nat.zero_le ((M+6)^6)]
  have h₃ : 25600*(M+1)^2*(M.log2+1) ≤ 25600*W := by
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log2_le_self M))).trans
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 6)).trans h₁
  have h₄ : ordWork a M ≤ (2+3*a*2*(25600+2+6))*W := by
    unfold ordWork
    rw [add_mul,mul_assoc (3*a*2),add_mul (25600+2),add_mul 25600]
    exact Nat.add_le_add (mul _) (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.add_le_add
        (Nat.add_le_add h₃ (mul _)) (mul _)))
  have h₅ : slotWork a M ≤ (2+edgeSlots a*(7000000+4096*(a+1)^2+6))*W := by
    unfold slotWork
    rw [add_mul,mul_assoc (edgeSlots a),add_mul (7000000+_),add_mul 7000000]
    exact Nat.add_le_add (mul _) (Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (mul _)) (mul _)))
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le (3*a) 1)
  unfold setup factorCost
  rw [add_mul,add_mul 6000000]
  apply Nat.add_le_add (Nat.add_le_add h₂ h₄)
  unfold allWork Integration.orderWork
  rw [add_mul,add_mul 2 (2^_*_),mul_assoc (2^(3*a)),add_mul (_+4),add_mul _ 4]
  exact Nat.add_le_add ((Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left 22 he) _) _).trans (mul _)) (Nat.add_le_add
      (mul _) (Nat.mul_le_mul he (Nat.add_le_add (Nat.add_le_add h₅ (mul _)) (mul _))))

theorem factor_low : Low (fun _ n => factorCost (places n)) := by
  have hd := Low.width_low
  have ht := (Low.const 3).mul hd
  have he := Low.exp (f := fun _ n => 3*places n) (k := 15)
    (fun _ n hn => by have := places_bound hn; omega)
  have hs := ht.mono (g := fun _ n => 3*places n-1) (fun _ _ _ => Nat.sub_le _ _)
  have htags := ((Low.const 3).add ((Low.const 3).mul hs)).add ((Low.const 2).mul (hs.pow 2))
  have hslot := (Low.const 1).add ((Low.const 2).mul htags)
  have h₁ := (Low.const 2).add ((ht.mul (Low.const 2)).mul (Low.const (25600+2+6)))
  have h₂ := (((Low.const 22).mul he).add ((Low.const 32).mul hd)).add (Low.const 12)
  have h₃ := (Low.const 2).add (hslot.mul (((Low.const 7000000).add
    ((Low.const 4096).mul ((hd.add (Low.const 1)).pow 2))).add (Low.const 6)))
  exact ((Low.const 6000000).add h₁).add
    (h₂.add ((Low.const 2).add (he.mul ((h₃.add (Low.const 4)).add (Low.const 6)))))

theorem setup_budget : ∃ k, ∀ D : CurveInput,
    let M := 2*order (input D).B (input D).d (radix D) (width D)
    setup (width D) M ≤ overhead k (bitSpan D.q)*(input D).B^12 := by
  obtain ⟨j,hj⟩ := order_le
  have hlow : Low (fun _ n => overhead j n) := ⟨j,fun _ _ _ => le_rfl⟩
  obtain ⟨k,hk⟩ := factor_low.mul (((Low.const 8).mul hlow).pow 6)
  refine ⟨k,fun D => ?_⟩
  let n := bitSpan D.q
  have hn := bitSpan_gt_one D.q
  have hy := (input D).hb.pos
  have hm := (hj D).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Admissible.grouped_bounds (selector D.presentation.p) n).1 2))
  have hl : 2*order (input D).B (input D).d (radix D) (width D)+6 ≤
      8*overhead j n*(input D).B^2 := by
    have hp : 0 < overhead j n * (input D).B^2 := by unfold overhead; positivity
    change _ ≤ overhead j n * (input D).B^2 at hm
    rw [mul_assoc]
    omega
  apply (setup_le _ _).trans
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 6)).trans
  rw [mul_pow _ ((input D).B^2),← pow_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ (hk 0 _ hn)

end ECSolve.Uniformizer

namespace ECSolve.Uniformizer
open TraceRead ECIdentity ECIdentity.Digits Expand Expand.Dense FineDigits PaperRate
  PaperRate.LiftedSearch Primary TraceCRT.BinaryPT
attribute [local instance] Pullback.colOrder

variable {L : Type*} [Field L] {a : ℕ}

theorem allSlots_eq (M : ℕ) (T : Family.Data (Col a) L)
    (c : Fin (Edge.labelCount a) → Lˣ) :
    (allSlots M T.o T.F.a T.F.r T.F.s T.x T.z c).val.map
        (fun p => (p.1,p.2.map TraceRead.Dense.decode)) =
      (Project.branches (Columns.indices a)).map (fun ε =>
        (ε,(slots a).list.map (fun i => PowerSeries.trunc (M+1)
          (slotSeries ((T.path ε).main (T.seed ε)).t
            (pathBases (T.path ε) (T.seed ε) (TateAddition.unitMap PowerSeries.C ∘ c)) i)))) := by
  simp only [allSlots,tabulate_val,(Integration.order_spec a).1,List.map_map,
    Function.comp_def,slotsAt_eq]

theorem ordinates_eq (M : ℕ) (T : Family.Data (Col a) L) (i : Col a) (b : Bool) :
    Uniqueness.cut L M (TraceRead.Dense.decode (Degree.System.fetch
      (ordinates M T.o T.F.a T.F.r T.F.s T.x T.z).val (i,b)) : PowerSeries L) =
      Uniqueness.cut L M (T.Y i b) := by
  simp only [ordinates,tabulate_val]
  have h := Degree.System.fetch_tabulate (fun p : Col a × Bool =>
    (Family.rows T.o T.F.a T.F.r T.F.s T.x T.z M p.1 p.2).val)
    (Degree.System.pair_mem (Degree.colLayout a) i b)
  unfold Degree.System.tabulate at h
  rw [h]
  exact T.rows_correct _ _ _

variable [DecidableEq L]

def prepare (M : ℕ) (o : Col a) (A R S : L) (x z : Col a → L)
    (c : Fin (Edge.labelCount a) → Lˣ) :=
  let u := compute M o A R S x z
  let ys := ordinates M o A R S x z
  let ps := allSlots M o A R S x z c
  (⟨(u.val,ys.val,ps.val),u.cost+ys.cost+ps.cost⟩ : Run _)

theorem prepare_cost (M : ℕ) (o : Col a) (A R S : L) (x z : Col a → L)
    (c : Fin (Edge.labelCount a) → Lˣ) :
    (prepare M o A R S x z c).cost ≤ setup a M := by
  have hu : (compute M o A R S x z).cost ≤ computeWork M :=
    Nat.add_le_add_right (Jet.Input.bound_main _ _ _ _) _
  exact Nat.add_le_add (Nat.add_le_add hu (ordinates_cost _ _ _ _ _ _ _))
    (allSlots_cost _ _ _ _ _ _ _ _)

theorem prepare_budget : ∃ k, ∀ D : CurveInput,
    let M := 2*order (input D).B (input D).d (radix D) (width D)
    ∀ (o : Col (width D)) (A R S : D.K) (x z : Col (width D) → D.K)
      (c : Fin (Edge.labelCount (width D)) → D.Kˣ),
    (prepare M o A R S x z c).cost ≤ overhead k (bitSpan D.q)*(input D).B^12 := by
  obtain ⟨k,hk⟩ := setup_budget
  exact ⟨k,fun D o A R S x z c => (prepare_cost _ o A R S x z c).trans (hk D)⟩

end ECSolve.Uniformizer
