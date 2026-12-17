import ECSolve.PaperUniformizerLiftLoad

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset TraceRead ECIdentity Joint FineDigits FineDigits.Signed Lifted Grid
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT FineDigits.Newton.Formula.Setup
open FineDigits.Signed.Compress FineDigits.Newton.Formula Digits
variable {a n Y d g : ℕ}

private theorem byOrder_extra {α β γ : Type} (e : Fin n ≃ α) (f : α → Run β) (g : α → Run γ)
    {c : ℕ} (hc : ∀ i, (f i).cost ≤ (g i).cost + c) :
    (byOrder e f).cost ≤ (byOrder e g).cost + n*c := by
  simp only [byOrder,tab,Vector.getElem_ofFn,Fin.eta]
  rw [add_assoc]
  apply Nat.add_le_add_left
  have hh := sum_le_sum (s := univ) (fun i _ =>
    show (f (e i)).cost+8 ≤ (g (e i)).cost+8+c by have := hc (e i); omega)
  simpa [sum_add_distrib] using hh

variable (B : Presentation) (N M s d₀ : ℕ) (hb : 2 < n)
  (w : Digits.Word Y d) (j : Edge.Step w) (ha : 0 < a) (h : Col a → ℕ)
  (q : Fin (Edge.quotientCount w j.val) → Choice g) (A : ℕ)
  (u : List B.K) (rows : List (List B.K))

local notation "L₀" => Newton.Formula.Setup.layout (Edge.ordinaryCount w j.val) q
local notation "m₀" => Newton.Formula.Setup.dim (Edge.ordinaryCount w j.val) q

def compile :=
  let xs := load B M a u rows
  let L := layoutRun (Edge.ordinaryCount w j.val) q
  let t := byOrder (cosetOrder m₀ (2*g)) fun r =>
    let c := Newton.Formula.Setup.decode r
    let b := build hb w j ha h q L.val A c.val
    let z := table B N M s d₀ xs.val b.val
    (⟨z.val,c.cost+b.cost+z.cost⟩ : Run _)
  (⟨t.val,xs.cost+L.cost+t.cost⟩ : Run _)

theorem compile_eq (V : (PowerSeries B.K)ˣ) (C : Inputs (PowerSeries B.K) a)
    (hx : Correct B M (load B M a u rows).val V C) (hn : 0 < N) (hd : d₀+1 < B.q)
    (r : Coset m₀ (2*g)) (i : Fin (d₀+1)) (t : Address a (axes a m₀ (2*g))) :
    decode B ((compile B N M s d₀ hb w j ha h q A u rows).val r i t) =
      reprPoly B N (nodeBases B N M s V (lifted B N M C)
        (gridVector w j (forms n ha h) q L₀ A hb r) (etaUnit B N hd i) t) := by
  simp only [compile,byOrder_val,decode_val,build_val,layoutRun]
  exact table_eq B N M s _ _ V C hx hn hd i t

theorem compile_cost {c : ℕ}
    (hc : ∀ r, (table B N M s d₀ (load B M a u rows).val
      (gridVector w j (forms n ha h) q L₀ A hb r)).cost ≤ c) :
    (compile B N M s d₀ hb w j ha h q A u rows).cost ≤
      (load B M a u rows).cost +
      (Newton.Formula.Setup.run hb w j ha h q A M u rows []).cost + 2^axisCount m₀ (2*g)*c := by
  unfold compile Newton.Formula.Setup.run
  dsimp only
  rw [← add_assoc _ (layoutRun _ _).cost,add_assoc (_+_) _ (_*_)]
  refine Nat.add_le_add_left (byOrder_extra _ _ _ ?_) _
  intro r
  simp only [perCoset,decode_val,build_val,layoutRun]
  have := hc r
  exact (Nat.add_le_add_left this _).trans
    (Nat.add_le_add_right (Nat.le_add_right _ _) _)

theorem load_budget : ∃ b, ∀ (T : CurveInput),
    let B := (oddInput T).presentation
    let m := 2*FineDigits.order (input T).B (input T).d (radix T) (LiftedSearch.width T)
    ∀ (u : List B.K) (rows : List (List B.K)),
    (load B m (LiftedSearch.width T) u rows).cost ≤ overhead b (bitSpan T.q)*(input T).B^6 := by
  obtain ⟨l,hl⟩ := order_le
  have h : Low (fun _ n => overhead l n) := ⟨l,fun _ _ _ => le_rfl⟩
  have hm := ((Low.const 2).mul h).add (Low.const 1)
  have ht := (Low.const 1).add ((Low.const 2).mul Newton.tags_low)
  have hc := ((Low.const 128).mul (ht.add (Low.const 1))).mul (hm.pow 2)
  obtain ⟨b,hb⟩ := low_tariff ((Low.const 1).add Newton.tags_low) hc
  refine ⟨b,fun T u rows => ?_⟩
  let n := bitSpan T.q
  let Y := (input T).B
  have hy : 0 < Y := (input T).hb.pos
  have hM := (hl T).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (PaperRate.Admissible.grouped_bounds (selector T.presentation.p) n).1 2))
  have he : 2*FineDigits.order Y (input T).d (radix T) (LiftedSearch.width T)+1 ≤
      (2*overhead l n+1)*Y^2 := by
    rw [add_mul,one_mul,mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 hM) (pow_pos hy 2)
  apply (load_cost ..).trans
  apply le_trans _ (Nat.mul_le_mul_right (Y^6) (hb 0 n (bitSpan_gt_one _)))
  apply scale_fixed _ (pow_pos hy 6)
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2)).trans
  rw [mul_pow,← pow_mul,← mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (by decide))

end ECSolve.ShortBox.Teich.RAM
