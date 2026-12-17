import ECSolve.PaperUniformizerNewtonRate

namespace ECSolve.FineDigits.Newton
open TraceRead Expand Expand.Dense ECIdentity ECIdentity.Digits ECIdentity.Joint
open PaperRate PaperRate.LiftedSearch Primary TraceCRT.BinaryPT
variable {K : Type*} [Field K] {M n a : ℕ}

/-- Build the row index by zipping the raw slots with their order. Charge
a full linear search per key, plus the enumeration of all table keys. -/
def indexing (m n : ℕ) :=
  128*(1+2*m+1)*((m+1)*(n+n*n+1)+1)

def batch (M : ℕ) (unit : List K) (rows : List (List K))
    (c : Option (Edge.Tag a) → Index n → ℤ) (nodes : List K) :=
  let t := build M (tags a) (inputs a unit rows) c
  let r := tabulate (fun z => evaluate z t.val) nodes
  (⟨r.val,t.cost+indexing (edgeTags a) n+r.cost⟩ : Run _)

theorem batch_eq (xs : List (List K)) (unit : List K)
    (U : Option (Edge.Tag a) → (PowerSeries K)ˣ)
    (v : Option (Edge.Tag a) → (Fin n → ℤ) → ℤ)
    (h : ∀ j, Dense.decode (inputs a unit xs j) = PowerSeries.trunc (M+1) (U j).val)
    (nodes : List K) :
    (batch M unit xs (fun j => coeff (v j)) nodes).val =
      nodes.map (fun z => (keys (tags a) n).map (fun i =>
        (i,base z M (U i.1) (v i.1) i.2, dual z M (U i.1) (v i.1) i.2))) := by
  unfold batch
  dsimp only
  rw [tabulate_val]
  exact List.map_congr_left fun z _ => evaluate_eq _ _ U v h z

theorem batch_cost (M : ℕ) (unit : List K) (rows : List (List K))
    (c : Option (Edge.Tag a) → Index n → ℤ) (nodes : List K)
    {b : ℕ} (hb : ∀ j i, (c j i).natAbs.log2 ≤ b) :
    (batch M unit rows c nodes).cost ≤ tableWork M b (edgeTags a) n+indexing (edgeTags a) n+
      (2+nodes.length*(evalWork M (edgeTags a) n+6)) := by
  have ht := build_cost M (tags a) (inputs a unit rows) c hb
  have hr := tabulate_cost (fun z => evaluate z (build M (tags a) (inputs a unit rows) c).val)
    nodes (fun z _ => evaluate_cost M (tags a) (inputs a unit rows) c z)
  rw [tags_length] at ht hr
  exact Nat.add_le_add (Nat.add_le_add_right ht _) hr

theorem batch_budget (b₀ n₀ h₀ : ℕ) : ∃ j, ∀ (D : CurveInput) (n : ℕ),
    let q := bitSpan D.q
    let M := 2*order (input D).B (input D).d (radix D) (width D)
    ∀ {F : Type} [Field F] (unit : List F) (rows : List (List F))
      (c : Option (Edge.Tag (width D)) → Index n → ℤ) (nodes : List F),
      (∀ u i, (c u i).natAbs.log2 ≤ overhead b₀ q) → n ≤ overhead n₀ q →
      nodes.length ≤ overhead h₀ q*(input D).B^2 →
      (batch M unit rows c nodes).cost ≤ overhead j q*(input D).B^6 := by
  obtain ⟨j,k,hjk⟩ := mixed_budget b₀ n₀
  have h (i : ℕ) : Low (fun _ n => overhead i n) := ⟨i,fun _ _ _ => le_rfl⟩
  have ht := (tags_low.add (Low.const 1)).mul (((h n₀).add ((h n₀).mul (h n₀))).add (Low.const 1))
  have hi := ((Low.const 128).mul (((Low.const 1).add ((Low.const 2).mul tags_low)).add
    (Low.const 1))).mul (ht.add (Low.const 1))
  obtain ⟨l,hl⟩ := ((h j).add hi).add ((Low.const 2).add ((h h₀).mul ((h k).add (Low.const 6))))
  refine ⟨l,fun D n {F} _ unit rows c nodes hc hn hz => ?_⟩
  let q := bitSpan D.q
  let Y := (input D).B
  have hy : 0 < Y := (input D).hb.pos
  have hm := hjk D (overhead b₀ q) n le_rfl hn
  apply (batch_cost _ unit rows c nodes hc).trans
  apply le_trans _ (Nat.mul_le_mul_right (Y^6) (hl 0 q (bitSpan_gt_one _)))
  change _ ≤ (overhead j q + indexing (edgeTags (width D)) (overhead n₀ q) +
    (2+overhead h₀ q*(overhead k q+6)))*Y^6
  rw [add_mul (_+_) (2+_),add_mul (overhead j q),add_mul 2 _ (Y^6)]
  refine Nat.add_le_add (Nat.add_le_add hm.1 ?_) (Nat.add_le_add
    (Nat.le_mul_of_pos_right _ (by positivity)) ?_)
  · apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
    unfold indexing
    gcongr
  · refine (Nat.mul_le_mul hz (Nat.add_le_add hm.2 (Nat.le_mul_of_pos_right 6
      (show 0 < Y^2 by positivity)))).trans ?_
    rw [← add_mul,mul_mul_mul_comm,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (by decide))

end ECSolve.FineDigits.Newton
