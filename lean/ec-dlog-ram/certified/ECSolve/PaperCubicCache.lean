import ECSolve.PaperCubic

/-! Share each truncated product over all coefficient rows with the
same sign vector and column. A linear scan of the resulting cache per
entry is still cubic in the order. -/
namespace ECSolve.Cubic
open TraceRead Project Degree.System Integration.Downstream
variable {ι K : Type*} [DecidableEq ι] [Field K] {s : List ι} {k : ℕ}

abbrev Key (ι : Type*) (k : ℕ) := (ι → Bool) × Col ι k

def block (s : List ι) (U : ι → Bool → List K) (u : (ι → Bool) → List K)
    (z : Key ι k) : Run (List K) :=
  let a := z.2.2
  let p := seriesProd (2*k) (fun i => ⟨U i (z.1 i),1⟩) (select s a.2)
  let t := Jet.mul (2*k) p.val (if z.2.1 then u z.1 else [-1])
  ⟨t.val,p.cost+t.cost+selectionCost s a.2+4⟩

theorem block_cost (hs : Layout s) (U : ι → Bool → List K) (u : (ι → Bool) → List K)
    (z : Key ι k) : (block s U u z).cost ≤ cellWork s.length k := by
  have hp := (seriesProd_cost (2*k) (v := fun i => (⟨U i (z.1 i),1⟩ : Run (List K)))
    (m := 1) (fun _ => le_rfl) (select s z.2.2.2)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (select_length s z.2.2.2)) _)
  have ht := Jet.mul_cost (2*k)
    (seriesProd (2*k) (fun i => ⟨U i (z.1 i),1⟩) (select s z.2.2.2)).val
    (if z.2.1 then u z.1 else [-1])
  have hc := selectionCost_le hs z.2.2.2
  unfold block cellWork destWork
  dsimp only
  omega

def keys (s : List ι) (k : ℕ) := branches s ×ˢ colList s k

def cache (s : List ι) (k : ℕ) (U : ι → Bool → List K) (u : (ι → Bool) → List K) :=
  Expand.Dense.tabulate (fun z =>
    let t := block s U u z
    ⟨(z,t.val),t.cost+3⟩) (keys s k)

theorem cache_cost (hs : Layout s) (U : ι → Bool → List K) (u : (ι → Bool) → List K) :
    (cache s k U u).cost ≤ 2+(keys s k).length*(cellWork s.length k+3+6) := by
  apply Expand.Dense.tabulate_cost
  exact fun z _ => Nat.add_le_add_right (block_cost hs U u z) _

variable [Fintype ι]

theorem block_fetch (hs : Layout s) (U : ι → Bool → List K) (u : (ι → Bool) → List K)
    (z : Key ι k) : fetch (cache s k U u).val z = (block s U u z).val := by
  obtain ⟨δ,hδ,he⟩ := branches_cover s z.1
  have hd : δ = z.1 := funext fun i => he i (hs.covers i)
  rw [hd] at hδ
  simp only [cache,Expand.Dense.tabulate_val]
  exact fetch_tabulate (s := keys s k) (fun a => (block s U u a).val)
    (List.mem_product.mpr ⟨hδ,col_mem hs z.2⟩)

def cell (s : List ι) (y : ι → K) (t : List (Key ι k × List K)) :
    Row ι k → Col ι k → K
  | .inl _, (b,a) => if b then (destination s (fun i => ⟨y i,1⟩) a).val else 0
  | .inr (ε,n), (b,a) =>
    if fits a ∧ a.1.val ≤ n.val then
      (Dense.read (fetch t (ε,b,a)) (n.val-a.1.val)).val
    else 0

theorem cell_eq (hs : Layout s) (y : ι → K) (U : ι → Bool → List K)
    (u : (ι → Bool) → List K) :
    cell s y (cache s k U u).val =
      fun i j => (Project.entry (k := k) s y U u i j).val := by
  funext i j
  obtain ⟨b,a⟩ := j
  rcases i with _|⟨ε,n⟩
  · cases b <;> rfl
  · rw [cell,block_fetch hs]
    cases b <;> simp only [Project.entry,entryWith,extract,block,Bool.false_eq_true,
      ↓reduceIte] <;> split <;> rfl

end ECSolve.Cubic
