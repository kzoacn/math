import ECSolve.GaussPlans

/-!
# Scanning the integer rectangle labels

The scan includes the all-zero inactive label on coarse coordinates.
The arithmetic for an integral is invoked only after testing both the
per-axis choices and the global squared radius.
-/

namespace ECSolve.Gauss.Program
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT
open ECSolve.Integral.Program (axisIndex axis_index axis_value doubled_entry doubled_vec
  coordinates coordinates_program plan_entry)
open BinaryEC.Smoothing (Plan Indices choices active)

section Index

variable {d : ℕ} {K : Ax d → ℕ}

abbrev Candidate (d : ℕ) := Ax d × Bool → Fin (91*(d+1)+1)

def labels (v : Candidate d) : Indices (Ax d) := fun j => (v j).val

def selectedTile (P : ℕ) (c : Plan K) (f : Indices (Ax d) → GaussianInt)
    (v : Candidate d) : GaussianInt :=
  if labels v ∈ tiles P c then f (labels v) else 0

theorem tile_sum (P : ℕ) (c : Plan K) (f : Indices (Ax d) → GaussianInt) :
    (∑ j : Fin ((91*(d+1)+1)^((d+1)*2)),
      selectedTile P c f (coordinates (axisIndex d) (91*(d+1)) j))
      = ∑ v ∈ tiles P c, f v := by
  rw [Equiv.sum_comp (coordinates (axisIndex d) (91*(d+1))) (selectedTile P c f)]
  unfold selectedTile
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ => labels x) (fun _ h => (Finset.mem_filter.mp h).2)
    (fun _ _ _ _ e => funext fun j => Fin.ext (congrFun e j)) ?_ (fun _ _ => rfl)
  intro v hv
  have hu (j : Ax d × Bool) : v j < 91*(d+1)+1 := by
    have hj := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1 j
    unfold choices at hj
    split at hj
    · rw [Finset.mem_Icc,axes_card] at hj
      omega
    · rw [Finset.mem_singleton] at hj
      omega
  let w : Candidate d := fun j => ⟨v j,hu j⟩
  exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩

end Index

variable {I : Type} {X : I → Tree} {d : I → ℕ} {J : ∀ i, Job (d i)}
  {K : ∀ i, Ax (d i) → ℕ} {c : ∀ i, Plan (K i)} {v : ∀ i, Indices (Ax (d i))}

theorem double_sum (hd : P X d) (hs : Small X d) {f : ∀ i, Ax (d i) × Bool → ℕ}
    (hf : PF X f) : P X (fun i => ∑ j, f i j) := by
  have ht : PF X (fun i j => f i ((axisIndex (d i)).symm j)) :=
    fun {_ _ _} he {_} hj => hf he (axis_value _ _ he hj)
  exact (nsum (hd.succ.nmul (P.const X 2)) (hs.succ.mul (Small.const X 2)) ht).congr
    fun i => Fintype.sum_equiv (axisIndex (d i)).symm _ _ fun _ => rfl

theorem double_all (hd : P X d) (hs : Small X d) {f : ∀ i, Ax (d i) × Bool → Prop}
    [∀ i j, Decidable (f i j)] (hf : PF X (fun i j => decide (f i j))) :
    P X (fun i => decide (∀ j, f i j)) := by
  have ht : PF X (fun i j => decide (f i ((axisIndex (d i)).symm j))) :=
    fun {_ _ _} he {_} hj => hf he (axis_value _ _ he hj)
  apply (allFin (hd.succ.nmul (P.const X 2)) (hs.succ.mul (Small.const X 2))
    (f:=fun i j => f i ((axisIndex (d i)).symm j)) ht).congr
  intro i
  simp only [Equiv.forall_congr_right]

theorem choice_test (hd : P X d) (hc : P X c) (hv : P X v) {a : ∀ i, Ax (d i) × Bool}
    (ha : P X a) : P X (fun i => decide (v i (a i) ∈ choices (c i) (a i))) := by
  have hu := doubled_entry hv ha
  have ht := (plan_entry hc ha.fst).isSome
  have huge := (P.const X 91).nmul (axis_count hd)
  have hp := ((P.const X 1).nle hu).band (hu.nle huge)
  apply (ht.bite hp (hu.eq (P.const X 0))).congr
  intro i
  unfold choices active
  split <;> simp_all only [Finset.mem_Icc,Finset.mem_singleton]
  simp

theorem tile_test (h : Prepared X J) (hc : P X c) (hv : P X v) :
    P X (fun i => decide (v i ∈ tiles (J i).P (c i))) := by
  have hl : P X (fun i => decide (∀ j, v i j ∈ choices (c i) j)) := by
    refine double_all h.dim h.scale.rank_small ?_
    intro L Y σ he j hj
    exact choice_test (h.dim.pull he) (hc.pull he) (hv.pull he) hj
  have hh : P X (fun i => ∑ j, ((J i).step * v i j)^2) := by
    refine double_sum h.dim h.scale.rank_small ?_
    intro L Y σ he j hj
    exact (((step_program h).pull he).nmul (doubled_entry (hv.pull he) hj)).npow_const 2
  apply (hl.band (hh.nle ((P.const X 1024).nmul h.precision))).congr
  intro i
  simp [tiles,Fintype.mem_piFinset,Job.step]

theorem labels_program (hd : P X d) (hs : Small X d)
    {x : ∀ i, Candidate (d i)} (hx : PF X x) : P X (fun i => labels (x i)) := by
  refine doubled_vec hd hs ?_
  intro L Y σ he a ha
  exact (hx he ha).finVal

theorem tile_sum_program (h : Prepared X J) (hc : P X c)
    {f : ∀ i, Indices (Ax (d i)) → GaussianInt}
    (hf : ∀ {L : Type} {Y : L → Tree} {σ : L → I}, BinaryPT.Sub X Y σ →
      ∀ {v : ∀ j, Indices (Ax (d (σ j)))}, P Y v →
      (∀ j, v j ∈ tiles (J (σ j)).P (c (σ j))) → P Y (fun j => f (σ j) (v j))) :
    P X (fun i => ∑ v ∈ tiles (J i).P (c i), f i v) := by
  let radix := fun i => 91*(d i+1)
  let view := fun i => coordinates (axisIndex (d i)) (radix i)
  have hn : P X radix := (P.const X 91).nmul h.dim.succ
  have hs := h.scale.rank_small
  have hb := hs.succ.mul (Small.const X 2)
  have ht := hn.succ.npow (h.dim.succ.nmul (P.const X 2)) hb
  apply (gsumFin ht h.scale.candidates
    (f:=fun i j => selectedTile (J i).P (c i) (f i) (view i j)) ?_).congr
  · exact fun i => tile_sum _ _ _
  · intro L Y σ he j hj
    have hx : PF Y (fun t => view (σ t) (j t)) :=
      coordinates_program (e:=fun t => axisIndex (d (σ t))) (hn.pull he) (hb.pull he)
        (axis_index Y (fun t => d (σ t))) hj
    have hv := labels_program (h.dim.pull he) (hs.pull he) (x:=fun t => view (σ t) (j t)) hx
    apply (tile_test (h.pull he) (hc.pull he) hv).boolCases
    · intro T Z τ he' ht'
      have hu := hf (he.trans he') (hv.pull he') (fun i => of_decide_eq_true (ht' i))
      exact hu.congr fun i => (if_pos (of_decide_eq_true (ht' i))).symm
    · intro T Z τ _ ht'
      exact (P.const Z (0:GaussianInt)).congr fun i =>
        (if_neg (of_decide_eq_false (ht' i))).symm

end ECSolve.Gauss.Program
