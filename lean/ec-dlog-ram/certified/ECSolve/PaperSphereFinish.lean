import ECSolve.PaperSphereAddress
import ECSolve.PaperSphereOuter
import ECSolve.PaperSphereLiftCorrect

noncomputable section
namespace ECSolve.FineDigits.Sphere
open Primary ECIdentity Digits ShortBox.Teich PaperRate PaperRate.LiftedSearch
open Signed.Compress TraceRead TraceRead.Dense Uniqueness
attribute [local instance] Pullback.colOrder
variable (D : CurveInput)

abbrev field := (oddInput D).presentation
def word := digits _ _ _ (capacity' D)
def layers := order (input D).B (input D).d (size D) (width D)
def nodes := RAM.eta (field D) (degree D)
abbrev Data := SphereOuter.Data (word D) (width D) (depth D) (degree D)
abbrev Rows := RAM.ChartRows (width D) (field D).K

variable (y : Col (width D) → (field D).K) (t : Rows D) (data : Data D)
    (lo hi J : ℕ)

def output := SphereOuter.output (field D) (word D) (radix D) lo hi J (nodes D)
  (A D) (truncation D) (top D) data

def finish (setup : ℕ) :=
  let cols := Columns.indices (width D)
  let rows := Degree.System.tabulate (Project.branches cols) (output D data lo hi J)
  Cubic.finish cols (address (width D) (layers D)) y
    (fun i b => Degree.System.fetch t.2.1 (i,b)) ⟨rows,setup⟩

theorem finish_cost (setup : ℕ) :
    (finish D y t data lo hi J setup).cost ≤
      Cubic.work (3*width D-1) (layers D) setup (2^(3*width D-1)) := by
  unfold finish
  dsimp only
  refine (Cubic.finish_spec (Degree.colLayout _) _ _ _ _ le_rfl).2.trans ?_
  simp only [Degree.System.tabulate,List.length_map,Project.branches_length,
    (Degree.colLayout (width D)).length,column_count,le_refl]

variable (hr : ready D) (T : Family.Data (Col (width D)) (field D).K)
    (c : Edge.Label (width D) → (field D).Kˣ) (h : Col (width D) → ℕ)
    (f : ∀ ε, Shift (field D) T ε)

def Exact (hr : ready D) :=
  SphereOuter.Correct (field D) (word D) (radix D) (forms (radix D) (width_pos D) h)
    T c (size_gt D) f (nodes D) (RAM.eta_ne (field D) hr.2) (A D) (truncation D) data

theorem finish_eq (setup : ℕ) (ht : T.Positions) (hh : ∀ i, h i ≤ 6*width D+2)
    (hJ : J ≤ radius (radix D) (width D))
    (hy : ∀ i b, cut (field D).K (truncation D) (decode
      (Degree.System.fetch t.2.1 (i,b)) : PowerSeries (field D).K) =
        cut (field D).K (truncation D) (T.Y i b))
    (he : Exact D data T c h f hr) :
    (finish D T.y₀ t data lo hi J setup).val =
      sumSet (Degree.values T.F c) (word D) (forms (radix D) (width_pos D) h)
        (shell (radix D) (width D) lo hi J) := by
  let S := shell (radix D) (width D) lo hi J
  have hv := bounded (B := radix D) (width_pos D) (word D) hh
  have hY := (input D).hb
  have hf := recoverable_set ht hY hv c S
  unfold finish
  dsimp only
  rw [(Cubic.finish_spec (Degree.colLayout _) _ _ _ _ le_rfl).1]
  refine (Degree.System.evaluate_correct (Degree.colLayout _) T.valid hf hy ?_).trans
    (destination_set T c (word D) _ S hY)
  intro ε
  have hmem : ε ∈ Project.branches (Columns.indices (width D)) :=
    List.mem_toFinset.mp (by rw [(Degree.colLayout _).branches_set]; exact Finset.mem_univ _)
  rw [Degree.System.fetch_tabulate _ hmem]
  have hM : 0 < truncation D := by have := (input D).hd; have := (input D).hb.pos; unfold truncation order Degree.exponent; positivity
  have hA : 0 < A D := Nat.succ_pos _
  have h₁ := SphereOuter.branch_eq (field D) (word D) (radix D) lo hi J _ T c (size_gt D)
    f (nodes D) (RAM.eta_ne (field D) hr.2) (A D) (truncation D) (top D) data hA hJ he ε
  have h₂ := branchSet_eq (field D) (word D) _ S T c (size_gt D) f (nodes D)
    (RAM.eta_ne (field D) hr.2) hv (RAM.eta_inj (field D) hr.2) (enough D _)
      hM hA hY (spans D) (top_bound D) ε
  refine Eq.trans ?_ (h₁.trans h₂)
  refine Eq.trans ((cut_eq (truncation D) _ _).mpr ?_) (cut_repr _ _)
  intro i hi'
  rw [Polynomial.coeff_coe,coeff_getD,output,SphereOuter.output,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn]
  simp [hi']

end ECSolve.FineDigits.Sphere
