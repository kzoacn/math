import ECSolve.PaperSphereVector
namespace ECSolve.FineDigits.Sphere
open Primary ECIdentity Digits ShortBox.Teich PaperRate PaperRate.LiftedSearch
open Signed.Compress TraceRead TraceRead.Dense Uniqueness
attribute [local instance] Pullback.colOrder
variable (D : CurveInput)
variable (y : Col (width D) → (field D).K) (t : Rows D) (data : Data D)
    (lo hi J : ℕ)
def chargedOutput (ε : Degree.Signs (width D)) :=
  let z := RAM.collect (field D) (word D) (radix D) lo hi J (truncation D) (top D)
    (nodes D) (A D) data ε
  (⟨List.ofFn fun i : Fin (truncation D+1) => z.val[i.val],
    z.cost + 4*(truncation D+1)+8⟩ : Run _)

def finiteOutput (ε : Degree.Signs (width D)) := (chargedOutput D data lo hi J ε).val

def outputWork :=
  ((Project.branches (Columns.indices (width D))).map fun ε =>
    (chargedOutput D data lo hi J ε).cost).sum

def finiteFinish (setup : ℕ) :=
  let cols := Columns.indices (width D)
  let rows := (Project.branches cols).map fun ε => (ε,chargedOutput D data lo hi J ε)
  Cubic.finish cols (address (width D) (layers D)) y
    (fun i b => Degree.System.fetch t.2.1 (i,b)) ⟨rows.map (fun u => (u.1,u.2.val)),
      setup + (rows.map (fun u => u.2.cost)).sum⟩

variable (hr : ready D) (T : Family.Data (Col (width D)) (field D).K)
    (c : Edge.Label (width D) → (field D).Kˣ) (h : Col (width D) → ℕ)
    (f : ∀ ε, Shift (field D) T ε)

theorem finiteFinish_eq (setup : ℕ) (hJ : J ≤ radius (radix D) (width D))
    (he : Exact D data T c h f hr) :
    finiteFinish D y t data lo hi J setup = finish D y t data lo hi J (setup + outputWork D data lo hi J) := by
  have ho : finiteOutput D data lo hi J = output D data lo hi J := by
    funext ε
    apply congrArg List.ofFn
    funext i
    exact RAM.collect_eq (field D) (word D) (radix D) lo hi J _ (size_gt D)
      (truncation D) (top D) (nodes D) (RAM.eta_ne (field D) hr.2) (A D) data T c f
      (Nat.succ_pos _) hJ he ε i
  unfold finiteFinish finish
  rw [← ho]
  simp only [Degree.System.tabulate,List.map_map,Function.comp_def,finiteOutput,outputWork]

open Signed TraceCRT.BinaryPT
def execEval (account : Accounting D) : Eval D := fun C T lo hi J =>
  let t := prepare D C T
  let b := account C T lo hi J
  let z := finiteFinish D T.y t.val (tables D T t.val) lo hi J (t.cost+b.setup)
  (z.val,⟨z.cost,b.nodes⟩)

theorem execEval_valid (account : Accounting D) (hr : ready D) :
    Valid D (execEval D account) := by
  intro C hd hp hq u p T H lo hi J _ _ hJ
  let hz := seeds_ok D hr
  let U := Degree.family p hz
  have ht := Degree.positions p hz ((C.frame _).kernel (C.regular _ hd) (C.spans _) hp)
  have hx : T.x = U.x := funext H.x_eq
  have hy : T.y = U.y₀ := Degree.payload_y H hz
  let t := RAM.chart (field D) (truncation D) U.o U.F.a U.F.r U.F.s U.x U.z T.c
  have ht' : prepare D C T = t := by unfold prepare; rw [hx]; rfl
  have hΔ : U.F.curve.Δ ≠ 0 := hd
  have hh : ∀ i, T.h i ≤ 6*width D+2 := by rw [H.h_eq]; exact p.bound
  obtain ⟨f,hf⟩ := RAM.branch_correct (field D) (truncation D) (A D) (depth D)
    (radix D) (size_gt D) (word D) (width_pos D) T.h U T.c
    (fun m => (allLevel (A D) m).D) (fun _ => rfl) (d₀ := degree D) hr.2 hΔ
  dsimp only [execEval]
  rw [ht',hy,finiteFinish_eq D _ _ (tables D T t.val) lo hi J hr U T.c T.h f _ hJ hf]
  exact finish_eq D t.val (tables D T t.val) lo hi J hr U T.c T.h f _ ht hh hJ
    (RAM.chart_spec (field D) (truncation D) U T.c hΔ).2.1 hf

def execAlgorithm (account : Accounting D) := guarded D (execEval D account)

theorem execAlgorithm_correct (account : Accounting D) :
    Specification.correctPair D (execAlgorithm D account).1.1 (execAlgorithm D account).1.2 :=
  (guarded_correct D (execEval D account) (execEval_valid D account)).1

def execute : Answer := (execAlgorithm D (fun _ _ _ _ _ => ⟨0,[]⟩)).1

theorem execute_correct : Specification.correctPair D (execute D).1 (execute D).2 :=
  execAlgorithm_correct D (fun _ _ _ _ _ => ⟨0,[]⟩)

end ECSolve.FineDigits.Sphere
