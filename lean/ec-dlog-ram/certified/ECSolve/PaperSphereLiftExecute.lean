import ECSolve.PaperSphereLiftMetadata
import ECSolve.PaperSphereExecute

namespace ECSolve.FineDigits.Sphere
open Primary ECIdentity Digits ShortBox.Teich PaperRate PaperRate.LiftedSearch
open Signed TraceRead TraceCRT.BinaryPT
attribute [local instance] Pullback.colOrder
variable (D : CurveInput)

abbrev Levels := (m : ℕ) → ShortBox.Lifted.Level (A D) m

open Newton.Formula
/-- Compile the branch before building the CRT loop. In particular the
function passed to part closes over an already materialized table. -/
@[noinline] def packedPart (l : Levels D) (T : Payload D) (t : Rows D)
    (lo hi J : ℕ) (ε : Degree.Signs (width D)) (j : Edge.Step (word D))
    (r : Fin (Edge.quotientCount (word D) j.val) → Choice (depth D)) :=
  let z := RAM.branchTable (field D) (truncation D) (A D) (degree D) (depth D)
    (size_gt D) (word D) (forms (radix D) (width_pos D) T.h) t (fun m => (l m).D) ε j r
  RAM.part (field D) (word D) j r (Setup.layout (Edge.ordinaryCount (word D) j.val) r)
    (l _) (radix D) lo hi J (truncation D) (top D) (nodes D)
    (RAM.bases (field D) (degree D) (word D) j r (a := width D) z.val)

def packedOutput (l : Levels D) (T : Payload D) (t : Rows D)
    (lo hi J : ℕ) (ε : Degree.Signs (width D)) :=
  let z := RAM.gatherRows (a := width D) (field D) (radix D) (truncation D)
    (Equiv.refl (Edge.Step (word D))) fun j =>
      RAM.gatherRows (a := width D) (field D) (radix D) (truncation D)
        (RAM.choices (Edge.quotientCount (word D) j.val) (depth D))
        (packedPart D l T t lo hi J ε j)
  (⟨List.ofFn fun i : Fin (truncation D+1) => z.val[i.val],
    z.cost + 4*(truncation D+1)+8⟩ : Run _)

def packedFinish (l : Levels D) (T : Payload D) (t : Rows D) (lo hi J setup : ℕ) :=
  let cols := Columns.indices (width D)
  let rows := (Project.branches cols).map fun ε => (ε,packedOutput D l T t lo hi J ε)
  Cubic.finish cols (address (width D) (layers D)) T.y
    (fun i b => Degree.System.fetch t.2.1 (i,b)) ⟨rows.map (fun u => (u.1,u.2.val)),
      setup + (rows.map (fun u => u.2.cost)).sum⟩

theorem packedFinish_eq (l : Levels D) (hl : l = allLevel (A D))
    (T : Payload D) (t : Rows D) (lo hi J setup : ℕ) :
    packedFinish D l T t lo hi J setup =
      finiteFinish D T.y t (tables D T t) lo hi J setup := by
  subst l
  rfl

/-- Share one table of all level weights and denominators between
input preparation and every scalar sample in a sphere evaluation.
The table cost is included in metadataCharge. -/
def packedEval (account : Accounting D) : Eval D := fun C T lo hi J =>
  let l := RAM.levelTable (A D) (7*(input D).d)
  let t := prepare D C T
  let b := account C T lo hi J
  let z := packedFinish D l.val T t.val lo hi J (t.cost+b.setup)
  (z.val,⟨z.cost,b.nodes⟩)

theorem packedEval_eq (account : Accounting D) :
    packedEval D account = execEval D account := by
  funext C T lo hi J
  simp only [packedEval,execEval,packedFinish_eq D _ (RAM.levelTable_eq _ _)]

def packedAlgorithm (account : Accounting D) := guarded D (packedEval D account)

theorem packedAlgorithm_eq (account : Accounting D) :
    packedAlgorithm D account = execAlgorithm D account := by
  rw [packedAlgorithm,packedEval_eq,execAlgorithm]

def packedExecute : Answer := (packedAlgorithm D (fun _ _ _ _ _ => ⟨0,[]⟩)).1

theorem packedExecute_eq : packedExecute D = execute D := by
  rw [packedExecute,packedAlgorithm_eq,execute]

theorem packedExecute_correct :
    Specification.correctPair D (packedExecute D).1 (packedExecute D).2 := by
  rw [packedExecute_eq]
  exact execute_correct D

end ECSolve.FineDigits.Sphere
