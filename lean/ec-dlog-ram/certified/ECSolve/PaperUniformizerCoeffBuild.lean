import ECSolve.PaperUniformizerCoeffForms

namespace ECSolve.FineDigits.Newton.Formula.Setup
open TraceRead ECIdentity Digits Signed ShortBox.Lifted.Grid
attribute [local instance] Pullback.colOrder
variable {B Y d a n g m : ℕ}

def argument (d : ℕ) (ha : 0 < a) (h : Col a → ℕ) (m u : ℕ) (i : Col a)
    (z : Word B a) : Run ℤ :=
  let f := form d ha h m u z
  ⟨f.val i,f.cost+8⟩

@[simp] theorem argument_val (d : ℕ) (ha : 0 < a) (h : Col a → ℕ) (m u : ℕ) (i : Col a)
    (z : Word B a) :
    (argument d ha h m u i z).val = forms B ha h m u z i := by simp [argument]

def cols (hb : 2 < B) (d : ℕ) (ha : 0 < a) (h : Col a → ℕ) (X : Fin a → Formula n)
    (m u : ℕ) := byOrder (Expand.colOrder a) fun i =>
  interpolate hb (argument d ha h m u i) X false

theorem cols_val (hb : 2 < B) (d : ℕ) (ha : 0 < a) (h : Col a → ℕ) (X : Fin a → Formula n)
    (m u : ℕ) :
    (cols hb d ha h X m u).val = fun i => affine hb (fun z => forms B ha h m u z i) X := by
  simp [cols]

def colCost (d a : ℕ) := tariff (3*a-1) (sampleCost a (formCost d a+8))

theorem cols_cost (hb : 2 < B) (d : ℕ) (ha : 0 < a) (h : Col a → ℕ) (X : Fin a → Formula n)
    (m u : ℕ) : (cols hb d ha h X m u).cost ≤ colCost d a :=
  byOrder_cost _ _ (fun _ => interpolate_cost _ _ _ _ fun z =>
    Nat.add_le_add_right (form_cost _ _ _ _ _ z) _)

def tagOrder (a : ℕ) : Fin (1+Expand.edgeTags a) ≃ Option (Edge.Tag a) :=
  (Expand.sumOrder finOneEquiv (Expand.tagOrder a)).trans
    ((Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit _).symm)

variable (hb : 2 < B) (w : Word Y d) (j : Edge.Step w) (ha : 0 < a) (h : Col a → ℕ)
  (q : Fin (Edge.quotientCount w j.val) → Choice g)
  (L : Layout (Slots (Edge.ordinaryCount w j.val) q) (Fin (Edge.quotientCount w j.val)) m)
  (A : ℕ) (s : Coset m (2*g))

/-- Per tree, charge the node traversal and a full linear search for
each use of the layout. Include the schedule scan and grid depth
for constant leaves computed from the parity coset. -/
def overheadPerNode (d g m : ℕ) := 128*(argCost d+1)*(g+1)*(m+1)*(d+1)

def assemble (d g m : ℕ) (u : Formula n) : Run (Formula n) :=
  ⟨u,overheadPerNode d g m * (u.work+1)⟩

def build :=
  let X := digitLabels a m (2*g)
  let o := tab (fun i => cols hb d ha h X (Expand.ordinaryArg w j i).1 (Expand.ordinaryArg w j i).2)
  let r := tab (fun i => cols hb d ha h X (Y^(Expand.quotientArg w j i).2) 0)
  let z := tab (fun i => interpolate hb (ext w j ha h (Expand.labelOrder a i)) X true)
  let e := gridLabels a m (2*g)
  let f := all (Expand.colOrder a) (Expand.mult w j) o.val r.val z.val
    (gridOrd q L A e (offset s)) (gridPiece q L A e (offset s))
  let t := byOrder (tagOrder a) (fun i => assemble d g m (f i))
  (⟨t.val,o.cost+r.cost+z.cost+t.cost⟩ : Run _)

theorem build_val :
    (build hb w j ha h q L A s).val = gridVector w j (forms B ha h) q L A hb s := by
  simp only [build,byOrder_val,tab_val,cols_val,interpolate_val,ext_val,ite_true]
  rfl

def treeCost (d g m u : ℕ) := overheadPerNode d g m * (12*u+1)
def inputCost (d a : ℕ) :=
  tariff (4*d) (colCost d a)+tariff d (colCost d a)+
    tariff (3*a+(3*a)^2) (sampleCost a (extCost d a))
def buildCost (d a g m u : ℕ) :=
  inputCost d a + tariff (1+Expand.edgeTags a) (treeCost d g m u)

theorem tariff_mono {n m a b : ℕ} (hn : n ≤ m) (ha : a ≤ b) : tariff n a ≤ tariff m b := by
  unfold tariff
  gcongr

theorem build_cost {u : ℕ} (hu : ∀ i, (gridVector w j (forms B ha h) q L A hb s i).weight ≤ u) :
    (build hb w j ha h q L A s).cost ≤ buildCost d a g m u := by
  unfold build buildCost inputCost
  dsimp only
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_
  · refine (tab_cost _ fun _ => cols_cost ..).trans (tariff_mono ?_ le_rfl)
    exact (Edge.counts j.isLt).1.trans (Nat.sub_le ..)
  · exact (tab_cost _ fun _ => cols_cost ..).trans (tariff_mono (Edge.counts j.isLt).2.1 le_rfl)
  · exact (tab_cost _ fun _ => interpolate_cost _ _ _ _ (ext_cost w j ha h _)).trans
      (tariff_mono (Pullback.labels_card _) le_rfl)
  · apply byOrder_cost
    intro i
    simp only [tab_val,cols_val,interpolate_val,ext_val,ite_true]
    refine Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _)
    exact ((gridVector w j (forms B ha h) q L A hb s i).work_bound).trans
      (Nat.mul_le_mul_left _ (hu i))

end ECSolve.FineDigits.Newton.Formula.Setup
