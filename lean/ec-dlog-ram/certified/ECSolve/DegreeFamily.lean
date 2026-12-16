import ECSolve.DegreeMap
import ECSolve.Family
import ECSolve.Quotient
import ECSolve.ColumnsPrefix
import ECSolve.Project

/-!
# The product ring for digit prefixes

The marked columns of a plan supply the destination, while the family
provides all Boolean branches. Every branch uses the same external units.
We identify each projected regular quotient with the series quotient
before applying the finite-order projection theorem.
-/

noncomputable section
namespace ECSolve.Degree

open PowerSeries ECIdentity ECIdentity.Digits ECIdentity.TateAddition ECSolve.Height

attribute [local instance] Pullback.colOrder

variable {A G K : Type*} [AddCommGroup A] [AddCommGroup G] [Field K]
    {B d L k : ℕ} {F : Frame A K} {π : A →+ G} {a : A} {hd : 0 < d}
    {w : Word B d} {v : Pullback.Forms B d} {h : Col d → ℕ}
    {z : Col d → K}

/-- The plan has already fixed each destination abscissa and ordinate. -/
def family (p : Columns.Plan F π a hd w) (hz : Chart.Seeds z (first hd)) :
    Family.Data (Col d) K where
  o := first hd
  F := p.net
  x i := F.x (p.t i)
  y i := F.y (p.t i)
  z := z
  anchor := p.e_eq.trans (Columns.axis_col _)
  x0 := by rw [p.anchor, Columns.anchor_x]
  mark := by
    intro i hi
    rw [← Columns.axis_col]
    exact p.mark hi
  seeds := hz

theorem family_data (p : Columns.Plan F π a hd w) (hz : Chart.Seeds z (first hd)) :
    values (family p hz).F p.data.c = p.data := rfl

abbrev Signs (d : ℕ) := Col d → Bool
abbrev Product (d : ℕ) (K : Type*) [Field K] := Project.Ring (Col d) K

def dest : Product d K →+* K := RingHom.fst _ _

def branch (ε : Signs d) : Product d K →+* PowerSeries K :=
  (Pi.evalRingHom (fun _ : Signs d => PowerSeries K) ε).comp (RingHom.snd _ _)

variable (T : Family.Data (Col d) K) (c : Edge.Label d → Kˣ)

def data : Edge.Values (Product d K) d :=
  values T.frame (unitMap T.vars.C ∘ c)

def pathData (ε : Signs d) :=
  Expand.pathValues (T.path ε) (T.seed ε) (Expand.liftUnits c)

theorem dest_maps : Maps dest (data T c) (values T.F c) := by
  refine Maps.of_frame (F := T.frame) (G := T.F) rfl rfl rfl rfl
    (T.frame_e.trans T.anchor.symm) rfl (fun _ _ _ => rfl) ?_
  intro i
  exact Units.ext rfl

theorem branch_maps (ε : Signs d) : Maps (branch ε) (data T c) (pathData T c ε) := by
  refine Maps.of_frame (F := T.frame) (G := (T.path ε).frame (T.seed ε))
    rfl rfl rfl rfl rfl rfl ?_ ?_
  · intro b hb q
    exact Quotient.path_regular (T.path ε) (T.seed ε) (Expand.liftUnits c ∘ Edge.label d) hb q
  · intro i
    exact Units.ext rfl

def clearedPrefix (D : Product d K) (w : Word B d) (v : Pullback.Forms B d) (u : Word B d) :=
  D^exponent B d * Edge.prefixList (data T c) w v 0 u

theorem dest_prefix (D : Product d K) (hB : Odd B) (u : Word B d) :
    (clearedPrefix T c D w v u).1 =
      D.1^exponent B d * Edge.prefixList (values T.F c) w v 0 u := by
  change dest (D^exponent B d * Edge.prefixList (data T c) w v 0 u) = _
  rw [map_mul, map_pow, (dest_maps T c).prefixList hB]
  rfl

theorem branch_prefix (D : Product d K) (hB : Odd B) (u : Word B d) (ε : Signs d) :
    (clearedPrefix T c D w v u).2 ε =
      (D.2 ε)^exponent B d * Edge.prefixList (pathData T c ε) w v 0 u := by
  change branch ε (D^exponent B d * Edge.prefixList (data T c) w v 0 u) = _
  rw [map_mul, map_pow, (branch_maps T c ε).prefixList hB]
  rfl

/-- A single degree budget for the denominator and the required entries. -/
structure Control (T : Family.Data (Col d) K) (B L : ℕ) (D : Product d K) : Prop where
  denominator : Poly T.vars L D
  net : ∀ q : Col d → ℤ, (∀ i, (q i).natAbs ≤ radius B d + 1) →
    Poly T.vars L (D * T.frame.W q)

def order (B d L : ℕ) := (L+1)*exponent B d

namespace Control
variable {T} {D : Product d K} (ctl : Control T B L D)
include ctl

theorem poly (hB : Odd B) (hv : Edge.RepresentsAll hd h w v) (u : Word B d) :
    Poly T.vars (order B d L) (clearedPrefix T c D w v u) := by
  refine values_prefixList (F := T.frame) c hB hv ctl.denominator T.poly_a T.poly_r T.poly_s
    ?_ ctl.net 0 u
  rw [T.frame_e]
  exact @axis_bound (Col d) (Pullback.colOrder d).toDecidableEq T.o

theorem project (hB : Odd B) (hv : Edge.RepresentsAll hd h w v) (u : Word B d) :
    ∃ P : Polynomial K, P.natDegree ≤ order B d L ∧
      (∑ ε, Project.weight T.y₀ T.Y ε *
        ((D.2 ε)^exponent B d * Edge.prefixList (pathData T c ε) w v 0 u)) = (P : PowerSeries K) ∧
      P.eval 1 = D.1^exponent B d * Edge.prefixList (values T.F c) w v 0 u := by
  have ht := T.valid.project (ctl.poly c hB hv u)
  simpa only [dest_prefix T c D hB, branch_prefix T c D hB] using ht

end Control
end ECSolve.Degree
