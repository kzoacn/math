import ECSolve.PaperGramBuildBound

/-! A finite reference implementation of nearest-point geometry.
The table solver also accepts a faster implementation with the same
two geometric specifications. -/
namespace ECSolve.Gaussian.Gram.RatForm
open BinaryEC.Duplication Finset
variable {r : ℕ}
local notation "Pt" => BinaryEC.Duplication.Lattice r

theorem separated (A : M r) (ht : PositiveImag (period A)) :
    Separated (scale (2^bound A) (period A)) := by
  intro x hx
  have hh := (identity_sep r) x hx
  rw [identity_sq] at hh
  simpa [Geometry.level] using hh.trans (bound_spec A ht (embed x) |>.trans_eq
    (Geometry.level_sq (⟨A,0,0,0,0⟩ : Input r) (bound A) (embed x)).symm)

def grid (N : ℕ) : (r : ℕ) → List (BinaryEC.Duplication.Lattice r)
  | 0 => [0]
  | r+1 => (grid N r).flatMap fun y =>
      (List.range (2*N+1)).map fun i : ℕ => Fin.cons ((i:ℤ)-N) y

theorem grid_mem {N : ℕ} (x : Pt) (h : ∀ i, -(N:ℤ) ≤ x i ∧ x i ≤ N) :
    x ∈ grid N r := by
  induction r with
  | zero => exact List.mem_singleton.mpr (Subsingleton.elim _ _)
  | succ r ih =>
    rw [grid,List.mem_flatMap]
    refine ⟨Fin.tail x,ih _ (fun i => h i.succ),List.mem_map.mpr ?_⟩
    have hx := h 0
    refine ⟨(x 0 + N).toNat,List.mem_range.mpr (show (x 0 + N).toNat < 2*N+1 by omega),?_⟩
    rw [show ((x 0 + N).toNat:ℤ)-N = x 0 by omega,Fin.cons_self_tail]

def floorPoint (a : V r) : Pt := fun i => ⌊a i⌋

def width (Y : Input r) := ⌈(2:ℚ)^bound Y.form * Y.energy (floorPoint Y.a)⌉₊ + 2

def candidates (Y : Input r) :=
  (grid (width Y) r).map (fun z => z + floorPoint Y.a)

theorem candidates_mem (Y : Input r) (ht : PositiveImag (period Y.form))
    (x : Pt) (hx : Y.energy x ≤ Y.energy (floorPoint Y.a)) :
    x ∈ candidates Y := by
  refine List.mem_map.mpr ⟨x - floorPoint Y.a,grid_mem _ ?_,sub_add_cancel _ _⟩
  intro i
  let u := (2:ℚ)^bound Y.form * Y.energy (floorPoint Y.a)
  have hl : ((x i:ℚ) - Y.a i)^2 ≤ u := by
    apply (Rat.cast_le (K := ℝ)).mp
    unfold u
    push_cast
    have hh := bound_spec Y.form ht (embed x - vec Y.a)
    change _ ≤ 2^bound Y.form * radius (period Y.form) (vec Y.a) x at hh
    rw [← Y.energy_eq] at hh
    exact (single_le_sum (f := fun j => (embed x j - vec Y.a j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans (hh.trans
        (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hx) (by positivity)))
  have hu := Nat.le_ceil u
  have he : (⌈u⌉₊:ℚ) + 2 = width Y := by simp [width,u]
  have hf : (floorPoint Y.a i:ℚ) ≤ Y.a i := Int.floor_le _
  have hg : Y.a i < (floorPoint Y.a i:ℚ)+1 := Int.lt_floor_add_one _
  simp only [Pi.sub_apply]
  constructor
  · have : -(width Y:ℚ) ≤ (x i:ℚ) - floorPoint Y.a i := by
      nlinarith [sq_nonneg ((x i:ℚ)-Y.a i + 1)]
    exact_mod_cast this
  · have : (x i:ℚ) - floorPoint Y.a i ≤ width Y := by
      nlinarith [sq_nonneg ((x i:ℚ)-Y.a i - 1)]
    exact_mod_cast this

def findPoint (Y : Input r) := ((candidates Y).argmin Y.energy).getD 0

theorem findPoint_spec (Y : Input r) (ht : PositiveImag (period Y.form)) :
    Nearest (period Y.form) (vec Y.a) (findPoint Y) := by
  have h0 := candidates_mem Y ht (floorPoint Y.a) le_rfl
  have hm : findPoint Y ∈ (candidates Y).argmin Y.energy := by
    unfold findPoint
    cases he : (candidates Y).argmin Y.energy with
    | none =>
      rw [List.argmin_eq_none.mp he] at h0
      contradiction
    | some p => rfl
  intro x
  change radius (period Y.form) (vec Y.a) (findPoint Y) ≤ radius (period Y.form) (vec Y.a) x
  rw [← Y.energy_eq,← Y.energy_eq,Rat.cast_le]
  by_cases hx : Y.energy x ≤ Y.energy (floorPoint Y.a)
  · exact List.le_of_mem_argmin (candidates_mem Y ht x hx) hm
  · exact (List.le_of_mem_argmin h0 hm).trans (le_of_not_ge hx)

/-- Faster CVP implementations may replace the reference search without
changing any linear or quadratic accuracy proof. -/
abbrev CVP (r : ℕ) := M r → V r → BinaryEC.Duplication.Lattice r

def CorrectCVP (cvp : CVP r) :=
  ∀ A, PositiveImag (period A) → ∀ a, Nearest (period A) (vec a) (cvp A a)

def reference : CVP r := fun A a => findPoint ⟨A,a,0,0,0⟩

theorem reference_correct : CorrectCVP (reference (r := r)) :=
  fun A ht a => findPoint_spec ⟨A,a,0,0,0⟩ ht

def tables (cvp : CVP r) : Factory r := fun Y s =>
  (⟨bound Y.form,cvp Y.form⟩ : Geometry r).kit Y s

theorem tables_correct {cvp : CVP r} (hc : CorrectCVP cvp)
    (Y : Input r) (s : ℕ) (ht : PositiveImag (period Y.form)) :
    (tables cvp Y s).Correct Y s :=
  Geometry.kit_correct ⟨bound Y.form,cvp Y.form⟩ Y ⟨ht,separated Y.form ht,hc Y.form ht⟩ s

def evaluateWith (cvp : CVP (r+r)) (X : Data r) (m : ℕ) :=
  let h := bound X.A
  X.solve (builder (tables cvp) (h*r)) h m

theorem evaluateWith_error {cvp : CVP (r+r)} (hc : CorrectCVP cvp)
    (X : Data r) (m : ℕ) (ht : PositiveImag X.view.τ)
    (hs : ∀ i j, X.C i j = X.C j i) :
    ‖toC (evaluateWith cvp X m) - X.view.value‖ ≤ 1/(2:ℝ)^m :=
  solve_error (tables cvp) X (bound X.A) m hs (bound_spec X.A ht) (tables_correct hc)

def evaluate (X : Data r) (m : ℕ) := evaluateWith reference X m

theorem evaluate_error (X : Data r) (m : ℕ) (ht : PositiveImag X.view.τ)
    (hs : ∀ i j, X.C i j = X.C j i) :
    ‖toC (evaluate X m) - X.view.value‖ ≤ 1/(2:ℝ)^m :=
  evaluateWith_error reference_correct X m ht hs

#guard findPoint (⟨fun _ _ => 1,fun _ => 7/4,0,0,0⟩ : Input 1) 0 == 2
#guard findPoint (⟨fun _ _ => 1,fun _ => -7/4,0,0,0⟩ : Input 1) 0 == -2

end ECSolve.Gaussian.Gram.RatForm
