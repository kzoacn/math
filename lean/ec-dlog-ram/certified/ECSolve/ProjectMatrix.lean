import ECSolve.ProjectProducts

/-!
# Executable recovery matrix entries

The parameter power in a column simply changes the coefficient index.
The numerator columns use a constant multiplier of minus one. A column
exceeding the weight budget is identically zero, including at the
normalizing row.
-/

namespace ECSolve.Project
open PowerSeries TraceRead Degree.System
open ECIdentity.Uniqueness (cut)

variable {ι K : Type*} [Field K] [DecidableEq ι] {k : ℕ} {s : List ι}

def destination (s : List ι) (y : ι → Run K) (a : Term ι k) : Run K :=
  if fits a then
    let z := scalarProd y (select s a.2)
    ⟨z.val,z.cost+selectionCost s a.2⟩
  else ⟨0,selectionCost s a.2⟩

theorem destination_eq (hs : Layout s) (y : ι → Run K) (a : Term ι k) :
    (destination s y a).val = term 1 (fun i => (y i).val) a := by
  by_cases h : fits a <;> simp [destination,term,h,scalarProd_val,hs.select_prod]

def extract (s : List ι) (v : ι → Run (List K)) (g : Run (List K))
    (n : Fin (2*k+1)) (a : Term ι k) : Run K :=
  if fits a ∧ a.1.val ≤ n.val then
    let p := seriesProd (2*k) v (select s a.2)
    let t := Jet.mul (2*k) p.val g.val
    let r := Dense.read t.val (n.val-a.1.val)
    ⟨r.val,p.cost+g.cost+t.cost+r.cost+selectionCost s a.2⟩
  else ⟨0,g.cost+selectionCost s a.2⟩

theorem extract_eq (hs : Layout s) {v : ι → Run (List K)} {V : ι → K⟦X⟧}
    {g : Run (List K)} {G : K⟦X⟧}
    (hv : ∀ i, cut K (2*k) (Dense.decode (v i).val : K⟦X⟧) = cut K (2*k) (V i))
    (hg : cut K (2*k) (Dense.decode g.val : K⟦X⟧) = cut K (2*k) G)
    (n : Fin (2*k+1)) (a : Term ι k) :
    (extract s v g n a).val = coeff n.val (term X V a * G) := by
  by_cases h : fits a
  · rw [term,if_pos h,mul_assoc,coeff_X_pow_mul']
    by_cases hn : a.1.val ≤ n.val
    · rw [extract,if_pos ⟨h,hn⟩,if_pos hn]
      have hp := seriesProd_cut hv (select s a.2)
      rw [hs.select_prod] at hp
      have ht := Jet.mul_cut hp hg
      have hc := (ECIdentity.TateAddition.cut_eq_iff _ _ _).mp ht (n.val-a.1.val)
        (lt_of_le_of_lt (Nat.sub_le _ _) n.isLt)
      simpa only [Dense.read_val,Polynomial.coeff_coe] using hc
    · simp [extract,hn]
  · simp [extract,term,h]

/-- The callback costs include obtaining a cell from the supplied tables. -/
def entryWith (s : List ι) (y : ι → Run K) (U : ι → Bool → Run (List K))
    (u : (ι → Bool) → Run (List K)) : Row ι k → Col ι k → Run K
  | .inl _, (b,a) => if b then destination s y a else ⟨0,4⟩
  | .inr (ε,n), (b,a) =>
    extract s (fun i => U i (ε i)) (if b then u ε else ⟨[-1],3⟩) n a

theorem entryWith_eq (hs : Layout s) (y : ι → Run K)
    {U : ι → Bool → Run (List K)} {u : (ι → Bool) → Run (List K)}
    {Y : ι → Bool → K⟦X⟧} {f : (ι → Bool) → K⟦X⟧}
    (hU : ∀ i b, cut K (2*k) (Dense.decode (U i b).val : K⟦X⟧) = cut K (2*k) (Y i b))
    (hu : ∀ ε, cut K (2*k) (Dense.decode (u ε).val : K⟦X⟧) = cut K (2*k) (f ε))
    (i : Row ι k) (j : Col ι k) :
    (entryWith s y U u i j).val = matrix (fun a => (y a).val) Y f i j := by
  obtain ⟨b,a⟩ := j
  rcases i with _|⟨ε,n⟩
  · cases b
    · rfl
    · exact destination_eq hs y a
  · rw [entryWith,matrix]
    refine extract_eq hs (fun i => hU i (ε i)) ?_ n a
    cases b
    · simp
    · exact hu ε

/-- A version for already indexed cells. Each table lookup costs one. -/
def entry (s : List ι) (y₀ : ι → K) (U : ι → Bool → List K) (u : (ι → Bool) → List K)
    (i : Row ι k) (j : Col ι k) : Run K :=
  entryWith s (fun a => ⟨y₀ a,1⟩) (fun a b => ⟨U a b,1⟩) (fun ε => ⟨u ε,1⟩) i j

theorem entry_eq (hs : Layout s) (y₀ : ι → K)
    {U : ι → Bool → List K} {u : (ι → Bool) → List K}
    {Y : ι → Bool → K⟦X⟧} {f : (ι → Bool) → K⟦X⟧}
    (hU : ∀ i b, cut K (2*k) (Dense.decode (U i b) : K⟦X⟧) = cut K (2*k) (Y i b))
    (hu : ∀ ε, cut K (2*k) (Dense.decode (u ε) : K⟦X⟧) = cut K (2*k) (f ε))
    (i : Row ι k) (j : Col ι k) :
    (entry s y₀ U u i j).val = matrix y₀ Y f i j :=
  entryWith_eq hs (fun a => ⟨y₀ a,1⟩)
    (U := fun a b => ⟨U a b,1⟩) (u := fun ε => ⟨u ε,1⟩) hU hu i j

end ECSolve.Project
