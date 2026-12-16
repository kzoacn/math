import ECSolve.Family
import ECSolve.FamilyNewton

/-!
# Finite construction of the ordinate rows

A row is computed from the three coefficients of the destination, the
destination abscissa and two nodal seeds. The two initial ordinates are
rational expressions from the polarized theta scale. The quadratic lift
then uses the same linear paths on either branch.
-/

namespace ECSolve.Family

open Chart TraceRead ECSolve.Jet PowerSeries ECIdentity.NodalDet ECIdentity.Uniqueness

variable {ι K : Type*} [Field K]

def lineList (x y : K) : List K := [x,y-x]

theorem lineList_decode (x y : K) : Dense.decode (lineList x y) = lin x y := by
  rw [lineList,Dense.decode_cons,Dense.decode_singleton,lin]

theorem lineList_series (x y : K) :
    (Dense.decode (lineList x y) : K⟦X⟧) = line x y := by
  rw [lineList_decode,lin_series]

theorem lineList_cut (k : ℕ) (x y : K) :
    cut K k (Dense.decode (lineList x y) : K⟦X⟧) = cut K k (line x y) :=
  congrArg _ (lineList_series x y)

theorem lineList_rep (k : ℕ) (x y : K) :
    (Cell.load k (lineList x y)).Rep (line x y) :=
  (Cell.rep_load _ _).congr (lineList_cut k x y)

/-- Lift an ordinary column. The fixed charge covers the scalar formulas
with exponents at most sixteen and the construction of the input lists. -/
def ordinary (a r s x u z : K) (k : ℕ) (b : Bool) : Cell K k :=
  let A := Cell.load k (lineList (a₀ u) a)
  let R := Cell.load k (lineList (r₀ u) r)
  let S := Cell.load k (lineList (s₀ u) s)
  let t := Cell.load k (lineList (nodalX z - nodalX u) x)
  let l := (R.mul t).add A
  let n := (t.pow 3).add (S.mul (t.pow 2))
  let y := nodalOrd u (if b then z else z⁻¹)
  (Newton.solve l n y).charge 1024

theorem ordinary_rep {a r s x u z : K} {b : Bool} {Y : K⟦X⟧} (k : ℕ)
    (he : cubic (line (a₀ u) a) (line (r₀ u) r) (line (s₀ u) s)
      (line (nodalX z - nodalX u) x) Y = 0)
    (hy : constantCoeff Y = nodalOrd u (if b then z else z⁻¹))
    (hd : 2*constantCoeff Y + r₀ u * (nodalX z - nodalX u) + a₀ u ≠ 0) :
    (ordinary a r s x u z k b).Rep Y := by
  have ht := lineList_rep k (nodalX z - nodalX u) x
  have hl := ((lineList_rep k (r₀ u) r).mul ht).add (lineList_rep k (a₀ u) a)
  have hn := (ht.pow 3).add ((lineList_rep k (s₀ u) s).mul (ht.pow 2))
  refine (Newton.solve_rep hl hn (sub_eq_zero.mp he) hy ?_).charge _
  rw [← hy,map_add,map_mul,line_at_zero,line_at_zero,line_at_zero,← add_assoc]
  exact hd

theorem ordinary_bound (a r s x u z : K) (k : ℕ) (b : Bool) :
    (ordinary a r s x u z k b).Bound (25 + 24*(k.log2+1)) := by
  have ht := Cell.bound_load k (lineList (nodalX z - nodalX u) x)
  have hl := ((Cell.bound_load k (lineList (r₀ u) r)).mul ht).add
    (Cell.bound_load k (lineList (a₀ u) a))
  have hn := (ht.pow 3).add ((Cell.bound_load k (lineList (s₀ u) s)).mul (ht.pow 2))
  have hh : 1024 ≤ 2 * rate k := by
    unfold rate
    have h : 1 ≤ (k+1)^2 := Nat.one_le_pow _ _ (by omega)
    omega
  exact ((Newton.solve_bound hl hn (nodalOrd u (if b then z else z⁻¹))).charge hh).weaken
    (by omega)

section Runtime

variable [DecidableEq ι]

/-- An individual column lookup with the anchor handled separately. -/
def rows (o : ι) (a r s : K) (x z : ι → K) (k : ℕ) (i : ι) (b : Bool) :
    Run (List K) :=
  if i = o then ⟨[if b then 1 else 0],8⟩
  else ((ordinary a r s (x i) (z o) (z i) k b).charge 12).out

theorem rows_length (o : ι) (a r s : K) (x z : ι → K) (k : ℕ) (i : ι) (b : Bool) :
    (rows o a r s x z k i b).val.length ≤ k+1 := by
  unfold rows
  split
  · exact Nat.succ_le_succ (Nat.zero_le _)
  exact (ordinary _ _ _ _ _ _ _ _).small

theorem rows_cost (o : ι) (a r s : K) (x z : ι → K) (k : ℕ) (i : ι) (b : Bool) :
    (rows o a r s x z k i b).cost ≤ 25600 * (k+1)^2 * (k.log2+1) := by
  have hh : (rows o a r s x z k i b).cost ≤ (26 + 24*(k.log2+1)) * rate k := by
    have hr := rate_base k
    unfold rows
    split
    · change 8 ≤ _
      rw [add_mul]
      omega
    have hp := ordinary_bound a r s (x i) (z o) (z i) k b
    exact (hp.charge (m := 1) (by omega : 12 ≤ 1*rate k)).weaken (by omega)
  refine hh.trans ?_
  rw [show 25600 * (k+1)^2 * (k.log2+1) = (50 * (k.log2+1)) * rate k by unfold rate; ring]
  exact Nat.mul_le_mul_right _ (by omega)

end Runtime

namespace Data
variable [LinearOrder ι] [Fintype ι] (D : Data ι K)

theorem regular {i : ι} (hi : i ≠ D.o) (b : Bool) :
    2 * constantCoeff (D.Y i b) + r₀ (D.z D.o) * D.x₀ i + a₀ (D.z D.o) ≠ 0 := by
  have h := (D.path (fun _ => b)).start_regular (D.seed _) hi
  rw [D.ordinate _ hi,branch_anchor] at h
  change 2 * constantCoeff (D.Y i b) + r₀ (D.z D.o) *
    constantCoeff (line (D.x₀ i) (D.x i)) + a₀ (D.z D.o) ≠ 0 at h
  rwa [line_at_zero] at h

theorem rows_correct (k : ℕ) (i : ι) (b : Bool) :
    cut K k (Dense.decode (rows D.o D.F.a D.F.r D.F.s D.x D.z k i b).val : K⟦X⟧) =
      cut K k (D.Y i b) := by
  by_cases hi : i = D.o
  · cases b <;> simp [rows,hi,Y]
  rw [rows,if_neg hi]
  exact ordinary_rep k (D.Y_equation hi b) (D.Y_start hi b) (D.regular hi b)

end Data
end ECSolve.Family
