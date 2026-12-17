import ECSolve.GaussState

/-!
# Integer ellipsoid enumeration

Leading and replaced minors are evaluated by rational elimination.
Integer square roots give inclusive endpoints, including boundary
ties. The procedure enumerates one suffix layer at a time and sums
the sizes of the generated intervals on the same traversal.
-/

namespace ECSolve.Gauss
open BinaryEC BinaryEC.Enumeration BinaryEC.ThetaPoisson Matrix
open DLog.FastMatrix (integerDet integerDet_eq)

namespace Search

variable {r k : ℕ}

def interval (a b : ℤ) : Finset ℤ :=
  (Finset.range (b+1-a).toNat).map
    ⟨fun n : ℕ => a + (n:ℤ), fun _ _ h => Int.ofNat_inj.mp (add_left_cancel h)⟩

theorem interval_eq (a b : ℤ) : interval a b = Finset.Icc a b := by
  ext z
  rw [interval,Finset.mem_map,Finset.mem_Icc]
  constructor
  · rintro ⟨n,hn,h⟩
    rw [Finset.mem_range] at hn
    change a + (n:ℤ) = z at h
    omega
  · intro h
    exact ⟨(z-a).toNat,Finset.mem_range.mpr (by omega),
      show a + ((z-a).toNat:ℤ) = z by omega⟩

def cleared (t D : ℤ) (N Q : ℕ) : Finset ℤ :=
  let w : ℤ := Nat.sqrt ((D.natAbs^2*N)/Q)
  interval (-((w-t)/D)) ((w+t)/D)

theorem cleared_eq (t D : ℤ) (N Q : ℕ) : cleared t D N Q = clearedInterval t D N Q := by
  rw [cleared,clearedInterval,interval_eq]

def lead (I : IntData r) (j : ℕ) : ℤ :=
  integerDet (minorRows I.U j Fin.val)

def replace (I : IntData r) (i j : ℕ) : ℤ :=
  integerDet (minorRows I.U (j+1) (replaceLast i j))

def scale (I : IntData r) : ℤ :=
  I.D * ∏ j ∈ Finset.range (r+1), lead I j

@[simp] theorem lead_eq (I : IntData r) (j : ℕ) : lead I j = leadingDet I.U j := by
  rw [lead,integerDet_eq,leadingDet]

@[simp] theorem replace_eq (I : IntData r) (i j : ℕ) :
    replace I i j = replacedDet I.U i j := by
  rw [replace,integerDet_eq,replacedDet]

@[simp] theorem scale_eq (I : IntData r) : scale I = I.T := by
  simp only [scale,lead_eq,IntData.T,commonDen]

/-- The common scale is computed once. -/
def branches (I : IntData r) (T : ℤ) (x : Point k) : Finset ℤ :=
  let mu (i j : ℕ) := IntData.scaledInt T (replace I i j) (lead I (j+1))
  let diag (j : ℕ) := IntData.scaledInt T (lead I (j+1)) (I.D*lead I j)
  let recip (j : ℕ) := IntData.scaledInt T (I.D*lead I j) (lead I (j+1))
  let centre (i : ℕ) := IntData.scaledInt T (I.C i) I.D
  let shift {s : ℕ} (j : Fin s) (w : Point s) := centre (r-s+j.val)*T -
    ∑ i : Fin s with j < i, (w i*T - centre (r-s+i.val)) * mu (r-s+i.val) (r-s+j.val)
  let dist := ∑ j : Fin k, diag (r-k+j.val)*(x j*T^2-shift j x)^2
  let width := (IntData.scaledInt T I.S I.D*T^4-dist)*recip (r-(k+1))
  cleared (shift 0 (child 0 x)) (T^2) width.toNat (T.natAbs^6)

theorem branches_eq (I : IntData r) (x : Point k) :
    branches I I.T x = I.branch x := by
  simp only [branches,replace_eq,lead_eq,cleared_eq]
  rfl

def attach (I : IntData r) (T : ℤ) (x : Point k) := (x,branches I T x)

theorem attach_inj (I : IntData r) (T : ℤ) :
    Function.Injective (attach (k:=k) I T) := fun _ _ h => congrArg Prod.fst h

def layers (I : IntData r) (T : ℤ) : (k : ℕ) → Finset (Point k) × ℕ
  | 0 => (if 0 ≤ I.S then {0} else ∅,1)
  | k+1 =>
    let prev := layers I T k
    let blocks := prev.1.image (attach I T)
    (blocks.biUnion fun u => u.2.image (fun z => child z u.1),
      prev.2 + ∑ u ∈ blocks, u.2.card)

theorem layers_spec (I : IntData r) (k : ℕ) :
    (layers I I.T k).1 = I.search k ∧
    (layers I I.T k).2 = 1 + ∑ i ∈ Finset.range k,
      ∑ x ∈ I.search i, (I.branch x).card := by
  induction k with
  | zero => simp [layers,IntData.search]
  | succ k ih =>
    rw [layers]
    dsimp only
    rw [ih.1,ih.2,Finset.sum_range_succ,← add_assoc,Finset.sum_image (attach_inj _ _).injOn]
    constructor
    · rw [IntData.search]
      ext y
      simp [attach,branches_eq]
    · simp only [attach,branches_eq]

def enumerate (I : IntData r) : Finset (Point r) × ℕ := layers I (scale I) r

theorem enumerate_eq (I : IntData r) : enumerate I = (I.search r,I.visits) := by
  rw [enumerate,scale_eq]
  apply Prod.ext
  · exact (layers_spec I r).1
  · change _ = I.visits
    rw [(layers_spec I r).2,IntData.visits]
    exact congrArg (1+·)
      (Fin.sum_univ_eq_sum_range (fun i => ∑ x ∈ I.search i, (I.branch x).card) r).symm

end Search

variable {d : ℕ}

def searchData (T : Table d) (p : QPoint d) (P : ℕ) : IntData (Fintype.card (Ax d)) :=
  IntData.fromRationals (reorder (Table.imag T)) (p.a ∘ order d) (70^2*(P:ℚ))

def search (T : Table d) (p : QPoint d) (P : ℕ) : Finset (Ax d → ℤ) × ℕ :=
  let result := Search.enumerate (searchData T p P)
  (result.1.map (indexEquiv (order d)).toEmbedding,result.2)

theorem search_eq (T : Table d) (p : QPoint d) (P : ℕ) :
    let data := searchData T p P
    search T p P =
      ((data.search (Fintype.card (Ax d))).map (indexEquiv (order d)).toEmbedding,
        data.visits) := by
  rw [search,Search.enumerate_eq]

end ECSolve.Gauss
