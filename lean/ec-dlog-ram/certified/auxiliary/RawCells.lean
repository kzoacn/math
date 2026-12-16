import FullSearch
import RawMoment

/-!
# The arithmetic specification of an entire family of retained sites

Fix the reductions for all choices of widths. A raw cell is given by
the closed ellipsoid test (including equality) and modular arithmetic,
without a certificate of its accuracy or of its number of visits.
The sites and all the site values on those sites are unique. The
assembled cells are accurate at *every* phase offset.
-/

noncomputable section
namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Smoothing
open scoped BigOperators Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix (Axis ι) (Axis ι) ℤ} {m n p P B : ℕ}
    {a : Axis ι → ℤ} {b : Axis ι → ℕ} {c : Plan (depth P b)}
    {l : Axis ι → ℝ} {R : FinalBasis A m b c}
    {v : ↥(rectangles P c)} {r : Run R}

structure RawCell (r : Run R) (a : Axis ι → ℤ) (l : Axis ι → ℝ)
    (v : ↥(rectangles P c)) where
  sites : Finset (Axis ι → ℤ)
  z : (Axis ι → ℤ) → ℂ
  cover : let Δ := spacing P (Fintype.card (Axis ι))
          ∀ y, y ∈ sites ↔ ell R.T (r.states a l Δ v.1 0) y ≤ 70^2*(P:ℝ)
  modular : let Δ := spacing P (Fintype.card (Axis ι))
            ∀ y ∈ sites, RawCertificate (siteExponent R.T (r.states a l Δ v.1)
               (fineAxis Δ c v.1 true) (fineAxis Δ c v.1 false) y) P (z y)

namespace RawCell

theorem available (r : Run R) (a : Axis ι → ℤ) (hs : Aᵀ=A)
    (hb : ∀ i, 0 < b i) (hl : ∀ i, QReal (l i))
    (h : Budget n p (Fintype.card (Axis ι)) B m P) (v : ↥(rectangles P c)) :
    Nonempty (RawCell r a l v) := by
  obtain ⟨s,hs⟩ := r.full_cell a hs hb hl h v.2
  exact ⟨⟨s.sites,s.z,hs.mem_iff,fun y hy => (s.modular y hy).raw⟩⟩

theorem sites_eq (s t : RawCell r a l v) : s.sites = t.sites :=
  Finset.ext fun y => (s.cover y).trans (t.cover y).symm

theorem unique (s t : RawCell r a l v) (hs : Aᵀ=A)
    (hb : ∀ i, 0 < b i) (hl : ∀ i, QReal (l i))
    (h : Budget n p (Fintype.card (Axis ι)) B m P)
    {y} (hy : y ∈ s.sites) : s.z y = t.z y := by
  have hr := r.region a hs hb hl h v.2
  have hf := (hr.form y).raw_existsUnique (hr.retained ((s.cover _).mp hy))
  exact hf.unique (s.modular y hy) (t.modular y (s.sites_eq t ▸ hy))

def checked (s : RawCell r a l v) (hs : Aᵀ=A)
    (hb : ∀ i, 0 < b i) (hl : ∀ i, QReal (l i))
    (h : Budget n p (Fintype.card (Axis ι)) B m P) :
    Cell r n p P B a l v.1 := by
  have hr := r.region a hs hb hl h v.2
  refine ⟨s.sites,s.z,?_,fun y => (s.cover y).mp,?_⟩
  · obtain ⟨K,hK,hmem,_⟩ := hr.enumerate_full R.reduced h
    have he : K = s.sites := Finset.ext fun y => (hmem y).trans (s.cover y).symm
    subst K
    exact hK
  · exact fun y hy => (s.modular y hy).certify (hr.form y) (hr.retained ((s.cover _).mp hy))

theorem gaussian (s : RawCell r a l v) (hs : Aᵀ=A)
    (hb : ∀ i, 0 < b i) (hl : ∀ i, QReal (l i))
    (h : Budget n p (Fintype.card (Axis ι)) B m P)
    {y} (hy : y ∈ s.sites) : s.z y ∈ Moment.gaussianRationals :=
  certified_gaussian ((s.checked hs hb hl h).modular y hy)

end RawCell

variable {D : ∀ c : Plan (depth P b), FinalBasis A m b c}
  {runs : ∀ c, Run (D c)}

abbrev RawCells (a : Axis ι → ℤ) (l : Axis ι → ℝ) (runs : ∀ c, Run (D c)) :=
  ∀ c, ∀ v : ↥(rectangles P c), RawCell (runs c) a l v

namespace RawCells

theorem available (D : ∀ c : Plan (depth P b), FinalBasis A m b c)
    (a : Axis ι → ℤ) (hs : Aᵀ=A) (hb : ∀ i, 0 < b i) (hl : ∀ i, QReal (l i))
    (h : Budget n p (Fintype.card (Axis ι)) B m P) (runs : ∀ c, Run (D c)) :
    Nonempty (RawCells a l runs) :=
  ⟨fun c v => Classical.choice (RawCell.available (runs c) a hs hb hl h v)⟩

def checked (s : RawCells a l runs) (hs : Aᵀ=A) (hb : ∀ i, 0 < b i)
    (hl : ∀ i, QReal (l i)) (h : Budget n p (Fintype.card (Axis ι)) B m P) :
    Data n p P B a l D :=
  ⟨runs,fun c v => (s c v).checked hs hb hl h⟩

theorem complete (s : RawCells a l runs) (hs : Aᵀ=A) (hb : ∀ i, 0 < b i)
    (hl : ∀ i, QReal (l i)) (h : Budget n p (Fintype.card (Axis ι)) B m P) :
    (checked s hs hb hl h).Complete :=
  fun c v y => ((s c v).cover y).mpr

theorem automatic (s : RawCells a l runs) (hs : Aᵀ=A) (hb : ∀ i, 0 < b i)
    (hB : ∀ i, b i ≤ B) (hl : ∀ i, QReal (l i))
    (h : Budget n p (Fintype.card (Axis ι)) B m P) :
    (checked s hs hb hl h).Accurate :=
  Data.automatic (complete s hs hb hl h) hs hb hB hl h

end RawCells

#print axioms RawCell.unique
#print axioms RawCells.automatic
end BinaryEC.ThetaBox
