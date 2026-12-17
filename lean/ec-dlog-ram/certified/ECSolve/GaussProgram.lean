import ECSolve.GaussSearchProgram
import ECSolve.GaussTiles

/-!
# Binary box solver from a rational Gram reduction program

Only the positive definite Gram subroutine is parameterized. The
program constructs its list of actual lattice points using integer
intervals. Its proof prices the interval visits, including partial
suffixes, and every quadrature node. It computes both signs of every
phase without any oracle for complex numbers.
-/

namespace ECSolve.Gauss.Program
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.Scalar
open ECSolve.Integral.Ellipsoid (points points_program points_toFinset points_nodup)
open BinaryEC.Enumeration (IntData)
open BinaryEC.ThetaPoisson (indexEquiv)
open BinaryEC.Smoothing (Indices rectangles)

variable {I : Type} {X : I → Tree} {d p H : I → ℕ} {J : ∀ i, Job (d i)}
  {T : ∀ i, Table (d i)} {u : ∀ i, QPoint (d i)} {R : Measured}
  {c : ∀ i, (J i).Plans} {v : ∀ i, Indices (Ax (d i))}

theorem ellipsoid (hd : P X d) (hs : Small X d)
    (hT : P X T) (hu : P X u) (hp : P X p)
    (hH : Small X H) (hb : ∀ i, (searchData (T i) (u i) (p i)).SmallBranches (H i))
    (hv : Small X (fun i => (searchData (T i) (u i) (p i)).visits))
    {f : ∀ i, (Ax (d i) → ℤ) → GaussianInt} (hf : PF X f) :
    P X (fun i => ∑ y ∈ (search (T i) (u i) (p i)).1, f i y) := by
  let E := fun i => searchData (T i) (u i) (p i)
  have h := data_program hd hs hT hu hp
  have hpoints := points_program (E:=E) h.rank h.small h.denom h.radius h.matrix h.center hH hb hv
  let f' := fun i x => f i (indexEquiv (order (d i)) x)
  have hsum : P X (fun i =>
      ((points (E i) (Fintype.card (Ax (d i)))).map (f' i)).sum) := by
    refine gsumList hpoints ?_
    intro L Y σ he x _ hx
    exact hf he (index_program (hd.pull he) (hs.pull he) hx)
  apply hsum.congr
  intro i
  rw [← List.sum_toFinset _ (points_nodup _ _),points_toFinset,search_eq]
  dsimp only
  rw [Finset.sum_map]
  rfl

theorem probes_bounds (hr : Correct R) (h : Prepared X J)
    (c : ∀ i, (J i).Plans) (hv : ∀ i, v i ∈ tiles (J i).P (c i)) :
    let t := fun i => ((J i).trace R (c i)).1
    let E := fun i => searchData (t i).table ((J i).point (t i) (c i) (v i) 0) (J i).P
    (∀ i, (E i).SmallBranches (J i).branchSize) ∧ Small X (fun i => (E i).visits) := by
  dsimp only
  constructor
  · intro i
    obtain ⟨_,_,hi⟩ := h.valid i
    obtain ⟨_,_,hm⟩ := hi.matches hr (c i)
    have hv' := hv i
    rw [tiles_eq] at hv'
    exact (hm.search_heights hv').2
  · refine h.scale.nodes.mono ?_
    intro i
    obtain ⟨_,_,hi⟩ := h.valid i
    obtain ⟨_,_,hm⟩ := hi.matches hr (c i)
    have hnode := Nat.cast_le.mp ((hm.report (v i)).count.trans (visitLimit_le _ _))
    rw [search_eq] at hnode
    rwa [← axes_card]

theorem tile (hr : Correct R) (h : Prepared X J) (hc : P X c)
    (ht : P X (fun i => ((J i).trace R (c i)).1)) (hv : P X v)
    (hv' : ∀ i, v i ∈ tiles (J i).P (c i)) :
    P X (fun i => ((J i).tile ((J i).trace R (c i)).1 (c i) (v i)).1) := by
  obtain ⟨hbranch,hnodes⟩ := probes_bounds hr h c hv'
  let t := fun i => ((J i).trace R (c i)).1
  let f := fun i y => Cq.term ((J i).coeff (t i) (c i) (v i) y)
    ((J i).integral (t i) (c i) (v i) y)
  refine ellipsoid h.dim h.scale.rank_small (trace_table ht) (reference h ht hc hv) h.precision
    h.branch.bound hbranch hnodes (f:=f) ?_
  intro L Y σ he y hy
  exact site (h.pull he) (ht.pull he) (hc.pull he) (hv.pull he) hy

theorem block (hr : Correct R) (hg : GramProgram R) (h : Prepared X J) (hc : P X c) :
    P X (fun i => ((J i).block R (c i)).1.1) := by
  have ht := trace_program hr hg h hc
  simp only [Job.block,Prod.fst_sum]
  refine tile_sum_program h hc ?_
  intro L Y σ he v hv hmem
  exact tile hr (h.pull he) (hc.pull he) (ht.pull he) hv hmem

theorem run_program (hr : Correct R) (hg : GramProgram R) (h : Prepared X J) :
    P X (fun i => ((J i).run R).1.1) := by
  simp only [Job.run_eq,Prod.fst_sum]
  refine plans_sum_program h ?_
  intro L Y σ he c hc
  exact block hr hg (h.pull he) hc

variable {S : ∀ i, Phase (d i)} {b : I → ℕ}

theorem measured_code (hr : Correct R) (hg : GramProgram R) (h : PPhase X S) (hb : P X b)
    (hw : Scale X d (fun i => working (S i) (b i))) (hm : ∀ i, 0 < (S i).m) :
    P X (fun i => (measured R (S i) (b i)).1.1) := by
  apply (nonempty_program h).boolCases
  · intro L Y σ he hn
    have hp := prepared (h.pull he) (hb.pull he) (hw.pull he) (fun j => hm (σ j))
      (fun j => of_decide_eq_true (hn j))
    exact (run_program hr hg hp).congr fun j => by
      rw [measured,if_pos (of_decide_eq_true (hn j))]
  · intro L Y σ _ hn
    exact (P.const Y (0:GaussianInt)).congr fun j => by
      rw [measured,if_neg (of_decide_eq_false (hn j))]
      rfl

/-- The input may have negative and unreduced coefficients. -/
theorem solve_program (hr : Correct R) (hg : GramProgram R) (h : PPhase X S) (hb : P X b)
    (hw : Scale X d (fun i => working (S i) (b i))) (hm : ∀ i, 0 < (S i).m) :
    P X (fun i => solveWith R (S i) (b i)) := by
  have hs : Small X b := hw.work_small.mono fun i => by unfold working; omega
  exact output_code hb hs (working_program h hb) hw.work_small (measured_code hr hg h hb hw hm)

/-- The specialization needed for the field reconstruction. -/
theorem polynomial (hr : Correct R) (hg : GramProgram R) : PolynomialSolver (solveWith R) := by
  intro I X D L M T hw Y Z σ he d f b hf hb hfit hbound
  have hs := scale_of_fits (S:=f) (b:=b) (D:=fun i => D (σ i)) (L:=fun i => L (σ i))
    (M:=fun i => M (σ i)) (T:=fun i => T (σ i)) (hw.pull he) hfit hbound
  exact solve_program hr hg hf hb hs (fun i => (hfit i).pos)

#print axioms solve_program
#print axioms polynomial

end ECSolve.Gauss.Program
