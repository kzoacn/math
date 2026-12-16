import ECSolve.PaperLLLChain

/-! The terminal rational LLL sweep certifies all prefix rounding
conditions of the Voronoi construction, including the final shears. -/
namespace ECSolve.Voronoi.LLL
open Matrix Finset
open ShortBox (Vec)
open DLog.RationalGeometry (QMat castMatrix)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
open DLog.GramShortest (normSq first)
open DLog.RationalLLL
open DLog.ReductionSpec (normSq_change change_mul)
variable {r : ℕ}

theorem leading {G : QMat (r+1)} (hg : Valid G) : 0 < G 0 0 := by
  rw [← DLog.GramShortest.normSq_first G]
  exact DLog.GramShortest.normSq_pos hg (DLog.GramShortest.first_ne_zero (by omega))

theorem symmetric {G : QMat r} (hg : Valid G) (i j : Fin r) : G i j = G j i := by
  obtain ⟨F,_,he⟩ := hg
  have hh : castMatrix G = (castMatrix G)ᵀ := by rw [he,transpose_mul,transpose_transpose]
  have h : (G i j:ℝ) = (G j i:ℝ) := congrArg (fun A => A i j) hh
  exact_mod_cast h

def component (G : QMat (r+1)) (x : Vec r) := ∑ i, G 0 i.succ * (x i:ℚ)

theorem split_norm {G : QMat (r+1)} (hg : Valid G) (k : ℤ) (x : Vec r) :
    normSq G (Fin.cons k x) =
      normSq (project G (coefficients G)) x +
      G 0 0 * ((k:ℚ)+component G x / G 0 0)^2 := by
  let z := ∑ i, (x i:ℚ) * ∑ j, G i.succ j.succ * (x j:ℚ)
  have hx : ∑ i, (x i:ℚ) * G i.succ 0 = component G x := by
    refine sum_congr rfl fun i _ => ?_
    rw [symmetric hg _ 0,mul_comm]
  have he : normSq G (Fin.cons k x) =
      (k:ℚ)*(G 0 0*k+component G x) + (component G x*k + z) := by
    simp only [normSq,dotProduct,mulVec,Fin.sum_univ_succ (n := r),
      Fin.cons_zero,Fin.cons_succ,mul_add,sum_add_distrib]
    rw [← hx]
    simp only [z,sum_mul,mul_assoc]
    rw [hx]; rfl
  have hf : normSq (project G (coefficients G)) x = z -
      component G x * (component G x / G 0 0) := by
    have hi (i : Fin r) :
        ∑ j, project G (coefficients G) i j * (x j:ℚ) =
        (∑ j, G i.succ j.succ * (x j:ℚ)) - G i.succ 0 * (component G x / G 0 0) := by
      simp only [project,of_apply,coefficients,DLog.FastMatrix.get_ofFn,sub_mul,
        sum_sub_distrib,component,sum_div,mul_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      ring
    simp only [normSq,mulVec,dotProduct,hi,mul_sub,sum_sub_distrib]
    rw [← hx,sum_mul]
    simp only [mul_assoc]
    rfl
  rw [he,hf]
  have hp := leading hg
  field_simp
  ring

theorem extend_act (c : Vector ℤ r) (M : ZMat r) (k : ℤ) (x : Vec r) :
    (extend c M) *ᵥ Fin.cons k x =
      Fin.cons (k + ∑ j, c.get j * x j) (M *ᵥ x) := by
  funext i
  cases i using Fin.cases <;> simp [extend,mulVec,dotProduct,Fin.sum_univ_succ]

def sweepNorm (G : QMat r) (x : Vec r) :=
  normSq G ((readTable (sweep (3/4) G).cols) *ᵥ (x ∘ Fin.rev))

theorem split_sweep {G : QMat (r+1)} (hg : Valid G) (x : Vec r) :
    ∃ c : ℚ, ∀ k : ℤ, sweepNorm G (Fin.snoc x k) =
      sweepNorm (project G (coefficients G)) x + G 0 0 * ((k:ℚ)-c)^2 := by
  let M := readTable (sweep (3/4) (project G (coefficients G))).cols
  let z := x ∘ Fin.rev
  let v := corrections (coefficients G) M
  refine ⟨-((∑ i, v.get i * z i : ℤ) + component G (M *ᵥ z)/G 0 0),fun k => ?_⟩
  unfold sweepNorm
  rw [Fin.snoc_comp_rev,sweep]
  dsimp only
  rw [DLog.FastMatrix.tabulate_eq,read_store,extend_act,split_norm hg,Int.cast_add]
  change _ + G 0 0 * ((k:ℚ) + ((∑ i, v.get i*z i:ℤ):ℚ) + component G (M *ᵥ z)/G 0 0)^2 = _
  rw [add_assoc,sub_neg_eq_add]

theorem terminal_chain {G : QMat r} (hg : Valid G)
    (ht : (sweep (3/4) G).violation = none)
    (b : ℚ) (hb : 0 < b) (hl : ∀ i : Fin r, i.val = 0 → b ≤ 2*G i i) :
    ∃ d, Chain (sweepNorm G) d b := by
  induction r generalizing b with
  | zero =>
    have he : sweepNorm G = fun _ => 0 := by funext x; simp [sweepNorm,normSq,dotProduct]
    exact ⟨b,by rw [he]; exact .nil hb⟩
  | succ r ih =>
    have hp := (projection_le hg 0).1
    have hs : (sweep (3/4) (project G (coefficients G))).violation = none ∧
        ∀ i : Fin r, i.val = 0 → G 0 0 ≤ 2 * project G (coefficients G) i i := by
      cases r with
      | zero => exact ⟨rfl,fun i => Fin.elim0 i⟩
      | succ r =>
        obtain ⟨h₁,h₂⟩ := terminal_pair hg ht
        exact ⟨h₂,fun i hi => by rw [show i = 0 from Fin.ext hi]; exact h₁⟩
    obtain ⟨d,hd⟩ := ih hp hs.1 (G 0 0) (leading hg) hs.2
    exact ⟨d,hd.prepend hb (hl 0 rfl) _ (split_sweep hg)⟩

theorem lll_reduced {G : QMat r} (hg : Valid G) (g : Metric r)
    (he : ∀ x, normSq G (lll G *ᵥ (x ∘ Fin.rev)) = (g.q x:ℚ)) : g.Reduced := by
  obtain ⟨N,hu,ht,heq,_⟩ := lll_terminal hg
  have hv := hg.change hu
  obtain ⟨b,hb,hl⟩ : ∃ b : ℚ, 0 < b ∧ ∀ i : Fin r, i.val = 0 → b ≤ 2 * change G N i i := by
    cases r with
    | zero => exact ⟨1,one_pos,fun i => Fin.elim0 i⟩
    | succ r =>
      exact ⟨_,leading hv,fun i hi => by rw [show i = 0 from Fin.ext hi]; linarith [leading hv]⟩
  obtain ⟨_,hh⟩ := terminal_chain hv ht _ hb hl
  apply hh.reduced g
  intro x
  rw [sweepNorm,normSq_change,← he,heq,mulVec_mulVec]

end ECSolve.Voronoi.LLL
