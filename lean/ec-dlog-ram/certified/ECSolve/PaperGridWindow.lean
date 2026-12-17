import ECSolve.PaperWindowRestricted

noncomputable section
namespace ECSolve.ShortBox.Lifted.Grid
open Gaussian.Gram Gaussian.Gram.RatForm BinaryEC.Duplication Window
open ECIdentity Real Windows
variable {m g k A : ℕ}

def coords (m g : ℕ) : Lattice (Window.span m g) ≃ Point m g :=
  (splitVars m g).trans (Equiv.prodComm _ _)

def topRow (m g : ℕ) : Row (Window.span m g) m :=
  fun i => Aff.coord (i.castAdd (g*(m+m)))

def lowRow (m g : ℕ) (j : Fin g) : Row (Window.span m g) (m+m) :=
  fun i => Aff.coord (Fin.natAdd m (finProdFinEquiv (j,i)))

def gridRows (m g : ℕ) : Fin (g+1) → Row (Window.span m g) (m+m) :=
  Fin.cons (pad Finset.univ (topRow m g)) (lowRow m g)

theorem rows_norm (v : Lattice (Window.span m g)) (j : Fin (g+1)) :
    normRow (embed v) (gridRows m g j) = norms (coords m g v) j := by
  cases j using Fin.cases
  · apply pad_eq _ _ _ (coords m g v).2
    intro i
    rw [topRow,Aff.eval_coord]
    rfl
  · rename_i j
    let p := ((coords m g v).1 j)
    have hn : 0 ≤ normSq p := Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    change normRow (embed v) (lowRow m g j) = (↑(normSq p).toNat:ℝ)
    rw [normRow,Fin.sum_univ_add,← Int.cast_natCast,Int.toNat_of_nonneg hn,
      ← Finset.sum_add_distrib,normSq,Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [lowRow,Aff.eval_coord,Int.cast_add,Int.cast_pow]
    rfl

theorem root_phase (ℓ h : ℕ) (z : ℤ) :
    (ExactNode.root ℓ ^ z)^h = Window.factor 0 ((h:ℝ)/((ℓ-1:ℕ):ℝ)*z) := by
  rw [ExactNode.root,← Complex.exp_intCast_mul,← Complex.exp_natCast_mul,Window.factor,decay,
    mul_zero,Real.exp_zero,Complex.ofReal_one,one_mul,wave]
  push_cast
  congr 1
  ring

variable (l : Weights A m) (V : ℕ) (w : Fin k → Interval)
  (F : Row (Window.span m g) k) (Q : Quad (Window.span m g))
  (ℓ s M h : ℕ)

def gridEstimate (i : Damping.Frequency (axes l V g)) :=
  estimate (rowSquares (axes l V g) (gridRows m g) s)
    ((Q.scale ((h:ℚ)/(ℓ-1:ℕ))).add (rowPhase (axes l V g) (gridRows m g) i))
    F w M (massBits A m V g)

theorem gridEstimate_error (x : Point m g → Fin k → ℤ) (P : Point m g → ℤ)
    (hs : 1 ≤ s)
    (hx : ∀ v j, (F j).eval (embed v) = x (coords m g v) j)
    (hq : ∀ v, Q.eval (embed v) = P (coords m g v))
    (i : Damping.Frequency (axes l V g)) :
    ‖toC (gridEstimate l V w F Q ℓ s M h i) -
      Damping.response (axes l V g) (π*s) norms
        (Damping.masked (oscillation P (ExactNode.root ℓ) h) w x) i‖ ≤ 1/(2:ℝ)^M := by
  let u := oscillation P (ExactNode.root ℓ) h
  have hn (y) : ‖u y‖ ≤ 1 := by
    simp [u,oscillation,root_phase,Window.factor,decay,wave_norm]
  obtain ⟨hm,hb⟩ := mass_bound l V u hn
  have ht : π ≤ π*s := le_mul_of_one_le_right pi_pos.le (by exact_mod_cast hs)
  have hu (y) : ‖Damping.integrand (axes l V g) (π*s) norms u i y‖ ≤
      Damping.mass (axes l V g) π norms u y := by
    refine (Damping.integrand_bound _ _ _ _ (pi_pos.le.trans ht) i y).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith)
      (Damping.energy_nonneg _ _))
  have ha := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hu hm
  rw [Damping.response_eq]
  apply estimate_error (coords m g) _ _ _ _ _ _ _ _ ha ((ha.tsum_le_tsum hu hm).trans hb)
    (row_nonneg _ _ _) _ hx
  intro v
  rw [integrand_factor _ i norms u s (coords m g v) _ _ (root_phase ℓ h (P (coords m g v))),
    energy_eq _ _ _ _ (rows_norm v),Quad.eval_add,Quad.eval_scale,hq,
    row_phase_eq _ _ _ _ (rows_norm v),zero_add]
  simp only [Rat.cast_div,Rat.cast_natCast]

variable {I : Type} [Fintype I] {n : ℕ} (ι : Fin n ≃ I) {q : ℕ}
  (b : I → ZMod q) {L : ℕ} (B : I → Quad L)

def combinePhase := Quad.sum fun j => (B (ι j)).scale (Scalar.Domain.logs b (ι j))

theorem combinePhase_eq {Z : Type} (E : Lattice L ≃ Z) (e : Z → I → ℤ)
    (he : ∀ v j, (B j).eval (embed v) = e (E v) j) (v : Lattice L) :
    (combinePhase ι b B).eval (embed v) = Weighted.logPhase b e (E v) := by
  simp only [combinePhase,Quad.eval_sum,Quad.eval_scale,he,Rat.cast_natCast,
    Weighted.logPhase,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  exact Equiv.sum_comp ι (fun j => (Scalar.Domain.logs b j:ℝ) * e (E v) j)

variable (level : Level A m) (polys : I → Quad (Window.span m g))

def tableData : Tables (reduced level q) V g :=
  let r := Nat.clog 2 q
  let p := targetBits A m V g r q
  let t := massBits A m V g
  gridEstimate (reduced level q) V w F (combinePhase ι b polys) q
    (Damping.precision (g+1) p t r) (Damping.aggregateBits (axes (reduced level q) V g) p t r)

theorem tableData_accurate (x : Point m g → Fin k → ℤ) (e : Point m g → I → ℤ)
    (hx : ∀ v j, (F j).eval (embed v) = x (coords m g v) j)
    (he : ∀ v j, (polys j).eval (embed v) = e (coords m g v) j) :
    accurate (reduced level q) V w x b e (Nat.clog 2 q) (tableData V w F ι b level polys) := by
  intro h _ i
  exact gridEstimate_error _ V w F _ q _ _ h x _ (by unfold Damping.precision; omega)
    hx (combinePhase_eq ι b polys (coords m g) e he) i

def compute := evaluate level V b (tableData V w F ι b level polys)

open scoped Classical in
theorem compute_eq [Fact q.Prime] (d : Fin m → ℕ) (x : Point m g → Fin k → ℤ)
    (e : Point m g → I → ℤ)
    (hx : ∀ v j, (F j).eval (embed v) = x (coords m g v) j)
    (he : ∀ v j, (polys j).eval (embed v) = e (coords m g v) j)
    (hp : ∀ y ∈ Free.space A V g d, accept w (x y) → ∀ i, 0 < e y i) :
    compute V w F ι b level polys = ∑ y ∈ Free.space A V g d,
      if accept w (x y) then (coeff level y:ZMod q) * ∏ i, b i ^ (e y i).toNat else 0 :=
  evaluate_eq level V w x b e d _ (fun _ => tableData_accurate V w F ι b level polys x e hx he) hp

end ECSolve.ShortBox.Lifted.Grid
