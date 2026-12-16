import ECSolve.PaperSphereGridRows
noncomputable section
namespace ECSolve.FineDigits.SphereGrid
open ECIdentity Digits Primary ShortBox Lifted Grid Finset Windows Signed.Compress
open Newton.Formula (Coset)
open scoped Classical
variable {A m g k V B a lo hi J : ℕ}
open Gaussian.Gram Gaussian.Gram.RatForm BinaryEC.Duplication Window
open Real
variable (l : Weights A m) (J B : ℕ) (c : Coset m g) (w : Fin k → Interval)
  (F : Row (Newton.Formula.axes a m g) k) (Q : Quad (Newton.Formula.axes a m g))
  (ℓ s M h : ℕ)

def gridEstimate (i : Damping.Frequency (scales l V J g)) : ℚ × ℚ :=
  Window.execute (rowSquares (scales l V J g) (SphereGrid.rows a B c) s)
    ((Q.scale ((h:ℚ)/(ℓ-1:ℕ))).add (rowPhase (scales l V J g) (SphereGrid.rows a B c) i))
    F w M (bits A m V J g a)

theorem gridEstimate_error (x : Variables a m g → Fin k → ℤ) (P : Variables a m g → ℤ)
    (hs : 1 ≤ s)
    (hx : ∀ v j, (F j).eval (embed v) = x (equiv a m g v) j)
    (hq : ∀ v, Q.eval (embed v) = P (equiv a m g v))
    (i : Damping.Frequency (scales l V J g)) :
    ‖toC (gridEstimate (V:=V) l J B c w F Q ℓ s M h i) -
      Damping.response (scales l V J g) (π*s) (norms B c)
        (Damping.masked (oscillation P (ExactNode.root ℓ) h) w x) i‖ ≤ 1/(2:ℝ)^M := by
  let u := oscillation P (ExactNode.root ℓ) h
  have hn (y) : ‖u y‖ ≤ 1 := by
    simp [u,oscillation,root_phase,Window.factor,decay,wave_norm]
  obtain ⟨hm,hb⟩ := mass_bound l V J B c u hn
  have ht : π ≤ π*s := le_mul_of_one_le_right pi_pos.le (by exact_mod_cast hs)
  have hu (y) : ‖Damping.integrand (scales l V J g) (π*s) (norms B c) u i y‖ ≤
      Damping.mass (scales l V J g) π (norms B c) u y := by
    refine (Damping.integrand_bound _ _ _ _ (pi_pos.le.trans ht) i y).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith)
      (Damping.energy_nonneg _ _))
  have ha := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hu hm
  rw [Damping.response_eq]
  apply Window.execute_error _ _ _ _ (equiv a m g) _ _ _ _ ha ((ha.tsum_le_tsum hu hm).trans hb)
    (row_nonneg _ _ _) _ hx
  intro v
  rw [integrand_factor _ i (norms B c) u s (equiv a m g v) _ _ (root_phase ℓ h (P (equiv a m g v))),
    energy_eq _ _ _ _ (rows_eq B c v),Quad.eval_add,Quad.eval_scale,hq,
    row_phase_eq _ _ _ _ (rows_eq B c v),zero_add]
  simp only [Rat.cast_div,Rat.cast_natCast]


variable {I : Type} [Fintype I] {q : ℕ} (level : Level A m) (hlt : lo < hi)
  (b : I → ZMod q) (x : Variables a m g → Fin k → ℤ) (e : Variables a m g → I → ℤ)

def tableData : Tables (reduced level q) V J g :=
  let r := Nat.clog 2 q
  let p := targetBits A m V g r B a q
  let t := bits A m V J g a
  gridEstimate (V:=V) (reduced level q) J B c (prepend lo hi hlt w) (augmentRow B F) Q q
    (Damping.precision (g+2) p t r) (Damping.aggregateBits (scales (reduced level q) V J g) p t r)

theorem tableData_accurate
    (hx : ∀ v j, (F j).eval (embed v) = x (equiv a m g v) j)
    (hq : ∀ v, Q.eval (embed v) = Weighted.logPhase b e (equiv a m g v)) :
    accurate (reduced level q) V J B c hlt w x b e (Nat.clog 2 q)
      (tableData (V:=V) (q:=q) J B c w F Q level hlt) := by
  intro h _ i
  exact gridEstimate_error (V:=V) _ J B c _ _ _ q _ _ h (augment B x) _
    (by unfold Damping.precision; omega) (augmentRow_eq B F x hx) hq i

def computeCore (V lo hi : ℕ) :=
  if h : lo < hi then evaluate V J B level a b (tableData (V:=V) (q:=q) J B c w F Q level h)
  else 0

theorem computeCore_eq [Fact q.Prime] (d : Fin m → ℕ) (hJ : J ≤ Sphere.radius B a)
    (hx : ∀ v j, (F j).eval (embed v) = x (equiv a m g v) j)
    (hq : ∀ v, Q.eval (embed v) = Weighted.logPhase b e (equiv a m g v))
    (hp : ∀ y ∈ space A V B a lo hi J c d, accept w (x y) → ∀ i, 0 < e y i) :
    computeCore J B c w F Q level b V lo hi = ∑ y ∈ space A V B a lo hi J c d,
      if accept w (x y) then (Grid.coeff level (inflate c y.2):ZMod q) * ∏ i, b i ^ (e y i).toNat else 0 := by
  unfold computeCore
  split
  next h =>
    exact evaluate_eq V J B c h w x b e level hJ d _
      (fun _ => tableData_accurate J B c w F Q level h b x e hx hq) hp
  next h =>
    have hem : space A V B a lo hi J c d = ∅ := by
      ext v
      simp only [mem_space c d hJ, notMem_empty, iff_false]
      rintro ⟨⟨_,h1,h2⟩,_⟩
      omega
    rw [hem,sum_empty]

end ECSolve.FineDigits.SphereGrid
