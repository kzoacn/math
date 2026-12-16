import ECSolve.PaperGramPoissonMatrix

/-! The post-Poisson Gaussian as a rank-doubled linear theta series.
Both quadratic forms are pulled back along the rows of the shear. -/
noncomputable section
namespace ECSolve.Gaussian.Gram
open BinaryEC.Duplication Finset
variable {d m : ℕ}
local notation "Pt" => BinaryEC.Duplication.Lattice d

def project (A : Fin d → Vec m) (x : Vec m) : Vec d := fun i => dot (A i) x

def pull (T : Period d) (A : Fin d → Vec m) (i j : Fin m) : ℝ :=
  ∑ k, ∑ l, (T k l).im * A k i * A l j

theorem pull_eq (T : Period d) (A : Fin d → Vec m) (x : Vec m) :
    (∑ i, ∑ j, pull T A i j * x i * x j) = sqdist T (project A x) := by
  let F := fun (p : Fin m × Fin m) (q : Fin d × Fin d) =>
    (T q.1 q.2).im * A q.1 p.1 * A q.2 p.2 * x p.1 * x p.2
  calc
    _ = ∑ p, ∑ q, F p q := by
      simp only [F,Fintype.sum_prod_type,pull,sum_mul]
    _ = ∑ q, ∑ p, F p q := sum_comm
    _ = _ := by
      simp only [F,Fintype.sum_prod_type,sqdist,project,dot,mul_sum,sum_mul]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring

def upper (d : ℕ) (i : Fin d) : Vec (d+d) :=
  Fin.append (fun j => if j = i then 1 else 0) 0

def lower (C : Fin d → Vec d) (i : Fin d) : Vec (d+d) :=
  Fin.append (fun j => -4 * C j i) (fun j => if j = i then 1 else 0)

def shear (T S : Period d) (C : Fin d → Vec d) : Period (d+d) := fun i j =>
  ↑(pull T (upper d) i j + pull S (lower C) i j) * Complex.I

theorem shear_imag (T S : Period d) (C : Fin d → Vec d) (i j) :
    (shear T S C i j).re = 0 := by simp [shear]

theorem shear_sq (T S : Period d) (C : Fin d → Vec d) (x : Vec (d+d)) :
    sqdist (shear T S C) x =
      sqdist T (project (upper d) x) + sqdist S (project (lower C) x) := by
  simp only [sqdist,shear,Complex.mul_I_im,Complex.ofReal_re,add_mul,sum_add_distrib]
  exact congrArg₂ (· + ·) (pull_eq T (upper d) x) (pull_eq S (lower C) x)

theorem upper_append (u k : Vec d) :
    project (upper d) (Fin.append u k) = u := by
  funext i
  simp only [project,upper,dot,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
  simp [ite_mul]

theorem lower_append (C : Fin d → Vec d) (u k : Vec d) :
    project (lower C) (Fin.append u k) = k - freq C 0 u := by
  funext i
  simp only [project,lower,dot,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
  simp [ite_mul,freq,mul_assoc,mul_sum,sub_eq_add_neg,
    add_comm]

theorem shear_positive {T S : Period d} (ht : PositiveImag T) (hs : PositiveImag S)
    (C : Fin d → Vec d) : PositiveImag (shear T S C) := by
  intro x hx
  obtain ⟨⟨u,k⟩,rfl⟩ := (Fin.appendEquiv d d).surjective x
  change 0 < sqdist (shear T S C) (Fin.append u k)
  rw [shear_sq,upper_append,lower_append]
  by_cases he : u = 0
  · subst u
    have hk : k ≠ 0 := by
      intro h
      apply hx
      subst k
      exact Fin.append_castAdd_natAdd (f := 0)
    have hf : freq C 0 0 = 0 := by funext i; simp [freq]
    rw [hf,sub_zero]
    exact add_pos_of_nonneg_of_pos (ht.nonneg _) (hs _ hk)
  exact add_pos_of_pos_of_nonneg (ht _ he) (hs.nonneg _)

def transposeApply (A : Fin d → Vec m) (w : Vec d) : Vec m := fun j => ∑ i, w i * A i j

theorem transpose_dot (A : Fin d → Vec m) (w : Vec d) (x : Vec m) :
    dot (transposeApply A w) x = dot w (project A x) := by
  simp only [transposeApply,dot,project,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

def center (C : Fin d → Vec d) (a a' g : Vec d) :=
  Fin.append (a+a') (freq C g (a+a'))

def linear (C : Fin d → Vec d) (a a' f : Vec d) :=
  transposeApply (upper d) f - transposeApply (lower C) (a-a')

theorem project_sub (A : Fin d → Vec m) (x y : Vec m) :
    project A (x-y) = project A x - project A y := by
  funext i
  simp [project,dot,mul_sub,sum_sub_distrib]

theorem embed_append (u k : Pt) : embed (Fin.append u k) = Fin.append (embed u) (embed k) := by
  funext i
  cases i using Fin.addCases <;> simp only [embed,Fin.append_left,Fin.append_right]

theorem lower_sub (C : Fin d → Vec d) (a a' g : Vec d) (u k : Pt) :
    project (lower C) (embed (Fin.append u k) - center C a a' g) =
      embed k - freq C g (embed u) := by
  rw [embed_append,center,project_sub,lower_append,lower_append]
  funext i
  simp only [Pi.sub_apply,freq,Pi.zero_apply]
  ring

theorem linear_dot (C : Fin d → Vec d) (a a' f g : Vec d) (u k : Pt) :
    dot (linear C a a' f) (embed (Fin.append u k) - center C a a' g) =
      dot f (embed u) - dot f (a+a') - dot (a-a') (embed k - freq C g (embed u)) := by
  have hd (x : Vec (d+d)) : dot (linear C a a' f) x =
      dot f (project (upper d) x) - dot (a-a') (project (lower C) x) := by
    rw [← transpose_dot,← transpose_dot]
    simp [linear,dot,sub_mul,sum_sub_distrib]
  rw [hd,lower_sub,embed_append,center,project_sub,upper_append,upper_append]
  simp [dot,mul_sub,sum_sub_distrib]

theorem base_real {T : Period d} (hz : ∀ i j, (T i j).re = 0) (x : Vec d) :
    base T x = decay (sqdist T x) := by
  have hq : (q T x).re = 0 := by simp [q,Complex.re_sum,hz]
  apply Complex.ext <;>
    simp [base,decay,Complex.exp_re,Complex.exp_im,hq,sqdist_eq]
  ring_nf

theorem transformed_term (T S : Period d) (a a' : Vec d) (C : Fin d → Vec d)
    (f g : Vec d) (c : ℝ) (u k : Pt) :
    transformed T S a a' C f g c u k =
      wave (c + dot f (a+a')) * term (shear T S C)
        (center C a a' g) (linear C a a' f) (Fin.append u k) := by
  rw [term,base_real (shear_imag _ _ _),linear_dot,shear_sq,lower_sub,
    embed_append,center,project_sub,upper_append,upper_append,decay_add,
    mul_left_comm,← wave_add,transformed]
  refine congrArg₂ (· * ·) rfl (congrArg wave ?_)
  ring

variable {T S : Period d}
theorem transformed_abs (ht : PositiveImag T) (hs : PositiveImag S)
    (a a' : Vec d) (C : Fin d → Vec d) (f g : Vec d) (c : ℝ) :
    Summable fun p : Pt × Pt => ‖transformed T S a a' C f g c p.1 p.2‖ := by
  simp only [transformed_term,norm_mul,wave_norm,one_mul]
  exact (Fin.appendEquiv d d).summable_iff.mpr
    (((shear_positive ht hs C).absolute (center C a a' g)).terms (linear C a a' f))

theorem transformed_theta (ht : PositiveImag T) (hs : PositiveImag S)
    (a a' : Vec d) (C : Fin d → Vec d) (f g : Vec d) (c : ℝ) :
    (∑' u, ∑' k, transformed T S a a' C f g c u k) =
      wave (c + dot f (a+a')) * theta (shear T S C) (center C a a' g) (linear C a a' f) := by
  have H := (transformed_abs ht hs a a' C f g c).of_norm
  rw [← H.tsum_prod,theta,← (Fin.appendEquiv d d).tsum_eq,← tsum_mul_left]
  exact tsum_congr fun ⟨u,k⟩ => transformed_term T S a a' C f g c u k

def gramPeriod (τ : Period d) (C : Fin d → Vec d) :=
  shear (scale 2 τ) (inversePeriod (scale 2 τ)) C

theorem gramPeriod_positive {τ : Period d} (ht : PositiveImag τ) (C : Fin d → Vec d) :
    PositiveImag (gramPeriod τ C) := by
  have h2 : PositiveImag (scale 2 τ) := by simpa using ht.scaled (by norm_num : (0:ℝ) < 2)
  exact shear_positive h2 (poisson h2).1 C

theorem gramPeriod_imag (τ : Period d) (C : Fin d → Vec d) (i j) :
    (gramPeriod τ C i j).re = 0 := shear_imag _ _ _ _ _

theorem gram_linear {τ : Period d} (ht : PositiveImag τ)
    {C : Fin d → Vec d} (h : ∀ i j, C i j = C j i)
    (a a' b b' : Vec d) (c c' : ℝ) :
    series (scale 4 τ) a (quadratic C b c) *
      star (series (scale 4 τ) a' (quadratic C b' c')) =
      (∑ ρ : Bits d, amplitude (scale 2 τ) *
        (wave (c-c' + dot (half (b-b'+bits ρ)) (a+a')) *
        theta (gramPeriod τ C) (center C a a' (half (b+b'-bits ρ)))
          (linear C a a' (half (b-b'+bits ρ))))) / 2^d := by
  have h2 : PositiveImag (scale 2 τ) := by simpa using ht.scaled (by norm_num : (0:ℝ) < 2)
  rw [gram_poisson ht h]
  simp_rw [transformed_theta h2 (poisson h2).1]
  rfl

end ECSolve.Gaussian.Gram
