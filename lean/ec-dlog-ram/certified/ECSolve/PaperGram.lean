import ECSolve.PaperGaussianPhase

/-! Appendix A.4. The parity projector removes the restriction on the
sum and difference variables before Poisson summation. -/
noncomputable section
namespace ECSolve.Gaussian.Gram
open BinaryEC.Duplication Finset
open scoped ComplexConjugate
variable {d : ℕ}
local notation "Pt" => BinaryEC.Duplication.Lattice d

def mix (p : Pt × Pt) : Pt × Pt := (p.1+p.2,p.1-p.2)

theorem mix_inj : Function.Injective (mix (d := d)) := by
  rintro ⟨x,y⟩ ⟨z,w⟩ h
  obtain ⟨a,b⟩ := Prod.mk.inj h
  apply Prod.ext <;> funext i <;>
    have h1 := congrFun a i <;> have h2 := congrFun b i <;>
    simp only [Pi.add_apply,Pi.sub_apply] at * <;> omega

def twist (ρ : Bits d) (p : Pt × Pt) :=
  wave (dot (embed p.1 - embed p.2) (half (bits ρ)))

theorem twist_coset (ν μ ρ : Bits d) (x y : Pt) :
    twist ρ (coset ν x,coset μ y) = wave (dot (bits ν-bits μ) (half (bits ρ))) := by
  have h : dot (embed (coset ν x) - embed (coset μ y)) (half (bits ρ)) =
      dot (bits ν-bits μ) (half (bits ρ)) + (intDot (x-y) (intBits ρ) : ℝ) := by
    rw [intDot_real]
    unfold dot
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [bits,half,embed,coset,Pi.sub_apply]
    push_cast
    ring
  simp only [twist,h,wave_add,wave_int,mul_one]

theorem parity_sum (F : Pt × Pt → ℂ) (hf : Summable (fun p => ‖F p‖)) :
    (∑ ρ : Bits d, ∑' p, twist ρ p * F p) =
      2^d * ∑' p, F (mix p) := by
  have hs (ρ : Bits d) (_ : ρ ∈ univ) : Summable fun p => twist ρ p * F p := by
    apply Summable.of_norm
    simpa only [norm_mul,twist,wave_norm,one_mul] using hf
  rw [← Summable.tsum_finsetSum hs]
  let G := fun p => ∑ ρ : Bits d, twist ρ p * F p
  have hg : Function.support G ⊆ Set.range mix := by
    rintro ⟨u,v⟩ h
    obtain ⟨⟨ν,x⟩,rfl⟩ := (cosetEquiv d).surjective u
    obtain ⟨⟨μ,y⟩,rfl⟩ := (cosetEquiv d).surjective v
    change (∑ ρ, twist ρ (coset ν x,coset μ y) * F _) ≠ 0 at h
    by_cases he : μ = ν
    · subst μ
      exact ⟨(first ν x y,second x y),Prod.ext (first_plus_second ν x y)
        (first_minus_second ν x y)⟩
    · simp only [← sum_mul,twist_coset,walsh_orthogonal,he,ite_false,zero_mul,ne_eq,
        not_true_eq_false] at h
  rw [← mix_inj.tsum_eq hg,← tsum_mul_left]
  apply tsum_congr
  intro p
  obtain ⟨⟨ν,x,y⟩,rfl⟩ := (pairEquiv d).surjective p
  change (∑ ρ, twist ρ (first ν x y + second x y,first ν x y - second x y) * F _) = _
  rw [← sum_mul,first_plus_second,first_minus_second]
  simp only [twist_coset,walsh_orthogonal,ite_true]

def bil (C : Fin d → Vec d) (x y : Vec d) := ∑ i, ∑ j, C i j * x i * y j

theorem bil_symm {C : Fin d → Vec d} (h : ∀ i j, C i j = C j i) (x y : Vec d) :
    bil C x y = bil C y x := by
  unfold bil
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h j i]
  ring

theorem polar {C : Fin d → Vec d} (h : ∀ i j, C i j = C j i) (x y : Vec d) :
    bil C (x+y) (x-y) = bil C x x - bil C y y := by
  calc
    _ = bil C x x - bil C y y + bil C y x - bil C x y := by
      unfold bil
      simp only [← sum_sub_distrib,← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply,Pi.sub_apply]
      ring
    _ = _ := by rw [bil_symm h y x]; ring

def atom (τ : Period d) (a : Vec d) (Q : Vec d → ℝ) (x : Pt) :=
  (‖base τ (embed x-a)‖ : ℂ) * wave (Q (embed x))

def series (τ : Period d) (a : Vec d) (Q : Vec d → ℝ) := ∑' x, atom τ a Q x

variable {τ : Period d}

theorem atom_abs (ht : PositiveImag τ) (a : Vec d) (Q : Vec d → ℝ) :
    Summable fun x => ‖atom τ a Q x‖ := by
  simpa only [atom,norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_norm] using (show Summable _ from ht.absolute a)

theorem children (ht : PositiveImag τ) (a : Vec d) (Q : Vec d → ℝ) :
    series τ a Q = ∑ ν : Bits d,
      series (scale 4 τ) (half (a-bits ν)) (fun x => Q (twice x + bits ν)) := by
  have hs := (cosetEquiv d).summable_iff.mpr (atom_abs ht a Q).of_norm
  unfold series
  rw [← (cosetEquiv d).tsum_eq]
  change (∑' p, (atom τ a Q ∘ cosetEquiv d) p) = _
  rw [hs.tsum_prod,tsum_fintype]
  refine sum_congr rfl fun ν _ => tsum_congr fun x => ?_
  have he : embed (coset ν x) = twice (embed x) + bits ν := by
    funext i
    simp [embed,coset,twice,bits]
  change atom τ a Q (coset ν x) = _
  simp only [atom,coset_center,base,q_twice]
  rw [he]

def quadratic (C : Fin d → Vec d) (b : Vec d) (c : ℝ) (x : Vec d) :=
  4 * bil C x x + dot b x + c

def kernel (τ : Period d) (a a' : Vec d) (C : Fin d → Vec d)
    (f g : Vec d) (c : ℝ) (p : Pt × Pt) :=
  (‖base (scale 2 τ) (embed p.1 - (a+a'))‖ : ℂ) *
    (‖base (scale 2 τ) (embed p.2 - (a-a'))‖ : ℂ) *
    wave (4 * bil C (embed p.1) (embed p.2) + dot f (embed p.1) + dot g (embed p.2) + c)

theorem kernel_abs (ht : PositiveImag τ) (a a' : Vec d) (C : Fin d → Vec d)
    (f g : Vec d) (c : ℝ) : Summable fun p => ‖kernel τ a a' C f g c p‖ := by
  have h2 : PositiveImag (scale 2 τ) := by simpa using ht.scaled (by norm_num : (0:ℝ) < 2)
  simp only [kernel,norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  exact (h2.absolute _).mul_of_nonneg (h2.absolute _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

theorem wave_conj (s : ℝ) : conj (wave s) = wave (-s) := by
  norm_num [wave,← Complex.exp_conj]
  rw [map_ofNat]

theorem mix_kernel {C : Fin d → Vec d} (h : ∀ i j, C i j = C j i)
    (a a' b b' : Vec d) (c c' : ℝ) (x y : Pt) :
    kernel τ a a' C (half (b-b')) (half (b+b')) (c-c') (mix (x,y)) =
      atom (scale 4 τ) a (quadratic C b c) x *
        conj (atom (scale 4 τ) a' (quadratic C b' c') y) := by
  have hu : embed (x+y) = embed x + embed y := by funext i; simp [embed]
  have hv : embed (x-y) = embed x - embed y := by funext i; simp [embed]
  have hm := congrArg norm (base_duplication (scale 2 τ) (embed x-a) (embed y-a'))
  rw [norm_mul,norm_mul,scale_four,← add_sub_add_comm,sub_sub_sub_comm] at hm
  have hl : dot (half (b-b')) (embed x + embed y) + dot (half (b+b')) (embed x - embed y) =
      dot b (embed x) - dot b' (embed y) := by
    unfold dot
    rw [← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [half,Pi.add_apply,Pi.sub_apply]
    ring
  simp only [kernel,mix,hu,hv,polar h,atom,map_mul,Complex.conj_ofReal,wave_conj]
  rw [← Complex.ofReal_mul,hm,Complex.ofReal_mul,mul_mul_mul_comm
    (‖base (scale 4 τ) (embed x-a)‖ : ℂ) (wave _),← wave_add]
  unfold quadratic
  rw [add_assoc (4 * _),hl]
  congr 2
  ring

theorem twist_kernel (a a' : Vec d) (C : Fin d → Vec d)
    (b b' : Vec d) (c : ℝ) (ρ : Bits d) (p : Pt × Pt) :
    twist ρ p * kernel τ a a' C (half (b-b')) (half (b+b')) c p =
      kernel τ a a' C (half (b-b'+bits ρ)) (half (b+b'-bits ρ)) c p := by
  have hl : dot (embed p.1 - embed p.2) (half (bits ρ)) +
      (dot (half (b-b')) (embed p.1) + dot (half (b+b')) (embed p.2)) =
      dot (half (b-b'+bits ρ)) (embed p.1) + dot (half (b+b'-bits ρ)) (embed p.2) := by
    unfold dot
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [half,Pi.add_apply,Pi.sub_apply]
    ring
  unfold twist kernel
  rw [mul_left_comm,← wave_add,add_assoc (4 * _),add_assoc (4 * _)
    (dot _ _) (dot _ _)]
  congr 2
  linarith

/-- Exact pre-Poisson Gram identity for two quadratic children. -/
theorem gram (ht : PositiveImag τ) {C : Fin d → Vec d} (h : ∀ i j, C i j = C j i)
    (a a' b b' : Vec d) (c c' : ℝ) :
    series (scale 4 τ) a (quadratic C b c) *
      conj (series (scale 4 τ) a' (quadratic C b' c')) =
      (∑ ρ : Bits d, ∑' p, kernel τ a a' C
        (half (b-b'+bits ρ)) (half (b+b'-bits ρ)) (c-c') p) / 2^d := by
  have h4 : PositiveImag (scale 4 τ) := by simpa using ht.scaled (by norm_num : (0:ℝ) < 4)
  have hs : Summable fun y => ‖conj (atom (scale 4 τ) a' (quadratic C b' c') y)‖ := by
    simpa only [RCLike.norm_conj] using atom_abs h4 a' (quadratic C b' c')
  rw [eq_div_iff (by positivity),mul_comm,series,series,Complex.conj_tsum,
    tsum_mul_tsum_of_summable_norm (atom_abs h4 _ _) hs]
  simp_rw [← twist_kernel]
  rw [parity_sum _ (kernel_abs ht _ _ _ _ _ _)]
  exact congrArg ((2:ℂ)^d * ·) (tsum_congr fun ⟨x,y⟩ => (mix_kernel h a a' b b' c c' x y).symm)

def parent (C : Fin d → Vec d) (b : Vec d) (c : ℝ) (x : Vec d) :=
  bil C x x + dot b x + c

def childLinear (C : Fin d → Vec d) (b : Vec d) (ν : Bits d) : Vec d :=
  fun i => 4 * dot (C i) (bits ν) + 2 * b i

theorem child_phase {C : Fin d → Vec d} (h : ∀ i j, C i j = C j i)
    (b : Vec d) (c : ℝ) (ν : Bits d) (x : Vec d) :
    parent C b c (twice x + bits ν) =
      quadratic C (childLinear C b ν) (parent C b c (bits ν)) x := by
  have hb : bil C (twice x + bits ν) (twice x + bits ν) =
      4 * bil C x x + 4 * bil C x (bits ν) + bil C (bits ν) (bits ν) := by
    calc
      _ = 4 * bil C x x + 2 * bil C x (bits ν) + 2 * bil C (bits ν) x +
          bil C (bits ν) (bits ν) := by
        unfold bil
        simp only [mul_sum,← sum_add_distrib]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        simp only [Pi.add_apply,twice]
        ring
      _ = _ := by rw [bil_symm h (bits ν) x]; ring
  have hl : dot (childLinear C b ν) x = 4 * bil C x (bits ν) + 2 * dot b x := by
    unfold childLinear dot bil
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [add_mul,mul_assoc 4,mul_assoc 2,sum_mul]
    congr 1
    congr 1
    refine sum_congr rfl fun j _ => ?_
    ring
  have hd : dot b (twice x + bits ν) = 2 * dot b x + dot b (bits ν) := by
    unfold dot
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [twice,Pi.add_apply]
    ring
  unfold parent quadratic
  rw [hb,hl,hd]
  ring

theorem split_quadratic (ht : PositiveImag τ) {C : Fin d → Vec d}
    (h : ∀ i j, C i j = C j i) (a b : Vec d) (c : ℝ) :
    series τ a (parent C b c) = ∑ ν : Bits d, series (scale 4 τ)
      (half (a-bits ν)) (quadratic C (childLinear C b ν) (parent C b c (bits ν))) := by
  rw [children ht]
  simp_rw [child_phase h]

end ECSolve.Gaussian.Gram
