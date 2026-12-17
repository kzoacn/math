import ECSolve.PaperLLLSquareRun

/-! Rational Schur witnesses transfer positivity on unbounded integer
rays to strict positivity on all nonzero real directions. -/
namespace ECSolve.Gaussian.Gram.RatForm.PolyInput
open BinaryEC.Duplication Finset Filter
variable {d : ℕ}
local notation "Pt" => BinaryEC.Duplication.Lattice d

theorem positive_of_rational (A : M d)
    (h : ∀ a : V d, a ≠ 0 → 0 < sqdist (period A) (vec a)) : PositiveImag (period A) := by
  induction d with
  | zero => exact fun _ hx => (hx (Subsingleton.elim _ _)).elim
  | succ d ih =>
    let e : V (d+1) := fun i => if i = 0 then 1 else 0
    have he : e ≠ 0 := fun hz => by simpa [e] using congrFun hz 0
    have hp : 0 < pivot (period A) := by
      have hv : vec e = axis 0 1 := by funext i; simp [e,vec,axis,apply_ite (Rat.cast : ℚ → ℝ)]
      have hh := h e he
      rw [hv,axis_sq] at hh
      simpa [pivot] using hh
    apply (LLL.positive_iff A).mp
    rw [LLL.positive,materialMatrix_eq,Bool.and_eq_true,decide_eq_true_eq,LLL.positive_iff]
    refine ⟨?_,ih _ ?_⟩
    · simpa [pivotQ,pivot,period] using hp
    intro a ha
    let x : V (d+1) := Fin.cons (-(∑ i, coeffQ A i * a i)) a
    have hx : x ≠ 0 := by
      intro hz
      exact ha (funext fun i => congrFun hz i.succ)
    have hr : rest (vec x) = vec a := rfl
    have hh := h x hx
    rw [pivot_split _ hp,hr,coeff_eq,schur_eq] at hh
    have hz : vec x 0 + dot (vec (coeffQ A)) (vec a) = 0 := by simp [vec,x,dot]
    simpa [hz] using hh

theorem scale_sq (A : M d) (a : Vec d) (s : ℝ) :
    sqdist (period A) (fun i => a i * s) = sqdist (period A) a * s^2 := by
  simp only [sqdist,sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable (X : PolyInput d)

theorem G_eq (x : Vec d) :
    X.G x = sqdist (period X.A) x + dot (vec X.b) x + X.c := by
  simp [G,parent,bil,axes,sqdist,period,vec]

theorem positive_of_summable
    (hs : Summable fun x : Pt => ‖decay (X.G (embed x))‖) :
    PositiveImag (period X.A) := by
  apply positive_of_rational
  intro a ha
  let f : ℕ → Pt := fun n i => cleared a i * n
  have hi : Function.Injective f := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    change a i ≠ 0 at hi
    have hc : cleared a i ≠ 0 := by
      have hd := denom_pos a
      intro hz
      have := cleared_eq a i
      rw [hz,Int.cast_zero] at this
      exact (mul_ne_zero (by exact_mod_cast hi) (by positivity)) this.symm
    intro n m h
    have he : cleared a i * (n:ℤ) = cleared a i * (m:ℤ) := congrFun h i
    exact_mod_cast mul_left_cancel₀ hc he
  have hg (g : ℕ → Pt) (h : Function.Injective g) :
      ∀ᶠ n in atTop, (X.c:ℝ) < X.G (embed (g n)) := by
    have ht := (hs.comp_injective h).tendsto_atTop_zero
    filter_upwards [ht.eventually (gt_mem_nhds (Real.exp_pos (-Real.pi * X.c)))] with n hn
    change ‖decay (X.G (embed (g n)))‖ < _ at hn
    rw [decay_norm,Real.exp_lt_exp] at hn
    by_contra! he
    exact hn.not_ge (mul_le_mul_of_nonpos_left he (by linarith [Real.pi_pos]))
  obtain ⟨n,h1,h2⟩ := ((hg f hi).and
    (hg (fun n => -f n) (fun _ _ he => hi (neg_injective he)))).exists
  rw [G_eq] at h1
  rw [G_eq,embed_neg,sqdist_neg,show dot (vec X.b) (-embed (f n)) =
    -dot (vec X.b) (embed (f n)) by simp [dot]] at h2
  have he : embed (f n) = fun i => vec a i * ((denom a:ℝ) * n) := by
    funext i
    simp [embed,f,vec,cleared_eq,mul_assoc]
  have hx : 0 < sqdist (period X.A) (embed (f n)) := by linarith
  rw [he,scale_sq] at hx
  exact pos_of_mul_pos_left hx (sq_nonneg _)

theorem shift_expansion (x : Vec d) (i : Fin d) :
    ∃ L : ℝ, ∀ t : ℝ, X.G (x+axis i t) =
      X.G x + t*L + t^2*(X.A i i:ℝ) := by
  let u := axis i 1
  let B := axes X.A
  refine ⟨bil B x u + bil B u x + dot (vec X.b) u,fun t => ?_⟩
  have he (j) : axis i t j = t * u j := by simp [axis,u,mul_ite]
  have hb : bil B (x+axis i t) (x+axis i t) = bil B x x +
      t*(bil B x u + bil B u x) + t^2*bil B u u := by
    simp only [bil,Pi.add_apply,he,mul_add,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  have hd : dot (vec X.b) (x+axis i t) = dot (vec X.b) x + t*dot (vec X.b) u := by
    simp only [dot,Pi.add_apply,he,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hu : bil B u u = X.A i i := by simp [bil,B,axes,vec,u,axis,mul_ite]
  change bil B _ _ + _ + _ = bil B x x + dot (vec X.b) x + X.c + _ + _
  rw [hb,hd,hu]
  ring

theorem round_one (ht : PositiveImag (period X.A)) (x : Vec d) (i : Fin d) :
    ∃ y : Vec d, (∃ z : ℤ, y i = z) ∧ (∀ j, j ≠ i → y j = x j) ∧
      X.G y ≤ X.G x + X.A i i / 4 := by
  obtain ⟨L,hl⟩ := X.shift_expansion x i
  let a := x i - ⌊x i⌋
  have ha : 0 ≤ a := sub_nonneg.mpr (Int.floor_le _)
  have hb : a ≤ 1 := by unfold a; linarith [Int.lt_floor_add_one (x i)]
  have hu : 0 ≤ (X.A i i:ℝ) := by
    have hm := ht.nonneg (axis i 1)
    rw [axis_sq] at hm
    simpa [period] using hm
  have he (t : ℝ) (j) (h : j ≠ i) : (x+axis i t) j = x j := by simp [axis,h]
  by_cases h : X.G (x+axis i (-a)) ≤ X.G x + X.A i i / 4
  · exact ⟨_,⟨⌊x i⌋,by simp [axis]; unfold a; ring⟩,he _,h⟩
  refine ⟨x+axis i (1-a),⟨⌊x i⌋+1,?_⟩,he _,?_⟩
  · simp [axis]
    unfold a
    ring
  have hh := mul_le_mul_of_nonneg_left (not_le.mp h).le (sub_nonneg.mpr hb)
  have hp : 0 < a := lt_of_le_of_ne ha (by intro hz; apply h; rw [hl,← hz]; linarith)
  apply le_of_mul_le_mul_left _ hp
  rw [hl] at hh ⊢
  linarith [mul_nonneg (sq_nonneg (a-1/2)) hu]

theorem round_all (ht : PositiveImag (period X.A)) (x : Vec d) (s : Finset (Fin d)) :
    ∃ y : Vec d, (∀ i ∈ s, ∃ z : ℤ, y i = z) ∧
      X.G y ≤ X.G x + ∑ i ∈ s, (X.A i i:ℝ) / 4 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,hz,hy⟩ := ih
    obtain ⟨z,he,hk,hg⟩ := X.round_one ht y i
    refine ⟨z,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact he
      rw [hk j (by rintro rfl; contradiction)]
      exact hz j h
    rw [sum_insert hi]
    linarith

def guard := ∑ i, X.A i i / 4

theorem guard_nonneg (ht : PositiveImag (period X.A))
    (hg : ∀ z : Pt, 0 ≤ X.G (embed z)) (x : Vec d) :
    0 ≤ X.G x + X.guard := by
  obtain ⟨y,he,hy⟩ := X.round_all ht x univ
  choose z hz using fun i => he i (mem_univ _)
  rw [show y = embed z from funext hz] at hy
  simpa [guard] using (hg z).trans hy

end ECSolve.Gaussian.Gram.RatForm.PolyInput
