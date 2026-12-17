import ECSolve.GaussState

/-!
# Integer plan dimensions and rational unit-cube coordinates

All comparisons used to choose a rectangle are integer comparisons.
The same rational functions give the initial center at the reference
point and at the integration nodes.
-/

namespace ECSolve.Gauss
open BinaryEC BinaryEC.Smoothing BinaryEC.ThetaPoisson BinaryEC.Poisson Matrix

variable {d : ℕ} {K : Ax d → ℕ}

def ceilRoot (P : ℕ) : ℕ :=
  if P = 0 then 0 else (P-1).sqrt+1

theorem ceilRoot_eq (P : ℕ) : ceilRoot P = Smoothing.radius P := by
  rw [ceilRoot,Smoothing.radius]
  split
  next h => simp [h]
  next h =>
    symm
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _),Nat.succ_sub_one,Real.sqrt_le_iff]
    have hl : (P-1).sqrt * (P-1).sqrt < P := by
      have := Nat.sqrt_le (P-1)
      omega
    have hu : P ≤ ((P-1).sqrt+1)*((P-1).sqrt+1) := by
      have := Nat.lt_succ_sqrt (P-1)
      rw [Nat.succ_eq_add_one] at this
      omega
    refine ⟨?_,by positivity,?_⟩
    · rw [Real.lt_sqrt (by positivity),pow_two]
      exact_mod_cast hl
    · rw [pow_two]
      exact_mod_cast hu

def depths (P : ℕ) (b : Ax d → ℕ) : Ax d → ℕ :=
  vec fun i => Nat.clog 2 (4 * ceilRoot P * b i)

theorem depths_eq (P : ℕ) (b : Ax d → ℕ) : depths P b = depth P b := by
  rw [depths,vec_eq,ceilRoot_eq]
  rfl

def delta (P r : ℕ) : ℕ := (P/r).sqrt

theorem delta_eq (P : ℕ) {r : ℕ} (hr : 0 < r) :
    (delta P r:ℝ) = spacing P r := by
  rw [spacing]
  congr 1
  apply eq_of_forall_le_iff
  intro n
  rw [delta,Nat.le_sqrt,Nat.le_div_iff_mul_le hr,
    Nat.le_floor_iff (by positivity),Real.le_sqrt (by positivity) (by positivity),
    le_div_iff₀ (by positivity),pow_two]
  norm_cast

def tiles (P : ℕ) (c : Plan K) : Finset (Indices (Ax d)) :=
  let Δ := delta P (Fintype.card (Ax d))
  (Fintype.piFinset (choices c)).filter fun v => (∑ j, (Δ * v j)^2) ≤ 1024*P

theorem tiles_eq (P : ℕ) (c : Plan K) : tiles P c = rectangles P c := by
  ext v
  simp only [tiles,rectangles,Finset.mem_filter,upperSq,← delta_eq P Fintype.card_pos]
  norm_cast

abbrev SampleQ (d : ℕ) := Ax d × Bool → ℚ

noncomputable def liftSample (x : SampleQ d) : Input (Ax d) := fun j => (x j:ℝ)

@[simp] theorem liftSample_zero : liftSample (0 : SampleQ d) = 0 := by
  funext j
  simp [liftSample]

def stretchQ (Δ n : ℕ) (x : ℚ) : ℚ :=
  (Δ:ℚ)*((n:ℚ)-1)+(Δ:ℚ)*x

theorem stretch_val (Δ n : ℕ) (x : ℚ) :
    (stretchQ Δ n x:ℝ) = stretch Δ n x := by
  simp [stretchQ,stretch]

def fineQ (Δ : ℕ) (c : Plan K) (v : Indices (Ax d)) (b : Bool)
    (x : SampleQ d) (i : Ax d) : ℚ :=
  if (c i).isSome then stretchQ Δ (v (i,b)) (x (i,b)) else 0

theorem fine_val (Δ : ℕ) (c : Plan K) (v : Indices (Ax d)) (b : Bool)
    (x : SampleQ d) :
    lift (fineQ Δ c v b x) = fineAxis Δ c v b (liftSample x) := by
  funext i
  by_cases h : (c i).isSome <;>
    simp [fineQ,fineAxis,h,lift,liftSample,stretch_val]

def gaussianQ (Δ : ℕ) (c : Plan K) (v : Indices (Ax d)) (x : SampleQ d) : ℚ :=
  (∑ i, (fineQ Δ c v true x i + fineQ Δ c v false x i)^2)/3

theorem gaussian_val (Δ : ℕ) (c : Plan K) (v : Indices (Ax d)) (x : SampleQ d) :
    (gaussianQ Δ c v x:ℝ) =
      ThetaPoisson.fine (fineAxis Δ c v true (liftSample x))
        (fineAxis Δ c v false (liftSample x)) := by
  rw [← fine_val,← fine_val]
  simp [gaussianQ,ThetaPoisson.fine,lift]

def signZ (b : Bool) : ℤ := if b then 1 else -1

theorem signZ_eq (b : Bool) : (signZ b:ℝ) = Smoothing.sign b := by
  cases b <;> simp [signZ,Smoothing.sign]

def centersQ (a : Ax d → ℤ) (b : Ax d → ℕ) (Δ : ℕ)
    (c : Plan K) (v : Indices (Ax d)) (x : SampleQ d) (i : Ax d) : ℚ :=
  let m := (a i:ℚ) + 1/2
  match c i with
  | none => m + (b i:ℚ)*x (i,true)
  | some (k,s,t) =>
    (if s then m else m+b i) + (signZ t:ℚ)*((b i:ℚ)/2^(k.val+1))*
      stretchQ Δ (v (i,true)) (x (i,true))

theorem centers_val (a : Ax d → ℤ) (b : Ax d → ℕ) (Δ : ℕ)
    (c : Plan K) (v : Indices (Ax d)) (x : SampleQ d) :
    lift (centersQ a b Δ c v x) = centers a b Δ c v (liftSample x) := by
  funext i
  unfold lift centersQ centers param
  cases hc : c i with
  | none =>
    simp [centre,pairMap,pack,liftSample,left,Smoothing.mid,lengthReal]
  | some v' =>
    rcases v' with ⟨k,s,t⟩
    cases s <;> simp [centre,endpoint,pairMap,pack,liftSample,left,Smoothing.mid,lengthReal,
      width,signZ_eq,stretch_val]

def params (A : ZMat d) (m : ℕ) (a : Ax d → ℤ) (b : Ax d → ℕ) (l : Ax d → ℚ)
    (path : List (Move d)) (Δ : ℕ) (c : Plan K) (v : Indices (Ax d)) (x : SampleQ d) :=
  push path (QPoint.start (Table.first A m b (codes c)) l (centersQ a b Δ c v x))

theorem params_val (A : ZMat d) (m : ℕ) (a : Ax d → ℤ) (b : Ax d → ℕ) (l : Ax d → ℚ)
    {path : List (Move d)} (hp : ∀ q ∈ path, q.Valid) (Δ : ℕ)
    (c : Plan K) (v : Indices (Ax d)) (x : SampleQ d) :
    QPoint.value (params A m a b l path Δ c v x) =
      action path (startState (initial A m b (codes c)) (lift l)
        (centers a b Δ c v (liftSample x))) := by
  rw [params,push_val hp,QPoint.start_val,Table.first_val,centers_val]

def integrand (T : Table d) (p : SampleQ d → QPoint d) (Δ : ℕ) (c : Plan K)
    (v : Indices (Ax d)) (y : Ax d → ℤ) (x : SampleQ d) : Cq :=
  QPoint.exponentAt T (p 0) (p x) y (gaussianQ Δ c v x)

theorem integrand_val (T : Table d) {p : SampleQ d → QPoint d}
    {F : Input (Ax d) → State (Ax d)} (hp : ∀ x, (p x).value = F (liftSample x))
    (Δ : ℕ) (c : Plan K) (v : Indices (Ax d)) (y : Ax d → ℤ) (x : SampleQ d) :
    Cq.value (integrand T p Δ c v y x) = siteExponent (Table.value T) F
      (fineAxis Δ c v true) (fineAxis Δ c v false) y (liftSample x) := by
  rw [integrand,QPoint.exponent_val,hp,hp,liftSample_zero,gaussian_val]
  rfl

end ECSolve.Gauss
