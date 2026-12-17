import ECSolve.PaperUniformizerCoeffGrid

namespace ECSolve.FineDigits.Newton.Formula
open ECIdentity Joint ExplicitPowers Scales
variable {n m a w : ℕ} {ι : Type*}

def total : List (Formula n) → Formula n
  | [] => lit 0
  | u::us => add u (total us)

theorem total_eval (x : Fin n → ℤ) (l : List (Formula n)) :
    eval x (total l) = (l.map (eval x)).sum := by
  induction l <;> simp_all [total,eval]

theorem total_weight (l : List (Formula n)) (h : ∀ u ∈ l, u.weight ≤ w) :
    (total l).weight ≤ 1+l.length*(w+1) := by
  induction l with
  | nil => simp [total,weight]
  | cons u l ih =>
    rw [total,weight,List.length_cons,Nat.succ_mul]
    simp only [List.forall_mem_cons] at h
    have := ih h.2
    omega

def sigma (e : Fin m ≃ ι) (f : ι → Formula n) := total (List.ofFn (fun i => f (e i)))

theorem sigma_eval [Fintype ι] (x : Fin n → ℤ) (e : Fin m ≃ ι) (f : ι → Formula n) :
    eval x (sigma e f) = ∑ i, eval x (f i) := by
  rw [sigma,total_eval,List.map_ofFn,Fin.sum_ofFn]
  exact Equiv.sum_comp e (fun i => eval x (f i))

def sumWeight (m w : ℕ) := 1+m*(w+1)

theorem sigma_weight (e : Fin m ≃ ι) (f : ι → Formula n) (h : ∀ i, (f i).weight ≤ w) :
    (sigma e f).weight ≤ sumWeight m w := by
  unfold sigma sumWeight
  apply (total_weight _ (w := w) ?_).trans
  · simp
  · intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    exact h _

def choose (u : Formula n) := half (mul u (sub u (lit 1)))

def diag (e : Fin m ≃ ι) (v : ι → Formula n) (i : ι) :=
  sub (mul (lit 2) (mul (v i) (v i))) (mul (v i) (sigma e v))

variable [LinearOrder ι]

def pair (v : ι → Formula n) (i j : ι) :=
  if i < j then mul (v i) (v j) else lit 0

def scale (e : Fin m ≃ ι) (v : ι → Formula n) :=
  add (sigma e (diag e v)) (sigma e fun i => sigma e (pair v i))

def scaleWeight (m w : ℕ) :=
  sumWeight m (3*w+sumWeight m w+6) + sumWeight m (sumWeight m (2*w+1)) + 1

omit [LinearOrder ι] in
theorem diag_weight (e : Fin m ≃ ι) (v : ι → Formula n) (hv : ∀ i, (v i).weight ≤ w) (i : ι) :
    (diag e v i).weight ≤ 3*w+sumWeight m w+6 := by
  have := sigma_weight e v hv
  have := And.intro this (hv i)
  simp [diag,weight]
  omega

theorem pair_weight (v : ι → Formula n) (hv : ∀ i, (v i).weight ≤ w) (i j : ι) :
    (pair v i j).weight ≤ 2*w+1 := by
  have := And.intro (hv i) (hv j)
  unfold pair
  split <;> simp [weight]; omega

theorem scale_weight (e : Fin m ≃ ι) (v : ι → Formula n) (hv : ∀ i, (v i).weight ≤ w) :
    (scale e v).weight ≤ scaleWeight m w := by
  exact Nat.add_le_add_right (Nat.add_le_add (sigma_weight _ _ (diag_weight e v hv))
    (sigma_weight _ _ (fun i => sigma_weight _ _ (pair_weight v hv i)))) _

section
variable [Fintype ι]

omit [LinearOrder ι] in
theorem diag_eval (x : Fin n → ℤ) (e : Fin m ≃ ι) (v : ι → Formula n) (i : ι) :
    eval x (diag e v i) = Scales.A (fun j => eval x (v j)) i := by
  simp only [diag,eval,Scales.A,sigma_eval,pow_two]

omit [Fintype ι] in
theorem pair_eval (x : Fin n → ℤ) (v : ι → Formula n) (i j : ι) :
    eval x (pair v i j) = Scales.B (fun k => eval x (v k)) i j := by
  simp only [pair,Scales.B]
  split <;> rfl

theorem scale_eval (x : Fin n → ℤ) (e : Fin m ≃ ι) (v : ι → Formula n) :
    eval x (scale e v) = Scales.D (fun j => eval x (v j)) := by
  simp only [scale,eval,Scales.D,sigma_eval,diag_eval,pair_eval]
end

def ordinary (e : Fin m ≃ ι) (v : ι → Formula n) (l : Formula n) : Tag ι a → Formula n
  | .inl i => if i.val = 0 then l else if i.val = 1 then sub (scale e v) (lit 1) else lit 0
  | .inr (.inl i) => add (choose (v i)) (mul (v i) l)
  | .inr (.inr (.inl i)) => sub (lit 0) (diag e v i)
  | .inr (.inr (.inr (.inl (i,j)))) => sub (lit 0) (pair v i j)
  | .inr (.inr (.inr (.inr _))) => lit 0

def quotient (e : Fin m ≃ ι) (v : ι → Formula n) (b : ℕ) (s z : Formula n) : Tag ι a → Formula n
  | .inl i => if i.val = 0 then s else if i.val = 1 then
      mul (sub (mul (lit b) (lit b)) (lit 1)) (scale e v) else lit (-1)
  | .inr (.inl i) => add (sub (choose (mul (lit b) (v i))) (choose (v i))) (mul (v i) z)
  | .inr (.inr (.inl i)) => mul (sub (lit 1) (mul (lit b) (lit b))) (diag e v i)
  | .inr (.inr (.inr (.inl (i,j)))) => mul (sub (lit 1) (mul (lit b) (lit b))) (pair v i j)
  | .inr (.inr (.inr (.inr _))) => lit 0

theorem ordinary_eval [Fintype ι] (x : Fin n → ℤ) (e : Fin m ≃ ι) (v : ι → Formula n)
    (l : Formula n) (t : Tag ι a) :
    eval x (ordinary e v l t) = ordinaryE (fun i => eval x (v i)) (eval x l) t := by
  rcases t with i|i|i|⟨i,j⟩|i <;>
    simp [ordinary,ordinaryE,apply_ite (eval x),choose,chooseTwo,eval,scale_eval,diag_eval,pair_eval]

theorem quotient_eval [Fintype ι] (x : Fin n → ℤ) (e : Fin m ≃ ι) (v : ι → Formula n)
    (b : ℕ) (s z : Formula n) (t : Tag ι a) :
    eval x (quotient e v b s z t) =
      Sum.elim (fun i : Fin 3 => if i.val = 0 then eval x s else if i.val = 1 then
        ((b:ℤ)^2-1)*Scales.D (fun j => eval x (v j)) else -1)
      (Sum.elim (fun i => chooseTwo ((b:ℤ)*eval x (v i)) - chooseTwo (eval x (v i)) +
        eval x (v i)*eval x z)
      (Sum.elim (fun i => (1-(b:ℤ)^2)*Scales.A (fun j => eval x (v j)) i)
      (Sum.elim (fun r => (1-(b:ℤ)^2)*Scales.B (fun j => eval x (v j)) r.1 r.2)
        (fun _ => 0)))) t := by
  rcases t with i|i|i|⟨i,j⟩|i <;>
    simp [quotient,apply_ite (eval x),choose,chooseTwo,eval,scale_eval,diag_eval,pair_eval,pow_two]

def tagWeight (m w : ℕ) := scaleWeight m w + sumWeight m w + 8*w + 20

theorem ordinary_weight (e : Fin m ≃ ι) (v : ι → Formula n) (l : Formula n)
    (hv : ∀ i, (v i).weight ≤ w) (hl : l.weight ≤ w) (t : Tag ι a) :
    (ordinary e v l t).weight ≤ tagWeight m w := by
  unfold tagWeight
  rcases t with i|i|i|⟨i,j⟩|i
  · have := scale_weight e v hv
    simp only [ordinary]
    split_ifs <;> simp [weight] <;> omega
  · have := hv i
    simp [ordinary,choose,weight]
    omega
  · have := diag_weight e v hv i
    simp [ordinary,weight]
    omega
  · have := pair_weight v hv i j
    simp [ordinary,weight]
    omega
  · simp [ordinary,weight]

theorem quotient_weight (e : Fin m ≃ ι) (v : ι → Formula n) (b : ℕ) (s z : Formula n)
    (hv : ∀ i, (v i).weight ≤ w) (hb : b.log2 ≤ w) (hs : s.weight ≤ w) (hz : z.weight ≤ w)
    (t : Tag ι a) : (quotient e v b s z t).weight ≤ tagWeight m w := by
  unfold tagWeight
  rcases t with i|i|i|⟨i,j⟩|i
  · have := scale_weight e v hv
    simp only [quotient]
    split_ifs <;> simp [weight] <;> omega
  · have := hv i
    simp [quotient,choose,weight]
    omega
  · have := diag_weight e v hv i
    simp [quotient,weight]
    omega
  · have := pair_weight v hv i j
    simp [quotient,weight]
    omega
  · simp [quotient,weight]

end ECSolve.FineDigits.Newton.Formula
