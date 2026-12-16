import ECSolve.PaperQuotientSplitGrid

namespace ECSolve.ShortBox.Lifted.Grid
open ECIdentity.Joint Finset
variable {A V m g : ℕ} {R : Type*} [CommRing R]

abbrev Point (m g : ℕ) := (Fin g → Pair m) × Vec m
abbrev Axis (m g : ℕ) := (Fin g × Bool × Fin m) ⊕ Fin m

def flat (p : Point m g) : Axis m g → ℤ
  | .inl (j,false,i) => (p.1 j).1 i
  | .inl (j,true,i) => (p.1 j).2 i
  | .inr i => p.2 i

theorem dimension (m g : ℕ) : Fintype.card (Axis m g) = (2*g+1)*m := by
  simp [Axis]
  ring

theorem flat_inj : Function.Injective (flat (m := m) (g := g)) := by
  intro p q e
  exact Prod.ext (funext fun j => Prod.ext (funext fun i => congrFun e (.inl (j,false,i)))
    (funext fun i => congrFun e (.inl (j,true,i)))) (funext fun i => congrFun e (.inr i))

def cons (z : Pair m × Point m g) : Point m (g+1) :=
  (Fin.cons z.1 z.2.1,z.2.2)

def tail (z : Point m (g+1)) : Point m g := (fun j => z.1 j.succ,z.2)

@[simp] theorem tail_cons (z : Pair m × Point m g) : tail (cons z) = z.2 := by
  simp [cons,tail]

theorem cons_inj : Function.Injective (cons (m := m) (g := g)) := by
  intro x y e
  exact Prod.ext (by simpa [cons] using congrArg (fun p => p.1 0) e)
    (by simpa using congrArg tail e)

def space (A V : ℕ) : (g : ℕ) → (Fin m → ℕ) → Finset (Point m g)
  | 0, _ => (tops V m).image fun z => (0,z)
  | g+1, d => (domain A d ×ˢ space A V g (lower d)).image cons

def output (A : ℕ) : {g : ℕ} → (Fin m → ℕ) → Point m g → Vec m
  | 0, _, p => p.2
  | _+1, d, p => join A d (p.1 0) (output A (lower d) (tail p))

def coeff (l : Level A m) : {g : ℕ} → Point m g → ℤ
  | 0, _ => 1
  | _+1, p => l.weight (index (cutoff A m) (p.1 0)) * coeff l (tail p)

theorem flatten (l : Level A m) (d : Fin m → ℕ) (F : Vec m → R) :
    enumerate l V g d F = ∑ p ∈ space A V g d, (coeff l p:R) * F (output A d p) := by
  induction g generalizing d F with
  | zero =>
    rw [enumerate,space,sum_image]
    · simp [output,coeff]
    · exact (Function.Injective.injOn (by intro x y h; exact congrArg Prod.snd h))
  | succ g ih =>
    rw [enumerate,space,sum_image cons_inj.injOn,sum_product]
    refine sum_congr rfl fun u _ => ?_
    rw [ih,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [coeff,output,tail_cons,Function.comp_apply,Int.cast_mul,mul_assoc]
    simp [cons]

theorem affine_aux {Y σ : Type*} {L : Y → σ → ℤ} (p : Y → Point m g)
    (hp : ∀ j, Poly L 1 (fun x => flat (p x) j))
    (A : ℕ) (d : Fin m → ℕ) (i : Fin m) :
    Poly L 1 (fun x => output A d (p x) i) := by
  induction g generalizing d with
  | zero => exact hp (.inr i)
  | succ g ih =>
    have ht (j : Axis m g) : Poly L 1 (fun x => flat (tail (p x)) j) := by
      rcases j with ⟨j,b,k⟩|k
      · cases b
        · exact hp (.inl (j.succ,false,k))
        · exact hp (.inl (j.succ,true,k))
      · exact hp (.inr k)
    have hi := ih (fun x => tail (p x)) ht (lower d)
    simp only [output,join]
    by_cases he : d i = 0
    · simp only [he,ite_true]
      exact hi
    simp only [he,ite_false]
    exact ((hp (.inl (0,false,i))).add ((hp (.inl (0,true,i))).const_mul A)).add
      (hi.const_mul ((A:ℤ)^2+1))

theorem affine (A : ℕ) (d : Fin m → ℕ) (i : Fin m) :
    Poly flat 1 (fun p : Point m g => output A d p i) :=
  affine_aux id (fun j => Poly.coord j) A d i

theorem abs_aux {x : ℤ} {N : ℕ} (h : x^2 ≤ (N:ℤ)) : x.natAbs ≤ N.sqrt := by
  rw [Nat.le_sqrt,← sq,← Int.natAbs_pow,← Int.ofNat_le,Int.natAbs_of_nonneg (sq_nonneg _)]
  exact h

theorem coordinates {d : Fin m → ℕ} {p : Point m g} (hp : p ∈ space A V g d) :
    (∀ j, normSq (p.1 j) ≤ (cutoff A m:ℤ)) ∧ ∑ i, (p.2 i)^2 ≤ (V:ℤ) := by
  induction g generalizing d with
  | zero =>
    rw [space] at hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    exact ⟨fun i => Fin.elim0 i,(mem_tops _).mp hz⟩
  | succ g ih =>
    rw [space] at hp
    obtain ⟨⟨u,z⟩,hu,rfl⟩ := mem_image.mp hp
    obtain ⟨hl,hr⟩ := mem_product.mp hu
    obtain ⟨hh,ht⟩ := ih hr
    refine ⟨fun j => ?_,ht⟩
    cases j using Fin.cases with
    | zero => simpa [cons] using (mem_ball _ _).mp (mem_filter.mp hl).1
    | succ j => simpa [cons] using hh j

theorem coord_bound {d : Fin m → ℕ} {p : Point m g} (hp : p ∈ space A V g d)
    (j : Axis m g) : (flat p j).natAbs ≤ max (cutoff A m).sqrt V.sqrt := by
  obtain ⟨h₁,h₂⟩ := coordinates hp
  rcases j with ⟨j,b,i⟩ | i
  · apply le_max_of_le_left
    apply abs_aux
    have he := (single_le_sum (f := fun k => ((p.1 j).1 k)^2 + ((p.1 j).2 k)^2)
      (fun k _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ i)).trans (h₁ j)
    cases b
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans he
    · exact (le_add_of_nonneg_left (sq_nonneg _)).trans he
  · exact le_max_of_le_right (abs_aux ((single_le_sum (f := fun j => (p.2 j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans h₂))

theorem chain {d : Fin m → ℕ} {p : Point m g} (hp : p ∈ space A V g d)
    (hd : ∀ i, d i ≤ g) (i : Fin m) :
    Chain A (cutoff A m) (d i) (output A d p i) (p.2 i) := by
  induction g generalizing d with
  | zero =>
    rw [Nat.eq_zero_of_le_zero (hd i)]
    exact .stop _
  | succ g ih =>
    rw [space] at hp
    obtain ⟨⟨u,z⟩,hu,rfl⟩ := mem_image.mp hp
    obtain ⟨hl,hr⟩ := mem_product.mp hu
    have ht := ih hr (fun j => by unfold lower; have := hd j; omega)
    let w := output A (lower d) z
    let x := join A d u w
    have he := (join_eq d u hl w x).mp rfl
    have hq := congrFun he.2 i
    change Chain A _ _ (w i) (z.2 i) at ht
    change Chain A _ _ (x i) (z.2 i)
    by_cases h : d i = 0
    · rw [show x i = w i by simp [x,join,h],h]
      simpa [lower,h] using ht
    simp only [next,h,ite_false] at hq
    rw [hq] at ht
    have hc := Chain.step _ u i he.1 (le_refl _) ht
    simpa [target,h,lower,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)] using hc

theorem output_bound {d : Fin m → ℕ} {p : Point m g} (hp : p ∈ space A V g d)
    (hd : ∀ i, d i ≤ g) (ha : 0 < A) (i : Fin m) :
    (output A d p i).natAbs ≤ (A^2+1)^d i * (V.sqrt + carry A (cutoff A m)) :=
  from_ball ha (chain hp hd) (coordinates hp).2 i

theorem cross_bound {d : Fin m → ℕ} {p : Point m (2*g)} (hp : p ∈ space A V (2*g) d)
    (hd : ∀ i, d i ≤ 2*g) (ha : 0 < A) (i j : Fin m) (he : d i + d j ≤ 2*g) :
    (output A d p i * output A d p j).natAbs ≤
      ((A^2+1)^g)^2 * (V.sqrt + carry A (cutoff A m))^2 :=
  product_bound ha (chain hp hd) (coordinates hp).2 i j he

theorem low_quadratic (j : Fin g) :
    Poly flat 2 (fun p : Point m g => normSq (p.1 j)) := by
  simp only [normSq,sq]
  apply Poly.sum
  intro i
  have hf := Poly.coord (L := flat (m := m) (g := g)) (.inl (j,false,i))
  have ht := Poly.coord (L := flat (m := m) (g := g)) (.inl (j,true,i))
  exact (hf.mul hf).add (ht.mul ht)

theorem top_quadratic :
    Poly flat 2 (fun p : Point m g => ∑ i, (p.2 i)^2) := by
  simp only [sq]
  apply Poly.sum
  intro i
  have he := Poly.coord (L := flat (m := m) (g := g)) (.inr i)
  exact he.mul he

end ECSolve.ShortBox.Lifted.Grid
