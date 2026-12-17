import ECSolve.PaperQuotientSplitFlat

namespace ECSolve.ShortBox.Lifted.Grid.Free
open Finset
variable {A m V g : ℕ} (l : Level A m)

def labels (A : ℕ) (d : Fin m → ℕ) (x : Vec m) :=
  Fintype.piFinset (fun i => if d i = 0 then univ else {label A x i})

def extra (d : Fin m → ℕ) := #{i | d i = 0}

def good (A : ℕ) (d : Fin m → ℕ) (x : Vec m) :=
  (ball (cutoff A m) m).filter fun u => residue A u ∈ labels A d x

theorem good_mass (d : Fin m → ℕ) (x : Vec m) :
    ∑ u ∈ good A d x, l.weight (index (cutoff A m) u) =
      (((A^2+1)^extra d * l.D:ℕ):ℤ) := by
  have hs : ∀ u ∈ good A d x, residue A u ∈ labels A d x := fun _ h => (mem_filter.mp h).2
  rw [← sum_fiberwise_of_maps_to hs]
  have hf (y) (hy : y ∈ labels A d x) :
      {u ∈ good A d x | residue A u = y} = fiber A (cutoff A m) y := by
    ext u
    simp only [good,mem_filter,fiber]
    grind
  have hc : (labels A d x).card = (A^2+1)^extra d := by
    rw [labels,Fintype.card_piFinset]
    simp only [apply_ite Finset.card,card_univ,ZMod.card,card_singleton]
    rw [prod_ite]
    simp [extra]
  calc
    _ = ∑ _ ∈ labels A d x, (l.D:ℤ) := sum_congr rfl fun y hy => by rw [hf y hy]; exact l.mass y
    _ = _ := by simp [hc]

def fill (A : ℕ) (d : Fin m → ℕ) (x : Vec m) (u : Pair m) : Vec m :=
  fun i => if d i = 0 then u.1 i + (A:ℤ)*u.2 i else x i

theorem fiber_good (d : Fin m → ℕ) (x : Vec m) {u : Pair m} (hu : u ∈ good A d x) :
    u ∈ fiber A (cutoff A m) (label A (fill A d x u)) := by
  obtain ⟨hb,hr⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨hb,funext fun i => ?_⟩
  have he := Fintype.mem_piFinset.mp hr i
  by_cases h : d i = 0
  · simp [residue,label,fill,h]
  simpa [fill,label,h] using he

def rest (A : ℕ) (d : Fin m → ℕ) (x : Vec m) (u : Pair m) :=
  fun i => if d i = 0 then x i else quotient A (fill A d x u) u i

theorem iff_join (d : Fin m → ℕ) (u : Pair m) (hu : u ∈ ball (cutoff A m) m) (z x : Vec m) :
    join A d u z = x ↔ u ∈ good A d x ∧ z = rest A d x u := by
  constructor
  · rintro rfl
    constructor
    · refine mem_filter.mpr ⟨hu,Fintype.mem_piFinset.mpr fun i => ?_⟩
      by_cases h : d i = 0
      · simp [h]
      simp only [h,ite_false,mem_singleton]
      change ((u.1 i + (A:ℤ)*u.2 i : ℤ) : ZMod (A^2+1)) = _
      have he : (((A:ℤ)^2+1 : ℤ) : ZMod (A^2+1)) = 0 := by
        exact_mod_cast (ZMod.natCast_self (A^2+1))
      simp only [label,h,ite_false,join,Int.cast_add,Int.cast_mul] at *
      rw [he,zero_mul,add_zero]
    · funext i
      by_cases h : d i = 0
      · simp [rest,join,h]
      simp only [rest,quotient,fill,join,h,ite_false,add_sub_cancel_left]
      rw [Int.mul_ediv_cancel_left _ (by positivity : ((A:ℤ)^2+1) ≠ 0)]
  · rintro ⟨hf,rfl⟩
    funext i
    by_cases h : d i = 0
    · simp [join,rest,h]
    simpa [join,rest,h,fill] using (digit _ _ (fiber_good d x hf) i).symm

def count : ℕ → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | g+1,d => extra d + count g (lower d)

def mass (l : Level A m) (g : ℕ) (d : Fin m → ℕ) := l.D^g * (A^2+1)^count g d

theorem mass_pos (d : Fin m → ℕ) : 0 < mass l g d := by
  have := l.pos
  unfold mass
  positivity
variable {R : Type*} [CommRing R]

def enumerate (V : ℕ) : ℕ → (Fin m → ℕ) → (Vec m → R) → R
  | 0, _, F => ∑ z ∈ tops V m, F z
  | g+1, d, F => ∑ u ∈ ball (cutoff A m) m,
      (l.weight (index (cutoff A m) u) : R) *
        enumerate V g (lower d) (F ∘ join A d u)

theorem interchange (d : Fin m → ℕ) {ι : Type*} (s : Finset ι) (F : ι → Vec m → R) :
    enumerate l V g d (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, enumerate l V g d (F i) := by
  induction g generalizing d F with
  | zero => simp only [enumerate]; rw [sum_comm]
  | succ g ih =>
    simp only [enumerate]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_sum, ← ih (lower d) (fun i => F i ∘ join A d u)]
    rfl

@[simp] theorem zero (d : Fin m → ℕ) : enumerate l V g d (fun _ => (0:R)) = 0 := by
  induction g generalizing d <;> simp [enumerate,Function.comp_def, *]

theorem point (d : Fin m → ℕ) (x : Vec m) (r : R) (hd : ∀ i, d i ≤ g)
    (hx : Covers A V d x) :
    enumerate l V g d (fun y => if y = x then r else 0) = (mass l g d:R) * r := by
  induction g generalizing d x with
  | zero =>
    have h : x ∈ tops V m := hx x fun i => by rw [Nat.eq_zero_of_le_zero (hd i)]; exact .stop _
    simp [enumerate,h,mass,count]
  | succ g ih =>
    let s := good A d x
    have hs : s ⊆ ball (cutoff A m) m := fun u hu => (mem_filter.mp hu).1
    rw [enumerate,← sum_subset hs]
    · have hm : ∑ u ∈ s, (l.weight (index (cutoff A m) u) : R) = (((A^2+1)^extra d*l.D:ℕ):R) := by
        rw [← Int.cast_sum,good_mass l d x,Int.cast_natCast]
      have he : mass l (g+1) d = (A^2+1)^extra d*l.D * mass l g (lower d) := by
        simp only [mass,count,pow_add,pow_succ]
        ring
      rw [he,Nat.cast_mul,mul_assoc,← hm,sum_mul]
      refine sum_congr rfl fun u hu => congrArg (_ * ·) ?_
      simp only [Function.comp_def,iff_join d u (hs hu),show u ∈ good A d x
        from hu,true_and]
      apply ih _ _ (fun i => by unfold lower; have := hd i; omega)
      intro z hz
      apply hx
      intro i
      have he := hz i
      by_cases h : d i = 0
      · simpa [lower,rest,h] using he
      · simp only [rest,h,ite_false] at he
        have ht := Chain.step (fill A d x u) u i (fiber_good d x hu) (le_refl _) he
        simpa [lower,rest,fill,h,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)] using ht
    · intro u hu hn
      simp only [Function.comp_def,iff_join d u hu,show u ∉ good A d x
        from hn,false_and,ite_false,zero,mul_zero]

theorem assemble (d : Fin m → ℕ) (hd : ∀ i, d i ≤ g) (S : Finset (Vec m)) (F : Vec m → R)
    (hs : ∀ x, F x ≠ 0 → x ∈ S) (hc : ∀ x, F x ≠ 0 → Covers A V d x) :
    enumerate l V g d F = (mass l g d:R) * ∑ x ∈ S, F x := by
  let f (x y : Vec m) := if y = x then F x else 0
  have he : F = fun y => ∑ x ∈ S, f x y := by
    funext y
    by_cases h : F y = 0
    · simp [f,h]
    · simp [f,hs y h]
  conv_lhs => rw [he]
  rw [interchange,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : F x = 0
  · simp [f,h]
  exact point l d x _ hd (hc x h)

theorem exact_sum (d : Fin m → ℕ) (hd : ∀ i, d i ≤ g) (S : Finset (Vec m)) (F : Vec m → ℤ)
    (hs : ∀ x, F x ≠ 0 → x ∈ S) (hc : ∀ x, F x ≠ 0 → Covers A V d x) :
    ((enumerate l V g d F / (mass l g d:ℤ) : ℤ) : R) = ∑ x ∈ S, (F x:R) := by
  rw [assemble l d hd S F hs hc,Int.mul_ediv_cancel_left _ (by
    have := mass_pos (g := g) l d
    positivity),Int.cast_sum]

def space (A V : ℕ) : (g : ℕ) → (Fin m → ℕ) → Finset (Point m g)
  | 0, _ => (tops V m).image fun z => (0,z)
  | g+1, d => (ball (cutoff A m) m ×ˢ space A V g (lower d)).image cons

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
    | zero => simpa [cons] using (mem_ball _ _).mp hl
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
    have he := (iff_join d u hl w x).mp rfl
    have hq := congrFun he.2 i
    change Chain A _ _ (w i) (z.2 i) at ht
    change Chain A _ _ (x i) (z.2 i)
    by_cases h : d i = 0
    · rw [show x i = w i by simp [x,join,h],h]
      simpa [lower,h] using ht
    simp only [rest,h,ite_false] at hq
    rw [hq] at ht
    have hc := Chain.step _ u i (fiber_good d x he.1) (le_refl _) ht
    simpa [fill,h,lower,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)] using hc

theorem output_bound {d : Fin m → ℕ} {p : Point m g} (hp : p ∈ space A V g d)
    (hd : ∀ i, d i ≤ g) (ha : 0 < A) (i : Fin m) :
    (output A d p i).natAbs ≤ (A^2+1)^d i * (V.sqrt + carry A (cutoff A m)) :=
  from_ball ha (chain hp hd) (coordinates hp).2 i

theorem cross_bound {d : Fin m → ℕ} {p : Point m (2*g)} (hp : p ∈ space A V (2*g) d)
    (hd : ∀ i, d i ≤ 2*g) (ha : 0 < A) (i j : Fin m) (he : d i + d j ≤ 2*g) :
    (output A d p i * output A d p j).natAbs ≤
      ((A^2+1)^g)^2 * (V.sqrt + carry A (cutoff A m))^2 :=
  product_bound ha (chain hp hd) (coordinates hp).2 i j he

theorem mem_space {d : Fin m → ℕ} {p : Point m g} :
    p ∈ space A V g d ↔ (∀ j, normSq (p.1 j) ≤ (cutoff A m:ℤ)) ∧ ∑ i, (p.2 i)^2 ≤ (V:ℤ) := by
  refine ⟨coordinates,?_⟩
  rintro ⟨h,hz⟩
  induction g generalizing d with
  | zero =>
    rw [space]
    exact mem_image.mpr ⟨p.2,(mem_tops _).mpr hz,Prod.ext (funext fun i => Fin.elim0 i) rfl⟩
  | succ g ih =>
    rw [space]
    refine mem_image.mpr ⟨(p.1 0,tail p),mem_product.mpr ⟨(mem_ball _ _).mpr (h 0),
      ih (fun j => h j.succ) hz⟩,?_⟩
    exact Prod.ext (funext fun i => by cases i using Fin.cases <;> simp [cons,tail]) rfl

end ECSolve.ShortBox.Lifted.Grid.Free
