import ECSolve.PaperQuotientSplitBall
import ECSolve.PaperConstruct

namespace ECSolve.ShortBox.Lifted.Grid
open Finset
variable {A m V g : ℕ} (l : Level A m)

def tops (V m : ℕ) := (ball V m).image Prod.fst

theorem mem_tops (z : Vec m) : z ∈ tops V m ↔ ∑ i, (z i)^2 ≤ (V:ℤ) := by
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact (sum_le_sum fun i _ => le_add_of_nonneg_right (sq_nonneg (u.2 i))).trans
      ((mem_ball _ _).mp hu)
  · intro h
    exact mem_image.mpr ⟨(z,0),(mem_ball _ _).mpr (by simpa [normSq] using h),rfl⟩

def domain (A : ℕ) (d : Fin m → ℕ) :=
  (ball (cutoff A m) m).filter fun u => ∀ i, d i = 0 → residue A u i = 0

def target (d : Fin m → ℕ) (x : Vec m) : Vec m := fun i => if d i = 0 then 0 else x i

def lower (d : Fin m → ℕ) := fun i => d i - 1

def join (A : ℕ) (d : Fin m → ℕ) (u : Pair m) (z : Vec m) : Vec m :=
  fun i => if d i = 0 then z i else u.1 i + (A:ℤ)*u.2 i + ((A:ℤ)^2+1)*z i

def next (A : ℕ) (d : Fin m → ℕ) (x : Vec m) (u : Pair m) : Vec m :=
  fun i => if d i = 0 then x i else quotient A (target d x) u i

theorem join_eq (d : Fin m → ℕ) (u : Pair m) (hu : u ∈ domain A d) (z x : Vec m) :
    join A d u z = x ↔ u ∈ fiber A (cutoff A m) (label A (target d x)) ∧ z = next A d x u := by
  obtain ⟨hb,hz⟩ := mem_filter.mp hu
  constructor
  · rintro rfl
    constructor
    · apply mem_filter.mpr
      refine ⟨hb,funext fun i => ?_⟩
      by_cases h : d i = 0
      · simp [hz i h,label,target,h]
      change ((u.1 i + (A:ℤ)*u.2 i : ℤ) : ZMod (A^2+1)) = _
      have he : (((A:ℤ)^2+1 : ℤ) : ZMod (A^2+1)) = 0 := by
        exact_mod_cast (ZMod.natCast_self (A^2+1))
      simp only [label,target,h,ite_false,join,Int.cast_add,Int.cast_mul] at *
      rw [he,zero_mul,add_zero]
    · funext i
      by_cases h : d i = 0
      · simp [next,join,h]
      simp only [next,quotient,target,join,h,ite_false,add_sub_cancel_left]
      rw [Int.mul_ediv_cancel_left _ (by positivity : ((A:ℤ)^2+1) ≠ 0)]
  · rintro ⟨hf,rfl⟩
    funext i
    by_cases h : d i = 0
    · simp [join,next,h]
    simpa [join,next,h,target] using (digit _ _ hf i).symm

variable {R : Type*} [CommRing R]

def enumerate (V : ℕ) : ℕ → (Fin m → ℕ) → (Vec m → R) → R
  | 0, _, F => ∑ z ∈ tops V m, F z
  | g+1, d, F => ∑ u ∈ domain A d,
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

def Covers (A V : ℕ) (d : Fin m → ℕ) (x : Vec m) :=
  ∀ z, (∀ i, Chain A (cutoff A m) (d i) (x i) (z i)) → z ∈ tops V m

theorem point (d : Fin m → ℕ) (x : Vec m) (r : R) (hd : ∀ i, d i ≤ g)
    (hx : Covers A V d x) :
    enumerate l V g d (fun y => if y = x then r else 0) = (l.D:R)^g * r := by
  induction g generalizing d x with
  | zero =>
    have h : x ∈ tops V m := hx x fun i => by rw [Nat.eq_zero_of_le_zero (hd i)]; exact .stop _
    simp [enumerate,h]
  | succ g ih =>
    let s := fiber A (cutoff A m) (label A (target d x))
    have hs : s ⊆ domain A d := by
      intro u hu
      obtain ⟨hb,he⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hb,fun i hi => by simp [he,label,target,hi]⟩
    rw [enumerate,← sum_subset hs]
    · have hm : ∑ u ∈ s, (l.weight (index (cutoff A m) u) : R) = (l.D:R) := by
        rw [← Int.cast_sum,show ∑ u ∈ s, l.weight (index (cutoff A m) u) = (l.D:ℤ) from l.mass _,Int.cast_natCast]
      rw [pow_succ',mul_assoc]
      conv_rhs => lhs; rw [← hm]
      rw [sum_mul]
      refine sum_congr rfl fun u hu => congrArg (_ * ·) ?_
      simp only [Function.comp_def,join_eq d u (hs hu),show u ∈ fiber A (cutoff A m)
        (label A (target d x)) from hu,true_and]
      apply ih _ _ (fun i => by unfold lower; have := hd i; omega)
      intro z hz
      apply hx
      intro i
      have he := hz i
      by_cases h : d i = 0
      · simpa [lower,next,h] using he
      · simp only [next,h,ite_false] at he
        have ht := Chain.step (target d x) u i hu (le_refl _) he
        simpa [lower,next,target,h,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)] using ht
    · intro u hu hn
      simp only [Function.comp_def,join_eq d u hu,show u ∉ fiber A (cutoff A m)
        (label A (target d x)) from hn,false_and,ite_false,zero,mul_zero]

theorem assemble (d : Fin m → ℕ) (hd : ∀ i, d i ≤ g) (S : Finset (Vec m)) (F : Vec m → R)
    (hs : ∀ x, F x ≠ 0 → x ∈ S) (hc : ∀ x, F x ≠ 0 → Covers A V d x) :
    enumerate l V g d F = (l.D:R)^g * ∑ x ∈ S, F x := by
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
    ((enumerate l V g d F / (l.D:ℤ)^g : ℤ) : R) = ∑ x ∈ S, (F x:R) := by
  rw [assemble l d hd S F hs hc,Int.mul_ediv_cancel_left _ (by
    have := l.pos
    positivity),Int.cast_sum]

theorem covers_of_bound {D : ℕ} (ha : 0 < A) (d : Fin m → ℕ) (x : Vec m)
    (hx : ∀ i, (x i).natAbs ≤ (A^2+1)^(d i)*D) :
    Covers A (m*(D+carry A (cutoff A m))^2) d x := by
  intro z hz
  rw [mem_tops]
  apply (top_ball ha hz hx).trans
  simp [topRadius,Nat.mul_div_cancel_left _ (by positivity : 0 < (A^2+1)^(d _))]

end ECSolve.ShortBox.Lifted.Grid
