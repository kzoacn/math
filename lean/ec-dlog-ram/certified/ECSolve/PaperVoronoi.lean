import Mathlib.Algebra.Order.Field.Rat
import ECSolve.PaperLift

/-! Integral Voronoi tests and the packing bound in Appendix A.2.
Vectors are lattice coefficients. A target is represented by twice its
inner product with the lattice basis, allowing targets off the span. -/
namespace ECSolve.Voronoi
open ShortBox Finset
variable {m : ℕ}

structure Metric (m : ℕ) where
  B : Vec m →+ Vec m →+ ℤ
  symm : ∀ x y, B x y = B y x
  pos : ∀ x, x ≠ 0 → 0 < B x x

namespace Metric
variable (g : Metric m)

def q (w : Vec m) := g.B w w

theorem nonneg (w : Vec m) : 0 ≤ g.q w := by
  by_cases h : w = 0
  · simp [h,q]
  exact (g.pos w h).le

def Covers (S : Finset (Vec m)) : Prop :=
  ∀ w, ∃ v, (v = 0 ∨ (v ∈ S ∧ -v ∈ S)) ∧ g.q v ≤ g.q w ∧
    ∃ b, w - v = b + b

theorem testScaled (c : ℤ) (hc : 0 < c) (S : Finset (Vec m)) (hs : g.Covers S) (f : Vec m →+ ℤ)
    (h : ∀ w ∈ S, f w ≤ c*g.q w) (w : Vec m) : f w ≤ c*g.q w := by
  induction w using WellFounded.induction (measure (fun z => (g.q z).toNat)).wf with
  | h w ih =>
    by_cases hw : w = 0
    · simp [hw,q]
    obtain ⟨v,hv,hq,b,hb⟩ := hs w
    by_cases he : w = v ∨ w = -v
    · rcases hv with rfl|hv
      · simp at he
        contradiction
      · rcases he with rfl|rfl
        · exact h _ hv.1
        · exact h _ hv.2
    let a := w-b
    have ha : a+b = w := sub_add_cancel _ _
    have hv' : a-b = v := by unfold a; rw [← sub_add_eq_sub_sub,hb.symm,sub_sub_cancel]
    have hu : a ≠ 0 := by
      intro e
      apply he
      right
      rw [← ha, ← hv', e]
      simp
    have ht : b ≠ 0 := by
      intro e
      apply he
      left
      rw [← ha, ← hv', e]
      simp
    have hp : g.q (a+b) + g.q (a-b) = 2*g.q a + 2*g.q b := by
      simp only [q, map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply]
      ring
    rw [ha,hv'] at hp
    have pa : 0 < g.q a := g.pos _ hu
    have pb : 0 < g.q b := g.pos _ ht
    have ia := ih a (show (g.q a).toNat < (g.q w).toNat by omega)
    have ib := ih b (show (g.q b).toNat < (g.q w).toNat by omega)
    have hf : f w = f a + f b := by rw [← ha, map_add]
    have hab : g.q a + g.q b ≤ g.q w := by omega
    linarith [mul_le_mul_of_nonneg_left hab hc.le]

theorem test (S : Finset (Vec m)) (hs : g.Covers S) (f : Vec m →+ ℤ)
    (h : ∀ w ∈ S, f w ≤ g.q w) (w : Vec m) : f w ≤ g.q w := by
  simpa using g.testScaled 1 (by decide) S hs f (by simpa) w

def score (f : Vec m →+ ℤ) (x : Vec m) := f - (g.B x + g.B x)

def cell2 (f : Vec m →+ ℤ) (x : Vec m) : Prop :=
  ∀ w, g.score f x w ≤ 2*g.q w

theorem packing (f : Vec m →+ ℤ) {x y : Vec m} (hx : g.cell2 f x)
    (hy : g.cell2 f y) (b : Vec m) (he : x-y = b+b+b) : x = y := by
  by_cases h : b = 0
  · rw [h,zero_add,zero_add] at he
    exact sub_eq_zero.mp he
  have h₁ := hx (-b)
  have h₂ := hy b
  have h₃ := DFunLike.congr_fun (congrArg g.B he) b
  have h₄ := g.pos b h
  simp only [score,q,map_neg,map_add,map_sub,AddMonoidHom.sub_apply,
    AddMonoidHom.add_apply, AddMonoidHom.neg_apply, neg_neg] at h₁ h₂ h₃
  omega

theorem cell_count (f : Vec m →+ ℤ) (S : Finset (Vec m)) (hs : ∀ x ∈ S, g.cell2 f x) :
    S.card ≤ 3^m := by
  let code := fun x : Vec m => fun i => (⟨(x i % 3).toNat, by omega⟩ : Fin 3)
  have hi : Set.InjOn code ↑S := by
    intro x hx y hy he
    apply g.packing f (hs x hx) (hs y hy) (fun i => (x i-y i)/3)
    funext i
    have h := congrArg Fin.val (congrFun he i)
    simp only [code, Pi.sub_apply, Pi.add_apply] at h ⊢
    omega
  simpa using (card_le_univ (S.image code)).trans_eq (by
    simp : Fintype.card (Fin m → Fin 3) = 3^m) |>.trans' (card_image_of_injOn hi).symm.le

def cost (f : Vec m →+ ℤ) (x : Vec m) := g.q x - f x

theorem decrease (f : Vec m →+ ℤ) (x v : Vec m) (hv : g.q v < g.score f x v) :
    g.cost f (x+v) < g.cost f x := by
  simp only [cost,score,q,map_add,AddMonoidHom.add_apply,AddMonoidHom.sub_apply] at hv ⊢
  linarith [g.symm x v]

theorem closest (f : Vec m →+ ℤ) (x : Vec m) (S : Finset (Vec m)) (hs : g.Covers S)
    (h : ∀ w ∈ S, g.score f x w ≤ g.q w) (y : Vec m) : g.cost f x ≤ g.cost f y := by
  have hy := g.test S hs _ h (y-x)
  simp only [cost,score,q,map_sub,AddMonoidHom.add_apply,AddMonoidHom.sub_apply] at hy ⊢
  linarith [g.symm x y]

def Best (s : Vec m →+ ℤ) (v : Vec m) (S : Finset (Vec m)) :=
  g.q v < s v ∧ ∀ w ∈ S, g.q v * s w ≤ s v * g.q w

theorem preserve (f : Vec m →+ ℤ) (x v : Vec m) (S : Finset (Vec m))
    (hs : g.Covers S) (hx : g.cell2 f x) (h : g.Best (g.score f x) v S) :
    g.cell2 f (x+v) := by
  let s := g.score f x
  have hv : g.q v < s v := h.1
  have hp : 0 < s v := (g.nonneg v).trans_lt hv
  have hv' : 0 < g.q v := by
    apply g.pos
    intro he
    simp [he,q] at hv
  have bound : ∀ w, g.q v * s w ≤ s v * g.q w := by
    simpa only [zsmul_eq_mul, Int.cast_id, AddMonoidHom.smul_apply] using
      g.testScaled (s v) hp S hs (g.q v • s) (by
        simpa only [zsmul_eq_mul, Int.cast_id, AddMonoidHom.smul_apply] using h.2)
  intro w
  have eq : g.score f (x+v) w = s w - 2*g.B v w := by
    simp only [s,score,map_add,AddMonoidHom.add_apply,AddMonoidHom.sub_apply]
    ring
  rw [eq]
  by_cases hb : 0 ≤ g.B v w
  · have : s w ≤ 2*g.q w := hx w
    omega
  have he : g.q (w+v) = g.q w + g.q v + 2*g.B v w := by
    simp only [q,map_add,AddMonoidHom.add_apply]
    linarith [g.symm v w]
  have hu := bound (w+v)
  rw [map_add,he] at hu
  have ht : s v ≤ 2*g.q v := hx v
  apply le_of_mul_le_mul_left _ hv'
  nlinarith [mul_le_mul_of_nonneg_right ht (g.nonneg w),
    mul_le_mul_of_nonpos_right hv.le (le_of_not_ge hb)]

theorem exists_best (s : Vec m →+ ℤ) (S : Finset (Vec m))
    (h : ¬ ∀ w ∈ S, s w ≤ g.q w) : ∃ v ∈ S, g.Best s v S := by
  push Not at h
  obtain ⟨u,hu,he⟩ := h
  let T := S.filter fun v => g.q v < s v
  have pos (v) (hv : v ∈ T) : 0 < g.q v := by
    apply g.pos
    intro hz
    have := (mem_filter.mp hv).2
    simp [hz,q] at this
  obtain ⟨v,hv,hmax⟩ := T.exists_max_image (fun v => (s v : ℚ)/g.q v)
    ⟨u,mem_filter.mpr ⟨hu,he⟩⟩
  have ht := (mem_filter.mp hv).2
  refine ⟨v,(mem_filter.mp hv).1,ht,fun w hw => ?_⟩
  by_cases h' : g.q w < s w
  · have hw' : w ∈ T := mem_filter.mpr ⟨hw,h'⟩
    have hh := (div_le_div_iff₀ (by exact_mod_cast pos w hw' : (0:ℚ) < g.q w)
      (by exact_mod_cast pos v hv : (0:ℚ) < g.q v)).mp (hmax w hw')
    rw [mul_comm]
    exact_mod_cast hh
  · exact (mul_le_mul_of_nonneg_left (le_of_not_gt h') (g.nonneg v)).trans
      (mul_le_mul_of_nonneg_right ht.le (g.nonneg w))

instance (s : Vec m →+ ℤ) (v : Vec m) (S : Finset (Vec m)) :
    Decidable (g.Best s v S) := by unfold Best; infer_instance

def pick (s : Vec m →+ ℤ) (L : List (Vec m)) :=
  L.find? fun v => decide (g.Best s v L.toFinset)

theorem pick_spec (s : Vec m →+ ℤ) (L : List (Vec m)) :
    match g.pick s L with
    | none => ∀ w ∈ L.toFinset, s w ≤ g.q w
    | some v => g.Best s v L.toFinset := by
  unfold pick
  split
  next h =>
    by_contra hn
    obtain ⟨v,hv,hb⟩ := g.exists_best s _ hn
    have := List.find?_eq_none.mp h v (List.mem_toFinset.mp hv)
    simp [hb] at this
  next v h => simpa using List.find?_some h

def descend (f : Vec m →+ ℤ) (L : List (Vec m)) : ℕ → Vec m → Vec m
  | 0, x => x
  | n+1, x =>
    match g.pick (g.score f x) L with
    | none => x
    | some v => descend f L n (x+v)

theorem descent_bound (f : Vec m →+ ℤ) (L : List (Vec m)) (hs : g.Covers L.toFinset)
    (n : ℕ) (x : Vec m) (hx : g.cell2 f x)
    (bad : ¬ ∀ y, g.cost f (g.descend f L n x) ≤ g.cost f y) :
    ∃ S : Finset (Vec m), S.card = n+1 ∧
      ∀ z ∈ S, g.cell2 f z ∧ g.cost f z ≤ g.cost f x := by
  induction n generalizing x with
  | zero => exact ⟨{x},by simp,by simpa⟩
  | succ n ih =>
    have h := g.pick_spec (g.score f x) L
    rw [descend] at bad
    cases he : g.pick (g.score f x) L with
    | none =>
      rw [he] at h bad
      exact False.elim (bad (g.closest f x _ hs h))
    | some v =>
      rw [he] at h bad
      have hb : g.Best (g.score f x) v L.toFinset := h
      have hd := g.decrease f x v hb.1
      obtain ⟨S,hc,hu⟩ := ih _ (g.preserve f x v _ hs hx hb) bad
      have hn : x ∉ S := fun hh => hd.not_ge (hu x hh).2
      refine ⟨insert x S, by rw [card_insert_of_notMem hn,hc], fun z hz => ?_⟩
      rcases mem_insert.mp hz with rfl|hz
      · exact ⟨hx,le_rfl⟩
      exact ⟨(hu z hz).1,(hu z hz).2.trans hd.le⟩

theorem descend_correct (f : Vec m →+ ℤ) (L : List (Vec m)) (hs : g.Covers L.toFinset)
    (x : Vec m) (hx : g.cell2 f x) :
    ∀ y, g.cost f (g.descend f L (3^m) x) ≤ g.cost f y := by
  by_contra bad
  obtain ⟨S,hc,hu⟩ := g.descent_bound f L hs _ x hx bad
  have := g.cell_count f S fun z hz => (hu z hz).1
  omega

end Metric
end ECSolve.Voronoi
