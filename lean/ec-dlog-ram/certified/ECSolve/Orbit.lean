import ECSolve.Chord
import ECIdentity.Division
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

/-!
# A Ward net gives a homomorphism to the actual point group

A second adjacent abscissa resolves the sign ambiguity. To use secants
at all indices we translate off a set of at most ten exceptions. The
assumptions involve only the support of generators, nonsingularity of the
reconstructed points and the first ten steps of one distinguished direction.
-/

noncomputable section

namespace ECSolve
open WeierstrassCurve.Affine Finset

section Shift
variable {G : Type*} [AddCommGroup G]

def Long (p : G) : Prop := ∀ i : ℕ, 0 < i → i ≤ 10 → i • p ≠ 0

theorem Long.separate {p : G} (hp : Long p) {i j : ℕ} (hi : i ≤ 10) (hj : j ≤ 10)
    (h : i • p = j • p) : i = j := by
  rcases lt_trichotomy i j with h'|h'|h'
  · have ht := hp (j-i) (by omega) (by omega)
    rw [sub_nsmul p h'.le, h, add_neg_cancel] at ht
    contradiction
  · exact h'
  have ht := hp (i-j) (by omega) (by omega)
  rw [sub_nsmul p h'.le, h, add_neg_cancel] at ht
  contradiction

def Free (p a b : G) : Prop := a ≠ 0 ∧ a ≠ p ∧ a ≠ -p ∧ a ≠ b ∧ a ≠ -b

theorem Long.move {p : G} (hp : Long p) (a b : G) :
    ∃ n : ℕ, n ≤ 10 ∧ Free p (a+n • p) b ∧ Free p (a+n • p+p) b := by
  classical
  let bad : Finset G := {0,p,-p,b,-b}
  have hc : bad.card ≤ 5 := by
    have h₁ := card_insert_le b ({-b} : Finset G)
    have h₂ := card_insert_le (-p) ({b,-b} : Finset G)
    have h₃ := card_insert_le p ({-p,b,-b} : Finset G)
    have h₄ := card_insert_le (0:G) ({p,-p,b,-b} : Finset G)
    rw [card_singleton] at h₁
    unfold bad
    omega
  let both := bad ∪ bad.image (· - p)
  have hbc : both.card ≤ 10 :=
    (card_union_le _ _).trans ((Nat.add_le_add hc (card_image_le.trans hc)).trans le_rfl)
  have hin : Set.InjOn (fun i : ℕ => a+i • p) (↑(range 11) : Set ℕ) := by
    intro i hi j hj h
    simp only [mem_coe, mem_range] at hi hj
    exact hp.separate (by omega) (by omega) (add_left_cancel h)
  have hn : ¬ (range 11).image (fun i : ℕ => a+i • p) ⊆ both := by
    intro hs
    have h := (card_le_card hs).trans hbc
    rw [card_image_of_injOn hin, card_range] at h
    omega
  obtain ⟨_,hm,hnm⟩ := not_subset.mp hn
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
  have h := not_or.mp (mt mem_union.mpr hnm)
  have h' : a+n • p+p ∉ bad := fun ht =>
    h.2 (mem_image.mpr ⟨_,ht,add_sub_cancel_right _ _⟩)
  exact ⟨n,Nat.le_of_lt_succ (mem_range.mp hn), by simpa [bad, Free] using h.1,
    by simpa [bad, Free] using h'⟩

theorem resolve_sign {p a b : G} (hp : p ≠ -p) (h : a = b ∨ a = -b)
    (h' : a+p = b+p ∨ a+p = -(b+p)) : a = b := by
  rcases h' with h'|h'
  · exact add_right_cancel h'
  rcases h with h|h
  · exact h
  rw [h,neg_add] at h'
  exact False.elim (hp (add_left_cancel h'))

end Shift

namespace Frame
variable {A K : Type*} [AddCommGroup A] [Field K] [DecidableEq K] (F : Frame A K)
  (reg : F.Regular) (sp : F.Spans)

theorem base_point : F.point reg F.e = F.base := by
  simpa only [zero_add, F.point_zero reg F.origin] using F.step reg 0 F.active_zero

theorem long_of_entries (h : ∀ i : ℕ, 0 < i → i ≤ 10 → F.W (i • F.e) ≠ 0)
    (reg : F.Regular) (sp : F.Spans) : Long F.base := by
  intro i hi ht he
  apply h i hi ht
  apply (F.point_eq_zero reg _).mp
  simpa only [zero_add, F.point_zero reg F.origin, he] using F.translate reg sp 0 i

theorem ordinary {u : A} (hu : F.point reg u ≠ 0) (hu₁ : F.point reg u ≠ F.base)
    (hu₂ : F.point reg u ≠ -F.base) : F.W u ≠ 0 ∧ F.x u ≠ 0 := by
  have hw := mt (F.point_eq_zero reg _).mpr hu
  refine ⟨hw, ?_⟩
  intro h
  apply (not_or.mpr ⟨hu₁,hu₂⟩)
  rw [F.point_affine reg hw, base]
  exact Point.X_eq_iff.mp h

theorem good_sum (u v : A) (hu : Free F.base (F.point reg u) (F.point reg v))
    (hv : F.W v ≠ 0) (hx : F.x v ≠ 0) :
    F.point reg (u+v) = F.point reg u + F.point reg v ∨
    F.point reg (u+v) = -(F.point reg u + F.point reg v) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hu
  obtain ⟨hw,hx'⟩ := F.ordinary reg h₁ h₂ h₃
  apply F.sum_pm reg u v hw hv hx' hx
  intro he
  apply (not_or.mpr ⟨h₄,h₅⟩)
  rw [F.point_affine reg hw,F.point_affine reg hv]
  exact Point.X_eq_iff.mp he

include sp in
theorem move (long : Long F.base) (u v : A) :
    ∃ n : ℕ, n ≤ 10 ∧ Free F.base (F.point reg (u+n • F.e)) (F.point reg v) ∧
      Free F.base (F.point reg (u+n • F.e+F.e)) (F.point reg v) := by
  obtain ⟨n,h,k,l⟩ := long.move (F.point reg u) (F.point reg v)
  refine ⟨n,h,?_⟩
  rw [F.step reg _ (F.all_active reg sp _),F.translate reg sp]
  exact ⟨k,l⟩

include sp in
theorem sum_right (long : Long F.base) (u v : A) (hv : F.W v ≠ 0) (hx : F.x v ≠ 0) :
    F.point reg (u+v) = F.point reg u + F.point reg v := by
  obtain ⟨n,_,h,k⟩ := F.move reg sp long u v
  have h₁ := F.good_sum reg _ _ h hv hx
  have h₂ := F.good_sum reg _ _ k hv hx
  rw [add_right_comm _ F.e v, F.step reg _ (F.all_active reg sp _),
    F.step reg _ (F.all_active reg sp _), add_right_comm _ F.base (F.point reg v)] at h₂
  have ht := resolve_sign F.base_ne_neg h₁ h₂
  rw [add_right_comm u _ v,F.translate reg sp,F.translate reg sp,add_right_comm _ _ (F.point reg v)]
    at ht
  exact add_right_cancel ht

include sp in
theorem point_add (long : Long F.base) (u v : A) :
    F.point reg (u+v) = F.point reg u + F.point reg v := by
  obtain ⟨n,_,⟨h₁,h₂,h₃,_,_⟩,_⟩ := F.move reg sp long v u
  obtain ⟨h,k⟩ := F.ordinary reg h₁ h₂ h₃
  have ht := F.sum_right reg sp long u _ h k
  rw [← add_assoc u, F.translate reg sp, F.translate reg sp, ← add_assoc] at ht
  exact add_right_cancel ht

def hom (long : Long F.base) : A →+ F.curve.Point where
  toFun := F.point reg
  map_zero' := F.point_zero reg F.origin
  map_add' := F.point_add reg sp long

theorem kernel (long : Long F.base) (v : A) :
    F.W v = 0 ↔ F.hom reg sp long v = 0 := (F.point_eq_zero reg v).symm

end Frame
end ECSolve
