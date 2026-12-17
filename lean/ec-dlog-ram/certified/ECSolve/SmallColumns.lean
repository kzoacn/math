import ECSolve.BlockHeight
import ECSolve.FamilyFrame
import ECSolve.QuotientHalveCommon

/-!
# The complete short-index bound for a family of columns

Only the destination must have a safe difference for each pair of axes.
The chosen index pivots may disappear on auxiliary branches.
-/

noncomputable section
namespace ECSolve.Family.Data
open ECIdentity.Uniqueness Height Finset

variable {ι K : Type*} [Field K] [LinearOrder ι] [Fintype ι]
    (D : Data ι K)

abbrev dst (ι K : Type*) [Field K] : Project.Ring ι K →+* K := RingHom.fst _ _

theorem anchor_height : Anchor D.vars (dst ι K) D.frame :=
  ⟨D.poly_a,D.poly_r,D.poly_s,D.F.ha⟩

theorem axis_value (i : ι) : D.frame.W (axis i) = 1 := by
  by_cases hi : i = D.o
  · rw [hi];exact D.frame.one
  exact (D.marked hi).1

omit [Fintype ι] in
theorem safe_x (hx : Function.Injective D.x) {i : ι} (hi : i ≠ D.o) :
    dst ι K (D.X i) ≠ 0 :=
  fun he => hi (hx ((show D.x i = 0 from he).trans D.x0.symm))

theorem axis_row (hx : Function.Injective D.x) {i : ι} (hi : i ≠ D.o) :
    Row D.vars (dst ι K) D.frame (axis i) := by
  have h := D.marked hi
  have hp := D.safe_x hx hi
  have hy : Poly D.vars 2 (D.vars.y i) := Poly.ord i
  constructor
  · intro k hk
    rcases (show k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 by omega) with
      rfl|rfl|rfl|rfl|rfl
    · rw [show axis i+(-2:ℤ) • D.frame.e = axis i-D.frame.e-D.frame.e by abel,
        D.minus_two hi]
      have t := (hy.neg.sub (D.poly_r.mul (D.poly_x i))).sub (D.poly_a.mono (by decide))
      exact Bdd.poly ((D.poly_a.mul t).mono (by decide))
    · rw [show axis i+(-1:ℤ) • D.frame.e = axis i-D.frame.e by abel,h.minus]
      exact Bdd.poly ((D.poly_x i).neg.mono (by decide))
    · rw [zero_zsmul,add_zero,h.1];exact Bdd.one
    · rw [one_zsmul,h.2.1];exact Bdd.one
    rw [show axis i+(2:ℤ) • D.frame.e = axis i+D.frame.e+D.frame.e by abel]
    refine ⟨D.X i^2,?_,((D.poly_x i).pow 2).mono (by decide),?_⟩
    · rw [map_pow];exact pow_ne_zero _ hp
    rw [mul_comm,h.plus_two]
    exact (D.poly_a.mul hy).mono (by decide)
  intro k hk
  rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl|rfl|rfl
  · rw [show axis i+(-1:ℤ) • D.frame.e = axis i-D.frame.e by abel,h.minus,map_neg]
    exact neg_ne_zero.mpr hp
  · rw [zero_zsmul,add_zero,h.1,map_one];exact one_ne_zero
  rw [one_zsmul,h.2.1,map_one];exact one_ne_zero

structure Positions : Prop where
  distinct : Function.Injective D.x
  pair : ∀ i j, i ≠ j → D.F.W (axis i + axis j) = 1
  escape : ∀ v, D.F.W v ≠ 0 ∨ D.F.W (v + axis D.o) ≠ 0
  escape₂ : ∀ v, D.F.W v ≠ 0 ∨ D.F.W (v + 2 • axis D.o) ≠ 0

variable {D} (H : D.Positions)

namespace Positions
include H

theorem axis_pair {i j : ι} (hij : i ≠ j) :
    D.frame.W (axis i + axis j) = 1 :=
  Prod.ext (H.pair _ _ hij) (funext fun ε => (D.path ε).two_axes (D.seed ε) hij)

theorem axis_diff {i j : ι} (hij : i ≠ j) :
    D.frame.W (axis i - axis j) = D.X j - D.X i := by
  have he := D.frame.polar (axis i) (axis j)
  rwa [H.axis_pair hij,one_mul,D.frame_X,D.frame_X,D.axis_value,D.axis_value,one_pow,
    mul_one,mul_one] at he

theorem direct {i j : ι} (hij : i ≠ j) :
    Cross D.vars (dst ι K) D.frame (axis i) (axis j) := by
  unfold Cross
  rw [H.axis_diff hij,map_sub]
  exact ⟨sub_ne_zero.mpr (fun he => hij.symm (H.distinct he)),
    Bdd.poly (((D.poly_x j).sub (D.poly_x i)).mono (by decide))⟩

theorem signed {i j : ι} (hij : i ≠ j) {m n : ℤ}
    (hm : m = 1 ∨ m = -1) (hn : n = 1 ∨ n = -1) :
    Cross D.vars (dst ι K) D.frame (m • axis i) (n • axis j) := by
  rcases hm with rfl|rfl <;> rcases hn with rfl|rfl
  · rw [one_zsmul,one_zsmul]
    exact H.direct hij
  · rw [one_zsmul,neg_zsmul,one_zsmul,Cross,sub_neg_eq_add,H.axis_pair hij,map_one]
    exact ⟨one_ne_zero,Bdd.one⟩
  · rw [one_zsmul,neg_zsmul,one_zsmul,Cross,
      show -axis i-axis j = -(axis i+axis j) by abel,D.frame.odd,H.axis_pair hij,map_neg,map_one]
    exact ⟨neg_ne_zero.mpr one_ne_zero,Bdd.one.neg⟩
  rw [neg_zsmul,one_zsmul,neg_zsmul,one_zsmul,Cross,
    show -axis i- -axis j = axis j-axis i by abel]
  exact H.direct hij.symm

theorem low (v : ι → ℤ) (hv : QuotientHalve.Short D.o v) :
    Bdd D.vars (dst ι K) (cap (4*Fintype.card ι+6)) (D.frame.W v) := by
  let s : Finset ι := univ.filter fun i => i ≠ D.o ∧ v i ≠ 0
  let T := fun i => v i • axis i
  let l := s.toList.map T
  have coeff {i : ι} (hi : i ∈ s) : i ≠ D.o ∧ (v i = 1 ∨ v i = -1) := by
    obtain ⟨_,he,hv'⟩ := mem_filter.mp hi
    have h := hv.1 i he
    exact ⟨he,by omega⟩
  have expand : l.sum + v D.o • D.frame.e = v := by
    rw [show l = s.toList.map T from rfl,Finset.sum_map_toList,D.frame_e]
    funext j
    rw [Pi.add_apply,Finset.sum_apply]
    by_cases hj : j = D.o
    · subst j
      have he : ∑ i ∈ s,T i D.o = 0 := sum_eq_zero fun i hi => by
        simp [T,axis,Pi.single_eq_of_ne (coeff hi).1.symm]
      rw [he,zero_add]
      simp [axis]
    rw [sum_eq_single j]
    · simp [axis,Pi.single_eq_of_ne hj]
    · intro i _ h
      simp [axis,Pi.single_eq_of_ne h.symm]
    · intro h
      have ht : v j = 0 := by
        by_contra hn
        exact h (mem_filter.mpr ⟨mem_univ _,hj,hn⟩)
      simp [ht]
  have hr : ∀ u ∈ l, Row D.vars (dst ι K) D.frame u := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    obtain ⟨he,h⟩ := coeff (Finset.mem_toList.mp hi)
    have ht := D.axis_row H.distinct he
    rcases h with h|h
    · rw [show T i = axis i by unfold T;rw [h,one_zsmul]];exact ht
    rw [show T i = -axis i by unfold T;rw [h,neg_zsmul,one_zsmul]]
    exact ht.neg
  have hx : l.Pairwise (Cross D.vars (dst ι K) D.frame) := by
    unfold l
    rw [List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp s.nodup_toList).imp_of_mem
      (fun hi hj hij => H.signed hij (coeff (Finset.mem_toList.mp hi)).2
        (coeff (Finset.mem_toList.mp hj)).2)
  have he : Escape (dst ι K) D.frame := H.escape
  have hd := block D.anchor_height he l hr hx (v D.o)
  rw [expand] at hd
  have hl : l.length ≤ Fintype.card ι := by
    rw [show l = s.toList.map T from rfl,List.length_map,Finset.length_toList]
    exact card_le_univ _
  exact hd.mono (cap_mono (by have := hv.2; omega))

end Positions
end ECSolve.Family.Data
