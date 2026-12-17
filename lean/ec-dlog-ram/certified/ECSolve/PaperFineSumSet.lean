import ECSolve.PaperFineBoundedForms

/-! Recovery from arbitrary finite sets of fine digit words. -/
noncomputable section
namespace ECSolve.FineDigits
open Finset ECIdentity Digits Height
open Degree (Cleared)
attribute [local instance] Pullback.colOrder
variable {K R ι : Type*} [Field K] [CommRing R] {B a Y d L : ℕ}
    {ha : 0 < a} {h : Col a → ℕ} {w : Word Y d} {v : Pullback.Forms B a}

theorem BoundedForms.term_cleared {V : Vars ι K R} {D : R} {U : Edge.Values R a}
    {E : WeierstrassCurve R} {e : Col a → ℤ}
    (p : Degree.Bounds V D L B U E e) (hY : Odd Y)
    (hv : BoundedForms ha h w v)
    (z : Word B a) {j : ℕ} (hj : j < (schedule w).length) :
    Cleared V D (L+1) (Degree.exponent Y d) (term w U.W U.C v z j) := by
  have hD := p.denominator.mono (Nat.le_succ _)
  have hq (m u : ℕ) (hm : Admissible w m u) :
      ∑ i, |v m u z i| ≤ Pullback.Hbound B a := (hv _ _ hm).2.2 z
  have hm : Admissible w (endpoint w (j+1) + endpoint w j) 2 :=
    Or.inr (Or.inl ⟨j,rfl,rfl⟩)
  have hs (i) : Admissible w (endpoint w i) 1 := Or.inl ⟨i,rfl,rfl⟩
  obtain ⟨hh,hk⟩ := quotient_admissible hj
  have h₁ := (p.regular (hq _ _ hh) (piece_bound hj).2.1).mono hD
    ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left (piece_bound hj).2.2.1.le 2))
  have h₂ := Cleared.prod (s := range (piece w j).2)
    (e := fun _ => Y^2) (f := fun k => U.C Y (v (Y^k) 0 z))
    (fun k h => (p.regular (hq _ _ (hk k h)) hY).mono hD (Nat.sub_le _ _))
  have h₃ := p.net (hq _ _ hm)
  have h₄ := Cleared.prod (s := Telescope.rest (schedule w).length j)
    (e := fun _ => 1*2) (f := fun i => U.W (v (endpoint w i) 1 z)^2)
    (fun i _ => (p.net (hq _ _ (hs i))).pow 2)
  apply (((h₁.mul h₂).mul h₃).mul h₄).mono hD
  simp only [Degree.exponent,sum_const,smul_eq_mul,one_mul]
  have hm₁ : 1 + (range (piece w j).2).card ≤ d := by
    rw [piece_eq hj,card_range]
    exact quotient_count _ hj
  have hm₂ := Nat.mul_le_mul_right (Y^2) hm₁
  rw [add_mul,one_mul] at hm₂
  have hm₃ := ordinary_count w hj
  omega

def sumSet (U : Edge.Values R a) (w : Word Y d) (v : Pullback.Forms B a)
    (S : Finset (Word B a)) :=
  ∑ j ∈ range (schedule w).length, ∑ z ∈ S,
    term w U.W U.C v z j * Pullback.evaluate U.c (external w v z j)

def heightSet (T : Family.Data (Col a) K) (c : Pullback.Label (Col a) → Kˣ)
    (w : Word Y d) (v : Pullback.Forms B a) (S : Finset (Word B a)) : Degree.Product a K :=
  ∑ j ∈ range (schedule w).length, ∑ z ∈ S,
    term w T.frame.W (Division.regular T.frame.curve T.frame.W T.frame.e 0) v z j *
      T.vars.C (Pullback.evaluate c (external w v z j))

theorem recoverable_set {T : Family.Data (Col a) K} (ht : T.Positions)
    (hY : Odd Y) (hv : BoundedForms ha h w v)
    (c : Pullback.Label (Col a) → Kˣ) (S : Finset (Word B a)) :
    Degree.System.Recoverable T.y₀ T.Y (order Y d B a) (heightSet T c w v S) := by
  have h := T.common ht (Degree.radius B a+1) (Nat.succ_pos _)
  rw [column_count] at h
  obtain ⟨D,hD,hl,hw⟩ := h
  let U := Degree.data T (fun _ => 1)
  have ctl : Degree.Bounds T.vars D (Degree.netBudget B a) B U T.frame.curve T.frame.e := by
    refine ⟨hl,Degree.frame_curve T.poly_a T.poly_r T.poly_s,?_,hw,fun _ _ _ => rfl,?_⟩
    · rw [T.frame_e]
      exact @Degree.axis_bound (Col a) (Pullback.colOrder a).toDecidableEq T.o
    · intro i z
      exact Degree.external T.vars 1 z
  let n := Degree.exponent Y d
  refine ⟨D^n,?_, (ctl.denominator.mono (Nat.le_succ _)).pow n,?_⟩
  · change Degree.dest (D^n) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ hD
  change Cleared T.vars D (Degree.netBudget B a+1) n _
  rw [heightSet]
  apply Cleared.sum
  intro j hj
  apply Cleared.sum
  intro z _
  exact (BoundedForms.term_cleared ctl hY hv z (mem_range.mp hj)).mul_const (Poly.const _)

open TateAddition
theorem map_sumSet {R' : Type*} [CommRing R'] {σ : R →+* R'}
    {U : Edge.Values R a} {U' : Edge.Values R' a} (p : Degree.Maps σ U U')
    (w : Word Y d) (hY : Odd Y) (v : Pullback.Forms B a) (S : Finset (Word B a)) :
    σ (sumSet U w v S) = sumSet U' w v S := by
  simp only [sumSet,map_sum]
  refine sum_congr rfl fun j hj => sum_congr rfl fun z _ => ?_
  have ho := (piece_bound (mem_range.mp hj)).2.1
  have hc : unitMap σ ∘ U.c = U'.c := funext p.external
  simp only [term,map_mul,map_prod,map_pow,p.ordinary,p.quotient _ hY,p.quotient _ ho,
    eval_map,hc]

variable (T : Family.Data (Col a) K) (c : Edge.Label a → Kˣ)
    (w : Word Y d) (v : Pullback.Forms B a) (S : Finset (Word B a))

theorem heightSet_eq : heightSet T c w v S = sumSet (Degree.data T c) w v S := by
  simp only [heightSet,sumSet,eval_map]
  rfl

theorem destination_set (hY : Odd Y) :
    (heightSet T c w v S).1 = sumSet (Degree.values T.F c) w v S := by
  rw [heightSet_eq]
  exact map_sumSet (Degree.dest_maps T c) w hY v S

theorem branch_set (hY : Odd Y) (ε : Degree.Signs a) :
    (heightSet T c w v S).2 ε = sumSet (Degree.pathData T c ε) w v S := by
  rw [heightSet_eq]
  exact map_sumSet (Degree.branch_maps T c ε) w hY v S

end ECSolve.FineDigits
