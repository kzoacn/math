import ECSolve.PaperFineExponent
import ECSolve.TightDegreeControl

/-! The endpoint multiplier affects only the number of copies of the
common denominator. The height of that denominator uses fine digits. -/
noncomputable section
namespace ECSolve.FineDigits
open Finset ECIdentity Digits Height
open Degree (Cleared)
attribute [local instance] Pullback.colOrder
variable {K R ι : Type*} [Field K] [CommRing R] {B a Y d L : ℕ}
    {ha : 0 < a} {h : Col a → ℕ} {w : Word Y d} {v : Pullback.Forms B a}

theorem term_cleared {V : Vars ι K R} {D : R} {U : Edge.Values R a}
    {E : WeierstrassCurve R} {e : Col a → ℤ}
    (p : Degree.Bounds V D L B U E e) (hY : Odd Y)
    (hv : ∀ m u, Admissible w m u → Represents ha h m u (v m u))
    (z : Word B a) {j : ℕ} (hj : j < (schedule w).length) :
    Cleared V D (L+1) (Degree.exponent Y d) (term w U.W U.C v z j) := by
  have hD := p.denominator.mono (Nat.le_succ _)
  have hq (m u : ℕ) (hm : Admissible w m u) :
      ∑ i, |v m u z i| ≤ Pullback.Hbound B a := (hv _ _ hm).2.2.1 z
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

def order (Y d B a : ℕ) := (Degree.netBudget B a + 1) * Degree.exponent Y d

def heightPrefix (T : Family.Data (Col a) K) (c : Pullback.Label (Col a) → Kˣ)
    (w : Word Y d) (v : Pullback.Forms B a) (u : Word B a) : Degree.Product a K :=
  ∑ l : Fin a, ∑ j ∈ range (schedule w).length, ∑ z ∈ box u l,
    term w T.frame.W (Division.regular T.frame.curve T.frame.W T.frame.e 0) v z j *
      T.vars.C (Pullback.evaluate c (external w v z j))

theorem recoverable {T : Family.Data (Col a) K} (ht : T.Positions)
    (hY : Odd Y) (hv : ∀ m u, Admissible w m u → Represents ha h m u (v m u))
    (c : Pullback.Label (Col a) → Kˣ) (u : Word B a) :
    Degree.System.Recoverable T.y₀ T.Y (order Y d B a) (heightPrefix T c w v u) := by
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
  rw [heightPrefix]
  apply Cleared.sum
  intro l _
  apply Cleared.sum
  intro j hj
  apply Cleared.sum
  intro z _
  exact (term_cleared ctl hY hv z (mem_range.mp hj)).mul_const (Poly.const _)

theorem order_bound (hy : 0 < Y) (d B a : ℕ) :
    order Y d B a ≤ (Degree.netBudget B a + 1) * (5*d) * Y^2 := by
  rw [order, mul_assoc]
  apply Nat.mul_le_mul_left
  unfold Degree.exponent
  have he := Nat.le_mul_of_pos_right (4*d) (Nat.pow_pos (n := 2) hy)
  nlinarith

end ECSolve.FineDigits
