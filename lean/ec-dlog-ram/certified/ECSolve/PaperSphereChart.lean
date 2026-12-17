import ECSolve.PaperSphereForms
import ECSolve.PaperFineChart

noncomputable section
namespace ECSolve.FineDigits.Sphere
open ECIdentity Digits Pullback Finset
attribute [local instance] Pullback.colOrder
variable {A K : Type*} [AddCommGroup A] [Field K] {B a Y d m : ℕ}

theorem term_eq {w : Word Y d} {ha : 0 < a} {h : Col a → ℕ}
    (hr : h (first ha) = 0) (cap : Y^d ≤ B^a) (hy : 1 < Y)
    (e₁ e₂ : A) (F : A → K) (C : ℕ → A → K)
    (z : Word (alphabet B a) a) {j : ℕ} (hj : j < (schedule w).length) :
    let T := combine (shift (columns B a e₁ e₂) (first ha) h)
    term w (F ∘ T) (fun b => C b ∘ T) (forms B ha h) z j =
      shortTerm w F C e₁ (index B z • e₁ - e₂) j := by
  obtain ⟨h₁,h₂⟩ := quotient_admissible hj
  have mid : Admissible w (endpoint w (j+1) + endpoint w j) 2 :=
    Or.inr (Or.inl ⟨j,rfl,rfl⟩)
  have side (i) : Admissible w (endpoint w i) 1 := Or.inl ⟨i,rfl,rfl⟩
  simp only [term,shortTerm,Function.comp_apply]
  rw [combine_forms e₁ e₂ hr cap hy h₁,zero_smul,add_zero,
    combine_forms e₁ e₂ hr cap hy mid,add_nsmul,two_nsmul]
  congr 2
  · exact congrArg (_ * ·) (prod_congr rfl fun k hk => by
      rw [combine_forms e₁ e₂ hr cap hy (h₂ k hk),zero_smul,add_zero])
  · funext i
    rw [combine_forms e₁ e₂ hr cap hy (side i),one_nsmul]

theorem scan (F : Frame A K) [DecidableEq K] (reg : F.Regular) (sp : F.Spans)
    (long : Long F.base) (w : Word Y d) (hY : Odd Y) (hm : Odd m)
    (hP : m • F.base = 0) {u : A} (hu : m • F.hom reg sp long u = 0)
    {ha : 0 < a} {h : Col a → ℕ} (hr : h (first ha) = 0)
    (b : Bases F.W (shifted B ha F.e u h)) (cap : Y^d ≤ B^a) (hy : 1 < Y)
    (lo hi J : ℕ) :
    total (F.scan (endpoint w) (schedule w).length u) B a lo hi J =
      sumSet (Columns.values F b ha (shifted_first _ _ _ hr)) w (forms B ha h)
        (shell B a lo hi J) := by
  have he : F.hom reg sp long F.e = F.base := F.base_point reg
  have hk (i : ℕ) : m • F.hom reg sp long (i • F.e - u) = 0 := by
    rw [map_sub,map_nsmul,he,smul_sub,smul_comm,hP,hu,smul_zero,sub_zero]
  rw [total,sumSet,sum_comm (s := range (schedule w).length)]
  refine sum_congr rfl fun z hz => ?_
  have hn : 0 ≤ index B z := (Int.natCast_nonneg lo).trans (mem_filter.mp hz).2.1
  rw [Frame.scan,Columns.mass_eq F reg sp long w hY hm (hk _)]
  refine sum_congr rfl fun j hj => ?_
  have hr' := shifted_first B F.e u hr
  have eq := pull b (canonical_pullback b)
    (show F.W (shifted B ha F.e u h (first ha)) = 1 by rw [hr',F.one])
    0 (fun n => (F.curve.preΨ' n).coeff) (C := F.C)
    (fun n _ x => by rw [hr']; rfl) hY w (forms B ha h) z (mem_range.mp hj)
  rw [← natCast_zsmul,Int.toNat_of_nonneg hn]
  exact (term_eq hr cap hy F.e u F.W F.C z (mem_range.mp hj)).symm.trans eq

variable [DecidableEq K] [Fintype K]

theorem chart (C : Chart.Input K) (hΔ : C.curve.Δ ≠ 0) (hp : Long C.P)
    (hq : 9 ≤ Fintype.card K) (ha : 0 < a)
    (hy : 1 < Y) (hY : Odd Y) (cap : Y^d ≤ B^a) (hsize : m < Y^d)
    (hm : Odd m) (hP : m • C.P = 0) (hQ : m • C.Q hΔ = 0)
    (hord : 12*a+6 < addOrderOf C.P) (u : Fin 2 → ℤ) :
    let D := Columns.prepare C B ha u
    ∃ p : Columns.RankPlan C hΔ hp hq ha (hsize.trans_le cap) u, D.Realizes p ∧
      ∀ lo hi J, total (C.weights hq Y d m hsize u) B a lo hi J =
        sumSet ⟨p.net.W,p.net.C,D.c⟩ (digits Y d m hsize) (forms B ha D.h)
          (shell B a lo hi J) := by
  obtain ⟨p,H⟩ := Columns.prepare_correct C hΔ hp hq ha (hsize.trans_le cap) hord u
  refine ⟨p,H,fun lo hi J => ?_⟩
  rw [H.c_eq,H.h_eq]
  exact scan (C.frame _) (C.regular _ hΔ) (C.spans _) hp _ hY hm hP
    (C.killed _ hΔ hp hP hQ u) p.first_zero p.b cap hy lo hi J

end ECSolve.FineDigits.Sphere
