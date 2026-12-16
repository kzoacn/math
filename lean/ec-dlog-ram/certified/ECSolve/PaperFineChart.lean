import ECSolve.PaperFinePrefix
import ECSolve.PaperFineExponent

noncomputable section
namespace ECSolve.FineDigits
open ECIdentity Digits Pullback Finset
attribute [local instance] Pullback.colOrder
variable {A K : Type*} [AddCommGroup A] [Field K] {B a Y d m : ℕ}

def sumBoxes (D : Edge.Values K a) (w : Word Y d) (v : Forms B a) (u : Word B a) :=
  ∑ l : Fin a, ∑ j ∈ range (schedule w).length, ∑ z ∈ box u l,
    term w D.W D.C v z j * Pullback.evaluate D.c (external w v z j)

theorem scan (F : Frame A K) [DecidableEq K] (reg : F.Regular) (sp : F.Spans)
    (long : Long F.base) (w : Word Y d) (hY : Odd Y) (hm : Odd m)
    (hP : m • F.base = 0) {u : A} (hu : m • F.hom reg sp long u = 0)
    {ha : 0 < a} {h : Col a → ℕ} (hr : h (first ha) = 0)
    (b : Bases F.W (shifted B ha F.e u h)) {v : Forms B a}
    (hv : ∀ n t, Admissible w n t → Represents ha h n t (v n t))
    {N : ℕ} (hN : N < B^a) :
    ∑ i ∈ range N, F.scan (endpoint w) (schedule w).length u i =
      sumBoxes (Columns.values F b ha (shifted_first _ _ _ hr)) w v (digits B a N hN) := by
  have he : F.hom reg sp long F.e = F.base := F.base_point reg
  have hk (i : ℕ) : m • F.hom reg sp long (i • F.e - u) = 0 := by
    rw [map_sub,map_nsmul,he,smul_sub,smul_comm,hP,hu,smul_zero,sub_zero]
  rw [prefix_sum hN,sumBoxes]
  refine sum_congr rfl fun l _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Frame.scan,Columns.mass_eq F reg sp long w hY hm (hk _)]
  refine sum_congr rfl fun j hj => ?_
  have hr' := shifted_first B F.e u hr
  have eq := pull b (canonical_pullback b)
    (show F.W (shifted B ha F.e u h (first ha)) = 1 by rw [hr',F.one])
    0 (fun n => (F.curve.preΨ' n).coeff) (C := F.C)
    (fun _ _ _ => by rw [hr']; rfl) hY w v z (mem_range.mp hj)
  exact (term_eq hv F.e u F.W F.C z (mem_range.mp hj)).symm.trans eq

variable [DecidableEq K] [Fintype K]

theorem chart (C : Chart.Input K) (hΔ : C.curve.Δ ≠ 0) (hp : Long C.P)
    (hq : 9 ≤ Fintype.card K) (ha : 0 < a) (hb : 0 < B)
    (hy : 1 < Y) (hY : Odd Y) (cap : Y^d ≤ B^a) (hsize : m < Y^d)
    (hm : Odd m) (hP : m • C.P = 0) (hQ : m • C.Q hΔ = 0)
    (hord : 12*a+6 < addOrderOf C.P) (u : Fin 2 → ℤ) :
    let D := Columns.prepare C B ha u
    ∃ p : Columns.RankPlan C hΔ hp hq ha (hsize.trans_le cap) u, D.Realizes p ∧
      ∀ N (hN : N ≤ m+1),
        ∑ i ∈ range N, C.weights hq Y d m hsize u i =
        sumBoxes ⟨p.net.W,p.net.C,D.c⟩ (digits Y d m hsize) (forms B ha D.h)
          (digits B a N ((hN.trans_lt (Columns.next_lt hY hm hsize)).trans_le cap)) := by
  obtain ⟨p,H⟩ := Columns.prepare_correct C hΔ hp hq ha (hsize.trans_le cap) hord u
  refine ⟨p,H,fun N hN => ?_⟩
  rw [H.c_eq,H.h_eq]
  exact scan (C.frame _) (C.regular _ hΔ) (C.spans _) hp _ hY hm hP
    (C.killed _ hΔ hp hP hQ u) p.first_zero p.b
    (fun _ _ => represents ha hb hy cap p.first_zero p.bound)
    ((hN.trans_lt (Columns.next_lt hY hm hsize)).trans_le cap)

end ECSolve.FineDigits
