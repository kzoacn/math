import ECSolve.PaperCVPFast
import DLog.LLLRun

/-! Triangular norms in reverse basis order, carrying one extra
diagonal parameter so a projected square can be reattached. -/
namespace ECSolve.Voronoi.LLL
open ShortBox ECSolve.Voronoi.Metric
variable {r : ℕ}

inductive Chain : {n : ℕ} → (Vec n → ℚ) → ℚ → ℚ → Prop
  | nil {a : ℚ} (hp : 0 < a) : Chain (n := 0) (fun _ => 0) a a
  | step {n : ℕ} {F : Vec (n+1) → ℚ} {d d' a : ℚ} (c : ℚ) (hd : 0 < d)
      (hr : d' ≤ 2*d)
      (child : ∀ k : ℤ, Chain (fun x : Vec n => F (join k x) - d*((k:ℚ)-c)^2) d' a) :
      Chain F d a

variable {F : Vec r → ℚ} {d a : ℚ}

theorem Chain.tri (h : Chain F d a) : Tri F d := by
  induction h with
  | nil hp => exact .nil _ hp
  | step c hd hr _ ih => exact .step c hd hr ih

theorem Chain.reduced (h : Chain F d a) (g : Metric r) (he : ∀ x, F x = g.q x) :
    g.Reduced := by
  induction h with
  | nil => trivial
  | @step n F d d' a c hd hr h ih =>
    have hz : join 0 (0 : Vec n) = 0 := by
      funext i; cases i using Fin.cases <;> rfl
    have hn := (h 0).tri.bounds.1 0
    simp only [hz,he,Metric.q,map_zero,Int.cast_zero] at hn
    have hc : c = 0 := by
      by_contra hne
      have := mul_pos hd (sq_pos_of_ne_zero hne)
      nlinarith
    subst c
    rw [Reduced]
    refine ⟨⟨d,d',hd,hr,fun k => ?_⟩,ih 0 g.restrict ?_⟩
    · simpa only [he,sub_zero] using (h k).tri
    · intro x
      simp only [he,Int.cast_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
      rfl

theorem snoc_join (x : Vec r) (b k : ℤ) :
    Fin.snoc (join b x) k = join b (Fin.snoc x k) := by
  funext i
  cases i using Fin.lastCases with
  | last => rw [Fin.snoc_last]; change _ = Fin.snoc (α := fun _ => ℤ) x k (Fin.last r); rw [Fin.snoc_last]
  | cast i =>
    cases i using Fin.cases with
    | zero => simp [join]
    | succ i => rw [Fin.snoc_castSucc]; simp [join]

theorem Chain.prepend (h : Chain F d a) {b : ℚ} (hb : 0 < b) (hl : b ≤ 2*a)
    (G : Vec (r+1) → ℚ)
    (hs : ∀ x : Vec r, ∃ c : ℚ, ∀ k : ℤ, G (Fin.snoc x k) = F x + a*((k:ℚ)-c)^2) :
    Chain G d b := by
  induction h with
  | @nil a hp =>
    obtain ⟨c,he⟩ := hs 0
    refine .step c hp hl (fun k => ?_)
    convert Chain.nil hb using 1
    funext x
    have hz : join k x = Fin.snoc (0 : Vec 0) k := by
      funext i; have hi : i = 0 := by omega
      subst i; rfl
    rw [hz,he]
    ring
  | @step n F d d' a c hd hr child ih =>
    refine .step c hd hr (fun k => ih k hl _ (fun x => ?_))
    obtain ⟨u,hu⟩ := hs (join k x)
    refine ⟨u,fun j => ?_⟩
    rw [← snoc_join,hu]
    ring
end ECSolve.Voronoi.LLL
