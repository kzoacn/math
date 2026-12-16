import ECSolve.PaperUniformizerLiftCompile

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset TraceRead ECIdentity Joint FineDigits FineDigits.Signed Lifted Grid
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT FineDigits.Newton.Formula.Setup
open FineDigits.Signed.Compress FineDigits.Newton.Formula Digits

variable {g : ℕ} (T : CurveInput) (A D s : ℕ)
local notation "a₀" => LiftedSearch.width T

def gridRun (w : Digits.Word (input T).B (input T).d) (j : Edge.Step w)
    (ha : 0 < a₀) (h : Col a₀ → ℕ)
    (q : Fin (Edge.quotientCount w j.val) → Choice g)
    (u : List (oddInput T).presentation.K) (rows : List (List (oddInput T).presentation.K)) :=
  let m := Newton.Formula.Setup.dim (Edge.ordinaryCount w j.val) q
  let L := Newton.Formula.Setup.layout (Edge.ordinaryCount w j.val) q
  let N := Free.mass (allLevel A m) (2*g) (levels L q)
  let d := heightLimit (radix T) (2*FineDigits.order (input T).B (input T).d (radix T) a₀) a₀ A m g D
  compile (oddInput T).presentation N (2*FineDigits.order (input T).B (input T).d (radix T) a₀) s d (radix_gt_two T) w j ha h q A u rows

theorem compile_budget (c : ℕ) : ∃ b, ∀ (T : CurveInput) (g A D s : ℕ),
    let n := bitSpan T.q
    let B := (oddInput T).presentation
    ∀ (w : Digits.Word (input T).B (input T).d) (j : Edge.Step w)
      (ha : 0 < LiftedSearch.width T) (h : Col (LiftedSearch.width T) → ℕ)
      (q : Fin (Edge.quotientCount w j.val) → Choice g)
      (u : List B.K) (rows : List (List B.K)),
      h (Digits.first ha) = 0 → (∀ i, h i ≤ 6*LiftedSearch.width T+2) →
      (input T).d*g ≤ 5*ceilSqrt n → A ≤ overhead c n → D ≤ overhead c n →
      s ≤ 5 → (A^2+1)^g ≤ overhead c n*(input T).B →
      (gridRun T A D s w j ha h q u rows).cost ≤ overhead b n*(input T).B^6 := by
  obtain ⟨l,hl⟩ := load_budget
  obtain ⟨r,hr⟩ := run_budget c 0
  obtain ⟨k,hk⟩ := grid_uniform c
  have hh (i : ℕ) : Low (fun _ n => overhead i n) := ⟨i,fun _ _ _ => le_rfl⟩
  obtain ⟨b,hb⟩ := ((hh l).add (hh r)).add ((hh 168).mul (hh k))
  refine ⟨b,fun T g A D s w j ha h q u rows hzero hbound hg hA hD hs hY => ?_⟩
  let L := Newton.Formula.Setup.layout (Edge.ordinaryCount w j.val) q
  let m := Newton.Formula.Setup.dim (Edge.ordinaryCount w j.val) q
  let n := bitSpan T.q
  have hry : 1 < (input T).B := by
    by_contra! hy
    have he := Nat.pow_le_pow_left hy (input T).d
    rw [FineDigits.capacity,one_pow] at he
    exact (not_lt_of_ge he) ((show 1 < radix T by have := radix_gt_two T; omega).trans_le
      (Nat.le_self_pow ha.ne' _))
  have hv : RepresentsAll ha h w (forms (radix T) ha h) :=
    fun _ _ hw => FineDigits.represents ha (by have := radix_gt_two T; omega) hry
      (FineDigits.capacity T).le hzero hbound hw
  have hc : 2^axisCount m (2*g) ≤ overhead 168 n := by
    rw [← Fintype.card_fin (2^axisCount m (2*g)),Fintype.card_congr (cosetOrder m (2*g))]
    exact coset_budget j q L (dim_bound n) hg
  have ht (r : Coset m (2*g)) := hk T m g A D s w j ha h q L
    (load (oddInput T).presentation (2*FineDigits.order (input T).B (input T).d (radix T)
      (LiftedSearch.width T)) (LiftedSearch.width T) u rows).val r hv hg hA hD hs hY
  unfold gridRun
  dsimp only
  refine (compile_cost _ _ _ _ _ _ _ _ _ _ _ _ _ _ (c := overhead k n*(input T).B^6) ?_).trans ?_
  · exact ht
  apply le_trans _ (Nat.mul_le_mul_right ((input T).B^6) (hb 0 n (bitSpan_gt_one _)))
  rw [add_mul (_+_) (_*_),add_mul (overhead l n),mul_assoc (overhead 168 n)]
  exact Nat.add_le_add (Nat.add_le_add (hl T u rows)
    (hr T g A u rows [] w j ha h q hzero hbound hg ((Nat.log2_le_self A).trans hA)
      (Nat.zero_le _))) (Nat.mul_le_mul_right _ hc)

theorem tables_budget (c : ℕ) : ∃ b, ∀ (T : CurveInput) (g A D s : ℕ),
    let n := bitSpan T.q
    let B := (oddInput T).presentation
    let a := LiftedSearch.width T
    ∀ (w : Digits.Word (input T).B (input T).d) (ha : 0 < a) (h : Col a → ℕ)
      (u : Degree.Signs a → List B.K) (rows : Degree.Signs a → List (List B.K)),
      h (Digits.first ha) = 0 → (∀ i, h i ≤ 6*a+2) →
      (input T).d*g ≤ 5*ceilSqrt n → A ≤ overhead c n → D ≤ overhead c n →
      s ≤ 5 → (A^2+1)^g ≤ overhead c n*(input T).B →
      (∑ ε, ∑ _ : Fin a, ∑ j : Edge.Step w, ∑ q : Fin (Edge.quotientCount w j.val) → Choice g,
        (gridRun T A D s w j ha h q (u ε) (rows ε)).cost) ≤ overhead b n*(input T).B^6 := by
  obtain ⟨k,hk⟩ := compile_budget c
  obtain ⟨b,hb⟩ := sum_budget k
  refine ⟨b,fun T g A D s w ha h u rows hzero hbound hg hA hD hs hY => ?_⟩
  exact hb T g w _ hg fun ε _ j q =>
    hk T g A D s w j ha h q (u ε) (rows ε) hzero hbound hg hA hD hs hY

theorem points_room (B : Presentation) {d : ℕ} (f : Fin (d+1) → B.K)
    (h : ∀ i, f i ≠ 0) (hi : Function.Injective f) : d+1 < B.q := by
  let u : Fin (d+1) → B.Kˣ := fun i => Units.mk0 (f i) (h i)
  have hu : Function.Injective u := fun _ _ he => hi (congrArg Units.val he)
  have hc := Fintype.card_le_of_injective u hu
  rw [Fintype.card_fin,Fintype.card_units,B.card] at hc
  omega

open Filter
theorem eta_room (k : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ (B : Presentation), B.q = q →
      let b := bitSpan q
      let Y := radixY (PaperRate.dimension b) b
      ∀ {n M a A m g D : ℕ}, 1 < b →
        n ≤ overhead k b → a ≤ overhead k b → A ≤ overhead k b →
        m ≤ overhead k b → g ≤ overhead k b → D ≤ overhead k b →
        M ≤ overhead k b * Y^2 → (A^2+1)^g ≤ overhead k b * Y →
        heightLimit n M a A m g D + 1 < B.q := by
  filter_upwards [heightLimit_room k] with q hq
  intro B he b Y n M a A m g D hb hn ha hA hm hg hD hM hY
  obtain ⟨x,_,hx,hi⟩ := hq B he hb hn ha hA hm hg hD hM hY
  exact points_room B _ hx hi

end ECSolve.ShortBox.Teich.RAM
