import ECSolve.NormalizeCallbacks

/-!
# A binary program for the original curve query driver

A callback may use the hypotheses of the geometric branch. In particular
its field has at least nine elements and the order exceeds the column
cutoff. The short-order branch needs no prefix program.
-/

namespace ECSolve.Normalize.Bits
open ECSolve.TraceCRT.BinaryPT WeierstrassCurve WeierstrassCurve.Affine Driver

section Cases

variable {K : Type*} [Field K] [DecidableEq K] {W : Affine K} {p : W.Point} {d r : ℕ}

theorem if_short (h : shortOrder p d = some r) (q : W.Point) (m : ℕ)
    (make : Chart.Input K → Prefixes K) :
    search p q d m make = ⟨r,trial p q r 0,[]⟩ := by
  rw [search]
  split
  · rename_i r' h'
    rw [Option.some.inj (h'.symm.trans h)]
  · rename_i h'
    rw [h] at h'
    contradiction

theorem if_long (h : shortOrder p d = none) (q : W.Point) (m : ℕ)
    (make : Chart.Input K → Prefixes K) :
    search p q d m make =
      deliver (select m p q) ((make ((shortOrder_none h).route m q).ready.input).run m) := by
  rw [search]
  split
  · rename_i h'
    rw [h] at h'
    contradiction
  · rfl

end Cases

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
    [∀ i, DecidableEq (K i)] [∀ i, Fintype (K i)] {W : ∀ i, Affine (K i)}
    {p q : ∀ i, (W i).Point} {b d m : I → ℕ}
    {make : ∀ i, Chart.Input (K i) → Prefixes (K i)}

/-- Uniformity under extension of the input by the loop state. The chart
is provided as the five ordinary encoded field elements. -/
structure Callback (X : I → Tree) (d m : I → ℕ)
    (make : ∀ i, Chart.Input (K i) → Prefixes (K i)) : Prop where
  build : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, TraceCRT.BinaryPT.Sub X Y σ →
    ∀ (C : ∀ j, Chart.Input (K (σ j))) (hd : ∀ j, (C j).curve.Δ ≠ 0),
      (∀ j, Long (C j).P) → (∀ j, 9 ≤ Fintype.card (K (σ j))) →
      (∀ j, m (σ j) • (C j).P = 0) →
      (∀ j, m (σ j) • (C j).Q (hd j) = 0) →
      (∀ j, 12*d (σ j)+6 < addOrderOf (C j).P) →
      P Y (fun j => data (C j)) → PrefixPrograms Y (fun j => m (σ j))
        (fun j => make (σ j) (C j))

theorem ready_program (hf : PField X K) (hm : P X m)
    (hΔ : ∀ i, (W i).Δ ≠ 0) (h : ∀ i, Ready (p i) (q i))
    (hq : ∀ i, 9 ≤ Fintype.card (K i)) (hb : ∀ i, Odd (b i))
    (hsize : ∀ i, m i < b i ^ d i) (hodd : ∀ i, Odd (m i))
    (hc : ∀ i, (m i : K i) ≠ 0) (hP : ∀ i, m i • p i = 0) (hQ : ∀ i, m i • q i = 0)
    (hord : ∀ i, 12*d i+6 < addOrderOf (p i))
    (ok : ∀ i, Computes (make i) (hsize i))
    (prog : PrefixPrograms X m (fun i => make i (h i).input)) :
    P X (fun i => (make i (h i).input).run (m i)) := by
  have he i := (h i).execute (hΔ i) (hq i) (hb i) (hsize i) (hodd i) (hc i)
    (hP i) (hQ i) (hord i) (ok i)
  have ht i := ok i (h i).input ((h i).smooth (hΔ i)) (h i).base_long (hq i)
    (((h i).base_kill _).mpr (hP i)) (((h i).mark_kill (hΔ i) _).mpr (hQ i))
    (by rw [(h i).order]; exact hord i)
  exact prog.run hf hm ht he

/-- A binary program producing the complete original output and its log. -/
theorem search_program (hf : PField X K) (hW : P X W) (hp : P X p) (hq : P X q)
    (hd : P X d) (hs : Small X d) (hm : P X m)
    (hΔ : ∀ i, (W i).Δ ≠ 0) (hb : ∀ i, Odd (b i))
    (hsize : ∀ i, m i < b i ^ d i) (hodd : ∀ i, Odd (m i))
    (hc : ∀ i, (m i : K i) ≠ 0) (hP : ∀ i, m i • p i = 0)
    (ok : ∀ i, Computes (make i) (hsize i)) (impl : Callback X d m make) :
    P X (fun i => search (p i) (q i) (d i) (m i) (make i)) := by
  apply (short_program hf hW hp hd hs).optionCases
  · intro J Y σ s hn
    have large j := shortOrder_none (hn j)
    have route j := (large j).route (m (σ j)) (q (σ j))
    have hu := select_program (hf.pull s) (hW.pull s) (hp.pull s) (hq.pull s) (hm.pull s)
    have hv := selected_point (hf.pull s) (hW.pull s) (hp.pull s) (hq.pull s) hu
    have ready j := (route j).ready
    have hi := input_program (hf.pull s) (hW.pull s) (hp.pull s) hv ready
    have ho (j : J) : 12*d (σ j)+6 < addOrderOf (p (σ j)) :=
      lt_of_le_of_lt (le_max_right ..) ((large j).order (hodd (σ j)).pos (hP (σ j)))
    have ht j := (route j).kill (hP (σ j))
    have prog := impl.build s (fun j => (ready j).input)
      (fun j => (ready j).smooth (hΔ (σ j))) (fun j => (ready j).base_long)
      (fun j => (large j).field) (fun j => ((ready j).base_kill _).mpr (hP (σ j)))
      (fun j => ((ready j).mark_kill (hΔ (σ j)) _).mpr (ht j))
      (fun j => by rw [(ready j).order]; exact ho j) hi
    have run := ready_program (make := fun j => make (σ j))
      (hf.pull s) (hm.pull s) (fun j => hΔ (σ j)) ready (fun j => (large j).field)
      (fun j => hb (σ j)) (fun j => hsize (σ j)) (fun j => hodd (σ j))
      (fun j => hc (σ j)) (fun j => hP (σ j)) ht ho (fun j => ok (σ j)) prog
    exact (delivery hu run).congr fun j => (if_long (hn j) _ _ _).symm
  intro J Y σ s r he hr
  have sr : Small Y r := ((cutoff_small hs).pull s).mono fun j => (shortOrder_some (he j)).2.2
  have ha := trial_program (hf.pull s) (hW.pull s) (hp.pull s) (hq.pull s)
    (point_zero Y _) hr sr
  apply (hr.pair (ha.pair (P.const Y ([] : List Request)))).of_encode
  intro j
  rw [if_short (he j)]
  rfl

end ECSolve.Normalize.Bits
