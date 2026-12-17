import ECSolve.ColumnsBitsOrder

/-!
# Polynomial binary program for the greedy column shifts

The state after each iteration contains an association list of columns
and trial numbers. Its length is the number of processed columns. Each
candidate search ranges over the fixed, short list of trial numbers.
-/

namespace ECSolve.Columns.Bits

open ECSolve.TraceCRT.BinaryPT ECIdentity.Digits

variable {I : Type} {X : I → Tree} {d : I → ℕ}
    {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)] [∀ i, DecidableEq (K i)]

theorem offset_fold {ι : Type} [DecidableEq ι] {d : ℕ}
    (a : List (ι × Trial d)) (j : ι) :
    a.foldr (fun p x => if j = p.1 then p.2 else x) 0 = Columns.offset a j := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    cases p
    rw [List.foldr_cons, ih, Columns.offset]

theorem trialZero (X : I → Tree) (d : I → ℕ) :
    P X (fun i => (0 : Trial (d i))) := P.const X (0 : ℕ)

theorem offset {a : ∀ i, List (Col (d i) × Trial (d i))} {j : ∀ i, Col (d i)}
    (hd : P X d) (ha : P X a) (hj : P X j) :
    P X (fun i => Columns.offset (a i) (j i)) := by
  refine (ha.foldr_bounded (f := fun i p x => if j i = p.1 then p.2 else x)
    (trialZero X d) ?_ (trial_bound hd)).congr fun _ => offset_fold _ _
  intro J Y σ h p x hp hx
  exact ((hj.pull h).eq hp.fst).ite hp.snd hx

theorem accepts {p : ∀ i, Entry (K i)} {old : ∀ i, List (K i)}
    (hK : PField X K) (hp : P X p) (hold : P X old) :
    P X (fun i => Columns.accepts (p i) (old i)) := by
  have hp' : P X (fun i => ((p i).w,(p i).x,(p i).y)) := hp
  unfold Columns.accepts
  apply (test_not (hK.isZero hp'.fst)).band
  apply hold.all
  intro J Y σ h a _ ha
  exact test_not ((hK.pull h).eq (hp'.snd.fst.pull h) ha)

theorem pick {row : ∀ i, Trial (d i) → Entry (K i)} {old : ∀ i, List (K i)}
    (hK : PField X K) (hd : P X d) (hs : Small X d) (hr : PF X row) (ho : P X old) :
    P X (fun i => Columns.pick (row i) (old i)) := by
  unfold Columns.pick
  refine P.getD ?_ (trialZero X d)
  apply ((trialSize hd).finRange (trialSmall hs)).find?
  intro J Y σ h k _ hk
  exact accepts (hK.pull h) (hr h hk) (ho.pull h)

variable {a : ∀ i, Trials (K i) (d i)} {x r : ∀ i, Col (d i)}
    {xs : ∀ i, List (Col (d i))} {s : ∀ i, List (Col (d i) × Trial (d i))}

theorem test (hK : PField X K) (hd : P X d) (hs : Small X d)
    (ha : P X a) (hx : P X x) (hxs : P X xs) (hv : P X s) :
    P X (fun i => Columns.test (cells (a i)) (x i) (xs i) (Columns.offset (s i))) := by
  unfold Columns.test
  apply pick hK hd hs
  · intro J Y σ h k hk
    exact cell (ha.pull h) (hx.pull h) hk
  · apply hxs.map
    intro J Y σ h j _ hj
    have he : P Y (fun t =>
        let p := cells (a (σ t)) (j t) (Columns.offset (s (σ t)) (j t))
        (p.w,p.x,p.y)) :=
      cell (ha.pull h) hj (offset (hd.pull h) (hv.pull h) hj)
    exact he.snd.fst

theorem select_length {ι K : Type} [DecidableEq ι] [Field K] [DecidableEq K] {d : ℕ}
    (row : ι → Trial d → Entry K) (r : ι) (xs : List ι) :
    (Columns.select row r xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [Columns.select, List.length_cons, ih, List.length_cons]

theorem select (hK : PField X K) (hd : P X d) (hs : Small X d)
    (ha : P X a) (hr : P X r) (hxs : P X xs) :
    P X (fun i => Columns.select (cells (a i)) (r i) (xs i)) := by
  let st (i : I) (j : ℕ) :=
    Columns.select (cells (a i)) (r i) ((xs i).drop ((xs i).length - j))
  refine (hxs.length.loop (A := fun i _ => List (Col (d i) × Trial (d i)))
    hxs.length_small st ?_ ?_ ?_).congr ?_
  · obtain ⟨k,hk⟩ := ((col_bound hd).prod (trial_bound hd)).list hxs.length_small
    refine ⟨k, fun i j _ => hk i ⟨st i j, ?_⟩⟩
    unfold st
    rw [select_length, List.length_drop]
    exact Nat.sub_le _ _
  · refine (P.nil (A := fun i => Col (d i) × Trial (d i))).congr fun i => ?_
    simp [st, Columns.select]
  · intro J Y σ h j hj hp hv
    let n (t : J) := (xs (σ t)).length - (j t+1)
    have hn : P Y n := (hxs.pull h).length.nsub hp.succ
    have hl (t : J) : n t < (xs (σ t)).length := by
      have := hj t
      unfold n
      omega
    have hi := (hxs.pull h).getElem hn hl
    have ho := (hr.pull h).cons ((hxs.pull h).drop hn.succ)
    have ht := test (hK.pull h) (hd.pull h) (hs.pull h) (ha.pull h) hi ho hv
    refine ((hi.pair ht).cons hv).congr fun t => ?_
    have he : n t + 1 = (xs (σ t)).length - j t := by
      have := hj t
      unfold n
      omega
    change _ = Columns.select (cells (a (σ t))) (r (σ t)) ((xs (σ t)).drop (n t))
    rw [List.drop_eq_getElem_cons (hl t), Columns.select, he, show (n t).succ = (xs (σ t)).length - j t from he]
  · intro i
    simp [st]

theorem offsets (hK : PField X K) (hd : P X d) (hs : Small X d) (ha : P X a)
    (hpos : ∀ i, 0 < d i) : P X (fun i => Columns.offsets (a i) (hpos i)) := by
  have he := select hK hd hs ha (first_col hpos) (others hd hs hpos)
  unfold Columns.offsets
  apply colTable hd hs
  intro J Y σ h j hj
  exact offset (hd.pull h) (he.pull h) hj

end ECSolve.Columns.Bits
