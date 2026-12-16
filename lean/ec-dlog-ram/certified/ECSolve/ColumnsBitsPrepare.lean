import ECSolve.ColumnsBitsForms
import ECSolve.ColumnsBitsGreedy
import ECSolve.ColumnsPrepare

/-!
# A uniform binary program for the complete preparation

The field encoding and arithmetic satisfy PField. The chart elements,
radix, dimension and offset vector are computed by binary programs. Only
the dimension needs a separate polynomial bound on its numerical value.
-/

namespace ECSolve.Columns.Bits

open ECSolve.TraceCRT.BinaryPT ECIdentity ECIdentity.Digits

scoped instance packUnit {K : Type} [Field K] [Pack K] : Pack Kˣ :=
  ⟨fun x => encode (x : K)⟩

scoped instance packPayload {K : Type} [Field K] [Pack K] {d : ℕ} :
    Pack (Payload K d) := ⟨fun D => encode (D.ks,D.entries,D.single,D.pairs)⟩

variable {I : Type} {X : I → Tree} {d B : I → ℕ} {K : I → Type}
    [∀ i, Field (K i)] [∀ i, Pack (K i)]

section Access

variable {D : ∀ i, Payload (K i) (d i)} (hD : P X D)

include hD

theorem payload_tables :
    P X (fun i => ((D i).ks,(D i).entries,(D i).single,(D i).pairs)) := hD

theorem payload_h : PF X (fun i => (D i).h) := by
  intro J Y σ f j hj
  exact (colRead ((payload_tables hD).fst.pull f) hj).finVal

theorem payload_x : PF X (fun i => (D i).x) := by
  intro J Y σ f j hj
  have he : P Y (fun t => let p := (D (σ t)).entries.read (j t); (p.w,p.x,p.y)) :=
    colRead ((payload_tables hD).snd.fst.pull f) hj
  exact he.snd.fst

theorem payload_y : PF X (fun i => (D i).y) := by
  intro J Y σ f j hj
  have he : P Y (fun t => let p := (D (σ t)).entries.read (j t); (p.w,p.x,p.y)) :=
    colRead ((payload_tables hD).snd.fst.pull f) hj
  exact he.snd.snd

theorem payload_c : PF X (fun i => (D i).c) := by
  intro J Y σ f j hj
  apply hj.sumCases
  · intro L Z τ g a he ha
    exact (colRead ((payload_tables hD).snd.snd.fst.pull (f.trans g)) ha).congr
      fun t => by rw [he t]; rfl
  · intro L Z τ g a he ha
    exact (colRead (colRead ((payload_tables hD).snd.snd.snd.pull (f.trans g)) ha.fst) ha.snd).congr
      fun t => by rw [he t]; rfl

theorem payload_v (hB : P X B) (hd : P X d) (hs : Small X d) (hpos : ∀ i, 0 < d i) :
    FormsP X (fun i => (D i).v (B i) (hpos i)) :=
  formsFn hB hd hs hpos (h := fun i => (D i).h) (fun {_ _ _} f {_} hj => payload_h hD f hj)

end Access

variable [∀ i, DecidableEq (K i)]

theorem asUnit {x : ∀ i, K i} (hK : PField X K) (hx : P X x) :
    P X (fun i => Columns.asUnit (x i)) := by
  refine ((hK.isZero hx).ite hK.one hx).of_encode fun i => ?_
  unfold Columns.asUnit
  split <;> rfl

section Assembly

variable {W : ∀ i, Two → K i} {T : ∀ i, Col (d i) → Two}
    {a : ∀ i, Trials (K i) (d i)} {e u : I → Two} {c : ∀ i, K i}

theorem assemble (hK : PField X K) (hW : PF X W) (hd : P X d) (hs : Small X d)
    (hpos : ∀ i, 0 < d i) (hT : PF X T) (ha : P X a) :
    P X (fun i => Columns.assemble (W i) (T i) (a i) (hpos i)) := by
  let ks i := Columns.offsets (a i) (hpos i)
  have hk : P X ks := offsets hK hd hs ha hpos
  let chosen i := Table.ofFn (fun j => cells (a i) j ((ks i).read j))
  have hc : P X chosen := by
    apply colTable hd hs
    intro J Y σ f j hj
    exact cell (ha.pull f) hj (colRead (hk.pull f) hj)
  let t i := Table.ofFn
    (fun j => T i j + ((ks i).read j).val • T i (first (hpos i)))
  have ht : P X t := by
    apply colTable hd hs
    intro J Y σ f j hj
    exact two_add (hT f hj)
      (two_smul (colRead (hk.pull f) hj).finVal ((hT.apply (first_col hpos)).pull f))
  have hx : P X (fun i => Table.ofFn (fun j => Columns.asUnit ((chosen i).read j).w)) := by
    apply colTable hd hs
    intro J Y σ f j hj
    have he : P Y (fun v => let p := (chosen (σ v)).read (j v); (p.w,p.x,p.y)) :=
      colRead (hc.pull f) hj
    exact asUnit (hK.pull f) he.fst
  have hy : P X (fun i => Table.ofFn fun j => Table.ofFn fun k =>
      Columns.asUnit (W i ((t i).read j + (t i).read k))) := by
    apply colTable hd hs
    intro J Y σ f j hj
    apply colTable (hd.pull f) (hs.pull f)
    intro L Z τ g k hg
    have h := f.trans g
    have ht' := ht.pull h
    exact asUnit (hK.pull h) (hW h (two_add (colRead ht' (hj.pull g)) (colRead ht' hg)))
  exact hk.pair (hc.pair (hx.pair hy))

theorem build (hK : PField X K) (hW : PF X W) (he : P X e) (hc : P X c)
    (hB : P X B) (hd : P X d) (hs : Small X d) (hpos : ∀ i, 0 < d i) (hu : P X u) :
    P X (fun i => Columns.build (W i) (e i) (c i) (B i) (hpos i) (u i)) := by
  have hT : PF X (fun i => columns (B i) (d i) (e i) (u i)) := by
    intro J Y σ f j hj
    exact column (hB.pull f) (hs.pull f) (he.pull f) (hu.pull f) hj
  exact assemble hK hW hd hs hpos hT (trials hK hW he hc hd hs hT (first_col hpos))

end Assembly

section Chart

variable {C : ∀ i, Chart.Input (K i)} (hK : PField X K) (hC : P X (fun i => source (C i)))
    (hB : P X B) (hd : P X d) (hs : Small X d) (hpos : ∀ i, 0 < d i)

include hK hC hB hd hs hpos

theorem prepare {u : I → Fin 2 → ℤ} (hu : P X (fun i => (u i 1,u i 0))) :
    P X (fun i => Columns.prepare (C i) (B i) (hpos i) (u i)) := by
  have hw : PF X (fun i => (C i).evalW) := by
    intro J Y σ f v hv
    exact evalW (v := v) (hK.pull f) (hC.pull f) hv
  exact build hK hw (P.const X Chart.Input.first) hC.fst hB hd hs hpos (u := u) hu

theorem prepare_zero :
    P X (fun i => Columns.prepare (C i) (B i) (hpos i) 0) :=
  prepare hK hC hB hd hs hpos (u := fun _ => 0) (P.const X ((0,0) : ℤ × ℤ))

theorem prepare_second :
    P X (fun i => Columns.prepare (C i) (B i) (hpos i) Chart.Input.second) :=
  prepare hK hC hB hd hs hpos (u := fun _ => Chart.Input.second)
    (P.const X (Chart.Input.second 1, Chart.Input.second 0))

end Chart

end ECSolve.Columns.Bits
