import ECSolve.NormalizeBits
import ECSolve.NormalizeCircuit
import ECSolve.NormalizeRoute

/-!
# Binary programs for the preprocessing steps

The short scan can be implemented by searching a list of bounded length.
The endpoint test uses binary scalar multiplication. The chart computation
is the field program from NormalizeCircuit.
-/

namespace ECSolve.Normalize.Bits
open ECSolve.TraceCRT.BinaryPT WeierstrassCurve WeierstrassCurve.Affine

def tag : Mode → ℕ
  | .ordinary => 0
  | .identity => 1
  | .same => 2
  | .opposite => 3
  | .outside => 4

instance : Pack Mode := ⟨fun u => .num (tag u)⟩

instance : FaithfulPack Mode where
  inj := by
    intro u v h
    have he : tag u = tag v := Tree.num.inj h
    cases u <;> cases v <;> first | rfl | contradiction

theorem trial_find {G : Type*} [AddCommGroup G] [DecidableEq G] (p q a : G) (n : ℕ) :
    trial p q n a = (List.range n).find? (fun i => decide (a+i • p = q)) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [trial,List.range_succ_eq_map]
    split
    next h =>
      rw [List.find?_cons_of_pos (by simp [h])]
    next h =>
      rw [List.find?_cons_of_neg (by simp [h]),List.find?_map,ih]
      have he : (fun i : ℕ => decide (a+p+i • p = q)) =
          (fun i : ℕ => decide (a+i • p = q)) ∘ Nat.succ := by
        funext i
        simp only [Function.comp_apply,succ_nsmul,add_comm (i • p),add_assoc]
      rw [he]

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
    [∀ i, DecidableEq (K i)] {W : ∀ i, Affine (K i)} {p q a : ∀ i, (W i).Point}
    {d m r : I → ℕ} {u : I → Mode} {z : I → Option ℕ}

theorem cutoff_program (hd : P X d) : P X (fun i => cutoff (d i)) :=
  (P.const X 17).nmax (((P.const X 12).nmul hd).nadd (P.const X 6))

theorem cutoff_small (hd : Small X d) : Small X (fun i => cutoff (d i)) :=
  (Small.const X 17).max (((Small.const X 12).mul hd).add (Small.const X 6))

theorem trial_program (hf : PField X K) (hW : P X W) (hp : P X p) (hq : P X q)
    (ha : P X a) (hr : P X r) (hs : Small X r) :
    P X (fun i => trial (p i) (q i) (r i) (a i)) := by
  have ht : P X (fun i => (List.range (r i)).find?
      (fun k => decide (a i + k • p i = q i))) := by
    apply (hr.range hs).find?
    intro J Y σ s k _ hk
    have hz := point_nsmul (hf.pull s) (hW.pull s) hk (hp.pull s)
    have hu := point_add (hf.pull s) (hW.pull s) (ha.pull s) hz
    exact point_eq (hf.pull s) hu (hq.pull s)
  exact ht.congr fun _ => (trial_find ..).symm

theorem short_program (hf : PField X K) (hW : P X W) (hp : P X p)
    (hd : P X d) (hs : Small X d) :
    P X (fun i => shortOrder (p i) (d i)) := by
  have ht := trial_program hf hW hp (point_zero X W) hp (cutoff_program hd) (cutoff_small hs)
  exact ht.optionMap (f := fun _ => Nat.succ) (fun {_ _ _} _ {_} h => h.succ)

theorem select_program (hf : PField X K) (hW : P X W) (hp : P X p) (hq : P X q)
    (hm : P X m) : P X (fun i => select (m i) (p i) (q i)) := by
  have hn := point_neg hf hW hp
  have ho := (is_zero hf (point_nsmul hf hW hm hq)).ite
    (P.const X Mode.ordinary) (P.const X Mode.outside)
  have h₁ := (point_eq hf hq hn).ite (P.const X Mode.opposite) ho
  have h₂ := (point_eq hf hq hp).ite (P.const X Mode.same) h₁
  exact ((is_zero hf hq).ite (P.const X Mode.identity) h₂).congr
    fun i => by rw [select,multiple_eq]

theorem selected_point (hf : PField X K) (hW : P X W) (hp : P X p) (hq : P X q)
    (hu : P X u) : P X (fun i => (u i).point (p i) (q i)) := by
  apply ((hu.eq (P.const X Mode.ordinary)).ite hq (point_add hf hW hp hp)).congr
  intro i
  cases u i <;> rfl

theorem selected_answer (hu : P X u) (hr : P X r) (hz : P X z) :
    P X (fun i => (u i).answer (r i) (z i)) := by
  have h₁ := (hu.eq (P.const X Mode.opposite)).ite
    (hr.nsub (P.const X 1)).some (P.const X (none : Option ℕ))
  have h₂ := (hu.eq (P.const X Mode.same)).ite (P.const X (some 1 : Option ℕ)) h₁
  have h₃ := (hu.eq (P.const X Mode.identity)).ite (P.const X (some 0 : Option ℕ)) h₂
  apply ((hu.eq (P.const X Mode.ordinary)).ite hz h₃).congr
  intro i
  cases u i <;> rfl

def data {L : Type} [Field L] (C : Chart.Input L) := (C.a,C.r,C.s,C.x,C.y)

theorem input_program (hf : PField X K) (hW : P X W) (hp : P X p) (hq : P X q)
    (ready : ∀ i, Ready (p i) (q i)) : P X (fun i => data (ready i).input) := by
  have hu := readX hf hp
  have hv := readY hf hp
  have hx := hf.sub (readX hf hq) hu
  have c := coefficients hW
  have ha := hf.add (hf.add c.snd.snd.fst (hf.mul hu c.fst)) (hf.add hv hv)
  have h3 := hf.add (hf.add hu hu) hu
  have hn := hf.sub (hf.add (hf.mul (hf.add h3 (hf.add c.snd.fst c.snd.fst)) hu)
    c.snd.snd.snd.fst) (hf.mul c.fst hv)
  have hk := hf.mul hn (hf.inv ha)
  have hr := hf.add (hf.add c.fst hk) hk
  have hs := hf.sub (hf.add c.snd.fst h3) (hf.mul hk (hf.add c.fst hk))
  have hy := hf.sub (hf.sub (readY hf hq) hv) (hf.mul hk hx)
  apply (ha.pair (hr.pair (hs.pair (hx.pair hy)))).congr
  intro i
  exact (Circuit.expand (W i) (xCoord (p i)) (yCoord (p i)) (xCoord (q i))
    (yCoord (q i))).symm.trans (Circuit.realizes (ready i))

end ECSolve.Normalize.Bits
