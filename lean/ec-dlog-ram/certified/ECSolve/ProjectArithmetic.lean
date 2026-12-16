import ECSolve.PrimaryField
import ECSolve.JetInverse

/-!
# Uniform bit programs for the dense and truncated arithmetic

A dense addition reads the two padded inputs at every index below the
larger length. Multiplication folds the first input from its high end.
Every intermediate coefficient list has length at most the sum of the
two input lengths, so the field encoding bound applies to every state.
Truncation is a list prefix operation, even for a very large binary cutoff.
-/

namespace ECSolve.Project
open TraceRead

theorem keep_take {A : Type*} (p : List A) (k : ℕ) :
    (Dense.keep p k).val = p.take k := by
  induction p generalizing k with
  | nil => simp [Dense.keep]
  | cons a p ih =>
    cases k with
    | zero => rfl
    | succ k => exact congrArg (a :: ·) (ih k)

variable {K : Type*} [Field K]

theorem read_get (p : List K) (k : ℕ) :
    (Dense.read p k).val = p[k]?.getD 0 := by
  induction p generalizing k with
  | nil => simp [Dense.read]
  | cons a p ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

theorem zip_range (f : K → K → K) (hf : f 0 0 = 0) (p q : List K) :
    (Dense.zip f p q).val = (List.range (max p.length q.length)).map fun j =>
      f (Dense.read p j).val (Dense.read q j).val := by
  refine List.ext_getElem ?_ ?_
  · rw [List.length_map,List.length_range,(Dense.zip_spec f p q).1]
  intro i hi _
  rw [List.getElem_map,List.getElem_range]
  have h := Dense.coeff_zip f hf p q i
  rw [← Dense.read_val,← Dense.read_val,← Dense.read_val, read_get, List.getElem?_eq_getElem hi] at h
  exact h

theorem scale_map (a : K) (p : List K) :
    (Dense.scale a p).val = p.map (a * ·) := by
  induction p with
  | nil => rfl
  | cons b p ih => exact congrArg (a*b :: ·) ih

def mulStep (q : List K) (a : K) (r : List K) :=
  (Dense.add (Dense.scale a q).val (0::r)).val

theorem mul_fold (p q : List K) :
    (Dense.mul p q).val = p.foldr (mulStep q) [] := by
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg (mulStep q a) ih

end ECSolve.Project

namespace ECSolve.TraceCRT.BinaryPT
open TraceRead

variable {I : Type} {X : I → Tree} {K : I → Type}
    [∀ i, Pack (K i)] {p q : ∀ i, List (K i)} {k : I → ℕ}

theorem P.denseKeep (hp : P X p) (hk : P X k) :
    P X (fun i => (Dense.keep (p i) (k i)).val) :=
  (hp.take hk).congr fun _ => (Project.keep_take _ _).symm

namespace PField
variable [∀ i, Field (K i)] (hK : PField X K)
include hK

theorem denseRead (hp : P X p) (hk : P X k) :
    P X (fun i => (Dense.read (p i) (k i)).val) :=
  ((hp.get? hk).getD hK.zero).congr fun _ => (Project.read_get _ _).symm

theorem denseZip {f : ∀ i, K i → K i → K i} (hf : PF₂ X f) (hz : ∀ i, f i 0 0 = 0)
    (hp : P X p) (hq : P X q) :
    P X (fun i => (Dense.zip (f i) (p i) (q i)).val) := by
  have hs := (hp.length.nmax hq.length).range (hp.length_small.max hq.length_small)
  refine (hs.map (f := fun i j =>
    f i (Dense.read (p i) j).val (Dense.read (q i) j).val) ?_).congr
      (fun i => (Project.zip_range _ (hz i) _ _).symm)
  intro J Y σ h j _ hj
  exact hf h ((hK.pull h).denseRead (hp.pull h) hj) ((hK.pull h).denseRead (hq.pull h) hj)

theorem denseCellAdd (hp : P X p) (hq : P X q) :
    P X (fun i => (Dense.add (p i) (q i)).val) :=
  hK.denseZip hK.addFn (fun _ => zero_add _) hp hq

theorem denseSub (hp : P X p) (hq : P X q) :
    P X (fun i => (Dense.sub (p i) (q i)).val) := by
  refine hK.denseZip (f := fun _ a b => a-b) ?_ (fun _ => sub_self _) hp hq
  intro J Y σ h a b ha hb
  exact (hK.pull h).sub ha hb

theorem denseCellScale {a : ∀ i, K i} (ha : P X a) (hp : P X p) :
    P X (fun i => (Dense.scale (a i) (p i)).val) := by
  refine (hp.map (f := fun i b => a i * b) ?_).congr fun _ => (Project.scale_map _ _).symm
  intro J Y σ h b _ hb
  exact hK.mulFn h (ha.pull h) hb

theorem denseCellMul (hp : P X p) (hq : P X q) :
    P X (fun i => (Dense.mul (p i) (q i)).val) := by
  have hf : PF₂ X (fun i => Project.mulStep (q i)) := by
    intro J Y σ h a r ha hr
    exact (hK.pull h).denseCellAdd ((hK.pull h).denseCellScale ha (hq.pull h))
      ((hK.zero.pull h).cons hr)
  obtain ⟨d,hd⟩ := hK.bounded.list (hp.length_small.add hq.length_small)
  refine (hp.foldr (z := fun _ => []) P.nil hf ⟨d,?_⟩).congr fun _ => (Project.mul_fold _ _).symm
  intro i j _
  rw [← Project.mul_fold]
  have hl := Dense.length_mul ((p i).drop j) (q i)
  exact hd i ⟨_,hl.trans (by rw [List.length_drop]; omega)⟩

theorem jetMul (hk : P X k) (hp : P X p) (hq : P X q) :
    P X (fun i => (Jet.mul (k i) (p i) (q i)).val) :=
  (hK.denseCellMul (hp.denseKeep hk.succ) (hq.denseKeep hk.succ)).denseKeep hk.succ

theorem jetAdd (hk : P X k) (hp : P X p) (hq : P X q) :
    P X (fun i => (Jet.add (k i) (p i) (q i)).val) :=
  hK.denseCellAdd (hp.denseKeep hk.succ) (hq.denseKeep hk.succ)

theorem jetSub (hk : P X k) (hp : P X p) (hq : P X q) :
    P X (fun i => (Jet.sub (k i) (p i) (q i)).val) :=
  hK.denseSub (hp.denseKeep hk.succ) (hq.denseKeep hk.succ)

end PField
end ECSolve.TraceCRT.BinaryPT
