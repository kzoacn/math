import ECSolve.TraceReadRoots
import ECSolve.PrimaryField

/-!
# Polynomial bit programs for the dense coefficient arithmetic

The polynomial-time programs return the exact coefficient lists of the
instrumented routines, including trailing zeros. A descending Horner fold
maintains bounded quotient and remainder lists. Its binary program therefore
has polynomial cost even for a divisor with many trailing zeros.
-/

namespace ECSolve.TraceRead.Dense

variable {k : Type} [Field k]

theorem coeff_getD (p : List k) (i : ℕ) : (decode p).coeff i = p.getD i 0 := by
  induction p generalizing i with
  | nil => simp
  | cons a p ih =>
    cases i with
    | zero => rw [coeff_cons_zero,List.getD_cons_zero]
    | succ i => rw [coeff_cons_succ,List.getD_cons_succ,ih]

omit [Field k] in
theorem keep_take (p : List k) (d : ℕ) : p.take d = (keep p d).val := by
  induction p generalizing d with
  | nil => simp [keep]
  | cons a p ih =>
    cases d with
    | zero => rfl
    | succ d => rw [keep,List.take_succ_cons,ih]

theorem tabulate_zip (f : k → k → k) (h : f 0 0 = 0) (p q : List k) :
    (List.range (max p.length q.length)).map (fun i => f (p.getD i 0) (q.getD i 0)) =
      (zip f p q).val := by
  apply List.ext_getElem (by rw [List.length_map,List.length_range,(zip_spec _ _ _).1])
  intro i _ hi
  rw [List.getElem_map,List.getElem_range,← coeff_getD,← coeff_getD,← coeff_zip _ h,
    coeff_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]

theorem map_scale (b : k) (p : List k) : p.map (fun x => b * x) = (scale b p).val := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [List.map_cons,ih,scale]

theorem fold_mul (p q : List k) :
    p.foldr (fun a u => (add (scale a q).val (0 :: u)).val) [] = (mul p q).val := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [List.foldr_cons,ih,mul]

def qrStep (q : List k) (d : ℕ) (c a : k) (u : List k × List k) : List k × List k :=
  let z := (cancel q d c (a :: u.2)).val
  (z.1 :: u.1, z.2)

theorem fold_qr (q : List k) (d : ℕ) (c : k) (p : List k) :
    p.foldr (qrStep q d c) ([],[]) = (qr q d c p).val := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [List.foldr_cons,ih]; rfl

variable [DecidableEq k]

def leadStep (a : k) : Option (ℕ × k) → Option (ℕ × k)
  | none => if a = 0 then none else some (0,a)
  | some (d,b) => some (d+1,b)

theorem fold_lead (p : List k) : p.foldr leadStep none = (lead p).val := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.foldr_cons,ih]
    simp only [lead]
    cases (lead p).val <;> rfl

end ECSolve.TraceRead.Dense

namespace ECSolve.TraceCRT.BinaryPT.PField

open TraceRead

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
  {p q : ∀ i, List (K i)} {c : ∀ i, K i} {d : I → ℕ}

theorem traceRead (hk : PField X K) (hp : P X p) (hd : P X d) :
    P X (fun i => (Dense.read (p i) (d i)).val) :=
  (hp.listGetD hd hk.zero).congr fun _ => by rw [Dense.read_val,Dense.coeff_getD]

omit [∀ i, Field (K i)] in
theorem traceKeep (hp : P X p) (hd : P X d) : P X (fun i => (Dense.keep (p i) (d i)).val) :=
  (hp.take hd).congr fun _ => Dense.keep_take _ _

theorem traceAdd (hk : PField X K) (hp : P X p) (hq : P X q) :
    P X (fun i => (Dense.add (p i) (q i)).val) := by
  refine ((hp.length.nmax hq.length).tabulate (hp.length_small.max hq.length_small)
    (g := fun i j => (p i).getD j 0 + (q i).getD j 0) ?_).congr fun i =>
      Dense.tabulate_zip (· + ·) (zero_add _) _ _
  intro J Y σ h j _ hj
  have hf := hk.pull h
  exact hf.add ((hp.pull h).listGetD hj hf.zero) ((hq.pull h).listGetD hj hf.zero)

theorem traceSub (hk : PField X K) (hp : P X p) (hq : P X q) :
    P X (fun i => (Dense.sub (p i) (q i)).val) := by
  refine ((hp.length.nmax hq.length).tabulate (hp.length_small.max hq.length_small)
    (g := fun i j => (p i).getD j 0 - (q i).getD j 0) ?_).congr fun i =>
      Dense.tabulate_zip (· - ·) (sub_self _) _ _
  intro J Y σ h j _ hj
  have hf := hk.pull h
  exact hf.sub ((hp.pull h).listGetD hj hf.zero) ((hq.pull h).listGetD hj hf.zero)

theorem traceScale (hk : PField X K) (hc : P X c) (hp : P X p) :
    P X (fun i => (Dense.scale (c i) (p i)).val) := by
  refine (hp.map (f := fun i x => c i * x) ?_).congr fun _ => Dense.map_scale _ _
  intro J Y σ h x _ hx
  exact (hk.pull h).mul (hc.pull h) hx

theorem traceMul (hk : PField X K) (hp : P X p) (hq : P X q) :
    P X (fun i => (Dense.mul (p i) (q i)).val) := by
  refine (hp.foldr
    (f := fun i a u => (Dense.add (Dense.scale a (q i)).val (0 :: u)).val)
    (P.nil (A := K)) ?_ ?_).congr fun _ => Dense.fold_mul _ _
  · intro J Y σ h a u ha hu
    have hf := hk.pull h
    exact hf.traceAdd (hf.traceScale ha (hq.pull h)) (hf.zero.cons hu)
  · obtain ⟨k,hk'⟩ := hk.bounded.list (hp.length_small.add hq.length_small)
    refine ⟨k, fun i j _ => ?_⟩
    rw [Dense.fold_mul]
    exact hk' i ⟨_,(Dense.length_mul _ _).trans (Nat.add_le_add_right
      (by rw [List.length_drop]; exact Nat.sub_le _ _) _)⟩

theorem traceCancel (hk : PField X K) (hq : P X q) (hd : P X d) (hc : P X c)
    (hp : P X p) : P X (fun i => (Dense.cancel (q i) (d i) (c i) (p i)).val) := by
  have hb := hk.mul (hk.traceRead hp hd) hc
  exact hb.pair (traceKeep (hk.traceSub hp (hk.traceScale hb hq)) hd)

theorem traceQR (hk : PField X K) (hq : P X q) (hd : P X d) (hs : Small X d)
    (hc : P X c) (hp : P X p) : P X (fun i => (Dense.qr (q i) (d i) (c i) (p i)).val) := by
  refine (hp.foldr (f := fun i => Dense.qrStep (q i) (d i) (c i))
    ((P.nil (A := K)).pair (P.nil (A := K))) ?_ ?_).congr fun _ => Dense.fold_qr _ _ _ _
  · intro J Y σ h a u ha hu
    have ht := (hk.pull h).traceCancel (hq.pull h) (hd.pull h) (hc.pull h) (ha.cons hu.snd)
    exact (ht.fst.cons hu.fst).pair ht.snd
  · obtain ⟨k,hk'⟩ := (hk.bounded.list hp.length_small).prod (hk.bounded.list hs)
    refine ⟨k, fun i j _ => ?_⟩
    rw [Dense.fold_qr]
    obtain ⟨hlen,hrem⟩ := Dense.length_qr (q i) (d i) (c i) ((p i).drop j)
    exact hk' i (⟨_,hlen.le.trans (by rw [List.length_drop]; exact Nat.sub_le _ _)⟩,⟨_,hrem⟩)

variable [∀ i, DecidableEq (K i)]

theorem traceLead (hk : PField X K) (hp : P X p) :
    P X (fun i => (Dense.lead (p i)).val) := by
  refine (hp.foldr (f := fun _ => Dense.leadStep)
    (P.none X (fun i => ℕ × K i)) ?_ ?_).congr fun _ => Dense.fold_lead _
  · intro J Y σ h a u ha hu
    apply hu.optionCases
    · intro T Z τ g hn
      have ht := ((hk.pull h).pull g).isZero (ha.pull g)
      apply (ht.ite (P.none Z (fun t => ℕ × K (σ (τ t))))
        ((P.const Z (0 : ℕ)).pair (ha.pull g)).some).congr
      intro t
      rw [hn t]; rfl
    intro T Z τ g v hv hval
    apply (hval.fst.succ.pair hval.snd).some.congr
    intro t
    rw [hv t]; rfl
  · obtain ⟨k,hk'⟩ := ((Bounded.fin hp.length).prod hk.bounded).option
    refine ⟨k, fun i j _ => ?_⟩
    rw [Dense.fold_lead]
    cases h : (Dense.lead ((p i).drop j)).val with
    | none => exact hk' i none
    | some z =>
      obtain ⟨d,b⟩ := z
      have hd := (Dense.lead_info h).2.1
      rw [List.length_drop] at hd
      exact hk' i (some (⟨d,hd.trans_le (Nat.sub_le _ _)⟩,b))

theorem traceTrim (hk : PField X K) (hp : P X p) :
    P X (fun i => (Dense.trim (p i)).val) := by
  apply (hk.traceLead hp).optionCases
  · intro J Y σ _ hn
    exact (P.nil (X := Y) (A := fun j => K (σ j))).congr fun j => by
      simp only [Dense.trim,hn j]
  intro J Y σ h a ha hv
  exact (traceKeep (hp.pull h) hv.fst.succ).congr fun j => by simp only [Dense.trim,ha j]

theorem traceDivRem (hk : PField X K) (hp : P X p) (hq : P X q) :
    P X (fun i => (Dense.divRem (p i) (q i)).val) := by
  apply (hk.traceLead hq).optionCases
  · intro J Y σ h hn
    exact ((P.nil (X := Y) (A := fun j => K (σ j))).pair (hp.pull h)).congr fun j => by
      simp only [Dense.divRem,hn j]
  intro J Y σ h a ha hv
  have hs : Small Y (fun j => (a j).1) := (hq.pull h).length_small.mono fun j =>
    (Dense.lead_info (show (Dense.lead (q (σ j))).val = some ((a j).1,(a j).2) from
      ha j)).2.1.le
  have hf := hk.pull h
  exact (hf.traceQR (hq.pull h) hv.fst hs (hf.inv hv.snd) (hp.pull h)).congr fun j => by
    simp only [Dense.divRem,ha j]

theorem traceDiv (hk : PField X K) (hp : P X p) (hq : P X q) :
    P X (fun i => (Dense.div (p i) (q i)).val) := (hk.traceDivRem hp hq).fst

theorem traceRem (hk : PField X K) (hp : P X p) (hq : P X q) :
    P X (fun i => (Dense.rem (p i) (q i)).val) := (hk.traceDivRem hp hq).snd

end ECSolve.TraceCRT.BinaryPT.PField
