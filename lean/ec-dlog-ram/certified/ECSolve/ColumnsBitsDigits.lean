import ECSolve.ColumnsBitsTable

/-!
# Uniform binary computation of digit schedules

The radix may itself be large. Only the number of digits has to be
polynomially bounded. Every exponentiation used to assemble an endpoint
has an exponent less than that number of digits.
-/

namespace ECSolve.Columns.Bits
open ECSolve.TraceCRT.BinaryPT ECIdentity ECIdentity.Digits

variable {I : Type} {X : I → Tree} {B d n j : I → ℕ}
    {w : ∀ i, Word (B i) (d i)}

theorem sumNat {xs : I → List ℕ} (hx : P X xs) : P X (fun i => (xs i).sum) := by
  simp only [List.sum_eq_foldr]
  apply hx.foldr_of_width_le (P.const X (0 : ℕ))
  · intro J Y σ _ a b ha hb
    exact ha.nadd hb
  · intro i a b
    simp only [width_encode_nat]
    have := size_add_le a b
    omega

theorem sumInt {xs : I → List ℤ} (hx : P X xs) : P X (fun i => (xs i).sum) := by
  simp only [List.sum_eq_foldr]
  apply hx.foldr_of_width_le (P.const X (0 : ℤ))
  · intro J Y σ _ a b ha hb
    exact ha.iadd hb
  · intro i a b
    simp only [width_encode_int]
    have := (Nat.size_le_size (Int.natAbs_add_le a b)).trans (size_add_le a.natAbs b.natAbs)
    cases decide (a+b < 0) <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega

theorem sumFinNat {f : ∀ i, Fin (n i) → ℕ} (hn : P X n) (hs : Small X n) (hf : PF X f) :
    P X (fun i => ∑ j, f i j) :=
  (sumNat (hn.ofFn hs hf)).congr fun _ => List.sum_ofFn

theorem sumFinInt {f : ∀ i, Fin (n i) → ℤ} (hn : P X n) (hs : Small X n) (hf : PF X f) :
    P X (fun i => ∑ j, f i j) :=
  (sumInt (hn.ofFn hs hf)).congr fun _ => List.sum_ofFn

theorem sumCol {f : ∀ i, Col (d i) → ℤ} (hd : P X d) (hs : Small X d) (hf : PF X f) :
    P X (fun i => ∑ j, f i j) := by
  have hl : P X (fun i => ∑ j : Fin (2*d i-1), f i (.inl j)) := by
    apply sumFinInt (leftSize hd) (leftSmall hs)
    intro J Y σ h a ha
    exact hf h (ha.inl (B := fun j => Fin (d (σ j))))
  have hr : P X (fun i => ∑ j : Fin (d i), f i (.inr j)) := by
    apply sumFinInt hd hs
    intro J Y σ h a ha
    exact hf h (ha.inr (A := fun j => Fin (2*d (σ j)-1)))
  exact (hl.iadd hr).congr fun i => (Fintype.sum_sum_type (f i)).symm

theorem digits (hB : P X B) (hs : Small X d) (hn : P X n) (hl : ∀ i, n i < B i ^ d i) :
    PF X (fun i => Digits.digits (B i) (d i) (n i) (hl i)) := by
  intro J Y σ h a ha
  have he := (hB.pull h).npow ha.finVal ((hs.pull h).mono (fun t => (a t).isLt.le))
  exact ((hn.pull h).ndiv he).nmod (hB.pull h)

theorem parts {a b : I → ℕ} (ha : P X a) (hb : P X b) :
    P X (fun i => Digits.parts (a i) (b i)) := by
  have hz := P.const X (0 : ℕ)
  have ho := P.const X (1 : ℕ)
  exact (ha.eq hz).ite (P.nil (A := fun _ => Piece)) (((ha.nmod (P.const X 2)).eq ho).ite
    (ha.pair hb).singleton (((ha.nsub ho).pair hb).cons (ho.pair hb).singleton))

theorem schedule_formula {B d : ℕ} (w : Word B d) :
    (List.ofFn fun i => Digits.parts (w i).val i.val).flatten = Digits.schedule w := by
  induction d with
  | zero => simp [Digits.schedule]
  | succ d ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, Digits.schedule]
    simpa only [Fin.val_castSucc, Fin.val_last, List.flatten_singleton] using
      congrArg (· ++ Digits.parts (w (Fin.last d)).val d) (ih (fun i => w i.castSucc))

theorem schedule (hd : P X d) (hs : Small X d) (hw : PF X w) :
    P X (fun i => Digits.schedule (w i)) := by
  have hl : P X (fun i => List.ofFn fun a => Digits.parts (w i a).val a.val) := by
    apply hd.ofFn hs
    intro J Y σ h a ha
    exact parts (hw h ha).finVal ha.finVal
  exact hl.flatten.congr fun i => schedule_formula (w i)

theorem piece (hd : P X d) (hs : Small X d) (hw : PF X w) (hj : P X j) :
    P X (fun i => Digits.piece (w i) (j i)) := by
  refine ((schedule hd hs hw).listGetD hj (P.const X ((1,0) : Piece))).congr fun i => ?_
  rw [List.getD_eq_getElem?_getD, List.getD_getElem?]
  rfl

theorem endpoint (hB : P X B) (hd : P X d) (hs : Small X d) (hw : PF X w) (hj : P X j) :
    P X (fun i => Digits.endpoint (w i) (j i)) := by
  unfold Digits.endpoint Digits.cut
  apply sumNat
  apply ((schedule hd hs hw).take hj).map
  intro J Y σ h a ha hp
  have hl : Small Y (fun t => (a t).2) :=
    (hs.pull h).mono fun t => (schedule_mem (List.mem_of_mem_take (ha t))).2.2.2.le
  exact hp.fst.nmul ((hB.pull h).npow hp.snd hl)

theorem number (hB : P X B) (hd : P X d) (hs : Small X d) (hw : PF X w) :
    P X (fun i => Digits.number (w i)) := by
  refine (endpoint hB hd hs hw (schedule hd hs hw).length).congr fun i => ?_
  exact cut_end _

end ECSolve.Columns.Bits
