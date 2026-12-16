import ECSolve.GaussArithmetic
import ECSolve.GaussOuter

/-!
# Binary programs for inverse roots and unit characters

The two square-root formulas use integer square roots after clearing
the rational denominators. The list of approximate inverse roots is
multiplied by an exact rational fold. A common denominator bound covers
every partial product.
-/

namespace ECSolve.Gauss.Program
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT
open ECSolve.Integral (Height Denom)
open ECSolve.Integral.Program (power_program factorial pi_program pair_height pair_denom
  pair_width width_small pairWidth)
open BinaryEC BinaryEC.ThetaBox

variable {I : Type} {X : I → Tree} {n k : I → ℕ} {z : I → Cq} {q u v : I → ℚ}

theorem square (hq : P X q) : P X (fun i => q i ^ 2) :=
  hq.qpow (P.const X 2) (Small.const X 2)

theorem upper_num (hn : P X n) (hs : Small X n) (hq : P X q) :
    P X (fun i => InverseRoot.upperNum (n i) (q i)) :=
  ((hq.qnum.natAbs.nmul (((P.const X 2).npow hn hs).npow_const 2)).ndiv hq.qden).nsqrt.succ

theorem upper (hn : P X n) (hs : Small X n) (hq : P X q) :
    P X (fun i => InverseRoot.upper (n i) (q i)) :=
  (upper_num hn hs hq).qnat.qdiv ((P.const X (2:ℚ)).qpow hn hs)

theorem inverse_numerators (hn : P X n) (hs : Small X n) (hu : P X u) (hv : P X v) :
    P X (fun i => InverseRoot.numerators (n i) (u i) (v i)) := by
  have hr := upper ((P.const X 2).nmul hn) ((Small.const X 2).mul hs)
    ((square hu).qadd (square hv))
  have hr' := (upper_num hn hs ((hr.qadd hu).qdiv (P.const X 2))).intCast
  have hi := (upper_num hn hs ((hr.qsub hu).qdiv (P.const X 2))).intCast
  exact hr'.pair ((hv.qlt (P.const X 0)).ite hi.ineg hi)

theorem root_inv (hn : P X n) (hs : Small X n) (hz : P X z) :
    P X (fun i => Cq.rootInv (n i) (z i)) := by
  have ht := (square hz.fst).qadd (square hz.snd)
  have ha := inverse_numerators hn.succ.succ hs.succ.succ
    (hz.snd.qdiv ht) (hz.fst.qdiv ht)
  have hd := (P.const X (2:ℚ)).qpow hn.succ.succ hs.succ.succ
  exact (ha.fst.qint.qdiv hd).pair (ha.snd.qint.qdiv hd)

theorem power_eq (z : Cq) (n : ℕ) : ECSolve.Integral.power z n = Cq.power z n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ECSolve.Integral.power,Cq.power,ih]; rfl

theorem power (hz : P X z) (hn : P X n) (hs : Small X n) :
    P X (fun i => Cq.power (z i) (n i)) :=
  (power_program hz hn hs).congr fun _ => power_eq _ _

theorem phase_power_eq (q : ℚ) (n : ℕ) :
    Cq.power (0,q) n = phasePower q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Cq.power,phasePower,ih]
    simp [Cq.prod,mul_comm]

theorem phase_power (hq : P X q) (hn : P X n) (hs : Small X n) :
    P X (fun i => phasePower (q i) (n i)) :=
  (power ((P.const X (0:ℚ)).pair hq) hn hs).congr fun _ => phase_power_eq _ _

theorem partial_phase (hq : P X q) (hn : P X n) (hs : Small X n) :
    P X (fun i => phasePartial (q i) (n i)) := by
  unfold phasePartial
  refine hn.qpairSumRange hs ?_
  intro J Y σ he a ha hp
  have hu : Small Y a := (hs.pull he).mono fun i => (ha i).le
  have ht := phase_power (hq.pull he) hp hu
  have hf := (factorial hp hu).qnat
  exact (ht.fst.qdiv hf).pair (ht.snd.qdiv hf)

theorem phase_fraction (hq : P X q) : P X (fun i => phaseFraction (q i)) :=
  hq.qsub hq.qfloor.qint

theorem unit_phase (hn : P X n) (hs : Small X n) (hq : P X q) :
    P X (fun i => unitPhasePair (n i) (q i)) := by
  have ht := ((P.const X (2:ℚ)).qmul (pi_program hn.succ hs.succ)).qmul (phase_fraction hq)
  exact partial_phase ht (hn.nadd (P.const X 33)) (hs.add (Small.const X 33))

def multiply (xs : List Cq) : Cq := xs.foldr (fun a b => Cq.prod b a) (1,0)

theorem multiply_height (xs : List Cq) :
    ∃ D, Denom D (encode xs).width ∧
      Height D (encode xs).width (Moment.embed (embedPair (multiply xs))) := by
  induction xs with
  | nil =>
    refine ⟨1,⟨by decide,by rw [width_encode_nil];decide⟩,?_⟩
    simp only [multiply,List.foldr_nil,Cq.one_embed,map_one]
    exact ⟨by simp,by rw [norm_one]; exact one_le_pow₀ (by norm_num)⟩
  | cons z xs ih =>
    obtain ⟨D,hD,hh⟩ := ih
    have ht : (encode xs).width + (encode z).width ≤ (encode (z::xs)).width := by
      rw [width_encode_cons]
      omega
    refine ⟨_,(hD.mul (pair_denom z)).mono ht,?_⟩
    change Height _ _ (Moment.embed (embedPair (Cq.prod (multiply xs) z)))
    rw [Cq.prod_embed,map_mul]
    exact (hh.mul (pair_height z)).mono ht

theorem multiply_width (xs : List Cq) :
    (encode (multiply xs)).width ≤ pairWidth ((encode xs).width + (encode xs).width) := by
  obtain ⟨_,hd,hh⟩ := multiply_height xs
  exact pair_width (hh.pair hd)

theorem multiply_program {xs : I → List Cq} (hx : P X xs) :
    P X (fun i => multiply (xs i)) := by
  refine hx.foldr (f:=fun _ a b => Cq.prod b a) (P.const X ((1,0):Cq))
    (fun {_ _ _} _ {_ _} ha hb => prod hb ha) ?_
  obtain ⟨l,hl⟩ := width_small (hx.width.add hx.width)
  refine ⟨l,fun i j _ => (multiply_width _).trans (le_trans ?_ (hl i))⟩
  have hw := width_encode_drop_le (xs i) j
  unfold pairWidth ECSolve.Integral.Program.ratWidth
  dsimp only
  omega

theorem roots_eq (n : ℕ) (xs : List Cq) :
    multiply (xs.map (Cq.rootInv n)) = Cq.roots n xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    change Cq.prod (multiply _) (Cq.rootInv n z) = _
    rw [ih,Cq.roots]

theorem roots (hn : P X n) (hs : Small X n) {xs : I → List Cq} (hx : P X xs) :
    P X (fun i => Cq.roots (n i) (xs i)) := by
  have h : P X (fun i => (xs i).map (Cq.rootInv (n i))) := by
    refine hx.map ?_
    intro J Y σ he a _ ha
    exact root_inv (hn.pull he) (hs.pull he) ha
  exact (multiply_program h).congr fun _ => roots_eq _ _

theorem product_program (hn : P X n) (hs : Small X n) {t : I → ℤ} (ht : P X t)
    (hk : P X k) (hb : Small X k) (hq : P X q) {xs : I → List Cq} (hx : P X xs) :
    P X (fun i => product (n i) (t i) (k i) (q i) (xs i)) := by
  have hr := power (root_inv hn hs (P.const X ((0,3):Cq))) hk hb
  have hv := prod (ht.qint.pair (P.const X (0:ℚ))) hr
  exact prod (prod hv (unit_phase hn hs hq)) (roots hn hs hx)

end ECSolve.Gauss.Program
