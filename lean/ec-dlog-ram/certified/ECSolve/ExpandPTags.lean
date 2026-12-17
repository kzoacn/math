import ECSolve.ExpandPExternal

/-!
# Binary programs for the theta and quotient exponents

The sign is an integer exponent of the unit minus one. The triangular
powers are evaluated before entering the coefficient field, so none
of these formulas divides by two in the field.
-/

namespace ECSolve.Expand.Bits

open ECSolve.TraceCRT.BinaryPT ECIdentity ECIdentity.Digits
open ECIdentity.Joint ECIdentity.ExplicitPowers

attribute [local instance] Pullback.colOrder

variable {I : Type} {X : I → Tree} {d a b : I → ℕ}
    {s : I → Fin 4} {p : I → Triple} {l : I → ℤ} {v : ∀ i, Col (d i) → ℤ}

theorem intCases {A B : I → Type} [∀ i, Pack (A i)] [∀ i, Pack (B i)]
    {f : ∀ i, A i → ℤ} {g : ∀ i, B i → ℤ} (hf : PF X f) (hg : PF X g) :
    PF X (fun i => Sum.elim (f i) (g i)) := by
  intro J Y σ h x hx
  exact hx.sumElim (f := fun i => f (σ i)) (g := fun i => g (σ i))
    (fun {_ _ _} t {_} y => hf (h.trans t) y)
    (fun {_ _ _} t {_} y => hg (h.trans t) y)

theorem choose (hl : P X l) : P X (fun i => Scales.chooseTwo (l i)) :=
  (hl.imul (hl.isub (P.const X (1:ℤ)))).idiv (P.const X (2:ℤ))

theorem triangle (hl : P X l) : P X (fun i => Duplication.degree (l i)) :=
  (hl.imul (hl.isub (P.const X (1:ℤ)))).itoNat.ndiv (P.const X 2)

theorem jointIndex (hs : P X s) (hp : P X p) :
    P X (fun i => jIndex (s i) (p i)) :=
  (hp.fst.iadd hp.snd.fst.intCast).iadd hs.finVal.intCast

theorem sign (hs : P X s) (hp : P X p) :
    P X (fun i => signExp (s i) (p i)) :=
  (hs.finVal.nlt (P.const X 2)).ite (jointIndex hs hp)
    ((hp.fst.iadd hp.snd.fst.intCast).iadd
      ((hs.finVal.eq (P.const X 2)).ite (P.const X (0:ℤ)) (P.const X (1:ℤ))))

theorem arg (hb : P X b) (hs : P X s) (hp : P X p) :
    P X (fun i => argExp (b i) (s i) (p i)) :=
  (hs.finVal.nlt (P.const X 2)).ite
    ((hb.intCast.imul (hp.fst.isub hp.snd.fst.intCast)).iadd hp.snd.snd.intCast)
    ((hb.intCast.imul hp.fst).iadd
      ((hs.finVal.eq (P.const X 2)).ite hp.snd.snd.intCast
        (hp.snd.snd.intCast.ineg.isub (P.const X (1:ℤ)))))

theorem parameter (hs : P X s) (hp : P X p) :
    P X (fun i => tExp (s i) (p i)) :=
  (hs.finVal.nlt (P.const X 2)).ite (triangle (jointIndex hs hp).ineg)
    (((triangle hp.fst).nadd (triangle hp.snd.fst.intCast.ineg)).nadd
      (hp.snd.fst.nmul hp.snd.snd))

theorem ordinaryTag (hd : P X d) (hs : Small X d) (hv : PF X v) (hl : P X l) :
    PF X (fun i => ordinaryE (a := a i) (v i) (l i)) := by
  unfold ordinaryE
  apply intCases
  · intro J Y σ t u hu
    exact (hu.finVal.eq (P.const Y 0)).ite (hl.pull t) ((hu.finVal.eq (P.const Y 1)).ite
      (((scaleD hd hs hv).pull t).isub (P.const Y (1:ℤ))) (P.const Y (0:ℤ)))
  apply intCases
  · intro J Y σ t u hu
    exact (choose (hv t hu)).iadd ((hv t hu).imul (hl.pull t))
  apply intCases
  · intro J Y σ t u hu
    exact (scaleA (hd.pull t) (hs.pull t) (hv.pull t) hu).ineg
  apply intCases
  · intro J Y σ t u hu
    exact (scaleB (hd.pull t) (hv.pull t) hu.fst hu.snd).ineg
  · exact fun {_ Y _} _ {_} _ => P.const Y (0:ℤ)

theorem quotientTag (hd : P X d) (hs : Small X d) (hv : PF X v) (hb : P X b)
    (hm : P X s) (hp : P X p) :
    PF X (fun i => quotientE (a := a i) (v i) (b i) (s i) (p i)) := by
  have hb₂ := hb.intCast.ipow (P.const X 2) (Small.const X 2)
  have hfactor := (P.const X (1:ℤ)).isub hb₂
  unfold quotientE
  apply intCases
  · intro J Y σ t u hu
    exact (hu.finVal.eq (P.const Y 0)).ite ((sign hm hp).pull t)
      ((hu.finVal.eq (P.const Y 1)).ite
        (((hb₂.isub (P.const X (1:ℤ))).imul (scaleD hd hs hv)).pull t)
        (P.const Y (-1:ℤ)))
  apply intCases
  · intro J Y σ t u hu
    have h := hv t hu
    exact ((choose ((hb.intCast.pull t).imul h)).isub (choose h)).iadd
      (h.imul ((arg hb hm hp).pull t))
  apply intCases
  · intro J Y σ t u hu
    exact (hfactor.pull t).imul (scaleA (hd.pull t) (hs.pull t) (hv.pull t) hu)
  apply intCases
  · intro J Y σ t u hu
    exact (hfactor.pull t).imul (scaleB (hd.pull t) (hv.pull t) hu.fst hu.snd)
  · exact fun {_ Y _} _ {_} _ => P.const Y (0:ℤ)

theorem externalTag {q : ∀ i, Fin (a i) → ℤ} (hq : PF X q) :
    PF X (fun i => externalE (ι := Col (d i)) (q i)) := by
  unfold externalE
  apply intCases
  · exact fun {_ Y _} _ {_} _ => P.const Y (0:ℤ)
  apply intCases
  · exact fun {_ Y _} _ {_} _ => P.const Y (0:ℤ)
  apply intCases
  · exact fun {_ Y _} _ {_} _ => P.const Y (0:ℤ)
  apply intCases
  · exact fun {_ Y _} _ {_} _ => P.const Y (0:ℤ)
  · exact hq

end ECSolve.Expand.Bits
