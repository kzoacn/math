import ECSolve.PrimaryPower
import ECSolve.PrimaryField

/-!
# Uniform programs for order recovery and digit lifting

The loop bounds are numerical bounds on the exponent of the annihilating
prime power. Each previous answer is bounded by the corresponding prefix
modulus, independently of the behavior of the digit routine.
-/

namespace ECSolve.Primary

open ECSolve.TraceCRT.BinaryPT

variable {I J : Type} {X : I → Tree} {Y : J → Tree} {σ : J → I}

/-- A uniformly encoded additive group with polynomial-time operations. -/
structure GroupProgram (X : I → Tree) (G : I → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Pack (G i)] : Prop where
  bounded : Bounded X G
  faithful : ∀ i, FaithfulPack (G i)
  zero : P X (fun i => (0 : G i))
  addFn : PF₂ X (fun i (u v : G i) => u+v)
  negFn : PF X (fun i (u : G i) => -u)

namespace GroupProgram

variable {G : I → Type} [∀ i, AddCommGroup (G i)] [∀ i, Pack (G i)]
  {A B : ∀ i, G i} {l a b k u n : I → ℕ}
  {f : ∀ i, G i → G i → ℕ}

theorem pull (h : GroupProgram X G) (s : Sub X Y σ) :
    GroupProgram Y (fun j => G (σ j)) where
  bounded := h.bounded.pull s
  faithful j := h.faithful (σ j)
  zero := h.zero.pull s
  addFn := fun {_ _ _} t {_ _} ha hb => h.addFn (s.trans t) ha hb
  negFn := fun {_ _ _} t {_} ha => h.negFn (s.trans t) ha

theorem sub (h : GroupProgram X G) (hA : P X A) (hB : P X B) :
    P X (fun i => A i - B i) :=
  (h.addFn (.self X) hA (h.negFn (.self X) hB)).congr fun _ => (sub_eq_add_neg _ _).symm

theorem nsmul (h : GroupProgram X G) (hn : P X n) (hA : P X A) :
    P X (fun i => n i • A i) :=
  P.addMonoidNSMul h.zero h.addFn h.bounded hn hA

variable [∀ i, DecidableEq (G i)]

theorem eq (h : GroupProgram X G) (hA : P X A) (hB : P X B) :
    P X (fun i => decide (A i = B i)) := by
  have := h.faithful
  exact hA.eq hB

theorem scan (h : GroupProgram X G) (hl : P X l) (ha : P X a) (hs : Small X a)
    (hA : P X A) : P X (fun i => orderScan (l i) (A i) (a i)) := by
  refine ha.loop hs (fun i j => orderScan (l i) (A i) j) ?_ ((P.const X 0).pair hA) ?_
  · obtain ⟨d,hd⟩ := h.bounded
    obtain ⟨e,he⟩ := (ha.width.add ((Small.width X).cap d)).succ
    refine ⟨e,fun i j hj => le_trans ?_ (he i)⟩
    rw [width_encode_prod]
    exact Nat.succ_le_succ (Nat.add_le_add (Nat.succ_le_succ
      (Nat.size_le_size ((orderScan_le ..).trans hj))) (hd i _))
  intro J Y σ s j _ hj hu
  have hg := h.pull s
  exact (((hg.eq hu.snd hg.zero).ite hu.fst hj.succ).pair (hg.nsmul (hl.pull s) hu.snd))

theorem digitStep (h : GroupProgram X G) (hl : P X l) (hb : P X b) (hs : Small X b)
    (hA : P X A) (hB : P X B) (hf : PF₂ X f) (hk : P X k) (hks : Small X k)
    (hu : P X u) :
    P X (fun i => advance (l i) (b i) (A i) (B i) (f i) (k i) (u i)) := by
  have hR := h.nsmul (hl.npow (hb.nsub (P.const X 1)) (hs.mono (fun i => Nat.sub_le _ _))) hA
  have hT := h.nsmul (hl.npow ((hb.nsub (P.const X 1)).nsub hk)
    (hs.mono (fun _ => (Nat.sub_le _ _).trans (Nat.sub_le _ _)))) (h.sub hB (h.nsmul hu hA))
  have hd := (hf.apply hR hT).nmod hl
  exact (h.eq hT (h.nsmul hd hR)).ite (hu.nadd ((hl.npow hk hks).nmul hd)).some
    (P.none X (fun _ => ℕ))

theorem liftDigits (h : GroupProgram X G) (hl : P X l) (hlp : ∀ i, 0 < l i)
    (hb : P X b) (hs : Small X b) (hA : P X A) (hB : P X B) (hf : PF₂ X f) :
    P X (fun i => levels (l i) (b i) (A i) (B i) (f i) (b i)) := by
  have hm := hl.npow hb hs
  refine hb.loop hs (fun i j => levels (l i) (b i) (A i) (B i) (f i) j) ?_ ?_ ?_
  · obtain ⟨d,hd⟩ := hm.width.succ.succ
    refine ⟨d,fun i j hj => le_trans ?_ (hd i)⟩
    dsimp only
    cases he : levels (l i) (b i) (A i) (B i) (f i) j with
    | none =>
      rw [width_encode_none]
      exact Nat.succ_le_succ (Nat.zero_le _)
    | some v =>
      have hv := levels_bound (hlp i) _ _ _ _ _ he
      rw [width_encode_some]
      exact Nat.add_le_add (Nat.succ_le_succ (Nat.size_le_size
        (hv.le.trans (Nat.pow_le_pow_right (hlp i) hj)))) le_rfl
  · exact (h.eq (h.nsmul hm hB) h.zero).ite (P.const X (some 0)) (P.const X (none : Option ℕ))
  intro J Y σ s j hj hjp hu
  have hjs : Small Y j := (hs.pull s).mono fun t => (hj t).le
  apply hu.optionBind
  intro L Z τ t v hv
  have st := s.trans t
  exact (h.pull st).digitStep (hl.pull st) (hb.pull st) (hs.pull st)
    (hA.pull st) (hB.pull st) (hf.pull st) (hjp.pull t) (hjs.pull t) hv

theorem power (h : GroupProgram X G) (hl : P X l) (hlp : ∀ i, 0 < l i)
    (ha : P X a) (hs : Small X a) (hA : P X A) (hB : P X B) (hf : PF₂ X f) :
    P X (fun i => solvePower (l i) (a i) (A i) (B i) (f i)) := by
  have hb := (h.scan hl ha hs hA).fst
  have hbs := hs.mono (g := fun i => (orderScan (l i) (A i) (a i)).1)
    (fun _ => orderScan_le ..)
  exact (hl.npow hb hbs).pair (h.liftDigits hl hlp hb hbs hA hB hf)

theorem parity (h : GroupProgram X G) : PF₂ X (fun i => parityDigit (G := G i)) := by
  intro J Y σ s _ _ _ hB
  have hg := h.pull s
  exact (hg.eq hB hg.zero).ite (P.const Y 0) (P.const Y 1)

theorem two (h : GroupProgram X G) (ha : P X a) (hs : Small X a) (hA : P X A) (hB : P X B) :
    P X (fun i => solvePower 2 (a i) (A i) (B i) parityDigit) :=
  h.power (P.const X 2) (fun _ => by decide) ha hs hA hB h.parity

end GroupProgram
end ECSolve.Primary
