import ECSolve.ScalarPIterate

/-!
# Programs for trial division, root search and the small lookup tables
-/

namespace ECSolve.Scalar

open ECSolve.TraceCRT.BinaryPT ECIdentity ECIdentity.Reassembly

variable {I : Type} {X : I → Tree} {D A ℓ n : I → ℕ}

theorem primeTest_bits (hn : P X n) (hs : Small X n) :
    P X (fun i => primeTest (n i)) := by
  unfold primeTest
  refine ((P.const X 2).nle hn).band ((hn.range hs).all ?_)
  intro J Y ι s j _ hj
  exact (((hn.pull s).nmod hj).eq (P.const Y 0)).bnot.bor (hj.eq (P.const Y 1))

theorem limit_bits (hD : P X D) (hA : P X A) : P X (fun i => scanLimit (D i) (A i)) := by
  have hx := hD.succ.succ.nadd (hA.nadd (P.const X 4))
  exact ((P.const X 16).nmul hx).nmul ((P.const X 1).nadd hx.clog_two)

theorem limit_small (hD : P X D) (hA : P X A) (hs : Small X D) (ht : Small X A) :
    Small X (fun i => scanLimit (D i) (A i)) := by
  have hx := hD.succ.succ.nadd (hA.nadd (P.const X 4))
  exact ((Small.const X 16).mul (hs.succ.succ.add (ht.add (Small.const X 4)))).mul
    ((Small.const X 1).add hx.small_clog_two)

theorem primeList_bits (hD : P X D) (hA : P X A) (hs : Small X D) (ht : Small X A) :
    P X (fun i => primeList (D i) (A i)) := by
  unfold primeList
  refine ((limit_bits hD hA).succ.range (limit_small hD hA hs ht).succ).filter ?_
  intro J Y ι s j hj hj'
  exact (hD.succ.pull s |>.nlt hj').band (primeTest_bits hj'
    (((limit_small hD hA hs ht).pull s).mono fun t =>
      Nat.le_of_lt_succ (List.mem_range.mp (hj t))))

theorem firstHit_bits {f : I → ℕ → Bool} (hn : P X n) (hs : Small X n)
    (hf : PF X f) : P X (fun i => firstHit (n i) (f i)) := by
  exact ((hn.range hs).find? (p := f) (fun {_ _ _} s {_} _ hx => hf s hx)).getD (P.const X 0)

section Residues

variable [∀ i, NeZero (ℓ i)]

theorem rootTest_bits (hm : P X ℓ) (hs : Small X ℓ) (hn : P X n) :
    P X (fun i => rootTest (ℓ i) (n i)) := by
  have hg := hm.znatCast hn
  have hq := hm.nsub (P.const X 1)
  unfold rootTest
  refine ((hm.zpow hg hq).eq hm.zone).band ((hq.range (hs.sub _)).all ?_)
  intro J Y ι s j _ hj
  exact (hj.eq (P.const Y 0)).bor
    ((((hm.pull s).zpow (hg.pull s) hj).eq (hm.zone.pull s)).bnot)

theorem generator_bits (hm : P X ℓ) (hs : Small X ℓ) :
    P X (fun i => generator (ℓ i)) := by
  refine hm.znatCast (firstHit_bits (f := fun i => rootTest (ℓ i)) hm hs ?_)
  intro J Y ι s n hn
  exact rootTest_bits (hm.pull s) (hs.pull s) hn

theorem shortLog_bits (hm : P X ℓ) (hs : Small X ℓ)
    {g b : ∀ i, ZMod (ℓ i)} (hg : P X g) (hb : P X b) :
    P X (fun i => shortLog (g i) (b i)) := by
  unfold shortLog
  refine firstHit_bits (hm.nsub (P.const X 1)) (hs.sub _) ?_
  intro J Y ι s n hn
  exact (hb.pull s).eq ((hm.pull s).zpow (hg.pull s) hn)

variable {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)] {E : ∀ i, Encoding (K i)}

theorem digitEval_bits (hE : PEncoding X E) (hm : P X ℓ)
    {b : ∀ i, K i} {x : ∀ i, ZMod (ℓ i)} (hb : P X b) (hx : P X x) :
    P X (fun i => digitEval (E i) (b i) (x i)) := by
  unfold digitEval
  refine (PEnumerable.fin hE.dimension hE.small).sum ?_ (fun xs => hm.zsum xs)
  intro J Y ι s j hj
  have mt := hm.pull s
  exact mt.zmul (mt.znatCast (hE.digits s (hb.pull s) hj))
    (mt.zpow (hx.pull s) hj.finVal)

end Residues

end ECSolve.Scalar
