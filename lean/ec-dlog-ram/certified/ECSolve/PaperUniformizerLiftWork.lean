import ECSolve.PaperUniformizerLiftSize

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset ECIdentity Joint FineDigits FineDigits.Signed Lifted Grid
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT FineDigits.Newton.Formula.Setup

def envelope (r p l s w a n u : ℕ) :=
  let f := scalarWork r p l s w
  parameterWork r l + tariff (keyCount a n) (f*u^3) +
    tariff u (f+tariff (dimCount a n) (f*u))

private theorem scale_tariff {n i b c x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hn : n ≤ i*x) (hb : b ≤ c*y) : tariff n b ≤ tariff i c * (x*y) := by
  unfold tariff
  rw [add_mul]
  refine Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity)) ?_
  rw [mul_mul_mul_comm]
  refine Nat.mul_le_mul hn ?_
  rw [add_mul]
  exact Nat.add_le_add hb (Nat.le_mul_of_pos_right _ hy)

theorem scale_fixed {b c y : ℕ} (i : ℕ) (hy : 0 < y) (hb : b ≤ c*y) :
    tariff i b ≤ tariff i c * y := by
  simpa using scale_tariff (by decide : 0 < 1) hy (Nat.mul_one i).symm.le hb

theorem estimate {r p l s w M d a n u Y : ℕ} (hy : 0 < Y)
    (hM : M+1 ≤ u*Y^2) (hd : d+1 ≤ u*Y^2) :
    work r p l s w M d a n ≤ envelope r p l s w a n u * Y^6 := by
  let f := scalarWork r p l s w
  unfold work envelope
  dsimp only
  rw [add_mul (_+_),add_mul (parameterWork ..)]
  refine Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
    (scale_fixed _ (by positivity) ?_)) ?_
  · apply (Nat.mul_le_mul_left f (Nat.pow_le_pow_left hM 3)).trans
    rw [mul_pow,← pow_mul,← mul_assoc]
  · have hh := scale_fixed (dimCount a n) (pow_pos hy 2)
      (show f*(M+1) ≤ f*u*Y^2 by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hM)
    have hh' := scale_tariff (pow_pos hy 2) (pow_pos hy 2) hd
      ((Nat.add_le_add (Nat.le_mul_of_pos_right f (pow_pos hy 2)) hh).trans_eq (add_mul _ _ _).symm)
    rw [← pow_add] at hh'
    exact hh'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (by decide)))

theorem envelope_low {u l : ℕ → ℕ → ℕ} (hu : Low u) (hl : Low l) :
    Low (fun p n => envelope (u p n) (u p n) (l p n) (u p n) (u p n) (u p n) (u p n)
      (u p n)) := by
  have x := hu.add (Low.const 1)
  have y := hl.add (Low.const 1)
  have p := ((Low.const 128).mul x).mul (y.pow 2)
  have z := (((Low.const 1).add ((x.mul y).mul x)).add hu).add hu
  have f := ((Low.const 4096).mul (x.pow 4)).mul z
  have v := (Low.const 3).mul hu
  have b := v.mono (g := fun p n => 3*u p n-1) (fun _ _ _ => Nat.sub_le ..)
  have tags := ((Low.const 3).add ((Low.const 3).mul b)).add ((Low.const 2).mul (b.pow 2))
  have t := (Low.const 1).add tags
  have i := (Low.const 1).add (hu.add (hu.mul hu))
  have ki := t.mul i
  have di := ((Low.const 1).add t).mul (i.mul (Low.const 2))
  exact (p.add (low_tariff ki (f.mul (hu.pow 3)))).add
    (low_tariff hu (f.add (low_tariff di (f.mul hu))))

theorem envelope_mono {r p l s w a n u v : ℕ} (hr : r ≤ u) (hp : p ≤ u)
    (hl : l ≤ v) (hs : s ≤ u) (hw : w ≤ u) (ha : a ≤ u) (hn : n ≤ u) :
    envelope r p l s w a n u ≤ envelope u u v u u u u u := by
  unfold envelope
  dsimp only
  have hf : scalarWork r p l s w ≤ scalarWork u u v u u := by
    unfold scalarWork
    gcongr
  have hk : keyCount a n ≤ keyCount u u := by
    unfold keyCount Expand.edgeTags
    gcongr
  have hd : dimCount a n ≤ dimCount u u := by
    unfold dimCount Expand.edgeTags
    gcongr
  unfold parameterWork tariff
  gcongr

theorem work_uniform (c : ℕ) : ∃ j, ∀ {q Y r p l s w M d a n : ℕ},
    let u := overhead c q
    1 < q → 0 < Y → r ≤ u → p ≤ u → l ≤ liftBits u u u → s ≤ u → w ≤ u →
    a ≤ u → n ≤ u → M+1 ≤ u*Y^2 → d+1 ≤ u*Y^2 →
    work r p l s w M d a n ≤ overhead j q*Y^6 := by
  have h : Low (fun _ n => overhead c n) := ⟨c,fun _ _ _ => le_rfl⟩
  obtain ⟨j,hj⟩ := envelope_low h (low_bits h)
  refine ⟨j,?_⟩
  intro q Y r p l s w M d a n u hq hy hr hp hl hs hw ha hn hM hd
  exact (estimate hy hM hd).trans
    (Nat.mul_le_mul_right _ ((envelope_mono hr hp hl hs hw ha hn).trans (hj 0 q hq)))

end ECSolve.ShortBox.Teich.RAM
