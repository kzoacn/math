import ECSolve.PaperSphereVector
import ECSolve.PaperSphereLiftRecoverRate
namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset ECIdentity FineDigits FineDigits.Signed Lifted Grid
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT FineDigits.Newton.Formula.Setup
open FineDigits.Signed.Compress FineDigits.Newton.Formula Digits


def readWork (r p l : ℕ) := parameterWork r l + scalarWork r p l 0 0

theorem low_readWork {u v : ℕ → ℕ → ℕ} (hu : Low u) (hv : Low v) :
    Low (fun i n => readWork (u i n) (u i n) (v i n)) := by
  have x := hu.add (Low.const 1)
  have y := hv.add (Low.const 1)
  exact (((Low.const 128).mul x).mul (y.pow 2)).add (((Low.const 4096).mul (x.pow 4)).mul
    ((((Low.const 1).add ((x.mul y).mul x)).add (Low.const 0)).add (Low.const 0)))

theorem part_budget : ∃ k, ∀ (T : CurveInput)
    (w : Digits.Word (input T).B (input T).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T)) {m : ℕ}
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (lo hi J : ℕ) (η : Fin (Sphere.degree T+1) → (oddInput T).presentation.K)
    (data : Fin (Sphere.degree T+1) → Coset m (2*Sphere.depth T) → ∀ ℓ, ZMod ℓ →
      SlotsFor (LiftedSearch.width T) m (Sphere.depth T) → ZMod ℓ),
    (part (oddInput T).presentation w j r L (allLevel (Sphere.A T) m)
      (radix T) lo hi J (Sphere.truncation T) (Sphere.top T) η data).cost ≤
      overhead k (bitSpan T.q)*Sphere.Y (bitSpan T.q)^4 := by
  obtain ⟨b,hb⟩ := rebuild_budget
  obtain ⟨c,hc⟩ := SphereCRT.work_uniform
  obtain ⟨d,hd⟩ := Sphere.degree_bound
  obtain ⟨t,ht⟩ := Sphere.limits
  have hs : Low (fun _ n => ceilSqrt n) := ⟨1,fun _ n _ => by
    rw [overhead,pow_one]; exact Nat.lt_two_pow_self.le⟩
  have hn : Low (fun _ n => n) := (hs.pow 2).mono (fun _ _ _ => le_ceilSqrt_sq _)
  have h (k : ℕ) : Low (fun _ n => overhead k n) := ⟨k,fun _ _ _ => le_rfl⟩
  have hu := hn.add ((Low.const 2).mul (h t))
  obtain ⟨a,ha⟩ := low_readWork hu (low_bits hu)
  obtain ⟨k,hk⟩ := ((low_tariff ((h d).add (Low.const 1)) (h c)).add (h b)).add
    (((h t).add (Low.const 1)).mul (h a))
  refine ⟨k,?_⟩
  intro T w j r m L lo hi J η data
  let n := bitSpan T.q
  have hn' : 1 < n := bitSpan_gt_one _
  have hy : 0 < Sphere.Y n := pow_pos (Nat.succ_pos _) _
  have hy' := Nat.pow_le_pow_right hy (by decide : 2 ≤ 4)
  have hcap {z y : ℕ} (hz : z ≤ y*Sphere.Y n^2) :
      z+1 ≤ (y+1)*Sphere.Y n^4 := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add (hz.trans (Nat.mul_le_mul_left _ hy')) (pow_pos hy 4)
  obtain ⟨_,_,hA,hm,hg,_,hM,_⟩ := ht T
  have hdim := Signed.dimension r L
  have ho := (Edge.counts j.isLt).1
  have hq := (Edge.counts j.isLt).2.1
  obtain ⟨hr,hp⟩ := input_size T
  apply le_trans _ (Nat.mul_le_mul_right _ (hk 0 n hn'))
  simp only [add_mul (tariff ..),add_mul (tariff .. + _)]
  unfold part
  dsimp only
  refine Nat.add_le_add (Nat.add_le_add ?_ (hb T w j r L η _)) ?_
  · refine (tab_cost _ (fun _ => hc T w j r L)).trans ?_
    unfold tariff
    rw [add_mul 4,mul_right_comm _ (_ + 8)]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (pow_pos hy _))
      (Nat.mul_le_mul_right _ (hcap (hd T)))
  · rw [mul_right_comm _ (overhead a n)]
    refine Nat.mul_le_mul (hcap hM) (le_trans ?_ (ha 0 n hn'))
    unfold readWork parameterWork scalarWork
    have hl := (mass_bits (A:=Sphere.A T) (g:=2*Sphere.depth T) (levels L r)).trans
      (liftBits_mono (u:=n+2*overhead t n) (by unfold n; omega) (by unfold n; omega)
        (by unfold n; omega))
    dsimp only
    gcongr <;> unfold n <;> omega

end ECSolve.ShortBox.Teich.RAM
