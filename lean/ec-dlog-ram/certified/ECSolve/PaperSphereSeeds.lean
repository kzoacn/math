import ECSolve.PaperSphereDriverRun
import ECSolve.PaperIntegrationMoreSetup

namespace ECSolve.FineDigits.Sphere
open Primary ECIdentity Digits PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT TraceRead
open Integration
variable (D : CurveInput)

def seedRun : Run (Col (width D) → (field D).K) :=
  let n := seedCount (width D)
  let p := poolRun (field D) n
  let s := Family.Sieve.scan (p.val.take n)
  ⟨Family.assign s.val Columns.slot,p.cost+4*n+4+s.cost⟩

theorem seedRun_eq : (seedRun D).val = seeds D := by
  simp only [seedRun,(pool_spec (field D) _).1]
  rfl

def seedWork (r n : ℕ) := poolWork r n+4*n+4+(2+n*(11*n+20))

theorem seedRun_cost :
    (seedRun D).cost ≤ seedWork (field D).degree (seedCount (width D)) := by
  unfold seedRun seedWork
  dsimp only
  refine Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add_right (pool_spec _ _).2 _) _) ((Family.Sieve.scan_cost _).trans ?_)
  rw [List.length_take]
  gcongr <;> exact min_le_left _ _

def seedCharge :=
  overhead 4 (bitSpan D.q) * (radius (radix D) (width D)+1) * (seedRun D).cost

/-- Every logged request runs the entire sphere scan. This also
covers the case where no query is issued because of a fallback. -/
theorem seedCharge_covers (account : Accounting D) :
    (DriverSetup.adaptive D account).val.2.length * (radius (radix D) (width D)+1) *
      (seedRun D).cost ≤ seedCharge D := by
  rw [DriverSetup.adaptive_eq,packedAlgorithm_eq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (guarded_correct D _ (execEval_valid D account)).2.1)

theorem seedCharge_budget : ∃ k, ∀ T : CurveInput, seedCharge T ≤ overhead k (bitSpan T.q) := by
  have hs : Low (fun _ n => ceilSqrt n) := ⟨1,fun _ n _ => by
    rw [overhead,pow_one]; exact Nat.lt_two_pow_self.le⟩
  have hn : Low (fun _ n => n) := (hs.pow 2).mono (fun _ _ _ => le_ceilSqrt_sq _)
  have a := Low.width_low
  have t := ((Low.const 3).mul a).mono (g := fun _ n => 3*places n-1) (fun _ _ _ => Nat.sub_le ..)
  have n := ((Low.const 2).mul t).add (Low.const 4)
  have i := (Low.const 6).add (hn.mul (hn.add (Low.const 10)))
  have p := (((Low.const 2).add (n.mul (i.add (Low.const 6)))).add
    ((Low.const 4).mul n)).add (Low.const 5)
  have s := (Low.const 2).add (n.mul (((Low.const 11).mul n).add (Low.const 20)))
  have w := ((p.add ((Low.const 4).mul n)).add (Low.const 4)).add s
  have h : Low (fun _ n => overhead 4 n) := ⟨4,fun _ _ _ => le_rfl⟩
  obtain ⟨k,hk⟩ := (h.mul (radius_low.add (Low.const 1))).mul w
  refine ⟨k,fun T => le_trans ?_ (hk (selector T.presentation.p) _ (bitSpan_gt_one _))⟩
  apply Nat.mul_le_mul_left
  apply (seedRun_cost T).trans
  change _ ≤ seedWork (bitSpan T.q) (seedCount (width T))
  have hdeg : (field T).degree ≤ bitSpan T.q := (ShortBox.Teich.RAM.input_size T).1
  unfold seedWork poolWork indexWork
  gcongr

end ECSolve.FineDigits.Sphere
