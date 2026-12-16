import ECSolve.PaperSphereGuard
import ECSolve.PaperSphereDriverHeader
import ECSolve.PaperSphereFallback

namespace ECSolve.FineDigits.Sphere
open Primary PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT StackVM DriverSetup
variable (T : CurveInput)

def startData := (decide (ready T),header T)

theorem start_program : P CurveInput.word startData :=
  guard_program.pair header_program

theorem start_steps :
    ∃ (pre : Machine) (k : ℕ), ∀ T : CurveInput,
      pre.step^[overhead k (bitSpan T.q)] (some pre.start,io T.word.bits []) =
        (none,io (encode (startData T)).bits []) := by
  obtain ⟨pre,a,ha⟩ := polynomial_steps start_program
  have hs : Low (fun _ n => ceilSqrt n) := ⟨1,fun _ n _ => by
    rw [overhead,pow_one]; exact Nat.lt_two_pow_self.le⟩
  have hn : Low (fun _ n => n) := (hs.pow 2).mono (fun _ _ _ => le_ceilSqrt_sq _)
  obtain ⟨k,hk⟩ := (((Low.const 84).mul hn).add (Low.const 48)).pow a
  refine ⟨pre,k,fun D => steps_mono (ha D) (le_trans ?_ (hk 0 _ (bitSpan_gt_one _)))⟩
  apply Nat.pow_le_pow_left
  have hq := Nat.size_le_size (Nat.le_pow_clog (by decide : 1 < 2) D.q)
  rw [Nat.size_pow] at hq
  unfold bitSpan
  omega

/-- All transitions in the three fixed binary programs, plus a linear
pass to move each input and output between the stacks and RAM. -/
structure Programs where
  pre : Machine
  scan : Machine
  post : Machine
  a : ℕ
  b : ℕ
  c : ℕ

def Programs.work (p : Programs) (n : ℕ) :=
  16*(overhead p.a n + overhead p.b n + overhead p.c n + 100*n+100)

theorem Programs.low (p : Programs) : Low (fun _ n => p.work n) := by
  have h (i : ℕ) : Low (fun _ n => overhead i n) := ⟨i,fun _ _ _ => le_rfl⟩
  have hs : Low (fun _ n => ceilSqrt n) := ⟨1,fun _ n _ => by
    rw [overhead,pow_one]; exact Nat.lt_two_pow_self.le⟩
  have hn : Low (fun _ n => n) := (hs.pow 2).mono (fun _ _ _ => le_ceilSqrt_sq _)
  exact (Low.const 16).mul (((((h p.a).add (h p.b)).add (h p.c)).add
    ((Low.const 100).mul hn)).add (Low.const 100))

def Programs.Valid (p : Programs) :=
  ∀ D : CurveInput, let n := bitSpan D.q
    p.pre.step^[overhead p.a n] (some p.pre.start,io D.word.bits []) =
      (none,io (encode (startData D)).bits []) ∧
    (¬ready D → p.scan.step^[overhead p.b n] (some p.scan.start,io D.word.bits []) =
      (none,io (encode (projectedAnswer D)).bits [])) ∧
    p.post.step^[overhead p.c n] (some p.post.start,io (finalInput D).bits []) =
      (none,io (encode (execute D)).bits [])

theorem programs : ∃ p : Programs, p.Valid := by
  obtain ⟨a,i,ha⟩ := start_steps
  obtain ⟨b,j,hb⟩ := fallback_steps
  obtain ⟨_,c,k,hc⟩ := primary_steps
  exact ⟨⟨a,b,c,i,j,k⟩,fun D => ⟨ha D,hb D,(hc D).2⟩⟩

end ECSolve.FineDigits.Sphere
