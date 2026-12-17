import ECSolve.PaperSphereRuntime
import ECSolve.PaperSphereMachineCoverage
import ECSolve.Wire

namespace ECSolve.FineDigits.Sphere
open Primary PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT StackVM DriverSetup

theorem log_steps : ∃ (post : Machine) (k : ℕ), ∀ D : CurveInput,
    post.step^[overhead k (bitSpan D.q)] (some post.start,io (finalInput D).bits []) =
      (none,io (Specification.output (DriverSetup.result D).2) []) := by
  obtain ⟨post,a,ha⟩ := finalProgram.snd.bitSteps
  have hs : Low (fun _ n => ceilSqrt n) := ⟨1,fun _ n _ => by
    rw [overhead,pow_one]; exact Nat.lt_two_pow_self.le⟩
  have hn : Low (fun _ n => n) := (hs.pow 2).mono (fun _ _ _ => le_ceilSqrt_sq _)
  obtain ⟨k,hk⟩ := (((Low.const 100).mul hn).add (Low.const 102)).pow a
  refine ⟨post,k,fun D => ?_⟩
  rw [Specification.output_eq,result_eq]
  refine steps_mono (ha D) (le_trans ?_ (hk 0 _ (bitSpan_gt_one _)))
  apply Nat.pow_le_pow_left
  rw [Tree.bits_length]
  have := finalWidth D
  omega

structure Binary where
  main : Programs
  log : Machine
  exponent : ℕ

namespace Binary
variable (B : Binary)

def Valid := B.main.Valid ∧ ∀ D : CurveInput,
    B.log.step^[overhead B.exponent (bitSpan D.q)]
      (some B.log.start,io (finalInput D).bits []) =
      (none,io (Specification.output (DriverSetup.result D).2) [])

theorem exists_valid : ∃ B : Binary, B.Valid := by
  obtain ⟨p,hp⟩ := programs
  obtain ⟨l,k,hl⟩ := log_steps
  exact ⟨⟨p,l,k⟩,hp,hl⟩

def work (n : ℕ) := B.main.work n + overhead B.exponent n

theorem low : Low (fun _ n => B.work n) :=
  B.main.low.add ⟨B.exponent,fun _ _ _ => le_rfl⟩

def Writes (D : CurveInput) (a : Accounting D) :=
  let n := bitSpan D.q
  let p := B.main
  let y := (adaptive D a).val.1
  let x := (Tree.pair D.word (encode y)).bits
  let z := DriverSetup.result D
  p.pre.step^[overhead p.a n] (some p.pre.start,io (Specification.input D) []) =
    (none,io (encode (startData D)).bits []) ∧
  (¬ready D → p.scan.step^[overhead p.b n] (some p.scan.start,io (Specification.input D) []) =
    (none,io (encode y).bits [])) ∧
  p.post.step^[overhead p.c n] (some p.post.start,io x []) =
    (none,io (Specification.pair (Specification.number z.1) (Specification.output z.2)) []) ∧
  B.log.step^[overhead B.exponent n] (some B.log.start,io x []) =
    (none,io (Specification.output z.2) []) ∧
  overhead p.a n + overhead p.b n + overhead p.c n + interfaceWork D +
    overhead B.exponent n ≤ B.work n

theorem writes (h : B.Valid) (D : CurveInput) (a : Accounting D) : B.Writes D a := by
  obtain ⟨hpre,hscan,hpost⟩ := h.1 D
  simp only [Writes,Specification.input_eq,adaptive_eq,Specification.pair_output_eq]
  refine ⟨hpre,hscan,?_,h.2 D,Nat.add_le_add_right (B.main.coverage h.1 D) _⟩
  rw [result_eq]
  exact hpost

end Binary
end ECSolve.FineDigits.Sphere
