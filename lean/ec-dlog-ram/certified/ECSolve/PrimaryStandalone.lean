import ECSolve.PrimaryFull
import ECSolve.PrimaryTime

/-!
# A stand-alone polynomial-time solver for p-primary bases

The outer option means that the base order has a prime divisor different
from p. On all other inputs the output contains the actual order and
either the least logarithm or an inner `none`. In particular, a target
of unrelated order is a legal input.
-/

namespace ECSolve.Primary

open ECSolve.TraceCRT.BinaryPT StackVM ECIdentity.Search

def PrimaryBase (D : CurveInput) : Prop := ∃ a : ℕ, D.p^a • D.P = 0

def primaryOnly (D : CurveInput) : Option Answer :=
  let a := D.q.size+1
  if D.p^a • D.P = 0 then some (solve D.p a D.presentation.read D.P D.Q) else none

theorem primaryBase_iff (D : CurveInput) :
    PrimaryBase D ↔ D.p^(D.q.size+1) • D.P = 0 := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨a,h⟩
  have hp := D.presentation.prime_p
  obtain ⟨b,_,ho⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_of_nsmul_eq_zero h)
  obtain ⟨hn,hs,hk⟩ := Count.annihilator_spec D
  have hord := (addOrderOf_le_of_nsmul_eq_zero hn (hk D.P)).trans hs
  rw [ho] at hord
  have he : 2^b ≤ 2^(D.q.size+1) := by
    refine ((Nat.pow_le_pow_left hp.two_le b).trans hord).trans ?_
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.lt_size_self _)
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero,ho]
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he)

theorem primaryOnly_none (D : CurveInput) : primaryOnly D = none ↔ ¬ PrimaryBase D := by
  rw [primaryOnly,primaryBase_iff]
  (try dsimp only); split <;> simp_all

theorem primaryOnly_some (D : CurveInput) (z : Answer) :
    primaryOnly D = some z ↔ PrimaryBase D ∧ Correct D.P D.Q z := by
  rw [primaryOnly,primaryBase_iff]
  (try dsimp only); split
  next hh =>
    have hr := solve_correct D.presentation.prime_p D.smooth D.presentation.read_cast hh D.Q
    have hc : Correct D.P D.Q (solve D.p (D.q.size+1) D.presentation.read D.P D.Q) :=
      ⟨hr.1,hr.2.1⟩
    exact ⟨fun he => ⟨hh,(Option.some.inj he) ▸ hc⟩,
      fun hv => congrArg some (hc.unique hv.2)⟩
  next hh => simp [hh]

theorem primaryOnly_program : P CurveInput.word primaryOnly := by
  have hD := InputBits.input
  have hF := InputBits.presentation hD
  have hW := InputBits.curve hD
  have hq := InputBits.order hF
  have hg := Program.group (InputBits.field hF) hW
  have he := (InputBits.prime hF).npow hq.size.succ hq.bitSize.succ
  have hz := hg.eq (hg.nsmul he (InputBits.base hD)) hg.zero
  have hr := InputBits.solve hF hW hq.size.succ hq.bitSize.succ (InputBits.base hD)
    (InputBits.target hD)
  exact hz.ite hr.some (P.const CurveInput.word (none : Option Answer))

theorem primaryOnly_steps :
    ∃ M : Machine, ∃ d : ℕ, ∀ D : CurveInput,
      M.step^[(84*D.q.size+48)^d] (some M.start,io D.word.bits []) =
        (none,io (encode (primaryOnly D)).bits []) :=
  polynomial_steps primaryOnly_program

#print axioms primaryOnly_steps
#print axioms primaryOnly_some

end ECSolve.Primary
