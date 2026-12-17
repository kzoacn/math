import ECSolve.PrimaryProgram
import ECSolve.PrimarySplit
import ECSolve.PrimaryCRT

/-!
# Complete reduction to a single odd-order instance

Given a positive simultaneous annihilator, a single computation supplies
the two primary answers and the smaller odd instance. The latter keeps
the field and curve unchanged. The whole reduction is uniform on binary
inputs. In characteristic two the second primary problem has exponent
zero, so no extra CRT modulus is introduced.
-/

namespace ECSolve.Primary

open ECIdentity.Search ECSolve.TraceCRT.BinaryPT

abbrev Counter := CurveInput → ℕ
abbrev OddAlgorithm := CurveInput → ℕ → Answer

def Annihilator (D : CurveInput) (n : ℕ) : Prop :=
  0 < n ∧ n ≤ 2*(D.q+1) ∧ ∀ R : D.W.Point, n • R = 0

structure Ready (D : CurveInput) (m : ℕ) : Prop where
  positive : 0 < m
  size : m ≤ 2*(D.q+1)
  odd : Odd m
  cast : (m : D.K) ≠ 0
  base : m • D.P = 0
  target : m • D.Q = 0

def CurveInput.project (D : CurveInput) (k : ℕ) : CurveInput :=
  ⟨D.presentation,D.W,D.smooth,k • D.P,k • D.Q⟩

def oddProblem (D : CurveInput) (n : ℕ) : CurveInput × ℕ :=
  let u := splitOrder D.p n
  (D.project (2^u.1 * D.p^u.2.1),u.2.2)

def evenAnswer (D : CurveInput) (a b m : ℕ) : Answer :=
  let k := D.p^b * m
  solvePower 2 a (k • D.P) (k • D.Q) parityDigit

def charAnswer (D : CurveInput) (a b m : ℕ) : Answer :=
  let k := 2^a * m
  solve D.p b D.presentation.read (k • D.P) (k • D.Q)

def finish (D : CurveInput) (a b m : ℕ) (odd : Answer) : Answer :=
  merge (merge (evenAnswer D a b m) (charAnswer D a b m)) odd

def complete (D : CurveInput) (n : ℕ) (odd : Answer) : Answer :=
  let u := splitOrder D.p n
  finish D u.1 u.2.1 u.2.2 odd

def decode (ann : Counter) (odd : OddAlgorithm) (D : CurveInput) : Answer :=
  let n := ann D
  let r := oddProblem D n
  complete D n (odd r.1 r.2)

theorem oddProblem_q (D : CurveInput) (n : ℕ) : (oddProblem D n).1.q = D.q := rfl

variable {D : CurveInput} {n a b m : ℕ}

theorem project_ready (h : Split D.p n a b m) (hn : Annihilator D n) (hs : m ≤ n) :
    Ready (D.project (2^a * D.p^b)) m := by
  have hkill (R : D.W.Point) : m • ((2^a * D.p^b) • R) = 0 := by
    rw [← mul_smul,Nat.mul_comm,h.product,hn.2.2]
  have hcast : (m : D.K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff D.K D.p]
    exact D.presentation.prime_p.coprime_iff_not_dvd.mp h.primeFree
  exact ⟨h.positive,hs.trans hn.2.1,h.odd,hcast,hkill D.P,hkill D.Q⟩

theorem oddProblem_ready (hn : Annihilator D n) :
    Ready (oddProblem D n).1 (oddProblem D n).2 :=
  project_ready (split_spec D.presentation.prime_p hn.1) hn (split_bound D.p n).2.2

theorem evenAnswer_correct (h : Split D.p n a b m) (hp : n • D.P = 0) :
    Correct ((D.p^b*m) • D.P) ((D.p^b*m) • D.Q) (evenAnswer D a b m) := by
  have he : 2^a • ((D.p^b*m) • D.P) = 0 := by
    rw [← mul_smul,← Nat.mul_assoc,h.product,hp]
  have hr := solve_two he ((D.p^b*m) • D.Q)
  exact ⟨hr.1,hr.2.1⟩

theorem charAnswer_correct (h : Split D.p n a b m) (hp : n • D.P = 0) :
    Correct ((2^a*m) • D.P) ((2^a*m) • D.Q) (charAnswer D a b m) := by
  have he : D.p^b • ((2^a*m) • D.P) = 0 := by
    rw [← mul_smul,← Nat.mul_assoc,Nat.mul_comm (D.p^b),h.product,hp]
  have hr := solve_correct D.presentation.prime_p D.smooth D.presentation.read_cast he
    ((2^a*m) • D.Q)
  exact ⟨hr.1,hr.2.1⟩

theorem finish_correct (h : Split D.p n a b m) (hp : n • D.P = 0) {z : Answer}
    (hz : Correct ((2^a * D.p^b) • D.P) ((2^a * D.p^b) • D.Q) z) :
    Correct D.P D.Q (finish D a b m z) :=
  merge_three (Nat.pow_pos (by decide)) (Nat.pow_pos D.presentation.prime_p.pos) h.positive
    h.ab h.am h.bm (by rw [h.product,hp]) (evenAnswer_correct h hp) (charAnswer_correct h hp) hz

theorem complete_correct (hn : Annihilator D n) {z : Answer}
    (hz : Correct (oddProblem D n).1.P (oddProblem D n).1.Q z) :
    Correct D.P D.Q (complete D n z) :=
  finish_correct (split_spec D.presentation.prime_p hn.1) (hn.2.2 D.P) hz

theorem decode_correct {ann : Counter} {odd : OddAlgorithm}
    (ha : ∀ D, Annihilator D (ann D))
    (ho : ∀ D m, Ready D m → Correct D.P D.Q (odd D m)) (D : CurveInput) :
    Correct D.P D.Q (decode ann odd D) :=
  complete_correct (ha D) (ho _ _ (oddProblem_ready (ha D)))

namespace Program

variable {I : Type} {X : I → Tree} {D : I → CurveInput} {n a b m k : I → ℕ}
  {z : I → Answer}

theorem project (hD : P X D) (hk : P X k) :
    P X (fun i => (D i).project (k i)) := by
  have hF := InputBits.presentation hD
  have hW := InputBits.curve hD
  have hg := group (InputBits.field hF) hW
  exact hF.pair (hW.pair ((hg.nsmul hk (InputBits.base hD)).pair
    (hg.nsmul hk (InputBits.target hD))))

theorem oddProblem (hD : P X D) (hn : P X n) :
    P X (fun i => Primary.oddProblem (D i) (n i)) := by
  have hp := InputBits.prime (InputBits.presentation hD)
  have hu := splitOrder hp hn
  have ha := (P.const X 2).npow hu.fst (hn.bitSize.mono fun _ => (split_bound ..).1)
  have hb := hp.npow hu.snd.fst (hn.bitSize.mono fun _ => (split_bound ..).2.1)
  exact (project hD (ha.nmul hb)).pair hu.snd.snd

theorem evenAnswer (hD : P X D) (ha : P X a) (hsa : Small X a) (hb : P X b)
    (hsb : Small X b) (hm : P X m) :
    P X (fun i => Primary.evenAnswer (D i) (a i) (b i) (m i)) := by
  have hF := InputBits.presentation hD
  have hW := InputBits.curve hD
  have hg := group (InputBits.field hF) hW
  have hk := ((InputBits.prime hF).npow hb hsb).nmul hm
  exact InputBits.two hF hW ha hsa (hg.nsmul hk (InputBits.base hD))
    (hg.nsmul hk (InputBits.target hD))

theorem charAnswer (hD : P X D) (ha : P X a) (hsa : Small X a) (hb : P X b)
    (hsb : Small X b) (hm : P X m) :
    P X (fun i => Primary.charAnswer (D i) (a i) (b i) (m i)) := by
  have hF := InputBits.presentation hD
  have hW := InputBits.curve hD
  have hg := group (InputBits.field hF) hW
  have hk := ((P.const X 2).npow ha hsa).nmul hm
  exact InputBits.solve hF hW hb hsb (hg.nsmul hk (InputBits.base hD))
    (hg.nsmul hk (InputBits.target hD))

theorem complete (hD : P X D) (hn : P X n) (hz : P X z) :
    P X (fun i => Primary.complete (D i) (n i) (z i)) := by
  have hp := InputBits.prime (InputBits.presentation hD)
  have hu := splitOrder hp hn
  have he := evenAnswer hD hu.fst (hn.bitSize.mono fun _ => (split_bound ..).1)
    hu.snd.fst (hn.bitSize.mono fun _ => (split_bound ..).2.1) hu.snd.snd
  have hc := charAnswer hD hu.fst (hn.bitSize.mono fun _ => (split_bound ..).1)
    hu.snd.fst (hn.bitSize.mono fun _ => (split_bound ..).2.1) hu.snd.snd
  exact merge (merge he hc) hz

theorem decode {ann : Counter} {odd : OddAlgorithm} (hD : P X D)
    (hn : P X (fun i => ann (D i)))
    (hz : P X (fun i =>
      let v := Primary.oddProblem (D i) (ann (D i))
      odd v.1 v.2)) :
    P X (fun i => Primary.decode ann odd (D i)) :=
  complete hD hn hz

end Program
end ECSolve.Primary
