import ECSolve.GaussPlans
import ECSolve.IntegralStateProgram

/-!
# Binary encoding of a partial theta reduction

The code stores the current rational period, the already computed moves
and the rational pivots. The entire history fits a polynomial in the
rank, working precision and input height even at intermediate visits.
-/

namespace ECSolve.Gauss.Program
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT
open ECSolve.Integral (vectorWidth matrixWidth axis_matrix_width width_int_of_bound
  move_basis_width move_rotate_width move_shift_width basis_width)
open ECSolve.Integral.Program (pairWidth pair_width width_small)
open BinaryEC BinaryEC.ThetaBox BinaryEC.ThetaPoisson

instance {d : ℕ} : Pack (Trace d) := ⟨fun t => encode (t.table,t.path,t.poles)⟩

def moveWidth (d q : ℕ) := 2 * matrixWidth (d+1) (d+1) (q+5) + 5

def traceWidth (d q H cap : ℕ) :=
  matrixWidth (d+1) (d+1) (pairWidth H) +
    (vectorWidth (3*cap+2) (moveWidth d q) + vectorWidth cap (pairWidth H) + 1) + 1

section Width

variable {d q : ℕ}

theorem integer_width {U : ZMat d} (hU : Within (complexMat U) ((2:ℝ)^q)) :
    (encode U).width ≤ matrixWidth (d+1) (d+1) (q+5) := by
  refine axis_matrix_width _ fun i j => width_int_of_bound ?_
  have hv := hU i j
  rw [complex_entry,Complex.norm_intCast] at hv
  exact_mod_cast hv

theorem move_width {m : Move d} (h : m.Bounded q) :
    (encode m).width ≤ moveWidth d q := by
  unfold moveWidth
  cases m with
  | basis S =>
    obtain ⟨hs,hu,hw⟩ := h
    rw [complex_inverse _ hs.1,← hs.2] at hw
    have := integer_width hu
    have := integer_width hw
    rw [move_basis_width,basis_width]
    omega
  | shift H =>
    have := integer_width (U:=H) h
    rw [move_shift_width]
    omega
  | rotate =>
    rw [move_rotate_width]
    omega

theorem trace_width {s : Stage} {E : Context d} {t : Trace d} (ht : Trace.Good E s t) :
    (encode t).width ≤ traceWidth d E.q E.h E.cap := by
  have hp := ht.bounds
  have hT : (encode t.table).width ≤ matrixWidth (d+1) (d+1) (pairWidth E.h) := by
    refine axis_matrix_width _ fun i j => pair_width (k:=E.h) ?_
    exact ⟨hp.2.real i j (Cq.re _).symm,hp.2.imag i j (Cq.im _).symm⟩
  have hm : t.path.length ≤ 3*E.cap+2 := by
    rw [ht.length]
    have := hp.1
    cases s <;> simp only [moves] <;> omega
  have ha : (encode t.path).width ≤ vectorWidth (3*E.cap+2) (moveWidth d E.q) :=
    (width_encode_list_le t.path (fun a h => move_width (ht.path a h))).trans
      (Nat.succ_le_succ (Nat.mul_le_mul_right _ hm))
  have hz : (encode t.poles).width ≤ vectorWidth E.cap (pairWidth E.h) :=
    (width_encode_list_le t.poles (fun z h => pair_width (ht.poles z h).2)).trans
      (Nat.succ_le_succ (Nat.mul_le_mul_right _ hp.1))
  exact Nat.succ_le_succ (Nat.add_le_add hT (Nat.succ_le_succ (Nat.add_le_add ha hz)))

end Width

variable {I : Type} {X : I → Tree} {d q H cap : I → ℕ}
  {t : ∀ i, Trace (d i)} {T : ∀ i, Table (d i)}
  {path : ∀ i, List (Move (d i))} {poles : I → List Cq}

theorem make_trace (hT : P X T) (ha : P X path) (hz : P X poles) :
    P X (fun i => (⟨T i,path i,poles i⟩ : Trace (d i))) := hT.pair (ha.pair hz)

theorem trace_table (ht : P X t) : P X (fun i => (t i).table) := P.of_raw ht.raw.left

theorem trace_path (ht : P X t) : P X (fun i => (t i).path) := P.of_raw ht.raw.right.left

theorem trace_poles (ht : P X t) : P X (fun i => (t i).poles) := P.of_raw ht.raw.right.right

theorem begin_program (hT : P X T) : P X (fun i => Trace.begin (T i)) :=
  make_trace hT P.nil P.nil

theorem trace_small (hd : Small X d) (hq : Small X q) (hH : Small X H) (hc : Small X cap) :
    Small X (fun i => traceWidth (d i) (q i) (H i) (cap i)) := by
  have hi := ECSolve.Integral.Program.matrixWidth_small hd.succ hd.succ (hq.add (Small.const X 5))
  have hh := width_small hH
  have hm := ((Small.const X 2).mul hi).add (Small.const X 5)
  have ht := ECSolve.Integral.Program.matrixWidth_small hd.succ hd.succ hh
  have ha := ECSolve.Integral.Program.vectorWidth_small
    (((Small.const X 3).mul hc).add (Small.const X 2)) hm
  have hz := ECSolve.Integral.Program.vectorWidth_small hc hh
  exact (ht.add (ha.add hz).succ).succ

theorem Prepared.history {J : ∀ i, Job (d i)} (h : Prepared X J) :
    Small X (fun i => traceWidth (d i)
      (operandBits (Fintype.card (Ax (d i))) (J i).P (J i).I)
      (periodBits (Fintype.card (Ax (d i))) (J i).P (J i).I) (4*(J i).P)) :=
  trace_small h.scale.rank_small (h.rank.operand h.prec h.magnitude).bound
    (h.rank.period h.prec h.magnitude).bound ((Small.const X 4).mul h.scale.work_small)

end ECSolve.Gauss.Program
