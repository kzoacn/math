import ECSolve.GaussPeriodProgram

/-!
# A bounded binary program for the measured Poisson trajectory

A boolean register records whether the last basis already passed the
pivot test. Subsequent rounds preserve that state exactly. The vector of
saved moves and all pivots occur in the machine state, so the width
estimate includes the data later used for integration.
-/

namespace ECSolve.Gauss.Program
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT
open ECSolve.Integral.Program (codes_program first_program matrix_imag fin_matrix_entries)
open BinaryEC BinaryEC.ThetaBox BinaryEC.ThetaPoisson BinaryEC.Poisson Matrix

/-- Polynomial-time computation of the integer basis on the family of
valid rational inputs. The count projection is not needed for this call. -/
def GramProgram (R : Measured) : Prop :=
  ∀ {I : Type} {X : I → Tree} {r : I → ℕ} {G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ},
    P X r → Small X (fun i => (r i + 2)^(r i + 1)) → P X G →
    (∀ i, ((G i).map (fun x => (x:ℝ)))ᵀ = (G i).map (fun x => (x:ℝ))) →
    (∀ i, Definite ((G i).map (fun x => (x:ℝ)))) →
    P X (fun i => (R (r i) (G i)).1)

section Iteration
variable {d : ℕ} {R : Measured} {E : Context d}

abbrev Reg (d : ℕ) := Bool × Trace d

def advance (R : Measured) (s : Reg d) : Reg d :=
  if s.1 then s else
    let u := (frame R s.2).1
    if 1/2 ≤ (Table.head u.table).2 then (true,u) else (false,u.shift.rotate)

def stage (s : Reg d) := if s.1 then Stage.framed else Stage.ready

def reachable (E : Context d) (s : Reg d) := Trace.Good E (stage s) s.2

theorem advance_good (hr : Correct R) {s : Reg d} (hs : reachable E s) :
    reachable E (advance R s) := by
  by_cases ht : s.1 = true
  · rwa [advance,if_pos ht]
  · have hg : Trace.Good E .ready s.2 := by
      simpa only [reachable,stage,if_neg ht] using hs
    have hf := (frame_spec hr hg).1
    rw [advance,if_neg ht]
    dsimp only
    split
    · exact hf
    next hn => exact (hf.shift (lt_of_not_ge (mt (Table.stop _).mpr hn))).rotate

def iterate (R : Measured) (t : Reg d) : ℕ → Reg d
  | 0 => t
  | k+1 => advance R (iterate R t k)

theorem iterate_succ (R : Measured) (t : Reg d) (k : ℕ) :
    iterate R t (k+1) = iterate R (advance R t) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate,ih,← iterate]

theorem iterate_stopped (R : Measured) (t : Trace d) (k : ℕ) :
    iterate R (true,t) k = (true,t) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate,ih,advance]; rfl

theorem iterate_eq (R : Measured) (t : Trace d) (k : ℕ) :
    (iterate R (false,t) k).2 = (loop R k t).1 := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ,advance,loop]
    simp only [Bool.false_eq_true,↓reduceIte]
    split
    · rw [iterate_stopped]
    · exact ih _

theorem iterate_good (hr : Correct R) {t : Trace d} (ht : Trace.Good E .ready t) (k : ℕ) :
    reachable E (iterate R (false,t) k) := by
  induction k with
  | zero => exact ht
  | succ k ih => exact advance_good hr ih

theorem gram_valid (T : Table d) (hs : (Table.value T)ᵀ = Table.value T)
    (hp : Pos (Table.value T)) :
    let G := (reorder (Table.imag T)).map (fun x => (x:ℝ))
    Gᵀ = G ∧ Definite G := by
  have he : (reorder (Table.imag T)).map (fun x => (x:ℝ)) =
      reorder (imPart (Table.value T)) := by
    rw [Table.imag_val]
    rfl
  rw [he]
  constructor
  · ext i j
    exact congrArg (fun A => (A (order d i) (order d j)).im) hs
  · exact Definite.pull (V:=imPart (Table.value T)) hp (order d)

end Iteration

variable {I : Type} {X : I → Tree} {d : I → ℕ} {J : ∀ i, Job (d i)}
  {R : Measured} {E : ∀ i, Context (d i)} {k : I → ℕ}
  {t : ∀ i, Trace (d i)} {s : ∀ i, Reg (d i)}

theorem frame_program (hR : GramProgram R) (h : Prepared X J)
    (ht : P X t) (hg : ∀ i, Trace.Good (E i) .ready (t i)) :
    P X (fun i => (frame R (t i)).1) := by
  have hu := matrix_imag h.dim h.scale.rank_small (trace_table ht)
  have hv := reorder_program h.dim h.scale.rank_small hu
  have hG (i : I) := gram_valid (t i).table (hg i).properties.1 (hg i).properties.2
  have hb : Small X (fun i => (Fintype.card (Ax (d i))+2)^(Fintype.card (Ax (d i))+1)) := by
    simp only [axes_card]
    exact h.scale.determinant
  have hM := hR h.rank.prog hb hv (fun i => (hG i).1) (fun i => (hG i).2)
  exact basis_trace h.dim h.scale.rank_small ht (basis_program h.dim h.scale.rank_small hM)

theorem advance_program (hR : GramProgram R) (h : Prepared X J)
    (hs : P X s) (hg : ∀ i, reachable (E i) (s i)) :
    P X (fun i => advance R (s i)) := by
  apply hs.fst.boolCases
  · intro L Y σ he htrue
    exact (hs.pull he).congr fun i => by rw [advance,if_pos (htrue i)]
  · intro L Y σ he hfalse
    have hv (j) : Trace.Good (E (σ j)) .ready (s (σ j)).2 := by
      simpa only [reachable,stage,hfalse,Bool.false_eq_true,↓reduceIte] using hg (σ j)
    have hu := frame_program hR (h.pull he) (hs.snd.pull he) hv
    have hd := h.dim.pull he
    have hw := h.scale.rank_small.pull he
    have hx := rotate_trace hd hw (shift_trace hd hw hu)
    apply ((stop_program hu).ite ((P.const Y true).pair hu) ((P.const Y false).pair hx)).congr
    intro i
    simp only [advance,hfalse i,Bool.false_eq_true,↓reduceIte]

theorem loop_program (hr : Correct R) (hR : GramProgram R) (h : Prepared X J)
    (hn : Short X k) (ht : P X t) (hg : ∀ i, Trace.Good (E i) .ready (t i))
    (hw : Small X (fun i => traceWidth (d i) (E i).q (E i).h (E i).cap)) :
    P X (fun i => (loop R (k i) (t i)).1) := by
  let stages := fun (i : I) j => iterate R (false,t i) j
  have hv (i : I) (j) : reachable (E i) (stages i j) := iterate_good hr (hg i) j
  have hp : P X (fun i => stages i (k i)) := by
    refine hn.prog.loop hn.bound stages ?_ ((P.const X false).pair ht) ?_
    · obtain ⟨a,ha⟩ := ((Small.const X 2).add hw).succ
      refine ⟨a, fun i j _ => le_trans ?_ (ha i)⟩
      rw [width_encode_prod,width_encode_bool]
      exact Nat.succ_le_succ (Nat.add_le_add (Nat.succ_le_succ (Bool.toNat_le _))
        (trace_width (hv i j)))
    · intro L Y σ he j _ _ hs
      exact advance_program hR (h.pull he) hs (fun i => hv (σ i) (j i))
  exact hp.snd.congr fun _ => iterate_eq _ _ _

theorem trace_program (hr : Correct R) (hR : GramProgram R) (h : Prepared X J)
    {c : ∀ i, (J i).Plans} (hc : P X c) : P X (fun i => ((J i).trace R (c i)).1) := by
  choose p B Hv using h.valid
  let E := fun i => (Hv i).env (c i)
  have hu := codes_program h.dim h.scale.rank_small h.scale.work_small h.level hc
  have ht := begin_program (first_program h.dim h.scale.rank_small h.A h.m h.b hu)
  have hn := ((Short.const X 4).mul h.prec).succ
  exact loop_program (E:=E) hr hR h hn ht
    (fun _ => Trace.Good.start (Table.first_val _ _ _ _)) h.history

end ECSolve.Gauss.Program
