import ECSolve.TraceCRTCompute
import ECSolve.TraceCRTBit

/-!
# Trace reconstruction on a binary-stack machine

The first machine produces the list of query primes, starting with q alone.
The second takes q and a list of (prime, residue) pairs, in the order of
that schedule. Its bound is polynomial in the binary length of q alone.
Both machines preserve caller suffixes and return with empty scratch stacks.

These two machine bounds exclude evaluation of the requested residues.
The program composition theorem also covers computing them inline.
-/

namespace ECSolve.TraceCRT

open BinaryPT BinaryPT.StackVM

/-- Only values at requested primes are stored. -/
def table (q : ℕ) (f : ℕ → ℕ) : List (ℕ × ℕ) :=
  (requests q).map (fun ℓ => (ℓ, f ℓ))

/-- The bit interface contains q and the individual answers, and has no
slot for the target integer or its factorization. -/
def input (q : ℕ) (f : ℕ → ℕ) : Tree := encode (q, table q f)

theorem table_length (q : ℕ) (f : ℕ → ℕ) : (table q f).length ≤ q.size + 2 := by
  rw [table, List.length_map]
  exact requests_length q

theorem table_lookup {q ℓ : ℕ} (f : ℕ → ℕ) (h : ℓ ∈ requests q) :
    (table q f).find? (fun z => decide (z.1 = ℓ)) = some (ℓ, f ℓ) := by
  cases he : (table q f).find? (fun z => decide (z.1 = ℓ)) with
  | none =>
    have hmem : (ℓ, f ℓ) ∈ table q f := List.mem_map.mpr ⟨ℓ, h, rfl⟩
    exact ((List.find?_eq_none.mp he _ hmem) (decide_eq_true rfl)).elim
  | some z =>
    have hfind := List.find?_some he
    have heq : z.1 = ℓ := of_decide_eq_true hfind
    obtain ⟨j, _, hpair⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    subst z
    change j = ℓ at heq
    rw [heq]

theorem input_width (q : ℕ) (f : ℕ → ℕ) (hf : ∀ ℓ ∈ requests q, f ℓ < ℓ) :
    (input q f).width ≤ (encode q).width +
      ((q.size + 2) * ((encode (endpoint q, endpoint q)).width + 1) + 1) + 1 := by
  rw [input, width_encode_prod]
  refine Nat.succ_le_succ (Nat.add_le_add_left ?_ _)
  apply le_trans (width_encode_list_le (table q f) (w := (encode (endpoint q, endpoint q)).width) ?_)
  · exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (table_length q f))
  · intro z hz
    obtain ⟨ℓ, h, rfl⟩ := List.mem_map.mp hz
    have hle := (mem_requests.mp h).1
    exact Nat.succ_le_succ (Nat.add_le_add
      (Nat.succ_le_succ (Nat.size_le_size hle))
      (Nat.succ_le_succ (Nat.size_le_size ((hf ℓ h).le.trans hle))))

namespace BinaryPT

variable {I : Type} {X : I → Tree} {q : I → ℕ} {f : I → ℕ → ℕ}

/-- A table implementing the required local values supplies a uniform
lookup subroutine on the request list. -/
theorem P.traceTable (h : P X (fun i => table (q i) (f i))) :
    PFOnList X (fun i => requests (q i)) f := by
  intro J Y σ hσ ℓ hmem hℓ
  have hp : PFOnList Y (fun j => table (q (σ j)) (f (σ j)))
      (fun j z => decide (z.1 = ℓ j)) := by
    intro L Z τ hτ z _ hz
    exact hz.fst.eq (hℓ.pull hτ)
  have hfind := (h.pull hσ).find? (p := fun j z => decide (z.1 = ℓ j)) @hp
  apply (hfind.getD (P.const Y ((0, 0) : ℕ × ℕ))).snd.congr
  intro j
  dsimp only
  rw [table_lookup _ (hmem j)]
  rfl

/-- Only the actual trace reply, in binary, is needed. The conversion
uses natural-number arithmetic even when the global trace is negative. -/
theorem P.recoverFromTraces (hq : P X q) {t : ∀ _ : I, ∀ ℓ, ZMod ℓ}
    (ht : PFOnList X (fun i => requests (q i)) (fun i ℓ => (t i ℓ).val)) :
    P X (fun i => recoverTrace (q i) (t i)) := by
  apply hq.traceRecover (f := fun i ℓ => (((q i + 1 : ℕ) : ZMod ℓ) - t i ℓ).val)
  intro J Y σ hσ ℓ hmem hℓ
  have hv := ht hσ hmem hℓ
  apply ((((hq.pull hσ).succ.nadd hℓ).nsub hv).nmod hℓ).congr
  intro j
  have hp := (usable_iff.mp (request_usable (hmem j)).2).1
  haveI : NeZero (ℓ j) := ⟨hp.ne_zero⟩
  have hs := (ZMod.val_lt (t (σ j) (ℓ j))).le.trans (Nat.le_add_left _ (q (σ j) + 1))
  dsimp only
  rw [← ZMod.val_natCast, Nat.cast_sub hs, Nat.cast_add _ (ℓ j),
    ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]

end BinaryPT

/-- One fixed finite controller constructs the complete prime schedule.
The polynomial bound counts individual local stack transitions. -/
theorem requests_machine :
    ∃ m : Machine, ∃ d : ℕ, ∀ q : ℕ, ∀ s a : Word,
      m.Runs (io ((encode q).bits ++ s) a)
        (io ((encode (requests q)).bits ++ s) a) ((q.size + 3)^d) := by
  have hq : P (fun q : ℕ => encode q) id := P.of_raw (P.input _)
  exact hq.traceRequests.bitMachine

/-- The controller here starts with a compact table, scans the candidate
integers and performs the CRT merges. Even a table of inconsistent answers
is handled within the same bound if every answer lies below its modulus. -/
theorem table_machine :
    ∃ m : Machine, ∃ d : ℕ, ∀ (q : ℕ) (f : ℕ → ℕ),
      (∀ ℓ ∈ requests q, f ℓ < ℓ) → ∀ s a : Word,
      m.Runs (io ((input q f).bits ++ s) a)
        (io ((encode (recover q f)).bits ++ s) a) ((q.size + 3)^d) := by
  let I := {z : ℕ × (ℕ → ℕ) // ∀ ℓ ∈ requests z.1, z.2 ℓ < ℓ}
  let q : I → ℕ := fun i => i.val.1
  let f : I → ℕ → ℕ := fun i => i.val.2
  let X : I → Tree := fun i => input (q i) (f i)
  let Y : I → Tree := fun i => encode (q i)
  have hx : P X (fun i => (q i, table (q i) (f i))) := P.of_raw (P.input X)
  have hy : P Y q := P.of_raw (P.input Y)
  have he := hy.traceEndpoint
  have hw : Small Y (fun i => (X i).width) := by
    have hpair := (he.pair he).width
    have hlen := hy.bitSize.add (Small.const Y 2)
    exact (hy.width.add (hlen.mul hpair.succ).succ).succ.mono fun i =>
      input_width (q i) (f i) i.property
  obtain ⟨m, k, hm⟩ :=
    (hx.fst.traceRecover (f := f) (P.traceTable (q := q) (f := f) hx.snd)).bitMachine
  obtain ⟨d, hd⟩ := hw.cap k
  refine ⟨m, d, fun u v hv s a => ?_⟩
  let i : I := ⟨(u, v), hv⟩
  exact (hm i s a).mono (hd i)

/-- Execution on a field-size input with correct local residues. There are
no runtime arguments for the field, its characteristic, or n. -/
theorem recover_steps.{u} :
    ∃ m : Machine, ∃ d : ℕ, ∀ {K : Type u} [Field K] [Fintype K] {n : ℕ},
      n ≤ 2 * (Fintype.card K + 1) → ∀ f : ℕ → ℕ,
      (∀ ℓ ∈ requests (Fintype.card K), f ℓ = n % ℓ) →
      m.step^[((Fintype.card K).size + 3)^d]
        (some m.start, io (input (Fintype.card K) f).bits []) =
        (none, io (encode n).bits []) := by
  obtain ⟨m, d, hm⟩ := table_machine
  refine ⟨m, d, ?_⟩
  intro K _ _ n hn f hf
  have hsmall : ∀ ℓ ∈ requests (Fintype.card K), f ℓ < ℓ := by
    intro ℓ h
    rw [hf ℓ h]
    exact Nat.mod_lt _ (usable_iff.mp (request_usable h).2).1.pos
  have h := (hm _ f hsmall [] []).iterate
  rw [recover_requested hn f hf, List.append_nil, List.append_nil] at h
  exact h

#print axioms BinaryPT.P.recoverFromTraces
#print axioms requests_machine
#print axioms table_machine
#print axioms recover_steps

end ECSolve.TraceCRT
