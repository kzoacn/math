import ECSolve.TraceCRTBit

/-!
# Internally generated padding for longer computations

The auxiliary number 2^S has S low zero bits. A program with a polynomial
bound in this padded input can use S steps in a loop. The initial machine
receives the original input only. It computes S and writes the padding.
No advice or supplied time limit is part of the interface.
-/

namespace ECSolve.TraceCRT.BinaryPT

open StackVM

variable {I : Type} {X : I → Tree} {S : I → ℕ}
  {A : I → Type} [∀ i, Pack (A i)] {v : ∀ i, A i}

def padded (X : I → Tree) (S : I → ℕ) (i : I) : Tree :=
  .pair (.num (2 ^ S i)) (X i)

theorem width_padded (X : I → Tree) (S : I → ℕ) (i : I) :
    (padded X S i).width = (X i).width + S i + 3 := by
  simp only [padded, Tree.width, Nat.size_pow]
  omega

theorem Sub.pad (X : I → Tree) (S : I → ℕ) : Sub X (padded X S) id :=
  (P.input _).right

theorem P.pad (h : P X v) (S : I → ℕ) : P (padded X S) v :=
  h.pull (Sub.pad X S)

theorem Small.pad {f : I → ℕ} (h : Small X f) (S : I → ℕ) :
    Small (padded X S) f :=
  h.pull (Sub.pad X S)

theorem Small.padding (X : I → Tree) (S : I → ℕ) :
    Small (padded X S) S := by
  apply (Small.width (padded X S)).mono
  intro i
  rw [width_padded]
  omega

/-- The padded part stores S in unary, beginning with the low bits.
Its length is available to a uniform program. -/
theorem P.padding (X : I → Tree) (S : I → ℕ) :
    P (padded X S) S := by
  have h : P (padded X S) (fun i => 2 ^ S i) := P.of_raw (P.input _).left
  exact h.size.pred.congr fun i => by simp [Nat.size_pow]

/-- A growth bound in terms of the input and the padding supplies the
numerical bound needed for loops, products of ranges, or lists. -/
theorem Small.of_padding {f : I → ℕ} (d : ℕ)
    (h : ∀ i, f i ≤ ((X i).width + S i + 5)^d) : Small (padded X S) f := by
  refine ⟨d, fun i => ?_⟩
  rw [width_padded]
  exact h i

/-- The original program computes S in binary. The final power is a
primitive operation lowered by the arithmetic compiler with its *output*
width included in the bound. -/
theorem P.padding_program (hs : P X S) :
    ∃ p : Prog, ∃ a : ℕ, ∀ i,
      Run (max (((X i).width + 2)^a) (padded X S i).width) p (X i) (padded X S i) := by
  obtain ⟨c, a, hc⟩ := (P.const X (2 : ℕ)).pair hs
  refine ⟨.pair (.seq c (.prim (.op .pow))) (.prim .copy), a, fun i => ?_⟩
  let B := max (((X i).width + 2)^a) (padded X S i).width
  have h := (hc i).mono (show _ ≤ B from le_max_left _ _)
  have hout : (padded X S i).width ≤ B := le_max_right _ _
  have hx : (X i).width ≤ B := by
    rw [width_padded] at hout
    omega
  have hnum : (Tree.num (2 ^ S i)).width ≤ B := by
    change (Tree.num (2 ^ S i)).width + (X i).width + 1 ≤ B at hout
    omega
  exact .pair (.seq h (.prim (.op .pow) h.out hnum)) (.prim .copy hx hx) hout

/-- Cost before entering the padded program. The exponent a applies only to
the unpadded width. The exponent b is the compiler loss for the initial stage. -/
def padCost (w s a b : ℕ) := (max ((w + 2)^a) (w + s + 3) + 2)^b

theorem P.padding_machine (hs : P X S) :
    ∃ m : Machine, ∃ a b : ℕ, ∀ i, ∀ s u : Word,
      m.Runs (io ((X i).bits ++ s) u) (io ((padded X S i).bits ++ s) u)
        (padCost (X i).width (S i) a b) := by
  obtain ⟨p, a, hp⟩ := hs.padding_program
  obtain ⟨m, b, hm⟩ := Compiled.all arithmetic p
  refine ⟨m, a, b, fun i s u => ?_⟩
  have h := hm (hp i) s u
  rw [width_padded] at h
  exact h

/-- Full machine cost split by stage. Keeping the two exponents separate
allows a later asymptotic estimate to take their maximum. -/
theorem P.unpad_machine (hv : P (padded X S) v) (hs : P X S) :
    ∃ m : Machine, ∃ a b k : ℕ, ∀ i, ∀ s u : Word,
      m.Runs (io ((X i).bits ++ s) u) (io ((encode (v i)).bits ++ s) u)
        (padCost (X i).width (S i) a b + ((X i).width + S i + 5)^k) := by
  obtain ⟨m, a, b, hm⟩ := hs.padding_machine
  obtain ⟨n, k, hn⟩ := hv.bitMachine
  refine ⟨m.seq n, a, b, k, fun i s u => ?_⟩
  have h := hn i s u
  rw [width_padded] at h
  exact (hm i s u).seq h

/-- A coarse single-power corollary for arbitrary padding functions. -/
theorem P.unpad_steps (hv : P (padded X S) v) (hs : P X S) :
    ∃ m : Machine, ∃ d : ℕ, ∀ i,
      m.step^[((X i).width + S i + 5)^d] (some m.start, io (X i).bits []) =
        (none, io (encode (v i)).bits []) := by
  obtain ⟨m, a, b, k, hm⟩ := hv.unpad_machine hs
  have hw := (Small.width X).pad S
  have hpair := Small.width (padded X S)
  have hsetup := ((hw.cap a).max hpair).cap b
  obtain ⟨d, hd⟩ := hsetup.add (hpair.cap k)
  refine ⟨m, d, fun i => ?_⟩
  have h := hd i
  dsimp only at h
  rw [width_padded] at h
  have hrun := ((hm i [] []).mono h).iterate
  simpa only [List.append_nil] using hrun

#print axioms P.padding_program
#print axioms P.unpad_machine
#print axioms P.unpad_steps

end ECSolve.TraceCRT.BinaryPT
