/-
Shared definitions for the Comparator solution of `PolyTime.Challenge`.

The problem comes from `BinaryPT.PublicStatement`; the Formal Conjectures definitions and
`binaryDiscreteLog` below repeat the challenge's text byte for byte, so that the solution's
constants are the challenge's. Two small lemmas about `binaryDiscreteLog` follow for the bridge.
-/
import BinaryPT.PublicStatement
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.Encoding

-- The definitions `BitstringEncoding` (with its `Bool` and `List` instances) and
-- `ComplexityTheory.IsPolyTime` below are copied verbatim from google-deepmind/formal-conjectures
-- (Apache-2.0), files FormalConjecturesForMathlib/Computability/BitstringEncoding.lean and
-- FormalConjecturesForMathlib/Computability/Complexity.lean, so that the statement reads in the
-- same vocabulary as that repository's P vs NP and discrete-logarithm statements. Two changes,
-- both because the challenge's and the solution's copies must elaborate to the same terms although
-- they live in different modules: `undelimitBlocksAux_flatten_delimit` is not `private` here (a
-- private name carries the name of its module), and its proof does not use `grind` (see there).

open Computability

section BitstringEncodings

class BitstringEncoding α extends Computability.Encoding α Bool

namespace BitstringEncoding

variable {α β : Type*}

def bitEncode [BitstringEncoding α] (a : α) : List Bool := toEncoding.encode a

def bitDecode [BitstringEncoding α] (l : List Bool) : Option α := toEncoding.decode l

@[simp]
theorem bitDecode_bitEncode [BitstringEncoding α] (a : α) : bitDecode (bitEncode a) = some a :=
  toEncoding.decode_encode a

instance : BitstringEncoding Bool where
  encode b := [b]
  decode l := match l with
    | [b] => some b
    | _ => none
  decode_encode _ := rfl

def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

def undelimit : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: input => (undelimit input).map fun p => (b :: p.1, p.2)
  | _ => none

@[simp]
theorem undelimit_delimit (l rest : List Bool) :
    undelimit (delimit l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, undelimit, ih]

@[simp]
theorem length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]; omega

def undelimitBlocksAux : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, input =>
    (undelimit input).bind fun p => (undelimitBlocksAux fuel p.2).map (p.1 :: ·)

def undelimitBlocks (input : List Bool) : Option (List (List Bool)) :=
  undelimitBlocksAux input.length input

theorem length_le_length_flatten_delimit (l : List (List Bool)) :
    l.length ≤ ((l.map delimit).flatten).length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      length_delimit]
    omega

theorem undelimitBlocksAux_flatten_delimit (l : List (List Bool)) (fuel : ℕ)
    (hfuel : l.length ≤ fuel) : undelimitBlocksAux fuel ((l.map delimit).flatten) = some l := by
  induction l generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons b t ih =>
    rw [List.length_cons] at hfuel
    cases fuel with
    | zero => omega
    | succ fuel =>
      -- This equation holds by unfolding (`fuel + 1` and a nonempty list are constructors). It is
      -- stated by `rfl` rather than taken from `simp` or `grind`, whose equation lemmas for the
      -- overlapping patterns go through auxiliary matcher lemmas that are private, hence named
      -- after the module; the solution's copy of this proof must be the same term.
      have h : undelimitBlocksAux (fuel + 1) (((b :: t).map delimit).flatten) =
          (undelimit (((b :: t).map delimit).flatten)).bind
            fun p => (undelimitBlocksAux fuel p.2).map (p.1 :: ·) := by
        cases b <;> rfl
      rw [h, List.map_cons, List.flatten_cons, undelimit_delimit]
      show (undelimitBlocksAux fuel ((t.map delimit).flatten)).map (b :: ·) = some (b :: t)
      rw [ih fuel (by omega)]
      rfl

theorem undelimitBlocks_flatten_delimit (l : List (List Bool)) :
    undelimitBlocks ((l.map delimit).flatten) = some l :=
  undelimitBlocksAux_flatten_delimit l _ (length_le_length_flatten_delimit l)

@[simp]
theorem mapM_bitDecode_map_bitEncode [BitstringEncoding α] (l : List α) :
    (l.map bitEncode).mapM bitDecode = some l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

instance [BitstringEncoding α] : BitstringEncoding (List α) where
  encode l := ((l.map bitEncode).map delimit).flatten
  decode input := (undelimitBlocks input).bind (·.mapM bitDecode)
  decode_encode l := by
    rw [undelimitBlocks_flatten_delimit (l.map bitEncode)]
    exact mapM_bitDecode_map_bitEncode l

end BitstringEncoding

end BitstringEncodings

namespace ComplexityTheory

open Turing

def IsPolyTimeWithEncoding {α β Γα Γβ : Type} (ea : Encoding α Γα) (eb : Encoding β Γβ)
    (f : α → β) :=
  Nonempty (TM2ComputableInPolyTime ea.encode eb.encode f)

def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  IsPolyTimeWithEncoding (BitstringEncoding.toEncoding (α := α)) (BitstringEncoding.toEncoding (α := β)) f

end ComplexityTheory

namespace BinaryDLP

open Polynomial Turing ComplexityTheory

/-! ### The function problem -/

open Classical in
/-- The answer that `Correct` demands for the word `w`. `Correct` determines it uniquely when
it exists: the period and the exponent are least elements, the two branches of `Answer`
exclude each other, and the rejection answer `[false, false]` never collides with a success
answer. The default value is never used. -/
noncomputable def binaryDiscreteLog (w : List Bool) : List Bool :=
  if h : ∃ out, Correct w out then h.choose else [false, false]

theorem correct_binaryDiscreteLog {w : List Bool} (h : ∃ out, Correct w out) :
    Correct w (binaryDiscreteLog w) := by
  unfold binaryDiscreteLog
  split
  · rename_i hw
    exact hw.choose_spec
  · rename_i hw
    exact absurd h hw

/-- The single-tape theorem supplies an answer for every word. -/
theorem exists_correct_of_polynomialTime (h : PolynomialTime) (w : List Bool) :
    ∃ out, Correct w out := by
  obtain ⟨a, s, k, M, hM⟩ := h
  obtain ⟨j, -, q, out, -, -, hout⟩ := hM w
  exact ⟨out, hout⟩

end BinaryDLP
