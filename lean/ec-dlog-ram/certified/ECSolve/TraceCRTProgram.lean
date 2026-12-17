/-
Adapted from the following BinaryPT modules in Kaiyi Zhang’s binary-dlog project.
Source tree kzoacn/math, commit c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d.
Syntax, Types, Small, Basic, NatBounds, Nat, Pack, Loop, Integer.

MIT License

Copyright (c) 2026 Kaiyi Zhang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Log
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic

namespace ECSolve.TraceCRT

/- BinaryPT.Syntax -/

/-!
# A finite program syntax for polynomial computation

Trees have natural-number leaves in binary. A pair is an ordered node.
The bound of a run limits every intermediate tree and every iteration
count, including those of nested runs. There is no instruction for
evaluating an arbitrary function. A program is fixed before its input.
-/

namespace BinaryPT

inductive Tree where
  | num : ℕ → Tree
  | pair : Tree → Tree → Tree
  deriving DecidableEq, Repr

namespace Tree

def width : Tree → ℕ
  | num a => a.size + 1
  | pair a b => a.width + b.width + 1

def left : Tree → Tree
  | pair a _ => a
  | _ => num 0

def right : Tree → Tree
  | pair _ b => b
  | _ => num 0

def val : Tree → ℕ
  | num n => n
  | _ => 0

def isPair : Tree → Bool
  | pair .. => true
  | _ => false

end Tree

/-- Operations on binary integers. The magnitudes and signs of the two
extended gcd coefficients are requested separately. -/
inductive Op where
  | add | sub | mul | div | mod | pow | lt | le | size | log2 | bit
  | gcd | magA | magB | negA | negB

def Op.act : Op → ℕ → ℕ → ℕ
  | .add, a,b => a+b
  | .sub, a,b => a-b
  | .mul, a,b => a*b
  | .div, a,b => a/b
  | .mod, a,b => a%b
  | .pow, a,b => a^b
  | .lt, a,b => (decide (a < b)).toNat
  | .le, a,b => (decide (a ≤ b)).toNat
  | .size, a,_ => a.size
  | .log2, a,_ => a.log2
  | .bit, a,b => (a.testBit b).toNat
  | .gcd, a,b => a.gcd b
  | .magA, a,b => (a.gcdA b).natAbs
  | .magB, a,b => (a.gcdB b).natAbs
  | .negA, a,b => (decide (a.gcdA b < 0)).toNat
  | .negB, a,b => (decide (a.gcdB b < 0)).toNat

inductive Prim where
  | copy
  | lit : Tree → Prim
  | left
  | right
  | isPair
  | width
  | eq
  | op : Op → Prim

def Prim.act : Prim → Tree → Tree
  | .copy, x => x
  | .lit y, _ => y
  | .left, x => x.left
  | .right, x => x.right
  | .isPair, x => .num x.isPair.toNat
  | .width, x => .num x.width
  | .eq, x => .num (decide (x.left = x.right)).toNat
  | .op instr, x => .num (instr.act x.left.val x.right.val)

inductive Prog where
  | prim : Prim → Prog
  | pair : Prog → Prog → Prog
  | seq : Prog → Prog → Prog
  | branch : Prog → Prog → Prog → Prog
  | loop : Prog → Prog → Prog → Prog

/-- A trace with a common resource cap. In a loop, the body sees the
original input paired with the counter and the current state. -/
inductive Run (B : ℕ) : Prog → Tree → Tree → Prop where
  | prim {x : Tree} (p : Prim) (hx : x.width ≤ B) (hy : (p.act x).width ≤ B) :
      Run B (.prim p) x (p.act x)
  | pair {x y z : Tree} {a b : Prog} (ha : Run B a x y) (hb : Run B b x z)
      (hy : (Tree.pair y z).width ≤ B) : Run B (.pair a b) x (.pair y z)
  | seq {x y z : Tree} {a b : Prog} (ha : Run B a x y) (hb : Run B b y z) :
      Run B (.seq a b) x z
  | yes {x y : Tree} {c a b : Prog} (hc : Run B c x (.num 1)) (ha : Run B a x y) :
      Run B (.branch c a b) x y
  | no {x y : Tree} {c a b : Prog} (hc : Run B c x (.num 0)) (hb : Run B b x y) :
      Run B (.branch c a b) x y
  | loop {x : Tree} {c a b : Prog} {n : ℕ} (st : ℕ → Tree)
      (hc : Run B c x (.num n)) (hn : n ≤ B) (ha : Run B a x (st 0))
      (hb : ∀ j < n, Run B b (.pair x (.pair (.num j) (st j))) (st (j+1))) :
      Run B (.loop c a b) x (st n)

namespace Run

variable {B B' : ℕ} {p : Prog} {x y : Tree}

theorem out (h : Run B p x y) : y.width ≤ B := by
  induction h with
  | prim _ _ hy => exact hy
  | pair _ _ hy => exact hy
  | seq _ _ _ ih => exact ih
  | yes _ _ _ ih => exact ih
  | no _ _ _ ih => exact ih
  | @loop _ _ _ _ n st _ _ _ _ _ ha hb =>
    cases n with
    | zero => exact ha
    | succ j => exact hb j (Nat.lt_succ_self j)

theorem mono (h : Run B p x y) (hB : B ≤ B') : Run B' p x y := by
  induction h with
  | prim p hx hy => exact .prim p (hx.trans hB) (hy.trans hB)
  | pair _ _ hy h₁ h₂ => exact .pair h₁ h₂ (hy.trans hB)
  | seq _ _ h₁ h₂ => exact .seq h₁ h₂
  | yes _ _ h₁ h₂ => exact .yes h₁ h₂
  | no _ _ h₁ h₂ => exact .no h₁ h₂
  | loop st _ hn _ _ hc ha hb => exact .loop st hc (hn.trans hB) ha hb

end Run
end BinaryPT

/- BinaryPT.Types -/

/-! The input space is an arbitrary indexed family of trees. Data types can
depend on the index. Their encoders need no implementation if their use is
confined to proofs. A program realizing an output has to compute its code. -/
namespace BinaryPT

class Pack (A : Type) where
  encode : A → Tree

export Pack (encode)

class FaithfulPack (A : Type) [Pack A] : Prop where
  inj : Function.Injective (encode (A := A))

instance : Pack Tree := ⟨id⟩
instance : Pack ℕ := ⟨Tree.num⟩
instance : Pack Bool := ⟨fun b => Tree.num b.toNat⟩
instance : Pack Unit := ⟨fun _ => Tree.num 0⟩
instance : Pack ℤ := ⟨fun z => .pair (.num (decide (z < 0)).toNat) (.num z.natAbs)⟩
instance {n : ℕ} : Pack (Fin n) := ⟨fun u => .num u.val⟩
instance {n : ℕ} : Pack (ZMod n) := ⟨fun u => .num u.val⟩

variable {A B : Type}

instance [Pack A] [Pack B] : Pack (A × B) :=
  ⟨fun p => .pair (encode p.1) (encode p.2)⟩

instance [Pack A] : Pack (Option A) :=
  ⟨fun o => match o with
    | none => .num 0
    | some a => .pair (encode a) (.num 0)⟩

instance [Pack A] [Pack B] : Pack (A ⊕ B) :=
  ⟨fun o => match o with
    | .inl a => .pair (.num 0) (encode a)
    | .inr b => .pair (.num 1) (encode b)⟩

def listCode [Pack A] : List A → Tree
  | [] => .num 0
  | a :: xs => .pair (encode a) (listCode xs)
instance [Pack A] : Pack (List A) := ⟨listCode⟩

instance [Pack A] {p : A → Prop} : Pack (Subtype p) := ⟨fun x => encode x.val⟩

@[simp] theorem encode_tree (a : Tree) : encode a = a := rfl
@[simp] theorem encode_nat (a : ℕ) : encode a = .num a := rfl
@[simp] theorem encode_bool (a : Bool) : encode a = .num a.toNat := rfl
@[simp] theorem encode_prod [Pack A] [Pack B] (a : A) (b : B) :
    encode (a,b) = .pair (encode a) (encode b) := rfl
@[simp] theorem encode_nil [Pack A] : encode ([] : List A) = .num 0 := rfl
@[simp] theorem encode_cons [Pack A] (a : A) (as : List A) :
    encode (a :: as) = .pair (encode a) (encode as) := rfl
@[simp] theorem encode_none [Pack A] : encode (none : Option A) = .num 0 := rfl
@[simp] theorem encode_some [Pack A] (a : A) :
    encode (some a) = .pair (encode a) (.num 0) := rfl
@[simp] theorem encode_inl [Pack A] [Pack B] (a : A) :
    encode (Sum.inl a : A ⊕ B) = .pair (.num 0) (encode a) := rfl
@[simp] theorem encode_inr [Pack A] [Pack B] (b : B) :
    encode (Sum.inr b : A ⊕ B) = .pair (.num 1) (encode b) := rfl
@[simp] theorem encode_fin {n : ℕ} (u : Fin n) : encode u = .num u.val := rfl
@[simp] theorem encode_zmod {n : ℕ} (u : ZMod n) : encode u = .num u.val := rfl
@[simp] theorem encode_subtype [Pack A] {p : A → Prop} (u : Subtype p) :
    encode u = encode u.val := rfl

variable {I J : Type}

/-- A numerical, as opposed to bit-length, polynomial bound. -/
def Small (X : I → Tree) (t : I → ℕ) : Prop :=
  ∃ k : ℕ, ∀ i, t i ≤ ((X i).width + 2)^k

/-- A single uniform program with all intermediate widths and loop counts
bounded by a single polynomial of the initial tree's binary width. -/
def P (X : I → Tree) {A : I → Type} [∀ i, Pack (A i)] (v : ∀ i, A i) : Prop :=
  ∃ p : Prog, ∃ k : ℕ, ∀ i, Run (((X i).width + 2)^k) p (X i) (encode (v i))

/-- A reindexing where the old input can be computed from the new one. -/
def Sub (X : I → Tree) (Y : J → Tree) (σ : J → I) : Prop :=
  P Y (fun j => X (σ j))

/-- A polynomial width bound on every value of a varying type. -/
def Bounded (X : I → Tree) (A : I → Type) [∀ i, Pack (A i)] : Prop :=
  ∃ k : ℕ, ∀ i (x : A i), (encode x).width ≤ ((X i).width + 2)^k

/-- Functional interfaces are used for algebraic operations and for
querying polynomially many entries. No table of an exponential domain
has to be built. -/
def PF (X : I → Tree) {A B : I → Type} [∀ i, Pack (A i)] [∀ i, Pack (B i)]
    (f : ∀ i, A i → B i) : Prop :=
  ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
    ∀ {x : ∀ j, A (σ j)}, P Y x → P Y (fun j => f (σ j) (x j))

def PF₂ (X : I → Tree) {A B C : I → Type}
    [∀ i, Pack (A i)] [∀ i, Pack (B i)] [∀ i, Pack (C i)]
    (f : ∀ i, A i → B i → C i) : Prop :=
  ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
    ∀ {x : ∀ j, A (σ j)} {y : ∀ j, B (σ j)}, P Y x → P Y y →
      P Y (fun j => f (σ j) (x j) (y j))

end BinaryPT

/- BinaryPT.Small -/

/-!
# Uniform polynomial bounds on natural numbers

All bounds in this file concern the *value* of a natural number. In
particular, an exponent in `Small.pow` is fixed across the input family.
-/

namespace BinaryPT.Small

variable {I : Type} {X : I → Tree} {f g : I → ℕ}

theorem const (X : I → Tree) (c : ℕ) : Small X (fun _ => c) :=
  ⟨c.size, fun _ =>
    (Nat.lt_size_self c).le.trans (Nat.pow_le_pow_left (Nat.le_add_left 2 _) _)⟩

theorem width (X : I → Tree) : Small X (fun i => (X i).width) :=
  ⟨1, fun i => by rw [pow_one]; exact Nat.le_add_right _ 2⟩

theorem mono (hf : Small X f) (h : ∀ i, g i ≤ f i) : Small X g := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨k, fun i => (h i).trans (hk i)⟩

theorem congr (hf : Small X f) (h : ∀ i, f i = g i) : Small X g :=
  hf.mono fun i => (h i).ge

theorem max (hf : Small X f) (hg : Small X g) : Small X (fun i => max (f i) (g i)) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨Max.max a b, fun i => max_le ?_ ?_⟩
  · exact (ha i).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  · exact (hb i).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))

theorem add (hf : Small X f) (hg : Small X g) : Small X (fun i => f i + g i) := by
  obtain ⟨k, hk⟩ := hf.max hg
  refine ⟨k+1, fun i => ?_⟩
  rw [pow_succ]
  have h := Nat.add_le_add ((le_max_left _ _).trans (hk i)) ((le_max_right _ _).trans (hk i))
  rw [← Nat.mul_two] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.le_add_left 2 _))

theorem mul (hf : Small X f) (hg : Small X g) : Small X (fun i => f i * g i) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a+b, fun i => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (ha i) (hb i)

theorem pow (hf : Small X f) (k : ℕ) : Small X (fun i => f i ^ k) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a*k, fun i => ?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (ha i) k

theorem cap (hf : Small X f) (k : ℕ) : Small X (fun i => (f i + 2)^k) :=
  (hf.add (const X 2)).pow k

/-- A varying exponent is allowed when there is a constant upper bound.
Adding one to the base also handles the case of `0 ^ 0`. -/
theorem pow_le (hf : Small X f) {k : ℕ} (h : ∀ i, g i ≤ k) :
    Small X (fun i => f i ^ g i) :=
  ((hf.add (const X 1)).pow k).mono fun i =>
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (h i))

theorem succ (hf : Small X f) : Small X (fun i => (f i).succ) :=
  hf.add (const X 1)

theorem pred (hf : Small X f) : Small X (fun i => (f i).pred) :=
  hf.mono fun _ => Nat.pred_le _

theorem sub (hf : Small X f) (g : I → ℕ) : Small X (fun i => f i - g i) :=
  hf.mono fun _ => Nat.sub_le _ _

theorem div (hf : Small X f) (g : I → ℕ) : Small X (fun i => f i / g i) :=
  hf.mono fun _ => Nat.div_le_self _ _

theorem mod (hf : Small X f) (g : I → ℕ) : Small X (fun i => f i % g i) :=
  hf.mono fun _ => Nat.mod_le _ _

/-- Bounding a remainder by the modulus requires a nonzero modulus. -/
theorem mod_right (hg : Small X g) (f : I → ℕ) (h : ∀ i, 0 < g i) :
    Small X (fun i => f i % g i) :=
  hg.mono fun i => (Nat.mod_lt _ (h i)).le

theorem min_left (hf : Small X f) (g : I → ℕ) : Small X (fun i => min (f i) (g i)) :=
  hf.mono fun _ => min_le_left _ _

theorem min_right (hg : Small X g) (f : I → ℕ) : Small X (fun i => min (f i) (g i)) :=
  hg.mono fun _ => min_le_right _ _

theorem gcd (hf : Small X f) (hg : Small X g) : Small X (fun i => (f i).gcd (g i)) := by
  apply (hf.max hg).mono
  intro i
  rcases Nat.eq_zero_or_pos (f i) with h | h
  · simp [h]
  · exact (Nat.gcd_le_left _ h).trans (le_max_left _ _)

theorem lcm (hf : Small X f) (hg : Small X g) : Small X (fun i => (f i).lcm (g i)) :=
  (hf.mul hg).div (fun i => (f i).gcd (g i))

theorem size (hf : Small X f) : Small X (fun i => (f i).size) :=
  hf.mono fun _ => Nat.size_le.mpr Nat.lt_two_pow_self

theorem sqrt (hf : Small X f) : Small X (fun i => (f i).sqrt) :=
  hf.mono fun _ => (Nat.le_mul_self _).trans (Nat.sqrt_le _)

theorem log2 (hf : Small X f) : Small X (fun i => (f i).log2) :=
  hf.mono fun _ => Nat.log2_le_self _

theorem log (hf : Small X f) (b : I → ℕ) : Small X (fun i => Nat.log (b i) (f i)) :=
  hf.mono fun _ => Nat.log_le_self _ _

theorem clog (hf : Small X f) (b : I → ℕ) : Small X (fun i => Nat.clog (b i) (f i)) := by
  apply hf.mono
  intro i
  rcases le_or_gt (b i) 1 with h | h
  · rw [Nat.clog_of_left_le_one h]
    exact Nat.zero_le _
  · exact Nat.clog_le_of_le_pow
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h _))

/-- Rounding a small number down to a power of any base is small.
The separate zero case accounts for the value one when the exponent is zero. -/
theorem pow_log (hf : Small X f) (b : I → ℕ) :
    Small X (fun i => b i ^ Nat.log (b i) (f i)) := by
  apply hf.succ.mono
  intro i
  by_cases h : f i = 0
  · simp [h]
  · exact (Nat.pow_log_le_self _ h).trans (Nat.le_succ _)

/-- For rounding upwards, the base must also be small. -/
theorem pow_clog (hb : Small X g) (hf : Small X f) :
    Small X (fun i => g i ^ Nat.clog (g i) (f i)) := by
  apply (hb.mul hf).succ.mono
  intro i
  cases he : Nat.clog (g i) (f i) with
  | zero => rw [pow_zero]; exact Nat.succ_pos _
  | succ k =>
    rw [pow_succ']
    have hk : k < Nat.clog (g i) (f i) := he.symm ▸ Nat.lt_succ_self _
    exact (Nat.mul_le_mul_left _ (Nat.pow_lt_of_lt_clog hk).le).trans (Nat.le_succ _)

theorem two_pow_clog (hf : Small X f) : Small X (fun i => 2 ^ Nat.clog 2 (f i)) :=
  (const X 2).pow_clog hf

theorem two_pow_log2 (hf : Small X f) : Small X (fun i => 2 ^ (f i).log2) :=
  (hf.pow_log (fun _ => 2)).congr fun _ => by rw [Nat.log2_eq_log_two]

theorem two_pow_size (hf : Small X f) : Small X (fun i => 2 ^ (f i).size) := by
  apply ((const X 2).mul hf).succ.mono
  intro i
  cases he : (f i).size with
  | zero => rw [pow_zero]; exact Nat.succ_pos _
  | succ k =>
    rw [pow_succ']
    have hk : k < (f i).size := he.symm ▸ Nat.lt_succ_self _
    exact (Nat.mul_le_mul_left _ (Nat.lt_size.mp hk)).trans (Nat.le_succ _)

theorem pow_add {b : I → ℕ} (hf : Small X (fun i => b i ^ f i))
    (hg : Small X (fun i => b i ^ g i)) : Small X (fun i => b i ^ (f i + g i)) :=
  (hf.mul hg).congr fun _ => (Nat.pow_add _ _ _).symm

theorem pow_mul_const {b : I → ℕ} (hf : Small X (fun i => b i ^ f i)) (k : ℕ) :
    Small X (fun i => b i ^ (f i * k)) :=
  (hf.pow k).congr fun _ => (pow_mul _ _ _).symm

theorem pow_const_mul {b : I → ℕ} (hf : Small X (fun i => b i ^ f i)) (k : ℕ) :
    Small X (fun i => b i ^ (k * f i)) :=
  (hf.pow_mul_const k).congr fun _ => by rw [Nat.mul_comm]

theorem shiftRight (hf : Small X f) (g : I → ℕ) : Small X (fun i => f i >>> g i) :=
  hf.mono fun _ => Nat.shiftRight_le _ _

theorem shiftLeft (hf : Small X f) (k : ℕ) : Small X (fun i => f i <<< k) :=
  (hf.mul (const X (2 ^ k))).congr fun _ => (Nat.shiftLeft_eq_mul_pow _ _).symm

theorem bool (X : I → Tree) (b : I → Bool) : Small X (fun i => (b i).toNat) :=
  (const X 1).mono fun _ => Bool.toNat_le _

theorem ite (hf : Small X f) (hg : Small X g) (p : I → Prop) [∀ i, Decidable (p i)] :
    Small X (fun i => if p i then f i else g i) := by
  apply (hf.max hg).mono
  intro i
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- A uniform bound on each summand and a bound on the number of summands
suffice even if the index type and the finite set depend on the input. -/
theorem sum {A : I → Type*} {s : ∀ i, Finset (A i)} {v : ∀ i, A i → ℕ}
    (hs : Small X (fun i => (s i).card)) (hf : Small X f)
    (h : ∀ i, ∀ j ∈ s i, v i j ≤ f i) :
    Small X (fun i => ∑ j ∈ s i, v i j) := by
  apply (hs.mul hf).mono
  intro i
  simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul (s i) (v i) (f i) (h i)

theorem sum_range {v : I → ℕ → ℕ} (hf : Small X f) (hg : Small X g)
    (h : ∀ i, ∀ j < f i, v i j ≤ g i) :
    Small X (fun i => ∑ j ∈ Finset.range (f i), v i j) :=
  sum (s := fun i => Finset.range (f i)) (v := v)
    (hf.congr fun _ => (Finset.card_range _).symm) hg
    fun i j hj => h i j (Finset.mem_range.mp hj)

theorem list_sum {v : I → List ℕ} (hv : Small X (fun i => (v i).length)) (hf : Small X f)
    (h : ∀ i, ∀ j ∈ v i, j ≤ f i) : Small X (fun i => (v i).sum) := by
  apply (hv.mul hf).mono
  intro i
  simpa only [smul_eq_mul] using List.sum_le_card_nsmul (v i) (f i) (h i)

end BinaryPT.Small

/- BinaryPT.Basic -/

/-! Primitive closure and change of input for uniform computations. -/
namespace BinaryPT

variable {I J K : Type} {X : I → Tree} {Y : J → Tree} {Z : K → Tree}
  {σ : J → I} {τ : K → J}
  {A B : I → Type} [∀ i, Pack (A i)] [∀ i, Pack (B i)]
  {x : ∀ i, A i} {y : ∀ i, B i}

theorem P.width (h : P X x) : Small X (fun i => (encode (x i)).width) := by
  obtain ⟨p,k,hp⟩ := h
  exact ⟨k,fun i => (hp i).out⟩

theorem P.bitSize {n : I → ℕ} (h : P X n) : Small X (fun i => (n i).size) :=
  h.width.mono fun _ => Nat.le_add_right _ _

theorem P.raw (h : P X x) : P X (fun i => encode (x i)) := h

theorem P.of_raw (h : P X (fun i => encode (x i))) : P X x := h

theorem P.of_encode (h : P X x) (he : ∀ i, encode (x i) = encode (y i)) : P X y := by
  obtain ⟨p,k,hp⟩ := h
  exact ⟨p,k,fun i => by rw [← he i]; exact hp i⟩

theorem P.congr {z : ∀ i, A i} (h : P X x) (he : ∀ i, x i = z i) : P X z :=
  (funext he : x = z) ▸ h

theorem P.input (X : I → Tree) : P X X :=
  ⟨.prim .copy,1,fun _ => .prim _ (by rw [pow_one]; omega) (by rw [pow_one]; exact Nat.le_add_right _ _)⟩

theorem P.const {α : Type} [Pack α] (X : I → Tree) (a : α) : P X (fun _ => a) := by
  obtain ⟨k,hk⟩ := (Small.width X).max (Small.const X (encode a).width)
  exact ⟨.prim (.lit (encode a)), k, fun i =>
    .prim _ ((le_max_left _ _).trans (hk i)) ((le_max_right _ _).trans (hk i))⟩

theorem Sub.self (X : I → Tree) : Sub X X id := P.input X

theorem Sub.data (h : Sub X Y σ) : P Y (fun j => X (σ j)) := h

theorem Small.pull {v : I → ℕ} (hv : Small X v) (h : Sub X Y σ) :
    Small Y (fun j => v (σ j)) := by
  obtain ⟨k,hk⟩ := hv
  exact (h.data.width.cap k).mono fun j => hk (σ j)

theorem Bounded.pull (hb : Bounded X A) (h : Sub X Y σ) : Bounded Y (fun j => A (σ j)) := by
  obtain ⟨k,hk⟩ := hb
  obtain ⟨d,hd⟩ := h.data.width.cap k
  exact ⟨d, fun j a => (hk (σ j) a).trans (hd j)⟩

theorem Bounded.apply (hb : Bounded X A) (v : ∀ i, A i) :
    Small X (fun i => (encode (v i)).width) := by
  obtain ⟨k,hk⟩ := hb
  exact ⟨k,fun i => hk i (v i)⟩

theorem P.pull (hx : P X x) (h : Sub X Y σ) : P Y (fun j => x (σ j)) := by
  obtain ⟨p,k,hp⟩ := hx
  have hs := h.data.width.cap k
  obtain ⟨a,b,ha⟩ := h.data
  obtain ⟨d,hd⟩ := (((Small.width Y).cap b).max hs)
  exact ⟨.seq a p, d, fun j => .seq ((ha j).mono ((le_max_left _ _).trans (hd j)))
    ((hp (σ j)).mono ((le_max_right _ _).trans (hd j)))⟩

theorem Sub.trans (h : Sub X Y σ) (h' : Sub Y Z τ) : Sub X Z (fun k => σ (τ k)) :=
  h.data.pull h'

theorem Sub.reindex (X : I → Tree) (σ : J → I) : Sub X (fun j => X (σ j)) σ :=
  P.input _

theorem P.reindex (hx : P X x) (σ : J → I) :
    P (fun j => X (σ j)) (fun j => x (σ j)) := hx.pull (.reindex X σ)

theorem P.restrict (hx : P X x) (p : I → Prop) :
    P (fun i : Subtype p => X i.1) (fun i => x i.1) := hx.reindex Subtype.val

theorem P.prim (h : P X x) (p : Prim)
    (hb : Small X (fun i => (p.act (encode (x i))).width)) :
    P X (fun i => p.act (encode (x i))) := by
  obtain ⟨q,k,hq⟩ := h
  obtain ⟨d,hd⟩ := ((Small.width X).cap k).max hb
  refine ⟨.seq q (.prim p), d, fun i => ?_⟩
  have hl := (le_max_left _ _).trans (hd i)
  exact .seq ((hq i).mono hl) (.prim p ((hq i).out.trans hl)
    ((le_max_right _ _).trans (hd i)))

theorem P.treePair {u v : I → Tree} (h : P X u) (g : P X v) :
    P X (fun i => Tree.pair (u i) (v i)) := by
  obtain ⟨p,a,hp⟩ := h
  obtain ⟨q,b,hq⟩ := g
  obtain ⟨k,hk⟩ := ((((Small.width X).cap a).add ((Small.width X).cap b)).add (Small.const X 1))
  refine ⟨.pair p q, k, fun i => ?_⟩
  have hl := hk i
  dsimp only at hl
  have h1 := (hp i).out
  have h2 := (hq i).out
  simp only [encode_tree] at h1 h2
  exact .pair ((hp i).mono (by omega)) ((hq i).mono (by omega))
    (by simp only [Tree.width]; omega)

theorem P.pair (h : P X x) (g : P X y) : P X (fun i => (x i,y i)) := h.raw.treePair g.raw

theorem P.left {u : I → Tree} (h : P X u) : P X (fun i => (u i).left) := by
  apply h.prim .left
  apply (h.width.add (Small.const X 1)).mono
  intro i
  cases he : u i <;> simp [Tree.left, Tree.width, Prim.act]
  omega

theorem P.right {u : I → Tree} (h : P X u) : P X (fun i => (u i).right) := by
  apply h.prim .right
  apply (h.width.add (Small.const X 1)).mono
  intro i
  cases he : u i <;> simp [Tree.right, Tree.width, Prim.act]
  omega

theorem P.fst {v : ∀ i, A i × B i} (h : P X v) : P X (fun i => (v i).1) :=
  h.raw.left

theorem P.snd {v : ∀ i, A i × B i} (h : P X v) : P X (fun i => (v i).2) :=
  h.raw.right

theorem P.isPair {v : I → Tree} (h : P X v) : P X (fun i => (v i).isPair) := by
  apply P.of_raw
  apply h.prim .isPair
  apply (Small.const X 2).mono
  intro i
  change ((v i).isPair.toNat.size + 1) ≤ 2
  cases (v i).isPair <;> decide

theorem P.nat_op (op : Op) {a b : I → ℕ} (ha : P X a) (hb : P X b)
    (hs : Small X (fun i => (op.act (a i) (b i)).size)) :
    P X (fun i => op.act (a i) (b i)) :=
  (ha.pair hb).prim (.op op) (hs.add (Small.const X 1))

theorem P.widthCode (h : P X x) : P X (fun i => (encode (x i)).width) := by
  apply P.of_raw
  apply h.prim .width
  apply (h.width.add (Small.const X 1)).mono
  intro i
  exact Nat.add_le_add (Nat.size_le.mpr Nat.lt_two_pow_self) le_rfl



theorem Sub.restrict (X : I → Tree) (p : I → Prop) :
    Sub X (fun i : Subtype p => X i.1) Subtype.val := .reindex X _

theorem P.branch {b : I → Bool} (hb : P X b)
    (ht : P (fun i : {i // b i = true} => X i.1) (fun i => x i.1))
    (hf : P (fun i : {i // b i = false} => X i.1) (fun i => x i.1)) :
    P X x := by
  obtain ⟨p, a, hp⟩ := hb
  obtain ⟨q, c, hq⟩ := ht
  obtain ⟨r, d, hr⟩ := hf
  refine ⟨.branch p q r,a+c+d,fun i => ?_⟩
  have lift {e : ℕ} (he : e ≤ a+c+d) : ((X i).width + 2)^e ≤ ((X i).width + 2)^(a+c+d) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) he
  have h := (hp i).mono (lift (by omega))
  cases hi : b i with
  | false =>
    rw [hi] at h
    exact .no h ((hr ⟨i,hi⟩).mono (lift (by omega)))
  | true =>
    rw [hi] at h
    exact .yes h ((hq ⟨i,hi⟩).mono (lift (by omega)))

variable {b c : I → Bool} {z : ∀ i, A i}

theorem P.bite (hb : P X b) (hx : P X x) (hz : P X z) :
    P X (fun i => if b i then x i else z i) := by
  apply hb.branch
  · exact (hx.restrict _).congr fun i => (if_pos i.2).symm
  · exact (hz.restrict _).congr fun i => (if_neg (by simp [i.2])).symm

theorem P.ite {p : I → Prop} [∀ i, Decidable (p i)]
    (hp : P X (fun i => decide (p i))) (hx : P X x) (hz : P X z) :
    P X (fun i => if p i then x i else z i) :=
  (hp.bite hx hz).congr fun i => by simp

theorem P.eq [∀ i, FaithfulPack (A i)] [∀ i, DecidableEq (A i)]
    (hx : P X x) (hz : P X z) : P X (fun i => decide (x i = z i)) := by
  have hh : P X (fun i => decide (encode (x i) = encode (z i))) := by
    apply P.of_raw
    apply (hx.pair hz).prim .eq
    apply (Small.const X 2).mono
    intro i
    change (decide (encode (x i) = encode (z i))).toNat.size + 1 ≤ 2
    cases decide (encode (x i) = encode (z i)) <;> decide
  exact hh.congr fun i => by simp [FaithfulPack.inj.eq_iff]

theorem P.bnot (hb : P X b) : P X (fun i => !(b i)) :=
  (hb.bite (P.const X false) (P.const X true)).congr fun i => by cases b i <;> rfl

theorem P.band (hb : P X b) (hc : P X c) : P X (fun i => b i && c i) :=
  (hb.bite hc (P.const X false)).congr fun i => by cases b i <;> rfl

theorem P.bor (hb : P X b) (hc : P X c) : P X (fun i => b i || c i) :=
  (hb.bite (P.const X true) hc).congr fun i => by cases b i <;> rfl

variable {C : I → Type} [∀ i, Pack (C i)] {f : ∀ i, A i → B i}
  {g : ∀ i, A i → B i → C i}

theorem PF.pull (hf : PF X f) (h : Sub X Y σ) :
    PF Y (fun j => f (σ j)) :=
  fun {_ _ _} h' {_} hx => hf (h.trans h') hx

theorem PF₂.pull (hg : PF₂ X g) (h : Sub X Y σ) :
    PF₂ Y (fun j => g (σ j)) :=
  fun {_ _ _} h' {_ _} hx hy => hg (h.trans h') hx hy

theorem PF.apply (hf : PF X f) (hx : P X x) : P X (fun i => f i (x i)) :=
  hf (.self X) hx

theorem PF₂.apply (hg : PF₂ X g) (hx : P X x) (hy : P X y) :
    P X (fun i => g i (x i) (y i)) := hg (.self X) hx hy

end BinaryPT

/- BinaryPT.NatBounds -/

/-!
# Bit lengths for binary arithmetic

The extended Euclidean algorithm maintains a weighted bound separately
for each column. This gives a linear bit bound even for signed coefficients.
The bound for exponentiation depends on the *value* of the exponent.
-/

namespace BinaryPT

theorem size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  have ha : a < 2 ^ max a.size b.size := Nat.size_le.mp (le_max_left _ _)
  have hb : b < 2 ^ max a.size b.size := Nat.size_le.mp (le_max_right _ _)
  rw [Nat.size_le, pow_succ, Nat.mul_two]
  exact Nat.add_lt_add ha hb

theorem size_sub_le (a b : ℕ) : (a - b).size ≤ a.size :=
  Nat.size_le_size (Nat.sub_le _ _)

theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.lt_size_self _)

theorem size_div_le (a b : ℕ) : (a / b).size ≤ a.size :=
  Nat.size_le_size (Nat.div_le_self _ _)

theorem size_mod_le (a b : ℕ) : (a % b).size ≤ a.size :=
  Nat.size_le_size (Nat.mod_le _ _)

theorem size_pow_le (a b : ℕ) : (a ^ b).size ≤ a.size * b + 1 := by
  have h := Nat.size_le_size (Nat.pow_le_pow_left (Nat.lt_size_self a).le b)
  rwa [← pow_mul, Nat.size_pow] at h

theorem size_toNat_le (b : Bool) : b.toNat.size ≤ 1 := by
  cases b <;> decide

theorem size_size_le (a : ℕ) : a.size.size ≤ a.size :=
  Nat.size_le_size (Nat.size_le.mpr Nat.lt_two_pow_self)

theorem log2_le_size (a : ℕ) : a.log2 ≤ a.size := by
  by_cases ha : a = 0
  · simp [ha]
  exact (Nat.lt_size.mpr (Nat.log2_self_le ha)).le

theorem size_log2_le (a : ℕ) : a.log2.size ≤ a.size :=
  Nat.size_le_size (Nat.log2_le_self a)

theorem clog_two_eq_size_pred (a : ℕ) : Nat.clog 2 a = a.pred.size := by
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.clog_le_iff_le_pow Nat.one_lt_two, Nat.size_le, Nat.pred_eq_sub_one]
  have : 0 < (2 : ℕ) ^ k := Nat.pow_pos (by decide)
  omega

theorem size_gcd_le (a b : ℕ) : (a.gcd b).size ≤ max a.size b.size := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  exact (Nat.size_le_size (Nat.gcd_le_left b ha)).trans (le_max_left _ _)

/-- The last inequality bounds a full update, including the quotient product. -/
def BezoutColumn (m x y : ℕ) (s t : ℤ) : Prop :=
  s.natAbs ≤ m ∧ t.natAbs ≤ m ∧ x * t.natAbs + y * s.natAbs ≤ m

theorem BezoutColumn.step {m x y : ℕ} {s t : ℤ} (h : BezoutColumn m x y s t) (hx : 0 < x) :
    BezoutColumn m (y % x) x (t - (y : ℤ) / x * s) s := by
  let z := (y : ℤ) / x * s
  have hz : z.natAbs = (y / x) * s.natAbs := by
    unfold z
    rw [Int.natAbs_mul, ← Int.natCast_ediv, Int.natAbs_natCast]
  have hw : x * (t.natAbs + z.natAbs) + (y % x) * s.natAbs ≤ m := by
    rw [hz, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.add_mul,
      Nat.add_comm (x * (y / x)), Nat.mod_add_div]
    exact h.2.2
  have hn := Int.natAbs_sub_le t z
  have hsum := (Nat.le_mul_of_pos_left _ hx).trans ((Nat.le_add_right _ _).trans hw)
  refine ⟨hn.trans hsum, h.1, ?_⟩
  rw [Nat.add_comm]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ hn) le_rfl).trans hw

private theorem xgcdAux_bound {x y m n : ℕ} {s t s' t' : ℤ}
    (hs : BezoutColumn m x y s s') (ht : BezoutColumn n x y t t') :
    (Nat.xgcdAux x s t y s' t').2.1.natAbs ≤ m ∧
    (Nat.xgcdAux x s t y s' t').2.2.natAbs ≤ n := by
  induction x, y using Nat.gcd.induction generalizing s t s' t' with
  | H0 =>
    rw [Nat.xgcd_zero_left]
    exact ⟨hs.2.1, ht.2.1⟩
  | H1 x y hx ih =>
    rw [Nat.xgcdAux_rec hx]
    exact ih (hs.step hx) (ht.step hx)

/-- Each coefficient fits within the opposite input or 1, including at (0,0). -/
theorem bezout_abs_le (a b : ℕ) :
    (a.gcdA b).natAbs ≤ max 1 b ∧ (a.gcdB b).natAbs ≤ max 1 a := by
  have ha : BezoutColumn (max 1 b) a b 1 0 := by simp [BezoutColumn]
  have hb : BezoutColumn (max 1 a) a b 0 1 := by simp [BezoutColumn]
  have h := xgcdAux_bound ha hb
  rwa [Nat.xgcdAux_val, Nat.xgcd_val] at h

private theorem size_max_one_le (a : ℕ) : (max 1 a).size ≤ max 1 a.size := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rw [max_eq_right ha]
  exact le_max_right _ _

theorem size_gcdA_le (a b : ℕ) : (a.gcdA b).natAbs.size ≤ max 1 b.size :=
  (Nat.size_le_size (bezout_abs_le a b).1).trans (size_max_one_le b)

theorem size_gcdB_le (a b : ℕ) : (a.gcdB b).natAbs.size ≤ max 1 a.size :=
  (Nat.size_le_size (bezout_abs_le a b).2).trans (size_max_one_le a)

end BinaryPT

/- BinaryPT.Nat -/

/-!
# Polynomial-time computation on binary naturals

For ordinary powers, the exponent must be polynomially bounded in value.
The other arithmetic operations only require bounds on input bit lengths.
-/

namespace BinaryPT

variable {I : Type} {X : I → Tree} {x y : I → ℕ}

/-- Every primitive preserves polynomial bit length. For exponentiation
we additionally bound the value of the second operand. -/
theorem Op.small_size (op : Op) (hx : Small X (fun i => (x i).size))
    (hy : Small X (fun i => (y i).size)) (hp : op = .pow → Small X y) :
    Small X (fun i => (op.act (x i) (y i)).size) := by
  have one := Small.const X 1
  cases op with
  | add => exact ((hx.max hy).add one).mono fun _ => size_add_le _ _
  | sub => exact hx.mono fun _ => size_sub_le _ _
  | mul => exact (hx.add hy).mono fun _ => size_mul_le _ _
  | div => exact hx.mono fun _ => size_div_le _ _
  | mod => exact hx.mono fun _ => size_mod_le _ _
  | pow => exact ((hx.mul (hp rfl)).add one).mono fun _ => size_pow_le _ _
  | size => exact hx.mono fun _ => size_size_le _
  | log2 => exact hx.mono fun _ => size_log2_le _
  | gcd => exact (hx.max hy).mono fun _ => size_gcd_le _ _
  | magA => exact (one.max hy).mono fun _ => size_gcdA_le _ _
  | magB => exact (one.max hx).mono fun _ => size_gcdB_le _ _
  | lt | le | bit | negA | negB => exact one.mono fun _ => size_toNat_le _

namespace P

theorem natOp (op : Op) (hx : P X x) (hy : P X y)
    (hp : op = .pow → Small X y := by intro h; cases h) :
    P X (fun i => op.act (x i) (y i)) :=
  nat_op op hx hy (op.small_size hx.bitSize hy.bitSize hp)

theorem nadd (hx : P X x) (hy : P X y) : P X (fun i => x i + y i) :=
  natOp .add hx hy

theorem nsub (hx : P X x) (hy : P X y) : P X (fun i => x i - y i) :=
  natOp .sub hx hy

theorem nmul (hx : P X x) (hy : P X y) : P X (fun i => x i * y i) :=
  natOp .mul hx hy

theorem ndiv (hx : P X x) (hy : P X y) : P X (fun i => x i / y i) :=
  natOp .div hx hy

theorem nmod (hx : P X x) (hy : P X y) : P X (fun i => x i % y i) :=
  natOp .mod hx hy

theorem npow (hx : P X x) (hy : P X y) (hs : Small X y) :
    P X (fun i => x i ^ y i) :=
  natOp .pow hx hy (fun _ => hs)

theorem npow_const (hx : P X x) (k : ℕ) : P X (fun i => x i ^ k) :=
  hx.npow (const X k) (Small.const X k)

/-- For bases at least two, the numerical restriction on the exponent
is necessary as well. Every realization must store the full result. -/
theorem npow_iff (hx : P X x) (hy : P X y) (hbase : ∀ i, 2 ≤ x i) :
    P X (fun i => x i ^ y i) ↔ Small X y := by
  refine ⟨fun hp => hp.bitSize.mono fun i => ?_, hx.npow hy⟩
  exact (Nat.lt_size.mpr (Nat.pow_le_pow_left (hbase i) (y i))).le

theorem nlt (hx : P X x) (hy : P X y) : P X (fun i => decide (x i < y i)) :=
  natOp .lt hx hy

theorem nle (hx : P X x) (hy : P X y) : P X (fun i => decide (x i ≤ y i)) :=
  natOp .le hx hy

theorem size (hx : P X x) : P X (fun i => (x i).size) :=
  natOp .size hx (const X 0)

theorem log2 (hx : P X x) : P X (fun i => (x i).log2) :=
  natOp .log2 hx (const X 0)

theorem small_log2 (hx : P X x) : Small X (fun i => (x i).log2) :=
  hx.bitSize.mono fun _ => log2_le_size _

theorem log_two (hx : P X x) : P X (fun i => Nat.log 2 (x i)) :=
  hx.log2.congr fun _ => Nat.log2_eq_log_two

theorem testBit (hx : P X x) (hy : P X y) : P X (fun i => (x i).testBit (y i)) :=
  natOp .bit hx hy

theorem gcd (hx : P X x) (hy : P X y) : P X (fun i => (x i).gcd (y i)) :=
  natOp .gcd hx hy

theorem gcdA (hx : P X x) (hy : P X y) : P X (fun i => (x i).gcdA (y i)) :=
  (natOp .negA hx hy).pair (natOp .magA hx hy)

theorem gcdB (hx : P X x) (hy : P X y) : P X (fun i => (x i).gcdB (y i)) :=
  (natOp .negB hx hy).pair (natOp .magB hx hy)

theorem lcm (hx : P X x) (hy : P X y) : P X (fun i => (x i).lcm (y i)) :=
  (hx.nmul hy).ndiv (hx.gcd hy)

theorem succ (hx : P X x) : P X (fun i => (x i).succ) :=
  hx.nadd (const X 1)

theorem pred (hx : P X x) : P X (fun i => (x i).pred) :=
  (hx.nsub (const X 1)).congr fun _ => Nat.pred_eq_sub_one.symm

theorem clog_two (hx : P X x) : P X (fun i => Nat.clog 2 (x i)) :=
  hx.pred.size.congr fun _ => (clog_two_eq_size_pred _).symm

theorem small_clog_two (hx : P X x) : Small X (fun i => Nat.clog 2 (x i)) :=
  hx.bitSize.mono fun _ => Nat.clog_le_of_le_pow (Nat.lt_size_self _).le

theorem nmin (hx : P X x) (hy : P X y) : P X (fun i => min (x i) (y i)) :=
  (hx.nsub (hx.nsub hy)).congr fun _ => by omega

theorem nmax (hx : P X x) (hy : P X y) : P X (fun i => max (x i) (y i)) :=
  ((hx.nsub hy).nadd hy).congr fun _ => by omega

theorem shiftLeft (hx : P X x) (hy : P X y) (hs : Small X y) :
    P X (fun i => x i <<< y i) :=
  (hx.nmul ((const X 2).npow hy hs)).congr fun _ => (Nat.shiftLeft_eq_mul_pow _ _).symm

/-- A shift beyond the most significant bit returns zero. Capping the
shift at the operand's width bounds the power constructed for division. -/
theorem shiftRight (hx : P X x) (hy : P X y) : P X (fun i => x i >>> y i) := by
  have hp := (const X 2).npow (hy.nmin hx.size) (hx.bitSize.min_right y)
  apply (hx.ndiv hp).congr
  intro i
  rw [Nat.shiftRight_eq_div_pow]
  rcases le_total (y i) (x i).size with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.div_eq_of_lt (Nat.lt_size_self _),
      Nat.div_eq_of_lt (Nat.size_le.mp h)]

end P
end BinaryPT

/- BinaryPT.Pack -/

/-!
# Injectivity and binary widths of the data encodings

The modulus and subtype predicates are parameters of the type. Their proofs
and values are absent from the tree. Injectivity is asserted within each
type, so no comparison needs to recover these parameters.
-/

namespace BinaryPT

variable {A B : Type} {n : ℕ}

@[simp] theorem encode_unit (u : Unit) : encode u = .num 0 := rfl
@[simp] theorem encode_int (z : ℤ) :
    encode z = .pair (.num (decide (z < 0)).toNat) (.num z.natAbs) := rfl

theorem encode_injective [Pack A] [FaithfulPack A] :
    Function.Injective (encode (A := A)) := FaithfulPack.inj

@[simp] theorem encode_inj [Pack A] [FaithfulPack A] {x y : A} :
    encode x = encode y ↔ x = y := encode_injective.eq_iff

instance : FaithfulPack Tree := ⟨Function.injective_id⟩
instance : FaithfulPack ℕ := ⟨fun _ _ h => Tree.num.inj h⟩
instance : FaithfulPack Unit := ⟨fun _ _ _ => Subsingleton.elim _ _⟩

instance : FaithfulPack Bool where
  inj := by
    intro x y
    cases x <;> cases y <;> simp

instance : FaithfulPack ℤ where
  inj := by
    intro x y h
    have hs : decide (x < 0) = decide (y < 0) := encode_injective (Tree.pair.inj h).1
    have hs' : x < 0 ↔ y < 0 := by simpa using hs
    have hm : x.natAbs = y.natAbs := Tree.num.inj (Tree.pair.inj h).2
    omega

instance : FaithfulPack (Fin n) := ⟨fun _ _ h => Fin.ext (Tree.num.inj h)⟩

instance [NeZero n] : FaithfulPack (ZMod n) :=
  ⟨fun _ _ h => ZMod.val_injective n (Tree.num.inj h)⟩

section

variable [Pack A] [FaithfulPack A] [Pack B] [FaithfulPack B]

instance : FaithfulPack (A × B) where
  inj := by
    intro x y h
    exact Prod.ext (encode_injective (Tree.pair.inj h).1) (encode_injective (Tree.pair.inj h).2)

instance : FaithfulPack (A ⊕ B) where
  inj := by
    intro x y
    cases x <;> cases y <;> simp

instance : FaithfulPack (Option A) where
  inj := by
    intro x y
    cases x <;> cases y <;> simp

instance : FaithfulPack (List A) where
  inj := by
    intro xs
    induction xs with
    | nil => intro ys; cases ys <;> simp
    | cons x xs ih =>
      intro ys h
      cases ys with
      | nil => simp at h
      | cons y ys =>
        obtain ⟨h₁, h₂⟩ := Tree.pair.inj h
        exact congrArg₂ List.cons (encode_injective h₁) (ih h₂)

instance {p : A → Prop} : FaithfulPack (Subtype p) :=
  ⟨fun _ _ h => Subtype.ext (encode_injective h)⟩

end

theorem width_encode_nat (a : ℕ) : (encode a).width = a.size + 1 := rfl

theorem width_encode_bool (b : Bool) : (encode b).width = b.toNat + 1 := by
  cases b <;> rfl

theorem width_encode_unit (u : Unit) : (encode u).width = 1 := rfl

theorem width_encode_int (z : ℤ) :
    (encode z).width = z.natAbs.size + (decide (z < 0)).toNat + 3 := by
  change (encode (decide (z < 0))).width + (encode z.natAbs).width + 1 = _
  rw [width_encode_bool, width_encode_nat]
  omega

theorem width_encode_fin (a : Fin n) : (encode a).width = a.val.size + 1 := rfl

theorem width_encode_zmod (a : ZMod n) : (encode a).width = a.val.size + 1 := rfl

variable [Pack A] [Pack B]

theorem width_encode_subtype {p : A → Prop} (a : Subtype p) :
    (encode a).width = (encode a.val).width := rfl

theorem width_encode_prod (p : A × B) :
    (encode p).width = (encode p.1).width + (encode p.2).width + 1 := rfl

theorem width_encode_inl (a : A) :
    (encode (Sum.inl a : A ⊕ B)).width = (encode a).width + 2 := by
  change 1 + (encode a).width + 1 = _
  omega

theorem width_encode_inr (b : B) :
    (encode (Sum.inr b : A ⊕ B)).width = (encode b).width + 3 := by
  change 2 + (encode b).width + 1 = _
  omega

theorem width_encode_none : (encode (none : Option A)).width = 1 := rfl

theorem width_encode_some (a : A) : (encode (some a)).width = (encode a).width + 2 := rfl

theorem width_encode_nil : (encode ([] : List A)).width = 1 := rfl

theorem width_encode_cons (x : A) (xs : List A) :
    (encode (x :: xs)).width = (encode x).width + (encode xs).width + 1 := rfl

theorem width_encode_list (xs : List A) :
    (encode xs).width = (xs.map fun x => (encode x).width).sum + xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [width_encode_cons, ih, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem length_le_width_encode (xs : List A) : xs.length ≤ (encode xs).width := by
  rw [width_encode_list]
  omega

theorem width_encode_of_mem {x : A} {xs : List A} (hx : x ∈ xs) :
    (encode x).width ≤ (encode xs).width := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [width_encode_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := ih h
      omega

theorem width_encode_list_le (xs : List A) {w : ℕ}
    (h : ∀ x ∈ xs, (encode x).width ≤ w) :
    (encode xs).width ≤ xs.length * (w + 1) + 1 := by
  induction xs with
  | nil => simp only [width_encode_nil, List.length_nil, zero_mul, zero_add, le_refl]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [width_encode_cons, List.length_cons, Nat.succ_mul]
    omega

theorem width_encode_drop_le (xs : List A) (n : ℕ) :
    (encode (xs.drop n)).width ≤ (encode xs).width := by
  induction n generalizing xs with
  | zero => exact le_rfl
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.drop_succ_cons, width_encode_cons]
      have := ih xs
      omega

end BinaryPT

/- BinaryPT.Loop -/

/-!
# Iteration on reachable states

The type of the state may vary with both the input and the iteration.
The loop body is compiled once on a family indexed by the actual calls.
-/

namespace BinaryPT

/-- Compute the final state of a polynomially bounded loop. The step
program need only compute successors of states on the given trajectory. -/
theorem P.loop {I : Type} {X : I → Tree} {n : I → ℕ}
    {A : I → ℕ → Type} [∀ i j, Pack (A i j)]
    (hn : P X n) (hs : Small X n) (st : ∀ i j, A i j)
    (hw : ∃ k : ℕ, ∀ i j, j ≤ n i → (encode (st i j)).width ≤ ((X i).width + 2)^k)
    (h0 : P X (fun i => st i 0))
    (hstep : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {j : J → ℕ}, (∀ t, j t < n (σ t)) → P Y j →
        P Y (fun t => st (σ t) (j t)) → P Y (fun t => st (σ t) (j t + 1))) :
    P X (fun i => st i (n i)) := by
  let J := Σ i, Fin (n i)
  let Z : J → Tree := fun t => X t.1
  let j : J → ℕ := fun t => t.2.val
  let s : J → Tree := fun t => encode (st t.1 (j t))
  let Y : J → Tree := fun t => .pair (Z t) (.pair (.num (j t)) (s t))
  have hY := P.input Y
  have hsub : Sub X Y (fun t => t.1) := hY.left
  have hj : P Y j := P.of_raw hY.right.left
  have hst : P Y (fun t => st t.1 (j t)) := P.of_raw hY.right.right
  obtain ⟨b, kb, hb⟩ := hstep hsub (j := j) (fun t => t.2.isLt) hj hst
  -- Measure the extended input against the original input at the same call.
  obtain ⟨kw, hkw⟩ := hw
  obtain ⟨kn, hkn⟩ := hs
  have sj : Small Z j := ⟨kn, fun t => t.2.isLt.le.trans (hkn t.1)⟩
  have ss : Small Z (fun t => (s t).width) := ⟨kw, fun t => hkw _ _ t.2.isLt.le⟩
  have sy : Small Z (fun t => (Y t).width) :=
    ((Small.width Z).add (sj.size.succ.add ss).succ).succ
  obtain ⟨k, hk⟩ := sy.cap kb
  obtain ⟨c, kc, hc⟩ := hn
  obtain ⟨a, ka, ha⟩ := h0
  let K := max (max kc kn) (max ka k)
  refine ⟨.loop c a b, K, fun i => ?_⟩
  have lift {e : ℕ} (he : e ≤ K) : ((X i).width + 2)^e ≤ ((X i).width + 2)^K :=
    Nat.pow_le_pow_right (Nat.succ_pos _) he
  refine Run.loop (fun u => encode (st i u)) ((hc i).mono (lift (by omega)))
    ((hkn i).trans (lift (by omega))) ((ha i).mono (lift (by omega))) ?_
  intro u hu
  let t : J := ⟨i, u, hu⟩
  exact (hb t).mono ((hk t).trans (lift (by omega)))

end BinaryPT

/- BinaryPT.Integer -/

/-!
# Uniform arithmetic on signed binary integers

The sign bit and the magnitude are separately accessible. Differences of
natural numbers provide canonical encodings, including zero. The quotient
uses Euclidean rounding for negative numerators and Lean's convention at
a zero denominator.
-/

namespace BinaryPT.P

variable {I : Type} {X : I → Tree} {a b n m : I → ℕ} {x y : I → ℤ}

theorem natAbs (hx : P X x) : P X (fun i => (x i).natAbs) := hx.raw.right

theorem isNeg (hx : P X x) : P X (fun i => decide (x i < 0)) := hx.raw.left

theorem intCast (ha : P X a) : P X (fun i => (a i : ℤ)) := by
  apply ((P.const X false).pair ha).of_encode
  intro i
  simp [show ¬(a i : ℤ) < 0 by omega]

/-- Signed difference of natural numbers. -/
theorem idiff (ha : P X a) (hb : P X b) : P X (fun i => (a i : ℤ) - b i) := by
  apply ((ha.nlt hb).pair ((ha.nsub hb).nadd (hb.nsub ha))).of_encode
  intro i
  have hs : decide (a i < b i) = decide ((a i : ℤ) - b i < 0) :=
    decide_eq_decide.mpr (by omega)
  have hv : a i - b i + (b i - a i) = ((a i : ℤ) - b i).natAbs := by omega
  rw [encode_prod, encode_bool, encode_nat, encode_int, hs, hv]

theorem itoNat (hx : P X x) : P X (fun i => (x i).toNat) := by
  apply (hx.isNeg.ite (P.const X (0 : ℕ)) hx.natAbs).congr
  intro i
  split <;> omega

theorem inegToNat (hx : P X x) : P X (fun i => (-x i).toNat) := by
  apply (hx.isNeg.ite hx.natAbs (P.const X (0 : ℕ))).congr
  intro i
  split <;> omega

theorem ineg (hx : P X x) : P X (fun i => -x i) :=
  (hx.inegToNat.idiff hx.itoNat).congr fun _ => by omega

theorem iadd (hx : P X x) (hy : P X y) : P X (fun i => x i + y i) :=
  ((hx.itoNat.nadd hy.itoNat).idiff (hx.inegToNat.nadd hy.inegToNat)).congr
    fun _ => by omega

theorem isub (hx : P X x) (hy : P X y) : P X (fun i => x i - y i) :=
  (hx.iadd hy.ineg).congr fun _ => (sub_eq_add_neg _ _).symm

theorem ilt (hx : P X x) (hy : P X y) : P X (fun i => decide (x i < y i)) :=
  (hx.isub hy).isNeg.congr fun _ => decide_eq_decide.mpr (by omega)

theorem ile (hx : P X x) (hy : P X y) : P X (fun i => decide (x i ≤ y i)) :=
  ((hx.itoNat.nadd hy.inegToNat).nle (hy.itoNat.nadd hx.inegToNat)).congr
    fun _ => decide_eq_decide.mpr (by omega)

private theorem mul_parts (x y : ℤ) :
    ((x.toNat * y.toNat + (-x).toNat * (-y).toNat : ℕ) : ℤ) -
      ((x.toNat * (-y).toNat + (-x).toNat * y.toNat : ℕ) : ℤ) = x * y := by
  simp only [Int.natCast_add, Int.natCast_mul]
  calc
    _ = (↑x.toNat - ↑(-x).toNat : ℤ) * (↑y.toNat - ↑(-y).toNat : ℤ) := by
      rw [sub_mul, mul_sub, mul_sub]
      omega
    _ = _ := by rw [Int.toNat_sub_toNat_neg, Int.toNat_sub_toNat_neg]

theorem imul (hx : P X x) (hy : P X y) : P X (fun i => x i * y i) := by
  have hp := (hx.itoNat.nmul hy.itoNat).nadd (hx.inegToNat.nmul hy.inegToNat)
  have hn := (hx.itoNat.nmul hy.inegToNat).nadd (hx.inegToNat.nmul hy.itoNat)
  exact (hp.idiff hn).congr fun _ => mul_parts _ _

private theorem div_nat (x : ℤ) (n : ℕ) :
    (if x < 0 then -((x.natAbs/n : ℕ) : ℤ) -
      (if x.natAbs % n = 0 then 0 else if n = 0 then 0 else 1)
     else ((x.natAbs/n : ℕ) : ℤ)) = x / ↑n := by
  rw [Int.natCast_ediv]
  split
  next h =>
    conv => rhs; rw [show x = -(x.natAbs : ℤ) by omega]
    simp only [Int.neg_ediv, Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]
    have hs : (↑n : ℤ).sign = if n = 0 then 0 else 1 := by
      split
      next h => rw [h]; rfl
      next h => exact Int.sign_eq_one_of_pos (by omega)
    rw [hs]
  next h => rw [Int.natAbs_of_nonneg (by omega : 0 ≤ x)]

private theorem div_sign (x y : ℤ) :
    (if y < 0 then -(x / ↑y.natAbs) else x / ↑y.natAbs) = x / y := by
  split
  next h =>
    have hneg : (y.natAbs : ℤ) = -y := by omega
    rw [hneg, Int.ediv_neg, neg_neg]
  next h => rw [Int.natAbs_of_nonneg (by omega : 0 ≤ y)]

theorem idivNat (hx : P X x) (hn : P X n) : P X (fun i => x i / ↑(n i)) := by
  have hq := (hx.natAbs.ndiv hn).intCast
  have h0 := P.const X (0 : ℤ)
  have h1 := P.const X (1 : ℤ)
  have hs := (hn.eq (P.const X 0)).ite h0 h1
  have hr := ((hx.natAbs.nmod hn).eq (P.const X 0)).ite h0 hs
  exact (hx.isNeg.ite (hq.ineg.isub hr) hq).congr fun _ => div_nat _ _

theorem idiv (hx : P X x) (hy : P X y) : P X (fun i => x i / y i) := by
  have hq := hx.idivNat hy.natAbs
  exact (hy.isNeg.ite hq.ineg hq).congr fun _ => div_sign _ _

theorem imod (hx : P X x) (hy : P X y) : P X (fun i => x i % y i) :=
  (hx.isub (hy.imul (hx.idiv hy))).congr fun _ => (Int.emod_def _ _).symm

theorem ipow (hx : P X x) (hn : P X n) (hs : Small X n) :
    P X (fun i => x i ^ n i) := by
  have hp := (hx.natAbs.npow hn hs).intCast
  have he := (hn.nmod (P.const X 2)).eq (P.const X 0)
  apply (hx.isNeg.ite (he.ite hp hp.ineg) hp).congr
  intro i
  rw [Int.natCast_pow]
  split
  next h =>
    conv => rhs; rw [show x i = -((x i).natAbs : ℤ) by omega, neg_pow, neg_one_pow_eq_ite]
    simp only [Nat.even_iff]
    split <;> simp
  next h => rw [Int.natAbs_of_nonneg (by omega : 0 ≤ x i)]

private theorem chineseRemainder_val {n m : ℕ} (hc : n.Coprime m) (a b : ℕ) :
    (if n = 0 then a else if m = 0 then b else
      (((n : ℤ) * n.gcdA m * b + (m : ℤ) * n.gcdB m * a) % ↑(n*m)).toNat) =
      (Nat.chineseRemainder hc a b).val := by
  unfold Nat.chineseRemainder Nat.chineseRemainder'
  by_cases hn : n = 0
  · rw [if_pos hn, dif_pos hn]
  rw [if_neg hn, dif_neg hn]
  by_cases hm : m = 0
  · rw [if_pos hm, dif_pos hm]
  rw [if_neg hm, dif_neg hm, Subtype.coe_mk, Nat.xgcd_val, hc.gcd_eq_one, hc.lcm_eq_mul]
  simp

/-- Bézout reconstruction of the representative chosen by Mathlib.
The zero-modulus branches are part of the same program. -/
theorem chineseRemainder (hn : P X n) (hm : P X m) (ha : P X a) (hb : P X b)
    (hc : ∀ i, (n i).Coprime (m i)) :
    P X (fun i => (Nat.chineseRemainder (hc i) (a i) (b i)).val) := by
  have hl := (hn.intCast.imul (hn.gcdA hm)).imul hb.intCast
  have hr := (hm.intCast.imul (hn.gcdB hm)).imul ha.intCast
  have hu := ((hl.iadd hr).imod (hn.nmul hm).intCast).itoNat
  have h0 := P.const X (0 : ℕ)
  exact ((hn.eq h0).ite ha ((hm.eq h0).ite hb hu)).congr fun i =>
    chineseRemainder_val (hc i) _ _

end BinaryPT.P

end ECSolve.TraceCRT
