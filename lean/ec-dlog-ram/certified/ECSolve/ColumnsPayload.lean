import ECSolve.ColumnsTable
import ECSolve.ColumnsForms

/-!
# From selected rows to the fixed units in each digit product

A payload stores the offsets, the two coordinates and the units on
single columns and distinct pair sums. The unused diagonal may contain
a fallback unit. A source net evaluator computes the tables without
constructing the homomorphism used to prove their correctness.
-/

namespace ECSolve.Columns

open ECIdentity ECIdentity.Digits ECIdentity.Pullback Finset

variable {K A G : Type*} [Field K] [AddCommGroup A] [AddCommGroup G] {B d : ℕ}

structure Payload (K : Type*) [Field K] (d : ℕ) where
  ks : Table (Trial d) d
  entries : Table (Entry K) d
  single : Table Kˣ d
  pairs : Table (Table Kˣ d) d

namespace Payload

variable (D : Payload K d)

def h (i : Col d) := (D.ks.read i).val

def x (i : Col d) := (D.entries.read i).x

def y (i : Col d) := (D.entries.read i).y

def c : Edge.Label d → Kˣ := Sum.elim D.single.read (fun ij => (D.pairs.read ij.1).read ij.2)

def v (B : ℕ) (hd : 0 < d) := forms B hd D.h

theorem h_bound (i : Col d) : D.h i ≤ 6*d+2 := Nat.le_of_lt_succ (D.ks.read i).isLt

variable {F : Frame A K} {π : A →+ G} {u : A} {hd : 0 < d} {w : Word B d}

structure Realizes (p : Plan F π u hd w) : Prop where
  h_eq : D.h = p.h
  w_eq : ∀ i, (D.entries.read i).w = F.W (p.t i)
  x_eq : ∀ i, D.x i = F.x (p.t i)
  y_eq : ∀ i, D.y i = F.y (p.t i)
  c_eq : D.c = p.data.c
  v_eq : D.v B hd = p.v

namespace Realizes

variable {D} {p : Plan F π u hd w} (H : D.Realizes p)

include H

theorem anchor : D.h (first hd) = 0 := by rw [H.h_eq, p.first_zero]

theorem represents : Edge.RepresentsAll hd D.h w (D.v B hd) := by
  rw [H.h_eq, H.v_eq]
  exact p.represents

theorem mark {i : Col d} (hi : i ≠ first hd) :
    p.net.Mark (Uniqueness.axis i) (D.x i) (D.y i) := by
  rw [H.x_eq, H.y_eq]
  exact p.mark hi

theorem x_injective (hk : ∀ a, F.W a = 0 ↔ π a = 0) : Function.Injective D.x := by
  rw [funext H.x_eq]
  exact p.x_injective hk

theorem anchor_x : D.x (first hd) = 0 := by rw [H.x_eq, p.anchor, Columns.anchor_x]

theorem anchor_y : D.y (first hd) = 0 := by rw [H.y_eq, p.anchor, Columns.anchor_y]

theorem x_nonzero (hk : ∀ a, F.W a = 0 ↔ π a = 0) {i : Col d} (hi : i ≠ first hd) :
    D.x i ≠ 0 := by
  rw [H.x_eq]
  exact p.x_nonzero hk hi

theorem derivative (hk : ∀ a, F.W a = 0 ↔ π a = 0) {m : ℕ}
    (hm : Odd m) (hP : m • π F.e = 0) (hu : m • π u = 0) (i : Col d) :
    2*D.y i + F.r*D.x i + F.a ≠ 0 := by
  rw [H.x_eq, H.y_eq]
  exact p.derivative hk hm hP hu i

end Realizes
end Payload

variable [DecidableEq K]

def asUnit (x : K) : Kˣ := if h : x = 0 then 1 else Units.mk0 x h

theorem asUnit_eq {x : K} (hx : x ≠ 0) : (asUnit x : K) = x := by
  rw [asUnit, dif_neg hx]
  rfl

/-- The list of selected rows is retained once. Pair normalization is
performed only after the choice of all offsets. -/
def assemble (W : A → K) (T : Col d → A) (a : Trials K d) (hd : 0 < d) : Payload K d :=
  let ks := offsets a hd
  let chosen := Table.ofFn (fun i => cells a i (ks.read i))
  let t := Table.ofFn (fun i => T i + (ks.read i).val • T (first hd))
  let x := Table.ofFn (fun i => asUnit (chosen.read i).w)
  let y := Table.ofFn (fun i => Table.ofFn (fun j => asUnit (W (t.read i + t.read j))))
  ⟨ks, chosen, x, y⟩

def build (W : A → K) (e : A) (a : K) (B : ℕ) (hd : 0 < d) (u : A) : Payload K d :=
  let T := columns B d e u
  assemble W T (trials W e a T (first hd)) hd

theorem build_h (W : A → K) (e : A) (a : K) (B : ℕ) (hd : 0 < d) (u : A) :
    (build W e a B hd u).h = rowShift (trials W e a (columns B d e u) (first hd)) hd := rfl

theorem build_entry (F : Frame A K) (B : ℕ) (hd : 0 < d) (u : A) (i : Col d) :
    let D := build F.W F.e F.a B hd u
    let t := shifted B hd F.e u D.h
    D.entries.read i = ⟨F.W (t i), F.x (t i), F.y (t i)⟩ := by
  simp only [build, assemble, Table.read_ofFn, trials_read, entry_eq]
  rfl

theorem build_single (F : Frame A K) (B : ℕ) (hd : 0 < d) (u : A) (i : Col d) :
    let D := build F.W F.e F.a B hd u
    D.single.read i = asUnit (F.W (shifted B hd F.e u D.h i)) := by
  let D := build F.W F.e F.a B hd u
  have he : D.single.read i = asUnit (D.entries.read i).w := Table.read_ofFn _ _
  exact he.trans (congrArg (fun c => asUnit c.w) (build_entry F B hd u i))

theorem build_pair (F : Frame A K) (B : ℕ) (hd : 0 < d) (u : A) (i j : Col d) :
    let D := build F.W F.e F.a B hd u
    let t := shifted B hd F.e u D.h
    (D.pairs.read i).read j = asUnit (F.W (t i + t j)) := by
  simp only [build, assemble, Table.read_ofFn]
  rfl

attribute [local instance] Pullback.colOrder

theorem build_correct (F : Frame A K) (π : A →+ G) (hk : ∀ v, F.W v = 0 ↔ π v = 0)
    (hd : 0 < d) (w : Word B d) (hp : 12*d+6 < addOrderOf (π F.e)) (u : A) :
    ∃ p : Plan F π u hd w, (build F.W F.e F.a B hd u).Realizes p := by
  let D := build F.W F.e F.a B hd u
  let t := shifted B hd F.e u D.h
  have ht : D.h (first hd) = 0 ∧ Separated univ (π ∘ t) := by
    exact rowShift_ok F π hk hd (columns B d F.e u)
      (by rw [columns_first]; exact hp) (trials_ok _ _ _)
  have hs (i : Col d) : (D.single.read i : K) = F.W (t i) := by
    rw [show D.single.read i = asUnit (F.W (t i)) from build_single F B hd u i]
    exact asUnit_eq (mt (hk _).mp (ht.2.1 i (mem_univ _)))
  have ha (i j : Col d) (hij : i ≠ j) : ((D.pairs.read i).read j : K) = F.W (t i + t j) := by
    rw [show (D.pairs.read i).read j = asUnit (F.W (t i + t j)) from build_pair F B hd u i j]
    apply asUnit_eq
    rw [ne_eq, hk, map_add, ← eq_neg_iff_add_eq_zero]
    exact (ht.2.2 i (mem_univ _) j (mem_univ _) hij).2
  let b : Bases F.W t := ⟨D.single.read, fun i => (D.pairs.read i).read, hs,
    fun i j hij => ha i j (@ne_of_lt _ (Pullback.colOrder d).toPreorder _ _ hij)⟩
  let p : Plan F π u hd w := ⟨D.h, ht.1, D.h_bound, ht.2, b, D.v B hd,
    forms_ok w hd ht.1 D.h_bound⟩
  refine ⟨p, rfl, ?_, ?_, ?_, rfl, rfl⟩
  · exact fun i => congrArg Entry.w (build_entry F B hd u i)
  · exact fun i => congrArg Entry.x (build_entry F B hd u i)
  · exact fun i => congrArg Entry.y (build_entry F B hd u i)

end ECSolve.Columns
