import ECSolve.IntegralRatList
import Mathlib.Data.Matrix.Basic

/-!
# Binary codes for dense finite vectors and matrices

A vector contains every entry, in order. A matrix contains its rows.
The dimensions may vary with the input. The construction theorems use
only polynomially bounded dimensions and coordinate programs.
-/

namespace ECSolve.Integral

open ECSolve.TraceCRT.BinaryPT

variable {n m H : ℕ} {A : Type} [Pack A]

instance (priority := low) : Pack (Fin n → A) := ⟨fun v => encode (List.ofFn v)⟩

instance (priority := low) [FaithfulPack A] : FaithfulPack (Fin n → A) where
  inj := by
    intro v w h
    have he : List.ofFn v = List.ofFn w := encode_injective h
    exact List.ofFn_injective he

instance : Pack (Matrix (Fin n) (Fin m) A) :=
  ⟨fun M => encode (fun i j => M i j)⟩

instance [FaithfulPack A] : FaithfulPack (Matrix (Fin n) (Fin m) A) where
  inj := by
    intro M N h
    have ht : List.ofFn (fun i => M i) = List.ofFn (fun i => N i) := encode_injective h
    have he : (fun i j => M i j) = (fun i j => N i j) := List.ofFn_injective ht
    exact Matrix.ext fun i j => congrFun (congrFun he i) j

def vectorWidth (n H : ℕ) := n*(H+1)+1

def matrixWidth (n m H : ℕ) := vectorWidth n (vectorWidth m H)

theorem fin_width (v : Fin n → A) (h : ∀ i, (encode (v i)).width ≤ H) :
    (encode v).width ≤ vectorWidth n H := by
  have he := width_encode_list_le (List.ofFn v) (w := H) (by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact h i)
  rw [List.length_ofFn] at he
  exact he

theorem fin_matrix_width (M : Matrix (Fin n) (Fin m) A)
    (h : ∀ i j, (encode (M i j)).width ≤ H) :
    (encode M).width ≤ matrixWidth n m H :=
  fin_width (fun i j => M i j) fun i => fin_width _ (h i)

theorem fin_entry_width (v : Fin n → A) (i : Fin n) :
    (encode (v i)).width ≤ (encode v).width :=
  width_encode_of_mem (xs := List.ofFn v) (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem fin_matrix_entry_width (M : Matrix (Fin n) (Fin m) A) (i : Fin n) (j : Fin m) :
    (encode (M i j)).width ≤ (encode M).width :=
  (fin_entry_width (M i) j).trans (fin_entry_width (fun i j => M i j) i)

namespace Program

variable {I : Type} {X : I → Tree} {n m H : I → ℕ} {A : I → Type} [∀ i, Pack (A i)]
    {v : ∀ i, Fin (n i) → A i} {M : ∀ i, Matrix (Fin (n i)) (Fin (m i)) (A i)}

theorem vectorWidth_small (hn : Small X n) (hh : Small X H) :
    Small X (fun i => vectorWidth (n i) (H i)) :=
  (hn.mul hh.succ).succ

theorem matrixWidth_small (hn : Small X n) (hm : Small X m) (hh : Small X H) :
    Small X (fun i => matrixWidth (n i) (m i) (H i)) :=
  vectorWidth_small hn (vectorWidth_small hm hh)

theorem fin_vec (hn : P X n) (hs : Small X n) (hv : PF X v) : P X v :=
  hn.ofFn hs hv

theorem fin_entries (hv : P X v) : PF X v :=
  P.ofFn_entries (f := v) hv

theorem fin_length (hv : P X v) : P X n ∧ Small X n := by
  have ht : P X (fun i => List.ofFn (v i)) := hv
  exact ⟨ht.length.congr fun _ => List.length_ofFn,
    ht.length_small.congr fun _ => List.length_ofFn⟩

theorem fin_entry (hv : P X v) {j : ∀ i, Fin (n i)} (hj : P X j) :
    P X (fun i => v i (j i)) :=
  fin_entries hv (ECSolve.TraceCRT.BinaryPT.Sub.self X) hj

theorem fin_matrix (hn : P X n) (hs : Small X n) (hm : P X m) (ht : Small X m)
    (hM : PF₂ X (fun i a b => M i a b)) : P X M := by
  refine fin_vec (v := fun i a b => M i a b) hn hs ?_
  intro J Y σ hσ a ha
  refine fin_vec (hm.pull hσ) (ht.pull hσ) ?_
  intro L Z τ hτ b hb
  exact hM (hσ.trans hτ) (ha.pull hτ) hb

theorem fin_matrix_entries (hM : P X M) : PF₂ X (fun i a b => M i a b) := by
  intro J Y σ hσ a b ha hb
  have hm : P Y (fun j x y => M (σ j) x y) := hM.pull hσ
  exact fin_entry (fin_entry hm ha) hb

theorem fin_matrix_entry (hM : P X M) {a : ∀ i, Fin (n i)} {b : ∀ i, Fin (m i)}
    (ha : P X a) (hb : P X b) : P X (fun i => M i (a i) (b i)) :=
  fin_matrix_entries hM (ECSolve.TraceCRT.BinaryPT.Sub.self X) ha hb

theorem fin_width_small (hs : Small X n) (hh : Small X H)
    (hv : ∀ i j, (encode (v i j)).width ≤ H i) :
    Small X (fun i => (encode (v i)).width) :=
  (vectorWidth_small hs hh).mono fun i => fin_width _ (hv i)

theorem fin_matrix_width_small (hs : Small X n) (ht : Small X m) (hh : Small X H)
    (hM : ∀ i a b, (encode (M i a b)).width ≤ H i) :
    Small X (fun i => (encode (M i)).width) :=
  (matrixWidth_small hs ht hh).mono fun i => fin_matrix_width _ (hM i)

end Program
end ECSolve.Integral
