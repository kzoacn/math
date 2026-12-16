import ECSolve.IntegralPack
import ECSolve.IntegralAxis

/-!
# Dense binary codes for the distinguished axis and its paired grid

Vectors and matrix rows use the distinguished coordinate first. The
double grid uses the same order, with adjacent boolean coordinates.
-/

namespace ECSolve.Integral

open BinaryEC.Poisson BinaryEC.ThetaBox ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT

variable {d H : ℕ} {A : Type} [Pack A]

instance (priority := low) : Pack (Axis (Fin d) → A) :=
  ⟨fun v => encode (fun i => v (headEquiv d i))⟩

instance (priority := low) [FaithfulPack A] : FaithfulPack (Axis (Fin d) → A) where
  inj := by
    intro v w h
    have he : (fun i => v (headEquiv d i)) = (fun i => w (headEquiv d i)) := encode_injective h
    funext a
    obtain ⟨i,rfl⟩ := (headEquiv d).surjective a
    exact congrFun he i

instance : Pack (Matrix (Axis (Fin d)) (Axis (Fin d)) A) :=
  ⟨fun M => encode (fun i j => M i j)⟩

instance [FaithfulPack A] : FaithfulPack (Matrix (Axis (Fin d)) (Axis (Fin d)) A) where
  inj := by
    intro M N h
    have he : (fun i => M (headEquiv d i)) = (fun i => N (headEquiv d i)) := encode_injective h
    apply Matrix.ext
    intro a b
    obtain ⟨i,rfl⟩ := (headEquiv d).surjective a
    exact congrFun (congrFun he i) b

instance (priority := low) : Pack (Axis (Fin d) × Bool → A) :=
  ⟨fun v => encode (fun i => v ((Program.axisIndex d).symm i))⟩

instance (priority := low) [FaithfulPack A] : FaithfulPack (Axis (Fin d) × Bool → A) where
  inj := by
    intro v w h
    have he : (fun i => v ((Program.axisIndex d).symm i)) =
        (fun i => w ((Program.axisIndex d).symm i)) := encode_injective h
    funext a
    obtain ⟨i,rfl⟩ := (Program.axisIndex d).symm.surjective a
    exact congrFun he i

theorem axis_width (v : Axis (Fin d) → A) (h : ∀ i, (encode (v i)).width ≤ H) :
    (encode v).width ≤ vectorWidth (d+1) H :=
  fin_width (fun i => v (headEquiv d i)) (fun _ => h _)

theorem axis_matrix_width (M : Matrix (Axis (Fin d)) (Axis (Fin d)) A)
    (h : ∀ i j, (encode (M i j)).width ≤ H) :
    (encode M).width ≤ matrixWidth (d+1) (d+1) H :=
  axis_width (fun i j => M i j) fun i => axis_width _ (h i)

theorem axis_entry_width (v : Axis (Fin d) → A) (i : Axis (Fin d)) :
    (encode (v i)).width ≤ (encode v).width := by
  obtain ⟨j,rfl⟩ := (headEquiv d).surjective i
  exact fin_entry_width (fun k => v (headEquiv d k)) j

theorem axis_matrix_entry_width (M : Matrix (Axis (Fin d)) (Axis (Fin d)) A)
    (i j : Axis (Fin d)) : (encode (M i j)).width ≤ (encode M).width :=
  (axis_entry_width (M i) j).trans (axis_entry_width (fun a b => M a b) i)

theorem doubled_width (v : Axis (Fin d) × Bool → A) (h : ∀ i, (encode (v i)).width ≤ H) :
    (encode v).width ≤ vectorWidth ((d+1)*2) H :=
  fin_width (fun i => v ((Program.axisIndex d).symm i)) (fun _ => h _)

namespace Program

variable {I : Type} {X : I → Tree} {d H : I → ℕ} {A : I → Type} [∀ i, Pack (A i)]
    {v : ∀ i, Axis (Fin (d i)) → A i}
    {M : ∀ i, Matrix (Axis (Fin (d i))) (Axis (Fin (d i))) (A i)}
    {z : ∀ i, Axis (Fin (d i)) × Bool → A i}

theorem axis_vec (hd : P X d) (hs : Small X d) (hv : PF X v) : P X v := by
  refine fin_vec (v := fun i j => v i (headEquiv (d i) j)) hd.succ hs.succ ?_
  intro J Y σ he a ha
  exact hv he (head_value ha)

theorem axis_entries (hv : P X v) : PF X v := by
  have ht : P X (fun i j => v i (headEquiv (d i) j)) := hv
  intro J Y σ he a ha
  exact (fin_entry (ht.pull he) (head_index ha)).congr fun t =>
    congrArg (v (σ t)) ((headEquiv _).apply_symm_apply _)

theorem axis_entry (hv : P X v) {a : ∀ i, Axis (Fin (d i))} (ha : P X a) :
    P X (fun i => v i (a i)) :=
  axis_entries hv (BinaryPT.Sub.self X) ha

theorem axis_matrix (hd : P X d) (hs : Small X d)
    (hM : PF₂ X (fun i a b => M i a b)) : P X M := by
  refine axis_vec (v := fun i a b => M i a b) hd hs ?_
  intro J Y σ hσ a ha
  refine axis_vec (hd.pull hσ) (hs.pull hσ) ?_
  intro L Z τ hτ b hb
  exact hM (hσ.trans hτ) (ha.pull hτ) hb

theorem axis_matrix_entries (hM : P X M) : PF₂ X (fun i a b => M i a b) := by
  intro J Y σ hσ a b ha hb
  have hm : P Y (fun j x y => M (σ j) x y) := hM.pull hσ
  exact axis_entry (axis_entry hm ha) hb

theorem axis_matrix_entry (hM : P X M)
    {a b : ∀ i, Axis (Fin (d i))} (ha : P X a) (hb : P X b) :
    P X (fun i => M i (a i) (b i)) :=
  axis_matrix_entries hM (BinaryPT.Sub.self X) ha hb

theorem doubled_vec (hd : P X d) (hs : Small X d) (hz : PF X z) : P X z := by
  refine fin_vec (v := fun i j => z i ((axisIndex (d i)).symm j))
    (hd.succ.nmul (P.const X 2)) (hs.succ.mul (Small.const X 2)) ?_
  intro J Y σ he a ha
  exact hz he (axis_value X d he ha)

theorem doubled_entries (hz : P X z) : PF X z := by
  have ht : P X (fun i j => z i ((axisIndex (d i)).symm j)) := hz
  intro J Y σ he a ha
  exact (fin_entry (ht.pull he) (axis_index X d he ha)).congr fun t =>
    congrArg (z (σ t)) ((axisIndex _).symm_apply_apply _)

theorem doubled_entry (hz : P X z) {a : ∀ i, Axis (Fin (d i)) × Bool} (ha : P X a) :
    P X (fun i => z i (a i)) :=
  doubled_entries hz (BinaryPT.Sub.self X) ha

theorem axis_width_small (hs : Small X d) (hh : Small X H)
    (hv : ∀ i j, (encode (v i j)).width ≤ H i) :
    Small X (fun i => (encode (v i)).width) :=
  (vectorWidth_small hs.succ hh).mono fun i => axis_width _ (hv i)

theorem axis_matrix_width_small (hs : Small X d) (hh : Small X H)
    (hM : ∀ i a b, (encode (M i a b)).width ≤ H i) :
    Small X (fun i => (encode (M i)).width) :=
  (matrixWidth_small hs.succ hs.succ hh).mono fun i => axis_matrix_width _ (hM i)

end Program
end ECSolve.Integral
