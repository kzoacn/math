import ECSolve.ExpandPExponent
import ECSolve.ExpandPDense
import ECSolve.ExpandCall

/-!
# Uniform bit program for a complete ordered prefix

The phase solver is used only at the explicit rectangular coordinates
of the digit products.  The bit program computes coefficient rows,
filters the given candidate list, combines scalar replies and performs
the final interpolation over the original field.
-/

namespace ECSolve.Expand.Bits

open ECSolve.TraceCRT.BinaryPT ECIdentity ECIdentity.Digits
open ECSolve.TraceRead (Run)
open ECIdentity.Reassembly (Encoding)

variable {I : Type} {X : I → Tree} {B d K : I → ℕ} {w u : ∀ i, Word (B i) (d i)}
    {v : ∀ i, Pullback.Forms (B i) (d i)}
    {L : I → Type} [∀ i, Field (L i)] [∀ i, Pack (L i)]
    {enc : ∀ i, Encoding (L i)} {run : Scalar.Solver}

theorem sum_field {n : I → ℕ} {f : ∀ i, Fin (n i) → L i}
    (e : PField X L) (hn : P X n) (hs : Small X n) (hf : PF X f) :
    P X (fun i => ∑ j, f i j) :=
  (e.sum (hn.ofFn hs hf)).congr fun _ => List.sum_ofFn

theorem mode_sum {k : I → ℕ} {f : ∀ i, Joint.Mode (k i) → L i}
    (e : PField X L) (hk : P X k) (hs : Small X k) (hm : Small X (fun i => 4^k i))
    (hf : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {s : ∀ j, Joint.Mode (k (σ j))}, PF Y s → P Y (fun j => f (σ j) (s j))) :
    P X (fun i => ∑ s, f i s) := by
  refine (sum_field (f := fun i a => f i (finFunctionFinEquiv.symm a)) e
    ((P.const X 4).npow hk hs) hm ?_).congr fun i => finFunctionFinEquiv.symm.sum_comp (f i)
  intro J Y σ s j hj
  exact hf s (s := fun t => finFunctionFinEquiv.symm (j t))
    (Columns.Bits.digits (P.const Y 4) (hs.pull s) hj.finVal (fun t => (j t).isLt))

theorem sum_replies (a : Input X K w u v) (e : Scalar.PEncoding X enc)
    (sd : Small X (fun i => (d i+1)^(d i+1))) (hr : Scalar.PolynomialSolver run)
    {b : ∀ i, EdgeSlot (d i) → L i} (hb : PF X b) :
    P X (fun i => ∑ r : Request (w i),
      explicitReply run (enc i) (v i) (K i) (u i) (b i) r) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_sigma]
  apply sum_field e.field a.pd a.sd
  intro J Y σ s l hl
  have handle := (a.pull s).schedule
  apply sum_field (e.pull s).field handle.length handle.length_small
  intro T Z τ t j hj
  have st := s.trans t
  have a' := a.pull st
  have e' := e.pull st
  let k := fun i => Edge.quotientCount (w (σ (τ i))) (j i).val
  have hk : P Z k := ((P.const Z 1).nadd
    (Columns.Bits.piece a'.pd a'.sd a'.word hj.finVal).snd).congr
      fun _ => (Edge.quotientCount_eq _ _).symm
  have he (i) : k i ≤ d (σ (τ i)) := (Edge.counts (w := w (σ (τ i))) (j i).isLt).2.1
  have hs : Small Z k := a'.sd.mono he
  have h₄ : Small Z (fun i => 4^(d (σ (τ i))+1)) :=
    Scalar.PowerSmall.const (sd.pull st) 4
  have hm : Small Z (fun i => 4^k i) :=
    h₄.mono fun i => Nat.pow_le_pow_right (by decide) ((he i).trans (Nat.le_succ _))
  apply mode_sum e'.field hk hs hm
  intro U V γ g m hmode
  have side := st.trans g
  let req : ∀ i, Request (w (σ (τ (γ i)))) := fun i => (l (τ (γ i)), ⟨j (γ i),m i⟩)
  have row : Entry V (K ∘ (fun i => σ (τ (γ i)))) (fun i => w (σ (τ (γ i))))
      (fun i => u (σ (τ (γ i)))) (fun i => v (σ (τ (γ i)))) req :=
    ⟨a.pull side, hl.pull (t.trans g), hj.pull g, hmode⟩
  exact row.reply (e.pull side) (sd.pull side) hr (hb.pull side)

variable {init : ∀ i, EdgeSlot (d i) → Run (List (L i))}

omit [∀ i, Field (L i)] in
theorem rows (hd : P X d) (hs : Small X d) (hi : PF X (fun i j => (init i j).val)) :
    P X (fun i => (Dense.tabulate (init i) (slots (d i)).list).val) := by
  simp only [Dense.tabulate_val]
  apply (slots_program hd hs).map
  exact fun {_ _ _} s {_} _ hx => hi s hx

theorem vector (e : PField X L) (hi : PF X (fun i j => (init i j).val))
    {x : ∀ i, L i} (hx : P X x) :
    PF X (fun i => scalar (Dense.input (init i)) (x i)) := by
  intro J Y σ s j hj
  exact (horner_program (e.pull s) (hx.pull s) (hi s hj)).congr fun i => Dense.horner_val _ _

theorem node_program (a : Input X K w u v) (e : Scalar.PEncoding X enc)
    (sd : Small X (fun i => (d i+1)^(d i+1))) (hi : PF X (fun i j => (init i j).val))
    (hr : Scalar.PolynomialSolver run) :
    PF X (fun i x => (Dense.replies (Dense.tabulate (init i) (slots (d i)).list).val
      (queryOrder (w i)).list (queryOracle run (enc i) (v i) (K i) (u i)) x).val) := by
  intro J Y σ s x hx
  have e' := e.pull s
  refine (sum_replies (b := fun i => scalar (Dense.input (init (σ i))) (x i))
    (a.pull s) e' (sd.pull s) hr
    (vector (init := fun j => init (σ j)) e'.field (hi.pull s) hx)).congr ?_
  intro i
  simp only [Dense.tabulate_val, Dense.replies_val, queryOracle_eq, Dense.input]
  rfl

variable [∀ i, DecidableEq (L i)]

theorem prefixProgram (a : Input X K w u v) (e : Scalar.PEncoding X enc)
    (sd : Small X (fun i => (d i+1)^(d i+1))) {pool : ∀ i, List (L i)} (hp : P X pool)
    (hi : PF X (fun i j => (init i j).val)) (hr : Scalar.PolynomialSolver run) :
    P X (fun i => (Expand.prefixProgram (w i) (K i) (pool i) (init i)
      (queryOracle run (enc i) (v i) (K i) (u i))).val) := by
  have hx := selection e.field a.count (rows (init := init) a.pd a.sd hi) hp
  exact lagrange_program
    (f := fun i => Dense.replies (Dense.tabulate (init i) (slots (d i)).list).val
      (queryOrder (w i)).list (queryOracle run (enc i) (v i) (K i) (u i)))
    e.field hx a.pK.succ (node_program (init := init) a e sd hi hr)

end ECSolve.Expand.Bits
