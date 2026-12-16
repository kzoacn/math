import ECSolve.PaperGramLinearRecover
import Mathlib.Data.List.MinMax

/-! The one-child quadratic recursion in Appendix A.4. A program supplies
the linear tables and terminal approximations on demand along a path. -/
namespace ECSolve.Gaussian.Gram
open BinaryEC.Duplication
open scoped ComplexConjugate
variable {d : ℕ}

def words : (d : ℕ) → List (Bits d)
  | 0 => [0]
  | d+1 => (words d).flatMap fun x => [Fin.cons 0 x,Fin.cons 1 x]

theorem words_length (d : ℕ) : (words d).length = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [words,List.length_flatMap,ih,pow_succ]

theorem words_mem (x : Bits d) : x ∈ words d := by
  induction d with
  | zero => exact List.mem_singleton.mpr (Subsingleton.elim _ _)
  | succ d ih =>
    rw [words,List.mem_flatMap]
    refine ⟨Fin.tail x,ih _,?_⟩
    have he := Fin.cons_self_tail x
    have h : x 0 = 0 ∨ x 0 = 1 := by omega
    rcases h with h|h <;> rw [h] at he <;> simp [he]

def best (f : Bits d → ℚ) : Bits d × ℚ :=
  (((words d).map fun i => (i,f i)).argmax Prod.snd).getD (0,0)

theorem best_spec (f : Bits d → ℚ) :
    (best f).2 = f (best f).1 ∧ ∀ j, f j ≤ f (best f).1 := by
  let L := (words d).map fun i => (i,f i)
  have hm (i : Bits d) : (i,f i) ∈ L := List.mem_map.mpr ⟨i,words_mem _,rfl⟩
  have h : best f ∈ L.argmax Prod.snd := by
    unfold best
    change (L.argmax Prod.snd).getD _ ∈ _
    cases he : L.argmax Prod.snd with
    | none =>
      have h0 := hm 0
      rw [List.argmax_eq_none.mp he] at h0
      contradiction
    | some p => rfl
  obtain ⟨j,_,e⟩ := List.mem_map.mp (List.argmax_mem h)
  have he : (best f).2 = f (best f).1 := by rw [← e]
  exact ⟨he,fun i => (List.le_of_mem_argmax (hm i) h).trans_eq he⟩

def quotient (z v : ℚ × ℚ) : ℚ × ℚ :=
  let n := v.1*v.1 + v.2*v.2
  ((z.1*v.1 - z.2*v.2)/n, (z.2*v.1 + z.1*v.2)/n)

theorem quotient_eq (z v : ℚ × ℚ) :
    toC (quotient z v) = toC z / conj (toC v) := by
  apply Complex.ext <;>
    simp [quotient,toC,Complex.div_re,Complex.div_im,Complex.normSq_apply]
    <;> ring

def roundPair (m : ℕ) (z : ℚ × ℚ) :=
  (Eval.quant (m+3) z.1,Eval.quant (m+3) z.2)

theorem round_error (m : ℕ) (z : ℚ × ℚ) :
    ‖toC (roundPair m z) - toC z‖ ≤ 1/(2:ℝ)^(m+2) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (Eval.quant_bound (m+3) z.1) (Eval.quant_bound (m+3) z.2)).trans_eq ?_)
  rw [pow_succ (2:ℝ) (m+2)]
  field_simp
  ring

def columnSum (f : Bits d → ℚ × ℚ) := ∑ j, f j

theorem columnSum_eq (f : Bits d → ℚ × ℚ) :
    toC (columnSum f) = ∑ j, toC (f j) := by
  apply Complex.ext <;> simp [columnSum,toC,Prod.fst_sum,Prod.snd_sum,Complex.re_sum,Complex.im_sum]

def cutoff (m d : ℕ) : ℚ := 4 * (1/2^(m+d+4))^2

theorem cutoff_eq (x : ℚ) (m d : ℕ) :
    (x:ℝ) ≤ 4*tolerance m d^2 ↔ x ≤ cutoff m d := by
  rw [← Rat.cast_le (K := ℝ) (p := x) (q := cutoff m d)]
  simp [cutoff,tolerance]

/-- A linear query is specified by the path in reverse order, precision,
two child indices and parity character. -/
structure Program (d : ℕ) where
  leaf : List (Bits d) → ℕ → ℚ × ℚ
  scaleBits : List (Bits d) → ℕ
  query : List (Bits d) → ℕ → Bits d → Bits d → Bits d → Query (d+d)

namespace Program
variable (P : Program d)

/-- Sum both channels together so that each parity table is evaluated once. -/
def batch (z : Bits d → Query (d+d)) (t V : ℕ) : ℚ × ℚ :=
  let s := columnSum (fun ρ => (z ρ).answer t V)
  (s.1 / 2^d,s.2 / 2^d)

theorem batch_eq (z : Bits d → Query (d+d)) (t V : ℕ) :
    batch z t V = gramAnswer z t V := by
  simp [batch,columnSum,gramAnswer,Prod.fst_sum,Prod.snd_sum]

def entry (path : List (Bits d)) (m : ℕ) (i j : Bits d) :=
  batch (P.query path m i j) (2*m+2*d+10) (P.scaleBits path)

def choose (path : List (Bits d)) (m : ℕ) :=
  best fun i => (P.entry path m i i).1

def run : ℕ → List (Bits d) → ℕ → ℚ × ℚ
  | 0,path,m => P.leaf path m
  | n+1,path,m =>
    let s := P.choose path m
    if s.2 ≤ cutoff m d then (0,0) else
      let v := run n (s.1 :: path) (m+d+6)
      let z := columnSum (fun j => P.entry path m j s.1)
      roundPair m (quotient z v)
end Program

structure Instance (d : ℕ) where
  τ : Period d
  C : Fin d → Vec d
  a : Vec d
  b : Vec d
  c : ℝ

namespace Instance
variable (X : Instance d)

noncomputable def value := series X.τ X.a (parent X.C X.b X.c)

noncomputable def next (i : Bits d) : Instance d :=
  ⟨scale 4 X.τ,fun j k => 4 * X.C j k,half (X.a-bits i),childLinear X.C X.b i,
    parent X.C X.b X.c (bits i)⟩

theorem value_next (i : Bits d) :
    (X.next i).value = child X.τ X.C X.a X.b X.c i := by
  simp only [value,next,child]
  apply congrArg (series _ _)
  funext x
  simp only [parent,quadratic,bil,Finset.mul_sum,mul_assoc]
end Instance

namespace Program
variable (P : Program d)

def Certified : ℕ → List (Bits d) → ℕ → Instance d → Prop
  | 0,path,m,X => ‖toC (P.leaf path m) - X.value‖ ≤ 1/(2:ℝ)^m
  | n+1,path,m,X =>
    let s := P.choose path m
    ‖amplitude (scale 2 X.τ)‖ ≤ 2^(P.scaleBits path) ∧
    (∀ j, queriesOK X.τ X.C X.a X.b X.c j j (P.query path m j j)
      (2*m+2*d+10) (P.scaleBits path)) ∧
    (cutoff m d < s.2 →
      (∀ j, queriesOK X.τ X.C X.a X.b X.c j s.1 (P.query path m j s.1)
        (2*m+2*d+10) (P.scaleBits path)) ∧
      Certified n (s.1 :: path) (m+d+6) (X.next s.1))

theorem small {path : List (Bits d)} {m : ℕ} (X : Instance d)
    (ht : PositiveImag X.τ) (h : ∀ i j, X.C i j = X.C j i)
    (ha : ‖amplitude (scale 2 X.τ)‖ ≤ 2^(P.scaleBits path))
    (hd : ∀ j, queriesOK X.τ X.C X.a X.b X.c j j (P.query path m j j)
      (2*m+2*d+10) (P.scaleBits path))
    (hs : (P.choose path m).2 ≤ cutoff m d) :
    ‖toC (0,0) - X.value‖ ≤ 1/(2:ℝ)^m := by
  have hm := best_spec fun i => (P.entry path m i i).1
  have hx (i : Bits d) : ‖child X.τ X.C X.a X.b X.c i‖ ≤ 3*tolerance m d := by
    have he := (Complex.abs_re_le_norm _).trans
      (child_error ht h X.a X.b X.c i i ha (hd i))
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.sub_re,Complex.ofReal_re,
      ← tolerance_sq] at he
    have hu := (cutoff_eq _ m d).mpr ((hm.2 i).trans (hm.1.ge.trans hs))
    rw [entry,batch_eq] at hu
    change |((gramAnswer (P.query path m i i) _ _).1:ℝ) - _| ≤ _ at he
    have ht' : 0 < tolerance m d := by unfold tolerance; positivity
    nlinarith [(abs_le.mp he).1]
  have hz : toC (0,0) = 0 := by simp [toC]; rfl
  rw [hz,zero_sub,norm_neg,Instance.value,split_quadratic ht h]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hx i).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Bits,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,tolerance,pow_add]
  field_simp
  norm_num

theorem accurate (n : ℕ) (path : List (Bits d)) (m : ℕ) (X : Instance d)
    (ht : PositiveImag X.τ) (h : ∀ i j, X.C i j = X.C j i)
    (hc : P.Certified n path m X) :
    ‖toC (P.run n path m) - X.value‖ ≤ 1/(2:ℝ)^m := by
  induction n generalizing path m X with
  | zero => exact hc
  | succ n ih =>
    rw [run]
    rw [Certified] at hc
    obtain ⟨ha,hd,hmore⟩ := hc
    dsimp only
    split
    next hs => exact P.small X ht h ha hd hs
    next hs =>
      let s := P.choose path m
      let v := P.run n (s.1 :: path) (m+d+6)
      obtain ⟨hcol,hr⟩ := hmore (lt_of_not_ge hs)
      have ht' : PositiveImag (X.next s.1).τ := by
        simpa [Instance.next] using ht.scaled (by norm_num : (0:ℝ) < 4)
      have hv := ih _ _ (X.next s.1) ht' (fun i j => congrArg (4 * ·) (h i j)) hr
      rw [Instance.value_next] at hv
      have hm := best_spec fun i => (P.entry path m i i).1
      have hmax : ∀ j, (P.entry path m j j).1 ≤ (P.entry path m s.1 s.1).1 := hm.2
      simp only [entry,batch_eq] at hmax
      have he := recover ht h X.a X.b X.c m (P.scaleBits path) ha
        (fun j => P.query path m j j) (fun j => P.query path m j s.1) s.1 hd hcol hmax
        (toC v) hv
      have hn : ¬ ((P.entry path m s.1 s.1).1:ℝ) ≤ 4*tolerance m d^2 := by
        rw [cutoff_eq,← show s.2 = (P.entry path m s.1 s.1).1 from hm.1]
        exact hs
      rw [entry,batch_eq] at hn
      dsimp only at he
      split at he
      · exact (hn (by assumption)).elim
      refine (norm_sub_le_norm_sub_add_norm_sub _
        (toC (quotient (columnSum fun j => P.entry path m j s.1) v)) _).trans ?_
      refine (add_le_add (round_error m _) ?_).trans
        (show 1/(2:ℝ)^(m+2) + 1/2^(m+2) ≤ 1/2^m by rw [pow_add]; field_simp; norm_num)
      rw [quotient_eq,columnSum_eq]
      simp only [entry,batch_eq]
      exact he

end Program

namespace Program
variable (P : Program d)

/-- Number of individual linear table evaluations in a diagonal or column. -/
def blockCalls (d : ℕ) := (words d).length * Fintype.card (Bits d)

theorem blockCalls_eq (d : ℕ) : blockCalls d = 2^(d+d) := by
  simp [blockCalls,words_length,Bits,pow_add]

/-- Count only the linear solver calls along the visited path. -/
def calls : ℕ → List (Bits d) → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,path,m =>
    let s := P.choose path m
    blockCalls d + if s.2 ≤ cutoff m d then 0 else
      blockCalls d + calls n (s.1 :: path) (m+d+6)

theorem calls_le (n : ℕ) (path : List (Bits d)) (m : ℕ) :
    P.calls n path m ≤ n * (2 * 2^(d+d)) := by
  induction n generalizing path m with
  | zero => simp [calls]
  | succ n ih =>
    rw [calls, Nat.succ_mul]
    dsimp only
    split
    · rw [blockCalls_eq]
      omega
    · rw [blockCalls_eq]
      have := ih ((P.choose path m).1 :: path) (m+d+6)
      omega

private def trial (a : ℚ) : Program 1 where
  leaf _ _ := (2,0)
  scaleBits _ := 0
  query _ _ _ _ _ :=
    { n := 1
      input := { start := fun _ => ⟨1,1,0⟩
                 left := fun _ _ _ => 0
                 right := fun _ _ _ => 0
                 weight := fun _ _ _ => 1 }
      J := 0
      row := 0
      u := 0
      factor := (a,0) }

#guard (trial 0).run 2 [] 5 == (0,0)
#guard (trial 0).calls 2 [] 5 == 4
#guard (trial 1).run 1 [] 5 == (1,0)
#guard (trial 1).calls 1 [] 5 == 8
#guard (trial 1).run 2 [] 5 == (2,0)
#guard (trial 1).calls 2 [] 5 == 16

end Program
end ECSolve.Gaussian.Gram
