import ECSolve.PaperThetaBound

/-! Multiplication of the one-coordinate residue theta series. -/
namespace ECSolve.ShortBox.Theta
open Finset UpperHalfPlane
variable {A m : ℕ}

def slice (z : Label A m) (j : ℕ) :=
  (fiber A j z).filter fun u => index j u = ⟨j,by omega⟩

theorem mem_slice (z : Label A m) (j : ℕ) (u : Pair m) :
    u ∈ slice z j ↔ normSq u = j ∧ residue A u = z := by
  simp only [slice,mem_filter,fiber,mem_ball,index,Fin.ext_iff]
  have hh : 0 ≤ normSq u := sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  by_cases h : residue A u = z <;> simp [h]; omega

def first (u : Pair (m+1)) : Pair 1 := (fun _ => u.1 0, fun _ => u.2 0)
def rest (u : Pair (m+1)) : Pair m := (fun i => u.1 i.succ,fun i => u.2 i.succ)
def glue (x : Pair 1) (y : Pair m) : Pair (m+1) :=
  (Fin.cons (x.1 0) y.1,Fin.cons (x.2 0) y.2)

theorem norm_glue (x : Pair 1) (y : Pair m) :
    normSq (glue x y) = normSq x + normSq y := by
  unfold normSq
  rw [Fin.sum_univ_succ]
  simp [glue]

theorem glue_split (u : Pair (m+1)) : glue (first u) (rest u) = u := by
  apply Prod.ext <;> funext i <;> cases i using Fin.cases <;> rfl

theorem first_glue (x : Pair 1) (y : Pair m) : first (glue x y) = x := by
  apply Prod.ext <;> funext i <;> rw [Subsingleton.elim i 0] <;> rfl

def headLabel (z : Label A (m+1)) : Label A 1 := fun _ => z 0
def tailLabel (z : Label A (m+1)) : Label A m := fun i => z i.succ

theorem convolution (z : Label A (m+1)) (j : ℕ) :
    coeff A z j = ∑ p ∈ antidiagonal j,
      coeff A (headLabel z) p.1 * coeff A (tailLabel z) p.2 := by
  let pieces := (antidiagonal j).sigma (fun p =>
    slice (headLabel z) p.1 ×ˢ slice (tailLabel z) p.2)
  let split := fun u : Pair (m+1) =>
    (⟨((normSq (first u)).toNat,(normSq (rest u)).toNat),(first u, rest u)⟩ :
      Σ _ : ℕ × ℕ, Pair 1 × Pair m)
  have nn {n} (u : Pair n) : 0 ≤ normSq u :=
    sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hc : (slice z j).card = pieces.card := by
    refine card_bij' (fun u _ => split u) (fun a _ => glue a.2.1 a.2.2) ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨hn,hr⟩ := (mem_slice _ _ _).mp hu
      have he := norm_glue (first u) (rest u)
      rw [glue_split] at he
      have h₁ := nn (first u)
      have h₂ := nn (rest u)
      simp only [pieces,split,mem_sigma,mem_antidiagonal,mem_product,mem_slice]
      refine ⟨by omega,⟨by omega,?_⟩,by omega,?_⟩
      · exact funext fun _ => congrFun hr 0
      · exact funext fun i => congrFun hr i.succ
    · rintro ⟨⟨k,l⟩,x,y⟩ ha
      simp only [pieces,mem_sigma,mem_antidiagonal,mem_product,mem_slice] at ha
      obtain ⟨he,⟨hx,h₁⟩,hy,h₂⟩ := ha
      rw [mem_slice,norm_glue,hx,hy,← Int.natCast_add,he]
      refine ⟨rfl,?_⟩
      funext i
      cases i using Fin.cases with
      | zero => exact congrFun h₁ 0
      | succ i => exact congrFun h₂ i
    · exact fun u _ => glue_split u
    · rintro ⟨⟨k,l⟩,x,y⟩ ha
      simp only [pieces,mem_sigma,mem_product,mem_slice] at ha
      have hy : rest (glue x y) = y := rfl
      simp only [split,first_glue,hy,ha.2.1.1,ha.2.2.1,Int.toNat_natCast]
  unfold pieces at hc
  rw [card_sigma] at hc
  simp_rw [card_product] at hc
  change ((slice z j).card:ℚ) = _
  rw [hc,Nat.cast_sum]
  exact sum_congr rfl fun _ _ => Nat.cast_mul _ _

theorem product (h : Realized A 1) (m : ℕ) : Realized A (m+1) := by
  induction m with
  | zero => exact h
  | succ n ih =>
    intro z
    obtain ⟨f,hf⟩ := h (headLabel z)
    obtain ⟨g,hg⟩ := ih (tailLabel z)
    refine ⟨ModularForm.mcast (by push_cast; ring) (f.mul g),fun j => ?_⟩
    rw [ModularForm.coe_mcast,ModularForm.qExpansion_mul one_pos (ECSolve.Theta.period _),
      PowerSeries.coeff_mul,convolution]
    push_cast
    exact sum_congr rfl fun p _ => by rw [hf,hg]

theorem law_from_binary (h : ∀ A, 2 ≤ A → Even A → Realized A 1) (m : ℕ) :
    ShellLaw ℚ (m+1) :=
  rational_shell_law _ fun A ha he => product (h A ha he) m

end ECSolve.ShortBox.Theta
