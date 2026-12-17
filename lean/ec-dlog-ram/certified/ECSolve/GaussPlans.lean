import ECSolve.GaussSizes
import ECSolve.IntegralPlan

/-!
# Uniform enumeration of the variable-length plans

The digit zero denotes the coarse term. The other digits encode the
level and two signs. Each axis uses the same radix, and a test discards
digits beyond that axis's depth before the plan contributes to the sum.
-/

namespace ECSolve.Gauss.Program
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT
open ECSolve.Integral (erasePlan eraseTag)
open ECSolve.Integral.Program (axis_entry axis_vec plan_make coordinates coordinates_program
  head_index)
open BinaryEC.Smoothing (Plan Tag depth)
open BinaryEC.ThetaBox (headEquiv)

def tagNumber {k : ℕ} : Tag k → ℕ
  | none => 0
  | some (a,i,j) => 4*a.val + 2*i.toNat + j.toNat + 1

def parse (k n : ℕ) : Tag k :=
  if h : 0 < n ∧ (n-1)/4 < k then
    some (⟨(n-1)/4,h.2⟩,decide ((n-1)%4 ≥ 2),decide ((n-1)%2 = 1))
  else none

theorem tagNumber_le {k : ℕ} (t : Tag k) : tagNumber t ≤ 4*k := by
  rcases t with _|⟨a,i,j⟩
  · exact Nat.zero_le _
  · have := Bool.toNat_le i
    have := Bool.toNat_le j
    rw [tagNumber]
    omega

theorem parse_tag {k : ℕ} (t : Tag k) : parse k (tagNumber t) = t := by
  rcases t with _|⟨a,i,j⟩
  · simp [parse,tagNumber]
  · have h : 0 < tagNumber (some (a,i,j)) ∧ (tagNumber (some (a,i,j))-1)/4 < k := by
      have := Bool.toNat_le i
      have := Bool.toNat_le j
      rw [tagNumber]
      omega
    rw [parse,dif_pos h]
    cases i <;> cases j <;> simp [tagNumber,Fin.ext_iff] <;> omega

theorem tag_parse {k n : ℕ} (hn : n ≤ 4*k) : tagNumber (parse k n) = n := by
  unfold parse
  split
  · rw [tagNumber]
    dsimp only
    by_cases h : (n-1)%4 ≥ 2 <;> by_cases h' : (n-1)%2 = 1 <;>
      simp only [h,h',decide_true,decide_false,Bool.toNat_true,Bool.toNat_false] <;> omega
  · change 0=n
    omega

section Index
variable {d b : ℕ} {K : Ax d → ℕ}

def digits (hK : ∀ i, K i ≤ b) (c : Plan K) (i : Ax d) : Fin (4*b+1) :=
  ⟨tagNumber (c i),Nat.lt_succ_of_le
    ((tagNumber_le _).trans (Nat.mul_le_mul_left _ (hK i)))⟩

def plansAt (K : Ax d → ℕ) (x : Ax d → Fin (4*b+1)) : Plan K :=
  fun i => parse (K i) (x i).val

def selectedPlan (K : Ax d → ℕ) (f : Plan K → GaussianInt)
    (x : Ax d → Fin (4*b+1)) : GaussianInt :=
  if ∀ i, (x i).val ≤ 4*K i then f (plansAt K x) else 0

theorem plan_sum (hK : ∀ i, K i ≤ b) (f : Plan K → GaussianInt) :
    (∑ j : Fin ((4*b+1)^(d+1)), selectedPlan K f (coordinates (headEquiv d).symm (4*b) j))
      = ∑ c, f c := by
  rw [Equiv.sum_comp (coordinates (headEquiv d).symm (4*b)) (selectedPlan K f)]
  have hi : Function.LeftInverse (plansAt K) (digits hK) :=
    fun c => funext fun _ => parse_tag _
  symm
  refine Fintype.sum_of_injective (digits hK) hi.injective _ _ ?_ ?_
  · intro x hx
    refine if_neg ?_
    intro hg
    exact hx ⟨plansAt K x,funext fun i => Fin.ext (tag_parse (hg i))⟩
  · intro c
    rw [selectedPlan,if_pos (show ∀ i, (digits hK c i).val ≤ 4*K i from fun i => tagNumber_le (c i)),hi c]

end Index

variable {I : Type} {X : I → Tree} {d n k b : I → ℕ}
  {K : ∀ i, Ax (d i) → ℕ} {J : ∀ i, Job (d i)}

theorem parse_program (hk : P X k) (hn : P X n) :
    P X (fun i => eraseTag (parse (k i) (n i))) := by
  have hu := hn.nsub (P.const X 1)
  have hv := hu.ndiv (P.const X 4)
  have hp : P X (fun i => decide (0 < n i ∧ (n i-1)/4 < k i)) := by
    exact (((P.const X 0).nlt hn).band (hv.nlt hk)).congr fun _ => by simp
  have hz := (P.const X 2).nle (hu.nmod (P.const X 4))
  have hw := (hu.nmod (P.const X 2)).eq (P.const X 1)
  apply (hp.ite (hv.pair (hz.pair hw)).some (P.const X (none:Option (ℕ × Bool × Bool)))).congr
  intro i
  rw [parse]
  split <;> rfl

theorem plans_at_program (hd : P X d) (hs : Small X d) (hK : P X K)
    {x : ∀ i, Ax (d i) → Fin (4*b i+1)} (hx : PF X x) :
    P X (fun i => plansAt (K i) (x i)) := by
  refine plan_make (axis_vec hd hs ?_)
  intro L Y σ he a ha
  exact parse_program (axis_entry (hK.pull he) ha) (hx he ha).finVal

theorem valid_plan_program (hd : P X d) (hs : Small X d) (hK : P X K)
    {x : ∀ i, Ax (d i) → Fin (4*b i+1)} (hx : PF X x) :
    P X (fun i => decide (∀ a, (x i a).val ≤ 4*K i a)) := by
  refine allAx hd hs ?_
  intro L Y σ he a ha
  exact (hx he ha).finVal.nle ((P.const Y 4).nmul (axis_entry (hK.pull he) ha))

theorem Prepared.level (h : Prepared X J) (i : I) (a : Ax (d i)) :
    depth (J i).P (J i).b a ≤ (J i).P := by
  obtain ⟨_,_,hv⟩ := h.valid i
  exact hv.levels a

theorem plans_sum_program (h : Prepared X J) {f : ∀ i, (J i).Plans → GaussianInt}
    (hf : PF X f) : P X (fun i => ∑ c, f i c) := by
  let e := fun i => (headEquiv (d i)).symm
  let size := fun i => 4*(J i).P
  let v := fun i => coordinates (e i) (size i)
  have hn : P X size := (P.const X 4).nmul h.precision
  have hs := h.scale.rank_small
  have ht := hn.succ.npow h.dim.succ hs.succ
  have hu : Small X (fun i => (size i+1)^(d i+1)) :=
    (((h.scale.work.const 4).mul h.scale.work).succ).raw
  let K := fun i => depth (J i).P (J i).b
  apply (gsumFin ht hu (f:=fun i j => selectedPlan (K i) (f i) (v i j)) ?_).congr
  · exact fun i => plan_sum (h.level i) (f i)
  · intro L Y σ he j hj
    have hx : PF Y (fun i => v (σ i) (j i)) :=
      coordinates_program (e:=fun i => e (σ i)) (hn.pull he) (hs.succ.pull he)
        (fun {_ _ _} _ {_} ha => head_index ha) hj
    have hk : P Y (fun i => K (σ i)) := (depth_program h).pull he
    have hc := plans_at_program (h.dim.pull he) (hs.pull he) hk (b:=fun i => (J (σ i)).P) (x:=fun i => v (σ i) (j i)) hx
    have hv := valid_plan_program (h.dim.pull he) (hs.pull he) hk (b:=fun i => (J (σ i)).P) (x:=fun i => v (σ i) (j i)) hx
    exact hv.ite (hf he hc) (P.const Y 0)

end ECSolve.Gauss.Program
