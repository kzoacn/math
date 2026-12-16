import ECSolve.PaperUniformizerNewtonBatch
import ECSolve.PaperQuotientSplitSigned

/-! Integer RAM evaluation at the Newton stencil. Literal weights include
the binary length. Coordinates are accessed by comparison with at most
two indices, so the evaluator never builds dense basis vectors. -/
namespace ECSolve.FineDigits.Newton
open TraceRead Expand Expand.Dense ECIdentity ECIdentity.Joint Scalar
variable {n a : ℕ}

inductive Formula (n : ℕ) where
  | lit : ℤ → Formula n
  | var : Fin n → Formula n
  | add : Formula n → Formula n → Formula n
  | sub : Formula n → Formula n → Formula n
  | mul : Formula n → Formula n → Formula n
  | half : Formula n → Formula n

namespace Formula

def eval (x : Fin n → ℤ) : Formula n → ℤ
  | lit c => c
  | var i => x i
  | add u v => eval x u + eval x v
  | sub u v => eval x u - eval x v
  | mul u v => eval x u * eval x v
  | half u => eval x u / 2

def weight : Formula n → ℕ
  | lit c => c.natAbs.log2+1
  | var _ => 2
  | add u v | sub u v | mul u v => weight u + weight v + 1
  | half u => weight u + 1

def energy (ν k : Formula n) := add (half (mul ν (add ν (lit 1)))) (mul ν k)

theorem energy_eval (ν k : Formula n) (x : Fin n → ℤ) :
    eval x (energy ν k) = Signed.energy (eval x ν) (eval x k) := rfl

theorem energy_weight (ν k : Formula n) :
    (energy ν k).weight = 3*ν.weight+k.weight+6 := by
  simp [energy,weight]
  omega

private theorem plus_le (a b : ℕ) : 2^a+2^b ≤ 2^(a+b+1) := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right a b)
  have g := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left b a)
  rw [pow_succ]
  omega

theorem bound (x : Fin n → ℤ) (hx : ∀ i, (x i).natAbs ≤ 2) (u : Formula n) :
    (eval x u).natAbs ≤ 2^u.weight := by
  induction u with
  | lit c => exact Nat.le_of_lt Nat.lt_log2_self
  | var i => exact (hx i).trans (by decide : 2 ≤ 2^2)
  | add u v h g => exact (Int.natAbs_add_le ..).trans ((Nat.add_le_add h g).trans (plus_le ..))
  | sub u v h g => exact (Int.natAbs_sub_le ..).trans ((Nat.add_le_add h g).trans (plus_le ..))
  | mul u v h g =>
    rw [eval,Int.natAbs_mul,weight,pow_succ,pow_add]
    exact (Nat.mul_le_mul h g).trans (Nat.le_mul_of_pos_right _ (by decide))
  | half u h =>
    rw [eval,weight,pow_succ]
    exact (Int.natAbs_ediv_le_natAbs ..).trans (h.trans (Nat.le_mul_of_pos_right _ (by decide)))

def value (u : Formula n) (x : Fin n → ℤ) := eval x u

theorem coeff_bound (u : Formula n) (i : Index n) :
    (coeff u.value i).natAbs ≤ 2^(u.weight+2) := by
  rw [pow_add]
  have h : (u.value 0).natAbs ≤ 2^u.weight := bound _ (by simp) _
  have g (i : Fin n) : (u.value (step i)).natAbs ≤ 2^u.weight :=
    bound _ (by intro j; unfold step; split <;> decide) _
  rcases i with _|i
  · exact h.trans (Nat.le_mul_of_pos_right _ (by decide))
  rcases i with i|⟨i,j⟩
  · refine (Int.natAbs_sub_le ..).trans ((Nat.add_le_add (g i) h).trans ?_)
    omega
  · have t : (u.value (step i + step j)).natAbs ≤ 2^u.weight :=
      bound _ (by intro k; simp only [Pi.add_apply,step]; split <;> split <;> decide) _
    unfold coeff Scalar.Newton.second
    refine (Int.natAbs_sub_le ..).trans ((Nat.add_le_add ((Int.natAbs_sub_le ..).trans
      (Nat.add_le_add ((Int.natAbs_add_le ..).trans (Nat.add_le_add t h)) (g i))) (g j)).trans ?_)
    omega

theorem coeff_bits (u : Formula n) (i : Index n) :
    (coeff u.value i).natAbs.log2 ≤ u.weight+2 := by
  by_cases h : (coeff u.value i).natAbs = 0
  · simp [h]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.log2_self_le h).trans (u.coeff_bound i))

/-- Integer RAM tariff including traversal, loading literal words and
testing two indices for each coordinate. -/
def work : Formula n → ℕ
  | lit c => c.natAbs.log2+4
  | var _ => 12
  | add u v | sub u v | mul u v => work u + work v + 5
  | half u => work u + 4

theorem work_bound (u : Formula n) : u.work ≤ 12*u.weight := by
  induction u <;> simp only [work,weight] <;> omega

def stencil (u : Formula n) (i : Index n) : Run ℤ :=
  ⟨coeff u.value i, match i with
    | none => u.work+3
    | some (.inl _) => 2*u.work+6
    | some (.inr _) => 4*u.work+12⟩

theorem stencil_cost (u : Formula n) (i : Index n) {w : ℕ} (h : u.weight ≤ w) :
    (u.stencil i).cost ≤ 48*w+12 := by
  have := u.work_bound
  rcases i with _|(_|_) <;> simp only [stencil] <;> omega
end Formula

open PaperRate PaperRate.LiftedSearch Primary TraceCRT.BinaryPT
variable {K : Type*} [Field K] {M : ℕ}

def formulaTable (M : ℕ) (unit : List K) (rows : List (List K))
    (f : Option (Edge.Tag a) → Formula n) :=
  tabulate (fun i : Key (Edge.Tag a) n =>
    let c := (f i.1).stencil i.2
    let p := powers M (inputs a unit rows i.1) c.val
    ⟨(i,p.val),p.cost+12+c.cost⟩) (keys (tags a) n)

theorem formulaTable_eq (M : ℕ) (unit : List K) (rows : List (List K))
    (f : Option (Edge.Tag a) → Formula n) :
    (formulaTable M unit rows f).val =
      (build M (tags a) (inputs a unit rows) (fun j => coeff (f j).value)).val := by
  rw [formulaTable,build,tabulate_val,tabulate_val]
  rfl

def formulaBatch (M : ℕ) (unit : List K) (rows : List (List K))
    (f : Option (Edge.Tag a) → Formula n) (nodes : List K) :=
  let t := formulaTable M unit rows f
  let r := tabulate (fun z => evaluate z t.val) nodes
  (⟨r.val,t.cost+indexing (edgeTags a) n+r.cost⟩ : Run _)

theorem formulaBatch_eq (xs : List (List K)) (unit : List K)
    (U : Option (Edge.Tag a) → (PowerSeries K)ˣ)
    (f : Option (Edge.Tag a) → Formula n)
    (h : ∀ j, Dense.decode (inputs a unit xs j) = PowerSeries.trunc (M+1) (U j).val)
    (nodes : List K) :
    (formulaBatch M unit xs f nodes).val =
      nodes.map (fun z => (keys (tags a) n).map (fun i =>
        (i,base z M (U i.1) (f i.1).value i.2, dual z M (U i.1) (f i.1).value i.2))) := by
  unfold formulaBatch
  dsimp only
  rw [formulaTable_eq]
  exact batch_eq xs unit U (fun j => (f j).value) h nodes

theorem formulaBatch_cost (M : ℕ) (unit : List K) (rows : List (List K))
    (f : Option (Edge.Tag a) → Formula n) (nodes : List K)
    {w : ℕ} (hw : ∀ j, (f j).weight ≤ w) :
    (formulaBatch M unit rows f nodes).cost ≤
      (batch M unit rows (fun j => coeff (f j).value) nodes).cost +
      (edgeTags a+1)*(n+n*n+1)*(48*w+12) := by
  have aux (l : List (Key (Edge.Tag a) n)) :
      (tabulate (fun i : Key (Edge.Tag a) n =>
        let c := (f i.1).stencil i.2
        let p := powers M (inputs a unit rows i.1) c.val
        ⟨(i,p.val),p.cost+12+c.cost⟩) l).cost ≤
      (tabulate (fun i : Key (Edge.Tag a) n =>
        let p := powers M (inputs a unit rows i.1) (coeff (f i.1).value i.2)
        ⟨(i,p.val),p.cost+12⟩) l).cost + l.length*(48*w+12) := by
    induction l with
    | nil => simp [tabulate]
    | cons i l ih =>
      have hc := (f i.1).stencil_cost i.2 (hw i.1)
      simp only [tabulate,List.length_cons,add_mul,one_mul]
      simp only [Formula.stencil] at *
      omega
  have ht := aux (keys (tags a) n)
  rw [keys_length,tags_length] at ht
  unfold formulaBatch batch
  dsimp only
  rw [formulaTable_eq]
  rw [show ∀ x y z t : ℕ, x+y+z+t = x+t+y+z by intros; omega]
  exact Nat.add_le_add_right (Nat.add_le_add_right ht _) _

theorem formulaBatch_budget (w₀ n₀ h₀ : ℕ) : ∃ j, ∀ (D : CurveInput) (n : ℕ),
    let q := bitSpan D.q
    let M := 2*order (input D).B (input D).d (radix D) (width D)
    ∀ {F : Type} [Field F] (unit : List F) (rows : List (List F))
      (f : Option (Edge.Tag (width D)) → Formula n) (nodes : List F),
      (∀ u, (f u).weight ≤ overhead w₀ q) → n ≤ overhead n₀ q →
      nodes.length ≤ overhead h₀ q*(input D).B^2 →
      (formulaBatch M unit rows f nodes).cost ≤ overhead j q*(input D).B^6 := by
  have h (i : ℕ) : Low (fun _ n => overhead i n) := ⟨i,fun _ _ _ => le_rfl⟩
  obtain ⟨b,hb⟩ := (h w₀).add (Low.const 2)
  obtain ⟨j,hj⟩ := batch_budget b n₀ h₀
  have ht := (tags_low.add (Low.const 1)).mul (((h n₀).add ((h n₀).mul (h n₀))).add (Low.const 1))
  obtain ⟨l,hl⟩ := (h j).add (ht.mul (((Low.const 48).mul (h w₀)).add (Low.const 12)))
  refine ⟨l,fun D n {F} _ unit rows f nodes hw hn hz => ?_⟩
  let q := bitSpan D.q
  have hc (u) (i : Index n) : (coeff (f u).value i).natAbs.log2 ≤ overhead b q :=
    ((f u).coeff_bits i).trans ((Nat.add_le_add_right (hw u) 2).trans (hb 0 q (bitSpan_gt_one _)))
  apply (formulaBatch_cost _ unit rows f nodes hw).trans
  apply le_trans _ (Nat.mul_le_mul_right ((input D).B^6) (hl 0 q (bitSpan_gt_one _)))
  rw [add_mul (overhead j q)]
  refine Nat.add_le_add (hj D n unit rows (fun j => coeff (f j).value) nodes hc hn hz) ?_
  apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos (input D).hb.pos _))
  change _ ≤ (edgeTags (width D)+1)*(overhead n₀ q+overhead n₀ q*overhead n₀ q+1)*
    (48*overhead w₀ q+12)
  gcongr

end ECSolve.FineDigits.Newton
