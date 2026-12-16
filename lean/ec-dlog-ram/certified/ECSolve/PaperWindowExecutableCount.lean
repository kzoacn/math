import ECSolve.PaperWindowExecutable

/-! Exact Gaussian query counts for direct window enumeration.
The product of table widths telescopes using the dyadic fifth-root schedule. -/
namespace ECSolve.ShortBox.Window
open Finset Damping Windows
open ECIdentity.HalfGrid (Choices)
variable {m n d : ℕ}

def tableProduct (m : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1
  | n+1,e => (bound (radix e) m+1)*(cutoff (radix e) m+1)*tableProduct m n (advance e)

theorem tableProduct_eq (T : Tree m n) (e : ℕ) :
    ∏ i, ((tables T e i).axis).width = tableProduct m n e := by
  induction T generalizing e with
  | point y => simp [tables,Table.axis,tableProduct]
  | @step n I J t ih =>
    rw [tableProduct,tables]
    erw [Fin.prod_univ_succ (n := count n+1),Fin.prod_univ_succ (n := count n)]
    rw [← ih,← mul_assoc]
    rfl

def responses (m n e w : ℕ) :=
  (8*(count n+1))^(count n+1) * ((limit m w+1)*tableProduct m n e)

theorem responses_eq (T : Tree m n) (e w : ℕ) :
    Fintype.card (Frequency (axes T e w)) = responses m n e w := by
  rw [frequency_count]
  simp only [Axis.period,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    max_eq_left (show 1 ≤ count n+1 by omega)]
  rw [axes,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [tableProduct_eq,← mul_pow]
  rfl

def sizeBits (m : ℕ) := Nat.clog 2 (m+1)

theorem size_le (m : ℕ) : m+1 ≤ 2^sizeBits m := Nat.le_pow_clog (by decide) _

theorem cut_le (m e : ℕ) :
    cutoff (radix e) m + 1 ≤ 2^(sizeBits m+4*rootExp e+5) := by
  have ha : radix e^2 + 1 ≤ 2^(2*rootExp e+1) := by
    rw [radix,← pow_mul,mul_comm (rootExp e),pow_succ,mul_two]
    exact Nat.add_le_add_left (one_le_pow₀ (by decide)) _
  have hb : cutoff (radix e) m ≤ 2^(sizeBits m+4*rootExp e+4) := by
    unfold cutoff
    refine (Nat.div_le_self _ _).trans ((Nat.mul_le_mul
      (Nat.mul_le_mul_left _ ((Nat.le_succ m).trans (size_le m))) (Nat.pow_le_pow_left ha 2)).trans ?_)
    rw [show 4 = 2^2 by decide,← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ,mul_two]
  exact Nat.add_le_add hb (one_le_pow₀ (by decide))

theorem row_le (m e : ℕ) :
    bound (radix e) m + 1 ≤ 2^(sizeBits m+6*rootExp e+6) := by
  have ha : radix e^2 + 1 ≤ 2^(2*rootExp e+1) := by
    rw [radix,← pow_mul,mul_comm (rootExp e),pow_succ,mul_two]
    exact Nat.add_le_add_left (one_le_pow₀ (by decide)) _
  refine le_trans (b := (radix e^2 + 1) * (cutoff (radix e) m+1)) ?_
    ((Nat.mul_le_mul ha (cut_le m e)).trans ?_)
  · unfold bound
    rw [Nat.mul_succ]
    omega
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem tableProduct_le (m n e : ℕ) :
    tableProduct m n e ≤ 2^(5*e + n*(2*sizeBits m+61)) := by
  induction n generalizing e with
  | zero => exact one_le_pow₀ (by decide)
  | succ n ih =>
    rw [tableProduct]
    apply (Nat.mul_le_mul (Nat.mul_le_mul (row_le m e) (cut_le m e)) (ih (advance e))).trans
    rw [← pow_add,← pow_add,Nat.succ_mul n]
    apply Nat.pow_le_pow_right (by decide)
    unfold advance rootExp
    omega

def responseBits (m n e w : ℕ) :=
  (3+sizeBits (count n))*(count n+1) +
  (sizeBits m+2*w+(5*e+n*(2*sizeBits m+61)))

theorem responses_le (m n e w : ℕ) : responses m n e w ≤ 2^responseBits m n e w := by
  have hl : limit m w + 1 ≤ 2^(sizeBits m+2*w) := by
    unfold limit
    rw [pow_add,mul_comm 2 w,pow_mul]
    refine le_trans (b := (m+1)*(2^w)^2) ?_ (Nat.mul_le_mul_right _ (size_le m))
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (one_le_pow₀ (one_le_pow₀ (by decide))) _
  have hc : 8*(count n+1) ≤ 2^(3+sizeBits (count n)) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (size_le _)
  unfold responses responseBits
  rw [pow_add (2:ℕ),pow_add _ (sizeBits m+2*w),pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hc _) (Nat.mul_le_mul hl (tableProduct_le _ _ _))

def callsAt (m e : ℕ) := foldBranches (m := m) e fun _ T =>
  Fintype.card (Frequency (axes T (e+1) e))

theorem callsAt_eq (m e : ℕ) :
    callsAt m e = foldBranches (m := m) e (fun _ _ => (1:ℕ)) *
      responses m (treeDepth e) (e+1) e := by
  unfold callsAt
  rw [foldBranches_eq _ _ 0 0,foldBranches_eq _ _ 0 0,sum_mul]
  exact sum_congr rfl fun i _ => by rw [responses_eq,one_mul]

variable (w : Fin d → Interval) (M t : ℕ)

def gaussianCalls :=
  ∑ _ : Choices (scales w M t), ∑ _ ∈ range (outer w M t+1),
    ∑ _ ∈ range (inner w M t+1), ∑ _ : Fin d → Bool, callsAt (d+d) (exponent w M t)

theorem gaussianCalls_eq :
    gaussianCalls w M t = treeCalls w M t *
      responses (d+d) (treeDepth (exponent w M t)) (exponent w M t+1) (exponent w M t) := by
  simp only [gaussianCalls,treeCalls,callsAt_eq,sum_mul]

theorem gaussianCalls_le :
    let e := exponent w M t
    gaussianCalls w M t ≤ Fintype.card (Choices (scales w M t)) *
      ((outer w M t+1)*((inner w M t+1)*(2^d*2^Endpoint.pathBits d e))) *
      2^responseBits (d+d) (treeDepth e) (e+1) e := by
  rw [gaussianCalls_eq]
  exact Nat.mul_le_mul (treeCalls_le _ _ _) (responses_le _ _ _ _)

end ECSolve.ShortBox.Window
