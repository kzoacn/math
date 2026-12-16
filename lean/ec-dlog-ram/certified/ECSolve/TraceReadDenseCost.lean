import ECSolve.TraceReadDense

/-!
# Word operations and length bounds for dense arithmetic

Each iteration reads a constant number of list cells or explicit registers,
writes the result cells and increments the loop counter. Reads by variable
index and truncations traverse a list from its head and are charged separately.
-/

namespace ECSolve.TraceRead.Dense

variable {K : Type*} [Field K]

theorem cost_read (p : List K) (i : ℕ) : (read p i).cost ≤ 4 * i + 3 := by
  induction p generalizing i with
  | nil => simp [read]
  | cons a p ih =>
    cases i with
    | zero => exact le_rfl
    | succ i =>
      have := ih i
      simp only [read]
      omega

omit [Field K] in
theorem cost_keep (p : List K) (i : ℕ) : (keep p i).cost ≤ 5 * i + 3 := by
  induction p generalizing i with
  | nil => simp [keep]
  | cons a p ih =>
    cases i with
    | zero => exact le_rfl
    | succ i =>
      have := ih i
      simp only [keep]
      omega

theorem zip_spec (f : K → K → K) (p q : List K) :
    (zip f p q).val.length = max p.length q.length ∧
    (zip f p q).cost ≤ 8 * (p.length + q.length) + 3 := by
  induction p, q using zip.induct f with
  | case1 => simp [zip]
  | case2 a p ih =>
    simp only [zip, List.length_cons, List.length_nil] at *
    omega
  | case3 a p ih =>
    simp only [zip, List.length_cons, List.length_nil] at *
    omega
  | case4 a p b q ih =>
    simp only [zip, List.length_cons] at *
    omega

@[simp] theorem length_add (p q : List K) : (add p q).val.length = max p.length q.length :=
  (zip_spec _ _ _).1

@[simp] theorem length_sub (p q : List K) : (sub p q).val.length = max p.length q.length :=
  (zip_spec _ _ _).1

theorem cost_add (p q : List K) : (add p q).cost ≤ 8 * (p.length + q.length) + 3 :=
  (zip_spec _ _ _).2

theorem cost_sub (p q : List K) : (sub p q).cost ≤ 8 * (p.length + q.length) + 3 :=
  (zip_spec _ _ _).2

@[simp] theorem length_scale (a : K) (p : List K) : (scale a p).val.length = p.length := by
  induction p with
  | nil => rfl
  | cons b p ih => exact congrArg Nat.succ ih

theorem cost_scale (a : K) (p : List K) : (scale a p).cost = 5 * p.length + 2 := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    simp only [scale, List.length_cons]
    omega

theorem length_mul (p q : List K) : (mul p q).val.length ≤ p.length + q.length := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons a p ih =>
    simp only [mul, length_add, length_scale, List.length_cons]
    omega

theorem cost_mul (p q : List K) :
    (mul p q).cost ≤ 32 * (p.length + q.length + 1) ^ 2 := by
  induction p with
  | nil =>
    simp only [mul, List.length_nil]
    nlinarith [Nat.zero_le q.length, Nat.zero_le (q.length^2)]
  | cons a p ih =>
    have hs := cost_add (scale a q).val (0 :: (mul p q).val)
    have hl := length_mul p q
    simp only [mul, List.length_cons, length_scale, cost_scale] at hs ⊢
    nlinarith

theorem cost_cancel (g : List K) (d : ℕ) (c : K) (p : List K) :
    (cancel g d c p).cost ≤ 8 * p.length + 13 * g.length + 9 * d + 21 := by
  have hs := cost_sub p (scale ((read p d).val * c) g).val
  have hr := cost_keep (sub p (scale ((read p d).val * c) g).val).val d
  have ha := cost_read p d
  simp only [length_scale] at hs
  simp only [cancel, cost_scale]
  omega

theorem cost_qr (g : List K) (d : ℕ) (c : K) (p : List K) (hd : d < g.length) :
    (qr g d c p).cost ≤ 3 + p.length * (30 * g.length + 38) := by
  induction p with
  | nil => simp [qr]
  | cons a p ih =>
    have ht := cost_cancel g d c (a :: (qr g d c p).val.2)
    have hl := (length_qr g d c p).2
    simp only [List.length_cons] at ht
    simp only [qr, List.length_cons, add_mul, one_mul]
    omega

variable [DecidableEq K]

theorem cost_lead (p : List K) : (lead p).cost = 8 * p.length + 2 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [lead, List.length_cons]
    omega

theorem cost_trim (p : List K) : (trim p).cost ≤ 15 * (p.length + 1) := by
  simp only [trim, cost_lead]
  cases h : (lead p).val with
  | none => simp only; omega
  | some z =>
    obtain ⟨d,b⟩ := z
    have hd := (lead_info h).2.1
    have ht := cost_keep p (d+1)
    simp only
    omega

theorem cost_divRem (p q : List K) :
    (divRem p q).cost + 1 ≤ 100 * (p.length + 1) * (q.length + 1) := by
  simp only [divRem, cost_lead]
  cases h : (lead q).val with
  | none => simp only; nlinarith
  | some z =>
    obtain ⟨d,b⟩ := z
    have ht := cost_qr q d b⁻¹ p (lead_info h).2.1
    simp only
    nlinarith

theorem cost_div (p q : List K) :
    (div p q).cost ≤ 100 * (p.length + 1) * (q.length + 1) := cost_divRem p q

theorem cost_rem (p q : List K) :
    (rem p q).cost ≤ 100 * (p.length + 1) * (q.length + 1) := cost_divRem p q

end ECSolve.TraceRead.Dense
