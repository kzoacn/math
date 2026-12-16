import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Dense arithmetic over the input field

A dense polynomial stores its constant coefficient first. The programs allow
trailing zeros. `decode` occurs only in the specification. Division processes
the dividend from its high end by Horner's rule, with one cancellation per
input coefficient, including when the leading coefficient of the divisor
differs from one.

`Run.cost` counts units of work on field cells, list cells and indices.
The charges include inspecting and constructing cells, the field operations
and the loop branches. They do not price the implementation of the field or
the size of an index. The counter is instrumentation.
-/

namespace ECSolve.TraceRead

structure Run (α : Type*) where
  val : α
  cost : ℕ

namespace Dense

open Polynomial

variable {K : Type*} [Field K]

noncomputable def decode : List K → K[X]
  | [] => 0
  | a :: p => C a + X * decode p

@[simp] theorem decode_nil : decode ([] : List K) = 0 := rfl

theorem decode_cons (a : K) (p : List K) : decode (a :: p) = C a + X * decode p := rfl

@[simp] theorem decode_singleton (a : K) : decode [a] = C a := by
  rw [decode_cons, decode_nil, mul_zero, add_zero]

@[simp] theorem decode_X : decode [0,1] = (X : K[X]) := by
  rw [decode_cons, decode_singleton, map_one, map_zero, mul_one, zero_add]

theorem coeff_cons_zero (a : K) (p : List K) : (decode (a :: p)).coeff 0 = a := by
  rw [decode_cons, coeff_add, coeff_X_mul_zero, coeff_C_zero, add_zero]

theorem coeff_cons_succ (a : K) (p : List K) (i : ℕ) :
    (decode (a :: p)).coeff (i + 1) = (decode p).coeff i := by
  rw [decode_cons, coeff_add, coeff_X_mul, coeff_C_ne_zero (Nat.succ_ne_zero _), zero_add]

theorem coeff_vanish (p : List K) (i : ℕ) (h : p.length ≤ i) : (decode p).coeff i = 0 := by
  induction p generalizing i with
  | nil => simp
  | cons a p ih =>
    cases i with
    | zero => simp at h
    | succ i => exact (coeff_cons_succ a p i).trans (ih i (Nat.le_of_succ_le_succ h))

theorem degree_lt_length (p : List K) : (decode p).degree < (p.length : WithBot ℕ) :=
  (degree_lt_iff_coeff_zero _ _).mpr (coeff_vanish p)

/-- Read one coefficient from a list, padding by zero. -/
def read : List K → ℕ → Run K
  | [], _ => ⟨0, 3⟩
  | a :: _, 0 => ⟨a, 3⟩
  | _ :: p, i + 1 =>
    let r := read p i
    ⟨r.val, r.cost + 4⟩

theorem read_val (p : List K) (i : ℕ) : (read p i).val = (decode p).coeff i := by
  induction p generalizing i with
  | nil => simp [read]
  | cons a p ih =>
    cases i with
    | zero => exact (coeff_cons_zero a p).symm
    | succ i => exact (ih i).trans (coeff_cons_succ a p i).symm

/-- Keep a prefix, stopping at the end of the input. -/
def keep : List K → ℕ → Run (List K)
  | [], _ => ⟨[], 3⟩
  | _ :: _, 0 => ⟨[], 3⟩
  | a :: p, i + 1 =>
    let r := keep p i
    ⟨a :: r.val, r.cost + 5⟩

omit [Field K] in
theorem length_keep (p : List K) (i : ℕ) : (keep p i).val.length ≤ i := by
  induction p generalizing i with
  | nil => simp [keep]
  | cons a p ih =>
    cases i with
    | zero => exact Nat.zero_le _
    | succ i => exact Nat.succ_le_succ (ih i)

theorem coeff_keep (p : List K) (d i : ℕ) (hi : i < d) :
    (decode (keep p d).val).coeff i = (decode p).coeff i := by
  induction p generalizing d i with
  | nil => simp [keep]
  | cons a p ih =>
    cases d with
    | zero => omega
    | succ d =>
      cases i with
      | zero => exact (coeff_cons_zero a _).trans (coeff_cons_zero a p).symm
      | succ i =>
        rw [keep, coeff_cons_succ, coeff_cons_succ]
        exact ih d i (Nat.lt_of_succ_lt_succ hi)

theorem decode_keep (p : List K) (d : ℕ)
    (h : ∀ i, d ≤ i → (decode p).coeff i = 0) : decode (keep p d).val = decode p := by
  ext i
  by_cases hi : i < d
  · exact coeff_keep p d i hi
  · rw [h i (le_of_not_gt hi)]
    exact coeff_vanish _ _ ((length_keep p d).trans (le_of_not_gt hi))

/-- Apply a binary operation to the two coefficient lists, padding by zero. -/
def zip (f : K → K → K) : List K → List K → Run (List K)
  | [], [] => ⟨[], 3⟩
  | a :: p, [] =>
    let r := zip f p []
    ⟨f a 0 :: r.val, r.cost + 8⟩
  | [], b :: q =>
    let r := zip f [] q
    ⟨f 0 b :: r.val, r.cost + 8⟩
  | a :: p, b :: q =>
    let r := zip f p q
    ⟨f a b :: r.val, r.cost + 8⟩

theorem coeff_zip (f : K → K → K) (hf : f 0 0 = 0) (p q : List K) (i : ℕ) :
    (decode (zip f p q).val).coeff i = f ((decode p).coeff i) ((decode q).coeff i) := by
  induction i generalizing p q with
  | zero =>
    cases p <;> cases q <;> simp only [zip, coeff_cons_zero, decode_nil, coeff_zero, hf]
  | succ i ih =>
    cases p <;> cases q <;>
      simp only [zip, coeff_cons_succ, decode_nil, coeff_zero, ih, hf]

def add (p q : List K) : Run (List K) := zip (· + ·) p q
def sub (p q : List K) : Run (List K) := zip (· - ·) p q

@[simp] theorem decode_add (p q : List K) : decode (add p q).val = decode p + decode q := by
  ext i
  rw [coeff_add]
  exact coeff_zip (· + ·) (zero_add _) p q i

@[simp] theorem decode_sub (p q : List K) : decode (sub p q).val = decode p - decode q := by
  ext i
  rw [coeff_sub]
  exact coeff_zip (· - ·) (sub_self _) p q i

def scale (b : K) : List K → Run (List K)
  | [] => ⟨[], 2⟩
  | a :: p =>
    let r := scale b p
    ⟨b * a :: r.val, r.cost + 5⟩

@[simp] theorem decode_scale (b : K) (p : List K) : decode (scale b p).val = C b * decode p := by
  induction p with
  | nil => simp [scale]
  | cons a p ih =>
    simp only [scale, decode_cons, ih, map_mul]
    ring

def mul : List K → List K → Run (List K)
  | [], _ => ⟨[], 3⟩
  | a :: p, q =>
    let s := scale a q
    let t := mul p q
    let r := add s.val (0 :: t.val)
    ⟨r.val, s.cost + t.cost + r.cost + 8⟩

@[simp] theorem decode_mul (p q : List K) : decode (mul p q).val = decode p * decode q := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    simp only [mul, decode_add, decode_scale, decode_cons, ih, map_zero]
    ring

variable [DecidableEq K]

/-- Find the highest nonzero coefficient, if it exists. -/
def lead : List K → Run (Option (ℕ × K))
  | [] => ⟨none, 2⟩
  | a :: p =>
    let r := lead p
    let v := match r.val with
      | none => if a = 0 then none else some (0, a)
      | some (i, b) => some (i + 1, b)
    ⟨v, r.cost + 8⟩

theorem lead_spec (p : List K) :
    match (lead p).val with
    | none => decode p = 0
    | some (d, b) => d < p.length ∧ b ≠ 0 ∧ (decode p).coeff d = b ∧
      ∀ i, d < i → (decode p).coeff i = 0 := by
  induction p with
  | nil => simp [lead]
  | cons a p ih =>
    simp only [lead, List.length_cons]
    cases h : (lead p).val with
    | none =>
      rw [h] at ih
      change decode p = 0 at ih
      by_cases ha : a = 0
      · simp [ha, decode_cons, ih]
      · simp only [if_neg ha]
        exact ⟨Nat.succ_pos _, ha, coeff_cons_zero a p, by
          rintro (_ | i) hi
          · omega
          · rw [coeff_cons_succ, ih, coeff_zero]⟩
    | some z =>
      obtain ⟨d,b⟩ := z
      rw [h] at ih
      obtain ⟨hlen,hb,hc,hv⟩ := ih
      exact ⟨Nat.succ_lt_succ hlen, hb, (coeff_cons_succ a p d).trans hc, by
        rintro (_ | i) hi
        · omega
        · exact (coeff_cons_succ a p i).trans (hv i (Nat.lt_of_succ_lt_succ hi))⟩

theorem lead_info {p : List K} {d : ℕ} {b : K} (h : (lead p).val = some (d,b)) :
    decode p ≠ 0 ∧ d < p.length ∧ (decode p).natDegree = d ∧ (decode p).leadingCoeff = b := by
  have hp := lead_spec p
  rw [h] at hp
  obtain ⟨hlen,hb,hc,hv⟩ := hp
  have hd := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr hv)
    (hc.trans_ne hb)
  have hl : (decode p).leadingCoeff = b := by rw [← coeff_natDegree, hd, hc]
  exact ⟨leadingCoeff_ne_zero.mp (hl.trans_ne hb), hlen, hd, hl⟩

theorem lead_none (p : List K) : (lead p).val = none ↔ decode p = 0 := by
  constructor
  · intro h
    have hp := lead_spec p
    rw [h] at hp
    exact hp
  · intro hp
    cases h : (lead p).val with
    | none => rfl
    | some z =>
      obtain ⟨d,b⟩ := z
      exact ((lead_info h).1 hp).elim

def trim (p : List K) : Run (List K) :=
  let r := lead p
  match r.val with
  | none => ⟨[], r.cost + 3⟩
  | some (d, _) =>
    let t := keep p (d + 1)
    ⟨t.val, r.cost + t.cost + 5⟩

@[simp] theorem decode_trim (p : List K) : decode (trim p).val = decode p := by
  simp only [trim]
  cases h : (lead p).val with
  | none => exact ((lead_none _).mp h).symm
  | some z =>
    obtain ⟨d,b⟩ := z
    have hd := (lead_info h).2.2.1
    exact decode_keep _ _ fun i hi => coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)

theorem length_trim_le (p : List K) : (trim p).val.length ≤ (decode p).natDegree + 1 := by
  simp only [trim]
  cases h : (lead p).val with
  | none => exact Nat.zero_le _
  | some z =>
    obtain ⟨d,b⟩ := z
    rw [(lead_info h).2.2.1]
    exact length_keep p (d + 1)


section Divide

omit [DecidableEq K]

/-- One cancellation from a polynomial of degree at most `d`. -/
def cancel (g : List K) (d : ℕ) (c : K) (p : List K) : Run (K × List K) :=
  let a := read p d
  let b := a.val * c
  let t := scale b g
  let u := sub p t.val
  let r := keep u.val d
  ⟨(b,r.val), a.cost + t.cost + u.cost + r.cost + 10⟩

theorem length_cancel (g : List K) (d : ℕ) (c : K) (p : List K) :
    (cancel g d c p).val.2.length ≤ d := length_keep _ _

theorem decode_cancel (g : List K) (d : ℕ) (c : K) (p : List K) (hg : decode g ≠ 0)
    (hd : (decode g).natDegree = d) (hc : c = (decode g).leadingCoeff⁻¹)
    (hp : p.length ≤ d + 1) :
    decode (cancel g d c p).val.2 = decode p - C (cancel g d c p).val.1 * decode g := by
  let b := (read p d).val * c
  change decode (keep (sub p (scale b g).val).val d).val = decode p - C b * decode g
  rw [decode_keep, decode_sub, decode_scale]
  intro i hi
  rw [decode_sub, decode_scale, coeff_sub, coeff_C_mul]
  rcases hi.eq_or_lt with he | hl
  · subst i
    have hb := leadingCoeff_ne_zero.mpr hg
    unfold b
    rw [read_val, hc, ← hd, coeff_natDegree (p := decode g), mul_assoc,
      inv_mul_cancel₀ hb, mul_one, sub_self]
  · rw [coeff_vanish p i (hp.trans hl), coeff_eq_zero_of_natDegree_lt (hd.trans_lt hl),
      mul_zero, sub_zero]

/-- Simultaneously compute quotient and remainder by a divisor of degree
`d` with reciprocal leading coefficient `c`. -/
def qr (g : List K) (d : ℕ) (c : K) : List K → Run (List K × List K)
  | [] => ⟨([], []), 3⟩
  | a :: p =>
    let t := qr g d c p
    let r := cancel g d c (a :: t.val.2)
    ⟨(r.val.1 :: t.val.1, r.val.2), t.cost + r.cost + 9⟩

theorem length_qr (g : List K) (d : ℕ) (c : K) (p : List K) :
    (qr g d c p).val.1.length = p.length ∧ (qr g d c p).val.2.length ≤ d := by
  induction p with
  | nil => exact ⟨rfl, Nat.zero_le _⟩
  | cons a p ih =>
    rw [qr]
    exact ⟨congrArg Nat.succ ih.1, length_cancel _ _ _ _⟩

theorem decode_qr (g : List K) (d : ℕ) (c : K) (p : List K) (hg : decode g ≠ 0)
    (hd : (decode g).natDegree = d) (hc : c = (decode g).leadingCoeff⁻¹) :
    decode g * decode (qr g d c p).val.1 + decode (qr g d c p).val.2 = decode p := by
  induction p with
  | nil => simp [qr]
  | cons a p ih =>
    have hlen : (a :: (qr g d c p).val.2).length ≤ d + 1 := Nat.succ_le_succ
      (length_qr g d c p).2
    simp only [qr, decode_cancel g d c _ hg hd hc hlen, decode_cons]
    rw [← ih]
    ring

theorem qr_spec (g : List K) (d : ℕ) (c : K) (p : List K) (hg : decode g ≠ 0)
    (hd : (decode g).natDegree = d) (hc : c = (decode g).leadingCoeff⁻¹) :
    decode (qr g d c p).val.1 = decode p / decode g ∧
    decode (qr g d c p).val.2 = decode p % decode g := by
  have he := decode_qr g d c p hg hd hc
  have hdeg : (decode (qr g d c p).val.2).degree < (decode g).degree := by
    rw [degree_eq_natDegree hg, hd, degree_lt_iff_coeff_zero]
    exact fun i hi => coeff_vanish _ _ ((length_qr _ _ _ _).2.trans hi)
  have hm : decode p % decode g = decode (qr g d c p).val.2 := calc
    _ = decode (qr g d c p).val.2 % decode g :=
      mod_eq_of_dvd_sub ⟨_, (sub_eq_iff_eq_add.mpr he.symm)⟩
    _ = _ := (mod_eq_self_iff hg).mpr hdeg
  refine ⟨mul_left_cancel₀ hg (add_right_cancel (b := decode p % decode g) ?_), hm.symm⟩
  rw [EuclideanDomain.div_add_mod, hm, he]

end Divide

/-- The divisor zero follows the Euclidean domain convention. -/
def divRem (p q : List K) : Run (List K × List K) :=
  let r := lead q
  match r.val with
  | none => ⟨([],p), r.cost + 4⟩
  | some (d,b) =>
    let t := qr q d b⁻¹ p
    ⟨t.val, r.cost + t.cost + 7⟩

theorem decode_divRem (p q : List K) :
    decode (divRem p q).val.1 = decode p / decode q ∧
    decode (divRem p q).val.2 = decode p % decode q := by
  simp only [divRem]
  cases h : (lead q).val with
  | none => simp [(lead_none q).mp h, EuclideanDomain.mod_zero]
  | some z =>
    obtain ⟨d,b⟩ := z
    obtain ⟨hg,_,hd,hb⟩ := lead_info h
    exact qr_spec q d b⁻¹ p hg hd (congrArg Inv.inv hb.symm)

def div (p q : List K) : Run (List K) :=
  let r := divRem p q
  ⟨r.val.1, r.cost + 1⟩

def rem (p q : List K) : Run (List K) :=
  let r := divRem p q
  ⟨r.val.2, r.cost + 1⟩

@[simp] theorem decode_div (p q : List K) : decode (div p q).val = decode p / decode q :=
  (decode_divRem p q).1

@[simp] theorem decode_rem (p q : List K) : decode (rem p q).val = decode p % decode q :=
  (decode_divRem p q).2

theorem length_div (p q : List K) : (div p q).val.length ≤ p.length := by
  simp only [div, divRem]
  cases h : (lead q).val with
  | none => exact Nat.zero_le _
  | some z =>
    obtain ⟨d,b⟩ := z
    exact (length_qr q d b⁻¹ p).1.le

theorem length_rem (p q : List K) (hq : decode q ≠ 0) :
    (rem p q).val.length ≤ (decode q).natDegree := by
  simp only [rem, divRem]
  cases h : (lead q).val with
  | none => exact (hq ((lead_none q).mp h)).elim
  | some z =>
    obtain ⟨d,b⟩ := z
    rw [(lead_info h).2.2.1]
    exact (length_qr q d b⁻¹ p).2

end Dense
end ECSolve.TraceRead
