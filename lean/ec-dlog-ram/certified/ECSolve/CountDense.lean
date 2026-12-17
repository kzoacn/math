import ECSolve.CountTorsion
import ECSolve.TraceReadDenseCost

/-!
# A dense implementation of the torsion polynomial recurrence

The state contains only the two previous pairs. Each output of a division
is trimmed, so all four stored lists have length bounded by the square of
the current index plus one. Dense coefficients are in ascending order.
-/

namespace ECSolve.Count

open WeierstrassCurve WeierstrassCurve.Affine Polynomial TraceRead

namespace Recurrence

variable {K : Type*} [Field K]

abbrev Row (K : Type*) := List K × List K

abbrev State (K : Type*) := Row K × Row K

noncomputable def decode (r : Row K) : Coord K :=
  ⟨Dense.decode r.1,Dense.decode r.2⟩

def load (p : List K) : Run (List K) := ⟨p, p.length+1⟩

def combine (f : List K → List K → Run (List K)) (p q : Run (List K)) : Run (List K) :=
  let r := f p.val q.val
  ⟨r.val,p.cost + q.cost + r.cost + 5⟩

def plus := combine (K := K) Dense.add
def minus := combine (K := K) Dense.sub
def times := combine (K := K) Dense.mul

def top (W : Affine K) (a : Row K) : Run (List K) :=
  let x := load a.1
  let z := load a.2
  let t := load [0,1]
  let u := times x t
  let v := plus x (times z t)
  let r := minus (times u u) (times (times (load [W.b₄]) u) z)
  let s := minus r (times (times (load [W.b₆]) v) z)
  minus s (times (load [W.b₈]) (times z z))

def mid (W : Affine K) (a : Row K) : Run (List K) :=
  let x := load a.1
  let z := load a.2
  let t := load [0,1]
  let u := times x t
  let v := plus x (times z t)
  let r := plus (times (times (load [2]) u) v) (times (times (load [W.b₂]) u) z)
  let s := plus r (times (times (load [W.b₄]) v) z)
  plus s (times (load [W.b₆]) (times z z))

lemma decode_top (W : Affine K) (a : Row K) :
    Dense.decode (top W a).val = Coord.prod W (decode a) Coord.input := by
  simp [top,plus,times,minus,combine,load,decode,Coord.prod,Coord.input,k₁₁,sq]

lemma decode_mid (W : Affine K) (a : Row K) :
    Dense.decode (mid W a).val = Coord.middle W (decode a) Coord.input := by
  simp [mid,plus,times,combine,load,decode,Coord.middle,Coord.input,k₁₂,sq,C_ofNat]

variable [DecidableEq K]

def quotient (p : Run (List K)) (q : List K) : Run (List K) :=
  let r := Dense.div p.val q
  let s := Dense.trim r.val
  ⟨s.val,p.cost+r.cost+s.cost+7⟩

lemma decode_quotient (p : Run (List K)) (q : List K) :
    Dense.decode (quotient p q).val = Dense.decode p.val / Dense.decode q := by
  simp [quotient]

lemma length_quotient (p : Run (List K)) (q : List K) :
    (quotient p q).val.length ≤ (Dense.decode (quotient p q).val).natDegree + 1 := by
  rw [decode_quotient,← Dense.decode_div]
  exact Dense.length_trim_le _

def step (W : Affine K) (a d : Row K) : Run (Row K) :=
  let u := quotient (top W a) d.1
  let v := quotient (minus (mid W a) (times (load d.2) (load u.val))) d.1
  ⟨(u.val,v.val),u.cost+v.cost+80⟩

lemma decode_step (W : Affine K) (a d : Row K) :
    decode (step W a d).val = Coord.step W (decode a) Coord.input (decode d) := by
  simp only [step,decode,decode_quotient,decode_top,Coord.step,minus,times,combine,load,
    Dense.decode_sub,Dense.decode_mul,decode_mid]

lemma length_step (W : Affine K) (a d : Row K) :
    (step W a d).val.1.length ≤ (decode (step W a d).val).num.natDegree + 1 ∧
    (step W a d).val.2.length ≤ (decode (step W a d).val).den.natDegree + 1 :=
  ⟨length_quotient _ _,length_quotient _ _⟩

def start : State K := (([1],[]),([0,1],[1]))

def update (W : Affine K) (s : State K) : Run (State K) :=
  let u := step W s.2 s.1
  ⟨(s.2,u.val),u.cost+6⟩

def loop (W : Affine K) : ℕ → Run (State K)
  | 0 => ⟨start,12⟩
  | n+1 =>
    let s := loop W n
    let t := update W s.val
    ⟨t.val,s.cost + t.cost + 5⟩

lemma decode_loop (W : Affine K) (n : ℕ) :
    decode (loop W n).val.1 = Coord.multiple W n ∧
    decode (loop W n).val.2 = Coord.multiple W (n+1) := by
  induction n with
  | zero => simp [loop,start,decode,Coord.origin,Coord.input]
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    change decode (step W (loop W n).val.2 (loop W n).val.1).val = _
    rw [decode_step,ih.1,ih.2,Coord.multiple_step]

def Short (r : Row K) (n : ℕ) : Prop := r.1.length ≤ n^2+1 ∧ r.2.length ≤ n^2+1

lemma short_loop {W : Affine K} (hΔ : W.Δ ≠ 0) (n : ℕ) :
    Short (loop W n).val.1 n ∧ Short (loop W n).val.2 (n+1) := by
  induction n with
  | zero => simp [Short,loop,start]
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    let s := loop W n
    have hl := length_step W s.val.2 s.val.1
    have he : decode (step W s.val.2 s.val.1).val = Coord.multiple W (n+2) :=
      (decode_loop W (n+1)).2
    rw [he] at hl
    have hh := multiple_size hΔ (n+2)
    exact ⟨hl.1.trans (Nat.add_le_add_right hh.1.le _),
      hl.2.trans (Nat.add_le_add_right hh.2 _)⟩

end Recurrence

variable {K : Type*} [Field K] [DecidableEq K]

def torsionDense (W : Affine K) (ℓ : ℕ) : Run (List K) :=
  let s := Recurrence.loop W ℓ
  ⟨s.val.1.2,s.cost + 3⟩

theorem decode_torsionDense (W : Affine K) (ℓ : ℕ) :
    Dense.decode (torsionDense W ℓ).val = torsion W ℓ :=
  congrArg Coord.den (Recurrence.decode_loop W ℓ).1

theorem length_torsionDense {W : Affine K} (hΔ : W.Δ ≠ 0) (ℓ : ℕ) :
    (torsionDense W ℓ).val.length ≤ ℓ^2+1 :=
  (Recurrence.short_loop hΔ ℓ).1.2

end ECSolve.Count
