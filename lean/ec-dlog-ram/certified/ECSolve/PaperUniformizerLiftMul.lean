import ECSolve.PaperUniformizerLiftRAM

namespace ECSolve.ShortBox.Teich.RAM
open Primary Polynomial Finset TraceRead TraceCRT.BinaryTwo.Synthetic
variable (B : Presentation) (N : ℕ) {q : ℕ}

def one : Word := fun i => if i = 0 then 1 else 0

def loop (q : ℕ) (x y : Word) : ℕ → Word
  | 0 => 0
  | n+1 => step B q (x (B.degree-(n+1))) (loop q x y n) y

def mul (q : ℕ) (x y : Word) := loop B q x y B.degree

theorem polyAt_succ (n : ℕ) (x : Word) :
    polyAt (n+1) x = X * polyAt n (fun i => x (i+1)) + C (x 0) := by
  simp only [polyAt,sum_range_succ',pow_zero,mul_one,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_succ]; ring

variable (hq : q = precision B N)
include hq

theorem loop_value (x y : Word) (n : ℕ) (hn : n ≤ B.degree) :
    value B N (loop B q x y n) =
      proj B N (polyAt n (fun i => x (B.degree-n+i))) * value B N y := by
  induction n with
  | zero => simp [loop,zero_value,polyAt]
  | succ n ih =>
    rw [loop,step_value B N hq,ih (by omega),polyAt_succ]
    simp only [map_add,map_mul,Nat.add_zero]
    have he : (fun i => x (B.degree-(n+1)+(i+1))) = fun i => x (B.degree-n+i) :=
      funext fun i => by congr 1; omega
    rw [he]
    ring

theorem mul_value (x y : Word) : value B N (mul B q x y) = value B N x * value B N y := by
  unfold mul
  rw [loop_value B N hq x y B.degree le_rfl]
  simp [value,decode]

def pow (q : ℕ) (x : Word) : ℕ → ℕ → Word
  | 0,_ => one
  | b+1,k =>
    let u := pow q x b (k/2)
    let z := mul B q u u
    if k%2 = 0 then z else mul B q z x

theorem pow_value (x : Word) (b k : ℕ) (hk : k < 2^b) :
    value B N (pow B q x b k) = value B N x ^ k := by
  induction b generalizing k with
  | zero =>
    rw [pow_zero] at hk
    rw [show k = 0 by omega,pow_zero]
    exact one_value B N
  | succ b ih =>
    rw [pow_succ] at hk
    have h := ih (k/2) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hk)
    rw [pow]
    dsimp only
    split
    · rw [mul_value B N hq,h,← pow_add]
      congr 1; omega
    · rw [mul_value B N hq,mul_value B N hq,h,← pow_add,← pow_succ]
      congr 1; omega

def raw (x : B.K) : Word :=
  fun i => if hi : i < B.degree then (x.coeffs ⟨i,hi⟩).val else 0

omit hq in
theorem decode_raw (x : B.K) :
    decode B (raw B x) = integer (poly (List.ofFn x.coeffs)) := by
  ext i
  rw [coeff_decode,integer_coeff,coeff_poly,List.getElem?_ofFn]
  by_cases hi : i < B.degree <;> simp [hi,raw]

def liftWord (q e : ℕ) (x : B.K) :=
  pow B q (raw B x) (e.log2+1) e

theorem lift_value (x : B.K) :
    value B N (liftWord B q (B.p^(height B N)) x) = lift B N x := by
  rw [liftWord,pow_value B N hq _ _ _ Nat.lt_log2_self,value,decode_raw,
    ← digit_proj B N x,digit,compact_proj,fast_proj]

def canonical (d q : ℕ) (x : Word) := store d q x

theorem canonical_eq (x : Word) :
    decode B (canonical B.degree q x) = reprPoly B N (value B N x) := by
  rw [value,repr_proj]
  exact decode_store B N hq x _ (decode_lt ..) fun i hi => by simp [coeff_decode,hi]

end ECSolve.ShortBox.Teich.RAM
