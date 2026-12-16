import ECSolve.PaperUniformizerLiftMul

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset TraceRead ECIdentity Uniqueness
variable (B : Presentation) (N M : ℕ) {q : ℕ}

abbrev Buffer := ℕ → Word

def save (M : ℕ) (f : Buffer) : Buffer :=
  let t := Vector.ofFn fun i : Fin (M+1) => f i.val
  fun i => if hi : i < M+1 then t[i] else 0

theorem save_get (f : Buffer) {i : ℕ} (hi : i < M+1) : save M f i = f i := by
  simp only [save,dite_eq_left hi,Vector.getElem_ofFn]

noncomputable def readJet (x : Buffer) : Jet (RingAt B N) M :=
  cut _ M (PowerSeries.mk fun i => value B N (x i))

theorem read_save (x : Buffer) : readJet B N M (save M x) = readJet B N M x := by
  apply (cut_eq ..).mpr
  intro i hi
  simp only [PowerSeries.coeff_mk,save_get M x hi]

def const (x : Word) : Buffer := fun i => if i = 0 then x else 0
def unit : Buffer := const one

theorem const_eq (x : Word) :
    readJet B N M (const x) = cut _ M (PowerSeries.C (value B N x)) := by
  apply (cut_eq ..).mpr
  intro i _
  by_cases hi : i = 0 <;> simp [PowerSeries.coeff_C,const,hi,zero_value]

theorem unit_eq : readJet B N M unit = 1 := by
  rw [unit,const_eq,show value B N one = 1 from one_value B N,map_one,map_one]

def addJet (d q M : ℕ) (x y : Buffer) := save M fun i => plus d q (x i) (y i)
def negJet (d q M : ℕ) (x : Buffer) := save M fun i => neg d q (x i)

def fold (d q : ℕ) (f : ℕ → Word) : ℕ → Word
  | 0 => 0
  | n+1 => plus d q (fold d q f n) (f n)

def mulJet (q M : ℕ) (x y : Buffer) := save M fun i =>
  fold B.degree q (fun j => mul B q (x j) (y (i-j))) (i+1)

def liftJet (q e M : ℕ) (x : ℕ → B.K) := save M fun i => liftWord B q e (x i)

variable (hq : q = precision B N)
include hq

theorem addJet_eq (x y : Buffer) :
    readJet B N M (addJet B.degree q M x y) = readJet B N M x + readJet B N M y := by
  rw [addJet,read_save]
  unfold readJet
  rw [← map_add]
  apply (cut_eq ..).mpr
  intro i _
  simp only [map_add,PowerSeries.coeff_mk,plus_value B N hq]

theorem negJet_eq (x : Buffer) :
    readJet B N M (negJet B.degree q M x) = -readJet B N M x := by
  rw [negJet,read_save]
  unfold readJet
  rw [← map_neg]
  apply (cut_eq ..).mpr
  intro i _
  simp only [map_neg,PowerSeries.coeff_mk,neg_value B N hq]

theorem fold_eq (f : ℕ → Word) (n : ℕ) :
    value B N (fold B.degree q f n) = ∑ i ∈ range n, value B N (f i) := by
  induction n with
  | zero => simp [fold,zero_value]
  | succ n ih => rw [fold,plus_value B N hq,ih,sum_range_succ]

theorem mulJet_eq (x y : Buffer) :
    readJet B N M (mulJet B q M x y) = readJet B N M x * readJet B N M y := by
  rw [mulJet,read_save]
  unfold readJet
  rw [← map_mul]
  apply (cut_eq ..).mpr
  intro i _
  rw [PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => value B N (x j)*value B N (y k)) i]
  simp only [fold_eq B N hq,mul_value B N hq]

theorem liftJet_eq (x : ℕ → B.K) {V : (PowerSeries B.K)ˣ}
    (hx : ∀ i < M+1, x i = PowerSeries.coeff i V.val) :
    readJet B N M (liftJet B q (B.p^(height B N)) M x) = (unitJet B N M V).val := by
  rw [liftJet,read_save]
  change _ = cut _ M (series B N V.val)
  apply (cut_eq ..).mpr
  intro i hi
  rw [PowerSeries.coeff_mk,lift_value B N hq,hx i hi,series,PowerSeries.coeff_mk]

def powJet (q M : ℕ) (x : Buffer) : ℕ → ℕ → Buffer
  | 0,_ => unit
  | b+1,n =>
    let u := powJet q M x b (n/2)
    let z := mulJet B q M u u
    if n%2 = 0 then z else mulJet B q M z x

theorem powJet_eq (x : Buffer) (b n : ℕ) (hn : n < 2^b) :
    readJet B N M (powJet B q M x b n) = readJet B N M x ^ n := by
  induction b generalizing n with
  | zero =>
    rw [pow_zero] at hn
    rw [show n = 0 by omega,pow_zero]
    exact unit_eq B N M
  | succ b ih =>
    rw [pow_succ] at hn
    have h := ih (n/2) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hn)
    rw [powJet]
    dsimp only
    split
    · rw [mulJet_eq B N M hq,h,← pow_add]
      congr 1; omega
    · rw [mulJet_eq B N M hq,mulJet_eq B N M hq,h,← pow_add,← pow_succ]
      congr 1; omega

end ECSolve.ShortBox.Teich.RAM
