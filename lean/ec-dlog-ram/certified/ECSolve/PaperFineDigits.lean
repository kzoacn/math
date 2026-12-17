import ECSolve.PaperRequestLog

/-! Use distinct word lengths for endpoints and query variables (§3.3).
All query columns are built at the fine radix. The endpoint schedule
retains its original length and quotient multipliers. -/
namespace ECSolve.FineDigits
open ECIdentity Digits Finset
variable {B a Y d : ℕ}

def coeff (B a m : ℕ) (i : Fin a) : ℕ :=
  if hm : m+1 < 2*B^a then
    (digits B a (m/2) (by omega) i).val +
      (digits B a (m-m/2) (by omega) i).val
  else 0

theorem small {w : Word Y d} {m u : ℕ} (hw : Admissible w m u)
    (h : Y^d ≤ B^a) (hy : 1 < Y) : m+1 < 2*B^a := by
  have he (j) : endpoint w j < B^a := (cut_le w j).trans_lt ((number_lt w).trans_le h)
  rcases hw with ⟨j,rfl,rfl⟩ | ⟨j,rfl,rfl⟩ | ⟨j,hj,rfl,rfl⟩
  · have := he j; omega
  · have := he j; have := he (j+1); omega
  · have := (Nat.pow_lt_pow_right hy hj).trans_le h
    omega

theorem expand_coeff {m : ℕ} (hm : m+1 < 2*B^a) : expand B (coeff B a m) = m := by
  simp only [expand,coeff,dite_eq_left hm,add_mul,sum_add_distrib,← number_sum,number_digits]
  omega

theorem coeff_bound (B a m : ℕ) (i : Fin a) : coeff B a m i ≤ 2*B := by
  unfold coeff
  split
  next h =>
    have := (digits B a (m/2) (by omega) i).isLt
    have := (digits B a (m-m/2) (by omega) i).isLt
    omega
  · omega

def forms (B : ℕ) (ha : 0 < a) (h : Col a → ℕ) : Pullback.Forms B a :=
  fun m u z => adjust (first ha) h (coords ha (coeff B a m) u z)

theorem represents (ha : 0 < a) (hb : 0 < B) (hy : 1 < Y)
    (cap : Y^d ≤ B^a) {h : Col a → ℕ} (hr : h (first ha) = 0)
    (hh : ∀ i, h i ≤ 6*a+2) {w : Word Y d} {m u : ℕ} (hw : Admissible w m u) :
    Represents ha h m u (forms B ha h m u) := by
  have ht (z : Word B a) (i : Col a) :
      |forms B ha h m u z i| ≤ (envelope B a (first ha) i : ℤ) :=
    adjust_bound (coords_bound ha (coeff_bound B a m) (admissible_digits hw).1 z) hh i
  refine ⟨adjust_affine _ _ (coords_affine _ _ _),ht,fun z =>
    norm_bound hb column_count.le (ht z),fun z => ?_⟩
  rw [forms,compensated_index _ _ _ _ _ z hr,expand_coeff (small hw cap hy)]
  ext <;> simp

open Pullback
attribute [local instance] Pullback.colOrder

variable {D R : Type*} [AddCommGroup D] [CommRing R]

def term (w : Word Y d) (F : (Col a → ℤ) → R) (C : ℕ → (Col a → ℤ) → R)
    (v : Forms B a) (z : Word B a) (j : ℕ) : R :=
  let b := piece w j
  (C b.1 (v (Y^b.2) 0 z) * ∏ k ∈ range b.2, C Y (v (Y^k) 0 z)) *
    F (v (endpoint w (j+1) + endpoint w j) 2 z) *
    ∏ i ∈ Telescope.rest (schedule w).length j, F (v (endpoint w i) 1 z)^2

def external (w : Word Y d) (v : Forms B a) (z : Word B a) (j : ℕ) : Label (Col a) → ℤ :=
  let b := piece w j
  ((b.1^2-1) • exponent (v (Y^b.2) 0 z) +
    ∑ k ∈ range b.2, (Y^2-1) • exponent (v (Y^k) 0 z)) +
    exponent (v (endpoint w (j+1) + endpoint w j) 2 z) +
    ∑ i ∈ Telescope.rest (schedule w).length j, (2:ℕ) • exponent (v (endpoint w i) 1 z)

theorem term_eq {w : Word Y d} {ha : 0 < a} {h : Col a → ℕ} {v : Forms B a}
    (hv : ∀ m u, Admissible w m u → Represents ha h m u (v m u))
    (e₁ e₂ : D) (F : D → R) (C : ℕ → D → R)
    (z : Word B a) {j : ℕ} (hj : j < (schedule w).length) :
    let T := combine (shift (columns B a e₁ e₂) (first ha) h)
    term w (F ∘ T) (fun b => C b ∘ T) v z j =
      shortTerm w F C e₁ (number z • e₁ - e₂) j := by
  obtain ⟨h₁,h₂⟩ := quotient_admissible hj
  have mid : Admissible w (endpoint w (j+1) + endpoint w j) 2 :=
    Or.inr (Or.inl ⟨j,rfl,rfl⟩)
  have side (i) : Admissible w (endpoint w i) 1 := Or.inl ⟨i,rfl,rfl⟩
  simp only [term,shortTerm,Function.comp_apply]
  rw [(hv _ _ h₁).apply,zero_smul,add_zero,(hv _ _ mid).apply,add_nsmul,two_nsmul]
  congr 2
  · exact congrArg (_ * ·) (prod_congr rfl fun k hk => by
      rw [(hv _ _ (h₂ k hk)).apply,zero_smul,add_zero])
  · funext i
    rw [(hv _ _ (side i)).apply,one_nsmul]

theorem pull {W : D → R} {t : Col a → D} {U : (Col a → ℤ) → R} (b : Bases W t)
    (hw : ∀ q, W (matrix t q) = (b.J q : R) * U q)
    {r : Col a} (hr : W (t r) = 1) (x₀ : R) (c : ℕ → ℕ → R)
    {C : ℕ → D → R} (hc : ∀ n, Odd n → ∀ x, C n x = regular W (t r) x₀ c n x)
    (hY : Odd Y) (w : Word Y d) (v : Forms B a) (z : Word B a)
    {j : ℕ} (hj : j < (schedule w).length) :
    term w (W ∘ matrix t) (fun n => C n ∘ matrix t) v z j =
      term w U (regular U (basis r) x₀ c) v z j * Pullback.evaluate b.value (external w v z j) := by
  have hq (n : ℕ) (hn : Odd n) (q : Col a → ℤ) :
      C n (matrix t q) = (b.J q : R)^(n^2-1) * regular U (basis r) x₀ c n q := by
    rw [hc _ hn,regular_pullback b hw hr _ _ hn]
  have ho := (piece_bound hj).2.1
  simp only [term,external,Function.comp_apply,hw,hq _ ho,hq _ hY,
    evaluate_add,evaluate_sum,evaluate_nsmul,evaluate_exponent,mul_pow,prod_mul_distrib]
  ring

end ECSolve.FineDigits
