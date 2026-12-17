import ECSolve.PaperResidual
import ECSolve.PaperSelectedBounds

namespace ECSolve.ShortBox.Arithmetic
open Residual Elimination Selection WeightBounds
variable {a b N : ℕ} {x y : ℚ}

def Fits (a : ℕ) (x : ℚ) := Sized (2^a) x

theorem mono (h : Fits a x) (ha : a ≤ b) : Fits b x :=
  let he := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  ⟨h.1.trans he,h.2.trans he⟩

theorem frac {w d : ℤ} (hw : w.natAbs ≤ 2^a) (hd : d.natAbs ≤ 2^a) :
    Fits a (Rat.divInt w d) := by
  by_cases e : d = 0
  · simp [e,Fits,Sized]
    exact Nat.one_le_pow _ _ (by decide)
  unfold Fits Sized
  rw [Rat.num_divInt,Rat.den_divInt,ite_eq_right e]
  constructor
  · refine (Int.natAbs_ediv_le_natAbs _ _).trans ?_
    rcases lt_or_gt_of_ne e with hh|hh
    · simpa [Int.sign_eq_neg_one_of_neg hh] using hw
    · simpa [Int.sign_eq_one_of_pos hh] using hw
  · exact (Nat.div_le_self _ _).trans hd

theorem times {u v : ℤ} (hu : u.natAbs ≤ 2^a) (hv : v.natAbs ≤ 2^b) :
    (u*v).natAbs ≤ 2^(a+b) := by
  rw [Int.natAbs_mul,pow_add]
  exact Nat.mul_le_mul hu hv

theorem mult (hx : Fits a x) (hy : Fits b y) : Fits (a+b) (x*y) := by
  rw [← Rat.num_divInt_den x,← Rat.num_divInt_den y,Rat.divInt_mul_divInt]
  exact frac (times hx.1 hy.1) (times (u := x.den) (v := y.den) hx.2 hy.2)

theorem divide (hx : Fits a x) (hy : Fits b y) : Fits (a+b) (x/y) := by
  rw [← Rat.num_divInt_den x,← Rat.num_divInt_den y,Rat.divInt_div_divInt]
  exact frac (times (v := y.den) hx.1 hy.2) (times (u := x.den) hx.2 hy.1)

theorem plus (hx : Fits a x) (hy : Fits b y) : Fits (a+b+1) (x+y) := by
  rw [← Rat.num_divInt_den x,← Rat.num_divInt_den y,Rat.divInt_add_divInt _ _
    (by exact_mod_cast x.den_ne_zero) (by exact_mod_cast y.den_ne_zero)]
  apply frac
  · rw [pow_succ,mul_two]
    apply (Int.natAbs_add_le _ _).trans
    exact Nat.add_le_add (times (v := y.den) hx.1 hy.2)
      (by rw [add_comm a b]; exact times (v := x.den) hy.1 hx.2)
  · exact (times (u := x.den) (v := y.den) hx.2 hy.2).trans
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem minus (hx : Fits a x) (hy : Fits b y) : Fits (a+b+1) (x-y) := by
  rw [sub_eq_add_neg]
  apply plus hx
  simpa [Fits,Sized] using hy

theorem partial_dot (p : Row N) (z : Answer N) (hp : ∀ j, Fits a (p.1 j))
    (hz : ∀ j, Fits b (z j)) (s : Finset (Fin N)) :
    Fits (s.card*(b+a+1)) (∑ j ∈ s, z j * p.1 j) := by
  induction s using Finset.induction_on with
  | empty => simp [Fits,Sized]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,add_mul,one_mul]
    exact mono (plus (mult (hz i) (hp i)) ih) (by omega)

/-- Any row list visited while processing columns in order. -/
inductive Visit : List (Fin N) → List (Row N) → List (Row N) → Prop
  | here {cols xs} : Visit cols xs xs
  | skip {i is xs ys} : Visit is xs ys → Visit (i::is) xs ys
  | step {i is xs ys p} : p ∈ xs → p.1 i ≠ 0 →
      Visit is (xs.map (Elimination.erase i p)) ys → Visit (i::is) xs ys

theorem visit_bound {cols : List (Fin N)} {xs ys : List (Row N)}
    (h : Visit cols xs ys) (he : Safe a cols xs) :
    ∀ r ∈ ys, ∀ j, Sized a (get j r) := by
  induction h with
  | here => cases he with
    | stop h => exact h
    | pass h _ _ => exact h
  | skip _ ih => cases he with
    | pass _ _ h => exact ih h
  | step hp hn _ ih => cases he with
    | pass _ next _ => exact ih (next _ hp hn)

def width (H m : ℕ) := (H+2 + ((2*H+1)*m + (2*H+1)*m))*(H+2)

theorem rows {A n H : ℕ} {ys : List (Row (H+1))}
    (hh : cutoff A (n+1) ≤ H)
    (h : Visit (List.finRange _) (system A H n) ys) (p : Row (H+1)) (hp : p ∈ ys)
    (j : Col (H+1)) : Fits (width H (n+1)) (get j p) := by
  have hb := visit_bound h (system_safe A n H hh) p hp j
  exact ⟨hb.1.trans (cap_bits _ _),hb.2.trans (cap_bits _ _)⟩

theorem forward_ops {A n H : ℕ} {ys : List (Row (H+1))}
    (hh : cutoff A (n+1) ≤ H)
    (h : Visit (List.finRange _) (system A H n) ys)
    (p r : Row (H+1)) (hp : p ∈ ys) (hr : r ∈ ys) (i : Fin (H+1)) (j : Col (H+1)) :
    let a := width H (n+1)
    let t := r.1 i / p.1 i
    Fits (2*a) t ∧ Fits (3*a) (t * get j p) ∧
      Fits (4*a+1) (get j (Elimination.erase i p r)) := by
  intro a t
  have ht : Fits (a+a) t := divide (rows hh h r hr (some i)) (rows hh h p hp (some i))
  have hm := mult ht (rows hh h p hp j)
  refine ⟨mono ht (by omega),mono hm (by omega),?_⟩
  simp only [Elimination.erase,freeze_eq,map_sub,map_smul,smul_eq_mul]
  exact mono (minus (rows hh h r hr j) hm) (by omega)

theorem backward_ops (A n : ℕ) :
    let H := cutoff A (n+1)
    let a := width H (n+1)
    let b := bits H (n+1)
    let d := (H+1)*(b+a+1)
    let xs := system A H n
    ∀ ys, Visit (List.finRange _) xs ys → ∀ p ∈ ys,
      ∀ z ∈ answers (List.finRange _) xs, ∀ i : Fin (H+1),
        (∀ s : Finset (Fin (H+1)), Fits d (∑ j ∈ s, z j * p.1 j)) ∧
        Fits (d+a+1) (eval z p) ∧ Fits (d+2*a+1) (eval z p / p.1 i) ∧
        Fits (b+d+2*a+2) (z i - eval z p / p.1 i) := by
  intro H a b d xs ys h p hp z hz i
  have hr := rows le_rfl h p hp
  have hc (j) : Fits a (p.1 j) := hr (some j)
  have ha (j) : Fits b (z j) := back_substitution A n z hz j
  have hs (s : Finset (Fin (H+1))) : Fits d (∑ j ∈ s, z j * p.1 j) := by
    apply mono (partial_dot p z hc ha s)
    exact Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ s)
  have he : Fits (d+a+1) (eval z p) := minus (hs Finset.univ) (hr none)
  have ht := divide he (hc i)
  exact ⟨hs,he,mono ht (by omega),mono (minus (ha i) ht) (by omega)⟩

end ECSolve.ShortBox.Arithmetic
