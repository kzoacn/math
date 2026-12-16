import ECSolve.PaperSphereCallsCRT
import ECSolve.PaperLLLAssembleRate
namespace ECSolve.ShortBox.Window
open Gaussian.Gram Gaussian.Gram.RatForm Integral Finset
open ECIdentity.ShortWindow
variable {l h m n d H K N : ℕ}

theorem rb_int {z : ℤ} (hz : z.natAbs ≤ 2^H) : RatBound (z:ℚ) H := by
  constructor
  · simpa using hz
  · simpa using (one_le_pow₀ (n := H) (by decide : 1 ≤ (2:ℕ)))

theorem rb_one : RatBound 1 0 := by constructor <;> decide
theorem rb_half : RatBound (1/2) 1 := by
  simpa using LLL.rb_div rb_one (LLL.rb_nat (H:=1) (n:=2) (by decide))

theorem join_height {S : Squares l N} {T : Squares l m} (hs : S.Height H) (ht : T.Height K) :
    (join S T).Height (H+K) := by
  constructor
  · intro i
    cases i using Fin.addCases <;> simp only [join,Fin.append_left,Fin.append_right]
    · exact (hs.weight _).mono (by omega)
    · exact (ht.weight _).mono (by omega)
  intro i
  cases i using Fin.addCases <;> simp only [join,Fin.append_left,Fin.append_right]
  · exact (hs.form _).mono (by omega)
  · exact (ht.form _).mono (by omega)

theorem pad_height {x : Row l m} (hx : ∀ i, (x i).Height H) (I : Finset (Fin m)) (j : Fin (m+m)) :
    (pad I x j).Height H := by
  cases j using Fin.addCases <;> simp only [pad,Fin.append_left,Fin.append_right]
  · split
    · apply hx
    · exact Aff.Height.const (LLL.rb_zero _)
  exact Aff.Height.const (LLL.rb_zero _)

def LeafSmall (H : ℕ) : {n : ℕ} → Tree m n → Prop
  | _,.point y => ∀ i, (y i).natAbs ≤ 2^(H+H+H)
  | _,.step _ _ t => LeafSmall H t

theorem compiled_small (hH : 32 ≤ H) (hm : m ≤ H) (e : ℕ) (he : e ≤ H)
    (i : (Expansion.expand (build ℂ m n e)).ι)
    (hi : i ∈ (Expansion.expand (build ℂ m n e)).indices) :
    LeafSmall H (compile n e i) := by
  induction n generalizing e with
  | zero =>
    change Vec m at i
    change i ∈ terminalPoints (Fin m) ((m:ℤ)*(2^e)^2) at hi
    have hu := (mem_terminal.mp hi).2
    intro j
    have hx := (single_le_sum (f:=fun k => (i k)^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans hu
    have hh : (i j).natAbs^2 ≤ m*(2^e)^2 := by
      rw [← Int.ofNat_le,← Int.natAbs_pow,Int.natAbs_of_nonneg (sq_nonneg _)]
      exact_mod_cast hx
    refine (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (hh.trans ?_)
    rw [← pow_mul,add_assoc,pow_add]
    exact Nat.mul_le_mul (hm.trans Nat.lt_two_pow_self.le)
      (Nat.pow_le_pow_right (by decide) (by omega))
  | succ n ih =>
    exact ih (advance e) (by unfold advance rootExp; omega) i.2.2
      (mem_product.mp (mem_sigma.mp hi).2).2

theorem rows_height (hH : 32 ≤ H) {e : ℕ} (he : e ≤ H)
    {T : Tree m n} (ht : LeafSmall H T) {x : Row l m} (hx : ∀ i, (x i).Height H)
    {z : Path l m n} (hz : ∀ i j, ((z i).1 j).Height H ∧ ((z i).2 j).Height H) :
    ∀ i j, (rows T e x z i j).Height (8*H+4) := by
  induction T generalizing x e with
  | point y =>
    intro i j
    rw [rows]
    apply pad_height
    intro u
    exact ((hx u).add (Aff.Height.const (LLL.rb_neg (rb_int (ht u))))).mono (by omega)
  | step I J T ih =>
    intro i j
    rw [rows]
    cases i using Fin.cases
    · erw [Fin.cons_zero]
      exact (pad_height hx _ j).mono (by omega)
    next i =>
      erw [Fin.cons_succ]
      cases i using Fin.cases
      · erw [Fin.cons_zero]
        have hr : RatBound (radix e:ℚ) H :=
          LLL.rb_nat (Nat.pow_le_pow_right (by decide) (by unfold rootExp; omega))
        cases j using Fin.addCases <;> simp only [remRow,Fin.append_left,Fin.append_right]
        · rename_i u
          rw [sq]
          exact (((hx u).add ((hz 0 u).1.scale (LLL.rb_neg ((hr.mul hr).add rb_one)))).add
            ((hz 0 u).2.scale (LLL.rb_neg hr))).mono (by omega)
        · exact ((hz 0 _).2).mono (by omega)
      next i =>
        erw [Fin.cons_succ]
        apply ih (by unfold advance rootExp; omega) ht _ (fun i j => hz i.succ j)
        intro u
        split
        · exact hx _
        · exact (hz 0 _).1


theorem row_squares_height (a : Fin h → Damping.Axis) (R : Fin h → Row l m)
    {s : ℕ} (hs : s ≤ 2^H) (ha : ∀ i, (a i).period h ≤ 2^H)
    (hr : ∀ i j, (R i j).Height K) : (rowSquares a R s).Height (H+H+K) := by
  constructor
  · intro i
    exact (LLL.rb_div (LLL.rb_nat hs) (LLL.rb_nat
      (((a _).width_le _).trans (ha _)))).mono (by omega)
  · intro i
    exact (hr _ _).mono (by omega)

theorem row_phase_height (a : Fin h → Damping.Axis) (R : Fin h → Row l m)
    (i : Damping.Frequency a) (ha : ∀ j, (a j).period h ≤ 2^H)
    (hr : ∀ j k, (R j k).Height K) :
    (rowPhase a R i).Height ((H+H+(K+K+(K+K)+1+1)*m+1)*h) := by
  apply Quad.Height.sum
  intro j
  apply Quad.Height.scale
  · exact Quad.Height.sum fun k => Quad.Height.product (hr j k) (hr j k)
  · exact LLL.rb_div (LLL.rb_nat ((ZMod.val_lt (i j)).le.trans (ha j))) (LLL.rb_nat (ha j))

structure Modes.Height (F : Modes d l) (H : ℕ) : Prop where
  X : ∀ i, (F.X i).Height H
  Y : ∀ i, (F.Y i).Height H
  j : ∀ i, (F.j i).Height H
  k : ∀ i, (F.k i).Height H

theorem mode_squares_height {F : Modes d l} (h : F.Height H)
    {ε D : ℚ} (he : RatBound ε H) (hd : RatBound D H) :
    (F.squares ε D).Height (H+H+2) := by
  constructor
  · intro i
    cases i using Fin.addCases <;> simp only [Modes.squares,Fin.append_left,Fin.append_right]
    · exact he.mono (by omega)
    · rw [sq]; exact (LLL.rb_div rb_one (hd.mul hd)).mono (by omega)
  · intro i
    cases i using Fin.addCases <;> simp only [Modes.squares,Fin.append_left,Fin.append_right]
    · exact (h.X _).mono (by omega)
    · exact ((h.j _).add (Aff.Height.const rb_half)).mono (by omega)

theorem mode_phase_height {F : Modes d l} (h : F.Height H)
    {D : ℚ} (hd : RatBound D H) {M : ℕ} (hm : M ≤ 2^H) (b : Fin d → Bool) :
    (F.phase D M b).Height ((10*H+8)*d) := by
  have he (i : Fin d) : (if b i then F.Y i else F.X i).Height H := by
    split
    · exact h.Y i
    · exact h.X i
  have hp (i : Fin d) := Quad.Height.product ((h.j i).add (Aff.Height.const rb_half))
    (((he i).scale (LLL.rb_div rb_one hd)).add
      ((h.k i).scale (LLL.rb_div rb_one (LLL.rb_nat hm))))
  exact (Quad.Height.sum hp).mono (Nat.mul_le_mul_right _ (by omega))

end ECSolve.ShortBox.Window
