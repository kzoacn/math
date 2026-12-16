import ECSolve.PaperSelect

namespace ECSolve.ShortBox.Residual
open Elimination Selection Matrix WeightBounds
variable {N k B : ℕ}
abbrev Col (N : ℕ) := Option (Fin N)
def get (j : Col N) : Row N →ₗ[ℚ] ℚ :=
  match j with
  | none => LinearMap.snd _ _ _
  | some i => (LinearMap.proj i).comp (LinearMap.fst _ _ _)

def mat (R : Fin k → Row N) (C : Fin k → Col N) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun i j => get (C j) (R i)

def Small (B : ℕ) (x : Row N) := ∀ j : Col N, ∃ a : ℤ, a.natAbs ≤ B ∧ get j x = a

structure State (B : ℕ) (R : Fin k → Row N) (C : Fin k → Col N)
    (xs : List (Tagged N)) : Prop where
  det : (mat R C).det ≠ 0
  small : ∀ i, Small B (R i)
  orig : ∀ r ∈ xs, Small B r.1
  zero : ∀ r ∈ xs, ∀ j, get (C j) r.2 = 0
  agree : ∀ L : Row N →ₗ[ℚ] ℚ, (∀ i, L (R i) = 0) → ∀ r ∈ xs, L r.1 = L r.2

variable {R : Fin k → Row N} {C : Fin k → Col N} {xs : List (Tagged N)}

theorem border (h : State B R C xs) (r : Tagged N) (hr : r ∈ xs) (j : Col N) :
    (mat (Fin.cons r.1 R) (Fin.cons j C)).det = get j r.2 * (mat R C).det := by
  let D : Fin (k+1) → Col N := Fin.cons j C
  let M := mat (Fin.cons r.1 R) D
  let f (x : Row N) := fun i => get (D i) x
  let L : Row N →ₗ[ℚ] ℚ := {
    toFun := fun x => (M.updateRow 0 (f x)).det
    map_add' := by
      intro x y
      rw [show f (x+y) = f x + f y by ext; simp [f],det_updateRow_add]
    map_smul' := by
      intro a x
      rw [show f (a • x) = a • f x by ext; simp [f],det_updateRow_smul]
      rfl }
  have hz (i : Fin k) : L (R i) = 0 := by
    change (M.updateRow 0 (f (R i))).det = 0
    rw [show f (R i) = M i.succ by ext; simp [M,mat,f]]
    exact det_updateRow_eq_zero (Fin.succ_ne_zero i)
  have he := h.agree L hz r hr
  change (M.updateRow 0 (f r.1)).det = (M.updateRow 0 (f r.2)).det at he
  rw [show f r.1 = M 0 by ext; simp [M,mat,f],updateRow_eq_self] at he
  change M.det = _
  rw [he,det_succ_row_zero,Fin.sum_univ_succ]
  have hm : (M.updateRow 0 (f r.2)).submatrix Fin.succ Fin.succ = mat R C := by
    ext i l
    simp [M,mat,D,Matrix.updateRow_apply]
  simp [Fin.succAbove_zero,hm,f,D,h.zero r hr]

theorem advance (h : State B R C xs) (i : Fin N) (p : Tagged N)
    (hp : p ∈ xs) (hn : p.2.1 i ≠ 0) :
    State B (Fin.cons p.1 R) (Fin.cons (some i) C) (xs.map (reduce i p)) := by
  constructor
  · rw [border h _ hp]
    exact mul_ne_zero hn h.det
  · intro a
    cases a using Fin.cases with
    | zero => simpa using h.orig p hp
    | succ a => simpa using h.small a
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact h.orig s hs
  · intro r hr j
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    cases j using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      change (Elimination.erase i p.2 s.2).1 i = 0
      simp [Elimination.erase,div_mul_cancel₀ _ hn]
    | succ a =>
      rw [Fin.cons_succ]
      exact (erase_eq _ _ _ _ (h.zero p hp a)).trans (h.zero s hs a)
  · intro L hl r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    have hh := h.agree L (fun a => by simpa using hl a.succ)
    have he : L p.2 = 0 := (hh p hp).symm.trans (by simpa using hl 0)
    exact (hh s hs).trans (erase_eq _ _ _ _ he).symm

def cap (N B : ℕ) := ((N+1)*B)^(N+1)

theorem small_det (h : ∀ i, Small B (R i)) (C : Fin k → Col N)
    (hk : k ≤ N+1) (hb : 0 < B) :
    ∃ d : ℤ, d.natAbs ≤ cap N B ∧ (mat R C).det = d := by
  choose a ha he using fun i j => h i (C j)
  let M := Matrix.of a
  refine ⟨M.det,det_bound M ha (by simpa) (by positivity),?_⟩
  rw [Int.cast_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => he i j)

def Sized (B : ℕ) (x : ℚ) := x.num.natAbs ≤ B ∧ x.den ≤ B

theorem residual (h : State B R C xs) (hk : k ≤ N) (hb : 0 < B)
    (r : Tagged N) (hr : r ∈ xs) (j : Col N) : Sized (cap N B) (get j r.2) := by
  obtain ⟨d,hd,he⟩ := small_det h.small C (by omega) hb
  have hs : ∀ i, Small B ((Fin.cons r.1 R : Fin (k+1) → Row N) i) := by
    intro i
    cases i using Fin.cases with
    | zero => simpa using h.orig r hr
    | succ i => simpa using h.small i
  obtain ⟨w,hw,hw'⟩ := small_det hs (Fin.cons j C) (by omega) hb
  have hn : (d:ℚ) ≠ 0 := he ▸ h.det
  have hd' : d ≠ 0 := by exact_mod_cast hn
  have eq : get j r.2 = (w:ℚ)/d := by
    rw [eq_div_iff hn,← he,← border h _ hr,hw']
  unfold Sized
  rw [eq,← Rat.divInt_eq_div,Rat.num_divInt,Rat.den_divInt,ite_eq_right hd']
  constructor
  · refine (Int.natAbs_ediv_le_natAbs _ _).trans ?_
    rcases lt_or_gt_of_ne hd' with hh|hh
    · simpa [Int.sign_eq_neg_one_of_neg hh] using hw
    · simpa [Int.sign_eq_one_of_pos hh] using hw
  · exact (Nat.div_le_self _ _).trans hd

/-- Every forward call, including both the selection and final solving passes. -/
inductive Safe : ℕ → List (Fin N) → List (Row N) → Prop
  | stop {b xs} (h : ∀ x ∈ xs, ∀ j, Sized b (get j x)) : Safe b [] xs
  | pass {b i is xs} (h : ∀ x ∈ xs, ∀ j, Sized b (get j x))
      (next : ∀ p ∈ xs, p.1 i ≠ 0 → Safe b is (xs.map (Elimination.erase i p)))
      (skip : Safe b is xs) : Safe b (i::is) xs

theorem safe (cols : List (Fin N)) (h : State B R C xs) (hk : k+cols.length ≤ N)
    (hb : 0 < B) : Safe (cap N B) cols (xs.map Prod.snd) := by
  induction cols generalizing k xs with
  | nil =>
    constructor
    intro r hr j
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact residual h (by omega) hb s hs j
  | cons i is ih =>
    rw [List.length_cons] at hk
    constructor
    · intro r hr j
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      exact residual h (by omega) hb s hs j
    · intro p hp hn
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
      simpa only [List.map_map,Function.comp_def,reduce] using
        ih (advance h i s hs hn) (by omega)
    · exact ih h (by omega)

theorem forward {ys : List (Row N)} (h : ∀ y ∈ ys, Small B y) (hb : 0 < B) :
    Safe (cap N B) (List.finRange N) ys := by
  let xs := ys.map fun y => (y,y)
  have st : State B (Fin.elim0 : Fin 0 → Row N) Fin.elim0 xs := by
    constructor
    · simp
    · intro i; exact Fin.elim0 i
    · intro r hr
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      exact h s hs
    · intro _ _ i; exact Fin.elim0 i
    · intro _ _ r hr
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      rfl
  simpa [xs,Function.comp_def] using safe (List.finRange N) st (by simp) hb

theorem system_safe (A n H : ℕ) (hh : cutoff A (n+1) ≤ H) :
    Safe (cap (H+1) (WeightBounds.entries H (n+1))) (List.finRange (H+1))
      (Selection.system A H n) := by
  have hb : 0 < WeightBounds.entries H (n+1) := by unfold WeightBounds.entries; positivity
  refine forward ?_ hb
  intro r hr j
  obtain ⟨he,h⟩ := Selection.integral n hh r hr
  cases j with
  | none =>
    refine ⟨1,hb,?_⟩
    change r.2 = _
    simp [he]
  | some j =>
    obtain ⟨a,ha,hj⟩ := h j
    refine ⟨a,ha,?_⟩
    change r.1 j = _
    simp [hj]

theorem cap_bits (H m : ℕ) :
    cap (H+1) (WeightBounds.entries H m) ≤
      2^((H+2 + ((2*H+1)*m + (2*H+1)*m))*(H+2)) := by
  have he : (2*H+1)^m ≤ 2^((2*H+1)*m) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  rw [pow_mul,pow_add 2 (H+2),pow_add 2 ((2*H+1)*m)]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul he he)) _

theorem pick_eq (i : Fin N) (ys : List (Tagged N)) :
    pivot i (ys.map Prod.snd) = (pick i ys).map Prod.snd := by
  simp [pivot,pick,List.find?_map]

theorem next_pick {b : ℕ} {i : Fin N} {is : List (Fin N)}
    (h : Safe b (i::is) (xs.map Prod.snd)) (p : Tagged N) (hp : pick i xs = some p) :
    Safe b is ((xs.map (reduce i p)).map Prod.snd) := by
  cases h with
  | pass _ next _ =>
    have hm : p ∈ xs := List.mem_of_find?_eq_some hp
    have hn : p.2.1 i ≠ 0 := by simpa using List.find?_some hp
    simpa only [List.map_map,Function.comp_def,reduce] using
      next p.2 (List.mem_map.mpr ⟨p,hm,rfl⟩) hn

end ECSolve.ShortBox.Residual
