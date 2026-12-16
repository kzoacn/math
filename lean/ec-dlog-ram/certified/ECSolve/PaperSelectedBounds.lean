import ECSolve.PaperConstruct

namespace ECSolve.ShortBox.Selection
open Elimination WeightBounds Finset ECSolve.ShortBox.Theta
variable {N : ℕ}

/-- A solution supported on the nonzero output coordinates is unique. -/
theorem unique_on_support (cols : List (Fin N)) (xs : List (Row N))
    (x y : Answer N) (hx : vanish (eval x) xs) (hy : vanish (eval y) xs)
    (sx : ∀ j, (eliminate cols xs).2 j = 0 → x j = 0)
    (sy : ∀ j, (eliminate cols xs).2 j = 0 → y j = 0) : x = y := by
  induction cols generalizing xs x y with
  | nil => exact funext fun j => (sx j rfl).trans (sy j rfl).symm
  | cons i is ih =>
    cases he : pivot i xs with
    | none =>
      simp only [eliminate,he] at sx sy
      exact ih xs x y hx hy sx sy
    | some p =>
      have hp : p ∈ xs := List.mem_of_find?_eq_some he
      have hn : p.1 i ≠ 0 := by simpa using List.find?_some he
      let cut (z : Answer N) : Answer N := fun j => z j - if i = j then z i else 0
      have ec (z : Answer N) (r : Row N) :
          eval (cut z) r = eval z r - z i * r.1 i := by
        change (∑ j, (z j - if i = j then z i else 0)*r.1 j) - r.2 =
          ((∑ j, z j*r.1 j) - r.2) - _
        simp only [sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true]
        ring
      have vc (z : Answer N) (hz : vanish (eval z) xs) :
          vanish (eval (cut z)) (xs.map (Elimination.erase i p)) := by
        intro r hr
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
        rw [ec,erase_eq _ _ _ _ (hz p hp),hz s hs]
        simp [Elimination.erase,div_mul_cancel₀ _ hn]
      have sc (z : Answer N) (sz : ∀ j, (eliminate (i::is) xs).2 j = 0 → z j = 0)
          (j) (hj : (eliminate is (xs.map (Elimination.erase i p))).2 j = 0) :
          cut z j = 0 := by
        by_cases h : i = j
        · simp [cut,h]
        simp only [cut,ite_eq_right h,sub_zero]
        apply sz
        simp [eliminate,he,correct,h,hj]
      have eq := ih _ _ _ (vc x hx) (vc y hy) (sc x sx) (sc y sy)
      have e := congrArg (fun z => eval z p) eq
      rw [ec,ec,hx p hp,hy p hp] at e
      have ei : x i = y i := mul_right_cancel₀ hn (by linarith)
      funext j
      have ej := congrFun eq j
      simpa [cut,ei] using ej

theorem weights_small (A n : ℕ) :
    let H := cutoff A (n+1)
    ∃ d : ℤ, d ≠ 0 ∧ d.natAbs ≤ 2^bits H (n+1) ∧
      ∀ j, ∃ w : ℤ, w.natAbs ≤ 2^bits H (n+1) ∧ weights A n j = (w:ℚ)/d := by
  intro H
  let x := weights A n
  let a (z : Label A (n+1)) (j : Fin (H+1)) : ℤ :=
    if x j = 0 then 0 else (slice z j).card
  have ha (z j) : (a z j).natAbs ≤ WeightBounds.entries H (n+1) := by
    unfold a
    split
    · simp
    · exact entry z j
  have hc (z) : ∑ j, x j * (a z j:ℚ) = 1 := by
    rw [← weights_correct A n z]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : x j = 0
    · change x j * _ = x j * _
      rw [h,zero_mul,zero_mul]
    · simp only [a,ite_eq_right h,Int.cast_natCast]
      rfl
  obtain ⟨d,hd,hd',w,hw,hw'⟩ :=
    simultaneous a ha (by omega) (by unfold WeightBounds.entries; positivity) x hc
  let y : Answer (H+1) := fun j => if x j = 0 then 0 else (w j:ℚ)/d
  have hy (z : Label A (n+1)) : ∑ j, y j * coeff A z j = 1 := by
    calc
      _ = (∑ j, ((w j:ℚ) * (a z j:ℚ))) / d := by
        rw [Finset.sum_div]
        refine sum_congr rfl fun j _ => ?_
        unfold y a
        split
        · simp
        · rw [Int.cast_natCast,div_mul_eq_mul_div]
          rfl
      _ = 1 := by
        rw [show ∑ j, (w j:ℚ) * (a z j:ℚ) = (d:ℚ) by exact_mod_cast hw' z]
        exact div_self (by exact_mod_cast hd)
  have he := (original (A := A) n le_rfl).1
  have eq : x = y := by
    apply unique_on_support (List.finRange _) (system A H n)
    · exact (Compressed.consistent he le_rfl).solves
    · apply (he _).mpr
      intro z
      exact sub_eq_zero.mpr (hy z)
    · exact fun _ h => h
    · intro j hj
      exact ite_eq_left (show x j = 0 from hj)
  refine ⟨d,hd,hd'.trans (bound_bits _ _),fun j => ?_⟩
  change ∃ w : ℤ, _ ∧ x j = _
  by_cases h : x j = 0
  · exact ⟨0,by simp,by simp [h]⟩
  · exact ⟨w j,(hw j).trans (bound_bits _ _),(congrFun eq j).trans (ite_eq_right h)⟩

theorem rational_size (A n : ℕ) (j : Fin (cutoff A (n+1)+1)) :
    let b := bits (cutoff A (n+1)) (n+1)
    (weights A n j).num.natAbs ≤ 2^b ∧ (weights A n j).den ≤ 2^b := by
  intro b
  obtain ⟨d,hd,hd',hw⟩ := weights_small A n
  obtain ⟨w,hw',he⟩ := hw j
  rw [he,← Rat.divInt_eq_div,Rat.num_divInt,Rat.den_divInt,ite_eq_right hd]
  constructor
  · refine (Int.natAbs_ediv_le_natAbs _ _).trans ?_
    rcases lt_or_gt_of_ne hd with h|h
    · simpa [Int.sign_eq_neg_one_of_neg h] using hw'
    · simpa [Int.sign_eq_one_of_pos h] using hw'
  · exact (Nat.div_le_self _ _).trans hd'

theorem constructed_size (A n : ℕ) :
    let H := cutoff A (n+1)
    let b := bits H (n+1)
    let l := Compressed.level A n
    l.D ≤ 2^(b*(H+1)) ∧ ∀ j, (l.weight j).natAbs ≤ 2^(b*(H+2)) := by
  intro H b l
  have hd : l.D ≤ 2^(b*(H+1)) := by
    change (∏ j, (weights A n j).den) ≤ _
    rw [pow_mul]
    simpa using (prod_le_prod (s := univ) (fun j _ => (rational_size A n j).2))
  refine ⟨hd,fun j => ?_⟩
  change ((weights A n j).num * ((l.D / (weights A n j).den : ℕ):ℤ)).natAbs ≤ _
  rw [Int.natAbs_mul,Int.natAbs_natCast,show b*(H+2) = b+b*(H+1) by ring,pow_add]
  exact Nat.mul_le_mul (rational_size A n j).1 ((Nat.div_le_self _ _).trans hd)

/-- Every recursive solution vector, including the empty base case. -/
def answers : List (Fin N) → List (Row N) → List (Answer N)
  | [], _ => [0]
  | i::is, xs =>
    (eliminate (i::is) xs).2 :: match pivot i xs with
      | none => answers is xs
      | some p => answers is (xs.map (Elimination.erase i p))

theorem outside (cols : List (Fin N)) (xs : List (Row N)) (j : Fin N)
    (hj : j ∉ cols) : (eliminate cols xs).2 j = 0 := by
  induction cols generalizing xs with
  | nil => rfl
  | cons i is ih =>
    simp only [List.mem_cons,not_or] at hj
    rw [eliminate]
    split
    · exact ih _ hj.2
    · simp [correct,Ne.symm hj.1,ih _ hj.2]

theorem restriction (cols : List (Fin N)) (xs : List (Row N)) (hn : cols.Nodup)
    (y : Answer N) (hy : y ∈ answers cols xs) (j : Fin N) :
    y j = 0 ∨ y j = (eliminate cols xs).2 j := by
  induction cols generalizing xs with
  | nil =>
    simp only [answers,List.mem_singleton] at hy
    exact Or.inl (by rw [hy]; rfl)
  | cons i is ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hn
    rw [answers,List.mem_cons] at hy
    rcases hy with rfl|hy
    · exact Or.inr rfl
    rw [eliminate]
    cases he : pivot i xs with
    | none =>
      rw [he] at hy
      exact ih xs hs hy
    | some p =>
      rw [he] at hy
      rcases ih (xs.map (Elimination.erase i p)) hs hy with h|h
      · exact Or.inl h
      by_cases hij : i = j
      · subst j
        exact Or.inl (h.trans (outside _ _ _ hi))
      · right
        simp [correct,hij,h]

theorem back_substitution (A n : ℕ) :
    let H := cutoff A (n+1)
    let b := bits H (n+1)
    ∀ y ∈ answers (List.finRange _) (system A H n), ∀ j,
      (y j).num.natAbs ≤ 2^b ∧ (y j).den ≤ 2^b := by
  intro H b y hy j
  rcases restriction _ _ (List.nodup_finRange _) y hy j with h|h
  · rw [h]
    simp
    exact Nat.one_le_pow _ _ (by decide)
  · rw [h]
    exact rational_size A n j

end ECSolve.ShortBox.Selection
