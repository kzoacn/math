import ECSolve.Ladder
import ECSolve.RankTwo

/-!
# Executable pointwise evaluation of the normalized net

The rational family is used only for the correctness proof. The program
does not build series, compute a point order or receive a net as advice.
-/

namespace ECSolve.Chart.Input
open ECSolve.Grid
variable {K : Type*} [Field K] (B : Input K)

def rowZero (k : ℤ) : K :=
  if k = 1 then 1 else if k = 2 then B.a else if k = 3 then B.s * B.a^2
  else if k = 4 then B.a^4 * (B.r * B.s - B.a) else 0

def rowOne (k : ℤ) : K :=
  if k = -2 then B.a * (-B.y - B.r*B.x - B.a) else if k = -1 then -B.x
  else if k = 2 then B.a*B.y / B.x^2 else 1

def seed (p : Idx) : K :=
  if p.1 = 0 then
    if p.2 < 0 then -B.rowZero (-p.2) else B.rowZero p.2
  else if p.1 = 1 then B.rowOne p.2 else -B.rowOne (-p.2)

def combine (get : Idx → K) (p : Idx) :=
  let u := left p
  let v := right p
  (get (up u)*get (down u)*get v^2 - get (up v)*get (down v)*get u^2) / B.seed (pivot p)

def rule : Rule K := ⟨B.seed, B.combine⟩

/-- Index order is (second, first). -/
def evaluate (m k : ℤ) := B.rule.run (m,k)

def idx (p : Idx) : Fin 2 → ℤ := p.1 • second + p.2 • first

theorem idx_up (p : Idx) : idx (up p) = idx p + first := by
  rw [idx,idx,up]
  simp only [add_zsmul,one_zsmul,add_assoc]

theorem idx_down (p : Idx) : idx (down p) = idx p - first := by
  simp only [idx,down,one_zsmul,sub_eq_add_neg,add_zsmul,neg_zsmul,add_assoc]

theorem recombine (p : Idx) : idx (left p) + idx (right p) = idx p := by
  rw [idx,idx,add_add_add_comm,← add_zsmul,← add_zsmul]
  simp [right,idx]

theorem difference (p : Idx) : idx (pivot p) = idx (left p) - idx (right p) := by
  simp only [pivot,idx,sub_eq_add_neg,add_zsmul,neg_zsmul,neg_add]
  abel

variable {z : Fin 2 → K} (h : Seeds z 0)

theorem zero_seed {k : ℤ} (hl : 0 ≤ k) (hr : k ≤ 4) :
    B.rowZero k = (B.frame h).W (k • first) := by
  let F := B.frame h
  change B.rowZero k = F.W (k • F.e)
  interval_cases k
  · rw [zero_zsmul,F.origin];rfl
  · rw [one_zsmul,F.one];rfl
  · rw [show (2:ℤ) • F.e = F.e+F.e by abel, F.two];rfl
  · rw [show (3:ℤ) • F.e = F.e+F.e+F.e by abel,F.three];rfl
  · rw [show (4:ℤ) • F.e = F.e+F.e+F.e+F.e by abel,F.four];rfl

theorem one_seed {k : ℤ} (hl : -2 ≤ k) (hr : k ≤ 2) :
    B.rowOne k = (B.frame h).W (second+k • first) := by
  let F := B.frame h
  have hm : F.Mark second B.x B.y := B.mark h
  change B.rowOne k = F.W (second+k • F.e)
  interval_cases k
  · rw [show second+(-2:ℤ) • F.e = second-F.e-F.e by abel,hm.minus_two];rfl
  · rw [show second+(-1:ℤ) • F.e = second-F.e by abel,hm.minus];rfl
  · rw [zero_zsmul,add_zero,hm.1];rfl
  · rw [one_zsmul,hm.2.1];rfl
  · rw [show second+(2:ℤ) • F.e = second+F.e+F.e by abel]
    exact ((eq_div_iff (pow_ne_zero 2 B.hx)).mpr hm.plus_two).symm

theorem seed_eq {p : Idx} (hs : small p = true) : B.seed p = (B.frame h).W (idx p) := by
  rcases p with ⟨m,k⟩
  simp only [small,decide_eq_true_eq] at hs
  rcases hs with (⟨rfl,hl,hr⟩|⟨hm,hl,hr⟩)
  · simp only [seed,ite_true,idx,zero_zsmul,zero_add]
    split
    next ht =>
      rw [B.zero_seed h (by omega) (by omega),neg_zsmul,(B.frame h).odd,neg_neg]
    exact B.zero_seed h (by omega) hr
  rcases hm with rfl|rfl
  · simp only [seed,one_ne_zero,ite_false,ite_true,idx,one_zsmul]
    exact B.one_seed h hl hr
  · simp only [seed,show (-1:ℤ) ≠ 0 by decide,show (-1:ℤ) ≠ 1 by decide,ite_false,idx,
      neg_zsmul,one_zsmul]
    rw [B.one_seed h (by omega) (by omega),neg_zsmul,
      show second + -(k • first) = -(-second+k • first) by abel,(B.frame h).odd,neg_neg]

theorem divisor (p : Idx) : B.seed (pivot p) ≠ 0 := by
  rcases pivot_cases p with h|h|h|h|h <;> rw [h]
  · exact one_ne_zero
  · exact B.ha
  · exact one_ne_zero
  · exact one_ne_zero
  · exact neg_ne_zero.mpr B.hx

theorem realizes : B.rule.Realizes (fun p => (B.frame h).W (idx p)) where
  base _ hs := B.seed_eq h hs
  step p _ f hf := by
    let u := left p
    let v := right p
    let F := B.frame h
    change B.combine f p = F.W (idx p)
    unfold combine
    dsimp only
    apply (div_eq_iff (B.divisor p)).mpr
    rw [hf (up u) (.inr (.inl rfl)),hf (down u) (.inr (.inr (.inl rfl))),
      hf v (.inr (.inr (.inr (.inl rfl)))),hf (up v) (.inr (.inr (.inr (.inr (.inl rfl))))),
      hf (down v) (.inr (.inr (.inr (.inr (.inr rfl))))),hf u (.inl rfl),
      B.seed_eq h (pivot_small p),idx_up,idx_down,idx_up,idx_down,difference,← recombine p]
    have he := F.polar (idx u) (idx v)
    rw [ECSolve.Frame.X,ECSolve.Frame.X] at he
    change F.W (idx u + F.e) * F.W (idx u - F.e) * F.W (idx v)^2 -
        F.W (idx v + F.e) * F.W (idx v - F.e) * F.W (idx u)^2 =
      F.W (idx u + idx v) * F.W (idx u - idx v)
    linear_combination -he

theorem evaluate_eq (m k : ℤ) :
    B.evaluate m k = (B.frame h).W (m • second + k • first) :=
  (B.realizes h).correct (m,k)

theorem evaluate_vector (v : Fin 2 → ℤ) :
    B.evaluate (v 1) (v 0) = (B.frame h).W v := by
  rw [B.evaluate_eq h,← expand v]

end ECSolve.Chart.Input
