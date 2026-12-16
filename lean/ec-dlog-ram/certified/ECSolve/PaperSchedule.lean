import ECSolve.PaperLift

/-! A dyadic schedule for §7.1. Two layers halve the excess exponent.
The schedule rounds the fifth root up to a power of two. -/
namespace ECSolve.ShortBox
variable {K : Type} [Field K] {m : ℕ}

def rootExp (e : ℕ) := (e+4)/5
def advance (e : ℕ) := 6 + 3*rootExp e
def width (e : ℕ) : ℤ := 2^e

theorem halve {e b : ℕ} (h : e ≤ 32+2*b) :
    advance (advance e) ≤ 32+b := by
  unfold advance rootExp
  omega

def ShellLaw (K : Type) [Field K] (m : ℕ) : Prop :=
  ∀ A : ℕ, 2 ≤ A → Even A → Relations A (cutoff A m) K m

theorem step_exists (law : ShellLaw K m) {e : ℕ} (he : 0 < e) :
    ∃ l : Layer K m (width e), l.next = width (advance e) ∧
      l.A = width (rootExp e) ∧ l.M = cutoff (2^rootExp e) m ∧
      l.shells = shells (2^rootExp e) (cutoff (2^rootExp e) m) := by
  let a := rootExp e
  have ha : 0 < a := by unfold a rootExp; omega
  have h2 : 2 ≤ 2^a := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hr := law (2^a) h2 (even_two.pow_of_ne_zero ha.ne')
  have heq : ((2^a : ℕ) : ℤ) = width a := by simp [width]
  have hpos : 1 ≤ (width a)^2 := by unfold width; exact one_le_pow₀ (one_le_pow₀ (by decide))
  have hw : width e ^ 2 ≤ (width a ^ 2)^5 := by
    unfold width
    simp only [← pow_mul]
    apply pow_le_pow_right₀ (by decide)
    unfold a rootExp
    omega
  have hn : 40^2*(width a ^ 2)^3 ≤ width (advance e)^2 := by
    change 40^2*(((2:ℤ)^a) ^ 2)^3 ≤ ((2:ℤ)^(6+3*a))^2
    rw [pow_add, mul_pow]
    simp only [← pow_mul]
    rw [show a*2*3 = 3*a*2 by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h := layer_exists (2^a) hpos hw (by rw [heq]; omega)
    (by rw [heq]; omega) hn hr
  rw [heq] at h
  exact h

def depth {W : ℤ} : Plan K m W → ℕ
  | .stop _ => 0
  | .step _ tail => depth tail + 1

def terminalWidth {W : ℤ} : Plan K m W → ℤ
  | .stop w => w
  | .step _ tail => terminalWidth tail

def fromShells {W : ℤ} : Plan K m W → Prop
  | .stop _ => True
  | .step l tail => (∃ A : ℕ, Even A ∧ 2 ≤ A ∧ l.A = A ∧ l.M = cutoff A m ∧
      l.shells = shells A (cutoff A m)) ∧ fromShells tail

theorem prepend (law : ShellLaw K m) {e : ℕ} (he : 0 < e)
    (p : Plan K m (width (advance e))) (hp : fromShells p) :
    ∃ q : Plan K m (width e), fromShells q ∧ depth q = depth p + 1 ∧
      terminalWidth q = terminalWidth p := by
  obtain ⟨l,hn,ha,hm,hs⟩ := step_exists law he
  have hx : 0 < rootExp e := by unfold rootExp; omega
  have h2 : 2 ≤ 2^rootExp e := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hx
  have h : ∀ t : Plan K m l.next, fromShells t →
      ∃ q : Plan K m (width e), fromShells q ∧ depth q = depth t + 1 ∧
        terminalWidth q = terminalWidth t := by
    intro t ht
    exact ⟨.step l t, ⟨⟨_, even_two.pow_of_ne_zero hx.ne', h2,
      by simpa [width] using ha, hm, hs⟩, ht⟩, rfl, rfl⟩
  rw [hn] at h
  exact h p hp

theorem schedule (law : ShellLaw K m) (k e : ℕ) (he : 0 < e) (hb : e ≤ 32+2^k) :
    ∃ p : Plan K m (width e), fromShells p ∧ depth p = 2*k ∧
      1 ≤ terminalWidth p ∧ terminalWidth p ≤ width 33 := by
  induction k generalizing e with
  | zero =>
    refine ⟨.stop _, trivial, by simp [depth], ?_, ?_⟩
    · exact one_le_pow₀ (by decide : (1:ℤ) ≤ 2)
    · exact pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by simpa using hb : e ≤ 33)
  | succ k ih =>
    rw [pow_succ',] at hb
    obtain ⟨t,ht,hd,hl,hu⟩ := ih _ (by unfold advance; omega) (halve hb)
    obtain ⟨u,h₁,h₂,h₃⟩ := prepend law (e := advance e) (by unfold advance; omega) t ht
    obtain ⟨p,h₄,h₅,h₆⟩ := prepend law he u h₁
    exact ⟨p,h₄,by omega,by omega,by omega⟩

end ECSolve.ShortBox
