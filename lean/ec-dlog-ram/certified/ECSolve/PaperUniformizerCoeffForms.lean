import ECSolve.PaperUniformizerCoeffSamples

namespace ECSolve.FineDigits.Newton.Formula.Setup
open TraceRead ECIdentity Digits Finset
attribute [local instance] Pullback.colOrder
variable {B Y d a : ℕ}

/-- Scalar RAM tariffs. Coefficient digits are obtained from two words
of length a. Each convolution coordinate scans the a-by-a square.
The schedule and its prefix endpoints use at most 2*d pieces. -/
def argCost (d : ℕ) := 128*(d+1)*(d+1)
def coordCost (a : ℕ) := 128*(a+1)*(a+1)*(a+1)
def formCost (d a : ℕ) := argCost d+tariff (3*a-1) (coordCost a)+64*(3*a+1)

def form (d : ℕ) (ha : 0 < a) (h : Col a → ℕ) (m u : ℕ) (z : Word B a) :
    Run (Col a → ℤ) :=
  let r := byOrder (Expand.colOrder a) fun i =>
    (⟨coords ha (FineDigits.coeff B a m) u z i,coordCost a⟩ : Run _)
  let c := correction h r.val
  ⟨fun i => r.val i + pulse (Digits.first ha) (-c) i,argCost d+r.cost+64*(3*a+1)⟩

@[simp] theorem form_val (d : ℕ) (ha : 0 < a) (h : Col a → ℕ) (m u : ℕ) (z : Word B a) :
    (form d ha h m u z).val = forms B ha h m u z := by
  simp only [form,byOrder_val]
  rfl

theorem form_cost (d : ℕ) (ha : 0 < a) (h : Col a → ℕ) (m u : ℕ) (z : Word B a) :
    (form d ha h m u z).cost ≤ formCost d a := by
  unfold form formCost
  dsimp only
  refine Nat.add_le_add_right (Nat.add_le_add_left ?_ _) _
  apply byOrder_cost
  intro i
  exact le_rfl

def expCost (d a : ℕ) := formCost d a + 64*(3*a+1)

def exponent (d : ℕ) (ha : 0 < a) (h : Col a → ℕ) (z : Word B a) (i : Edge.Label a)
    (m u : ℕ) : Run ℤ :=
  let f := form d ha h m u z
  ⟨Pullback.exponent f.val i,f.cost+64*(3*a+1)⟩

@[simp] theorem exponent_val (d : ℕ) (ha : 0 < a) (h : Col a → ℕ) (z : Word B a)
    (i : Edge.Label a) (m u : ℕ) :
    (exponent d ha h z i m u).val = Pullback.exponent (forms B ha h m u z) i := by
  simp [exponent]

theorem exponent_cost (d : ℕ) (ha : 0 < a) (h : Col a → ℕ) (z : Word B a)
    (i : Edge.Label a) (m u : ℕ) :
    (exponent d ha h z i m u).cost ≤ expCost d a :=
  Nat.add_le_add_right (form_cost d ha h m u z) _

def ext (w : Word Y d) (j : Edge.Step w) (ha : 0 < a) (h : Col a → ℕ)
    (i : Edge.Label a) (z : Word B a) : Run ℤ :=
  let b := piece w j.val
  let f := exponent d ha h z i
  let t := f (Y^b.2) 0
  let r := tab (fun k : Fin b.2 => f (Y^k.val) 0)
  let s := f (endpoint w (j.val+1) + endpoint w j.val) 2
  let l := tab (fun k : Fin ((schedule w).length-1) =>
    f (endpoint w (Expand.restOrder j.isLt k).val) 1)
  ⟨((b.1^2-1:ℕ) • t.val + ∑ k, (Y^2-1:ℕ) • r.val k) + s.val + ∑ k, (2:ℕ) • l.val k,
    t.cost+r.cost+s.cost+l.cost+64*(d+1)⟩

theorem ext_val (w : Word Y d) (j : Edge.Step w) (ha : 0 < a) (h : Col a → ℕ)
    (i : Edge.Label a) (z : Word B a) :
    (ext w j ha h i z).val = FineDigits.external w (forms B ha h) z j.val i := by
  simp only [ext,exponent_val,tab_val,FineDigits.external,Pi.add_apply,Pi.smul_apply,
    Finset.sum_apply]
  rw [← Fin.sum_univ_eq_sum_range]
  congr 1
  conv_rhs => rw [← sum_attach]
  exact Equiv.sum_comp (Expand.restOrder j.isLt)
    (fun k => (2:ℕ) • Pullback.exponent (forms B ha h (endpoint w k.val) 1 z) i)

def extCost (d a : ℕ) :=
  expCost d a+tariff d (expCost d a)+expCost d a+tariff (2*d) (expCost d a)+64*(d+1)

theorem ext_cost (w : Word Y d) (j : Edge.Step w) (ha : 0 < a) (h : Col a → ℕ)
    (i : Edge.Label a) (z : Word B a) :
    (ext w j ha h i z).cost ≤ extCost d a := by
  have he := exponent_cost d ha h z i
  unfold ext extCost
  dsimp only
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (he _ _) ((tab_cost _ fun _ => he _ _).trans ?_)) (he _ _))
    ((tab_cost _ fun _ => he _ _).trans ?_)) _
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (piece_bound j.isLt).2.2.2.le) _
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans
      (schedule_length w))) _

end ECSolve.FineDigits.Newton.Formula.Setup
