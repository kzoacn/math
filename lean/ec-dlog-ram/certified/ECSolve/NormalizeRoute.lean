import ECSolve.NormalizeSmall

/-!
# Exceptional targets and annihilator checks

A target not killed by the endpoint cannot be in the subgroup.
When checking this fact or treating the three special targets, the
order is still required. The auxiliary target 2P supplies a regular
marked pair, and the answer is reconstructed from the reported order.
-/

namespace ECSolve.Normalize
open WeierstrassCurve WeierstrassCurve.Affine ECIdentity.Search

section Multiply

variable {G : Type*} [AddCommGroup G]

/-- A binary scalar multiplication with a fixed number of rounds. -/
def binary (P : G) : ℕ → ℕ → G
  | 0,_ => 0
  | k+1,m =>
    let R := binary P k (m/2)
    if m%2 = 0 then R+R else R+R+P

/-- The final index counts point additions, including doublings. -/
inductive ProductSteps (P : G) : ℕ → ℕ → G → ℕ → Prop
  | zero (m : ℕ) : ProductSteps P 0 m 0 0
  | even {k m a : ℕ} {R : G} (bit : m%2 = 0) (prev : ProductSteps P k (m/2) R a) :
      ProductSteps P (k+1) m (R+R) (a+1)
  | odd {k m a : ℕ} {R : G} (bit : m%2 ≠ 0) (prev : ProductSteps P k (m/2) R a) :
      ProductSteps P (k+1) m (R+R+P) (a+2)

theorem binary_runs (P : G) (k m : ℕ) : ∃ a, ProductSteps P k m (binary P k m) a := by
  induction k generalizing m with
  | zero => exact ⟨_,.zero m⟩
  | succ k ih =>
    obtain ⟨a,h⟩ := ih (m/2)
    rw [binary]
    split
    · exact ⟨_,.even ‹_› h⟩
    · exact ⟨_,.odd ‹_› h⟩

theorem ProductSteps.bound {P R : G} {k m a : ℕ} (h : ProductSteps P k m R a) :
    a ≤ 2*k := by
  induction h <;> omega

theorem ProductSteps.value {P R : G} {k m a : ℕ} (h : ProductSteps P k m R a) (hm : m < 2^k) :
    R = m • P := by
  induction h with
  | zero m =>
    rw [pow_zero] at hm
    rw [show m = 0 by omega,zero_smul]
  | @even k m a R bit prev ih =>
    rw [pow_succ] at hm
    rw [ih (by omega),← add_smul,show m/2 + m/2 = m by omega]
  | @odd k m a R bit prev ih =>
    rw [pow_succ] at hm
    rw [ih (by omega),← add_smul,← succ_nsmul,show m/2 + m/2 + 1 = m by omega]

def multiple (m : ℕ) (P : G) := binary P (Nat.clog 2 (m+1)) m

theorem multiple_eq (m : ℕ) (P : G) : multiple m P = m • P := by
  obtain ⟨_,h⟩ := binary_runs P (Nat.clog 2 (m+1)) m
  exact h.value (Nat.le_pow_clog (by decide) (m+1))

end Multiply

inductive Mode
  | ordinary
  | identity
  | same
  | opposite
  | outside
  deriving DecidableEq, Repr

def select {G : Type*} [AddCommGroup G] [DecidableEq G] (m : ℕ) (P Q : G) : Mode :=
  if Q = 0 then .identity
  else if Q = P then .same
  else if Q = -P then .opposite
  else if multiple m Q = 0 then .ordinary
  else .outside

def Mode.point {G : Type*} [Add G] (u : Mode) (P Q : G) : G :=
  match u with
  | .ordinary => Q
  | _ => P+P

def Mode.answer (u : Mode) (r : ℕ) (z : Option ℕ) : Option ℕ :=
  match u with
  | .ordinary => z
  | .identity => some 0
  | .same => some 1
  | .opposite => some (r-1)
  | .outside => none

variable {K : Type*} [Field K] [DecidableEq K] {W : Affine K} {P Q : W.Point} {d m : ℕ}

theorem double_ready (h : Long P) : Ready P (P+P) := by
  refine ⟨h,?_,?_,?_⟩
  · rw [← two_nsmul]
    exact h 2 (by decide) (by decide)
  · intro he
    apply long_nonzero h
    exact add_left_cancel (he.trans (add_zero P).symm)
  · intro he
    apply h 3 (by decide) (by decide)
    rw [show (3:ℕ) = 2+1 by rfl,succ_nsmul,two_nsmul,he,neg_add_cancel]

/-- The decision and all recovery cases, including direct rejection. -/
structure Route (P Q : W.Point) (m : ℕ) (u : Mode) : Prop where
  ready : Ready P (u.point P Q)
  kill : m • P = 0 → m • u.point P Q = 0
  recover : 0 < m → m • P = 0 → ∀ r z, r = addOrderOf P →
    Valid P (u.point P Q) z → Valid P Q (u.answer r z)

theorem Beyond.route (h : Beyond P d) (m : ℕ) (Q : W.Point) :
    Route P Q m (select m P Q) := by
  have hd := double_ready h.long
  have hk : m • P = 0 → m • (P+P) = 0 := fun hp => by rw [smul_add,hp,zero_add]
  have ho (hm : 0 < m) (hp : m • P = 0) : 1 < addOrderOf P :=
    lt_of_le_of_lt ((show 1 ≤ 17 by decide).trans (le_max_left ..)) (h.order hm hp)
  rw [select,multiple_eq]
  split
  · rename_i he
    refine ⟨hd,hk,fun hm hp _ _ _ _ => valid_hit (Nat.zero_lt_of_lt (ho hm hp)) ?_⟩
    rw [zero_smul,he]
  split
  · rename_i he
    refine ⟨hd,hk,fun hm hp _ _ _ _ => valid_hit (ho hm hp) ?_⟩
    rw [one_smul,he]
  split
  · rename_i he
    refine ⟨hd,hk,?_⟩
    intro hm hp r z hr _
    have hpos := ho hm hp
    subst r
    apply valid_hit (by omega : addOrderOf P - 1 < addOrderOf P)
    rw [sub_nsmul _ hpos.le,addOrderOf_nsmul_eq_zero,one_smul,zero_add,he]
  split
  · rename_i h0 h1 h2 ht
    exact ⟨⟨h.long,h0,h1,h2⟩,fun _ => ht,fun _ _ _ _ _ hz => hz⟩
  rename_i ht
  refine ⟨hd,hk,?_⟩
  intro _ hp _ _ _ _
  rintro ⟨n,hn⟩
  apply ht
  rw [← hn,smul_comm m n,hp,smul_zero]

end ECSolve.Normalize
