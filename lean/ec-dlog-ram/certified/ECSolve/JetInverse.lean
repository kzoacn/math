import ECSolve.JetCells

/-!
# Reciprocals and finite representatives

The geometric recursion only inverts the constant coefficient in the
ground field. If that coefficient is zero the result represents zero,
as in the total inversion operation on power series over a field.
-/

namespace ECSolve.Jet

open ECSolve.TraceRead PowerSeries ECIdentity.Uniqueness

variable {L : Type*} [Field L] {K n : ℕ} {p q : List L} {f g : L⟦X⟧}

namespace Cell

variable {x : Cell L K}

def geometric (a : Cell L K) : ℕ → Cell L K
  | 0 => lit K 1
  | i+1 => (lit K 1).add ((geometric a i).mul a)

def inverse (a : Cell L K) : Cell L K :=
  let c := a.reg.read 0
  let b := lit K c.val⁻¹
  let w := (lit K 1).sub (a.reg.mul b)
  ((w.geometric K).mul b).charge (a.cost + c.cost + 8)

theorem Bound.geometric (hx : x.Bound n) (i : ℕ) :
    (x.geometric i).Bound (1+i*(n+3)) := by
  induction i with
  | zero => simpa [Cell.geometric] using bound_lit K (1:L)
  | succ i ih =>
    rw [Cell.geometric]
    exact ((bound_lit _ _).add (ih.mul hx)).weaken (by rw [Nat.succ_mul]; omega)

theorem Bound.inverse (hx : x.Bound n) :
    x.inverse.Bound (n+8*(K+1)) := by
  let b := lit K (x.reg.read 0).val⁻¹
  have hb : b.Bound 1 := bound_lit _ _
  have hw := (bound_lit K (1:L)).sub ((bound_reg x).mul hb)
  have hc : x.cost + (x.reg.read 0).cost + 8 ≤ (n+3)*rate K := by
    have ha := (bound_reg x).read (Nat.zero_le K)
    have hr := rate_base K
    unfold Bound at hx
    rw [Nat.add_mul]
    omega
  exact (((hw.geometric K).mul hb).charge hc).weaken (by omega)

private noncomputable def geom (f : L⟦X⟧) : ℕ → L⟦X⟧
  | 0 => 1
  | i+1 => 1 + geom f i * f

private theorem geom_mul (a : L⟦X⟧) (i : ℕ) :
    geom a i * (1-a) = 1 - a^(i+1) := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom,add_mul,mul_right_comm (geom a i),ih,pow_succ _ (i+1)]
    ring

private theorem rep_geometric (hx : x.Rep f) (i : ℕ) :
    (x.geometric i).Rep (geom f i) := by
  induction i with
  | zero => rw [geometric,geom]; exact rep_one _ _
  | succ i ih => rw [geometric,geom]; exact (rep_one _ _).add (ih.mul hx)

theorem Rep.inverse (hx : x.Rep f) : x.inverse.Rep f⁻¹ := by
  let b := C (constantCoeff f)⁻¹
  let w := 1 - f*b
  have hb : (lit K (x.reg.read 0).val⁻¹).Rep b := by
    rw [hx.reg.first]
    exact rep_lit _ _
  have hw := (rep_one L K).sub (hx.reg.mul hb)
  refine ((rep_geometric hw K).mul hb).congr ?_
  change cut L K (geom w K * b) = _
  by_cases h : constantCoeff f = 0
  · rw [PowerSeries.inv_eq_zero.mpr h, show b = 0 by simp [b,h], mul_zero]
  have hz : constantCoeff w = 0 := by
    rw [show w = 1 - f*b by rfl,map_sub,map_one,map_mul,show b = _ by rfl,
      constantCoeff_C,mul_inv_cancel₀ h,sub_self]
  have hp : cut L K (geom w K * b * f) = 1 := by
    rw [mul_assoc, show b*f = 1-w by rw [mul_comm,show w = 1-f*b by rfl,sub_sub_cancel],
      geom_mul,map_sub,map_one,map_pow,cut_nilpotent _ hz,sub_zero]
  calc
    _ = cut L K (geom w K*b*f*f⁻¹) := by
      rw [mul_assoc _ f, PowerSeries.mul_inv_cancel f h, mul_one]
    _ = _ := by rw [map_mul,hp,one_mul]

theorem Rep.unit_inverse {u : L⟦X⟧ˣ} (hx : x.Rep u.val) :
    x.inverse.Rep u⁻¹.val := by
  have h : constantCoeff u.val ≠ 0 := (u.isUnit.map constantCoeff).ne_zero
  rw [← (PowerSeries.inv_eq_iff_mul_eq_one h).mpr (Units.inv_mul u)]
  exact hx.inverse

end Cell

/-- List interface. Inputs may have arbitrary lengths. -/
def inv (K : ℕ) (p : List L) : Run (List L) := (Cell.load K p).inverse.out

def mul (K : ℕ) (p q : List L) : Run (List L) :=
  ((Cell.load K p).mul (Cell.load K q)).out

def add (K : ℕ) (p q : List L) : Run (List L) :=
  ((Cell.load K p).add (Cell.load K q)).out

def sub (K : ℕ) (p q : List L) : Run (List L) :=
  ((Cell.load K p).sub (Cell.load K q)).out

theorem inv_cut_all (hp : cut L K (Dense.decode p : L⟦X⟧) = cut L K f) :
    cut L K (Dense.decode (inv K p).val : L⟦X⟧) = cut L K f⁻¹ :=
  ((Cell.rep_load K p).congr hp).inverse

theorem inv_cut (hp : cut L K (Dense.decode p : L⟦X⟧) = cut L K f)
    (_hf : constantCoeff f ≠ 0) :
    cut L K (Dense.decode (inv K p).val : L⟦X⟧) = cut L K f⁻¹ := inv_cut_all hp

theorem inv_decode (hp : cut L K (Dense.decode p : L⟦X⟧) = cut L K f) :
    Dense.decode (inv K p).val = trunc (K+1) f⁻¹ :=
  ((Cell.rep_load K p).congr hp).inverse.decode

theorem inv_length (K : ℕ) (p : List L) : (inv K p).val.length ≤ K+1 :=
  (Cell.load K p).inverse.small

theorem inv_cost (K : ℕ) (p : List L) : (inv K p).cost ≤ 10000*(K+1)^3 := by
  refine Nat.le_trans (Cell.bound_load K p).inverse ?_
  unfold rate
  nlinarith [Nat.zero_le (K^3), Nat.zero_le (K^2)]

theorem mul_cut (hp : cut L K (Dense.decode p : L⟦X⟧) = cut L K f)
    (hq : cut L K (Dense.decode q : L⟦X⟧) = cut L K g) :
    cut L K (Dense.decode (mul K p q).val : L⟦X⟧) = cut L K (f*g) :=
  ((Cell.rep_load K p).congr hp).mul ((Cell.rep_load K q).congr hq)

theorem add_cut (hp : cut L K (Dense.decode p : L⟦X⟧) = cut L K f)
    (hq : cut L K (Dense.decode q : L⟦X⟧) = cut L K g) :
    cut L K (Dense.decode (add K p q).val : L⟦X⟧) = cut L K (f+g) :=
  ((Cell.rep_load K p).congr hp).add ((Cell.rep_load K q).congr hq)

theorem sub_cut (hp : cut L K (Dense.decode p : L⟦X⟧) = cut L K f)
    (hq : cut L K (Dense.decode q : L⟦X⟧) = cut L K g) :
    cut L K (Dense.decode (sub K p q).val : L⟦X⟧) = cut L K (f-g) :=
  ((Cell.rep_load K p).congr hp).sub ((Cell.rep_load K q).congr hq)

theorem mul_decode (hp : cut L K (Dense.decode p : L⟦X⟧) = cut L K f)
    (hq : cut L K (Dense.decode q : L⟦X⟧) = cut L K g) :
    Dense.decode (mul K p q).val = trunc (K+1) (f*g) :=
  (((Cell.rep_load K p).congr hp).mul ((Cell.rep_load K q).congr hq)).decode

theorem add_decode (hp : cut L K (Dense.decode p : L⟦X⟧) = cut L K f)
    (hq : cut L K (Dense.decode q : L⟦X⟧) = cut L K g) :
    Dense.decode (add K p q).val = trunc (K+1) (f+g) :=
  (((Cell.rep_load K p).congr hp).add ((Cell.rep_load K q).congr hq)).decode

theorem sub_decode (hp : cut L K (Dense.decode p : L⟦X⟧) = cut L K f)
    (hq : cut L K (Dense.decode q : L⟦X⟧) = cut L K g) :
    Dense.decode (sub K p q).val = trunc (K+1) (f-g) :=
  (((Cell.rep_load K p).congr hp).sub ((Cell.rep_load K q).congr hq)).decode

theorem mul_length (K : ℕ) (p q : List L) : (mul K p q).val.length ≤ K+1 :=
  ((Cell.load K p).mul (Cell.load K q)).small

theorem add_length (K : ℕ) (p q : List L) : (add K p q).val.length ≤ K+1 :=
  ((Cell.load K p).add (Cell.load K q)).small

theorem sub_length (K : ℕ) (p q : List L) : (sub K p q).val.length ≤ K+1 :=
  ((Cell.load K p).sub (Cell.load K q)).small

theorem mul_cost (K : ℕ) (p q : List L) : (mul K p q).cost ≤ 1536*(K+1)^2 := by
  refine Nat.le_trans ((Cell.bound_load K p).mul (Cell.bound_load K q)) ?_
  unfold rate
  omega

theorem add_cost (K : ℕ) (p q : List L) : (add K p q).cost ≤ 1536*(K+1)^2 := by
  refine Nat.le_trans ((Cell.bound_load K p).add (Cell.bound_load K q)) ?_
  unfold rate
  omega

theorem sub_cost (K : ℕ) (p q : List L) : (sub K p q).cost ≤ 1536*(K+1)^2 := by
  refine Nat.le_trans ((Cell.bound_load K p).sub (Cell.bound_load K q)) ?_
  unfold rate
  omega

end ECSolve.Jet
