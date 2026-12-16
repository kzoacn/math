import ECSolve.CountDense

/-!
# Field and list work for the dense recurrence

This is a bound on the explicit counters. The separate binary program
proof handles the representation and cost of a field cell.
-/

namespace ECSolve.Count

open WeierstrassCurve WeierstrassCurve.Affine TraceRead

namespace Recurrence

variable {K : Type*} [Field K]

/-- A bound convenient for combining a fixed number of dense operations.
The index `b` bounds the input lengths, while `m` depends on the expression. -/
structure Work (r : Run (List K)) (b m : ℕ) : Prop where
  len : r.val.length ≤ m*b
  cost : r.cost ≤ 128*m^3*(b+1)^2

namespace Work

variable {r s : Run (List K)} {m n b : ℕ}

omit [Field K] in
lemma weaken (h : Work r b m) (hm : m ≤ n) : Work r b n :=
  ⟨h.len.trans (by gcongr),h.cost.trans (by gcongr)⟩

omit [Field K] in
lemma leaf {p : List K} (h : p.length ≤ b) : Work (load p) b 1 := by
  refine ⟨by simpa [load] using h,?_⟩
  change p.length+1 ≤ _
  nlinarith

private lemma cube (m n : ℕ) : m^3 + n^3 + (m+n+1)^2 ≤ (m+n+1)^3 := by
  ring_nf
  omega

omit [Field K] in
lemma binary (hr : Work r b m) (hs : Work s b n)
    {f : List K → List K → Run (List K)}
    (hl : (f r.val s.val).val.length ≤ r.val.length+s.val.length)
    (hc : (f r.val s.val).cost ≤ 100*(r.val.length+s.val.length+1)^2) :
    Work (combine f r s) b (m+n+1) := by
  have he := Nat.add_le_add hr.len hs.len
  refine ⟨hl.trans (he.trans (by ring_nf; omega)),?_⟩
  have hu : r.val.length+s.val.length+1 ≤ (m+n+1)*(b+1) := by
    ring_nf
    omega
  have hw : (f r.val s.val).cost + 5 ≤ 128*((m+n+1)*(b+1))^2 := by
    have hb : 1 ≤ ((m+n+1)*(b+1))^2 := Nat.one_le_pow _ _ (by positivity)
    have h := hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2))
    omega
  calc
    _ = r.cost + s.cost + ((f r.val s.val).cost + 5) := by simp [combine,add_assoc]
    _ ≤ 128*m^3*(b+1)^2 + 128*n^3*(b+1)^2 + 128*((m+n+1)*(b+1))^2 :=
      Nat.add_le_add (Nat.add_le_add hr.cost hs.cost) hw
    _ = 128*(m^3+n^3+(m+n+1)^2)*(b+1)^2 := by ring
    _ ≤ _ := by gcongr; exact cube m n

lemma add (hr : Work r b m) (hs : Work s b n) : Work (plus r s) b (m+n+1) := by
  apply binary hr hs
  · rw [Dense.length_add]; omega
  · exact (Dense.cost_add _ _).trans (by nlinarith)

lemma sub (hr : Work r b m) (hs : Work s b n) : Work (minus r s) b (m+n+1) := by
  apply binary hr hs
  · rw [Dense.length_sub]; omega
  · exact (Dense.cost_sub _ _).trans (by nlinarith)

lemma mul (hr : Work r b m) (hs : Work s b n) : Work (times r s) b (m+n+1) := by
  apply binary hr hs (Dense.length_mul ..)
  exact (Dense.cost_mul _ _).trans (by omega)

lemma divide [DecidableEq K] (hr : Work r b m) {q : List K} (hq : q.length ≤ b) :
    Work (quotient r q) b (m+1) := by
  have hdiv := Dense.length_div r.val q
  have hlen : (Dense.trim (Dense.div r.val q).val).val.length ≤ (Dense.div r.val q).val.length := by
    generalize (Dense.div r.val q).val = a
    simp only [Dense.trim]
    cases he : (Dense.lead a).val with
    | none => exact Nat.zero_le _
    | some z =>
      obtain ⟨d,c⟩ := z
      exact (Dense.length_keep _ _).trans (Dense.lead_info he).2.1
  refine ⟨hlen.trans (hdiv.trans (hr.len.trans (by gcongr; omega))),?_⟩
  have hl : r.val.length+1 ≤ (m+1)*(b+1) := by
    have hh := hr.len
    ring_nf
    omega
  have h₁ : (Dense.div r.val q).cost ≤ 100*((m+1)*(b+1))*(b+1) := by
    apply (Dense.cost_div ..).trans
    gcongr
  have h₂ : (Dense.trim (Dense.div r.val q).val).cost ≤ 15*((m+1)*(b+1)) :=
    (Dense.cost_trim _).trans (Nat.mul_le_mul_left _ ((Nat.succ_le_succ hdiv).trans hl))
  have h₃ : (Dense.div r.val q).cost + (Dense.trim (Dense.div r.val q).val).cost + 7 ≤
      128*((m+1)*(b+1))^2 := by
    apply (Nat.add_le_add_right (Nat.add_le_add h₁ h₂) 7).trans
    ring_nf
    omega
  calc
    _ = r.cost + ((Dense.div r.val q).cost + (Dense.trim (Dense.div r.val q).val).cost + 7) := by
      simp [quotient,add_assoc]
    _ ≤ 128*m^3*(b+1)^2 + 128*((m+1)*(b+1))^2 := Nat.add_le_add hr.cost h₃
    _ = 128*(m^3+0^3+(m+0+1)^2)*(b+1)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (cube m 0))

lemma top_bound (W : Affine K) (a : Row K) (hb : 2 ≤ b)
    (hx : a.1.length ≤ b) (hz : a.2.length ≤ b) :
    Work (top W a) b 50 := by
  have hu := (leaf hx).mul (leaf (p := [0,1]) hb)
  have hv := (leaf hx).add ((leaf hz).mul (leaf (p := [0,1]) hb))
  have hc : ∀ x : K, Work (load [x]) b 1 := fun _ => leaf (show 1 ≤ b by omega)
  have h₁ := (hu.mul hu).sub (((hc W.b₄).mul hu).mul (leaf hz))
  have h₂ := h₁.sub (((hc W.b₆).mul hv).mul (leaf hz))
  exact (h₂.sub ((hc W.b₈).mul ((leaf hz).mul (leaf hz)))).weaken (by decide)

lemma mid_bound (W : Affine K) (a : Row K) (hb : 2 ≤ b)
    (hx : a.1.length ≤ b) (hz : a.2.length ≤ b) :
    Work (mid W a) b 50 := by
  have hu := (leaf hx).mul (leaf (p := [0,1]) hb)
  have hv := (leaf hx).add ((leaf hz).mul (leaf (p := [0,1]) hb))
  have hc : ∀ x : K, Work (load [x]) b 1 := fun _ => leaf (show 1 ≤ b by omega)
  have h₁ := (((hc 2).mul hu).mul hv).add (((hc W.b₂).mul hu).mul (leaf hz))
  have h₂ := h₁.add (((hc W.b₄).mul hv).mul (leaf hz))
  exact (h₂.add ((hc W.b₆).mul ((leaf hz).mul (leaf hz)))).weaken (by decide)

end Work

variable [DecidableEq K]

lemma step_cost (W : Affine K) (a d : Row K) {b : ℕ} (hb : 2 ≤ b)
    (hx : a.1.length ≤ b) (hz : a.2.length ≤ b) (hu : d.1.length ≤ b)
    (hw : d.2.length ≤ b) :
    (step W a d).cost ≤ 200000000*(b+1)^2 := by
  have h₁ := (Work.top_bound W a hb hx hz).divide hu
  have hw₁ : Work (load (quotient (top W a) d.1).val) b 51 := by
    refine ⟨h₁.len,?_⟩
    have hl := h₁.len
    simp only [load]
    nlinarith
  have h₂ := (Work.mid_bound W a hb hx hz).sub ((Work.leaf hw).mul hw₁)
  have h₃ := h₂.divide hu
  have hc₁ := h₁.cost
  have hc₂ := h₃.cost
  have hpos : 1 ≤ (b+1)^2 := Nat.one_le_pow _ _ (by omega)
  unfold step
  dsimp only
  omega

lemma loop_cost {W : Affine K} (hΔ : W.Δ ≠ 0) (ℓ : ℕ) :
    (loop W ℓ).cost ≤ 12 + ℓ * (200000000*(ℓ^2+2)^2+11) := by
  induction ℓ with
  | zero => simp [loop]
  | succ ℓ ih =>
    obtain ⟨⟨hu,hw⟩,⟨hx,hz⟩⟩ := short_loop hΔ ℓ
    have hi : ℓ^2+1 ≤ (ℓ+1)^2+1 := by gcongr; omega
    have hh := step_cost W _ _ (b := (ℓ+1)^2+1) (by nlinarith) hx hz (hu.trans hi) (hw.trans hi)
    have hu' : (loop W ℓ).cost ≤ 12 + ℓ * (200000000*((ℓ+1)^2+2)^2+11) :=
      ih.trans (by gcongr; omega)
    simp only [loop,update]
    rw [Nat.succ_mul ℓ]
    rw [Nat.add_assoc _ 1 1,show (1:ℕ)+1 = 2 from rfl] at hh
    omega

end Recurrence

theorem torsionDense_cost {K : Type*} [Field K] [DecidableEq K]
    {W : Affine K} (hΔ : W.Δ ≠ 0) (ℓ : ℕ) :
    (torsionDense W ℓ).cost ≤ 15 + ℓ * (200000000*(ℓ^2+2)^2+11) := by
  have hh := Recurrence.loop_cost hΔ ℓ
  simp only [torsionDense]
  omega

end ECSolve.Count
