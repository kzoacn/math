import ECSolve.PaperBranches
import ECSolve.PaperSamples

/-! Fixed branch decomposition of the endpoint sums in §7.3. -/
noncomputable section
namespace ECSolve.ShortBox.Endpoint
open ECIdentity.HalfGrid Finset
variable {d e J M : ℕ}

def lower (d J : ℕ) : Vec (d+d) := Fin.append (fun _ : Fin d => -(J:ℤ)) (fun _ => 0)
def upper (d J M : ℕ) : Vec (d+d) := Fin.append (fun _ : Fin d => (J:ℤ)) (fun _ => M)

def inside (J M : ℕ) (v : Vec (d+d)) :=
  ∀ i, lower d J i ≤ v i ∧ v i < upper d J M i

instance (v : Vec (d+d)) : Decidable (inside J M v) := by unfold inside; infer_instance

abbrev Grid (d J M : ℕ) := (Fin d → ↥(modes J)) × (Fin d → Fin M)
def coords (p : Grid d J M) : Vec (d+d) :=
  Fin.append (fun i => (p.1 i).val) (fun i => ((p.2 i).val:ℤ))

theorem split (v : Vec (d+d)) : inside J M v ↔
    (∀ i : Fin d, -(J:ℤ) ≤ v (Fin.castAdd d i) ∧ v (Fin.castAdd d i) < J) ∧
    (∀ i : Fin d, 0 ≤ v (Fin.natAdd d i) ∧ v (Fin.natAdd d i) < M) := by
  unfold inside lower upper
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (Fin.castAdd d i),
      fun i => by simpa only [Fin.append_right] using h (Fin.natAdd d i)⟩
  · rintro ⟨h,k⟩ i
    cases i using Fin.addCases with
    | left i => simpa using h i
    | right i => simpa only [Fin.append_right] using k i

theorem grid_inside (p : Grid d J M) : inside J M (coords p) := by
  rw [split]
  constructor
  · intro i
    rw [coords,Fin.append_left]; exact mem_Ico.mp (p.1 i).property
  · intro i
    rw [coords,Fin.append_right]; exact ⟨by omega,by exact_mod_cast (p.2 i).isLt⟩

theorem grid_inj : Function.Injective (coords (d := d) (J := J) (M := M)) := by
  intro p q he
  apply Prod.ext <;> funext i
  · apply Subtype.ext
    simpa [coords] using congrFun he (Fin.castAdd d i)
  · apply Fin.ext
    simpa only [coords,Fin.append_right,Int.natCast_inj] using congrFun he (Fin.natAdd d i)

theorem grid_surj (v : Vec (d+d)) (h : inside J M v) : ∃ p : Grid d J M, coords p = v := by
  obtain ⟨hl,hr⟩ := (split v).mp h
  refine ⟨⟨fun i => ⟨_,mem_Ico.mpr (hl i)⟩,fun i =>
    ⟨(v (Fin.natAdd d i)).toNat,by have := hr i; omega⟩⟩,?_⟩
  simp only [coords,Int.toNat_of_nonneg (hr _).1,Fin.append_castAdd_natAdd]

def domain (d e : ℕ) : Finset (Vec (d+d)) :=
  let R := ((d+d:ℕ):ℤ)*width e^2
  (Fintype.piFinset (fun _ => Icc (-R) R)).filter
    fun v => (∑ i, (v i)^2) ≤ ((d+d:ℕ):ℤ)*width e^2

theorem mem_domain (v : Vec (d+d)) :
    v ∈ domain d e ↔ (∑ i, (v i)^2) ≤ ((d+d:ℕ):ℤ)*width e^2 := by
  refine ⟨fun hv => (mem_filter.mp hv).2,fun hv => mem_filter.mpr ⟨?_,hv⟩⟩
  refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_
  have h := (single_le_sum (f := fun j => (v j)^2) (fun j _ => sq_nonneg _) (mem_univ i)).trans hv
  constructor <;> nlinarith [show v i ≤ -1 ∨ v i = 0 ∨ 1 ≤ v i by omega]

theorem in_domain (hj : (J:ℤ) ≤ width e) (hm : (M:ℤ) ≤ width e)
    (p : Grid d J M) : coords p ∈ domain d e := by
  have h (i) : |coords p i| ≤ width e := by
    have hi := grid_inside p i
    cases i using Fin.addCases <;> simp only [lower,upper,Fin.append_left,Fin.append_right] at hi
      <;> rw [abs_le] <;> omega
  apply (mem_domain _).mpr
  simpa using ECIdentity.ShortWindow.box_energy (S := univ) (fun i _ => h i)

def branches (p : Plan ℂ (d+d) (2*width e)) (J M : ℕ) :=
  (Expansion.expand p).intervals (lower d J) (upper d J M)

def contribution (E : Expansion (d+d)) (f : Vec (d+d) → ℂ) (e : ℕ) (i : E.ι) :=
  ∑ v ∈ domain d e, E.value i v * f v

theorem branch_sum (p : Plan ℂ (d+d) (2*width e)) (hj : (J:ℤ) ≤ width e)
    (hm : (M:ℤ) ≤ width e) (f : Vec (d+d) → ℂ) :
    ∑ i ∈ (branches p J M).indices, contribution (branches p J M) f e i =
      ∑ q : Grid d J M, f (coords q) := by
  unfold contribution
  rw [sum_comm]
  have h (v : Vec (d+d)) (hv : v ∈ domain d e) :
      (branches p J M).sumAt v = if inside J M v then 1 else 0 := by
    have hl (i) : lower d J i ≤ upper d J M i ∧ |lower d J i| ≤ width e ∧
        |upper d J M i| ≤ width e := by
      cases i using Fin.addCases <;> simp only [lower,upper,abs_le,Fin.append_left,Fin.append_right] <;> omega
    rw [branches, Expansion.interval_exact,box_correct p _ _ _ (fun i => (hl i).1)
      (fun i => (hl i).2.1) (fun i => (hl i).2.2) (mem_filter.mp hv).2,prod_boole]
    simp [inside]
  calc
    _ = ∑ v ∈ domain d e with inside J M v, f v := by
      rw [sum_filter]
      refine sum_congr rfl fun v hv => ?_
      rw [← sum_mul]
      change (branches p J M).sumAt v * f v = _
      rw [h v hv]
      split <;> simp
    _ = _ := by
      symm
      apply sum_bij (fun q _ => coords q)
      · exact fun q _ => mem_filter.mpr ⟨in_domain hj hm q,grid_inside q⟩
      · exact fun _ _ _ _ h => grid_inj h
      · intro v hv
        obtain ⟨q,hq⟩ := grid_surj v (mem_filter.mp hv).2
        exact ⟨q,mem_univ _,hq⟩
      · exact fun _ _ => rfl

variable {σ : Type*} (w : σ → ℂ) (X Y : σ → Fin d → ℝ)

def integerMode (D x y : ℝ) (M : ℕ) (b : Bool) (j k : ℤ) :=
  (ECIdentity.HalfGrid.weight D j : ℂ) *
    Complex.exp (angle (2*j+1) * (↑(if b then y else x) : ℂ) / D + angle (2*j+1) * k / M)

theorem integerMode_nat (D x y : ℝ) (M : ℕ) (b : Bool) (j : ℤ) (k : ℕ) :
    integerMode D x y M b j k = endpointMode D x y M b j k := by
  simp [integerMode,endpointMode]

def kernel (ε D : ℝ) (M : ℕ) (b : Fin d → Bool) (v : Vec (d+d)) :=
  ∑' a, w a * ∏ i, damping ε (X a i) * integerMode D (X a i) (Y a i) M (b i)
    (v (Fin.castAdd d i)) (v (Fin.natAdd d i))

theorem endpoint (p : Plan ℂ (d+d) (2*width e)) (hj : (J:ℤ) ≤ width e)
    (hm : (M:ℤ) ≤ width e) (ε D : ℝ) (b : Fin d → Bool) :
    ∑ i ∈ (branches p J M).indices,
      contribution (branches p J M) (kernel w X Y ε D M b) e i =
        endpointSeries w X Y ε D J M b := by
  rw [branch_sum p hj hm,Fintype.sum_prod_type]
  simp only [kernel,coords,Fin.append_left,Fin.append_right,integerMode_nat,
    endpointSeries,endpointTerm]

def pathBits (d e : ℕ) := (d+d)*(36+4*Nat.clog 2 (e+1))

def Scheduled (p : Plan ℂ (d+d) (2*width e)) :=
  fromShells p ∧ 2^(d+d)*paths p ≤ 2^pathBits d e

theorem exists_plan (d e : ℕ) (hd : 0 < d) :
    ∃ p : Plan ℂ (d+d) (2*width e), Scheduled p := by
  have law : ShellLaw ℂ (d+d) := by
    rw [show d+d = (d+d-1)+1 by omega]
    exact Theta.shell_law _ _
  obtain ⟨p,hp,hc,_⟩ := scheduled_box law e
  exact ⟨p,hp,hc⟩

theorem accuracy (p : Plan ℂ (d+d) (2*width e)) (hp : Scheduled p)
    (hj : (J:ℤ) ≤ width e) (hm : (M:ℤ) ≤ width e) (ε D : ℝ) (b : Fin d → Bool)
    (P : ℕ) (u : (branches p J M).ι → ℂ)
    (hu : ∀ i ∈ (branches p J M).indices, ‖u i -
      contribution (branches p J M) (kernel w X Y ε D M b) e i‖ ≤
        1/(2:ℝ)^(pathBits d e + P)) :
    ‖(∑ i ∈ (branches p J M).indices, u i) - endpointSeries w X Y ε D J M b‖ ≤
      1/(2:ℝ)^P := by
  have hc : ((branches p J M).indices.card:ℝ) ≤ 2^pathBits d e := by
    unfold branches
    rw [Expansion.interval_size]
    exact_mod_cast hp.2
  rw [← endpoint w X Y p hj hm,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum hu).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp

def Values (p : Plan ℂ (d+d) (2*width e)) (r A : ℕ) :=
  ℕ → (i : ℕ) → (Fin d → Bool) → (branches p (8*r*r) (A+i)).ι → ℂ

def collect (p : Plan ℂ (d+d) (2*width e)) (r A : ℕ) (u : Values p r A)
    (j i : ℕ) (b : Fin d → Bool) :=
  ∑ t ∈ (branches p (8*r*r) (A+i)).indices, u j i b t

def Precise (p : Plan ℂ (d+d) (2*width e)) (r l₀ l₁ A : ℕ) (u : Values p r A) :=
  ∀ j ∈ range (l₀+1), ∀ i ∈ range (l₁+1), ∀ b, ∀ t ∈ (branches p (8*r*r) (A+i)).indices,
    ‖u j i b t - contribution (branches p (8*r*r) (A+i))
      (kernel w X Y (offset l₀ j) (8*r) (A+i) b) e t‖ ≤
        1/(2:ℝ)^(pathBits d e + guard (16*l₀) A l₁)

theorem sample_accuracy (p : Plan ℂ (d+d) (2*width e)) (hp : Scheduled p)
    (r l₀ l₁ A : ℕ) (hj : ((8*r*r:ℕ):ℤ) ≤ width e) (hm : ((A+l₁:ℕ):ℤ) ≤ width e)
    (u : Values p r A) (hu : Precise w X Y p r l₀ l₁ A u) :
    Samples w X Y r l₀ l₁ A (collect p r A u) := by
  intro j hj' i hi b
  have := mem_range.mp hi
  exact accuracy w X Y p hp hj (M := A+i) (by omega) _ _ b _ _ (hu j hj' i hi b)

end ECSolve.ShortBox.Endpoint
