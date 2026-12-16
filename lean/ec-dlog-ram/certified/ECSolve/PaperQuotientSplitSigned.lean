import ECSolve.PaperQuotientSplitBall

/-! Work with signed coordinates before separating slopes. No sign guard
on either coordinate is required on an individual separated summand. -/
namespace ECSolve.FineDigits.Signed
open ECIdentity Boxes Finset
variable {R : Type*} [CommRing R] {M B g : ℕ} {t : R}

def slope (B M j : ℕ) (ν k : ℤ) : Bool :=
  decide ((B:ℤ)^(2*j)*(2*k+1) ≤ 8*M*ν)

def half (B M g j : ℕ) (ν k : ℤ) (x : R) : R :=
  if (if j ≤ g then slope B M j ν k else decide (k < 0)) then x else 0

def band (B M g j : ℕ) (ν k : ℤ) (x : R) :=
  half B M g j ν k x - half B M g (j+1) ν k x

def cone (M : ℕ) (ν k : ℤ) (x : R) :=
  (if 2*k+1 ≤ 8*M*ν then x else 0) - (if k < 0 then x else 0)

theorem telescope (B M g : ℕ) (ν k : ℤ) (x : R) :
    ∑ j ∈ range (g+1), band B M g j ν k x = cone M ν k x := by
  unfold band
  rw [sum_range_sub' (fun j => half B M g j ν k x)]
  simp [half,slope,cone]

def energy (ν k : ℤ) := ν*(ν+1)/2 + ν*k

def mono (t : R) (z : Rˣ) (ν k : ℤ) :=
  zp (-1:Rˣ) ν * t^(energy ν k).toNat * zp z k

theorem reflect (ν k : ℤ) : energy (-ν) (-k-1) = energy ν k := by
  unfold energy
  rw [show -ν*(-ν+1) = ν*(ν+1) - ν*2 by ring,Int.sub_mul_ediv_right _ _ (by decide : (2:ℤ) ≠ 0)]
  ring

theorem mono_pos (t : R) (z : Rˣ) (ν k : ℕ) :
    mono t z ν k = K t ν k * zp z k := by
  have he : (energy ν k).toNat = tri ν + ν*k := by
    unfold energy tri
    rw [show (ν:ℤ)*(ν+1) = ((ν*(ν+1):ℕ):ℤ) by push_cast; ring]
    norm_cast
  simp [mono,he,K,A,zp,pow_add,mul_assoc]

theorem mono_neg (t : R) (z : Rˣ) (ν k : ℕ) :
    mono t z (-(ν:ℤ)) (-(k:ℤ)-1) = K t ν k * zp z (-(k:ℤ)-1) := by
  have hi : (-1:Rˣ)⁻¹ = -1 := by apply inv_eq_of_mul_eq_one_right; simp
  have he : (energy ν k).toNat = tri ν + ν*k := by
    unfold energy tri
    rw [show (ν:ℤ)*(ν+1) = ((ν*(ν+1):ℕ):ℤ) by push_cast; ring]
    norm_cast
  simp [mono,reflect,he,K,A,zp,pow_add,mul_assoc,zpow_neg,← inv_pow,hi]

theorem pair (ht : t^(M+1) = 0) (z : Rˣ) {ν k : ℕ} (hM : 0 < M) (hν : 1 ≤ ν) :
    let f := fun a b => cone M a b (mono t z a b)
    f ν k + f ν (-(k:ℤ)-1) + (f (-(ν:ℤ)) k + f (-(ν:ℤ)) (-(k:ℤ)-1)) =
      K t ν k * (zp z k - zp z (-(k:ℤ)-1)) := by
  have hm : 0 ≤ 8*(M:ℤ)*ν := by positivity
  have h₁ : (2*(k:ℤ)+1 ≤ 8*M * -(ν:ℤ)) = False := by apply eq_false; linarith
  have h₂ : 2*(-(k:ℤ)-1)+1 ≤ 8*M*ν := by linarith
  simp only [cone,h₁,h₂,mono_pos,mono_neg,ite_true,ite_false,ite_eq_right
    (by omega : ¬(k:ℤ) < 0),ite_eq_left (by omega : -(k:ℤ)-1 < 0)]
  by_cases hk : M < k
  · simp [K_outside ht hν (Or.inr hk)]
  have hh : (1:ℤ) ≤ ν := by omega
  have hp : 2*(k:ℤ)+1 < 8*M*ν := by
    have : (k:ℤ) ≤ M := by omega
    nlinarith
  rw [ite_eq_left hp.le,ite_eq_right (by linarith : ¬2*(-(k:ℤ)-1)+1 ≤ 8*M * -(ν:ℤ))]
  ring

theorem split_range (f : ℤ → R) (M : ℕ) :
    ∑ ν ∈ Icc (-(M:ℤ)) (M:ℤ), f ν =
      f 0 + ∑ ν ∈ Icc 1 M, (f ν + f (-(ν:ℤ))) := by
  let P := (Icc 1 M).image (fun i : ℕ => (i:ℤ))
  let N := (Icc 1 M).image (fun i : ℕ => -(i:ℤ))
  have he : Icc (-(M:ℤ)) (M:ℤ) = insert 0 (P ∪ N) := by
    ext i
    simp only [P,N,mem_insert,mem_union,mem_image,mem_Icc]
    constructor
    · intro hi
      rcases lt_trichotomy i 0 with h|h|h
      · exact Or.inr (Or.inr ⟨(-i).toNat,by omega⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨i.toNat,by omega⟩)
    · rintro (rfl|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩) <;> omega
  have hd : Disjoint P N := by
    rw [disjoint_left]
    intro i hp hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hp
    obtain ⟨n,hn,he⟩ := mem_image.mp hn
    rw [mem_Icc] at hn
    omega
  have hz : 0 ∉ P ∪ N := by simp [P,N]
  rw [he,sum_insert hz,sum_union hd,sum_add_distrib]
  unfold P N
  rw [sum_image (by intro i _ j _ e; simpa using e),sum_image (by intro i _ j _ e; simpa using e)]

theorem signed_tail (ht : t^(M+1) = 0) (hM : 0 < M) (z : Rˣ) :
    tail M t z =
    ∑ ν ∈ Icc (-(M:ℤ)) (M:ℤ), ∑ k ∈ Icc (-(M:ℤ)-1) (M:ℤ),
      cone M ν k (mono t z ν k) := by
  let f := fun a b => cone M a b (mono t z a b)
  have hk (ν : ℤ) : ∑ k ∈ Icc (-(M:ℤ)-1) (M:ℤ), f ν k =
      ∑ i ∈ range (M+1), (f ν i + f ν (-(i:ℤ)-1)) := by
    have h := pair_idx M (fun x => f ν (-x))
    simp only [neg_neg,neg_add,← sub_eq_add_neg] at h
    refine Eq.trans ?_ h
    refine sum_bij' (fun i _ => -i) (fun i _ => -i) ?_ ?_ ?_ ?_ ?_ <;>
      simp [spanIdx,mem_Icc] <;> intros <;> omega
  have hz (k : ℤ) : f 0 k = 0 := by
    simp [f,cone,show 2*k < 0 ↔ k < 0 by omega]
  change tail M t z = ∑ ν ∈ Icc (-(M:ℤ)) (M:ℤ), ∑ k ∈ Icc (-(M:ℤ)-1) (M:ℤ), f ν k
  rw [split_range]
  simp only [hz,sum_const_zero,zero_add,hk]
  unfold tail
  refine sum_congr rfl fun ν hν => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => (pair ht z hM (mem_Icc.mp hν).1).symm

theorem block_Ico (z : Rˣ) {b : ℕ} (hb : 0 < b) (j : ℕ) :
    block z b j = ∑ w ∈ Ico (-(b:ℤ)*j) ((b:ℤ)*(j+1)), zp z w := by
  rw [block,← sum_product']
  refine sum_bij' (fun p _ => (b:ℤ)*p.1+p.2)
    (fun w _ => (w / b,(w % b).toNat)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨u,r⟩ h
    simp only [mem_product,mem_range,mem_Icc] at h
    simp only [mem_Ico]
    constructor <;> nlinarith [show (r:ℤ) < b by omega]
  · intro w hw
    rw [mem_Ico] at hw
    have hb' : (0:ℤ) < b := by omega
    have h₀ := Int.emod_nonneg w hb'.ne'
    have h₁ := Int.emod_lt_of_pos w hb'
    have h₂ : -(j:ℤ) ≤ w / b := (Int.le_ediv_iff_mul_le hb').mpr (by linarith [hw.1])
    have h₃ : w / b < j+1 := (Int.ediv_lt_iff_lt_mul hb').mpr (by linarith [hw.2])
    simp only [mem_product,mem_Icc,mem_range]
    omega
  · rintro ⟨u,r⟩ h
    simp only [mem_product,mem_range,mem_Icc] at h
    have hb' : (0:ℤ) < b := by omega
    have hr : (r:ℤ) < b := by omega
    simp [add_comm ((b:ℤ)*u),Int.add_mul_ediv_left _ _ hb'.ne',
      Int.add_mul_emod_self_left,Int.ediv_eq_zero_of_lt (by omega : 0 ≤ (r:ℤ)) hr,
      Int.emod_eq_of_lt (by omega : 0 ≤ (r:ℤ)) hr]
  · intro w _
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (b:ℤ) ≠ 0)),add_comm,Int.emod_add_mul_ediv]
  · intros; rfl

def geomPiece (t : R) (z : Rˣ) (b : ℕ) (l w : ℤ) :=
  if (b:ℤ)*l ≤ w then Boxes.B t l * zp z w else 0

theorem geom_pair (t : R) (z : Rˣ) (b j : ℕ) (w : ℤ) :
    geomPiece t z b (-(j:ℤ)) w + geomPiece t z b (j+1:ℤ) w =
      if w ∈ Ico (-(b:ℤ)*j) ((b:ℤ)*(j+1)) then A t j * zp z w else 0 := by
  simp only [geomPiece,B_neg,B_pos,mem_Ico,neg_mul,mul_neg]
  have hh : -((b:ℤ)*j) ≤ b*(j+1:ℤ) := by nlinarith
  split_ifs <;> first | omega | ring

def wide (b M : ℕ) := Ico (-(b:ℤ)*M) ((b:ℤ)*(M+1))

theorem signed_geom (t : R) (z : Rˣ) {b : ℕ} (hb : 0 < b) (M : ℕ) :
    geomTheta M t z b =
      ∑ l ∈ spanIdx M, ∑ w ∈ wide b M, geomPiece t z b l w := by
  rw [geomTheta,pair_idx]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_add_distrib,block_Ico z hb,mul_sum]
  simp_rw [geom_pair]
  rw [← sum_filter]
  congr 1
  ext w
  simp only [mem_filter,wide,mem_Ico]
  have h : (j:ℤ) ≤ M := by rw [mem_range] at hj; omega
  constructor
  · intro hh
    exact ⟨⟨by nlinarith [hh.1],by nlinarith [hh.2]⟩,hh⟩
  exact And.right

theorem signed_four (ht : t^(M+1) = 0) (hM : 0 < M) (z : Rˣ)
    {b : ℕ} (hb : 0 < b) (B g : ℕ) :
    fourBoxes M t z b =
      (∑ l ∈ spanIdx M, ∑ w ∈ wide b M, geomPiece t z b l w) +
      theta M t z b * ∑ j ∈ range (g+1),
        ∑ ν ∈ Icc (-(M:ℤ)) (M:ℤ), ∑ k ∈ Icc (-(M:ℤ)-1) (M:ℤ),
          band B M g j ν k (mono t z ν k) := by
  rw [fourBoxes_eq ht,signed_geom t z hb,signed_tail ht hM]
  congr 2
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun ν _ => ?_
  rw [sum_comm (s := range (g+1))]
  exact sum_congr rfl fun k _ => (telescope B M g ν k _).symm

theorem orientation {z : Rˣ} {ν k : ℤ} (hB : 0 < B) {j : ℕ} (_hj : j ≤ g)
    (hn : band B M g j ν k (mono t z ν k) ≠ 0) :
    (0 < ν ∧ 0 ≤ k) ∨ (ν < 0 ∧ k < 0) := by
  have hp (i : ℕ) : 0 < (B:ℤ)^(2*i) := by positivity
  have he (hν : ν ≤ 0) (hk : 0 ≤ k) (i : ℕ) : slope B M i ν k = false := by
    simp only [slope,decide_eq_false_iff_not]
    exact not_le.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hν).trans_lt
      (mul_pos (hp i) (by omega)))
  have hf (hν : 0 ≤ ν) (hk : k < 0) (i : ℕ) : slope B M i ν k = true := by
    simp only [slope,decide_eq_true_eq]
    exact (mul_nonpos_of_nonneg_of_nonpos (hp i).le (by omega)).trans (by positivity)
  by_cases hk : 0 ≤ k
  · left
    refine ⟨?_,hk⟩
    by_contra! h
    exact hn (by simp [band,half,he h hk,not_lt.mpr hk])
  right
  refine ⟨?_,by omega⟩
  by_contra! h
  exact hn (by simp [band,half,hf h (lt_of_not_ge hk),lt_of_not_ge hk])

theorem signed_support (ht : t^(M+1) = 0) (z : Rˣ) {ν k : ℤ} (hB : 0 < B)
    {j : ℕ} (hj : j ≤ g) (hn : band B M g j ν k (mono t z ν k) ≠ 0) :
    ν ∈ Icc (-(M:ℤ)) (M:ℤ) ∧ k ∈ Icc (-(M:ℤ)-1) (M:ℤ) := by
  have he : mono t z ν k ≠ 0 := fun h => hn (by simp [h,band,half])
  simp only [mem_Icc]
  rcases orientation hB hj hn with ⟨hν,hk⟩ | ⟨hν,hk⟩
  · obtain ⟨a,rfl⟩ : ∃ a : ℕ, ν = a := ⟨ν.toNat,by omega⟩
    obtain ⟨r,rfl⟩ : ∃ r : ℕ, k = r := ⟨k.toNat,by omega⟩
    by_contra! h
    exact he (by rw [mono_pos,K_outside ht (by omega) (by omega),zero_mul])
  · obtain ⟨a,rfl⟩ : ∃ a : ℕ, ν = -(a:ℤ) := ⟨(-ν).toNat,by omega⟩
    obtain ⟨r,rfl⟩ : ∃ r : ℕ, k = -(r:ℤ)-1 := ⟨(-k-1).toNat,by omega⟩
    by_contra! h
    exact he (by rw [mono_neg,K_outside ht (by omega) (by omega),zero_mul])

end ECSolve.FineDigits.Signed
