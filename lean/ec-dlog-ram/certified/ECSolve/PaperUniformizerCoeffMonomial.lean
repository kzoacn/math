import ECSolve.PaperUniformizerCoeffCoset

namespace ECSolve.FineDigits.Newton.Formula
open ShortBox.Lifted.Grid Signed ECIdentity Joint Boxes Scales Finset
variable {m g n h k B : ℕ} {R : Type*} [CommRing R]

def gate (B M b : ℕ) (q : Choice g) (p : ℤ × ℤ) : R :=
  match q with
  | none => if p.1 % 2 = 1 ∧ (b:ℤ)*halfIndex p.1 ≤ p.2 then 1 else 0
  | some i => band B M g i p.1 p.2 1

theorem band_mul (B M g i : ℕ) (ν k : ℤ) (x : R) :
    band B M g i ν k x = band B M g i ν k 1 * x := by
  unfold band Signed.half
  split_ifs <;> ring

theorem gate_energy (hB : 0 < B) (M b : ℕ) (i : Fin (g+1)) (p : ℤ × ℤ)
    (hg : (gate B M b (some i) p : R) ≠ 0) : 0 ≤ Signed.energy p.1 p.2 := by
  have hn : band B M g i p.1 p.2 (mono (1:R) 1 p.1 p.2) ≠ 0 := by
    rw [band_mul]
    simp only [mono,one_pow,mul_one,zp,one_zpow,Units.val_one]
    exact (Units.isUnit _).mul_left_eq_zero.not.mpr hg
  have ht := (PowerBudget.choose_bound (-p.1)).1
  rw [chooseTwo,show -p.1 * (-p.1-1) = p.1*(p.1+1) by ring] at ht
  unfold Signed.energy
  apply add_nonneg ht
  rcases orientation hB (Nat.le_of_lt_succ i.isLt) hn with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact mul_nonneg hu.le hv
  · exact mul_nonneg_of_nonpos_of_nonpos hu.le hv.le

theorem B_mono (t : R) (l : ℤ) :
    Boxes.B t l = t^(chooseTwo l).toNat * zp (-1:Rˣ) l := by
  have hh : chooseTwo l = (Duplication.degree l:ℤ) := by
    linarith only [twice_chooseTwo l,Duplication.twice_degree l]
  rw [B_quadratic,hh,Int.toNat_natCast,mul_comm]
  rfl

def extra (q : Choice g) (l : ℤ) (t : R) (z : Rˣ) (b : ℕ) :=
  if q.isSome then th t z b l else 1

theorem piece_mono (hB : 0 < B) (M b : ℕ) (t : R) (z : Rˣ) (q : Choice g) (p : ℤ × ℤ)
    (x : Fin n → ℤ) (r : Piece n) (hc : r.cone = q.isSome)
    (hu : eval x r.nu = p.1) (hy : eval x r.y = p.2)
    (hl : q = none → eval x r.l = halfIndex p.1) :
    extra q (eval x r.l) t z b * cell B M t z b True q p =
      gate B M b q p * t^(eval x r.degree).toNat *
        (zp (-1:Rˣ) (eval x r.sign) * zp z (eval x (r.argument b))) := by
  obtain ⟨hs,ha,hd⟩ := r.evals b x
  rw [hs,ha,hd,hc,hu,hy]
  cases q with
  | none =>
    simp only [extra,cell,gate,full,geomPiece,hl rfl,Option.isSome_none,Bool.false_eq_true,
      ite_false,ite_true,B_mono]
    split_ifs <;> first | ring1 | grind
  | some i =>
    simp only [extra,cell,Option.isSome_some,ite_true,th,B_mono]
    rw [band_mul]
    change _ * (gate B M b (some i) p * _) = _
    by_cases hg : (gate B M b (some i) p : R) = 0
    · simp [hg]
    rw [Int.toNat_add (PowerBudget.choose_bound _).1 (gate_energy hB M b i p hg),
      pow_add,zp_add,zp_add,mono]
    ring

theorem th_mono (t : R) (z : Rˣ) (l : ℤ) :
    th t z 1 l = t^(chooseTwo l).toNat * (zp (-1:Rˣ) l * zp z l) := by
  simp [th,B_mono,mul_assoc]

theorem lattice_split (q : Fin k → Choice g) (L : Layout (Slots h q) (Fin k) m)
    (b : Fin k → ℕ) (u : Fin h → Rˣ) (z : Fin k → Rˣ) (M B : ℕ) (t : R)
    (v : ShortBox.Vec m) (l : Fin k → ℤ)
    (hl : ∀ j (hj : (q j).isSome), l j = ((pack L).symm v).1 (.inr ⟨j,hj⟩)) :
    lattice L q (Signed.join q u z) (Signed.join q (fun _ : Fin h => 1) b) z b M B t univ v =
      (∏ i, th t (u i) 1 (((pack L).symm v).1 (.inl i))) *
      ∏ j, extra (q j) (l j) t (z j) (b j) * cell B M t (z j) (b j) True (q j)
        (((pack L).symm v).2 j) := by
  simp only [lattice,Fintype.prod_sum_type,Signed.join,Sum.elim_inl,Sum.elim_inr,mem_univ,
    prod_mul_distrib,mul_assoc]
  congr 2
  unfold extra
  rw [← prod_filter,prod_subtype (p := fun j => (q j).isSome)
    (univ.filter fun j => (q j).isSome) (by simp)]
  exact prod_congr rfl fun i _ => by rw [hl i i.property]

theorem piece_nonneg (hB : 0 < B) (M b : ℕ) (q : Choice g) (p : ℤ × ℤ)
    (x : Fin n → ℤ) (r : Piece n) (hc : r.cone = q.isSome)
    (hu : eval x r.nu = p.1) (hy : eval x r.y = p.2) (hg : (gate B M b q p : R) ≠ 0) :
    0 ≤ eval x r.degree := by
  rw [(r.evals b x).2.2,hc,hu,hy]
  cases q with
  | none => exact (PowerBudget.choose_bound _).1
  | some j => exact add_nonneg (PowerBudget.choose_bound _).1 (gate_energy hB M b j p hg)

theorem prod_toNat {ι : Type*} [Fintype ι] (t : R) (f : ι → ℤ) (hf : ∀ i, 0 ≤ f i) :
    (∏ i, t^(f i).toNat) = t^(∑ i, f i).toNat := by
  rw [prod_pow_eq_pow_sum]
  have h : ((∑ i, (f i).toNat : ℕ):ℤ) = ∑ i, f i := by
    simp only [Nat.cast_sum,Int.toNat_of_nonneg (hf _)]
  rw [← h,Int.toNat_natCast]

variable (q : Fin k → Choice g) (L : Layout (Slots h q) (Fin k) m) (A : ℕ)
  (e : Axis m (2*g) → Fin n) (b : Fin k → ℕ) (M B : ℕ) (p : Point m (2*g))

def gates : R :=
  ∏ j, gate B M (b j) (q j) (((pack L).symm (output A (levels L q) p)).2 j)

def totalDegree (l : Fin h → Formula n) (r : Fin k → Piece n) (x : Fin n → ℤ) :=
  (∑ i, chooseTwo (eval x (l i))) + ∑ j, eval x (r j).degree

theorem lattice_mono (u : Fin h → Rˣ) (z : Fin k → Rˣ) (t : R)
    (hB : 0 < B) (x : Fin n → ℤ) (hx : ∀ i, x (e i) = flat (high p) i) :
    let v := output A (levels L q) p
    let l := gridOrd q L A e (parity p)
    let r := gridPiece q L A e (parity p)
    lattice L q (Signed.join q u z) (Signed.join q (fun _ : Fin h => 1) b) z b M B t univ v =
      gates q L A b M B p * t^(totalDegree l r x).toNat *
      (∏ i, zp (-1:Rˣ) (eval x (l i)) * zp (u i) (eval x (l i))) *
      ∏ j, zp (-1:Rˣ) (eval x (r j).sign) * zp (z j) (eval x ((r j).argument (b j))) := by
  intro v l r
  obtain ⟨ho,hp⟩ := grid_eval q L A e p x hx
  rw [lattice_split q L b u z M B t v (fun j => eval x (r j).l)
    (fun j hj => (hp j).2.2.2.trans (dite_eq_left hj))]
  let y := ((pack L).symm v).2
  have he (j : Fin k) := piece_mono hB M (b j) t (z j) (q j) (y j) x (r j)
    (hp j).1 (hp j).2.1 (hp j).2.2.1 (fun h => (hp j).2.2.2.trans
      (dite_eq_right (by simp [h])))
  change (∏ i, th t (u i) 1 (((pack L).symm v).1 (.inl i))) *
      (∏ j, extra (q j) (eval x (r j).l) t (z j) (b j) *
        cell B M t (z j) (b j) True (q j) (y j)) = _
  have ho' (i) : ((pack L).symm v |>.1 (.inl i)) = eval x (l i) := (ho i).symm
  simp only [ho',th_mono,he,prod_mul_distrib]
  change _ * ((gates q L A b M B p * _) * _) = _
  by_cases hg : (gates q L A b M B p : R) = 0
  · simp [hg]
  have hn (j) : (gate B M (b j) (q j) (y j) : R) ≠ 0 :=
    fun h => hg (prod_eq_zero (mem_univ j) h)
  have hr (j) := piece_nonneg hB M (b j) (q j) (y j) x (r j)
    (hp j).1 (hp j).2.1 (hp j).2.2.1 (hn j)
  have hl (i) := (PowerBudget.choose_bound (eval x (l i))).1
  rw [prod_toNat _ _ hl,prod_toNat _ _ hr,totalDegree,
    Int.toNat_add (sum_nonneg fun i _ => hl i) (sum_nonneg fun j _ => hr j),pow_add]
  ring

end ECSolve.FineDigits.Newton.Formula
