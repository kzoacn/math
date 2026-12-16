import ECSolve.PaperVoronoi

/-! Scaling for arbitrary targets in Appendix A.2. Doubling the metric
instead of dividing the target keeps the entire computation integral. -/
namespace ECSolve.Voronoi.Metric
open ShortBox Finset
variable {m : ℕ} (g : Metric m)

def twice : Metric m where
  B := (2:ℤ) • g.B
  symm x y := by simp [g.symm x y]
  pos x h := by simpa using mul_pos (by decide : (0:ℤ) < 2) (g.pos x h)

theorem twice_q (w : Vec m) : g.twice.q w = 2*g.q w := by
  simp [twice,q,two_mul]

theorem twice_covers {S : Finset (Vec m)} (hs : g.Covers S) : g.twice.Covers S := by
  intro w
  obtain ⟨v,hv,hq,h⟩ := hs w
  exact ⟨v,hv,by rw [twice_q,twice_q]; omega,h⟩

theorem rescale (f : Vec m →+ ℤ) (x : Vec m)
    (h : ∀ y, g.twice.cost f x ≤ g.twice.cost f y) : g.cell2 f (x+x) := by
  intro w
  have hi := h (x+w)
  simp only [AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id,cost,twice,q,score,map_add,AddMonoidHom.add_apply,AddMonoidHom.sub_apply] at hi ⊢
  linarith [g.symm x w]

def query (g : Metric m) (f : Vec m →+ ℤ) (L : List (Vec m)) : ℕ → Vec m
  | 0 => 0
  | k+1 =>
    let a := Vector.ofFn (query g.twice f L k)
    let x : Vec m := fun i => a[i.val]
    g.descend f L (3^m) (x+x)

theorem query_correct (f : Vec m →+ ℤ) (L : List (Vec m)) (hs : g.Covers L.toFinset)
    (k : ℕ) (hb : ∀ w ∈ L.toFinset, f w ≤ 2^k*g.q w) :
    ∀ y, g.cost f (g.query f L k) ≤ g.cost f y := by
  induction k generalizing g with
  | zero =>
    rw [query]
    apply g.closest f 0 _ hs
    simpa [score] using hb
  | succ k ih =>
    rw [query]
    simp only [Vector.getElem_ofFn, Fin.eta]
    apply g.descend_correct f L hs
    apply g.rescale
    apply ih _ (g.twice_covers hs)
    simpa only [twice_q,pow_succ,mul_assoc] using hb

def levels (f : Vec m →+ ℤ) (L : List (Vec m)) :=
  Nat.clog 2 (L.toFinset.sup fun v => (f v).toNat)

theorem solve (f : Vec m →+ ℤ) (L : List (Vec m)) (hs : g.Covers L.toFinset) :
    ∀ y, g.cost f (g.query f L (levels f L)) ≤ g.cost f y := by
  apply g.query_correct f L hs
  intro w hw
  by_cases h : w = 0
  · simp [h,q]
  have he : (f w).toNat ≤ 2^(levels f L) :=
    (le_sup (f := fun v => (f v).toNat) hw).trans (Nat.le_pow_clog (by decide) _)
  have hu : f w ≤ (2:ℤ)^levels f L := by
    exact (Int.self_le_toNat _).trans (by exact_mod_cast he)
  exact hu.trans (le_mul_of_one_le_right (by positivity) (g.pos w h))

def parity (x : Vec m) : Fin m → Fin 2 := fun i => ⟨(x i % 2).toNat, by omega⟩

theorem representative (p : Fin m → Fin 2) :
    ∃ v : Vec m, parity v = p ∧ ∀ w, parity w = p → g.q v ≤ g.q w := by
  classical
  have h : ∃ n : ℕ, ∃ v : Vec m, parity v = p ∧ (g.q v).toNat = n := by
    let v : Vec m := fun i => (p i).val
    refine ⟨_, v, ?_, rfl⟩
    funext i
    apply Fin.ext
    simp only [parity,v]
    omega
  obtain ⟨v,hv,he⟩ := Nat.find_spec h
  refine ⟨v,hv,fun w hw => ?_⟩
  have hh := Nat.find_min' h (m := (g.q w).toNat) ⟨w,hw,rfl⟩
  have := g.nonneg w
  omega

theorem small_cover :
    ∃ S : Finset (Vec m), g.Covers S ∧ S.card ≤ 2*2^m := by
  choose rep hr hmin using g.representative
  let S := univ.image rep
  refine ⟨S ∪ S.image Neg.neg, ?_, ?_⟩
  · intro w
    let v := rep (parity w)
    have hv : v ∈ S := mem_image.mpr ⟨_,mem_univ _,rfl⟩
    refine ⟨v,Or.inr ⟨mem_union_left _ hv,mem_union_right _ (mem_image_of_mem _ hv)⟩,
      hmin _ w rfl,fun i => (w i-v i)/2,?_⟩
    funext i
    have hh : parity v = parity w := hr _
    have hi := congrArg Fin.val (congrFun hh i)
    simp only [parity,Pi.sub_apply,Pi.add_apply] at hi ⊢
    omega
  · have hs : S.card ≤ 2^m := card_image_le.trans (by simp)
    exact (card_union_le _ _).trans (by
      have : (S.image Neg.neg).card ≤ S.card := card_image_le
      omega)

end ECSolve.Voronoi.Metric
