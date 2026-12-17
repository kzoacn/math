import ECSolve.PaperCVPPrepare

/-! Bound every prefix scaling depth by the height of the reduced
metric on the unit cube and a linear term in the rank. -/
namespace ECSolve.Voronoi.Metric
open ShortBox Finset
variable {m : ℕ} (G : Metric m) (g : Metric (m+1))

def Cube (H : ℕ) := ∀ x, (∀ i, |x i| ≤ 1) → G.q x ≤ 2^H

theorem restrict_cube {H : ℕ} (h : g.Cube H) : g.restrict.Cube H := by
  intro x hx
  apply h (includeTail x)
  intro i
  cases i using Fin.cases with
  | zero => simp
  | succ i => exact hx i

theorem seed_cube {H : ℕ} (h : g.Cube H) (p : Pattern (m+1)) :
    g.q (seed p 0) ≤ 2^H := by
  apply h
  intro i
  cases i using Fin.cases <;> simp [seed] <;> omega

theorem chooseRep_cube {H : ℕ} (h : g.Cube H) (L : List (Vec m)) (p : Pattern (m+1)) :
    g.q (g.chooseRep L p).1 ≤ 2^H := by
  have hp : parity (seed p 0) = p := by simpa [shift] using shift_parity p 0 0
  refine (g.select_spec p _ hp (((offsets (limit (m+1))).map (g.trial L p)).map Prod.fst)
    ?_).2.1.trans (g.seed_cube h p)
  intro z hz
  obtain ⟨_,hx,rfl⟩ := List.mem_map.mp hz
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
  simp only [trial,material_eq,shift_parity]

theorem prepare_cube {H : ℕ} (h : G.Cube H) (x : Vec m) (hx : x ∈ G.prepare.1) :
    G.q x ≤ 2^H := by
  cases m with
  | zero => simp [prepare] at hx
  | succ m =>
    simp only [prepare,extendList,cache_eq,List.mem_append,List.mem_map] at hx
    rcases hx with ⟨_,⟨p,_,rfl⟩,rfl⟩ | ⟨_,⟨_,⟨p,_,rfl⟩,rfl⟩,rfl⟩
    · exact G.chooseRep_cube h _ _
    · simpa [q] using G.chooseRep_cube h G.restrict.prepare.1 p

theorem mixed_le {H : ℕ} {x y : Vec m} (hx : G.q x ≤ 2^H) (hy : G.q y ≤ 2^H) :
    |G.B x y| ≤ 2^H := by
  have hp := G.nonneg (x+y)
  have hn := G.nonneg (x-y)
  simp only [q,map_add,map_sub,AddMonoidHom.add_apply,AddMonoidHom.sub_apply] at *
  rw [abs_le]
  constructor <;> linarith [G.symm x y]

theorem target_bound {H : ℕ} (h : g.Cube H) (p : Pattern (m+1)) (t : ℤ)
    (ht : t ∈ offsets (limit (m+1))) (y : Vec m) (hy : y ∈ g.restrict.prepare.1) :
    g.target (seed p t) y ≤ 2^(H+(m+1)+2) := by
  let e : Vec (m+1) := Fin.cons (1:ℤ) 0
  have he : g.q e ≤ 2^H := h _ (by intro i; cases i using Fin.cases <;> simp [e])
  have hv : g.q (includeTail y) ≤ 2^H := g.restrict.prepare_cube (g.restrict_cube h) y hy
  have hs : seed p t = seed p 0 + (2*t) • e := by
    funext i
    cases i using Fin.cases <;> simp [seed,e]
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  rw [List.mem_range] at hi
  have ht' : |(i:ℤ)-limit (m+1)| ≤ (2:ℤ)^(m+1) := by
    rw [abs_le]
    rw [show (2:ℤ)^(m+1) = (limit (m+1):ℤ) by simp [limit]]
    omega
  rw [hs]
  simp only [target,AddMonoidHom.neg_apply,AddMonoidHom.comp_apply,map_add,map_zsmul,
    AddMonoidHom.add_apply,AddMonoidHom.smul_apply]
  rw [zsmul_eq_mul,Int.cast_id]
  have hu := g.mixed_le (g.seed_cube h p) hv
  have hw := g.mixed_le he hv
  have hm := mul_le_mul ht' hw (abs_nonneg _) (by positivity)
  rw [← abs_mul,abs_le] at hm
  rw [abs_le] at hu
  rw [pow_add,pow_add]
  nlinarith [show (1:ℤ) ≤ 2^(m+1) from one_le_pow₀ (by decide),
    mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ 2^(m+1) from one_le_pow₀ (by decide))
      (by positivity : (0:ℤ) ≤ 2^H)]

theorem heightBound_mono {h H : ℕ} (ha : h ≤ H) (hb : G.HeightBound h) :
    G.HeightBound H := by
  induction m with
  | zero => trivial
  | succ m ih =>
    rw [HeightBound] at hb ⊢
    exact ⟨ih _ hb.1,fun p t ht => (hb.2 p t ht).trans ha⟩

theorem cube_height {H : ℕ} (h : G.Cube H) : G.HeightBound (H+m+2) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    rw [HeightBound]
    refine ⟨G.restrict.heightBound_mono (by omega : H+m+2 ≤ _)
      (ih _ (G.restrict_cube h)),?_⟩
    intro p t ht
    apply Nat.clog_le_of_le_pow
    refine Finset.sup_le fun y hy => Int.toNat_le.mpr ?_
    push_cast
    exact G.target_bound h p t ht y (List.mem_toFinset.mp hy)

theorem prep_cube_work {H : ℕ} (h : G.Cube H) :
    G.prepare.2 ≤ 12*(1+(H+m+2))*24^m := G.prepare_budget (G.cube_height h)

end ECSolve.Voronoi.Metric
