import ECSolve.PaperCVPMetric

/-! Count the actual prefix queries in the integral preprocessing.
Charge a visit for each element of the level and descent scans, plus a
comparison for each candidate in the final selection. -/
namespace ECSolve.Voronoi.Metric
open ShortBox Finset
variable {m : ℕ} (g : Metric (m+1))

def trial (L : List (Vec m)) (p : Pattern (m+1)) (t : ℤ) :=
  let x := seed p t
  let z := g.restrict.run (g.target x) L
  (material (shift x z.1),z.2+1)

theorem trial_le (L : List (Vec m)) (hs : g.restrict.Covers L.toFinset)
    (w : Vec (m+1)) :
    g.q (g.trial L (parity w) (w 0 / 2)).1 ≤ g.q w := by
  let u := seed (parity w) (w 0 / 2)
  let x : Vec m := fun i => w i.succ / 2
  have he : shift u x = w := by
    funext i
    cases i using Fin.cases <;> simp [shift,u,seed,parity,x] <;> omega
  have h := g.restrict.run_spec (g.target u) L hs x
  calc
    _ ≤ g.q (shift u x) := by
      simp only [trial,material_eq,shift_cost]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by decide))
    _ = _ := congrArg g.q he

def chooseRep (L : List (Vec m)) (p : Pattern (m+1)) :=
  let xs := (offsets (limit (m+1))).map (g.trial L p)
  (g.select (seed p 0) (xs.map Prod.fst),(xs.map Prod.snd).sum)

def extendList (L : List (Vec m)) :=
  let xs := (patterns (m+1)).map (g.chooseRep L)
  let reps := xs.map Prod.fst
  (cache (reps ++ reps.map Neg.neg),(xs.map Prod.snd).sum)

theorem extendList_correct (L : List (Vec m)) (hs : g.restrict.Covers L.toFinset)
    (hb : g.Bounded (limit (m+1))) : g.Covers (g.extendList L).1.toFinset := by
  let R := ((patterns (m+1)).map (g.chooseRep L)).map Prod.fst
  change g.Covers (cache (R ++ R.map Neg.neg)).toFinset
  rw [cache_eq]
  intro w
  obtain ⟨v,hv,hq,ht⟩ := hb w
  let p := parity v
  let u := (g.chooseRep L p).1
  have hu : u ∈ R :=
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨p,patterns_mem _,rfl⟩,rfl⟩
  have hp : parity (seed p 0) = p := by simpa [shift] using shift_parity p 0 0
  obtain ⟨he,_,hl⟩ := g.select_spec p _ hp
      (((offsets (limit (m+1))).map (g.trial L p)).map Prod.fst) (by
    intro z hz
    obtain ⟨_,hx,rfl⟩ := List.mem_map.mp hz
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    simp only [trial,material_eq,shift_parity])
  have hle : g.q u ≤ g.q v :=
    (hl _ (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,offsets_mem ht,rfl⟩,rfl⟩)).trans
      (g.trial_le L hs v)
  refine ⟨u, Or.inr ⟨List.mem_toFinset.mpr (List.mem_append_left _ hu),
    List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨u,hu,rfl⟩))⟩,
    hle.trans hq,fun i => (w i-u i)/2,?_⟩
  funext i
  have hpar : parity u = parity w := he.trans hv
  have hi := congrArg Fin.val (congrFun hpar i)
  simp only [parity,Pi.sub_apply,Pi.add_apply] at hi ⊢
  omega

def prepare : {r : ℕ} → Metric r → List (Vec r) × ℕ
  | 0,_ => ([],0)
  | _+1,G =>
    let p := prepare G.restrict
    let t := G.extendList p.1
    (t.1,p.2+t.2)

variable (G : Metric m)

theorem prepare_correct (h : G.Reduced) : G.Covers G.prepare.1.toFinset := by
  induction m with
  | zero =>
    intro w
    have he : w = 0 := Subsingleton.elim _ _
    exact ⟨w,Or.inl he,le_rfl,0,by simp⟩
  | succ m ih =>
    rw [Reduced] at h
    exact G.extendList_correct _ (ih G.restrict h.2) (G.good_bounded h.1)

theorem prepare_length : G.prepare.1.length ≤ 2 * 2^m := by
  cases m with
  | zero => simp [prepare]
  | succ m => simp [prepare,extendList,patterns_length,two_mul]

def HeightBound (H : ℕ) : {r : ℕ} → Metric r → Prop
  | 0,_ => True
  | n+1,A =>
    HeightBound H A.restrict ∧
      ∀ p, ∀ t ∈ offsets (limit (n+1)),
        levels (A.target (seed p t)) A.restrict.prepare.1 ≤ H

theorem visits (G : Metric m) (f : Vec m →+ ℤ) (L : List (Vec m))
    (hl : L.length ≤ 2 * 2^m) {H : ℕ} (hh : levels f L ≤ H) :
    (G.run f L).2 ≤ 2*(1+H)*6^m := by
  refine (G.run_work f L).trans ?_
  have he : 1 + levels f L * 3^m ≤ (1 + H) * 3^m := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add (one_le_pow₀ (by decide)) (Nat.mul_le_mul_right _ hh)
  refine (Nat.mul_le_mul he hl).trans_eq ?_
  rw [show 6^m = 3^m * 2^m by rw [← mul_pow]; rfl]
  ring

theorem sum_work {α β : Type} (L : List α) (f : α → β × ℕ) (K : ℕ)
    (h : ∀ x ∈ L, (f x).2 ≤ K) :
    ((L.map f).map Prod.snd).sum ≤ L.length * K := by
  refine (List.sum_le_length_nsmul _ K ?_).trans_eq (by simp)
  intro y hy
  obtain ⟨_,hz,rfl⟩ := List.mem_map.mp hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact h _ hx

theorem prepare_visits {H : ℕ} (h : G.HeightBound H) :
    G.prepare.2 ≤ calls m * (2*(1+H)*6^m+1) := by
  induction m with
  | zero => simp [prepare,calls]
  | succ m ih =>
    rw [HeightBound] at h
    rw [calls,add_mul]
    refine Nat.add_le_add ((ih _ h.1).trans (Nat.mul_le_mul_left _ ?_)) ?_
    · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
        (by decide) (Nat.le_succ _))) _
    rw [mul_assoc (patterns _).length]
    apply sum_work
    intro p _
    apply sum_work
    intro t ht
    refine Nat.add_le_add_right ((visits G.restrict _ _ G.restrict.prepare_length
      (h.2 p t ht)).trans ?_) _
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

theorem prepare_budget {H : ℕ} (h : G.HeightBound H) :
    G.prepare.2 ≤ 12*(1+H)*24^m := by
  refine (G.prepare_visits h).trans ?_
  have he : 2*(1+H)*6^m+1 ≤ 3*(1+H)*6^m := by
    nlinarith [show 1 ≤ 6^m from one_le_pow₀ (by decide)]
  refine (Nat.mul_le_mul (calls_le m) he).trans_eq ?_
  rw [show 24^m = 4^m * 6^m by rw [← mul_pow]; rfl]
  ring

end ECSolve.Voronoi.Metric
