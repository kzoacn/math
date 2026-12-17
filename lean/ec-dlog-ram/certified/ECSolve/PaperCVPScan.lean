import ECSolve.PaperRounding

/-! Appendix A.2. Scan the list once per descent step, retaining a
maximizing ratio. The counter charges each evaluated list entry. -/
namespace ECSolve.Voronoi.Metric
open ShortBox Finset
variable {m : ℕ} (g : Metric m)

def ratio (s : Vec m →+ ℤ) (x : Vec m) : ℚ := (s x:ℚ) / (g.q x:ℚ)

def scan (s : Vec m →+ ℤ) : List (Vec m) → (Vec m × ℚ) × ℕ
  | [] => ((0,0),0)
  | x :: xs =>
    let r := scan s xs
    let a := g.ratio s x
    (if r.1.2 < a then (x,a) else r.1,r.2 + 1)

theorem scan_spec (s : Vec m →+ ℤ) (L : List (Vec m)) :
    (g.scan s L).2 = L.length ∧
    (g.scan s L).1.2 = g.ratio s (g.scan s L).1.1 ∧
    ∀ x ∈ L, g.ratio s x ≤ (g.scan s L).1.2 := by
  induction L with
  | nil => simp [scan,ratio]
  | cons x xs ih =>
    rw [scan]
    dsimp only
    refine ⟨by simp [ih.1],?_,?_⟩
    · split
      · rfl
      · exact ih.2.1
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · split <;> simp_all only [not_lt,le_refl]
      · have := ih.2.2 _ hy
        split
        · exact this.trans (by assumption : _ < _).le
        · exact this

def choose (s : Vec m →+ ℤ) (L : List (Vec m)) :=
  let u := g.scan s L
  (if 1 < u.1.2 then some u.1.1 else none,u.2)

theorem ratio_gt (s : Vec m →+ ℤ) (x : Vec m) :
    1 < g.ratio s x ↔ g.q x < s x := by
  by_cases hx : x = 0
  · simp [hx,ratio,q]
  have h : (0:ℚ) < g.q x := by exact_mod_cast g.pos x hx
  rw [ratio,lt_div_iff₀ h,one_mul]
  exact_mod_cast Iff.rfl

theorem choose_spec (s : Vec m →+ ℤ) (L : List (Vec m)) :
    match (g.choose s L).1 with
    | none => ∀ w ∈ L.toFinset, s w ≤ g.q w
    | some v => g.Best s v L.toFinset := by
  obtain ⟨_,he,hm⟩ := g.scan_spec s L
  let v := (g.scan s L).1.1
  have hm' (x) (hx : x ∈ L.toFinset) : g.ratio s x ≤ g.ratio s v :=
    (hm x (List.mem_toFinset.mp hx)).trans_eq he
  unfold choose
  dsimp only
  by_cases h : 1 < (g.scan s L).1.2
  · simp only [h,ite_true]
    have hv : g.q v < s v := (g.ratio_gt s v).mp (h.trans_eq he)
    have hn : v ≠ 0 := by intro h0; simp [h0,q] at hv
    refine ⟨hv,fun w hw => ?_⟩
    by_cases hz : w = 0
    · simp [hz,q]
    have hh := (div_le_div_iff₀ (by exact_mod_cast g.pos w hz : (0:ℚ) < g.q w)
      (by exact_mod_cast g.pos v hn : (0:ℚ) < g.q v)).mp (hm' w hw)
    rw [mul_comm]
    exact_mod_cast hh
  · simp only [h,ite_false]
    intro w hw
    exact le_of_not_gt fun he' =>
      h (((g.ratio_gt s w).mpr he').trans_le (hm w (List.mem_toFinset.mp hw)))

def material (x : Vec m) : Vec m :=
  let t := Vector.ofFn x
  fun i => t[i.val]

theorem material_eq (x : Vec m) : material x = x := by funext i; simp [material]

def walk (f : Vec m →+ ℤ) (L : List (Vec m)) : ℕ → Vec m → Vec m × ℕ
  | 0,x => (x,0)
  | n+1,x =>
    let t := g.choose (g.score f x) L
    match t.1 with
    | none => (x,t.2)
    | some v =>
      let z := walk f L n (material (x+v))
      (z.1,t.2 + z.2)

theorem walk_work (f : Vec m →+ ℤ) (L : List (Vec m)) (n : ℕ) (x : Vec m) :
    (g.walk f L n x).2 ≤ n * L.length := by
  induction n generalizing x with
  | zero => simp [walk]
  | succ n ih =>
    have ht : (g.choose (g.score f x) L).2 = L.length := (g.scan_spec _ _).1
    rw [walk,Nat.succ_mul]
    dsimp only
    split
    · simp [ht]
    · rename_i v _
      simp only [ht]
      exact (Nat.add_le_add_left (ih _) _).trans_eq (Nat.add_comm _ _)

theorem walk_bound (f : Vec m →+ ℤ) (L : List (Vec m)) (hs : g.Covers L.toFinset)
    (n : ℕ) (x : Vec m) (hx : g.cell2 f x)
    (bad : ¬ ∀ y, g.cost f (g.walk f L n x).1 ≤ g.cost f y) :
    ∃ S : Finset (Vec m), S.card = n+1 ∧
      ∀ z ∈ S, g.cell2 f z ∧ g.cost f z ≤ g.cost f x := by
  induction n generalizing x with
  | zero => exact ⟨{x},by simp,by simpa⟩
  | succ n ih =>
    have h := g.choose_spec (g.score f x) L
    rw [walk] at bad
    dsimp only at bad
    cases he : (g.choose (g.score f x) L).1 with
    | none =>
      rw [he] at h bad
      exact False.elim (bad (g.closest f x _ hs h))
    | some v =>
      rw [he] at h bad
      simp only [material_eq] at bad
      have hb : g.Best (g.score f x) v L.toFinset := h
      have hd := g.decrease f x v hb.1
      obtain ⟨S,hc,hu⟩ := ih _ (g.preserve f x v _ hs hx hb) bad
      have hn : x ∉ S := fun hh => hd.not_ge (hu x hh).2
      refine ⟨insert x S, by rw [card_insert_of_notMem hn,hc], fun z hz => ?_⟩
      rcases mem_insert.mp hz with rfl|hz
      · exact ⟨hx,le_rfl⟩
      exact ⟨(hu z hz).1,(hu z hz).2.trans hd.le⟩

theorem walk_correct (f : Vec m →+ ℤ) (L : List (Vec m)) (hs : g.Covers L.toFinset)
    (x : Vec m) (hx : g.cell2 f x) :
    ∀ y, g.cost f (g.walk f L (3^m) x).1 ≤ g.cost f y := by
  by_contra bad
  obtain ⟨S,hc,hu⟩ := g.walk_bound f L hs _ x hx bad
  have := g.cell_count f S fun z hz => (hu z hz).1
  omega

def search (g : Metric m) (f : Vec m →+ ℤ) (L : List (Vec m)) : ℕ → Vec m × ℕ
  | 0 => (0,0)
  | k+1 =>
    let prev := search g.twice f L k
    let w := g.walk f L (3^m) (material (prev.1 + prev.1))
    (w.1,prev.2+w.2)

theorem search_work (f : Vec m →+ ℤ) (L : List (Vec m)) (k : ℕ) :
    (g.search f L k).2 ≤ k * (3^m * L.length) := by
  induction k generalizing g with
  | zero => simp [search]
  | succ k ih =>
    rw [search,Nat.succ_mul]
    exact Nat.add_le_add (ih _) (g.walk_work _ _ _ _)

theorem search_correct (f : Vec m →+ ℤ) (L : List (Vec m)) (hs : g.Covers L.toFinset)
    (k : ℕ) (hb : ∀ w ∈ L.toFinset, f w ≤ 2^k*g.q w) :
    ∀ y, g.cost f (g.search f L k).1 ≤ g.cost f y := by
  induction k generalizing g with
  | zero =>
    apply g.closest f 0 _ hs
    simpa [score] using hb
  | succ k ih =>
    simp only [search,material_eq]
    apply g.walk_correct f L hs
    apply g.rescale
    apply ih _ (g.twice_covers hs)
    simpa only [twice_q,pow_succ,mul_assoc] using hb

def height (f : Vec m →+ ℤ) : List (Vec m) → ℕ
  | [] => 0
  | v::L => max (f v).toNat (height f L)

theorem height_eq (f : Vec m →+ ℤ) (L : List (Vec m)) :
    height f L = L.toFinset.sup (fun v => (f v).toNat) := by
  induction L with
  | nil => simp [height]
  | cons v L ih => simp [height,ih]

def run (f : Vec m →+ ℤ) (L : List (Vec m)) :=
  let z := g.search f L (Nat.clog 2 (height f L))
  (z.1,L.length + z.2)

theorem run_spec (f : Vec m →+ ℤ) (L : List (Vec m)) (hs : g.Covers L.toFinset) :
    ∀ y, g.cost f (g.run f L).1 ≤ g.cost f y := by
  apply g.search_correct f L hs
  intro w hw
  by_cases h : w = 0
  · simp [h,q]
  have he : (f w).toNat ≤ 2^(Nat.clog 2 (height f L)) := by
    rw [height_eq]
    exact (le_sup (f := fun v => (f v).toNat) hw).trans (Nat.le_pow_clog (by decide) _)
  exact ((Int.self_le_toNat _).trans (by exact_mod_cast he : ((f w).toNat:ℤ) ≤
    2^(Nat.clog 2 (height f L)))).trans (le_mul_of_one_le_right (by positivity) (g.pos w h))

theorem run_work (f : Vec m →+ ℤ) (L : List (Vec m)) :
    (g.run f L).2 ≤ (1+levels f L * 3^m) * L.length := by
  rw [run,levels,← height_eq,add_mul,one_mul,mul_assoc]
  exact Nat.add_le_add_left (g.search_work _ _ _) _

end ECSolve.Voronoi.Metric
