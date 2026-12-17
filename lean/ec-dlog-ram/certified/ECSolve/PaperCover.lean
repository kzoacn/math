import ECSolve.PaperPrefix

/-! Reuse one covering list per prefix, with bounded enumeration of the
new coefficient. -/
namespace ECSolve.Voronoi.Metric
open ShortBox
variable {m : ℕ}

def extend (b : Fin 2) (p : Pattern m) : Pattern (m+1) := Fin.cons b p

def patterns : (n : ℕ) → List (Pattern n)
  | 0 => [fun _ => 0]
  | n+1 =>
    let ps := patterns n
    ps.map (extend 0) ++ ps.map (extend 1)

theorem patterns_length (n : ℕ) : (patterns n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [patterns,ih,pow_succ]; omega

theorem patterns_mem (p : Pattern m) : p ∈ patterns m := by
  induction m with
  | zero =>
    have h : p = fun _ => 0 := by funext i; exact Fin.elim0 i
    simp [patterns,h]
  | succ n ih =>
    let t : Pattern n := fun i => p i.succ
    have he : extend (p 0) t = p := by
      funext i
      cases i using Fin.cases <;> rfl
    simp only [patterns,List.mem_append,List.mem_map]
    rcases (show p 0 = 0 ∨ p 0 = 1 by omega) with h|h
    · exact Or.inl ⟨t,ih t,h ▸ he⟩
    · exact Or.inr ⟨t,ih t,h ▸ he⟩

def offsets (N : ℕ) := (List.range (2*N+1)).map fun (i : ℕ) => (i:ℤ)-N

theorem offsets_mem {N : ℕ} {t : ℤ} (h : |t| ≤ N) : t ∈ offsets N := by
  rw [abs_le] at h
  unfold offsets
  rw [List.mem_map]
  refine ⟨(t+N).toNat,?_,by omega⟩
  rw [List.mem_range]
  omega

@[noinline] def store (xs : List (Vec m)) := xs.map Vector.ofFn

def cache (xs : List (Vec m)) : List (Vec m) :=
  (store xs).map fun v i => v[i.val]

@[simp] theorem cache_eq (xs : List (Vec m)) : cache xs = xs := by
  simp [cache,store,Function.comp_def]

def select (g : Metric m) (x : Vec m) : List (Vec m) → Vec m
  | [] => x
  | y::ys => select g (if g.q y ≤ g.q x then y else x) ys

theorem select_spec (g : Metric m) (p : Pattern m) (x : Vec m) (hx : parity x = p)
    (xs : List (Vec m)) (hs : ∀ y ∈ xs, parity y = p) :
    parity (g.select x xs) = p ∧ g.q (g.select x xs) ≤ g.q x ∧
      ∀ y ∈ xs, g.q (g.select x xs) ≤ g.q y := by
  induction xs generalizing x with
  | nil => simp [select,hx]
  | cons y ys ih =>
    have hys : ∀ z ∈ ys, parity z = p := fun z hz => hs z (by simp [hz])
    rw [select]
    split
    next h =>
      obtain ⟨he,hl,hu⟩ := ih y (hs y (by simp)) hys
      exact ⟨he,hl.trans h,by simpa using And.intro hl hu⟩
    next h =>
      obtain ⟨he,hl,hu⟩ := ih x hx hys
      exact ⟨he,hl,by simpa using And.intro (hl.trans (le_of_not_ge h)) hu⟩

def winner (g : Metric (m+1)) (L : List (Vec m)) (N : ℕ) (p : Pattern (m+1)) :=
  g.select (seed p 0) (cache ((offsets N).map (g.candidate L p)))

def build (g : Metric (m+1)) (L : List (Vec m)) (N : ℕ) :=
  let reps := (patterns (m+1)).map (g.winner L N)
  cache (reps ++ reps.map Neg.neg)

def Bounded (g : Metric (m+1)) (N : ℕ) : Prop :=
  ∀ w, ∃ v, parity v = parity w ∧ g.q v ≤ g.q w ∧ |v 0 / 2| ≤ (N:ℤ)

theorem build_correct (g : Metric (m+1)) (L : List (Vec m)) (N : ℕ)
    (hs : g.restrict.Covers L.toFinset) (hb : g.Bounded N) :
    g.Covers (g.build L N).toFinset := by
  rw [build]
  simp only [cache_eq]
  intro w
  obtain ⟨v,hv,hq,ht⟩ := hb w
  let p := parity v
  let u := g.winner L N p
  have hu : u ∈ (patterns (m+1)).map (g.winner L N) :=
    List.mem_map.mpr ⟨p,patterns_mem _,rfl⟩
  have hp : parity (seed p 0) = p := by
    simpa [shift] using shift_parity p 0 0
  obtain ⟨he,_,hl⟩ := g.select_spec p _ hp ((offsets N).map (g.candidate L p)) (by
    intro z hz
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
    exact shift_parity _ _ _)
  have hle : g.q u ≤ g.q v := by
    unfold u winner
    rw [cache_eq]
    exact (hl _ (List.mem_map.mpr ⟨_,offsets_mem ht,rfl⟩)).trans (g.candidate_le L hs v)
  refine ⟨u, Or.inr ⟨List.mem_toFinset.mpr (List.mem_append_left _ hu),
    List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨u,hu,rfl⟩))⟩,
    hle.trans hq,fun i => (w i-u i)/2,?_⟩
  funext i
  have hpar : parity u = parity w := by simpa only [u,winner,cache_eq] using he.trans hv
  have hi := congrArg Fin.val (congrFun hpar i)
  simp only [parity,Pi.sub_apply,Pi.add_apply] at hi ⊢
  omega

def cover (N : ℕ → ℕ) : {n : ℕ} → Metric n → List (Vec n)
  | 0, _ => []
  | n+1, g => g.build (cover N g.restrict) (N (n+1))

def Ready (N : ℕ → ℕ) : {n : ℕ} → Metric n → Prop
  | 0, _ => True
  | n+1, g => g.Bounded (N (n+1)) ∧ Ready N g.restrict

theorem cover_correct (N : ℕ → ℕ) (g : Metric m) (h : Ready N g) :
    g.Covers (cover N g).toFinset := by
  induction m with
  | zero =>
    intro w
    have he : w = 0 := by funext i; exact Fin.elim0 i
    exact ⟨w,Or.inl he,le_rfl,0,by simp⟩
  | succ n ih =>
    rw [Ready] at h
    rw [cover]
    exact g.build_correct _ _ (ih _ h.2) h.1

theorem cover_length (N : ℕ → ℕ) (g : Metric m) :
    (cover N g).length ≤ 2*2^m := by
  cases m with
  | zero => simp [cover]
  | succ n => simp [cover,build,patterns_length,two_mul]

def nearest (N : ℕ → ℕ) (g : Metric m) (f : Vec m →+ ℤ) :=
  let L := cover N g
  g.query f L (levels f L)

theorem nearest_correct (N : ℕ → ℕ) (g : Metric m) (h : Ready N g) (f : Vec m →+ ℤ) :
    ∀ y, g.cost f (g.nearest N f) ≤ g.cost f y :=
  g.solve f _ (cover_correct N g h)

end ECSolve.Voronoi.Metric
