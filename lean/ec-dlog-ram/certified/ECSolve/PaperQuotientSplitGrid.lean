import ECSolve.PaperQuotientSplitWeights

noncomputable section
namespace ECSolve.FineDigits.Slope
open ECIdentity Digits Joint Finset ShortBox Lifted
variable {A M g h k n d a : ℕ} {R : Type*} [CommRing R] {t : R}
  {ι : Type*} [Fintype ι] [LinearOrder ι]

def axes (h k : ℕ) : Fin (h+3*k) ≃ Axis h k :=
  (Fintype.equivFinOfCardEq (show Fintype.card (Axis h k) = h+3*k by simp [Axis,mul_comm])).symm

def encode (x : Aux h k) : Vec (h+3*k) := fun i =>
  coordinate (n := 1) (d := 0) (Fin.elim0,x) (axes h k i)

def decode (h k : ℕ) (z : Vec (h+3*k)) : Aux h k :=
  let c := z ∘ (axes h k).symm
  (fun i => c (.inl i),fun j => (c (.inr (j,0)), (c (.inr (j,1))).toNat,
    (c (.inr (j,2))).toNat))

theorem encode_eq (p : Point n d h k) (i : Fin (h+3*k)) :
    encode p.2 i = coordinate p (axes h k i) := by
  unfold encode
  cases axes h k i <;> rfl

@[simp] theorem decode_encode (x : Aux h k) : decode h k (encode x) = x := by
  simp [decode,encode,coordinate]

def levelsAt (s : Mode k) (u : Fin k → Fin (g+2)) := depths (h := h) s u ∘ axes h k

theorem levels_le (s : Mode k) (u : Fin k → Fin (g+2)) (i : Fin (h+3*k)) :
    levelsAt s u i ≤ 2*g := by
  unfold levelsAt Function.comp
  rcases axes h k i with j | ⟨j,r⟩
  · simp [depths]; omega
  · fin_cases r <;> simp [depths,lowDepth] <;> (try split_ifs) <;> omega

variable (B M g : ℕ) (bases : Bases R ι a) (b : Fin k → ℕ)
  (v : Fin h → Word n d → ι → ℤ) (w : Fin k → Word n d → ι → ℤ)
  (Q : Fin a → Word n d → ℤ) (s : Mode k) (Ω : Finset (Word n d))

open scoped Classical in
def raw (t : R) (u : Fin k → Fin (g+2)) (x : Word n d) (z : Vec (h+3*k)) :=
  let y := decode h k z
  if encode y = z ∧ ∀ j, admissible (b j) (s j) (y.2 j) then
    part B M g bases b v w Q s t u (x,y)
  else 0

theorem raw_encode (u : Fin k → Fin (g+2)) (x : Word n d) (y : Aux h k)
    (hy : y ∈ extras M h b s) :
    raw B M g bases b v w Q s t u x (encode y) =
      part B M g bases b v w Q s t u (x,y) := by
  have ha (j) : admissible (b j) (s j) (y.2 j) := by
    have hh := Fintype.mem_piFinset.mp (mem_product.mp hy).2 j
    unfold admissible
    split <;> simp_all only [tripleBox,firstInterval,secondInterval,thirdInterval,
      ite_true,ite_false,mem_product,mem_Icc,mem_range]
    tauto
  simp [raw,ha]

def radius (A h k D : ℕ) := (h+3*k) * (slack (A^2+1) D + carry A (cutoff A (h+3*k)))^2

theorem support (ht : t^(M+1) = 0) (u : Fin k → Fin (g+2)) (x : Word n d)
    (z : Vec (h+3*k)) (hne : raw B M g bases b v w Q s t u x z ≠ 0) :
    ∃ y ∈ extras M h b s, encode y = z ∧ active B M g s u (x,y) := by
  unfold raw at hne
  dsimp only at hne
  split at hne
  next hgood =>
    have he := nonzero_active B M g bases b v w Q s ht u _ hne
    refine ⟨_,?_,hgood.1,he⟩
    simp only [extras,mem_product,Fintype.mem_piFinset]
    exact ⟨fun i => span_of_degree _ (he.1 i),fun j => small_triple (hgood.2 j) (he.2 j).1⟩
  · contradiction

variable {D : ℕ}
theorem raw_sum (l : Level A (h+3*k)) (ht : t^(M+1) = 0) (ha : 0 < A)
    (hc : M ≤ D*((A^2+1)^g)^2) (hb : ∀ j, b j ≤ (A^2+1)^g)
    (u : Fin k → Fin (g+2)) (x : Word n d) :
    Grid.enumerate l (radius A h k D) (2*g) (levelsAt s u)
      (raw (A^2+1) M g bases b v w Q s t u x) =
      (l.D:R)^(2*g) * ∑ y ∈ extras M h b s, part (A^2+1) M g bases b v w Q s t u (x,y) := by
  rw [Grid.assemble l _ (levels_le s u) ((extras M h b s).image encode)]
  · rw [sum_image (show Set.InjOn encode ↑(extras M h b s) from
      (Function.LeftInverse.injective (decode_encode (h := h) (k := k))).injOn)]
    exact congrArg (_ * ·) (sum_congr rfl fun y hy => raw_encode _ _ _ _ _ _ _ _ _ _ _ _ hy)
  · intro z hz
    obtain ⟨y,hy,rfl,_⟩ := support _ _ _ _ _ _ _ _ _ ht u x z hz
    exact mem_image.mpr ⟨y,hy,rfl⟩
  · intro z hz
    obtain ⟨y,hy,rfl,he⟩ := support _ _ _ _ _ _ _ _ _ ht u x z hz
    apply Grid.covers_of_bound (D := slack (A^2+1) D) ha
    intro i
    rw [encode_eq (x,y)]
    exact active_bound (by positivity) hc hb
      (show (x,y) ∈ jointBox M h b s {x} from mem_product.mpr ⟨mem_singleton_self _,hy⟩)
      he (axes h k i)

/-- Lift before weighting, divide in the integers, then cast. Each
observable receives the already combined slope difference. -/
theorem lifted_sum (l : Level A (h+3*k)) (ht : t^(M+1) = 0) (ha : 0 < A)
    (hc : M ≤ D*((A^2+1)^g)^2) (hb : ∀ j, b j ≤ (A^2+1)^g)
    (u : Fin k → Fin (g+2)) (x : Word n d) (f : R → ℤ) (hf : f 0 = 0) :
    Grid.enumerate l (radius A h k D) (2*g) (levelsAt s u)
      (f ∘ raw (A^2+1) M g bases b v w Q s t u x) / (l.D:ℤ)^(2*g) =
      ∑ y ∈ extras M h b s, f (part (A^2+1) M g bases b v w Q s t u (x,y)) := by
  rw [Grid.assemble l _ (levels_le s u) ((extras M h b s).image encode)]
  · rw [Int.mul_ediv_cancel_left _ (by have := l.pos; positivity)]
    rw [sum_image (show Set.InjOn encode ↑(extras M h b s) from
      (Function.LeftInverse.injective (decode_encode (h := h) (k := k))).injOn)]
    exact sum_congr rfl fun y hy => congrArg f (raw_encode _ _ _ _ _ _ _ _ _ _ _ _ hy)
  · intro z hz
    obtain ⟨y,hy,rfl,_⟩ := support (A^2+1) M g bases b v w Q s ht u x z
      (fun e => hz ((congrArg f e).trans hf))
    exact mem_image.mpr ⟨y,hy,rfl⟩
  · intro z hz
    obtain ⟨y,hy,rfl,he⟩ := support (A^2+1) M g bases b v w Q s ht u x z
      (fun e => hz ((congrArg f e).trans hf))
    apply Grid.covers_of_bound (D := slack (A^2+1) D) ha
    intro i
    rw [encode_eq (x,y)]
    exact active_bound (by positivity) hc hb
      (show (x,y) ∈ jointBox M h b s {x} from mem_product.mpr ⟨mem_singleton_self _,hy⟩)
      he (axes h k i)

end ECSolve.FineDigits.Slope
