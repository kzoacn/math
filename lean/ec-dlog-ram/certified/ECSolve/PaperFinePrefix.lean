import ECSolve.PaperFineDigits

namespace ECSolve.FineDigits
open ECIdentity Digits Pullback Finset
attribute [local instance] Pullback.colOrder
variable {D E R S : Type*} [AddCommGroup D] [AddCommGroup E]
    [CommRing R] [IsDomain R] [CommRing S] {B a Y d : ℕ}
    {W : D → R} {C : ℕ → D → R} {e₁ : D}

/-- Keep the short endpoint schedule even when the query word has many
more digits. In particular no expansion into one quotient per fine digit
is used. -/
theorem fine_prefix (e₂ : D) (ha : 0 < a) (hb : 0 < B) (hy : 1 < Y) (hY : Odd Y)
    (cap : Y^d ≤ B^a) (w : Word Y d)
    (hw : Telescope.NetLaw W e₁) (hW : ∀ x, x ≠ 0 → W x ≠ 0)
    (hC : ∀ n x, W (n • x) = W x * C n x) (hzero : ∀ n, C n 0 = (n:R))
    (x₀ : R) (c : ℕ → ℕ → R)
    (hc : ∀ n, Odd n → ∀ x, C n x = regular W e₁ x₀ c n x)
    (σ : R →+* S) {h : Col a → ℕ} (hr : h (first ha) = 0)
    (hh : ∀ i, h i ≤ 6*a+2) (b : Bases (σ ∘ W) (shifted B ha e₁ e₂ h))
    {m : ℕ} (hm : m < B^a) :
    let v := forms B ha h
    let U := induced b
    let K := regular U (basis (first ha)) (σ x₀) (fun n k => σ (c n k))
    sourcePrefix σ W C e₁ e₂ w m =
      ∑ l : Fin a, ∑ j ∈ range (schedule w).length, ∑ z ∈ box (digits B a m hm) l,
        term w U K v z j * Pullback.evaluate b.value (external w v z j) := by
  intro v U K
  have hv : ∀ m u, Admissible w m u → Represents ha h m u (v m u) :=
    fun _ _ => represents ha hb hy cap hr hh
  have ht : (σ ∘ W) (shifted B ha e₁ e₂ h (first ha)) = 1 := by
    rw [shifted_first _ _ _ hr,(netLaw_map σ hw).one]
  have hreg (n) (ho : Odd n) (x : D) : σ (C n x) =
      regular (σ ∘ W) (shifted B ha e₁ e₂ h (first ha)) (σ x₀) (fun n k => σ (c n k)) n x := by
    rw [shifted_first _ _ _ hr,hc n ho,map_regular]
  unfold sourcePrefix
  dsimp only
  rw [prefix_sum hm]
  refine sum_congr rfl fun l _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [short_identity hw hW hC hzero σ]
  refine sum_congr rfl fun j hj => ?_
  rw [← term_eq hv e₁ e₂ (σ ∘ W) (fun n x => σ (C n x)) z (mem_range.mp hj)]
  exact pull b (canonical_pullback b) ht _ _ hreg hY w v z (mem_range.mp hj)

end ECSolve.FineDigits
