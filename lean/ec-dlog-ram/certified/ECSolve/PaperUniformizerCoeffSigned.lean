import ECSolve.PaperUniformizerCoeffTags

namespace ECSolve.FineDigits.Newton.Formula
open ECIdentity Joint ExplicitPowers Scales
variable {n m a w h k : ℕ} {ι : Type*} [LinearOrder ι]

/-- One signed summand. In the geometric case y is the argument index w.
In the cone case y is k and nu is the signed cone coordinate. -/
structure Piece (n : ℕ) where
  cone : Bool
  l : Formula n
  nu : Formula n
  y : Formula n

namespace Piece
def sign (p : Piece n) := if p.cone then add p.l p.nu else p.l
def argument (p : Piece n) (b : ℕ) :=
  if p.cone then add (mul (lit b) p.l) p.y else p.y
def degree (p : Piece n) :=
  if p.cone then add (choose p.l) (energy p.nu p.y) else choose p.l

def Small (p : Piece n) (w : ℕ) := p.l.weight ≤ w ∧ p.nu.weight ≤ w ∧ p.y.weight ≤ w
theorem bounds (p : Piece n) (b : ℕ) (hp : p.Small w) (hb : b.log2 ≤ w) :
    p.sign.weight ≤ 6*w+11 ∧ (p.argument b).weight ≤ 6*w+11 ∧ p.degree.weight ≤ 6*w+11 := by
  obtain ⟨hl,hn,hy⟩ := hp
  cases hc : p.cone <;> simp [sign,degree,argument,hc,choose,weight,energy_weight] <;> omega

theorem evals (p : Piece n) (b : ℕ) (x : Fin n → ℤ) :
    let l := eval x p.l
    let ν := eval x p.nu
    let k := eval x p.y
    eval x p.sign = (if p.cone then l+ν else l) ∧
    eval x (p.argument b) = (if p.cone then (b:ℤ)*l+k else k) ∧
    eval x p.degree = (if p.cone then chooseTwo l+Signed.energy ν k else chooseTwo l) := by
  cases hc : p.cone <;> simp [sign,degree,argument,hc,choose,chooseTwo,eval,energy_eval]

end Piece

def external (Q : Fin a → Formula n) : Tag ι a → Formula n :=
  Sum.elim (fun _ => lit 0) (Sum.elim (fun _ => lit 0)
    (Sum.elim (fun _ => lit 0) (Sum.elim (fun _ => lit 0) Q)))

def all (e : Fin m ≃ ι) (b : Fin k → ℕ) (v : Fin h → ι → Formula n)
    (r : Fin k → ι → Formula n) (Q : Fin a → Formula n) (l : Fin h → Formula n)
    (p : Fin k → Piece n) : Option (Tag ι a) → Formula n
  | none => add (sigma (Equiv.refl _) fun i => choose (l i))
      (sigma (Equiv.refl _) fun j => (p j).degree)
  | some t => add (add (sigma (Equiv.refl _) fun i => ordinary e (v i) (l i) t)
      (sigma (Equiv.refl _) fun j =>
        quotient e (r j) (b j) (p j).sign ((p j).argument (b j)) t)) (external Q t)

def allWeight (m h k w : ℕ) :=
  let W := 6*w+11+tagWeight m (6*w+11)
  sumWeight h W + sumWeight k W + w + 3

theorem all_weight (e : Fin m ≃ ι) (b : Fin k → ℕ) (v : Fin h → ι → Formula n)
    (r : Fin k → ι → Formula n) (Q : Fin a → Formula n) (l : Fin h → Formula n)
    (p : Fin k → Piece n)
    (hb : ∀ j, (b j).log2 ≤ w) (hv : ∀ i u, (v i u).weight ≤ w)
    (hr : ∀ j u, (r j u).weight ≤ w) (hQ : ∀ i, (Q i).weight ≤ w)
    (hl : ∀ i, (l i).weight ≤ w) (hp : ∀ j, (p j).Small w) (t : Option (Tag ι a)) :
    (all e b v r Q l p t).weight ≤ allWeight m h k w := by
  let W := 6*w+11+tagWeight m (6*w+11)
  have aux (u : Fin h → Formula n) (z : Fin k → Formula n)
      (hu : ∀ i, (u i).weight ≤ W) (hz : ∀ j, (z j).weight ≤ W) :
      (add (sigma (Equiv.refl _) u) (sigma (Equiv.refl _) z)).weight ≤
        sumWeight h W + sumWeight k W + 1 :=
    Nat.add_le_add_right (Nat.add_le_add (sigma_weight _ _ hu) (sigma_weight _ _ hz)) _
  have he (u : Tag ι a) : (external Q u).weight ≤ w+1 := by
    rcases u with i|i|i|ij|i <;> simp [external,weight]
    exact (hQ i).trans (Nat.le_succ _)
  change _ ≤ sumWeight h W + sumWeight k W + w + 3
  have hw : w ≤ 6*w+11 := by omega
  cases t with
  | none =>
    rw [all]
    refine (aux _ _ ?_ ?_).trans (by omega)
    · intro i
      have := hl i
      simp [choose,weight,W]
      omega
    · intro j
      exact ((p j).bounds _ (hp j) (hb j)).2.2.trans (Nat.le_add_right _ _)
  | some t =>
    rw [all,weight]
    refine (Nat.add_le_add_right (Nat.add_le_add (aux _ _ ?_ ?_) (he t)) 1).trans (by omega)
    · intro i
      exact (ordinary_weight e _ _ (fun u => (hv i u).trans hw) ((hl i).trans hw) t).trans
        (Nat.le_add_left _ _)
    · intro j
      have hb' := (p j).bounds _ (hp j) (hb j)
      exact (quotient_weight e _ _ _ _ (fun u => (hr j u).trans hw) ((hb j).trans hw)
        hb'.1 hb'.2.1 t).trans (Nat.le_add_left _ _)

theorem allWeight_low {m h k w : ℕ → ℕ → ℕ}
    (hm : Low m) (hh : Low h) (hk : Low k) (hw : Low w) :
    Low (fun p n => allWeight (m p n) (h p n) (k p n) (w p n)) := by
  have sum {f z : ℕ → ℕ → ℕ} (hf : Low f) (hz : Low z) :
      Low (fun p n => sumWeight (f p n) (z p n)) :=
    (Low.const 1).add (hf.mul (hz.add (Low.const 1)))
  have u := ((Low.const 6).mul hw).add (Low.const 11)
  have diag := (((Low.const 3).mul u).add (sum hm u)).add (Low.const 6)
  have pair := ((Low.const 2).mul u).add (Low.const 1)
  have s := ((sum hm diag).add (sum hm (sum hm pair))).add (Low.const 1)
  have t := ((s.add (sum hm u)).add ((Low.const 8).mul u)).add (Low.const 20)
  have W := u.add t
  exact (((sum hh W).add (sum hk W)).add hw).add (Low.const 3)

open PaperRate PaperRate.LiftedSearch Primary TraceCRT.BinaryPT
theorem allWeight_budget (c : ℕ) : ∃ j, ∀ q m h k w, 1 < q →
    m ≤ overhead c q → h ≤ overhead c q → k ≤ overhead c q → w ≤ overhead c q →
    allWeight m h k w ≤ overhead j q := by
  have hc : Low (fun _ n => overhead c n) := ⟨c,fun _ _ _ => le_rfl⟩
  obtain ⟨j,hj⟩ := allWeight_low hc hc hc hc
  refine ⟨j,fun q m h k w hq hm hh hk hw => ?_⟩
  apply le_trans _ (hj 0 q hq)
  simp only [allWeight,tagWeight,scaleWeight,sumWeight]
  gcongr

end ECSolve.FineDigits.Newton.Formula
