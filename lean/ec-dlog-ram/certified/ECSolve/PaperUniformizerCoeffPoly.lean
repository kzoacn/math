import ECSolve.PaperUniformizerCoeffEdge

namespace ECSolve.FineDigits.Newton.Formula
open ECIdentity Joint Digits ExplicitPowers Scales
variable {B a n Y d j m h k g : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]

abbrev Degree (r : ℕ) (u : Formula n) := Poly id r u.value

theorem coordinate_poly (A : ℕ) (e : ShortBox.Lifted.Grid.Axis m g → Fin n)
    (d : Fin m → ℕ) (i : Fin m) : Degree 1 (coordinate A e d i) := by
  induction g generalizing d with
  | zero => exact Poly.coord _
  | succ g ih =>
    rw [coordinate]
    dsimp only
    split
    · exact ih _ _
    · exact ((Poly.coord _).add ((Poly.coord _).const_mul (A:ℤ))).add
        ((ih _ _).const_mul ((A:ℤ)*A+1))

theorem energy_poly {u v : Formula n} (hu : Degree 1 u) (hv : Degree 1 v) :
    Degree 2 (energy u v) := by
  have he : (energy u v).value = fun x => chooseTwo (-u.value x) + u.value x * v.value x := by
    funext x
    simp only [value,energy_eval,Signed.energy,chooseTwo]
    rw [show -eval x u * (-eval x u - 1) = eval x u * (eval x u + 1) by ring]
  unfold Degree
  rw [he]
  exact hu.neg.choose.add (hu.mul hv)

def Piece.Linear (p : Piece n) := Degree 1 p.l ∧ Degree 1 p.nu ∧ Degree 1 p.y

theorem Piece.poly {p : Piece n} (hp : p.Linear) (b : ℕ) :
    Degree 1 p.sign ∧ Degree 1 (p.argument b) ∧ Degree 2 p.degree := by
  obtain ⟨hl,hn,hy⟩ := hp
  cases hc : p.cone <;> simp only [sign,argument,degree,hc,Bool.false_eq_true,ite_false,ite_true]
  · exact ⟨hl,hy,hl.choose⟩
  · exact ⟨hl.add hn,(hl.const_mul (b:ℤ)).add hy,hl.choose.add (energy_poly hn hy)⟩

theorem ordinary_poly (v : ι → Formula n) (l : Formula n)
    (hv : ∀ i, Degree 1 (v i)) (hl : Degree 1 l) (t : Tag ι a) :
    Poly id 2 (fun x => ordinaryE (fun i => eval x (v i)) (eval x l) t) := by
  let V (x : Fin n → ℤ) i := eval x (v i)
  have hV : ∀ i, Poly id 1 (fun x => V x i) := hv
  rcases t with i|i|i|⟨i,j⟩|i
  · simp only [ordinaryE,Sum.elim_inl]
    split_ifs
    · exact hl.mono (by decide : 1 ≤ 2)
    · exact (D_quadratic hV).sub (Poly.const 1)
    · exact Poly.const 0
  · exact (hV i).choose.add ((hV i).mul hl)
  · exact (A_quadratic hV i).neg
  · exact (B_quadratic_pair hV i j).neg
  · exact Poly.const 0

theorem signed_poly (v : ι → Formula n) (p : Piece n) (b : ℕ)
    (hv : ∀ i, Degree 1 (v i)) (hp : p.Linear) (t : Tag ι a) :
    Poly id 2 (fun x => signedE (fun i => eval x (v i)) b
      (eval x p.sign) (eval x (p.argument b)) t) := by
  let V (x : Fin n → ℤ) i := eval x (v i)
  have hV : ∀ i, Poly id 1 (fun x => V x i) := hv
  obtain ⟨hs,hz,_⟩ := Piece.poly hp b
  rcases t with i|i|i|⟨i,j⟩|i
  · simp only [signedE,Sum.elim_inl]
    split_ifs
    · exact hs.mono (by decide : 1 ≤ 2)
    · exact (D_quadratic hV).const_mul ((b:ℤ)^2-1)
    · exact Poly.const (-1)
  · exact (((hV i).const_mul b).choose.sub (hV i).choose).add ((hV i).mul hz)
  · exact (A_quadratic hV i).const_mul (1-(b:ℤ)^2)
  · exact (B_quadratic_pair hV i j).const_mul (1-(b:ℤ)^2)
  · exact Poly.const 0

theorem all_poly (e : Fin m ≃ ι) (b : Fin k → ℕ) (v : Fin h → ι → Formula n)
    (r : Fin k → ι → Formula n) (Q : Fin a → Formula n) (l : Fin h → Formula n)
    (p : Fin k → Piece n)
    (hv : ∀ i u, Degree 1 (v i u)) (hr : ∀ j u, Degree 1 (r j u))
    (hQ : ∀ i, Degree 2 (Q i)) (hl : ∀ i, Degree 1 (l i)) (hp : ∀ j, (p j).Linear)
    (t : Option (Tag ι a)) : Degree 2 (all e b v r Q l p t) := by
  unfold Degree value
  cases t with
  | none =>
    simp only [all,eval,sigma_eval]
    exact (Poly.sum fun i => (hl i).choose).add (Poly.sum fun j => (Piece.poly (hp j) (b j)).2.2)
  | some t =>
    simp only [all_tag]
    refine ((Poly.sum fun i => ordinary_poly _ _ (hv i) (hl i) t).add
      (Poly.sum fun j => signed_poly _ _ _ (hr j) (hp j) t)).add ?_
    rcases t with i|i|i|i|i
    · exact Poly.const 0
    · exact Poly.const 0
    · exact Poly.const 0
    · exact Poly.const 0
    · exact hQ i

end ECSolve.FineDigits.Newton.Formula
