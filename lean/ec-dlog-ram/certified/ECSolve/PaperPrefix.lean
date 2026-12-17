import ECSolve.PaperCVP

/-! Appendix A.2. Coordinates are stored in reverse basis order so that
deleting the head restricts the metric to the preceding prefix. -/
namespace ECSolve.Voronoi.Metric
open ShortBox
variable {m : ℕ}

def includeTail : Vec m →+ Vec (m+1) where
  toFun x := Fin.cons 0 x
  map_zero' := by funext i; cases i using Fin.cases <;> simp
  map_add' x y := by funext i; cases i using Fin.cases <;> simp

@[simp] theorem include_zero (x : Vec m) : includeTail x 0 = 0 := rfl
@[simp] theorem include_succ (x : Vec m) (i : Fin m) : includeTail x i.succ = x i := rfl

variable (g : Metric (m+1))

def restrict : Metric m where
  B := {
    toFun x := (g.B (includeTail x)).comp includeTail
    map_zero' := by ext; simp
    map_add' x y := by ext; simp }
  symm x y := g.symm _ _
  pos x hx := g.pos _ (by
    intro h
    apply hx
    funext i
    exact congrFun h i.succ)

def shift (u : Vec (m+1)) (x : Vec m) := u + (includeTail x + includeTail x)

def target (u : Vec (m+1)) : Vec m →+ ℤ := -((g.B u).comp includeTail)

theorem shift_cost (u : Vec (m+1)) (x : Vec m) :
    g.q (shift u x) = g.q u + 4*g.restrict.cost (g.target u) x := by
  change g.B (u + (includeTail x + includeTail x)) (u + (includeTail x + includeTail x)) =
    g.B u u + 4*(g.B (includeTail x) (includeTail x) - -(g.B u (includeTail x)))
  simp only [map_add, AddMonoidHom.add_apply]
  linarith [g.symm u (includeTail x)]

abbrev Pattern (m : ℕ) := Fin m → Fin 2

def seed (p : Pattern (m+1)) (t : ℤ) : Vec (m+1) :=
  Fin.cons ((p 0).val + 2*t) (fun i => ((p i.succ).val : ℤ))

def candidate (L : List (Vec m)) (p : Pattern (m+1)) (t : ℤ) :=
  let u := seed p t
  let f := g.target u
  shift u (g.restrict.query f L (levels f L))

theorem shift_parity (p : Pattern (m+1)) (t : ℤ) (x : Vec m) :
    parity (shift (seed p t) x) = p := by
  funext i
  apply Fin.ext
  cases i using Fin.cases <;> simp [parity,shift,seed] <;> omega

theorem candidate_le (L : List (Vec m)) (hs : g.restrict.Covers L.toFinset)
    (w : Vec (m+1)) :
    g.q (g.candidate L (parity w) (w 0 / 2)) ≤ g.q w := by
  let u := seed (parity w) (w 0 / 2)
  let x : Vec m := fun i => w i.succ / 2
  have he : shift u x = w := by
    funext i
    cases i using Fin.cases <;> simp [shift,u,seed,parity,x] <;> omega
  have h := g.restrict.solve (g.target u) L hs x
  calc
    _ ≤ g.q (shift u x) := by
      unfold candidate
      dsimp only
      rw [shift_cost,shift_cost]
      unfold u at *
      linarith
    _ = _ := congrArg g.q he

end ECSolve.Voronoi.Metric
