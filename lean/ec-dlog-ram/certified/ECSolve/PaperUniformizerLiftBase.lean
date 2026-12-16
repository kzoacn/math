import ECSolve.PaperUniformizerLiftPoints

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset TraceRead ECIdentity Joint FineDigits FineDigits.Signed
open FineDigits.Signed.Compress FineDigits.Newton
variable (B : Presentation) (N M : ℕ) {q n a d : ℕ}

abbrev Tag (a : ℕ) := Option (Edge.Tag a)
abbrev Key (a n : ℕ) := Tag a × Index n
abbrev Address (a n : ℕ) := Slot (Digits.Col a) (Edge.labelCount a) n

def sign : Tag a → Bool
  | some (.inl i) => decide (i.val = 0)
  | _ => false

def signPair (q M : ℕ) (c : ℤ) :=
  let u := negJet B.degree q M unit
  let v := powJet B q M u (c.natAbs.log2+1) c.natAbs
  (v,v)

theorem signPair_eq (hq : q = precision B N) (c : ℤ) :
    let p := signPair B q M c
    readJet B N M p.1 = ((-1:(J B N M)ˣ)^c).val ∧
    readJet B N M p.2 = (((-1:(J B N M)ˣ)^c)⁻¹).val := by
  have hn : (-1:(J B N M)ˣ)⁻¹ = -1 := by
    apply inv_eq_of_mul_eq_one_right
    apply Units.ext; simp
  have hi : ((-1:(J B N M)ˣ)^c)⁻¹ = (-1:(J B N M)ˣ)^c := by rw [← inv_zpow,hn]
  simp only [signPair,powJet_eq B N M hq _ _ _ Nat.lt_log2_self,negJet_eq B N M hq,
    unit_eq,hi,and_self]
  change ((-1:(J B N M)ˣ).val)^c.natAbs = _
  rw [← Units.val_pow_eq_pow_val,← zpow_natCast]
  by_cases hc : 0 ≤ c
  · rw [show (c.natAbs:ℤ) = c by omega]
  · rw [show (c.natAbs:ℤ) = -c by omega,zpow_neg,hi]

def makePair (q e M : ℕ) (xs : Tag a → ℕ → B.K) (j : Tag a) (c : ℤ) :=
  if sign j then signPair B q M c else pair B q e M (xs j) c

noncomputable def row {R : Type*} [CommRing R] (V : Rˣ) (C : Inputs R a)
    (j : Tag a) := j.elim V (bases C)

theorem row_eq (V : (PowerSeries B.K)ˣ) (C : Inputs (PowerSeries B.K) a) (j : Tag a) :
    row (unitJet B N M V) (lifted B N M C) j =
    if sign j then -1 else unitJet B N M (row V (reorder C) j) := by
  rcases j with _|i|i|i|ij|i
  · rfl
  · simp only [row,Option.elim_some,bases,Sum.elim_inl,sign,decide_eq_true_eq]
    split_ifs <;> rfl
  all_goals rfl

variable (xs : Tag a → ℕ → B.K) (V : (PowerSeries B.K)ˣ) (C : Inputs (PowerSeries B.K) a)
def Correct := ∀ j i, i < M+1 →
    xs j i = PowerSeries.coeff i (row V (reorder C) j).val

theorem makePair_eq (hq : q = precision B N) (hx : Correct B M xs V C) (j : Tag a) (c : ℤ) :
    let p := makePair B q (B.p^height B N) M xs j c
    let U := row (unitJet B N M V) (lifted B N M C) j
    readJet B N M p.1 = (U^c).val ∧ readJet B N M p.2 = ((U^c)⁻¹).val := by
  simp only [makePair,row_eq]
  split
  · exact signPair_eq B N M hq c
  · exact RAM.pair_eq B N M hq _ c (hx j)

def atAddress (q M s : ℕ) (y : Word × Word)
    (P : Key a n → ℤ × Buffer × Buffer) (i : Address a n) : Word :=
  match i.1 with
  | none => monNode B q y.1 y.2 ((s:ℤ)*(P (none,i.2.1)).1) i.2.2
  | some j => nodePair B q M y.1 (P (j,i.2.1)).2 i.2.2

def prep (e q M : ℕ) (xs : Tag a → ℕ → B.K) (F : Tag a → Formula n) (i : Key a n) :=
  let c := Newton.coeff (F i.1).value i.2
  (c,makePair B q e M xs i.1 c)

theorem atAddress_eq (hx : Correct B M xs V C) (s : ℕ) (F : Tag a → Formula n)
    (hd : d+1 < B.q) (i : Fin (d+1)) (u : Address a n) :
    decode B (atAddress B (precision B N) M s (point B (precision B N) (B.p^height B N) d i)
      (prep B (B.p^height B N) (precision B N) M xs F) u) =
      reprPoly B N (nodeBases B N M s V (lifted B N M C) F (etaUnit B N hd i) u) := by
  obtain ⟨hy,hz⟩ := point_eq B N hd i
  rcases u with ⟨_|j,t⟩
  · exact monNode_eq B N rfl _ _ _ hy hz s (F none).value t
  · obtain ⟨hf,hg⟩ := makePair_eq B N M xs V C rfl hx j (Newton.coeff (F j).value t.1)
    simp only [atAddress,prep,nodePair,node_eq B N M rfl,hy]
    cases j <;> simp only [nodeBases,pairAt,Compress.choose] <;> split
    all_goals first | rw [hf]; rfl | rw [hg]; rfl

end ECSolve.ShortBox.Teich.RAM
