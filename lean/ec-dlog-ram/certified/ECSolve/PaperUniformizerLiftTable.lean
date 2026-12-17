import ECSolve.PaperUniformizerLiftBase

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset TraceRead ECIdentity Joint FineDigits FineDigits.Signed
open FineDigits.Signed.Compress FineDigits.Newton FineDigits.Newton.Formula.Setup
variable (B : Presentation) (N M : ℕ) {n a d : ℕ}

def keyCount (a n : ℕ) := (1+Expand.edgeTags a)*(1+(n+n*n))
def dimCount (a n : ℕ) := (1+(1+Expand.edgeTags a))*((1+(n+n*n))*2)

def keys (a n : ℕ) : Fin (keyCount a n) ≃ Key a n :=
  Expand.prodOrder (tagOrder a) (Formula.Setup.order n)

def addresses (a n : ℕ) : Fin (dimCount a n) ≃ Address a n :=
  let r := (Expand.sumOrder finOneEquiv (tagOrder a)).trans
    ((Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit _).symm)
  Expand.prodOrder r (Expand.prodOrder (Formula.Setup.order n) finTwoEquiv)

/-- Integer RAM tariff. One Horner multiplication has degree steps,
each writing a vector and scanning at most degree+1 modulus cells per
output coordinate. The last factor covers the two binary powers and
the input-field inverse. The exponent p^height has binary length
at most 1+degree*log₂(N)*(1+log₂(p)). -/
def scalarWork (r p l s w : ℕ) :=
  4096*(r+1)^4 * (1 + (r+1)*(l+1)*(p+1) + s + w)

def factor (s w : ℕ) := scalarWork B.degree B.p.log2 N.log2 s w

/-- Computing ord by testing successive powers, then the precision. -/
def parameterWork (r l : ℕ) := 128*(r+1)*(l+1)^2

/-- The triangular convolution has at most (M+1)^2 summands. The
geometric inverse uses M further products. -/
def prepare (q e M : ℕ) (xs : Tag a → ℕ → B.K) (F : Tag a → Formula n) :=
  byOrder (keys a n) fun i =>
    (⟨prep B e q M xs F i,factor B N 0 (F i.1).weight*(M+1)^3⟩ : Run _)

/-- Each migrated base is evaluated by one Horner pass. The unit node
and its inverse are lifted once and shared by all slots. -/
def specialize (q e M s d : ℕ) (P : Key a n → ℤ × Buffer × Buffer)
    (w : ℕ) (i : Fin (d+1)) :=
  let y := point B q e d i
  let r := byOrder (addresses a n) (fun j =>
    (⟨atAddress B q M s y P j,factor B N s w*(M+1)⟩ : Run _))
  (⟨r.val,factor B N 0 0+r.cost⟩ : Run _)

def table (s d : ℕ) (xs : Tag a → ℕ → B.K) (F : Tag a → Formula n) :=
  let z := parameters B N
  let p := prepare B N z.1 z.2 M xs F
  let t := tab (specialize B N z.1 z.2 M s d p.val (F none).weight)
  (⟨t.val,parameterWork B.degree N.log2 + p.cost + t.cost⟩ : Run _)

theorem table_eq (s : ℕ) (xs : Tag a → ℕ → B.K) (F : Tag a → Formula n)
    (V : (PowerSeries B.K)ˣ) (C : Inputs (PowerSeries B.K) a)
    (hx : Correct B M xs V C) (hn : 0 < N) (hd : d+1 < B.q)
    (i : Fin (d+1)) (u : Address a n) :
    decode B ((table B N M s d xs F).val i u) =
      reprPoly B N (nodeBases B N M s V (lifted B N M C) F (etaUnit B N hd i) u) := by
  simp only [table,parameters_eq B N hn,prepare,specialize,tab_val,byOrder_val]
  exact atAddress_eq B N M xs V C hx s F hd i u

def work (r p l s w M d a n : ℕ) :=
  let f := scalarWork r p l s w
  parameterWork r l + tariff (keyCount a n) (f*(M+1)^3) +
    tariff (d+1) (f+tariff (dimCount a n) (f*(M+1)))

theorem table_cost (s d : ℕ) (xs : Tag a → ℕ → B.K) (F : Tag a → Formula n)
    {w : ℕ} (hw : ∀ j, (F j).weight ≤ w) :
    (table B N M s d xs F).cost ≤ work B.degree B.p.log2 N.log2 s w M d a n := by
  unfold table work
  dsimp only
  refine Nat.add_le_add (Nat.add_le_add_left ?_ _) (tab_cost _ ?_)
  · unfold prepare
    apply byOrder_cost
    intro i
    dsimp only [factor,scalarWork]
    gcongr
    · exact Nat.zero_le _
    exact hw _
  · intro i
    unfold specialize
    dsimp only
    refine Nat.add_le_add ?_ (byOrder_cost _ _ ?_)
    · unfold factor scalarWork
      gcongr <;> omega
    · intro j
      dsimp only [factor,scalarWork]
      gcongr
      exact hw _

end ECSolve.ShortBox.Teich.RAM
