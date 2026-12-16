import ECSolve.PaperBranchEvaluate
import ECSolve.PaperSphereLiftLevels

/-! Use products for the dyadic schedule sizes. Registering these before
the window evaluator is compiled avoids enumerating its full choice space
when computing precision or the number of terminal levels. -/
namespace ECSolve.Damping
open Windows ECIdentity.HalfGrid

variable {d : ℕ} (w : Fin d → Interval) (M b : ℕ)

def outerProduct :=
  1024 * (M+b+5*d + Nat.clog 2 (∏ i, (1+2*scales w M b i)) + 32)

@[csimp] theorem outer_fast : @outer = @outerProduct := by
  funext d w M b
  rw [outer,outerProduct,choices_card,Fintype.card_fin]

def radiusProduct := 16*outerProduct w M b+b+20*d+32
def modesProduct := 8*radiusProduct w M b*radiusProduct w M b
def innerProduct := depth (16*outerProduct w M b) b (modesProduct w M b) d
def firstProduct := firstDenominator (modesProduct w M b) (innerProduct w M b)
def exponentProduct :=
  Nat.clog 2 (max (modesProduct w M b) (firstProduct w M b + innerProduct w M b))

@[csimp] theorem radius_fast : @radius = @radiusProduct := by
  funext d w M b
  rw [radius,radiusProduct,outer_fast,Fintype.card_fin]

@[csimp] theorem modes_fast : @modes = @modesProduct := by
  funext d w M b
  rw [modes,modesProduct,radius_fast]

@[csimp] theorem inner_fast : @inner = @innerProduct := by
  funext d w M b
  rw [inner,innerProduct,outer_fast,modes_fast,Fintype.card_fin]

@[csimp] theorem first_fast : @first = @firstProduct := by
  funext d w M b
  rw [first,firstProduct,modes_fast,inner_fast]

@[csimp] theorem exponent_fast : @exponent = @exponentProduct := by
  funext d w M b
  rw [exponent,exponentProduct,modes_fast,first_fast,inner_fast]

end ECSolve.Damping
