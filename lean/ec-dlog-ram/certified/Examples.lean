import ECSolve.Pointwise
import ECSolve.ShortcutExamples
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

open ECSolve ECSolve.Chart ECIdentity.Digits
local instance : Fact (Nat.Prime 47) := ⟨by norm_num⟩
def demo : Input (ZMod 47) :=
  ⟨28,44,33,26,43,by decide,by decide,by decide,by decide⟩
#eval (List.range 54).filter (fun k => demo.evaluate 0 k == 0)
#eval (List.range 54).filter (fun k => demo.evaluate (-1) k == 0)
#eval List.map (fun k => demo.direct (digits 5 3 53 (by decide)) Input.second k) [0,1,16,17,18,52]
#eval List.map (fun k => demo.direct (digits 5 3 53 (by decide)) 0 k) [0,1,17,52,53,54]
#eval demo.evaluate (10^30 : ℤ) (-10^60)

/- These tests use the proved short-period path through the actual input codec. -/
#eval (Primary.Examples.samples.map (Option.map Shortcut.run) ==
  [some (1,some 0),some (1,none),some (2,some 1),some (5,some 3),
    some (25,some 18),some (30,some 23)])
