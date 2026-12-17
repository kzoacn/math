import ECSolve.ShortcutMachine

/-!
# Executing the production shortcut on six finite-field inputs

An outer `none` would indicate failure to construct a legal point pair.
The inner option is the actual logarithm result.
-/

namespace ECSolve.Shortcut

open Primary

theorem agrees_with_examples (D : CurveInput) : run D = Examples.run D :=
  (run_eq D).trans ((Algorithm.run_eq D).trans (Examples.run_eq D).symm)

theorem shortest_answer : run CurveInput.shortest = (1,some 0) := by
  apply Prod.ext
  · rw [period]
    exact addOrderOf_zero
  · rw [agrees_with_examples,Examples.run_eq]
    exact Examples.shortest_result

#eval Examples.samples.map (Option.map run)

end ECSolve.Shortcut
