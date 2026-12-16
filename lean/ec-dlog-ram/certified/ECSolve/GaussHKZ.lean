import ECSolve.GaussReduce
import ECSolve.HKZ

/-! # Instantiation with measured Kannan reduction -/

namespace ECSolve.Gauss

theorem hkz_correct : Correct HKZ.run :=
  ⟨HKZ.reduce_spec,HKZ.cost_le⟩

#print axioms hkz_correct
#print axioms prepare_spec
#print axioms Finished.witness

end ECSolve.Gauss
