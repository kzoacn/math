import ECSolve
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
Audit every compiled constant in the transitive closure of local modules.
The totals include private lemmas and generated kernel declarations.
-/
open Lean

set_option maxHeartbeats 100000000 in
run_elab do
  let aux : List String := [
    "Duplication",
    "DyadicFactor",
    "EntryBounds",
    "Enumeration",
    "FactorProduct",
    "FullSearch",
    "InverseRoot",
    "Moment",
    "PiSeries",
    "PoissonAlgebra",
    "RawCells",
    "RawMoment",
    "RootFactors",
    "Smoothing",
    "ThetaBits",
    "ThetaBox",
    "ThetaCoefficientBits",
    "ThetaEnumeration",
    "ThetaHKZ",
    "ThetaHeights",
    "ThetaMoment",
    "ThetaPoisson",
    "ThetaReduction",
    "ThetaSearchBits",
    "ThetaSize",
    "ThetaSmoothing",
    "ThetaStates",
    "UnitPhase"]
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut nModules : Nat := 0
  let mut nConstants : Nat := 0
  let mut nTheorems : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    let id := mod.module
    let root := id.toString.takeWhile (· != '.')
    if !((["ECSolve", "DLog", "ECIdentity"] : List String).contains root.toString ||
        aux.contains id.toString) then continue
    let mut thms : Nat := 0
    for c in data.constants do
      if let .axiomInfo a := c then throwError "Project axiom {a.name}"
      if let .thmInfo _ := c then thms := thms + 1
      for ax in ← collectAxioms c.name do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {c.name} ({id})"
    nModules := nModules + 1
    nConstants := nConstants + data.constants.size
    nTheorems := nTheorems + thms
    logInfo m!"Module audit {id} {data.constants.size} constants {thms} theorem entries"
  unless nModules > 0 && nTheorems > 0 do throwError "No project theorem entries found"
  logInfo m!"Kernel declaration audit passed for {nModules} modules, {nConstants} constants, {nTheorems} theorem entries"
