import ErdosGyarfas.All
import Lean.Util.CollectAxioms

/-! Check actual transitive proof dependencies, rather than proof source text. -/

open Lean Elab Command

elab "#audit_erdos_gyarfas" : command => do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems := 0
  let mut state : CollectAxioms.State := {}
  for (name, info) in env.constants.toList do
    if (`ErdosGyarfas).isPrefixOf name then
      if let .axiomInfo _ := info then
        throwError "Project axiom: {name}"
      if info.isUnsafe then
        continue
      let (_, nextState) := ((CollectAxioms.collect name).run env).run state
      state := nextState
      for axiomName in state.axioms do
        unless allowed.contains axiomName do
          throwError "Forbidden proof dependency: {name} uses {axiomName}"
      if let .thmInfo _ := info then
        theorems := theorems + 1
  if theorems == 0 then
    throwError "No project theorems were audited"
  logInfo m!"Audited {theorems} theorem declarations. Found only standard foundations: {state.axioms}."

#audit_erdos_gyarfas
