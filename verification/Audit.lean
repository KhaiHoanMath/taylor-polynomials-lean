import TaylorGalois
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Dependency audit

Audit declarations by their module of origin. This includes private helpers
and generated declarations. Lean computes the transitive axiom dependencies.
-/

open Lean Elab Command

set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  let mut mods : Nat := 0
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut used : NameSet := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless (`TaylorGalois).isPrefixOf name do continue
    mods := mods + 1
    for n in data.constNames do
      decls := decls + 1
      if let some (.thmInfo _) := env.find? n then
        thms := thms + 1
      for ax in ← collectAxioms n do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {n}"
        used := used.insert ax
  unless thms > 0 do
    throwError "No project theorems found"
  logInfo m!"Checked {decls} declarations, including {thms} theorem declarations, in {mods} modules."
  logInfo m!"Transitive axioms {used.toArray}"
