import SquareBasis
import TutteFormalization
open Lean Elab Command

/-!
Axiom audit of every declaration in every module of the libraries `SquareBasis` and
`TutteFormalization`. Fails unless each one depends only on `propext`, `Classical.choice`
and `Quot.sound`.
-/

#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut nSB : Nat := 0
  let mut nTF : Nat := 0
  let mut nMods : Nat := 0
  let mut used : NameSet := {}
  let mut bad : Array (Name × Name) := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    let isSB := (`SquareBasis).isPrefixOf m
    let isTF := (`TutteFormalization).isPrefixOf m
    if isSB || isTF then
      nMods := nMods + 1
      for c in env.header.moduleData[i]!.constNames do
        if isSB then nSB := nSB + 1 else nTF := nTF + 1
        for a in ← collectAxioms c do
          used := used.insert a
          unless allowed.contains a do bad := bad.push (c, a)
  let total := nSB + nTF
  logInfo m!"audited {total} declarations in {nMods} modules ({nSB} in SquareBasis, {nTF} in TutteFormalization); axioms used: {used.toList}"
  unless bad.isEmpty do
    throwError "unpermitted axioms: {bad.toList}"
