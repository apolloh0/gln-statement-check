import Anchors
import MathlibCopies

/-!
# The anchors against their Mathlib-only copies

Building this file fails unless

* `MathlibCopies` imports Mathlib and nothing else,
* every anchor, that is every `Anchors.X` that has an `Anchors.X_iff`, has a copy `MathlibCopies.X`
  and the other way round,
* the statement of `Anchors.X` and the copied statement are the same term. The comparison is
  `Expr.eqv`: equal up to the names of bound variables and the kind of binder, with no unfolding.
-/

open Lean Elab Command

namespace CopyCheck

/-- The names `X` such that `ns.X` is declared in the module `m` and satisfies `p`. -/
def namesIn (env : Environment) (m ns : Name) (p : Name → Bool) : CommandElabM (Array Name) := do
  let some i := env.getModuleIdx? m | throwError "{m} is not imported"
  let names := env.header.moduleData[i.toNat]!.constNames
  return (names.filter fun c => c.getPrefix == ns && !c.isInternalDetail && p c).map
    (·.replacePrefix ns .anonymous)

/-- Turns `∀ …, P → True`, the type of a copy, into `∀ …, P`. -/
def statement? : Expr → Option Expr
  | .forallE _ P (.const ``True _) _ => some P
  | .forallE x d b bi => (statement? b).map (.forallE x d · bi)
  | _ => none

run_cmd do
  let env ← getEnv
  let some i := env.getModuleIdx? `MathlibCopies | throwError "MathlibCopies is not imported"
  let imports := env.header.moduleData[i.toNat]!.imports.map (·.module)
  unless imports.contains `Mathlib && imports.all [`Init, `Mathlib].contains do
    throwError "MathlibCopies imports {imports}"
  let anchors ← namesIn env `Anchors `Anchors fun c => env.contains (c.appendAfter "_iff")
  let copies ← namesIn env `MathlibCopies `MathlibCopies fun c => env.find? c matches some (.thmInfo _)
  if anchors.isEmpty then throwError "no anchors found"
  for x in anchors do
    unless copies.contains x do throwError "{x} has no copy in MathlibCopies"
  for x in copies do
    unless anchors.contains x do throwError "MathlibCopies.{x} is not an anchor"
  for x in anchors do
    let some a := env.find? (`Anchors ++ x) | throwError "missing Anchors.{x}"
    let some c := env.find? (`MathlibCopies ++ x) | throwError "missing MathlibCopies.{x}"
    let some copy := statement? c.type | throwError "{x}: unexpected form of the copy"
    unless a.levelParams.isEmpty && c.levelParams.isEmpty do throwError "{x}: universe parameters"
    unless a.type.eqv copy do
      throwError "Anchors.{x} differs from its Mathlib-only copy\n{a.type}\n\n{copy}"
    logInfo m!"{x}: same term, expression hash {copy.hash}"
  logInfo m!"{anchors.size} anchors, each equal to its copy; MathlibCopies imports {imports}"

end CopyCheck
