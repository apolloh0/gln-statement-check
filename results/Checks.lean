import Anchors
import Witnesses
import DedekindZeta
import CyclotomicInertia
import DirichletL
import CrossChecks

/-!
Writes `results/elaborated.txt`. Run from the project folder with
`lake env lean results/Checks.lean`.
-/

open Lean Meta Elab Command

namespace Checks

/-- Modules whose constants may occur in a statement that is said to use Mathlib vocabulary only. -/
def libraryRoots : List Name := [`Init, `Std, `Lean, `Batteries, `Aesop, `Qq, `Mathlib]

/-- Is `c` declared in the challenge, in a file of `results`, or here? This is an allow-list, so a
new project file is rejected without being named. -/
def isLocal (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | none => true
  | some i => !libraryRoots.contains (env.header.moduleNames[i.toNat]!).getRoot

/-- An auxiliary proof that Lean took out of a definition; it may be shared between definitions. -/
def isAuxProof (env : Environment) (c : Name) : Bool :=
  c.isInternalDetail && isLocal env c && (env.find? c matches some (.thmInfo _))

/-- The constants among `cs` that `isLocal` rejects. An auxiliary proof counts for what it states.
Used for the bodies of definitions; statements of theorems are tested with `isLocal` directly. -/
def localIn (env : Environment) (cs : Array Name) : List Name := Id.run do
  let mut all := cs
  for c in cs.filter (isAuxProof env) do
    all := all ++ ((env.find? c).map (·.type.getUsedConstants)).getD #[]
  return (all.filter fun c => isLocal env c && !isAuxProof env c).toList.eraseDups

/-- Every constant reachable from `n` whose own type or value mentions `sorryAx`. The search does
not continue below a `Results.*` theorem, so auxiliary facts that occur only in the statement of
such a theorem are not listed. -/
partial def sorrySources (env : Environment) (n : Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut stack := #[n]
  let mut out := #[]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    if c.getRoot == `Results then
      out := out.push c
      continue
    let some ci := env.find? c | continue
    let mut used := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
    if let .inductInfo i := ci then used := used ++ i.ctors.toArray
    if used.contains ``sorryAx then out := out.push c
    stack := stack ++ used.filter (!seen.contains ·)
  return out

/-- `sorrySources` for many constants, computed in parallel. -/
def sorryTable (env : Environment) (ns : List Name) : NameMap (Task (Array Name)) :=
  ns.foldl (fun m n => m.insert n (Task.spawn fun _ => sorrySources env n)) {}

/-- The module that declares `c`. -/
def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | none => env.mainModule
  | some i => env.header.moduleNames[i.toNat]!

/-- The axioms that a proof may use. `sorryAx` stands for the unproved inputs listed beside it. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx]

def show_ (explicit : Bool) (e : Expr) : MetaM String := do
  let o : Options := ({} : Options)
  let o := o.set `pp.explicit explicit
  let o := o.set `pp.maxSteps (100000000 : Nat)
  let o := o.set `pp.deepTerms true
  let o := o.set `pp.proofs true
  let o := o.set `format.width (100 : Nat)
  withOptions (fun _ => o) do return toString (← ppExpr e)

def binders (e : Expr) : MetaM String :=
  forallTelescope e fun xs _ => do
    let ds ← xs.mapM fun x => do
      let d ← x.fvarId!.getDecl
      let n := if d.userName.hasMacroScopes then "_" else toString d.userName
      return match d.binderInfo with
        | .default => s!"({n})"
        | .instImplicit => s!"[{n}]"
        | _ => "{" ++ n ++ "}"
    return " ".intercalate ds.toList

def anchors : List (Name × Name × String × List Name) := [
  (`Anchors.potentially_unramified_fontaine_mazur, `FontaineMazurTheory.WeightZeroImpliesFiniteImage,
    "Challenge.lean L6536-6544; Results.artin_type_implies_artin.2.2.2", []),
  (`Anchors.p_curvature_scalar, `PCurvatureTheory.ScalarForm,
    "Challenge.lean L35784-35790; Results.p_curvature_theorem.2.2.2.2.1.2.2.2", []),
  (`Anchors.riemann_hypothesis, `RiemannHypothesis,
    "Mathlib; Results.riemann_hypothesis_standard_and_pairs.2.2.2.2", []),
  (`Anchors.p_curvature_on_line, `GrothendieckKatz.GrothendieckOnLine,
    "Challenge.lean L36051-36060; Results.p_curvature_theorem.2.2.2.1",
    [`GrothendieckKatz.higherMatrix, `GrothendieckKatz.higherMatrix._f]),
  (`Anchors.maass_eigenvalues_algebraic, `Quarter.EigenvaluesAreAlgebraic,
    "Challenge.lean L24896-24898; Results.eigenvalue_one_quarter_implies_artin.1",
    [`Quarter.IsMaassForm, `Quarter.maassHecke]),
  (`Anchors.maass_implies_artin, `FiniteCoverTheory.Statement.ArtinAtEveryPrime,
    "Challenge.lean L18033-18035; Results.eigenvalue_one_quarter_implies_artin.2.2.2.1",
    [`RankTwoForms.Statement.Eigenform, `RankTwoForms.Statement.adeleAt,
      `RankTwoForms.Statement.InCompletion, `RankTwoForms.Statement.diagonalGL,
      `FiniteCoverTheory.Statement.GaloisGroup, `FiniteCoverTheory.Statement.HasPolynomial,
      `FiniteCoverTheory.Statement.polynomial, `FiniteCoverTheory.Statement.infiniteAdele,
      `FiniteCoverTheory.Statement.atEmbedding, `FiniteCoverTheory.Statement.near,
      `FiniteCoverTheory.Statement.lie, `FiniteCoverTheory.Statement.HasExponents,
      `FiniteCoverTheory.Statement.IsAlgebraic, `FiniteCoverTheory.Statement.satake,
      `FiniteCoverTheory.Statement.IsIrreducible])]

def witnesses : List Name := [`Witnesses.charP_residueField, `Witnesses.not_isUnit_integralClosure,
  `Witnesses.numberField_LF, `Witnesses.geometric_one, `Witnesses.exists_mem_W,
  `Witnesses.quasiCharacter_eq_one, `Witnesses.algebraic_of_trivial_on_units,
  `Witnesses.exists_not_algebraic, `Witnesses.exists_data, `Witnesses.exists_isobaric_algebraic,
  `Witnesses.exists_matching_one]

def dedekind : List Name := [`dedekindZeta_riemann_hypothesis, `dedekindZeta_riemann_hypothesis']

def dedekindSteps : List Name := [`DZ.eulerProduct, `DZ.riemann_of_completed,
  `DZ.exists_of_completed, `DZ.finite_factor, `DZ.infinite_factor, `DZ.core,
  `DZ.riemann_of_strongArtin, `DZ.exists_of_strongArtin]

def dedekindClauses : List Name := [`MainClauses.ArithmeticGeometry.Model.StrongArtin,
  `CompletedLFunctionResults.CompletedLDataExist]

/-- Statements in Mathlib vocabulary whose proofs must not depend on anything unproved. -/
def cyclotomic : List Name := [`exists_continuous_infinite_image,
  `CrossChecks.third_hypothesis_needed]

/-- Statements about the cyclotomic character `Cyclo.ρ`; nothing unproved is allowed either. -/
def cyclotomicSteps : List Name := [`CrossChecks.third_hypothesis_fails, `Cyclo.finitely_ramified, `Cyclo.infinite_inertia,
  `Cyclo.exists_maximal_above, `Cyclo.not_finite_inertia_above,
  `Cyclo.exists_mem_inertia_of_isPrimitiveRoot, `Cyclo.local_transitive]

/-- Statements about Dirichlet `L`-functions in Mathlib vocabulary. -/
def dirichlet : List Name := [`dirichlet_riemann_hypothesis, `chi4_riemann_hypothesis]

def dirichletSteps : List Name := [`DL.finite_factor_unramified, `DL.finite_factor_ramified,
  `DL.infinite_factor_odd, `DL.infinite_factor_even, `DL.invariants_eq_bot, `DL.pol_edge,
  `DL.completed_eq, `CrossChecks.completed_eq_completedLFunction, `DL.core,
  `DL.riemann_of_strongArtin, `DL.convention, `DL.convention_nonvacuous]

def release : List Name := [`CrossChecks.erh_implies_ours, `CrossChecks.ours_implies_erh,
  `CrossChecks.extended_riemann_hypothesis]

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env ← getEnv
  let all := anchors.flatMap (fun a => [a.1, a.1.appendAfter "_iff"]) ++
    witnesses ++ dedekind ++ dedekindSteps ++ dedekindClauses ++
    cyclotomic ++ cyclotomicSteps ++ dirichlet ++ dirichletSteps ++ release
  let table := sorryTable env all
  /- The unproved inputs of `n`. Each must be declared in `Challenge`: the module is what counts,
  because a name can sit in any namespace. -/
  let sources (n : Name) : MetaM (List Name) := do
    let some t := table.find? n | throwError "{n} is not in the table"
    for c in t.get do
      unless moduleOf env c == `Challenge do
        throwError "{n} has the unproved input {c}, declared in {moduleOf env c}"
    return t.get.toList
  let mut out := "Fully elaborated statements. Generated by results/Checks.lean; do not edit.\n"
  let bar := String.ofList (List.replicate 100 '=')
  for (n, clause, src, helpers) in anchors do
    let some ci := env.find? n | throwError "missing {n}"
    let some cl := env.find? clause | throwError "missing {clause}"
    let some body := cl.value? | throwError "no value {clause}"
    let bad := ci.type.getUsedConstants.filter (isLocal env)
    unless bad.isEmpty do throwError "{n} mentions {bad}"
    unless cl.type.isProp && cl.levelParams.isEmpty do throwError "{clause} takes arguments"
    let mut hidden := body.getUsedConstants
    for h in helpers do
      if let some hi := env.find? h then
        hidden := hidden ++ hi.type.getUsedConstants ++ (hi.value?.map (·.getUsedConstants)).getD #[]
        if let .inductInfo i := hi then
          for c in i.ctors do
            hidden := hidden ++ ((env.find? c).map (·.type.getUsedConstants)).getD #[]
    let extra := (localIn env hidden).filter fun c =>
      !helpers.contains c && !helpers.any (·.isPrefixOf c)
    unless extra.isEmpty do throwError "{clause} mentions {extra}"
    out := out ++ s!"\n{bar}\n{n}\n  clause: {clause}\n  source: {src}\n{bar}\n"
    out := out ++ s!"binders, in order: {← binders ci.type}\n"
    out := out ++ s!"universe parameters: {ci.levelParams}\n"
    out := out ++ s!"challenge or project constants in this statement: {bad.toList}\n"
    out := out ++ s!"challenge or project constants in the clause besides the inlined helpers {helpers}: {extra}\n"
    out := out ++ s!"the clause has type Prop, so it has no auto-bound variables\n"
    out := out ++ s!"unproved inputs of the proof: {← sources n}\n"
    out := out ++ s!"unproved inputs of {n}_iff: {← sources (n.appendAfter "_iff")}\n"
    out := out ++ s!"expression hash: {ci.type.hash}\n"
    out := out ++ s!"\n--- statement ---\n{← show_ false ci.type}\n"
    out := out ++ s!"\n--- statement, pp.explicit ---\n{← show_ true ci.type}\n"
    out := out ++ s!"\n--- challenge clause, pp.explicit ---\n{← show_ true body}\n"
  out := out ++ s!"\n{bar}\nWitnesses (step 3)\n{bar}\n"
  for n in witnesses do
    let some ci := env.find? n | throwError "missing {n}"
    out := out ++ s!"\n{n}\n  unproved inputs: {← sources n}\n{← show_ false ci.type}\n"
  out := out ++ s!"\n{bar}\nDedekind zeta function (step 4)\n{bar}\n"
  for n in dedekind do
    let some ci := env.find? n | throwError "missing {n}"
    let bad := ci.type.getUsedConstants.filter (isLocal env)
    unless bad.isEmpty do throwError "{n} mentions {bad}"
    out := out ++ s!"\n{n}\n  challenge or project constants in this statement: {bad.toList}\n  unproved inputs: {← sources n}\n{← show_ false ci.type}\n\n--- pp.explicit ---\n{← show_ true ci.type}\n"
  for n in dedekindSteps do
    let some ci := env.find? n | throwError "missing {n}"
    out := out ++ s!"\n{n}\n  unproved inputs: {← sources n}\n{← show_ false ci.type}\n"
  out := out ++ s!"\nunproved inputs of the clauses assumed by DZ.core:\n"
  for n in dedekindClauses do
    out := out ++ s!"  {n}: {← sources n}\n"
  out := out ++ s!"\n{bar}\nThe cyclotomic character and the Fontaine-Mazur hypotheses\n{bar}\n"
  for n in cyclotomic ++ cyclotomicSteps do
    let some ci := env.find? n | throwError "missing {n}"
    let bad := ci.type.getUsedConstants.filter (isLocal env)
    unless cyclotomicSteps.contains n || bad.isEmpty do throwError "{n} mentions {bad}"
    unless (← sources n).isEmpty do throwError "{n} has unproved inputs {← sources n}"
    out := out ++ s!"\n{n}\n  challenge or project constants in this statement: {bad.toList}\n  unproved inputs: {← sources n}\n{← show_ false ci.type}\n"
  out := out ++ s!"\n{bar}\nOdd Dirichlet characters of prime power modulus\n{bar}\n"
  for n in dirichlet do
    let some ci := env.find? n | throwError "missing {n}"
    let bad := ci.type.getUsedConstants.filter (isLocal env)
    unless bad.isEmpty do throwError "{n} mentions {bad}"
    out := out ++ s!"\n{n}\n  challenge or project constants in this statement: {bad.toList}\n  unproved inputs: {← sources n}\n  expression hash: {ci.type.hash}\n{← show_ false ci.type}\n\n--- pp.explicit ---\n{← show_ true ci.type}\n"
  for n in dirichletSteps do
    let some ci := env.find? n | throwError "missing {n}"
    out := out ++ s!"\n{n}\n  unproved inputs: {← sources n}\n{← show_ false ci.type}\n"
  out := out ++ s!"\n{bar}\nComparison with the ExtendedRiemannHypothesis statement of the December release\n{bar}\n"
  let some erh := (env.find? `ExtendedRiemannHypothesis.Statement).bind (·.value?)
    | throwError "missing the release's statement"
  let bad := localIn env erh.getUsedConstants
  unless bad.isEmpty do throwError "the release's statement mentions {bad}"
  out := out ++ s!"\nExtendedRiemannHypothesis.Statement\n  challenge or project constants: {bad}\n{← show_ false erh}\n"
  for n in release do
    let some ci := env.find? n | throwError "missing {n}"
    out := out ++ s!"\n{n}\n  unproved inputs: {← sources n}\n{← show_ false ci.type}\n"
  out := out ++ s!"\n{bar}\nAxioms (Lean.collectAxioms) of every constant listed above\n{bar}\n\n"
  for n in all do
    let axioms := (← collectAxioms n).toList.mergeSort (·.toString ≤ ·.toString)
    let bad := axioms.filter (!allowedAxioms.contains ·)
    unless bad.isEmpty do throwError "{n} depends on the axioms {bad}"
    if (cyclotomic ++ cyclotomicSteps).contains n && axioms.contains ``sorryAx then
      throwError "{n} depends on sorryAx"
    unless axioms.contains ``sorryAx == !(← sources n).isEmpty do
      throwError "{n}: the axioms {axioms} do not agree with the unproved inputs {← sources n}"
    out := out ++ s!"{n}: {axioms}\n"
  let mut inputs : NameMap Nat := {}
  for n in all do
    for c in ← sources n do inputs := inputs.insert c (inputs.getD c 0 + 1)
  out := out ++ s!"\n{bar}\nThe module that declares each unproved input, and the number of lists above that contain it\n{bar}\n\n"
  for (c, k) in inputs.toList do
    out := out ++ s!"{moduleOf env c}  {c}  ({k})\n"
  IO.FS.writeFile "results/elaborated.txt" out

end Checks
