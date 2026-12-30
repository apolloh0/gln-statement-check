# gln-statement-check

Do the statements in `Challenge.lean` of
[constantterm/gln](https://github.com/constantterm/gln) mean what their names suggest?

`constantterm/gln` is an anonymous Lean library of about 18 million lines that claims Langlands
reciprocity for GL_n and related results. Andrew Sutherland's page at MIT
(<https://math.mit.edu/~drew/gln/>) checks that the library proves the statements of its challenge
file. It does not check what those statements mean: the challenge defines everything its statements
use in 37,779 lines of its own, on top of Mathlib.

This repository holds a local audit of seven of those statements, made on 2026-12-29 against commit
`2e2c0bfdd88e`. Six clauses are restated in Mathlib vocabulary alone and proved equivalent to the
challenge's clauses. From a seventh, `Model.StrongArtin`, two corollaries in Mathlib vocabulary are
derived: the Riemann hypothesis for the Dedekind zeta function of every number field, and for odd
Dirichlet characters of prime power modulus.

**Read `results/NOTES.md` first.** It is the audit's record. Every claim in it is marked
`[verified]` (checked by Lean, or by a computation that was run), `[assumed]` (a mathematical
reading that no specialist has checked) or `[open]`.

## What this does and does not show

- Every result that uses a `Results.*` theorem is conditional on MIT's `comparator` check. The
  challenge states those theorems with `sorry`, and this repository builds the challenge only,
  never the library. On 2026-12-29 `comparator` was still running.
- Seven clauses were tested. About 250 were not, and the seven were the easiest to restate.
- The verdicts on whether each restated clause is the standard conjecture are AI readings. No
  number theorist has confirmed them.
- The proofs were written, and the second readings given, by Claude models. That is not
  independence.

## Reproduce

You need [elan](https://github.com/leanprover/elan) and about 8 GB of free disk. The Lean toolchain
is `v4.34.1` and Mathlib is at its tag `v4.34.1`.

```
shasum -a 256 Challenge.lean comparator.json      # sha256sum on Linux
lake exe cache get
lake build Challenge Anchors Witnesses DedekindZeta Cyclotomic CyclotomicInertia DirichletL CrossChecks MathlibCopies CopyCheck
lake env lean results/Checks.lean
python3 results/pcurvature_check.py
python3 results/casimir_check.py
```

The two hashes should be those on the MIT page:

```
7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d  Challenge.lean
ed38cb3f4b485b1110c11b77529d609d00f75b31283bc1e75ced2452e8e7b18e  comparator.json
```

`Challenge.lean` builds in about 7 minutes with a peak of about 10.5 GB of memory. The build
includes `CopyCheck`, which fails if an anchor differs from its Mathlib-only copy.
`results/Checks.lean` rewrites `results/elaborated.txt` and fails if a statement that should use
Mathlib vocabulary only mentions a constant of the challenge or of this project, if a listed result
depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound` and `sorryAx`, if a
listed result has an unproved input not declared in the module `Challenge`, or if a result on the
cyclotomic character has any unproved input. The two Python scripts use the standard library only.

Building a Lean file runs its macros. `Challenge.lean` defines one command, `new_file`, and one
tactic macro, `in_class`. Nothing here fetches or builds the library itself.

## Layout

```
Challenge.lean, comparator.json   the challenge files, unmodified, from constantterm/gln at 2e2c0bfdd88e
lakefile.toml, lean-toolchain, lake-manifest.json
results/NOTES.md                  the audit's record: every claim, with its mark
results/Anchors.lean              the six anchors: `X` and `X_iff` for each
results/MathlibCopies.lean        the same six statements in a file that imports only Mathlib
results/CopyCheck.lean            fails the build if an anchor differs from its copy
results/Witnesses.lean            non-emptiness witnesses for the reciprocity clause
results/DedekindZeta.lean         the Riemann hypothesis for Dedekind zeta functions, from `StrongArtin`
results/DirichletL.lean           the same for odd Dirichlet characters of prime power modulus
results/Cyclotomic.lean, results/CyclotomicInertia.lean
                                  the cyclotomic character against the Fontaine-Mazur hypotheses
results/CrossChecks.lean          cross-checks, including the comparison with `ExtendedRiemannHypothesis`
results/Checks.lean               the checks; writes `elaborated.txt`
results/elaborated.txt            every statement, fully elaborated, with unproved inputs and axioms
results/elaborated.prev.txt       the output of the clean rebuild of 2026-12-29, before the last checks were added
results/pcurvature_check.py, results/casimir_check.py
                                  numerical tests for anchors 4 and 6
downloads/ExtendedRiemannHypothesis/
                                  one statement file, unmodified, from AndrewVSutherland/alpoge-anon-claude
challenge_index.py, gln-headline-clauses-by-dependency-size.csv
                                  a text-based index of the challenge's named clauses (a heuristic, for navigation)
logs/                             build logs
```

## Licences

- This repository's own Lean files and scripts: Apache-2.0, in `LICENSE`.
- `results/NOTES.md` and this README: CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/>.
- Files from other projects keep their own licences and notices. See `NOTICE`.

By apolloh0.
