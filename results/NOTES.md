# Do the statements in `Challenge.lean` mean what their names suggest?

Local check of `constantterm/gln` at commit `2e2c0bfdd88e`, 2026-12-29 (Pacific).

**Result.** Six clauses of the `Results.*` theorems were restated in Mathlib vocabulary alone and proved from those theorems. Of the first five, three are the standard conjecture, or equivalent to it; one is formally a special case of the standard conjecture; one is weaker than its context suggests. The sixth, `ArtinAtEveryPrime`, is the strong form that the fifth lacks, and reads as equivalent to the standard conjecture over every number field. A further clause, `Model.StrongArtin`, was shown to imply the Riemann hypothesis for the Dedekind zeta function of every number field, and the Riemann hypothesis for the L-function of every odd Dirichlet character of prime power modulus, which tests the challenge's own definition of an L-function, a ramified factor included. No clause was found to be vacuous or defective. The other clauses, about 250 of them, were not checked this way.

Each claim is marked:

- **[verified]**: checked by Lean, or by a computation that was run here.
- **[assumed]**: a mathematical reading or a recalled fact. Not checked by a specialist.
- **[open]**: not settled.

## What the result depends on

- **[open] The proofs of `Results.*`.** The challenge states them with `sorry`; the evidence that they are proved is the MIT check (<https://math.mit.edu/~drew/gln/>). Rechecked on 2026-12-29 at 21:23 PST: the page was last updated that day at 07:31 PST (15:31 UTC); 5 of 8 checks had passed, `comparator` was still running, 2 gave no verdict because the export is too large for con-ron, and nothing had been rejected. Three of the checks compare the library's statements with the challenge's: con-leche `--compare` has passed, con-ron `--compare` gave no verdict, and `comparator` is the one still running.
- **[verified] Every `sorry` is on MIT's list.** All 516 constants of the compiled challenge that contain `sorry` are among the 3,858 names in `comparator.json`. If `comparator` passes, no `sorryAx` reported below remains open.
- **[verified] The unproved inputs come from the challenge.** The proofs listed in `elaborated.txt` have 173 different unproved inputs, and every one is declared in the module `Challenge`. `Checks.lean` tests the module, not the name: one input, `IntermediateField.isScalarTower_of_isScalarTower` (L3656), has a name in a Mathlib namespace.
- **[verified] The results match the files.** On 2026-12-29 (21:11 to 21:21 PST) all eight modules were rebuilt from an empty `.lake/build`, and `Checks.lean` wrote the same `elaborated.txt` as before, byte for byte (`elaborated.prev.txt`).
- **[verified] Files.** `Challenge.lean` and `comparator.json` match the sha256 values on the MIT page. Mathlib is at `d13f23b7` (tag `v4.34.1`), Lean is `v4.34.1`.
- **[verified] Build.** `Challenge.lean` builds without errors in 7 min 9 s with a peak of 10.5 GB of memory (M2 Max, 96 GB).

## The six anchors (criteria 1 and 2)

`Anchors.lean` has two theorems per anchor: `X`, the Mathlib-only statement proved from `Results.*`, and `X_iff`, which proves that it is equivalent to the challenge's clause.

| Anchor in `Anchors.lean` | Clause | Conjunct |
|---|---|---|
| `potentially_unramified_fontaine_mazur` | `FontaineMazurTheory.WeightZeroImpliesFiniteImage` | `artin_type_implies_artin.2.2.2` |
| `p_curvature_scalar` | `PCurvatureTheory.ScalarForm` | `p_curvature_theorem.2.2.2.2.1.2.2.2` |
| `riemann_hypothesis` | Mathlib's `RiemannHypothesis` | `riemann_hypothesis_standard_and_pairs.2.2.2.2` |
| `p_curvature_on_line` | `GrothendieckKatz.GrothendieckOnLine` | `p_curvature_theorem.2.2.2.1` |
| `maass_eigenvalues_algebraic` | `Quarter.EigenvaluesAreAlgebraic` | `eigenvalue_one_quarter_implies_artin.1` |
| `maass_implies_artin` | `FiniteCoverTheory.Statement.ArtinAtEveryPrime` | `eigenvalue_one_quarter_implies_artin.2.2.2.1` |

- **[verified]** All six compile, and the conjunct paths are right.
- **[verified]** No constant in any of the six statements, instances included, comes from `Challenge` or from a file of this project. `#assert_mathlib_only` makes the build fail otherwise, and `Checks.lean` tests it against a list of allowed library modules.
- **[verified]** All six statements are identical, term for term, to the copies in `MathlibCopies.lean`, a file that imports only Mathlib. `CopyCheck.lean` compares them and fails the build if one differs, if an anchor has no copy, or if the file of copies imports anything else.
- **[verified]** The `X_iff` theorems use no `sorry`, so inlining the helpers lost nothing. The sixth anchor inlines 15 of them.
- **[verified]** The challenge's own clauses contain no challenge constants except those helpers, take no arguments and have no universe parameters. So they have no hidden instances and no auto-bound variables.

`elaborated.txt` has the full `pp.explicit` text of each statement and clause. It lists the unproved inputs and the axioms of each proof, and the module that declares each input.

**Trap for anyone importing `Challenge`.** [verified] It leaves global instances switched on (`GeneralLinearForms.RamanujanBridge.ofRing`, L7775; `CompletedLFunctionComparison.ofGroup`, L10063) that compete with Mathlib's `+`, `*`, `0` and `1`. The first version of three anchors silently elaborated through challenge instances. The challenge file avoids this with `attribute [-instance]` lines, and `Anchors.lean` now does the same. The sixth anchor needed two more groups switched off: `Fintype` instances on the infinite places (L566), and five `private` instances on `v.adicCompletion K` (L7226–7234), which another file cannot name and has to erase by a search. `DirichletL.lean` needed two more: `sorry` instances on `AlgebraicClosure ℚ` (`instIsGaloisRatOm`, `instIsAlgClosureRatQbar`), which put `sorryAx` into a lemma that uses Mathlib only.

## Is it the standard conjecture? (criterion 3)

The verdicts come from a Fable subagent that saw only the bare statements and their elaborated form, not the names of the clauses or our own reading. Its brief did name the conjectures to compare anchors 4, 5 and 6 with, and for anchor 6 the points to examine. All of the verdicts are **[assumed]** unless marked otherwise. Literature references and claims about what is open are from memory, except where an arXiv number is given.

### 1. Potentially unramified Fontaine–Mazur: equivalent reformulation

A continuous ℓ-adic representation of the Galois group of a number field, ramified at finitely many primes and with finite inertia image at every prime above ℓ, has finite image.

- Equivalent, over all number fields together, to the unramified Fontaine–Mazur conjecture (Fontaine–Mazur, Conjecture 5a; so cited in arXiv:2404.18967 and arXiv:2601.20395). One direction is trivial; the other passes to a finite extension where inertia above ℓ acts trivially.
- It is **not** the main Fontaine–Mazur conjecture ("geometric representations come from geometry"). It covers the case where all Hodge–Tate weights are 0.
- Values in an algebraic closure of ℚ_ℓ make no difference: a compact image lies in a finite extension.

### 2. p-curvature for scalar equations over ℤ[X]: standard

If a linear differential equation has a full set of polynomial solutions modulo almost every prime, all its power series solutions are algebraic. This is the classical form of Grothendieck's conjecture.

- The two alternatives in the hypothesis (independence over 𝔽_p[X^p], or non-zero Wronskian) are equivalent, so the "or" adds nothing.
- Singular expansion points and arbitrary fields of characteristic 0 do not make the conclusion false.
- The general conjecture is known to reduce to the projective line minus three points (abstract of arXiv:1412.7875). **[open]** The step from number fields to ℤ[X] is unchecked.

### 3. Riemann hypothesis: standard

- **[verified]** The statement unfolds to Mathlib's `RiemannHypothesis`.
- **[verified]** The hypothesis `s ≠ 1` is redundant, because Mathlib's value of ζ at 1 is not 0.

### 4. p-curvature on the line: formally a special case, believed equivalent

Systems q·y′ = A·y over k[X] for any field k of characteristic 0, with vanishing p-curvature expressed through a finitely generated subring of k. This is Katz's formulation for trivial bundles on open subsets of the affine line. The general conjecture is believed to reduce to it.

- **[verified]** (`pcurvature_check.py`) The recursion for G is correctly normalised: q^m·y^(m) = G_m·y holds exactly on truncated power series solutions of 20 random 2×2 systems, for m ≤ 4.
- **[verified]** The divisibility condition behaves as it should on examples, for primes up to 31. It holds exactly for p ≥ 5 on x^(1/2) and x^(1/3) together and for p ≠ 3 on (1+x)^(1/3). It fails for every p on the logarithm and on the exponential.
- To check: Katz's exact hypothesis when k is not a number field, and whether that case follows from the number-field case.

### 5. Maass forms of eigenvalue 1/4: weaker, a consequence

Hecke eigenvalues of weight-0 Maass cusp forms with Laplace eigenvalue 1/4 are algebraic numbers.

- The introduction of arXiv:1702.07417 says that a Galois representation with finite image is conjectured to be attached to a weight-0 Maass form of eigenvalue 1/4. **[assumed]** That it is an even two-dimensional Artin representation is our reading, not the paper's wording. The clause keeps only algebraicity. It gives no representation, no integrality, no common coefficient field and no bound |a(p)| ≤ 2.
- **Correction, 2026-12-29.** Only this clause is weak, not the theorem. `eigenvalue_one_quarter_implies_artin` also contains `ArtinAtEveryPrime`, which does give the representation (section 6). **[open]** Its six other clauses were not examined.
- The normalisations (character, cusp condition at all cusps, sign of the Laplacian, Hecke operators including n not coprime to N) were read as correct.
- To check: algebraicity of the U_p eigenvalues for p dividing N.

### 6. Eigenvalue 1/4 implies Artin, over every number field: equivalent

A cuspidal Hecke eigenform on GL₂ over any number field, "algebraic of weight 0", has an irreducible two-dimensional complex Galois representation with finite image, unramified outside the level, in which arithmetic Frobenius at v has characteristic polynomial (X − α_v)(X − β_v).

- **[verified]** "Algebraic of weight 0" unfolds to two equations at every embedding: the central element acts by 0 and the Casimir operator by −1/2 (`Anchors.isAlgebraic_zero_iff`).
- It is the direction "automorphic to Galois" only. Over ℚ it contains the theorem of Deligne and Serre (weight one) and the open Maass case. It does not say that Artin representations are automorphic.
- **Which forms.** At a real place the condition is Laplace eigenvalue 1/4 with trivial central part: even and odd Maass forms, and also holomorphic forms of weight one. At a complex place the two embeddings together force both parameters to be 0; the eigenvalue on hyperbolic 3-space is then 1, not 1/4. In both cases these are exactly the parameters trivial on ℂˣ. **[verified numerically]** (`casimir_check.py`) The operators as written give 2w(w − 1) on y^w and k(k − 2)/2 in weight k at a real place, and w(w − 2)/2 at a complex one, so −1/2 occurs only at w = 1/2, k = 1 and w = 1. A form with a non-trivial character of ℂˣ fails.
- **Normalisation.** α and β are the unitary Satake parameters, with α·β = ω(ϖ). Matching them with arithmetic Frobenius is the classical convention. The geometric one would give an equivalent statement, because passing to the dual representation turns the arithmetic form into the geometric one.
- **Level.** Invariance under the principal congruence subgroup of level 𝔫, with nothing at the infinite places. **[verified]** For v not dividing 𝔫 the condition on an entry is integrality.
- **No K∞-finiteness.** Harmless: by strong multiplicity one the form lies in a single cuspidal representation, and the conclusion depends only on that representation and 𝔫.
- **[assumed] The hypotheses are satisfiable.** Weight-one forms and dihedral Maass forms satisfy them, by reading. **[open]** There is no Lean witness, and an unsatisfiable hypothesis would make the clause vacuous.
- **Not stated:** parity at real places, matching at primes dividing 𝔫, the conductor. They are expected to follow from the matching at the other primes.
- To check: that last step, strong multiplicity one, and the passage from the pointwise Casimir equation to the infinitesimal character, all argued from memory or by hand.

## What the Fontaine–Mazur hypotheses do

The ℓ-adic cyclotomic character, for every ℓ, tested against the hypotheses of the first anchor. Files `Cyclotomic.lean` and `CyclotomicInertia.lean`, Mathlib only, no `sorry`.

- **[verified]** It is continuous with infinite image (`exists_continuous_infinite_image`), so continuity alone does not force a finite image.
- **[verified]** It is ramified at finitely many primes in the anchor's sense (`Cyclo.finitely_ramified`).
- **[verified]** Its inertia image is infinite at every prime above ℓ (`Cyclo.infinite_inertia`), and such primes exist. So the third hypothesis is what excludes it.
- **[verified]** Without the third hypothesis the anchor is false (`CrossChecks.third_hypothesis_needed`). The first two hypotheses are accepted by the anchor itself, so these are the same predicates.
- **[verified]** The third hypothesis fails for this character (`CrossChecks.third_hypothesis_fails`). The theorem takes the hypothesis from the anchor's own type, so nothing is retyped, and `Cyclo.not_finite_inertia_above` refutes it.
- The key step is that inertia above ℓ moves any primitive ℓⁿ-th root of unity to any other (`Cyclo.exists_mem_inertia_of_isPrimitiveRoot`), proved for a general Dedekind domain in which ℓ is unramified, and applied over ℚ and over its completion. A Fable subagent wrote this proof; it was read in full and rebuilt here.

## Is the reciprocity clause empty? (criterion 4)

The clause is `MainClauses.ArithmeticGeometry.Model.AdicReciprocity` (L23721). Theorems are in `Witnesses.lean`.

- **[verified] The Galois side is not empty.** `geometric_one`: the trivial representation of every dimension is `Geometric`, proved from the definition. It uses no `Results.*` theorem. Its `sorryAx` comes only from two elementary facts about ℤ_ℓ inside the definition of `IsDeRham`, and both are proved in the same file.
- **[verified, given `Results.*`] The automorphic side is not empty.** `exists_isobaric_algebraic`: over every number field and in every rank there is an `Isobaric` and `Algebraic` family. It comes from `Model.StrongArtin` for the trivial representation. `exists_data` shows that the local Langlands data the clause quantifies over exist.
- **[verified, given `Results.*`] There are matched pairs.** `exists_matching_one`: such a family matches the trivial representation. This uses the reciprocity clause itself, so it shows what the clause yields and is not independent evidence.
- **[verified] `Algebraic` is a real condition.** `exists_not_algebraic`: some families are not `Algebraic`. It uses no `Results.*` theorem.
- **[open]** No representation was shown to fail `Geometric`. The trivial representation is the easiest case: `geometric_one` would hold even if the period ring were defined wrongly, so it does not test `IsDeRham`.
- **[open]** No `Isobaric` family was constructed without `Results.*`.
- **[open]** The `models` field of the clause (382 declarations) is still unread, as in the previous session.

## Bridge to `NumberField.dedekindZeta` (step 4, stretch)

Done, in `DedekindZeta.lean`. A Fable subagent wrote the proof; it was read in full, rebuilt and rechecked here.

**[verified, given `Results.*`]** For every number field K, (s − 1)·ζ_K(s) has an entire continuation whose zeros in the strip 0 < Re s < 1 all have real part 1/2 (`dedekindZeta_riemann_hypothesis`). The same holds for any entire continuation (`dedekindZeta_riemann_hypothesis'`). Both statements use Mathlib vocabulary only.

- **[verified]** The implication from the clause needs no `Results.*` theorem. `DZ.core` assumes `Model.StrongArtin` and `CompletedLDataExist`, and its only unproved inputs are two auxiliary facts that already occur in the definition of `StrongArtin` (`instNumberFieldF`, a field of the structure, and `blk_mul`, L3923).
- **[verified]** The challenge's local factors are the right ones for the trivial character: 1 − N(v)^(−s) at finite places, `Gammaℝ s` at real places, `Gammaℂ s` at complex places, and the factor s(s − 1) for the poles.
- **[verified]** The Euler product of `dedekindZeta` was missing from Mathlib and is proved in the file from Mathlib alone.
- **[verified] Agreement with the December release.** The statement `ExtendedRiemannHypothesis` (number 20, project 14) of github.com/AndrewVSutherland/alpoge-anon-claude, commit `d4095ece07ab`, is the same as `dedekindZeta_riemann_hypothesis` except that it covers all zeros with 0 < Re s, not only those with Re s < 1. In `CrossChecks.lean` it implies ours; ours implies it if the continuation has no zero on Re s = 1, a classical fact that Mathlib lacks for ζ_K; and its exact wording also follows from the clause used here. The statement is copied word for word; apart from the file listing, nothing else of that repository was read, and nothing of it was built.
- **Why not `dedekindZeta` itself.** It is a plain `LSeries`, which is 0 by definition where the series diverges. The Riemann hypothesis has to be stated for the continuation.
- **Why not `GrandRiemannCuspidal`**, which the handoff suggested. Its local factors are defined by choice; those of `StrongArtin` are explicit. `GrandRiemannCuspidal` was not tested.
- **What this does not test.** The trivial character is unramified everywhere and does not distinguish Frobenius from its inverse. The next section covers both.

## A ramified character through `StrongArtin`

Done, in `DirichletL.lean`. A Fable subagent wrote the proof; it was read in full, rebuilt and rechecked here. For a Dirichlet character χ mod N, the Galois character sends σ to χ(c), where σζ = ζ^c on N-th roots of unity, so arithmetic Frobenius at p goes to χ(p).

- **[verified] Unramified factor.** 1 − χ⁻¹(p)·p^(−s) for p not dividing N (`DL.finite_factor_unramified`).
- **[verified] Ramified factor.** 1 at the prime ℓ, for every χ ≠ 1 mod ℓ^k (`DL.finite_factor_ramified`). This covers χ₄ at 2.
- **[verified] Factor at infinity.** `Gammaℝ (s + 1)` for odd χ and `Gammaℝ s` for even χ. The factor s(s − 1) for the poles is absent when χ ≠ 1.
- **[verified] Together.** For odd χ mod ℓ^k the completed product is Mathlib's `DirichletCharacter.completedLFunction` of χ⁻¹ for Re s > 1 (`CrossChecks.completed_eq_completedLFunction`).
- These are what the standard theory predicts. Their only unproved input is `instNumberFieldF`, a field of the structure, proved in `Witnesses.lean`.
- **[verified, given `Results.*`]** For every odd χ mod ℓ^k, every zero of Mathlib's `DirichletCharacter.LFunction χ` with Re s > 0 has real part 1/2 (`dirichlet_riemann_hypothesis`; `chi4_riemann_hypothesis` for χ₄). Both statements use Mathlib vocabulary only, and both have the same unproved inputs as `dedekindZeta_riemann_hypothesis`.
- **[verified] The Frobenius convention is geometric.** The L-function of the Galois character of χ is L(χ⁻¹, s). `DL.convention` shows it on a character of order 4 mod 5 with χ(2) = i: the factor at 2 is 1 + i·2^(−s), not 1 − i·2^(−s). A Riemann hypothesis cannot show this, because it holds for χ and χ⁻¹ together.
- **Two conventions in one file.** `ArtinAtEveryPrime` (anchor 6) matches Satake parameters with arithmetic Frobenius, `StrongArtin` uses geometric Frobenius. Each is a usual choice and neither is an error, but combining the two clauses needs a passage to the dual.
- **[open]** Conductors, epsilon factors, composite moduli, and representations of dimension 2 or more were not tested.

## Decisions and corrections to the handoff

- 2026-12-29, user: approved the downloads named in the handoff (Lean `v4.34.1`, Mathlib `v4.34.1` with cache, two files from `constantterm/gln`). Nothing else was downloaded; Mathlib's own dependencies came with it.
- 2026-12-29, user: write these notes now and add step 4 when it finishes.
- 2026-12-29, Claude: used the handoff and this file as project records and created no separate brief or decision log.
- 2026-12-29, Claude: the lakefile sets no Lean options, so `Challenge.lean` elaborates with its own.
- 2026-12-29, Claude: step 4 uses `Model.StrongArtin` in place of `GrandRiemannCuspidal`, for the reason given above.
- 2026-12-29, Claude: the second handoff (jobs A to D) was carried out in order, except that B2 and C ran at the same time because C uses a lemma from B2. All of it is done, stretch goals included.
- Models: Fable at high effort did criterion 3 and step 4, and for the second handoff the verdict on anchor 6 and the proofs of B2 and C, as the handoffs ask. Everything else was done on Opus.
- 2026-12-29, user: approved one further download, the `ExtendedRiemannHypothesis` statement file (sha256 `babfb014…8d8c477f`, kept in `downloads/`).
- 2026-12-29: the three arXiv citations above were checked for the second handoff, not in this session.
- 2026-12-29, user: third handoff (jobs A to F), after a second reading of `results/` that found no error but six places where these notes claimed more than the files could back. All six are closed.
- 2026-12-29, source: that handoff. The second reading opened arXiv:2404.18967, 1412.7875, 1702.07417 and 2601.20395 (abstract and introduction, through an automatic account of the text), and re-ran `casimir_check.py` independently with the same numbers.
- 2026-12-29, Claude: the first script for section 4 was not kept, so `pcurvature_check.py` is a new one. One detail is sharper than before: the logarithm fails at p = 2 as well, where these notes said "every odd p".
- Correction: the handoff says `Challenge.lean` has one custom command. It also has a tactic macro, `in_class` (L10473), which is harmless.

## Reproduce

From the repository root:

```
lake build Challenge Anchors Witnesses DedekindZeta Cyclotomic CyclotomicInertia DirichletL CrossChecks MathlibCopies CopyCheck
lake env lean results/Checks.lean
python3 results/pcurvature_check.py
python3 results/casimir_check.py
```

The first command includes `CopyCheck`, which fails if an anchor differs from its Mathlib-only copy. To rule out old build products, move `.lake/build` away first; the build then takes about 9 minutes.

The second command rewrites `elaborated.txt`. It fails if

- a statement that should use Mathlib vocabulary only mentions a constant of the challenge or of this project,
- a listed result depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound` and `sorryAx`,
- a listed result has an unproved input that is not declared in the module `Challenge`,
- a result on the cyclotomic character has an unproved input or depends on `sorryAx`.

The third command repeats the numerical tests of section 4 and exits with an error if one fails. The fourth repeats the numerical test of section 6 and prints computed and predicted values side by side.
