import Challenge

/-!
# Mathlib-only consequences of `Challenge.lean`

For every anchor `X` there are two theorems.

* `X` states the anchor in Mathlib vocabulary alone and is proved from the matching conjunct of a
  `Results.*` theorem. `#print axioms X` shows `sorryAx`, because `Results.*` is stated with `sorry`
  in the challenge file.
* `X_iff` proves `challenge clause ↔ X` without using any `Results.*` theorem. `#print axioms X_iff`
  must not show `sorryAx`: then the translation itself is sound in both directions and the only gap
  in `X` is the `Results.*` theorem.

`#assert_mathlib_only X` fails unless every constant of the elaborated statement of `X`, instances
included, is declared outside the module `Challenge` and outside this file.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- `Challenge` leaves some global instances behind that compete with Mathlib's on every commutative
ring and group (`RamanujanBridge.ofRing`, L7775, and `CompletedLFunctionComparison.ofGroup`,
L10063). The challenge file switches them off section by section, and so does this file. Without
these lines three of the statements below elaborate through them. -/
attribute [-instance] GeneralLinearForms.RamanujanBridge.ofRing
attribute [-instance] GeneralLinearForms.RamanujanBridge.Ops.toAdd
  GeneralLinearForms.RamanujanBridge.Ops.toMul GeneralLinearForms.RamanujanBridge.Ops.toNeg
  GeneralLinearForms.RamanujanBridge.Ops.toOne GeneralLinearForms.RamanujanBridge.Ops.toZero
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.ofGroup
attribute [-instance] TotallyRealModularity.FontaineLaffaille.h.instNeZeroNat_functoriality

open Lean Elab Command in
/-- Fails if the statement of the theorem mentions a constant declared in `Challenge` or here. -/
elab "#assert_mathlib_only " id:ident : command => do
  let env ← getEnv
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let some info := env.find? name | throwError "unknown constant {name}"
  let mut modules : NameSet := {}
  let used := info.type.getUsedConstants
  for c in used do
    match env.getModuleIdxFor? c with
    | none => throwError "{name}: the statement uses {c}, declared in this file"
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      if m.getRoot == `Challenge then
        throwError "{name}: the statement uses {c}, declared in {m}"
      modules := modules.insert m.getRoot
  if info.type.hasSorry then throwError "{name}: the statement contains sorry"
  unless info.levelParams.isEmpty do throwError "{name}: universe parameters {info.levelParams}"
  logInfo m!"{name}: {used.size} constants in the statement, all from {modules.toList}"

namespace Anchors

/-! ## 1. Potentially unramified Fontaine–Mazur -/

section FontaineMazur

open NumberField

/-- A continuous `ℓ`-adic representation of the absolute Galois group of a number field that is
ramified at finitely many primes and has finite inertia image at every prime above `ℓ` has finite
image. -/
theorem potentially_unramified_fontaine_mazur
    (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
    (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ))
    (continuous : Continuous ρ)
    (finitely_ramified : {𝔭 : Ideal (𝓞 K) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)),
      𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
        ∃ σ ∈ 𝔓.inertia Gal(AlgebraicClosure K/K), ρ σ ≠ 1}.Finite)
    (finite_inertia_above_ℓ : ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal →
      (ℓ : 𝓞 (AlgebraicClosure K)) ∈ 𝔓 →
        (ρ '' 𝔓.inertia Gal(AlgebraicClosure K/K)).Finite) :
    (Set.range ρ).Finite :=
  Results.artin_type_implies_artin.2.2.2 K ℓ r ρ continuous finitely_ramified finite_inertia_above_ℓ

theorem potentially_unramified_fontaine_mazur_iff :
    FontaineMazurTheory.WeightZeroImpliesFiniteImage ↔
      type_of% @potentially_unramified_fontaine_mazur :=
  Iff.rfl

end FontaineMazur

/-! ## 2. Grothendieck's `p`-curvature conjecture for scalar equations over `ℤ[X]` -/

section PCurvature

open Polynomial
open scoped PowerSeries

/-- If `∑ i ≤ r, a i * y^(i) = 0` with `a i ∈ ℤ[X]` has a full set of polynomial solutions modulo
almost every prime, then every power series solution at every point, over every field of
characteristic zero, is algebraic. -/
theorem p_curvature_scalar
    (r : ℕ) (a : ℕ → ℤ[X]) (leading : a r ≠ 0)
    (full_mod_p : ∃ p₀, ∀ p ≥ p₀, Nat.Prime p → ∃ y : Fin r → (ZMod p)[X],
      (LinearIndependent (Algebra.adjoin (ZMod p) {(X : (ZMod p)[X]) ^ p}) y ∨
          (Matrix.of fun i j : Fin r => derivative^[i] (y j)).det ≠ 0) ∧
        ∀ j, ∑ i ∈ .range (r + 1),
          (a i).map (Int.castRingHom (ZMod p)) * derivative^[i] (y j) = 0)
    (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧)
    (solution : ∑ i ∈ .range (r + 1),
      (taylor s ((a i).map (Int.castRingHom L)) : L[X]) * PowerSeries.derivative^[i] y = 0) :
    IsAlgebraic L[X] y :=
  Results.p_curvature_theorem.2.2.2.2.1.2.2.2 r a leading full_mod_p L s y solution

theorem p_curvature_scalar_iff :
    PCurvatureTheory.ScalarForm ↔ type_of% @p_curvature_scalar :=
  Iff.rfl

end PCurvature

/-! ## 3. The Riemann hypothesis -/

section RiemannHypothesis

/-- Mathlib's `RiemannHypothesis`, unfolded. -/
theorem riemann_hypothesis (s : ℂ) (zero : riemannZeta s = 0)
    (nontrivial : ¬∃ n : ℕ, s = -2 * (n + 1)) (ne_one : s ≠ 1) : s.re = 1 / 2 :=
  Results.riemann_hypothesis_standard_and_pairs.2.2.2.2 s zero nontrivial ne_one

theorem riemann_hypothesis_iff : _root_.RiemannHypothesis ↔ type_of% @riemann_hypothesis :=
  Iff.rfl

end RiemannHypothesis

/-! ## 4. Grothendieck's `p`-curvature conjecture for systems on an open part of the line

The helper `GrothendieckKatz.higherMatrix` is replaced by its defining recursion: `G m` is the
matrix with `y^(m) = q^(-m) G m y` for every solution of `q y' = A y`. -/

section OnLine

open Polynomial
open scoped PowerSeries

theorem p_curvature_on_line
    (k : Type) [Field k] [CharZero k] (n : ℕ) (q : k[X]) (A : Matrix (Fin n) (Fin n) k[X])
    (q_ne_zero : q ≠ 0)
    (G : ℕ → Matrix (Fin n) (Fin n) k[X]) (G_zero : G 0 = 1)
    (G_succ : ∀ m, G (m + 1) =
      q • (G m).map derivative - ((m : k[X]) * derivative q) • G m + G m * A)
    (zero_p_curvature : ∃ (R : Subalgebra ℤ k) (p₀ : ℕ), R.FG ∧
      ∀ p ≥ p₀, p.Prime → ∀ i j m, ∃ r ∈ R, (G p i j).coeff m = p * r)
    (K : Type) [Field K] [Algebra k K] (a : K) (y : Fin n → K⟦X⟧)
    (solution : ∀ i, ((taylor a (q.map (algebraMap k K)) : K[X]) : K⟦X⟧) *
        PowerSeries.derivative (R := K) (y i) =
      ∑ j, ((taylor a ((A i j).map (algebraMap k K)) : K[X]) : K⟦X⟧) * y j) :
    ∀ i, IsAlgebraic K[X] (y i) := by
  obtain rfl : G = GrothendieckKatz.higherMatrix q A := by
    funext m
    induction m with
    | zero => exact G_zero
    | succ m ih => rw [G_succ, ih]; rfl
  exact Results.p_curvature_theorem.2.2.2.1 k n q A q_ne_zero zero_p_curvature K a y solution

theorem p_curvature_on_line_iff :
    GrothendieckKatz.GrothendieckOnLine ↔ type_of% @p_curvature_on_line := by
  constructor
  · intro h k _ _ n q A hq G h0 hS hp K _ _ a y hy
    obtain rfl : G = GrothendieckKatz.higherMatrix q A := by
      funext m
      induction m with
      | zero => exact h0
      | succ m ih => rw [hS, ih]; rfl
    exact h k n q A hq hp K a y hy
  · intro h k _ _ n q A hq hp K _ _ a y expand hy
    exact h k n q A hq (GrothendieckKatz.higherMatrix q A) rfl (fun _ => rfl) hp K a y hy

end OnLine

/-! ## 5. Hecke eigenvalues of Maass forms of Laplace eigenvalue `1/4`

The helpers `Quarter.IsMaassForm` and `Quarter.maassHecke` are written out. -/

section Maass

open UpperHalfPlane CongruenceSubgroup Laplacian
open scoped MatrixGroups ContDiff

theorem maass_eigenvalues_algebraic
    (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) (a : ℕ → ℂ) (level_pos : 0 < N)
    (smooth : ContDiffOn ℝ ∞ (f ∘ ofComplex) {z | 0 < z.im})
    (automorphic : ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1 : ℤ) * f z)
    (bounded : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C)
    (cuspidal : ∀ (γ : SL(2, ℤ)) (z : ℍ), ∫ x in (0 : ℝ)..N, f (γ • (x +ᵥ z)) = 0)
    (laplace : ∀ z : ℍ, -(z.im : ℂ) ^ 2 * Δ (f ∘ ofComplex) (z : ℂ) = f z / 4)
    (f_ne_zero : f ≠ 0)
    (hecke : ∀ n : ℕ, 0 < n → (fun z : ℍ => (√n : ℂ)⁻¹ * ∑ ad ∈ n.divisorsAntidiagonal, χ ad.1 *
      ∑ b ∈ Finset.range ad.2, f (ofComplex ((ad.1 * z + b) / ad.2))) = a n • f) :
    ∀ n, 0 < n → IsAlgebraic ℚ (a n) :=
  Results.eigenvalue_one_quarter_implies_artin.1 N χ f a level_pos
    ⟨smooth, automorphic, bounded, cuspidal, laplace⟩ f_ne_zero hecke

theorem maass_eigenvalues_algebraic_iff :
    Quarter.EigenvaluesAreAlgebraic ↔ type_of% @maass_eigenvalues_algebraic :=
  ⟨fun h N χ f a hN h₁ h₂ h₃ h₄ h₅ => h N χ f a hN ⟨h₁, h₂, h₃, h₄, h₅⟩,
    fun h N χ f a hN hf => h N χ f a hN hf.1 hf.2 hf.3 hf.4 hf.5⟩

end Maass

/-! ## 6. Eigenforms on `GL₂` over a number field with infinitesimal character zero

The clause is `FiniteCoverTheory.Statement.ArtinAtEveryPrime`. The fields of the structure
`RankTwoForms.Statement.Eigenform` are separate hypotheses. The helpers that occur more than once
(`diagonalGL`, `atEmbedding`, `infiniteAdele`, `near`, `lie`) are variables fixed by a defining
equation; the others (`adeleAt`, `InCompletion`, `HasExponents`, `IsAlgebraic`, `satake`,
`polynomial`, `HasPolynomial`, `IsIrreducible`, `GaloisGroup`) are written out. -/

/- More global instances of the challenge that would enter this statement: two `Fintype` instances
on the infinite places (L566) and five `private` ones on `v.adicCompletion K` (L7226-7234). The
challenge file switches them off too. Private names cannot be used in another file, so the second
group is erased by a search. -/
attribute [-instance] AutomorphicRepresentationsGL.instFintypeCP
  AutomorphicRepresentationsGL.instFintypeRP

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  for (c, _) in (Lean.Meta.instanceExtension.getState env).instanceNames.toList do
    let some i := env.getModuleIdxFor? c | continue
    if Lean.isPrivateName c && (env.header.moduleNames[i.toNat]!).getRoot == `Challenge then
      Lean.Attribute.erase c `instance

section Artin

open NumberField IsDedekindDomain MeasureTheory Polynomial
open Matrix.GeneralLinearGroup (upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped AdeleRing ComplexConjugate

open Classical in
/-- "Algebraic of weight 0", unfolded: both exponents are 0 at every embedding. -/
theorem isAlgebraic_zero_iff {F : Type} [Field F] [NumberField F]
    (f : RankTwoForms.Statement.Eigenform F) :
    FiniteCoverTheory.Statement.IsAlgebraic f 0 ↔
      (∀ g, ContDiffAt ℝ 2 (FiniteCoverTheory.Statement.near f.φ g) 0) ∧
      (∀ σ g, ∑ i, FiniteCoverTheory.Statement.lie σ i i f.φ g = 0) ∧
      ∀ σ g, ∑ i, ∑ j, FiniteCoverTheory.Statement.lie σ i j
        (FiniteCoverTheory.Statement.lie σ j i f.φ) g = -(1 / 2) * f.φ g := by
  constructor
  · intro h
    have h' : ∀ σ, FiniteCoverTheory.Statement.HasExponents f.φ σ 0 0 := fun σ => by
      obtain ⟨a, ha, b, hb, H⟩ := h σ
      have e : ((0 : ℕ) : ℂ) - ((0 : ℕ) : ℂ) / 2 = 0 := by norm_num
      rw [Nat.le_zero.1 ha, Nat.le_zero.1 hb, e] at H
      exact H
    obtain ⟨σ₀⟩ : Nonempty (F →+* ℂ) := inferInstance
    refine ⟨(h' σ₀).smooth, fun σ g => ?_, fun σ g => ?_⟩
    · exact ((h' σ).centre g).trans (by ring)
    · exact ((h' σ).casimir g).trans (by ring)
  · intro h σ
    have H : FiniteCoverTheory.Statement.HasExponents f.φ σ 0 0 :=
      { smooth := h.1
        centre := fun g => (h.2.1 σ g).trans (by ring)
        casimir := fun g => (h.2.2 σ g).trans (by ring) }
    have e : ((0 : ℕ) : ℂ) - ((0 : ℕ) : ℂ) / 2 = 0 := by norm_num
    refine ⟨0, le_rfl, 0, le_rfl, ?_⟩
    rw [e]
    exact H

/-- The polynomial attached to the Satake parameters in weight 0. -/
theorem polynomial_satake {F : Type} [Field F] [NumberField F]
    (f : RankTwoForms.Statement.Eigenform F) (v : HeightOneSpectrum (𝓞 F)) :
    FiniteCoverTheory.Statement.polynomial (FiniteCoverTheory.Statement.satake f) 0 v =
      (X - C (f.α v)) * (X - C (f.β v)) := by
  simp [FiniteCoverTheory.Statement.polynomial, FiniteCoverTheory.Statement.satake]

open Classical in
/-- A cuspidal Hecke eigenform on `GL₂` over a number field whose infinitesimal character is zero at
every embedding (Laplace eigenvalue `1/4` at a real place) comes from an irreducible
two-dimensional complex Galois representation with finite image: at every prime not dividing the
level the representation is unramified and arithmetic Frobenius has the Satake parameters as
eigenvalues. -/
theorem maass_implies_artin
    (F : Type) [Field F] [NumberField F]
    -- helpers, each fixed by its defining equation
    (diag : 𝔸[F]ˣ → 𝔸[F]ˣ → GL (Fin 2) 𝔸[F])
    (diag_def : ∀ a d, (diag a d).1 = !![a.1, 0; 0, d.1])
    (direction : (F →+* ℂ) → ℂ → mixedSpace F)
    (direction_def : ∀ σ z, direction σ z =
      (fun w => if w.1.embedding = σ then z.re else 0,
        fun w => if w.1.embedding = σ then z else
          if w.1.embedding = ComplexEmbedding.conjugate σ then conj z else 0))
    (infinite : mixedSpace F → 𝔸[F])
    (infinite_def : ∀ x, infinite x = ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x, 0))
    (near : (GL (Fin 2) 𝔸[F] → ℂ) → GL (Fin 2) 𝔸[F] → (Fin 2 → Fin 2 → mixedSpace F) → ℂ)
    (near_def : ∀ ψ g A, near ψ g A =
      if h : IsUnit (1 + (Matrix.of A).map infinite) then ψ (g * h.unit) else 0)
    (lie : (F →+* ℂ) → Fin 2 → Fin 2 → (GL (Fin 2) 𝔸[F] → ℂ) → GL (Fin 2) 𝔸[F] → ℂ)
    (lie_def : ∀ σ i j ψ g, lie σ i j ψ g =
      (deriv (fun t : ℝ => near ψ g (t • Matrix.single i j (direction σ 1))) 0 -
        Complex.I * deriv (fun t : ℝ => near ψ g (t • Matrix.single i j (direction σ Complex.I))) 0) /
          (InfinitePlace.mk σ).mult)
    -- a cuspidal Hecke eigenform
    (φ : GL (Fin 2) 𝔸[F] → ℂ) (φ_ne_zero : φ ≠ 0) (continuous : Continuous φ)
    (bounded : ∃ C, ∀ g, ‖φ g‖ ≤ C)
    (automorphic : ∀ (γ : GL (Fin 2) F) (g),
      φ (Matrix.GeneralLinearGroup.map (algebraMap F 𝔸[F]) γ * g) = φ g)
    (ω : 𝔸[F]ˣ →ₜ* Circle) (central : ∀ z g, φ (diag z z * g) = ω z * φ g)
    (𝔫 : Ideal (𝓞 F)) (level_ne_bot : 𝔫 ≠ ⊥)
    (level : ∀ g k : GL (Fin 2) 𝔸[F],
      (∀ i j, (((k.1 - 1) i j).1 = 0 ∧
          ∀ v, ∃ a ∈ 𝔫, Valued.v (((k.1 - 1) i j).2 v) ≤ v.intValuation a) ∧
        ((k⁻¹.1 - 1) i j).1 = 0 ∧
          ∀ v, ∃ a ∈ 𝔫, Valued.v (((k⁻¹.1 - 1) i j).2 v) ≤ v.intValuation a) →
      φ (g * k) = φ g)
    (cuspidal : ∀ [MeasurableSpace (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F)]
      [BorelSpace (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F)]
      (μ : Measure (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F)) [μ.IsAddHaarMeasure] (g),
      ∫ x, φ (upperRightHom x.out * g) ∂μ = 0)
    (α β : HeightOneSpectrum (𝓞 F) → ℂ)
    (hecke : ∀ (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ), ¬v.asIdeal ∣ 𝔫 →
      Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) → ∀ g,
        ∑ᶠ b : 𝓞 F ⧸ v.asIdeal,
            φ (g * upperRightHom (R := 𝔸[F]) (0, RestrictedProduct.single
                (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) v
                (algebraMap (𝓞 F) (v.adicCompletion F) b.out)) *
              diag (IdeleGroup.ofAdicCompletion (𝓞 F) F v ϖ) 1) +
          φ (g * diag 1 (IdeleGroup.ofAdicCompletion (𝓞 F) F v ϖ)) =
        √(v.asIdeal.absNorm : ℝ) * (α v + β v) * φ g)
    (hecke_det : ∀ (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ), ¬v.asIdeal ∣ 𝔫 →
      Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) →
        α v * β v = ω (IdeleGroup.ofAdicCompletion (𝓞 F) F v ϖ))
    -- "algebraic of weight 0"
    (smooth : ∀ g, ContDiffAt ℝ 2 (near φ g) 0)
    (centre : ∀ σ g, ∑ i, lie σ i i φ g = 0)
    (casimir : ∀ σ g, ∑ i, ∑ j, lie σ i j (lie σ j i φ) g = -(1 / 2) * φ g) :
    ∃ r : Gal(AlgebraicClosure F/F) →ₜ* GL (Fin 2) ℂ, (Set.range r).Finite ∧
      (∀ V : Submodule ℂ (Fin 2 → ℂ), (∀ g, ∀ x ∈ V, (r g).1.mulVec x ∈ V) → V = ⊥ ∨ V = ⊤) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), ¬v.asIdeal ∣ 𝔫 →
        ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsPrime → 𝔓.LiesOver v.asIdeal →
          ∀ σ : Gal(AlgebraicClosure F/F),
            ((∀ x, σ • x - x ∈ 𝔓) → r σ = 1) ∧
            ((∀ x, σ • x - x ^ v.asIdeal.absNorm ∈ 𝔓) →
              (r σ).1.charpoly = (X - C (α v)) * (X - C (β v))) := by
  obtain rfl : diag = RankTwoForms.Statement.diagonalGL := by
    funext a d; exact Units.ext (diag_def a d)
  obtain rfl : direction = FiniteCoverTheory.Statement.atEmbedding := by
    funext σ z; exact direction_def σ z
  obtain rfl : infinite = FiniteCoverTheory.Statement.infiniteAdele := by
    funext x; exact infinite_def x
  obtain rfl : near = FiniteCoverTheory.Statement.near := by
    funext ψ g A; exact near_def ψ g A
  obtain rfl : lie = FiniteCoverTheory.Statement.lie := by
    funext σ i j ψ g; exact lie_def σ i j ψ g
  let f : RankTwoForms.Statement.Eigenform F :=
    { φ := φ, ne_zero := φ_ne_zero, continuous := continuous, bounded := bounded
      left := automorphic, ω := ω, central := central, level := 𝔫, level_ne_bot := level_ne_bot
      right := level, cuspidal := cuspidal, α := α, β := β, hecke := hecke, det := hecke_det }
  obtain ⟨r, finite, irreducible, H⟩ := Results.eigenvalue_one_quarter_implies_artin.2.2.2.1 F f
    ((isAlgebraic_zero_iff f).2 ⟨smooth, centre, casimir⟩)
  refine ⟨r, finite, irreducible, fun v hv => ?_⟩
  have := H v hv
  rwa [polynomial_satake] at this

theorem maass_implies_artin_iff :
    FiniteCoverTheory.Statement.ArtinAtEveryPrime ↔ type_of% @maass_implies_artin := by
  constructor
  · intro h F _ _ diag diag_def direction direction_def infinite infinite_def near near_def lie
      lie_def φ φ_ne_zero continuous bounded automorphic ω central 𝔫 level_ne_bot level cuspidal
      α β hecke hecke_det smooth centre casimir
    obtain rfl : diag = RankTwoForms.Statement.diagonalGL := by
      funext a d; exact Units.ext (diag_def a d)
    obtain rfl : direction = FiniteCoverTheory.Statement.atEmbedding := by
      funext σ z; exact direction_def σ z
    obtain rfl : infinite = FiniteCoverTheory.Statement.infiniteAdele := by
      funext x; exact infinite_def x
    obtain rfl : near = FiniteCoverTheory.Statement.near := by
      funext ψ g A; exact near_def ψ g A
    obtain rfl : lie = FiniteCoverTheory.Statement.lie := by
      funext σ i j ψ g; exact lie_def σ i j ψ g
    let f : RankTwoForms.Statement.Eigenform F :=
      { φ := φ, ne_zero := φ_ne_zero, continuous := continuous, bounded := bounded
        left := automorphic, ω := ω, central := central, level := 𝔫, level_ne_bot := level_ne_bot
        right := level, cuspidal := cuspidal, α := α, β := β, hecke := hecke, det := hecke_det }
    obtain ⟨r, finite, irreducible, H⟩ :=
      h F f ((isAlgebraic_zero_iff f).2 ⟨smooth, centre, casimir⟩)
    refine ⟨r, finite, irreducible, fun v hv => ?_⟩
    have := H v hv
    rwa [polynomial_satake] at this
  · intro h F _ _ f hf
    obtain ⟨smooth, centre, casimir⟩ := (isAlgebraic_zero_iff f).1 hf
    obtain ⟨r, finite, irreducible, H⟩ := h F RankTwoForms.Statement.diagonalGL (fun _ _ => rfl)
      FiniteCoverTheory.Statement.atEmbedding (fun _ _ => rfl)
      FiniteCoverTheory.Statement.infiniteAdele (fun _ => rfl)
      FiniteCoverTheory.Statement.near (fun _ _ _ => rfl)
      FiniteCoverTheory.Statement.lie (fun _ _ _ _ _ => rfl)
      f.φ f.ne_zero f.continuous f.bounded f.left f.ω f.central f.level f.level_ne_bot f.right
      f.cuspidal f.α f.β f.hecke f.det smooth centre casimir
    refine ⟨r, finite, irreducible, fun v hv => ?_⟩
    rw [polynomial_satake]
    exact H v hv

end Artin

end Anchors

/-! ## Checks -/

#assert_mathlib_only Anchors.potentially_unramified_fontaine_mazur
#assert_mathlib_only Anchors.p_curvature_scalar
#assert_mathlib_only Anchors.riemann_hypothesis
#assert_mathlib_only Anchors.p_curvature_on_line
#assert_mathlib_only Anchors.maass_eigenvalues_algebraic
#assert_mathlib_only Anchors.maass_implies_artin

#print axioms Anchors.potentially_unramified_fontaine_mazur_iff
#print axioms Anchors.p_curvature_scalar_iff
#print axioms Anchors.riemann_hypothesis_iff
#print axioms Anchors.p_curvature_on_line_iff
#print axioms Anchors.maass_eigenvalues_algebraic_iff
#print axioms Anchors.maass_implies_artin_iff

#print axioms Anchors.potentially_unramified_fontaine_mazur
#print axioms Anchors.p_curvature_scalar
#print axioms Anchors.riemann_hypothesis
#print axioms Anchors.p_curvature_on_line
#print axioms Anchors.maass_eigenvalues_algebraic
#print axioms Anchors.maass_implies_artin
