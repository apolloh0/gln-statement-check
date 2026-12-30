import Mathlib

/-!
# Mathlib-only copies of the six anchor statements

This file imports Mathlib and nothing else, so no instance or notation of `Challenge.lean` can enter
the statements below. The text of each statement, from the first binder to the conclusion, is that
of the theorem of the same name in `Anchors.lean`. `CopyCheck.lean` compares the elaborated terms
and fails the build if one differs.

Nothing is claimed here: `statement X … : P` declares `theorem X … (_ : P) : True`, which makes Lean
elaborate the hypotheses and the conclusion `P` as it does in a theorem. This needs no `sorry`, and
unlike a definition it leaves the small proofs inside the statement in place, so that terms can be
compared one to one.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

/-- Elaborates a statement without claiming it. -/
macro "statement " n:ident bs:bracketedBinder* " : " t:term : command =>
  `(theorem $n $bs* (_ : $t) : True := trivial)

namespace MathlibCopies

section

open NumberField

statement potentially_unramified_fontaine_mazur
    (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
    (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ))
    (continuous : Continuous ρ)
    (finitely_ramified : {𝔭 : Ideal (𝓞 K) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)),
      𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
        ∃ σ ∈ 𝔓.inertia Gal(AlgebraicClosure K/K), ρ σ ≠ 1}.Finite)
    (finite_inertia_above_ℓ : ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal →
      (ℓ : 𝓞 (AlgebraicClosure K)) ∈ 𝔓 →
        (ρ '' 𝔓.inertia Gal(AlgebraicClosure K/K)).Finite) :
    (Set.range ρ).Finite

end

section

open Polynomial
open scoped PowerSeries

statement p_curvature_scalar
    (r : ℕ) (a : ℕ → ℤ[X]) (leading : a r ≠ 0)
    (full_mod_p : ∃ p₀, ∀ p ≥ p₀, Nat.Prime p → ∃ y : Fin r → (ZMod p)[X],
      (LinearIndependent (Algebra.adjoin (ZMod p) {(X : (ZMod p)[X]) ^ p}) y ∨
          (Matrix.of fun i j : Fin r => derivative^[i] (y j)).det ≠ 0) ∧
        ∀ j, ∑ i ∈ .range (r + 1),
          (a i).map (Int.castRingHom (ZMod p)) * derivative^[i] (y j) = 0)
    (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧)
    (solution : ∑ i ∈ .range (r + 1),
      (taylor s ((a i).map (Int.castRingHom L)) : L[X]) * PowerSeries.derivative^[i] y = 0) :
    IsAlgebraic L[X] y

end

section

statement riemann_hypothesis (s : ℂ) (zero : riemannZeta s = 0)
    (nontrivial : ¬∃ n : ℕ, s = -2 * (n + 1)) (ne_one : s ≠ 1) : s.re = 1 / 2

end

section

open Polynomial
open scoped PowerSeries

statement p_curvature_on_line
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
    ∀ i, IsAlgebraic K[X] (y i)

end

section

open UpperHalfPlane CongruenceSubgroup Laplacian
open scoped MatrixGroups ContDiff

statement maass_eigenvalues_algebraic
    (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) (a : ℕ → ℂ) (level_pos : 0 < N)
    (smooth : ContDiffOn ℝ ∞ (f ∘ ofComplex) {z | 0 < z.im})
    (automorphic : ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1 : ℤ) * f z)
    (bounded : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C)
    (cuspidal : ∀ (γ : SL(2, ℤ)) (z : ℍ), ∫ x in (0 : ℝ)..N, f (γ • (x +ᵥ z)) = 0)
    (laplace : ∀ z : ℍ, -(z.im : ℂ) ^ 2 * Δ (f ∘ ofComplex) (z : ℂ) = f z / 4)
    (f_ne_zero : f ≠ 0)
    (hecke : ∀ n : ℕ, 0 < n → (fun z : ℍ => (√n : ℂ)⁻¹ * ∑ ad ∈ n.divisorsAntidiagonal, χ ad.1 *
      ∑ b ∈ Finset.range ad.2, f (ofComplex ((ad.1 * z + b) / ad.2))) = a n • f) :
    ∀ n, 0 < n → IsAlgebraic ℚ (a n)

end

section

open NumberField IsDedekindDomain MeasureTheory Polynomial
open Matrix.GeneralLinearGroup (upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped AdeleRing ComplexConjugate

open Classical in
statement maass_implies_artin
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
              (r σ).1.charpoly = (X - C (α v)) * (X - C (β v)))

end

end MathlibCopies
