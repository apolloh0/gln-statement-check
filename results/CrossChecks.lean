import Anchors
import CyclotomicInertia
import DedekindZeta
import DirichletL

/-!
# Cross-checks between the files and with another release

## The third hypothesis of the Fontaine–Mazur anchor

`third_hypothesis_needed`: `Anchors.potentially_unramified_fontaine_mazur` without the hypothesis on
inertia above `ℓ` is false; the cyclotomic character is a counterexample. No `sorry` is involved.
`third_hypothesis_fails`: for the cyclotomic character that hypothesis, as the anchor states it, is
false.

## The completed product of an odd Dirichlet character

`completed_eq_completedLFunction`: the challenge's completed Euler product is Mathlib's
`DirichletCharacter.completedLFunction` of the inverse character.

## Comparison with the `ExtendedRiemannHypothesis` statement of the December release

`ExtendedRiemannHypothesis.Statement` is copied word for word from
`statements/ExtendedRiemannHypothesis.lean` of github.com/AndrewVSutherland/alpoge-anon-claude,
commit `d4095ece07ab` (number 20, project 14). It differs from `dedekindZeta_riemann_hypothesis` in
one place: it speaks of all zeros with `0 < re s`, ours of those with `0 < re s < 1`.

* `erh_implies_ours`: the release's statement implies ours.
* `ours_implies_erh`: ours implies the release's, given that the continuation has no zero on the
  line `re s = 1` (a classical theorem that Mathlib does not have for `dedekindZeta`). For
  `1 < re s` the Euler product is enough.
* `extended_riemann_hypothesis`: the release's statement follows from the same clause of
  `Challenge.lean` as ours, without that extra input.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ExtendedRiemannHypothesis

def Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

end ExtendedRiemannHypothesis

namespace CrossChecks

/-- The statement of `dedekindZeta_riemann_hypothesis`. -/
def Ours : Prop := type_of% @dedekindZeta_riemann_hypothesis

theorem erh_implies_ours : ExtendedRiemannHypothesis.Statement → Ours := by
  intro h K _ _
  obtain ⟨Z, dZ, hZ, zeros⟩ := h K
  exact ⟨Z, dZ, hZ, fun s pos _ zero => zeros s pos zero⟩

theorem ours_implies_erh
    (line_one : ∀ (F : Type) [Field F] [NumberField F] (Z : ℂ → ℂ), Differentiable ℂ Z →
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) →
      ∀ s : ℂ, s.re = 1 → Z s ≠ 0) :
    Ours → ExtendedRiemannHypothesis.Statement := by
  intro h F _ _
  obtain ⟨Z, dZ, hZ, zeros⟩ := h F
  refine ⟨Z, dZ, hZ, fun s pos zero => ?_⟩
  rcases lt_trichotomy s.re 1 with lt | eq | gt
  · exact zeros s pos lt zero
  · exact absurd zero (line_one F Z dZ hZ s eq)
  · rw [hZ s gt] at zero
    have : s - 1 ≠ 0 := fun h0 => by
      rw [sub_eq_zero.1 h0, Complex.one_re] at gt
      exact lt_irrefl _ gt
    exact absurd zero (mul_ne_zero this (DZ.dedekindZeta_ne_zero gt))

theorem extended_riemann_hypothesis : ExtendedRiemannHypothesis.Statement := by
  intro F _ _
  obtain ⟨a, ε, rec, h⟩ := Results.words.2.1.2.2.1
  obtain ⟨E₁, dE₁, hE₁, zeros⟩ :=
    DZ.core (F := F) (Results.base_change_induction_strong_artin.1 a ε rec h F).2 Results.words.2.2.1
  obtain ⟨Z, dZ, hZ⟩ := DZ.exists_of_completed F dE₁ hE₁
  exact ⟨Z, dZ, hZ, DZ.riemann_of_completed F dE₁ hE₁ zeros Z dZ hZ⟩

open NumberField in
/-- The Fontaine–Mazur anchor becomes false when its third hypothesis is dropped. -/
theorem third_hypothesis_needed :
    ¬ ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
      (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous ρ →
      {𝔭 : Ideal (𝓞 K) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)),
        𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
          ∃ σ ∈ 𝔓.inertia Gal(AlgebraicClosure K/K), ρ σ ≠ 1}.Finite → (Set.range ρ).Finite :=
  fun h =>
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Cyclo.infinite_range_ρ 2 (h ℚ 2 1 (Cyclo.ρ 2) (Cyclo.continuous_ρ 2) (Cyclo.finitely_ramified 2))

/-- The first two hypotheses of the anchor hold for the cyclotomic character, in the anchor's own
form: only the third is left to be supplied, and `Cyclo.not_finite_inertia_above` refutes it. -/
example (ℓ : ℕ) [Fact ℓ.Prime] :=
  Anchors.potentially_unramified_fontaine_mazur ℚ ℓ 1 (Cyclo.ρ ℓ) (Cyclo.continuous_ρ ℓ)
    (Cyclo.finitely_ramified ℓ)

open Lean Elab Term Meta in
/-- `next_hypothesis% t` is the type of the next argument of `t`, read from the type of `t`. The term
`t` itself does not occur in the result, so a statement that uses this does not depend on how `t`
is proved. -/
elab "next_hypothesis% " t:term:max : term => do
  let t ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let .forallE _ hypothesis _ _ ← whnfCore (← inferType (← instantiateMVars t))
    | throwError "{t} takes no further argument"
  return hypothesis

/-- The anchor's third hypothesis fails for the cyclotomic character. The hypothesis is taken from
the anchor, applied to its first two hypotheses, and is not written out again; it agrees with the one
in `Cyclo.not_finite_inertia_above` up to unfolding instances. -/
theorem third_hypothesis_fails (ℓ : ℕ) [Fact ℓ.Prime] :
    ¬ next_hypothesis% (Anchors.potentially_unramified_fontaine_mazur ℚ ℓ 1 (Cyclo.ρ ℓ)
      (Cyclo.continuous_ρ ℓ) (Cyclo.finitely_ramified ℓ)) := by
  with_reducible_and_instances exact Cyclo.not_finite_inertia_above ℓ

/-- For odd `χ` mod `ℓ ^ k` the challenge's completed Euler product is Mathlib's completed
`L`-function of `χ⁻¹`. -/
theorem completed_eq_completedLFunction {ℓ k : ℕ} [Fact ℓ.Prime]
    {χ : DirichletCharacter ℂ (ℓ ^ k)} (hχ : χ (-1) = -1)
    (X : CompletedLFunctionResults.Aux ℚ) (ψ : AutomorphicRepresentation.Fam ℚ 1)
    (hψ : ψ.Gal (DL.galChar χ)) {s x : ℂ} (hs : 1 < s.re)
    (hx : CompletedLFunctionResults.HasCompletedEulerProduct X ψ s x) :
    x = DirichletCharacter.completedLFunction χ⁻¹ s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; linarith
  have hodd : χ⁻¹.Odd := DL.odd_inv hχ
  have hne : Complex.Gammaℝ (s + 1) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; linarith)
  rw [DL.completed_eq hχ X ψ hψ hs hx,
    DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ s (Or.inl hs0),
    hodd.gammaFactor_def, mul_div_cancel₀ _ hne]

end CrossChecks

#print axioms CrossChecks.erh_implies_ours
#print axioms CrossChecks.ours_implies_erh
#print axioms CrossChecks.extended_riemann_hypothesis
#print axioms CrossChecks.third_hypothesis_needed
#print axioms CrossChecks.third_hypothesis_fails
#print axioms CrossChecks.completed_eq_completedLFunction
