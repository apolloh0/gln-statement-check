import Mathlib

/-!
# The `ℓ`-adic cyclotomic character, a test for the Fontaine–Mazur anchor

`Anchors.potentially_unramified_fontaine_mazur` concludes that a representation has finite image
from three hypotheses: it is continuous, ramified at finitely many primes, and has finite inertia
image above `ℓ`. The cyclotomic character shows what each of them does. This file uses Mathlib only.

* `exists_continuous_infinite_image`: continuity alone does not force a finite image.

The other two hypotheses are treated in `CyclotomicInertia.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Cyclo
open Polynomial

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The absolute Galois group of `ℚ`. -/
abbrev G : Type := Gal(AlgebraicClosure ℚ/ℚ)

/-- The `ℓ`-adic cyclotomic character. -/
def χ : G →* ℤ_[ℓ]ˣ :=
  (cyclotomicCharacter (AlgebraicClosure ℚ) ℓ).comp (MulSemiringAction.toRingAut G (AlgebraicClosure ℚ))

theorem continuous_χ : Continuous (χ ℓ) := cyclotomicCharacter.continuous ℓ ℚ (AlgebraicClosure ℚ)

theorem χ_spec (σ : G) {n : ℕ} (t : AlgebraicClosure ℚ) (ht : t ^ ℓ ^ n = 1) :
    σ t = t ^ ((χ ℓ σ).val.toZModPow n).val :=
  cyclotomicCharacter.spec ℓ (MulSemiringAction.toRingAut G (AlgebraicClosure ℚ) σ) t ht

/-- `ℤ_[ℓ]ˣ` as scalar matrices. -/
def scalar : ℤ_[ℓ]ˣ →* GL (Fin 1) (PadicAlgCl ℓ) :=
  (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp
    (Units.map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)).toMonoidHom)

theorem continuous_algebraMap : Continuous (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) := by
  have h : Continuous (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) := by
    refine (AddMonoidHomClass.isometry_of_norm (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) fun x => ?_).continuous
    exact PadicAlgCl.norm_extends ℓ x
  exact h.comp continuous_subtype_val

theorem continuous_scalar : Continuous (scalar ℓ) := by
  have h : ∀ f : ℤ_[ℓ]ˣ → ℤ_[ℓ], Continuous f → Continuous fun u =>
      Matrix.scalar (Fin 1) (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (f u)) := fun f hf => by
    refine continuous_matrix fun i j => ?_
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Subsingleton.elim i j, ite_true]
    exact (continuous_algebraMap ℓ).comp hf
  exact Units.continuous_iff.2 ⟨h _ Units.continuous_val, h _ Units.continuous_coe_inv⟩

theorem algebraMap_injective : Function.Injective (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) := fun _ _ h =>
  Subtype.ext ((algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective h)

theorem scalar_injective : Function.Injective (scalar ℓ) := by
  intro u v h
  have h0 := congrArg (fun M : GL (Fin 1) (PadicAlgCl ℓ) => M.1 0 0) h
  refine Units.ext (algebraMap_injective ℓ ?_)
  simpa [scalar] using h0

/-- The cyclotomic character as a one-dimensional representation. -/
def ρ : G →* GL (Fin 1) (PadicAlgCl ℓ) := (scalar ℓ).comp (χ ℓ)

theorem continuous_ρ : Continuous (ρ ℓ) := (continuous_scalar ℓ).comp (continuous_χ ℓ)

/-- A set of automorphisms that moves a primitive `ℓ ^ n`-th root of unity to every other one, for
every `n`, has infinite image under the cyclotomic character. -/
theorem infinite_of_transitive (S : Set G)
    (h : ∀ (n : ℕ) (ζ t : AlgebraicClosure ℚ), IsPrimitiveRoot ζ (ℓ ^ n) →
      IsPrimitiveRoot t (ℓ ^ n) → ∃ σ ∈ S, σ ζ = t) : (ρ ℓ '' S).Infinite := by
  intro hfin
  have hχ : (χ ℓ '' S).Finite := by
    refine Set.Finite.of_finite_image (f := scalar ℓ) ?_ (scalar_injective ℓ).injOn
    rwa [Set.image_image]
  have hℓ := (Fact.out : ℓ.Prime)
  have key : ∀ n, (ℓ ^ n).totient ≤ hχ.toFinset.card := fun n => by
    have : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) (ℓ ^ n)
    rw [← hζ.card_primitiveRoots]
    classical
    refine (Finset.card_le_card (t := hχ.toFinset.image fun u => ζ ^ (u.val.toZModPow n).val)
      fun t ht => ?_).trans Finset.card_image_le
    obtain ⟨σ, hσ, rfl⟩ := h n ζ t hζ (isPrimitiveRoot_of_mem_primitiveRoots ht)
    exact Finset.mem_image.2 ⟨χ ℓ σ, by simpa using ⟨σ, hσ, rfl⟩, (χ_spec ℓ σ ζ hζ.pow_eq_one).symm⟩
  have h1 := key (hχ.toFinset.card + 2)
  rw [Nat.totient_prime_pow_succ hℓ] at h1
  have h2 : hχ.toFinset.card + 1 < ℓ ^ (hχ.toFinset.card + 1) := Nat.lt_pow_self hℓ.one_lt
  have h3 : 1 ≤ ℓ - 1 := Nat.le_sub_one_of_lt hℓ.one_lt
  nlinarith

theorem infinite_range_ρ : (Set.range (ρ ℓ)).Infinite := by
  rw [← Set.image_univ]
  refine infinite_of_transitive ℓ _ fun n ζ t hζ ht => ?_
  have hpos : 0 < ℓ ^ n := pow_pos (Fact.out : ℓ.Prime).pos _
  have hm : minpoly ℚ ζ = minpoly ℚ t := by
    rw [← cyclotomic_eq_minpoly_rat hζ hpos, ← cyclotomic_eq_minpoly_rat ht hpos]
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ℚ) (AlgebraicClosure ℚ)).1 hm.symm
  exact ⟨σ, trivial, hσ⟩

end Cyclo

/-- Continuity alone does not force a finite image. -/
theorem exists_continuous_infinite_image (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ ρ : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 1) (PadicAlgCl ℓ),
      Continuous ρ ∧ (Set.range ρ).Infinite :=
  ⟨Cyclo.ρ ℓ, Cyclo.continuous_ρ ℓ, Cyclo.infinite_range_ρ ℓ⟩
#print axioms exists_continuous_infinite_image
