import DedekindZeta
import CyclotomicInertia

/-!
# The Riemann hypothesis for odd Dirichlet characters mod `ℓ ^ k`, from `Model.StrongArtin`

The clause `MainClauses.ArithmeticGeometry.Model.StrongArtin` of `Challenge.lean`, applied to the
one-dimensional representation `DL.galChar χ : σ ↦ χ (cyc σ)` of `Gal(ℚ̄/ℚ)` attached to a Dirichlet
character `χ` mod `N = ℓ ^ k` (`cyc` is Mathlib's `modularCyclotomicCharacter`, so an arithmetic
Frobenius at `p ∤ N` goes to `χ p`), tests the local factors of the challenge at a ramified
character.  For a family `ψ` with `ψ.Gal (galChar χ)`:

* `DL.fin_gal`, `DL.fin_rho`, `DL.W_autToPow`, `DL.rho_unramified`: an element `w` of the local
  Weil group of degree `d` at `p ∤ N` has `ρ w = χ (p ^ d)` (no inversion between `w` and the Galois
  element it induces).
* `DL.finite_factor_unramified` (a): the factor at `p ∤ N` is `1 - χ⁻¹(p) p ^ (-s)`; the inverse
  character appears because `Aux.frob` fixes an element of degree `-1` (a geometric Frobenius).
* `DL.finite_factor_ramified` (b): the factor at the prime over `ℓ` is `1` for `χ ≠ 1`.
* `DL.infinite_factor_odd` (c): the factor at infinity is `(Gammaℝ (s + 1))⁻¹` for odd `χ`
  (`DL.infinite_factor_even`: `(Gammaℝ s)⁻¹` for even `χ`).
* `DL.invariants_eq_bot`, `DL.pol_edge` (d): no invariants for `χ ≠ 1`, polynomial factor `1`.
* `DL.completed_eq`, `DL.core`, `DL.riemann_of_strongArtin` (e): the completed Euler product is
  `Gammaℝ (s + 1) * L(χ⁻¹, s)`, and `StrongArtin` over `ℚ` gives the Riemann hypothesis for
  `L(χ, s)`, `χ` odd mod `ℓ ^ k`; no `Results.*` theorem is used.
* `dirichlet_riemann_hypothesis`, `chi4_riemann_hypothesis` (f): the same from `Results.*`.
* `DL.convention` (C2): for the character `χ` mod 5 with `χ 2 = I`, the factor at 2 is
  `1 + I * 2 ^ (-s) = 1 - χ⁻¹(2) 2 ^ (-s)`, which is not `1 - χ(2) 2 ^ (-s)`.

Explicit hypotheses: `StrongArtin ε rec ℚ` and `CompletedLDataExist` in (e), nothing else.  The
local input of (b), `DL.LocalTransitive` (the Galois group of `ℚ_ℓ` is transitive on the primitive
`ℓ ^ n`-th roots of unity by automorphisms fixing the roots of unity of order prime to `ℓ`), is
`Cyclo.local_transitive` of `CyclotomicInertia`.  This file contains no
`sorry`; `sorryAx` enters only through constants of `Challenge.lean`
(`LocalCorrespondence.instNumberFieldF`, in the type of the local fields of the challenge, and
`RamanujanSelberg.blk_mul`, in `StrongArtin`) and, in (f), through `Results.*`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Global instances of the challenge that compete with Mathlib's. The last two are `sorry`
instances on `AlgebraicClosure ℚ`. -/
attribute [-instance] GeneralLinearForms.RamanujanBridge.ofRing
attribute [-instance] GeneralLinearForms.RamanujanBridge.Ops.toAdd
  GeneralLinearForms.RamanujanBridge.Ops.toMul GeneralLinearForms.RamanujanBridge.Ops.toNeg
  GeneralLinearForms.RamanujanBridge.Ops.toOne GeneralLinearForms.RamanujanBridge.Ops.toZero
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.ofGroup
attribute [-instance] TotallyRealModularity.FontaineLaffaille.h.instNeZeroNat_functoriality
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
  ShtukaTheory.instIsAlgClosureRatQbar

/- Private instances of the challenge on `v.adicCompletion K`. -/
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  for (c, _) in (Lean.Meta.instanceExtension.getState env).instanceNames.toList do
    let some i := env.getModuleIdxFor? c | continue
    if Lean.isPrivateName c && (env.header.moduleNames[i.toNat]!).getRoot == `Challenge then
      Lean.Attribute.erase c `instance

noncomputable section

namespace DL

open NumberField IsDedekindDomain

/-! ## The cyclotomic character and the Galois character of a Dirichlet character -/

section cyc

theorem autToPow_eq_of_pow {R S : Type*} [CommRing S] [IsDomain S] [CommRing R] [Algebra R S]
    {μ : S} {n : ℕ} [NeZero n] (hμ : IsPrimitiveRoot μ n) (f : S ≃ₐ[R] S) (m : ℕ)
    (h : f μ = μ ^ m) : ((hμ.autToPow R f : (ZMod n)ˣ) : ZMod n) = m := by
  have h1 := hμ.autToPow_spec R f
  rw [h, ← pow_mod_orderOf μ m, ← hμ.eq_orderOf] at h1
  have h2 := hμ.pow_inj (ZMod.val_lt _) (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))) h1
  rw [← ZMod.natCast_zmod_val (hμ.autToPow R f : ZMod n), h2, ZMod.natCast_mod]

variable (N : ℕ) [NeZero N]

theorem card_roots : Nat.card (rootsOfUnity N (AlgebraicClosure ℚ)) = N :=
  HasEnoughRootsOfUnity.natCard_rootsOfUnity _ _

/-- The mod `N` cyclotomic character of `Gal(ℚ̄/ℚ)`: `σ ζ = ζ ^ cyc N σ` for `ζ ^ N = 1`. -/
def cyc : Gal(AlgebraicClosure ℚ/ℚ) →* (ZMod N)ˣ :=
  (modularCyclotomicCharacter (AlgebraicClosure ℚ) (card_roots N)).comp
    { toFun := fun g ↦ (g : AlgebraicClosure ℚ ≃+* AlgebraicClosure ℚ)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

variable {N}

theorem cyc_eq_autToPow {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ N)
    (g : Gal(AlgebraicClosure ℚ/ℚ)) : cyc N g = hζ.autToPow ℚ g :=
  (hζ.autToPow_eq_modularCyclotomicCharacter N ℚ g).symm

theorem cyc_spec {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ N)
    (g : Gal(AlgebraicClosure ℚ/ℚ)) : g ζ = ζ ^ ((cyc N g : (ZMod N)ˣ) : ZMod N).val := by
  rw [cyc_eq_autToPow hζ]
  exact (hζ.autToPow_spec ℚ g).symm

theorem cyc_eq_of_pow {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ N)
    (g : Gal(AlgebraicClosure ℚ/ℚ)) (m : ℕ) (h : g ζ = ζ ^ m) :
    ((cyc N g : (ZMod N)ˣ) : ZMod N) = m := by
  rw [cyc_eq_autToPow hζ, autToPow_eq_of_pow hζ g m h]

variable (N) in
theorem exists_primitiveRoot : ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ N :=
  HasEnoughRootsOfUnity.exists_primitiveRoot _ _

/-- The cyclotomic character is surjective (irreducibility of cyclotomic polynomials over `ℚ`). -/
theorem cyc_surjective : Function.Surjective (cyc N) := by
  intro a
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot N
  have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hcop : (a : ZMod N).val.Coprime N := ZMod.val_coe_unit_coprime a
  have hζa : IsPrimitiveRoot (ζ ^ (a : ZMod N).val) N := hζ.pow_of_coprime _ hcop
  have hroot : Polynomial.aeval (ζ ^ (a : ZMod N).val) (minpoly ℚ ζ) = 0 := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ hpos, Polynomial.aeval_def,
      ← Polynomial.eval_map, Polynomial.map_cyclotomic, ← Polynomial.IsRoot.def,
      Polynomial.isRoot_cyclotomic_iff]
    exact hζa
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic ζ) hroot
  refine ⟨σ, Units.ext ?_⟩
  rw [cyc_eq_of_pow hζ σ _ hσ, ZMod.natCast_zmod_val]

/-- The Galois character of a Dirichlet character `χ` mod `N`: `σ ↦ χ (cyc N σ)`, so that an
arithmetic Frobenius at `p ∤ N` goes to `χ p`. -/
def galChar (χ : DirichletCharacter ℂ N) : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 1) ℂ :=
  (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp (χ.toUnitHom.comp (cyc N))

theorem galChar_val (χ : DirichletCharacter ℂ N) (g : Gal(AlgebraicClosure ℚ/ℚ)) :
    (galChar χ g).val = χ ((cyc N g : (ZMod N)ˣ) : ZMod N) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  simp [galChar, Matrix.GeneralLinearGroup.scalar, Matrix.one_apply, Matrix.diagonal_apply]

theorem galChar_val_of_pow (χ : DirichletCharacter ℂ N) {ζ : AlgebraicClosure ℚ}
    (hζ : IsPrimitiveRoot ζ N) (g : Gal(AlgebraicClosure ℚ/ℚ)) (m : ℕ) (h : g ζ = ζ ^ m) :
    (galChar χ g).val = χ (m : ZMod N) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  rw [galChar_val, cyc_eq_of_pow hζ g m h]

theorem continuous_galChar (χ : DirichletCharacter ℂ N) : Continuous (galChar χ) := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot N
  refine continuous_of_continuousAt_one _ ?_
  have hopen : IsOpen ((IntermediateField.adjoin ℚ {ζ}).fixingSubgroup :
      Set Gal(AlgebraicClosure ℚ/ℚ)) :=
    haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
    IntermediateField.fixingSubgroup_isOpen _
  have hmem : (IntermediateField.adjoin ℚ {ζ}).fixingSubgroup.carrier ∈
      nhds (1 : Gal(AlgebraicClosure ℚ/ℚ)) := hopen.mem_nhds (Subgroup.one_mem _)
  rw [ContinuousAt, map_one]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hmem] with g hg
  have hgζ : g ζ = ζ ^ 1 := by
    rw [pow_one]
    exact hg ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  refine Units.ext ?_
  rw [galChar_val_of_pow χ hζ g 1 hgζ]
  simp

/-- For `χ ≠ 1` the Galois character has no invariants. -/
theorem invariants_eq_bot {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    MainClauses.ArithmeticGeometry.Artin.invariants ((Units.coeHom _).comp (galChar χ)) = ⊥ := by
  obtain ⟨a, ha⟩ : ∃ a : (ZMod N)ˣ, χ a ≠ 1 := by
    by_contra h
    push Not at h
    exact hχ (MulChar.ext fun a ↦ by rw [h a, MulChar.one_apply_coe])
  obtain ⟨g, rfl⟩ := cyc_surjective a
  rw [eq_bot_iff]
  refine (iInf_le _ g).trans fun z hz ↦ ?_
  rw [LinearMap.mem_ker, MonoidHom.comp_apply, Units.coeHom_apply, galChar_val] at hz
  have : (χ ((cyc N g : (ZMod N)ˣ) : ZMod N) - 1) • z = 0 := by
    simpa [Matrix.sub_mulVec, sub_smul] using hz
  rw [Submodule.mem_bot]
  exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ha)

end cyc

/-! ## The primes of `𝓞 ℚ` and the Euler product of a Dirichlet `L`-function (Mathlib only) -/

section primes

open Rat.HeightOneSpectrum

theorem asIdeal_eq_span (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal = Ideal.span {((natGenerator v : ℕ) : 𝓞 ℚ)} := by
  calc v.asIdeal
      = Ideal.comap (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))
          (Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) v.asIdeal) :=
        (Ideal.comap_map_of_bijective _ (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).bijective).symm
    _ = Ideal.comap (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))
          (Ideal.span {(natGenerator v : ℤ)}) := by rw [span_natGenerator]
    _ = Ideal.span {((natGenerator v : ℕ) : 𝓞 ℚ)} := by
        ext x
        rw [Ideal.mem_comap, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
          ← map_dvd_iff (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), map_natCast]

theorem natCast_mem_iff (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) :
    (n : 𝓞 ℚ) ∈ v.asIdeal ↔ natGenerator v ∣ n := by
  rw [asIdeal_eq_span, Ideal.mem_span_singleton]
  constructor
  · intro h
    have := map_dvd (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) h
    rw [map_natCast, map_natCast] at this
    exact Int.natCast_dvd_natCast.1 this
  · intro h
    exact_mod_cast Nat.cast_dvd_cast (α := 𝓞 ℚ) h

theorem absNorm_eq (v : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal = natGenerator v := by
  conv_lhs => rw [asIdeal_eq_span]
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 ℚ)), Algebra.norm_algebraMap,
    RingOfIntegers.rank, Module.finrank_self, pow_one]
  rfl

theorem absNorm_prime (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime :=
  absNorm_eq v ▸ prime_natGenerator v

/-- The prime over `p` has norm `p`. -/
theorem absNorm_eq_of_mem (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ} (hp : p.Prime)
    (h : (p : 𝓞 ℚ) ∈ v.asIdeal) : Ideal.absNorm v.asIdeal = p := by
  rw [absNorm_eq]
  exact ((Nat.prime_dvd_prime_iff_eq (prime_natGenerator v) hp).1 ((natCast_mem_iff v p).1 h))

theorem natCast_mem_iff_absNorm (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ} (hp : p.Prime) :
    (p : 𝓞 ℚ) ∈ v.asIdeal ↔ Ideal.absNorm v.asIdeal = p :=
  ⟨absNorm_eq_of_mem v hp, fun h ↦ (natCast_mem_iff v p).2 (by rw [← absNorm_eq, h])⟩

theorem exists_place {p : ℕ} (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), (p : 𝓞 ℚ) ∈ v.asIdeal := by
  refine ⟨(primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩, (natCast_mem_iff _ p).2 ?_⟩
  have h : natGenerator ((primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩) = p :=
    congrArg Subtype.val ((primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩)
  rw [h]

/-- The Euler product of a Dirichlet `L`-function, over the primes of `𝓞 ℚ`. -/
theorem eulerProduct {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      (1 - χ (Ideal.absNorm v.asIdeal : ZMod N) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)
      (DirichletCharacter.LFunction χ s) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have h := (primesEquiv (R := 𝓞 ℚ)).hasProd_iff.2
    (DirichletCharacter.LSeries_eulerProduct_hasProd χ hs)
  refine h.congr_fun fun v ↦ ?_
  simp only [Function.comp_apply, absNorm_eq]
  rfl

end primes

/-! ## The finite places -/

section fin

open AutomorphicRepresentation (Rep Fam)
open LocalCorrespondence (lf)
open CompletedLFunctionResults (Aux InverseLocalLFactor₂)

theorem pow_mod_of_primitive {M : Type*} [CommMonoid M] {ζ : M} {n : ℕ} (hζ : IsPrimitiveRoot ζ n)
    (a : ℕ) : ζ ^ (a % n) = ζ ^ a := by
  rw [hζ.eq_orderOf, pow_mod_orderOf]

/-- The first half of `Fam.Gal`, for a general number field: every element `w` of the local Weil
group is matched with a Galois element `g` that it induces through an embedding `ι`, and
`ρ w` is conjugate to `r g` (no inversion). -/
theorem fin_gal {F : Type} [Field F] [NumberField F] {n : ℕ}
    (r : Gal(AlgebraicClosure F/F) →* GL (Fin n) ℂ) (ψ : Fam F n) (hψ : ψ.Gal r)
    (v : HeightOneSpectrum (𝓞 F)) :
    (ψ.fin v).N = 0 ∧ ∃ (ι : AlgebraicClosure F →+* (lf v).Kb) (X : GL (Fin n) ℂ),
      ∀ w : (lf v).W, ∃ g : Gal(AlgebraicClosure F/F), (∀ z, ι (g z) = w.1.1 (ι z)) ∧
        (ψ.fin v).ρ w * X.val = X.val * (r g).val := by
  let ι : AlgebraicClosure F →ₐ[F] (lf v).Kb := IsAlgClosed.lift
  have hι : ∀ a : F, ι.toRingHom (algebraMap F _ a) =
      algebraMap (lf v).K (lf v).Kb (algebraMap F (lf v).K a) := fun a ↦ by
    rw [← IsScalarTower.algebraMap_apply]; exact ι.commutes a
  obtain ⟨hN, X, hX⟩ := hψ.1 v ι.toRingHom hι
  refine ⟨hN, ι.toRingHom, X, fun w ↦ ?_⟩
  let _ : Algebra (AlgebraicClosure F) (lf v).Kb := ι.toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) (lf v).Kb :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (ι.commutes a).symm
  let g : Gal(AlgebraicClosure F/F) := (w.1.1.restrictScalars F).restrictNormal (AlgebraicClosure F)
  have hg : ∀ z, ι (g z) = w.1.1 (ι z) := fun z ↦
    AlgEquiv.restrictNormal_commutes (w.1.1.restrictScalars F) (AlgebraicClosure F) z
  exact ⟨g, hg, hX w g hg⟩

theorem exists_embedding {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    ∃ ι : AlgebraicClosure F →+* (lf v).Kb, Function.Injective ι :=
  ⟨(IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] (lf v).Kb).toRingHom, RingHom.injective _⟩

variable {N : ℕ} [NeZero N]

variable (N) in
theorem exists_primitiveRoot_local (v : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ ζ : (lf v).Kb, IsPrimitiveRoot ζ N := by
  obtain ⟨ι, hι⟩ := exists_embedding v
  obtain ⟨ζ₀, hζ₀⟩ := exists_primitiveRoot N
  exact ⟨ι ζ₀, hζ₀.map_of_injective hι⟩

/-- **The Weil–Deligne parameter at a finite place.** If `ψ.Gal (galChar χ)` and `w` in the Weil
group raises one primitive `N`-th root of unity to the power `m`, then `ρ w = χ m`: the element
`w` is matched with a Galois element inducing it, without inversion. -/
theorem fin_rho (χ : DirichletCharacter ℂ N) (ψ : Fam ℚ 1) (hψ : ψ.Gal (galChar χ))
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    (ψ.fin v).N = 0 ∧ ∀ (w : (lf v).W) (ζ : (lf v).Kb) (m : ℕ), IsPrimitiveRoot ζ N →
      w.1.1 ζ = ζ ^ m → (ψ.fin v).ρ w = χ (m : ZMod N) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  obtain ⟨hN, ι, X, hX⟩ := fin_gal (galChar χ) ψ hψ v
  refine ⟨hN, fun w ζ m hζ hm ↦ ?_⟩
  obtain ⟨g, hg, h⟩ := hX w
  obtain ⟨ζ₀, hζ₀⟩ := exists_primitiveRoot N
  have hζ' : IsPrimitiveRoot (ι ζ₀) N := hζ₀.map_of_injective ι.injective
  obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hζ'.pow_eq_one
  have hgζ : g ζ₀ = ζ₀ ^ m := by
    apply ι.injective
    rw [hg, map_pow, ← hj, map_pow, hm, ← pow_mul, ← pow_mul, mul_comm]
  rw [galChar_val_of_pow χ hζ₀ g m hgζ] at h
  have h' : (ψ.fin v).ρ w * X.val = (χ (m : ZMod N) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) * X.val := by
    rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
  exact (Units.mul_left_inj X).1 h'

/-- **The Weil group at an unramified place.** An element of degree `d` acts on the `N`-th roots of
unity, `N` prime to `q`, by `ζ ↦ ζ ^ (q ^ d)`. -/
theorem W_autToPow (v : HeightOneSpectrum (𝓞 ℚ)) (hq : ((lf v).q).Coprime N) {ζ : (lf v).Kb}
    (hζ : IsPrimitiveRoot ζ N) (w : (lf v).W) :
    hζ.autToPow (lf v).K w.1.1 = ZMod.unitOfCoprime _ hq ^ LocalCorrespondence.LF.deg w := by
  let f₁ : ((lf v).Kb ≃ₐ[(lf v).K] (lf v).Kb) × Multiplicative ℤ →* (ZMod N)ˣ :=
    (hζ.autToPow (lf v).K).comp (MonoidHom.fst _ _)
  let f₂ : ((lf v).Kb ≃ₐ[(lf v).K] (lf v).Kb) × Multiplicative ℤ →* (ZMod N)ˣ :=
    (zpowersHom (ZMod N)ˣ (ZMod.unitOfCoprime _ hq)).comp (MonoidHom.snd _ _)
  have key : Set.EqOn f₁ f₂ ((lf v).W : Set _) := by
    unfold LocalCorrespondence.LF.W
    refine MonoidHom.eqOn_closure ?_
    rintro ⟨σ, d⟩ ⟨hd, hσ⟩
    have hd' : d = Multiplicative.ofAdd 1 := hd
    have e1 : ζ ^ (lf v).q ^ N.totient = ζ := by
      have h : (lf v).q ^ N.totient % N = 1 % N := Nat.ModEq.pow_totient hq
      rw [← pow_mod_of_primitive hζ, h, pow_mod_of_primitive hζ, pow_one]
    have e2 : σ ζ = ζ ^ (lf v).q :=
      hσ ζ N.totient (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))) e1
    show hζ.autToPow (lf v).K σ = zpowersHom (ZMod N)ˣ (ZMod.unitOfCoprime _ hq) d
    rw [hd']
    refine Units.ext ?_
    rw [autToPow_eq_of_pow hζ σ _ e2]
    simp
  exact key w.2

theorem W_apply (v : HeightOneSpectrum (𝓞 ℚ)) (hq : ((lf v).q).Coprime N) {ζ : (lf v).Kb}
    (hζ : IsPrimitiveRoot ζ N) (w : (lf v).W) :
    w.1.1 ζ = ζ ^ ((ZMod.unitOfCoprime _ hq ^ LocalCorrespondence.LF.deg w : (ZMod N)ˣ) :
      ZMod N).val := by
  rw [← W_autToPow v hq hζ w]
  exact (hζ.autToPow_spec _ _).symm

/-- At a place not dividing `N`, an element of the Weil group of degree `d` goes to `χ (q ^ d)`. -/
theorem rho_unramified (χ : DirichletCharacter ℂ N) (ψ : Fam ℚ 1) (hψ : ψ.Gal (galChar χ))
    (v : HeightOneSpectrum (𝓞 ℚ)) (hq : ((lf v).q).Coprime N) (w : (lf v).W) :
    (ψ.fin v).ρ w = χ ((ZMod.unitOfCoprime _ hq ^ LocalCorrespondence.LF.deg w : (ZMod N)ˣ) :
      ZMod N) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_local N v
  have := (fin_rho χ ψ hψ v).2 w ζ _ hζ (W_apply v hq hζ w)
  rwa [ZMod.natCast_zmod_val] at this

theorem detOn_top (c : ℂ) : LocalCorrespondence.detOn
    (1 - c • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ⊤ = 1 - c := by
  have hmem : ∀ a ∈ (⊤ : Submodule ℂ (Fin 1 → ℂ)),
      (1 - c • (1 : Matrix (Fin 1) (Fin 1) ℂ)).mulVecLin a ∈
        (⊤ : Submodule ℂ (Fin 1 → ℂ)) := fun _ _ ↦ Submodule.mem_top
  rw [LocalCorrespondence.detOn, dite_eq_left hmem]
  have : (1 - c • (1 : Matrix (Fin 1) (Fin 1) ℂ)).mulVecLin.restrict hmem =
      (1 - c) • LinearMap.id := by
    ext a i
    simp [sub_mul]
  rw [this, LinearMap.det_smul, LinearMap.det_id, finrank_top, Module.finrank_fin_fun, pow_one,
    mul_one]

theorem detOn_bot (A : Matrix (Fin 1) (Fin 1) ℂ) : LocalCorrespondence.detOn A ⊥ = 1 := by
  have hmem : ∀ a ∈ (⊥ : Submodule ℂ (Fin 1 → ℂ)), A.mulVecLin a ∈
      (⊥ : Submodule ℂ (Fin 1 → ℂ)) := fun a ha ↦ by
    rw [Submodule.mem_bot] at ha ⊢
    rw [ha, map_zero]
  rw [LocalCorrespondence.detOn, dite_eq_left hmem]
  exact LinearMap.det_eq_one_of_finrank_eq_zero (finrank_bot ℂ (Fin 1 → ℂ)) _

/-- **(a) The factor at a prime `p ∤ N`** is `1 - χ⁻¹(p) p ^ (-s)`: the inverse character, because
the challenge evaluates at an element of degree `-1` (a geometric Frobenius). -/
theorem finite_factor_unramified (χ : DirichletCharacter ℂ N) (X : Aux ℚ) (ψ : Fam ℚ 1)
    (hψ : ψ.Gal (galChar χ)) (v : HeightOneSpectrum (𝓞 ℚ))
    (hq : (Ideal.absNorm v.asIdeal).Coprime N) (s : ℂ) :
    InverseLocalLFactor₂ X ψ (.inl v) s =
      1 - χ⁻¹ (Ideal.absNorm v.asIdeal : ZMod N) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) := by
  have hq' : ((lf v).q).Coprime N := hq
  have hN := (fin_rho χ ψ hψ v).1
  have hρ := rho_unramified χ ψ hψ v hq'
  have htop : (ψ.fin v).inertiaInvariantsKerMonodromy = ⊤ := by
    rw [LocalCorrespondence.WD.inertiaInvariantsKerMonodromy, LocalCorrespondence.WD.inv, hN]
    simp only [inf_eq_top_iff, iInf_eq_top]
    refine ⟨fun w hw ↦ ?_, by simp⟩
    rw [hρ w, hw]
    simp
  have hΦ : (ψ.fin v).ρ (X.Φ v) = χ⁻¹ (Ideal.absNorm v.asIdeal : ZMod N) •
      (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hρ (X.Φ v), X.frob v, MulChar.inv_apply_eq_inv', zpow_neg_one]
    congr 1
    refine eq_inv_of_mul_eq_one_left ?_
    have h1 : (Ideal.absNorm v.asIdeal : ZMod N) = (ZMod.unitOfCoprime _ hq' : ZMod N) :=
      (ZMod.coe_unitOfCoprime _ hq').symm
    rw [h1, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  show LocalCorrespondence.detOn (1 - ((lf v).q : ℂ) ^ (-s) • (ψ.fin v).ρ (X.Φ v))
    (ψ.fin v).inertiaInvariantsKerMonodromy = _
  rw [htop, hΦ, smul_smul, detOn_top, mul_comm]
  rfl

/-- **The local input**: the Galois group of the algebraic closure of `ℚ_ℓ` is transitive on the
primitive `ℓ ^ n`-th roots of unity, by automorphisms that fix the roots of unity of order prime
to `ℓ`. -/
def LocalTransitive : Prop :=
  ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (ℓ : ℕ) [Fact ℓ.Prime],
    (ℓ : 𝓞 ℚ) ∈ v.asIdeal → ∀ (n : ℕ) (ζ t : AlgebraicClosure (v.adicCompletion ℚ)),
    IsPrimitiveRoot ζ (ℓ ^ n) → IsPrimitiveRoot t (ℓ ^ n) →
    ∃ σ : AlgebraicClosure (v.adicCompletion ℚ) ≃ₐ[v.adicCompletion ℚ]
        AlgebraicClosure (v.adicCompletion ℚ),
      σ ζ = t ∧ ∀ (ξ : AlgebraicClosure (v.adicCompletion ℚ)) (m : ℕ), 0 < m → ξ ^ ℓ ^ m = ξ → σ ξ = ξ

/-- The local input holds: it is `Cyclo.local_transitive`. -/
theorem localTransitive : LocalTransitive :=
  fun v ℓ _ hv n ζ t hζ ht ↦ Cyclo.local_transitive v ℓ hv n ζ t hζ ht

/-- If the Weil group has an element of nonzero degree, it contains `(σ, 0)` for every `σ` fixing
the roots of unity of order prime to `q`. -/
theorem mem_W_of_fix (v : HeightOneSpectrum (𝓞 ℚ))
    (hΦ : ∃ Φ : (lf v).W, LocalCorrespondence.LF.deg Φ ≠ 0)
    (σ : (lf v).Kb ≃ₐ[(lf v).K] (lf v).Kb)
    (hσ : ∀ (ξ : (lf v).Kb) (m : ℕ), 0 < m → ξ ^ (lf v).q ^ m = ξ → σ ξ = ξ) :
    ((σ, 1) : ((lf v).Kb ≃ₐ[(lf v).K] (lf v).Kb) × Multiplicative ℤ) ∈ (lf v).W := by
  obtain ⟨⟨Φ, hΦmem⟩, hΦ⟩ := hΦ
  obtain ⟨⟨τ, d⟩, hd, hτ⟩ : {w : ((lf v).Kb ≃ₐ[(lf v).K] (lf v).Kb) × Multiplicative ℤ |
      w.2 = .ofAdd 1 ∧ ∀ (ζ : (lf v).Kb) (m : ℕ), 0 < m → ζ ^ (lf v).q ^ m = ζ →
        w.1 ζ = ζ ^ (lf v).q}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hW : (lf v).W = ⊥ := by
      unfold LocalCorrespondence.LF.W
      rw [h, Subgroup.closure_empty]
    rw [hW, Subgroup.mem_bot] at hΦmem
    apply hΦ
    subst hΦmem
    rfl
  have hd' : d = Multiplicative.ofAdd 1 := hd
  subst hd'
  have h1 : ((τ, Multiplicative.ofAdd 1) :
      ((lf v).Kb ≃ₐ[(lf v).K] (lf v).Kb) × Multiplicative ℤ) ∈ (lf v).W :=
    Subgroup.subset_closure ⟨rfl, hτ⟩
  have h2 : ((σ * τ, Multiplicative.ofAdd 1) :
      ((lf v).Kb ≃ₐ[(lf v).K] (lf v).Kb) × Multiplicative ℤ) ∈ (lf v).W := by
    refine Subgroup.subset_closure ⟨rfl, fun ξ m hm hξ ↦ ?_⟩
    show σ (τ ξ) = ξ ^ (lf v).q
    rw [hτ ξ m hm hξ, map_pow, hσ ξ m hm hξ]
  have h3 := (lf v).W.mul_mem h2 ((lf v).W.inv_mem h1)
  convert h3 using 1
  ext : 1
  · simp
  · simp

variable {ℓ k : ℕ} [Fact ℓ.Prime]

theorem exists_unit_ne_one {N : ℕ} {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∃ a : (ZMod N)ˣ, χ a ≠ 1 := by
  by_contra h
  push Not at h
  exact hχ (MulChar.ext fun a ↦ by rw [h a, MulChar.one_apply_coe])

/-- **The inertia invariants at the ramified prime vanish** for `χ ≠ 1` mod `ℓ ^ k`. -/
theorem inv_eq_bot {χ : DirichletCharacter ℂ (ℓ ^ k)} (hχ : χ ≠ 1)
    (ψ : Fam ℚ 1) (hψ : ψ.Gal (galChar χ)) (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (ℓ : 𝓞 ℚ) ∈ v.asIdeal) (hΦ : ∃ Φ : (lf v).W, LocalCorrespondence.LF.deg Φ ≠ 0) :
    (ψ.fin v).inv = ⊥ := by
  obtain ⟨a, ha⟩ := exists_unit_ne_one hχ
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_local (ℓ ^ k) v
  have hq : (lf v).q = ℓ := absNorm_eq_of_mem v Fact.out hv
  obtain ⟨σ, hσζ, hσ⟩ := localTransitive v ℓ hv k ζ (ζ ^ (a : ZMod (ℓ ^ k)).val) hζ
    (hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime a))
  have hmem := mem_W_of_fix v hΦ σ (by rw [hq]; exact hσ)
  obtain ⟨w, hw⟩ : ∃ w : (lf v).W, w.1 = (σ, 1) := ⟨⟨_, hmem⟩, rfl⟩
  have hw1 : w.1.1 = σ := by rw [hw]
  have hdeg : LocalCorrespondence.LF.deg w = 0 := by
    rw [LocalCorrespondence.LF.deg, hw]
    rfl
  have hρ := (fin_rho χ ψ hψ v).2 w ζ _ hζ (by rw [hw1]; exact hσζ)
  rw [ZMod.natCast_zmod_val] at hρ
  rw [eq_bot_iff, LocalCorrespondence.WD.inv]
  refine (iInf₂_le w hdeg).trans fun z hz ↦ ?_
  rw [LinearMap.mem_ker, hρ] at hz
  have : (χ (a : ZMod (ℓ ^ k)) - 1) • z = 0 := by
    simpa [Matrix.sub_mulVec, sub_smul] using hz
  rw [Submodule.mem_bot]
  exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ha)

/-- **(b) The factor at the ramified prime** is `1` for `χ ≠ 1` mod `ℓ ^ k`. -/
theorem finite_factor_ramified {χ : DirichletCharacter ℂ (ℓ ^ k)}
    (hχ : χ ≠ 1) (X : Aux ℚ) (ψ : Fam ℚ 1) (hψ : ψ.Gal (galChar χ))
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : (ℓ : 𝓞 ℚ) ∈ v.asIdeal) (s : ℂ) :
    InverseLocalLFactor₂ X ψ (.inl v) s = 1 := by
  have hinv := inv_eq_bot hχ ψ hψ v hv ⟨X.Φ v, by rw [X.frob v]; decide⟩
  show LocalCorrespondence.detOn _ (ψ.fin v).inertiaInvariantsKerMonodromy = 1
  rw [LocalCorrespondence.WD.inertiaInvariantsKerMonodromy, hinv, bot_inf_eq, detOn_bot]

/-- The factor at every prime, for `χ ≠ 1` mod `ℓ ^ k`: at the prime over `ℓ` both sides are `1`. -/
theorem finite_factor {χ : DirichletCharacter ℂ (ℓ ^ k)}
    (hχ : χ ≠ 1) (X : Aux ℚ) (ψ : Fam ℚ 1) (hψ : ψ.Gal (galChar χ))
    (v : HeightOneSpectrum (𝓞 ℚ)) (s : ℂ) :
    InverseLocalLFactor₂ X ψ (.inl v) s =
      1 - χ⁻¹ (Ideal.absNorm v.asIdeal : ZMod (ℓ ^ k)) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) := by
  have hℓ : ℓ.Prime := Fact.out
  by_cases hv : (ℓ : 𝓞 ℚ) ∈ v.asIdeal
  · have hk : k ≠ 0 := by
      rintro rfl
      obtain ⟨a, ha⟩ := exists_unit_ne_one hχ
      apply ha
      have h1 : a = 1 := @Subsingleton.elim (ZMod 1)ˣ _ a 1
      rw [h1, Units.val_one, map_one]
    rw [finite_factor_ramified hχ X ψ hψ v hv, absNorm_eq_of_mem v hℓ hv,
      MulChar.map_nonunit, zero_mul, sub_zero]
    rw [ZMod.isUnit_iff_coprime]
    exact fun h ↦ hℓ.ne_one ((Nat.coprime_self ℓ).1
      ((Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hk) _ _).1 h))
  · refine finite_factor_unramified χ X ψ hψ v ?_ s
    refine Nat.Coprime.pow_right _ ?_
    rw [Nat.coprime_primes (absNorm_prime v) hℓ]
    exact fun h ↦ hv ((natCast_mem_iff_absNorm v hℓ).2 h)

end fin

/-! ## The archimedean place -/

section arch

open ArchimedeanLanglandsParameter
open AutomorphicRepresentation (Rep Fam)
open CompletedLFunctionResults (Aux InverseLocalLFactor₂ wt sg overIrr ArchLocalLFactorInv)
open scoped Quaternion ComplexConjugate Matrix

section general

variable {F : Type} [Field F]

theorem wt_of {τ : F →+* ℂ} (a : Representation ℂ (W τ) (Fin 1 → ℂ))
    (ha : ∀ (x : W τ) (z : ℂ), x.1.val = z → a x = 1) (l : ℤ) (u : ℂ) :
    wt a l u = if l = 0 ∧ u = 0 then ⊤ else ⊥ := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [eq_top_iff, wt]
    refine le_iInf fun x ↦ le_iInf fun z ↦ le_iInf fun hz ↦ ?_
    rw [ha x z hz]
    simp [complexQuasiCharacter, DZ.eigenspace_one_one]
  · by_contra hne
    apply h
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine DZ.quasiCharacter_eq_one fun z hz ↦ ?_
    obtain ⟨x, hx⟩ := DZ.exists_mem_W τ z hz
    simp only [wt, Submodule.mem_iInf] at hv
    have h1 := Module.End.mem_eigenspace_iff.1 (hv x z hx)
    rw [ha x z hx, Module.End.one_apply] at h1
    exact smul_left_injective ℂ hv0 (by simpa using h1.symm)

theorem sg_of {τ : F →+* ℂ} (a : Representation ℂ (W τ) (Fin 1 → ℂ)) (c₀ : ℂ)
    (ha : ∀ x : W τ, x.1.val = DZ.qj → a x = c₀ • 1)
    (hτ : ∀ y, conj (τ y) = τ y) (c : ℂ) : sg a c = if c = c₀ then ⊤ else ⊥ := by
  split_ifs with h
  · subst h
    rw [eq_top_iff, sg]
    refine le_iInf fun x ↦ le_iInf fun hx ↦ ?_
    rw [ha x hx]
    intro v _
    rw [Module.End.mem_eigenspace_iff]
    simp
  · obtain ⟨x, hx⟩ := DZ.exists_qj_mem_W hτ
    rw [eq_bot_iff]
    refine (iInf₂_le x hx).trans ?_
    rw [ha x hx, le_bot_iff]
    ext v
    rw [Module.End.mem_eigenspace_iff, Submodule.mem_bot]
    refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
    by_contra hv0
    exact h (smul_left_injective ℂ hv0 (by simpa using hv.symm))

open scoped Classical in
theorem overIrr_of {τ : F →+* ℂ} (a : Representation ℂ (W τ) (Fin 1 → ℂ))
    (ha : ∀ (x : W τ) (z : ℂ), x.1.val = z → a x = 1) (e₀ : Fin 2)
    (hj : ∀ x : W τ, x.1.val = DZ.qj → a x = ((-1 : ℂ) ^ e₀.val) • 1)
    (real : Prop) (hτ : real → ∀ y, conj (τ y) = τ y) (f : ℕ → ℂ → ℂ) (g h : ℤ → ℂ → ℂ) :
    overIrr a real f g h = if real then f e₀ 0 else h 0 0 := by
  classical
  rw [overIrr]
  split_ifs with hr
  · have h1 : ∀ p : Fin 2 × ℂ, p ≠ (e₀, 0) →
        f p.1 p.2 ^ Module.finrank ℂ ↥(wt a 0 p.2 ⊓ sg a ((-1) ^ p.1.val)) = 1 := by
      rintro ⟨e, u⟩ hp
      rw [wt_of a ha, sg_of a _ hj (hτ hr)]
      by_cases hu : u = 0
      · subst hu
        have he : (-1 : ℂ) ^ e.val ≠ (-1) ^ e₀.val := by
          have hne : e ≠ e₀ := fun h ↦ hp (by rw [h])
          fin_cases e <;> fin_cases e₀ <;> first | exact absurd rfl hne | norm_num
        rw [ite_eq_right he, inf_bot_eq, finrank_bot, pow_zero]
      · rw [ite_eq_right (fun h ↦ hu h.2), bot_inf_eq, finrank_bot, pow_zero]
    have h2 : ∀ p : ℤ × ℂ, ∏ᶠ (_ : 0 < p.1), g p.1 p.2 ^ Module.finrank ℂ ↥(wt a p.1 p.2) = 1 := by
      intro p
      rw [finprod_eq_if]
      split_ifs with hp
      · rw [wt_of a ha, ite_eq_right (fun h ↦ hp.ne' h.1), finrank_bot, pow_zero]
      · rfl
    rw [finprod_eq_single _ _ h1, finprod_eq_one_of_forall_eq_one h2, mul_one,
      wt_of a ha, sg_of a _ hj (hτ hr)]
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, inf_idem, finrank_top, Module.finrank_fin_fun, pow_one]
  · have h1 : ∀ p : ℤ × ℂ, p ≠ (0, 0) → h p.1 p.2 ^ Module.finrank ℂ ↥(wt a p.1 p.2) = 1 := by
      rintro ⟨l, u⟩ hp
      rw [wt_of a ha, ite_eq_right (fun h ↦ hp (Prod.ext h.1 h.2)), finrank_bot, pow_zero]
    rw [finprod_eq_single _ _ h1, wt_of a ha, ite_eq_left ⟨rfl, rfl⟩,
      finrank_top, Module.finrank_fin_fun, pow_one]

end general

variable {N : ℕ} [NeZero N]

/-- Complex conjugation acts on `N`-th roots of unity in `ℂ` by `w ↦ w ^ (N - 1)`. -/
theorem conj_eq_pow {w : ℂ} (hw : w ^ N = 1) : conj w = w ^ (N - 1) := by
  have h1 : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hw (NeZero.ne N)
  rw [← Complex.inv_eq_conj h1]
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [pow_sub_one_mul (NeZero.ne N), hw]

/-- The archimedean parameter of a family attached to `galChar χ`: trivial on `ℂˣ`, and `χ (-1)`
on the quaternion `j`. -/
theorem inf_eq (χ : DirichletCharacter ℂ N) (ψ : Fam ℚ 1) (hψ : ψ.Gal (galChar χ)) (τ : ℚ →+* ℂ)
    (x : W τ) : ((∃ z : ℂ, x.1.val = z) → ψ.inf τ x = 1) ∧
      (x.1.val = DZ.qj → ψ.inf τ x = χ (-1) • 1) := by
  obtain ⟨θ, rfl⟩ : ∃ θ : AlgebraicClosure ℚ →+* ℂ, θ.comp (algebraMap ℚ _) = τ := by
    let _ := τ.toAlgebra
    exact ⟨(IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).toRingHom,
      RingHom.ext fun a ↦ (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).commutes a⟩
  obtain ⟨X, hX⟩ := hψ.2 θ
  have key : ∀ (g : Gal(AlgebraicClosure ℚ/ℚ)) (c : ℂ),
      (galChar χ g).val = c • (1 : Matrix (Fin 1) (Fin 1) ℂ) →
      (∀ y, ((θ (g y) : ℂ) : ℍ) * x.1.val = x.1.val * ((θ y : ℂ) : ℍ)) → ψ.inf _ x = c • 1 := by
    intro g c hc hg
    refine LinearMap.ext fun u ↦ ?_
    have h := hX x g hg ((X⁻¹ : GL (Fin 1) ℂ).val *ᵥ u)
    rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at h
    exact h
  constructor
  · rintro ⟨z, hz⟩
    have := key 1 1 (by simp) (fun y ↦ by
      rw [hz, ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul, mul_comm]; rfl)
    simpa using this
  · intro hx
    rcases DZ.W_cases _ x with ⟨z, hz⟩ | ⟨hreal, hconj⟩
    · exfalso
      rw [hx] at hz
      simpa using congrArg (fun a : ℍ ↦ a.imJ) hz
    · let _ : Algebra ℚ ℂ := (θ.comp (algebraMap ℚ _)).toAlgebra
      let _ : Algebra (AlgebraicClosure ℚ) ℂ := θ.toAlgebra
      have : IsScalarTower ℚ (AlgebraicClosure ℚ) ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      let c : ℂ ≃ₐ[ℚ] ℂ := { (starRingAut : ℂ ≃+* ℂ) with commutes' := hreal }
      have h : ∀ y, θ (c.restrictNormal (AlgebraicClosure ℚ) y) = conj (θ y) := fun y ↦
        AlgEquiv.restrictNormal_commutes c (AlgebraicClosure ℚ) y
      obtain ⟨ζ, hζ⟩ := exists_primitiveRoot N
      have hgζ : c.restrictNormal (AlgebraicClosure ℚ) ζ = ζ ^ (N - 1) := by
        apply θ.injective
        rw [h, map_pow]
        exact conj_eq_pow (by rw [← map_pow, hζ.pow_eq_one, map_one])
      refine key _ _ ?_ (fun y ↦ by rw [hconj, h])
      rw [galChar_val_of_pow χ hζ _ _ hgζ]
      congr 2
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)), ZMod.natCast_self, Nat.cast_one,
        zero_sub]

/-- **The factor at infinity**: if `χ (-1) = (-1) ^ e₀` then it is `(Gammaℝ (s + e₀))⁻¹`. -/
theorem infinite_factor' (χ : DirichletCharacter ℂ N) (e₀ : Fin 2)
    (hχ : χ (-1) = (-1) ^ e₀.val) (X : Aux ℚ)
    (ψ : Fam ℚ 1) (hψ : ψ.Gal (galChar χ)) (w : InfinitePlace ℚ) (s : ℂ) :
    InverseLocalLFactor₂ X ψ (.inr w) s = (Complex.Gammaℝ (s + e₀.val))⁻¹ := by
  show ArchLocalLFactorInv (ψ.inf (X.t w)) w.IsReal s = _
  have hw : w.IsReal := by
    rw [Subsingleton.elim w Rat.infinitePlace]
    exact Rat.isReal_infinitePlace
  have hreal : ∀ y, conj (X.t w y) = X.t w y := fun y ↦ by
    rw [eq_ratCast (X.t w) y, map_ratCast]
  rw [ArchLocalLFactorInv, overIrr_of _ (fun x z hz ↦ (inf_eq χ ψ hψ _ x).1 ⟨z, hz⟩) e₀
    (fun x hx ↦ by rw [(inf_eq χ ψ hψ _ x).2 hx, hχ]) _ (fun _ ↦ hreal), ite_eq_left hw]
  simp

/-- **The factor at infinity for odd `χ`** is `(Gammaℝ (s + 1))⁻¹`. -/
theorem infinite_factor_odd (χ : DirichletCharacter ℂ N) (hχ : χ (-1) = -1) (X : Aux ℚ)
    (ψ : Fam ℚ 1) (hψ : ψ.Gal (galChar χ)) (w : InfinitePlace ℚ) (s : ℂ) :
    InverseLocalLFactor₂ X ψ (.inr w) s = (Complex.Gammaℝ (s + 1))⁻¹ := by
  rw [infinite_factor' χ 1 (by simpa using hχ) X ψ hψ w s]
  simp

/-- The factor at infinity for even `χ` is `(Gammaℝ s)⁻¹`. -/
theorem infinite_factor_even (χ : DirichletCharacter ℂ N) (hχ : χ (-1) = 1) (X : Aux ℚ)
    (ψ : Fam ℚ 1) (hψ : ψ.Gal (galChar χ)) (w : InfinitePlace ℚ) (s : ℂ) :
    InverseLocalLFactor₂ X ψ (.inr w) s = (Complex.Gammaℝ s)⁻¹ := by
  rw [infinite_factor' χ 0 (by simpa using hχ) X ψ hψ w s]
  simp

end arch

/-! ## The completed Euler product and the Riemann hypothesis for odd `χ` mod `ℓ ^ k` -/

section global

open MainClauses.ArithmeticGeometry.Model
open AutomorphicRepresentation (Rep Fam)
open CompletedLFunctionResults (Aux InverseLocalLFactor₂ HasCompletedEulerProduct
  CompletedLDataExist)

theorem odd_ne_one {N : ℕ} {χ : DirichletCharacter ℂ N} (hχ : χ (-1) = -1) : χ ≠ 1 := by
  rintro rfl
  rw [MulChar.one_apply isUnit_one.neg] at hχ
  norm_num at hχ

theorem odd_inv {N : ℕ} {χ : DirichletCharacter ℂ N} (hχ : χ (-1) = -1) : χ⁻¹ (-1) = -1 := by
  rw [MulChar.inv_apply_eq_inv', hχ]
  norm_num

/-- **(d)** For `χ ≠ 1` the polynomial factor of the clause is `1`. -/
theorem pol_edge (s : ℂ) : CompletedLFunctionResults.pol
    (CompletedLFunctionResults.edge (Multiset.replicate 0 0)) s = 1 := by
  simp [CompletedLFunctionResults.pol, CompletedLFunctionResults.edge]

theorem finrank_invariants {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    Module.finrank ℂ (MainClauses.ArithmeticGeometry.Artin.invariants
      ((Units.coeHom _).comp (galChar χ))) = 0 := by
  rw [invariants_eq_bot hχ, finrank_bot]

variable {ℓ k : ℕ} [Fact ℓ.Prime]

/-- **(e)** The completed Euler product of a family attached to `galChar χ`, `χ` odd mod `ℓ ^ k`,
is `Gammaℝ (s + 1) * L(χ⁻¹, s)`. -/
theorem completed_eq {χ : DirichletCharacter ℂ (ℓ ^ k)} (hχ : χ (-1) = -1)
    (X : Aux ℚ) (ψ : Fam ℚ 1) (hψ : ψ.Gal (galChar χ)) {s x : ℂ} (hs : 1 < s.re)
    (hx : HasCompletedEulerProduct X ψ s x) :
    x = Complex.Gammaℝ (s + 1) * DirichletCharacter.LFunction χ⁻¹ s := by
  have h1 : HasProd ((fun v ↦ (InverseLocalLFactor₂ X ψ v s)⁻¹) ∘ Sum.inl)
      (DirichletCharacter.LFunction χ⁻¹ s) := by
    refine (eulerProduct χ⁻¹ hs).congr_fun fun v ↦ ?_
    simp only [Function.comp_apply, finite_factor (odd_ne_one hχ) X ψ hψ]
  have h2 : HasProd ((fun v ↦ (InverseLocalLFactor₂ X ψ v s)⁻¹) ∘ Sum.inr)
      (Complex.Gammaℝ (s + 1)) := by
    have := hasProd_unique ((fun v ↦ (InverseLocalLFactor₂ X ψ v s)⁻¹) ∘ Sum.inr)
    rwa [Function.comp_apply, infinite_factor_odd χ hχ X ψ hψ, inv_inv] at this
  rw [mul_comm]
  exact hx.unique (h1.sum h2)

/-- **The content of the clause for `galChar χ`**, `χ` odd mod `ℓ ^ k`: an entire function equal to
`Gammaℝ (s + 1) * L(χ⁻¹, s)` for `1 < re s`, all of whose zeros lie on `re s = 1 / 2`. -/
theorem core {ε : LocalCorrespondence.EpsilonFactorFunction}
    {rec : LocalCorrespondence.Rec} (SA : StrongArtin ε rec ℚ) (LD : CompletedLDataExist)
    {χ : DirichletCharacter ℂ (ℓ ^ k)} (hχ : χ (-1) = -1) :
    ∃ E₁ : ℂ → ℂ, Differentiable ℂ E₁ ∧
      (∀ s : ℂ, 1 < s.re →
        E₁ s = Complex.Gammaℝ (s + 1) * DirichletCharacter.LFunction χ⁻¹ s) ∧
      ∀ s : ℂ, E₁ s = 0 → s.re = 1 / 2 := by
  obtain ⟨⟨ψ, hψ⟩, H⟩ := (SA 1).1 (galChar χ) (continuous_galChar χ)
  have R := (H ψ hψ).2.2.2 one_pos
  rw [finrank_invariants (odd_ne_one hχ)] at R
  obtain ⟨X, -⟩ := (LD ℚ).1 1
  obtain ⟨ψ', hψ'⟩ := (LD ℚ).2.1 1 ψ
  obtain ⟨E₁, E₁', dE₁, -, -, -, hE₁, -⟩ := R.1 X ψ' hψ'
  refine ⟨E₁, dE₁, fun s hs ↦ ?_, ?_⟩
  · obtain ⟨x, x', hx, -, hE, -⟩ := hE₁ s hs
    rw [hE, pol_edge, one_mul, completed_eq hχ X ψ hψ hs hx]
  · refine (R.2.2 X E₁ dE₁ fun s hs ↦ ?_).2
    obtain ⟨x, x', hx, -, hE, -⟩ := hE₁ s hs
    exact ⟨x, hx, hE⟩

/-- **(e)** `Model.StrongArtin` over `ℚ` implies the Riemann hypothesis for `L(χ, s)`, `χ` odd mod
`ℓ ^ k`. No `Results.*` theorem is used. -/
theorem riemann_of_strongArtin
    {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}
    (SA : StrongArtin ε rec ℚ) (LD : CompletedLDataExist)
    (χ : DirichletCharacter ℂ (ℓ ^ k)) (hχ : χ (-1) = -1) (s : ℂ) (pos : 0 < s.re)
    (zero : DirichletCharacter.LFunction χ s = 0) : s.re = 1 / 2 := by
  obtain ⟨E₁, dE₁, hE₁, zeros⟩ := core SA LD (odd_inv hχ)
  rw [inv_inv] at hE₁
  have key : (fun s ↦ E₁ s * (Complex.Gammaℝ (s + 1))⁻¹) = DirichletCharacter.LFunction χ := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := 2)
      (fun z _ ↦ (dE₁.mul (Complex.differentiable_Gammaℝ_inv.comp
        (differentiable_id.add_const 1))).analyticAt z)
      (fun z _ ↦ (DirichletCharacter.differentiable_LFunction (odd_ne_one hχ)).analyticAt z) ?_
    have : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with z hz
    have hne : Complex.Gammaℝ (z + 1) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; linarith)
    rw [hE₁ z hz]
    field_simp
  have h := congrFun key s
  simp only [zero] at h
  have hne : (Complex.Gammaℝ (s + 1))⁻¹ ≠ 0 := inv_ne_zero
    (Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; linarith))
  exact zeros s ((mul_eq_zero.1 h).resolve_right hne)

end global

/-! ## The convention: a character of order 4 mod 5 -/

section convention

open AutomorphicRepresentation (Rep Fam)
open CompletedLFunctionResults (Aux InverseLocalLFactor₂)

/-- Real part of `chi5`. -/
def X5 : ZMod 5 → ℤ := ![0, 1, 0, 0, -1]

/-- Imaginary part of `chi5`. -/
def Y5 : ZMod 5 → ℤ := ![0, 0, 1, -1, 0]

/-- The Dirichlet character mod 5 with `2 ↦ I`. -/
def chi5 : DirichletCharacter ℂ 5 where
  toFun a := X5 a + Y5 a * Complex.I
  map_one' := by
    have h1 : X5 1 = 1 := by decide
    have h2 : Y5 1 = 0 := by decide
    simp [h1, h2]
  map_mul' a b := by
    have hx : ∀ a b : ZMod 5, X5 (a * b) = X5 a * X5 b - Y5 a * Y5 b := by decide
    have hy : ∀ a b : ZMod 5, Y5 (a * b) = X5 a * Y5 b + Y5 a * X5 b := by decide
    rw [hx, hy]
    push_cast
    linear_combination (-(Y5 a * Y5 b : ℂ)) * Complex.I_sq
  map_nonunit' a ha := by
    have h : ∀ a : ZMod 5, ¬ IsUnit a → X5 a = 0 ∧ Y5 a = 0 := by decide
    simp [(h a ha).1, (h a ha).2]

theorem chi5_apply (a : ZMod 5) : chi5 a = X5 a + Y5 a * Complex.I := rfl

theorem chi5_two : chi5 2 = Complex.I := by
  have h1 : X5 2 = 0 := by decide
  have h2 : Y5 2 = 1 := by decide
  simp [chi5_apply, h1, h2]

theorem chi5_neg_one : chi5 (-1) = -1 := by
  have h1 : X5 (-1) = -1 := by decide
  have h2 : Y5 (-1) = 0 := by decide
  simp [chi5_apply, h1, h2]

theorem orderOf_chi5 : orderOf chi5 = 4 := by
  have h4 : chi5 ^ 4 = 1 := by
    ext a
    have ha : (a : ZMod 5) ^ 4 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_one, Units.val_inj]
      revert a
      decide
    rw [MulChar.pow_apply_coe, ← map_pow, ha, map_one, MulChar.one_apply_coe]
  have h2 : chi5 ^ 2 ≠ 1 := by
    intro h
    have := congrArg (fun χ : DirichletCharacter ℂ 5 ↦ χ 2) h
    have h2u : IsUnit (2 : ZMod 5) := by decide
    simp only [MulChar.pow_apply' _ two_ne_zero, chi5_two, Complex.I_sq, MulChar.one_apply h2u]
      at this
    norm_num at this
  exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2) (by simpa using h4)

/-- **C2. The Frobenius convention.** For the character `χ` of order 4 mod 5 with `χ 2 = I`, the
factor at the prime over 2 of a family attached to `galChar χ` is `1 + I * 2 ^ (-s)`, that is
`1 - χ⁻¹(2) 2 ^ (-s)`, and it is not `1 - χ(2) 2 ^ (-s)`. -/
theorem convention : ∃ χ : DirichletCharacter ℂ 5, orderOf χ = 4 ∧ χ 2 = Complex.I ∧ χ (-1) = -1 ∧
    ∀ (X : Aux ℚ) (ψ : Fam ℚ 1), ψ.Gal (galChar χ) → ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (2 : 𝓞 ℚ) ∈ v.asIdeal →
      (∀ s : ℂ, InverseLocalLFactor₂ X ψ (.inl v) s = 1 + Complex.I * (2 : ℂ) ^ (-s)) ∧
      (∀ s : ℂ, InverseLocalLFactor₂ X ψ (.inl v) s = 1 - χ⁻¹ 2 * (2 : ℂ) ^ (-s)) ∧
      InverseLocalLFactor₂ X ψ (.inl v) ≠ fun s ↦ 1 - χ 2 * (2 : ℂ) ^ (-s) := by
  refine ⟨chi5, orderOf_chi5, chi5_two, chi5_neg_one, fun X ψ hψ v hv ↦ ?_⟩
  have hq : Ideal.absNorm v.asIdeal = 2 :=
    absNorm_eq_of_mem v Nat.prime_two (by exact_mod_cast hv)
  have hinv : chi5⁻¹ 2 = -Complex.I := by
    rw [MulChar.inv_apply_eq_inv', chi5_two, Complex.inv_I]
  have key : ∀ s : ℂ, InverseLocalLFactor₂ X ψ (.inl v) s = 1 - chi5⁻¹ 2 * (2 : ℂ) ^ (-s) := by
    intro s
    rw [finite_factor_unramified chi5 X ψ hψ v (by rw [hq]; decide) s, hq]
    norm_num
  refine ⟨fun s ↦ ?_, key, fun h ↦ ?_⟩
  · rw [key, hinv]
    ring
  · have h0 := congrFun h 0
    rw [key, hinv, chi5_two] at h0
    simp only [neg_zero, Complex.cpow_zero, mul_one] at h0
    have := congrArg Complex.im h0
    norm_num at this

open MainClauses.ArithmeticGeometry.Model in
open CompletedLFunctionResults (CompletedLDataExist) in
/-- `convention` is not vacuous under `StrongArtin` and `CompletedLDataExist`. -/
theorem convention_nonvacuous {ε : LocalCorrespondence.EpsilonFactorFunction}
    {rec : LocalCorrespondence.Rec} (SA : StrongArtin ε rec ℚ) (LD : CompletedLDataExist) :
    ∃ (χ : DirichletCharacter ℂ 5) (X : Aux ℚ) (ψ : Fam ℚ 1) (v : HeightOneSpectrum (𝓞 ℚ)),
      χ 2 = Complex.I ∧ ψ.Gal (galChar χ) ∧ (2 : 𝓞 ℚ) ∈ v.asIdeal ∧
      ∀ s : ℂ, InverseLocalLFactor₂ X ψ (.inl v) s = 1 + Complex.I * (2 : ℂ) ^ (-s) := by
  obtain ⟨χ, -, h2, -, H⟩ := convention
  obtain ⟨⟨ψ, hψ⟩, -⟩ := (SA 1).1 (galChar χ) (continuous_galChar χ)
  obtain ⟨X, -⟩ := (LD ℚ).1 1
  obtain ⟨v, hv⟩ := exists_place Nat.prime_two
  have hv' : (2 : 𝓞 ℚ) ∈ v.asIdeal := by exact_mod_cast hv
  exact ⟨χ, X, ψ, v, h2, hψ, hv', (H X ψ hψ v hv').1⟩

end convention

end DL

/-! ## The theorems -/

/-- The Riemann hypothesis for the Dirichlet `L`-function of an odd character mod `ℓ ^ k`, from
`Results.*`. -/
theorem dirichlet_riemann_hypothesis (ℓ k : ℕ) [Fact ℓ.Prime]
    (χ : DirichletCharacter ℂ (ℓ ^ k)) (odd : χ (-1) = -1) (s : ℂ) (pos : 0 < s.re)
    (zero : DirichletCharacter.LFunction χ s = 0) : s.re = 1 / 2 := by
  obtain ⟨a, ε, rec, h⟩ := Results.words.2.1.2.2.1
  exact DL.riemann_of_strongArtin (Results.base_change_induction_strong_artin.1 a ε rec h ℚ).2
    Results.words.2.2.1 χ odd s pos zero

/-- The special case of the quadratic character mod 4. -/
theorem chi4_riemann_hypothesis (s : ℂ) (pos : 0 < s.re)
    (zero : DirichletCharacter.LFunction
      (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) s = 0) : s.re = 1 / 2 :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dirichlet_riemann_hypothesis 2 2 (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))
    (by
      show ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℂ) = -1
      have : ZMod.χ₄ (-1 : ZMod 4) = -1 := by decide
      rw [this]; norm_num) s pos zero

#print axioms DL.cyc_surjective
#print axioms DL.continuous_galChar
#print axioms DL.eulerProduct
#print axioms DL.fin_rho
#print axioms DL.rho_unramified
#print axioms DL.finite_factor_unramified
#print axioms DL.localTransitive
#print axioms DL.finite_factor_ramified
#print axioms DL.infinite_factor_odd
#print axioms DL.infinite_factor_even
#print axioms DL.invariants_eq_bot
#print axioms DL.completed_eq
#print axioms DL.core
#print axioms DL.riemann_of_strongArtin
#print axioms DL.convention
#print axioms DL.convention_nonvacuous
#print axioms dirichlet_riemann_hypothesis
#print axioms chi4_riemann_hypothesis
