import Cyclotomic

/-!
# Ramification of the `ℓ`-adic cyclotomic character

The cyclotomic character `Cyclo.ρ ℓ` tests the hypotheses of
`Anchors.potentially_unramified_fontaine_mazur`: it is continuous and ramified only at `ℓ`
(`Cyclo.finitely_ramified`), but the inertia group at every prime above `ℓ` has infinite image
(`Cyclo.infinite_inertia`, `Cyclo.exists_maximal_above`, `Cyclo.not_finite_inertia_above`).

The key input is `Cyclo.exists_mem_inertia_of_isPrimitiveRoot`: over a Dedekind domain `A` with
fraction field `K` of characteristic zero, the inertia group in `Gal(L/K)` of a prime `𝔓` of the
integral closure of `A` in a Galois extension `L`, with `ℓ ∈ 𝔓` and `ℓ ∉ (𝔓 ∩ A) ^ 2`, acts
transitively on the primitive `ℓ ^ n`-th roots of unity. It is applied to `ℤ ⊆ ℚ`
(`Cyclo.infinite_inertia`) and to the completion of `ℚ` at a place above `ℓ`
(`Cyclo.local_transitive`). This file uses Mathlib and `Cyclotomic` only.
-/

set_option autoImplicit false

open NumberField Polynomial Module
open scoped Pointwise

namespace Cyclo

/-- Lifting lemma: if `τ` acts trivially modulo `𝔓` on the invariants of a normal profinite
subgroup `H`, then some element of the coset `H τ` lies in the inertia group of `𝔓`. -/
theorem exists_mul_mem_inertia {B : Type*} {G : Type*} [CommRing B] [Group G]
    [MulSemiringAction G B] (H : Subgroup G) [hH : H.Normal]
    [TopologicalSpace H] [CompactSpace H] [TotallyDisconnectedSpace H] [IsTopologicalGroup H]
    [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul H B]
    (𝔓 : Ideal B) [𝔓.IsPrime] (τ : G)
    (hτ : ∀ c : B, (∀ h : H, h • c = c) → τ • c - c ∈ 𝔓) :
    ∃ h : H, (h : G) * τ ∈ 𝔓.inertia G := by
  let A' := FixedPoints.subring B H
  have hinv : Algebra.IsInvariant A' B H := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have hfix : ∀ (g : G) (c : B), (∀ h : H, h • c = c) → ∀ h : H, h • (g • c) = g • c := by
    intro g c hc h
    have hmem : g⁻¹ * h * g ∈ H := by simpa using hH.conj_mem h h.2 g⁻¹
    have h1 : (g⁻¹ * h * g) • c = c := hc ⟨_, hmem⟩
    calc h • (g • c) = g • ((g⁻¹ * h * g) • c) := by
          simp [mul_smul, Subgroup.smul_def]
      _ = g • c := by rw [h1]
  have hunder : (τ • 𝔓).under A' = 𝔓.under A' := by
    ext ⟨c, hc⟩
    change c ∈ τ • 𝔓 ↔ c ∈ 𝔓
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have h1 := hτ (τ⁻¹ • c) (hfix τ⁻¹ c hc)
    rw [smul_inv_smul] at h1
    constructor
    · intro h; simpa using 𝔓.add_mem h1 h
    · intro h; simpa using 𝔓.sub_mem h h1
  obtain ⟨h₁, hh₁⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A') (G := H)
    (τ • 𝔓) 𝔓 hunder
  have hstab : ((h₁ : G) * τ) • 𝔓 = 𝔓 := by rw [mul_smul]; exact hh₁.symm
  have hτ' : ∀ c, (∀ h : H, h • c = c) → ((h₁ : G) * τ) • c - c ∈ 𝔓 := by
    intro c hc
    have : ((h₁ : G) * τ) • c = τ • c := by rw [mul_smul]; exact hfix τ c hc h₁
    rw [this]; exact hτ c hc
  let e : (B ⧸ 𝔓) ≃+* (B ⧸ 𝔓) :=
    Ideal.quotientEquiv 𝔓 𝔓 (MulSemiringAction.toRingEquiv G B ((h₁ : G) * τ)) hstab.symm
  let σ : (B ⧸ 𝔓) ≃ₐ[A' ⧸ 𝔓.under A'] (B ⧸ 𝔓) := AlgEquiv.ofRingEquiv (f := e) (by
    intro x
    obtain ⟨⟨c, hc⟩, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk 𝔓 (((h₁ : G) * τ) • c) = Ideal.Quotient.mk 𝔓 c
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (hτ' c hc))
  obtain ⟨h₂, hh₂⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := H)
    (𝔓.under A') 𝔓 σ
  refine ⟨h₂.1⁻¹ * h₁, Ideal.mem_inertia.2 fun b => ?_⟩
  have h1 : (h₂.1 : G) • b - ((h₁ : G) * τ) • b ∈ 𝔓 := by
    have := congrArg (fun f => f (Ideal.Quotient.mk 𝔓 b)) hh₂
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 this
  have h2 : (h₂.1 : G) • 𝔓 = 𝔓 := h₂.2
  have h3 : (h₂.1 : G)⁻¹ • ((h₂.1 : G) • b - ((h₁ : G) * τ) • b) ∈ 𝔓 := by
    rw [← Ideal.mem_pointwise_smul_iff_inv_smul_mem, h2]; exact h1
  have h4 : (((h₂.1⁻¹ * h₁ : H) : G) * τ) • b - b =
      -((h₂.1 : G)⁻¹ • ((h₂.1 : G) • b - ((h₁ : G) * τ) • b)) := by
    simp [mul_smul, smul_sub]
  rw [h4]
  exact 𝔓.neg_mem h3


/-- In a domain, `1 - μ ∣ 1 - ν` for primitive roots `μ`, `ν` of the same order. -/
theorem one_sub_dvd_one_sub {R : Type*} [CommRing R] [IsDomain R] {N : ℕ} [NeZero N] {μ ν : R}
    (hμ : IsPrimitiveRoot μ N) (hν : IsPrimitiveRoot ν N) : 1 - μ ∣ 1 - ν := by
  obtain ⟨i, -, rfl⟩ := hμ.eq_pow_of_pow_eq_one hν.pow_eq_one
  simpa using sub_dvd_pow_sub_pow 1 μ i

/-- `ℓ` is the product of `1 - μ` over the primitive `ℓ ^ (n + 1)`-th roots of unity `μ`. -/
theorem natCast_eq_prod {R : Type*} [CommRing R] [IsDomain R] (ℓ n : ℕ) [Fact ℓ.Prime] {ζ : R}
    (hζ : IsPrimitiveRoot ζ (ℓ ^ (n + 1))) :
    (ℓ : R) = ∏ μ ∈ primitiveRoots (ℓ ^ (n + 1)) R, (1 - μ) := by
  rw [← eval_one_cyclotomic_prime_pow (R := R) n, cyclotomic_eq_prod_X_sub_primitiveRoots hζ,
    eval_prod]
  simp

/-- Total ramification of `ℓ`-power cyclotomic extensions at a prime where `ℓ` is a uniformiser. -/
theorem totally_ramified {A K E C : Type*} [CommRing A] [IsDedekindDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] [Field E] [Algebra K E] [Algebra A E] [IsScalarTower A K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    [CommRing C] [Algebra A C] [Algebra C E] [IsScalarTower A C E] [IsIntegralClosure C A E]
    (ℓ n : ℕ) [Fact ℓ.Prime] (ζ : E) (hζ : IsPrimitiveRoot ζ (ℓ ^ (n + 1)))
    (hfr : finrank K E ≤ (ℓ ^ (n + 1)).totient)
    (𝔭 : Ideal A) [𝔭.IsMaximal] (hℓ : (ℓ : A) ∈ 𝔭) (hℓ2 : (ℓ : A) ∉ 𝔭 ^ 2) :
    finrank K E = (ℓ ^ (n + 1)).totient ∧
    (∀ 𝔮 𝔮' : Ideal C, 𝔮.IsPrime → 𝔮'.IsPrime → 𝔮.LiesOver 𝔭 → 𝔮'.LiesOver 𝔭 → 𝔮 = 𝔮') ∧
    (∀ 𝔮 : Ideal C, 𝔮.IsPrime → 𝔮.LiesOver 𝔭 → ∀ c : C, ∃ a : A, c - algebraMap A C a ∈ 𝔮) := by
  have hℓp := (Fact.out : ℓ.Prime)
  have hN : NeZero (ℓ ^ (n + 1)) := ⟨pow_ne_zero _ hℓp.ne_zero⟩
  have hℓ0 : (ℓ : A) ≠ 0 := fun h => hℓ2 (h ▸ zero_mem _)
  have h𝔭0 : 𝔭 ≠ ⊥ := fun h => hℓ0 (by simpa [h] using hℓ)
  have : IsDomain C :=
    (IsIntegralClosure.equiv A C E (integralClosure A E)).toMulEquiv.isDomain (integralClosure A E)
  have : IsDedekindDomain C := IsIntegralClosure.isDedekindDomain A K E C
  have : IsFractionRing C E := IsIntegralClosure.isFractionRing_of_finite_extension A K E C
  have : Module.Finite A C := IsIntegralClosure.finite A K E C
  have hinj : Function.Injective (algebraMap C E) := IsIntegralClosure.algebraMap_injective C A E
  have : FaithfulSMul A C := by
    rw [faithfulSMul_iff_algebraMap_injective]
    refine Function.Injective.of_comp (f := algebraMap C E) ?_
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq A K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective A K)
  have : Module.IsTorsionFree A C := inferInstance
  have : Module.Flat A C := inferInstance
  have hfin : finrank A C = finrank K E := (IsFractionRing.finrank_eq A K C E).symm
  have hint : IsIntegral A ζ :=
    ⟨X ^ (ℓ ^ (n + 1)) - 1, monic_X_pow_sub_C 1 (NeZero.ne _), by simp [hζ.pow_eq_one]⟩
  obtain ⟨z, hz⟩ : ∃ z : C, algebraMap C E z = ζ := IsIntegralClosure.isIntegral_iff.1 hint
  have hzp : IsPrimitiveRoot z (ℓ ^ (n + 1)) :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap C E) (hz ▸ hζ) hinj
  set φ := (ℓ ^ (n + 1)).totient with hφdef
  have hφ : 0 < φ := Nat.totient_pos.2 (NeZero.pos _)
  have hdvd : (1 - z) ^ φ ∣ (ℓ : C) := by
    rw [natCast_eq_prod ℓ n hzp, hφdef, ← hzp.card_primitiveRoots, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun μ hμ =>
      one_sub_dvd_one_sub hzp (isPrimitiveRoot_of_mem_primitiveRoots hμ)
  have key : ∀ 𝔮 : Ideal C, 𝔮.IsPrime → 𝔮.LiesOver 𝔭 → φ ≤ 𝔮.ramificationIdx A := by
    intro 𝔮 h𝔮 hover
    have hmap0 : 𝔭.map (algebraMap A C) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot h𝔭0
    have h𝔮0 : 𝔮 ≠ ⊥ := ne_bot_of_le_ne_bot hmap0 (Ideal.map_le_of_le_comap (𝔮.over_def 𝔭).le)
    have hℓ𝔮 : (ℓ : C) ∈ 𝔮 := by
      have : algebraMap A C ℓ ∈ 𝔮 := by
        rw [← Ideal.mem_comap, ← Ideal.under_def, ← 𝔮.over_def 𝔭]; exact hℓ
      simpa using this
    have h1z : 1 - z ∈ 𝔮 := by
      rw [natCast_eq_prod ℓ n hzp] at hℓ𝔮
      obtain ⟨μ, hμ, hμ𝔮⟩ := (h𝔮.prod_mem_iff).1 hℓ𝔮
      exact 𝔮.mem_of_dvd (one_sub_dvd_one_sub (isPrimitiveRoot_of_mem_primitiveRoots hμ) hzp) hμ𝔮
    have hℓpow : (ℓ : C) ∈ 𝔮 ^ φ := by
      obtain ⟨c, hc⟩ := hdvd
      rw [hc]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow h1z φ)
    obtain ⟨𝔞, h𝔞⟩ : 𝔭 ∣ Ideal.span {(ℓ : A)} :=
      Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hℓ)
    have h𝔞𝔭 : ¬ 𝔞 ≤ 𝔭 := by
      intro hle
      apply hℓ2
      have : Ideal.span {(ℓ : A)} ≤ 𝔭 ^ 2 := by rw [h𝔞, pow_two]; exact Ideal.mul_mono_right hle
      exact this (Ideal.mem_span_singleton_self _)
    have h2 : 𝔮 ^ φ ∣ 𝔭.map (algebraMap A C) * 𝔞.map (algebraMap A C) := by
      rw [← Ideal.map_mul, ← h𝔞, Ideal.map_span, Set.image_singleton, map_natCast]
      exact Ideal.dvd_span_singleton.2 hℓpow
    have h3 : ¬ 𝔮 ∣ 𝔞.map (algebraMap A C) := by
      rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, ← Ideal.under_def, ← 𝔮.over_def 𝔭]
      exact h𝔞𝔭
    have h4 : 𝔮 ^ φ ∣ 𝔭.map (algebraMap A C) :=
      (Ideal.prime_of_isPrime h𝔮0 h𝔮).pow_dvd_of_dvd_mul_right φ h3 h2
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity 𝔭 𝔮 hmap0]
    exact (FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact h𝔮.ne_top)
      hmap0).le_multiplicity_of_pow_dvd h4
  have hsum := Ideal.sum_ramification_inertia_eq_finrank 𝔭 C
  have hterm : ∀ q : 𝔭.primesOver C,
      φ * q.1.inertiaDeg A ≤ q.1.ramificationIdx A * q.1.inertiaDeg A :=
    fun q => Nat.mul_le_mul_right _ (key q.1 q.2.1 q.2.2)
  have hfpos : ∀ q : 𝔭.primesOver C, 0 < q.1.inertiaDeg A := fun q => Ideal.inertiaDeg_pos q.1 A
  have hle1 : ∀ q : 𝔭.primesOver C, q.1.ramificationIdx A * q.1.inertiaDeg A ≤ finrank K E :=
    fun q => (Finset.single_le_sum (f := fun q : 𝔭.primesOver C =>
      q.1.ramificationIdx A * q.1.inertiaDeg A) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ q)).trans (by rw [hsum, hfin])
  have huniq : ∀ q q' : 𝔭.primesOver C, q = q' := by
    intro q q'
    by_contra hne
    have := Finset.sum_le_sum_of_subset (f := fun q : 𝔭.primesOver C =>
      q.1.ramificationIdx A * q.1.inertiaDeg A) (Finset.subset_univ {q, q'})
    rw [Finset.sum_pair hne, hsum, hfin] at this
    have h1 := hterm q
    have h2 := hterm q'
    have h3 := hfpos q
    have h4 := hfpos q'
    nlinarith
  obtain ⟨q₀⟩ : Nonempty (𝔭.primesOver C) := inferInstance
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hterm q₀
    have h2 := hle1 q₀
    have h3 := hfpos q₀
    nlinarith
  · intro 𝔮 𝔮' h h' ho ho'
    exact congrArg Subtype.val (huniq ⟨𝔮, h, ho⟩ ⟨𝔮', h', ho'⟩)
  · intro 𝔮 h ho c
    have hf1 : 𝔮.inertiaDeg A = 1 := by
      have h1 := hterm ⟨𝔮, h, ho⟩
      have h2 := hle1 ⟨𝔮, h, ho⟩
      have h3 := hfpos ⟨𝔮, h, ho⟩
      simp only at h1 h2 h3
      nlinarith
    have : 𝔮.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal 𝔮 𝔭
    rw [Ideal.inertiaDeg_eq_of_isMaximal 𝔭 𝔮] at hf1
    let : Field (A ⧸ 𝔭) := Ideal.Quotient.field 𝔭
    let : Field (C ⧸ 𝔮) := Ideal.Quotient.field 𝔮
    have hbt : (⊥ : Subalgebra (A ⧸ 𝔭) (C ⧸ 𝔮)) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one hf1
    have : Ideal.Quotient.mk 𝔮 c ∈ (⊥ : Subalgebra (A ⧸ 𝔭) (C ⧸ 𝔮)) := hbt ▸ Algebra.mem_top
    obtain ⟨a, ha⟩ := Algebra.mem_bot.1 this
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨a, (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 ha.symm⟩


open IntermediateField in
/-- If `ℓ` is a uniformiser at `𝔭`, the `ℓ ^ (n + 1)`-th cyclotomic polynomial is the minimal
polynomial over `K` of every primitive `ℓ ^ (n + 1)`-th root of unity. -/
theorem minpoly_eq_cyclotomic {A K L : Type*} [CommRing A] [IsDedekindDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] [CharZero K] [Field L] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] (ℓ n : ℕ) [Fact ℓ.Prime] (𝔭 : Ideal A) [𝔭.IsMaximal]
    (hℓ : (ℓ : A) ∈ 𝔭) (hℓ2 : (ℓ : A) ∉ 𝔭 ^ 2) (ζ : L) (hζ : IsPrimitiveRoot ζ (ℓ ^ (n + 1))) :
    minpoly K ζ = cyclotomic (ℓ ^ (n + 1)) K := by
  have hpos : 0 < ℓ ^ (n + 1) := pow_pos (Fact.out : ℓ.Prime).pos _
  have hintK : IsIntegral K ζ := (hζ.isIntegral hpos).tower_top
  have hroot : aeval ζ (cyclotomic (ℓ ^ (n + 1)) K) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]; exact hζ.isRoot_cyclotomic hpos
  have hdvd := minpoly.dvd K ζ hroot
  have : FiniteDimensional K K⟮ζ⟯ := adjoin.finiteDimensional hintK
  have hfr : finrank K K⟮ζ⟯ ≤ (ℓ ^ (n + 1)).totient := by
    rw [adjoin.finrank hintK, ← natDegree_cyclotomic (ℓ ^ (n + 1)) K]
    exact natDegree_le_of_dvd hdvd (cyclotomic_ne_zero _ _)
  have hζ' : IsPrimitiveRoot (⟨ζ, mem_adjoin_simple_self K ζ⟩ : K⟮ζ⟯) (ℓ ^ (n + 1)) :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap K⟮ζ⟯ L) hζ (algebraMap K⟮ζ⟯ L).injective
  have h := (totally_ramified (A := A) (K := K) (E := K⟮ζ⟯) (C := integralClosure A K⟮ζ⟯) ℓ n _
    hζ' hfr 𝔭 hℓ hℓ2).1
  rw [adjoin.finrank hintK, ← natDegree_cyclotomic (ℓ ^ (n + 1)) K] at h
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hintK) (cyclotomic.monic _ _) hdvd
    h.ge).symm

open IntermediateField in
/-- **Inertia acts transitively on primitive `ℓ`-power roots of unity.** Let `A` be a Dedekind
domain with fraction field `K` of characteristic zero, `L/K` a Galois extension, `B` the integral
closure of `A` in `L` and `𝔓` a prime of `B` containing `ℓ` such that `ℓ ∉ (𝔓 ∩ A) ^ 2`. Then the
inertia group of `𝔓` in `Gal(L/K)` acts transitively on the primitive `ℓ ^ n`-th roots of unity
of `L`, for every `n`. -/
theorem exists_mem_inertia_of_isPrimitiveRoot {A K L B : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [CharZero K] [Field L] [Algebra K L]
    [Algebra A L] [IsScalarTower A K L] [IsGalois K L]
    [CommRing B] [Algebra A B] [Algebra B L] [IsScalarTower A B L] [IsIntegralClosure B A L]
    [MulSemiringAction Gal(L/K) B] [SMulDistribClass Gal(L/K) B L]
    (ℓ : ℕ) [Fact ℓ.Prime] (𝔓 : Ideal B) [𝔓.IsPrime] (hℓ : (ℓ : B) ∈ 𝔓)
    (hℓ2 : (ℓ : A) ∉ (𝔓.under A) ^ 2) (n : ℕ) (ζ t : L)
    (hζ : IsPrimitiveRoot ζ (ℓ ^ n)) (ht : IsPrimitiveRoot t (ℓ ^ n)) :
    ∃ σ ∈ 𝔓.inertia Gal(L/K), σ ζ = t := by
  have hℓp := (Fact.out : ℓ.Prime)
  rcases n with _ | n
  · refine ⟨1, one_mem _, ?_⟩
    rw [pow_zero, IsPrimitiveRoot.one_right_iff] at hζ ht
    simp [hζ, ht]
  have hpos : 0 < ℓ ^ (n + 1) := pow_pos hℓp.pos _
  have hNZ : NeZero (ℓ ^ (n + 1)) := ⟨hpos.ne'⟩
  have hinjB : Function.Injective (algebraMap B L) := IsIntegralClosure.algebraMap_injective B A L
  have hcompat : ∀ (g : Gal(L/K)) (b : B), algebraMap B L (g • b) = g (algebraMap B L b) := by
    intro g b
    have := smul_distrib_smul g b (1 : L)
    simpa [Algebra.algebraMap_eq_smul_one, AlgEquiv.smul_def] using this.symm
  have hA : ∀ (g : Gal(L/K)) (a : A), g • algebraMap A B a = algebraMap A B a := by
    intro g a
    apply hinjB
    rw [hcompat, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A K L, g.commutes]
  set 𝔭 := 𝔓.under A with h𝔭def
  have hℓ𝔭 : (ℓ : A) ∈ 𝔭 := by
    rw [h𝔭def, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hℓ
  have hℓ0 : (ℓ : A) ≠ 0 := fun h => hℓ2 (h ▸ zero_mem _)
  have h𝔭max : 𝔭.IsMaximal :=
    (Ideal.IsPrime.under A 𝔓).isMaximal (fun h => hℓ0 (by
      have h' : 𝔭 = ⊥ := h
      rw [h'] at hℓ𝔭; exact Ideal.mem_bot.1 hℓ𝔭))
  have hminζ := minpoly_eq_cyclotomic (K := K) ℓ n 𝔭 hℓ𝔭 hℓ2 ζ hζ
  have hmin : minpoly K ζ = minpoly K t := by
    rw [hminζ, minpoly_eq_cyclotomic (K := K) ℓ n 𝔭 hℓ𝔭 hℓ2 t ht]
  obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) L).1 hmin.symm
  have hτ' : τ ζ = t := hτ
  have hintK : IsIntegral K ζ := (hζ.isIntegral hpos).tower_top
  have hFD : FiniteDimensional K K⟮ζ⟯ := adjoin.finiteDimensional hintK
  have hfr : finrank K K⟮ζ⟯ ≤ (ℓ ^ (n + 1)).totient := by
    rw [adjoin.finrank hintK, hminζ, natDegree_cyclotomic]
  have hζ' : IsPrimitiveRoot (⟨ζ, mem_adjoin_simple_self K ζ⟩ : K⟮ζ⟯) (ℓ ^ (n + 1)) :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap K⟮ζ⟯ L) hζ (algebraMap K⟮ζ⟯ L).injective
  have hST1 : IsScalarTower A K⟮ζ⟯ L := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have hST2 : IsScalarTower A (integralClosure A K⟮ζ⟯) L :=
    IsScalarTower.of_algebraMap_eq (fun x => rfl)
  obtain ⟨-, huniq, hres⟩ := totally_ramified (A := A) (K := K) (E := K⟮ζ⟯)
    (C := integralClosure A K⟮ζ⟯) ℓ n _ hζ' hfr 𝔭 hℓ𝔭 hℓ2
  let f : integralClosure A K⟮ζ⟯ →ₐ[A] B := IsIntegralClosure.lift A B L
  have hf : ∀ c : integralClosure A K⟮ζ⟯, algebraMap B L (f c) = ((c : K⟮ζ⟯) : L) :=
    fun c => IsIntegralClosure.algebraMap_lift A B L c
  have hT : ∀ (g : Gal(L/K)) (c : B), (∀ h : K⟮ζ⟯.fixingSubgroup, h • c = c) → g • c - c ∈ 𝔓 := by
    intro g c hc
    have hxE : algebraMap B L c ∈ K⟮ζ⟯ := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup K⟮ζ⟯, IntermediateField.mem_fixedField_iff]
      intro h hh
      rw [← hcompat]; exact congrArg _ (hc ⟨h, hh⟩)
    have hxint : IsIntegral A (⟨algebraMap B L c, hxE⟩ : K⟮ζ⟯) :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K⟮ζ⟯ L) (algebraMap K⟮ζ⟯ L).injective).1
        ((IsIntegralClosure.isIntegral_iff (A := B)).2 ⟨c, rfl⟩)
    have hfc : f ⟨⟨_, hxE⟩, hxint⟩ = c := hinjB (hf ⟨⟨_, hxE⟩, hxint⟩)
    have hP1 : (𝔓.comap f).LiesOver 𝔭 :=
      ⟨by ext a; simp only [h𝔭def, Ideal.under_def, Ideal.mem_comap, AlgHom.commutes]⟩
    have hunder : (g⁻¹ • 𝔓).under A = 𝔭 := by
      ext a
      rw [Ideal.under_def, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, hA]
      rfl
    have hP2 : ((g⁻¹ • 𝔓).comap f).LiesOver 𝔭 :=
      ⟨by
        rw [← hunder]; ext a
        simp only [Ideal.under_def, Ideal.mem_comap, AlgHom.commutes]⟩
    have heq : 𝔓.comap f = (g⁻¹ • 𝔓).comap f :=
      huniq _ _ (Ideal.comap_isPrime _ _) (Ideal.comap_isPrime _ _) hP1 hP2
    obtain ⟨a, ha⟩ := hres (𝔓.comap f) (Ideal.comap_isPrime _ _) hP1 ⟨⟨_, hxE⟩, hxint⟩
    have h1 : c - algebraMap A B a ∈ 𝔓 := by
      have := Ideal.mem_comap.1 ha
      rwa [map_sub, hfc, f.commutes] at this
    have h2 : c - algebraMap A B a ∈ g⁻¹ • 𝔓 := by
      rw [heq] at ha
      have := Ideal.mem_comap.1 ha
      rwa [map_sub, hfc, f.commutes] at this
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, smul_sub, hA] at h2
    have : g • c - c = (g • c - algebraMap A B a) - (c - algebraMap A B a) := by ring
    rw [this]; exact 𝔓.sub_mem h2 h1
  have hcyc : IsCyclotomicExtension {ℓ ^ (n + 1)} K K⟮ζ⟯ :=
    hζ.intermediateField_adjoin_isCyclotomicExtension K
  have hGal : IsGalois K K⟮ζ⟯ := IsCyclotomicExtension.isGalois {ℓ ^ (n + 1)} K K⟮ζ⟯
  have hnormal : K⟮ζ⟯.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois K⟮ζ⟯).2 hGal
  have hcompact : CompactSpace K⟮ζ⟯.fixingSubgroup :=
    isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed K⟮ζ⟯).isCompact
  let _ : TopologicalSpace B := ⊥
  have hdisc : DiscreteTopology B := ⟨rfl⟩
  have hcont : ContinuousSMul K⟮ζ⟯.fixingSubgroup B := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro b
    have hopen := stabilizer_isOpen_of_isIntegral (K := K) (algebraMap B L b)
    have : (MulAction.stabilizer K⟮ζ⟯.fixingSubgroup b : Set K⟮ζ⟯.fixingSubgroup) =
        Subtype.val ⁻¹' (MulAction.stabilizer Gal(L/K) (algebraMap B L b) : Set Gal(L/K)) := by
      ext h
      simp only [Set.mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff]
      rw [AlgEquiv.smul_def, ← hcompat]
      exact ⟨fun h' => congrArg _ h', fun h' => hinjB h'⟩
    rw [this]; exact hopen.preimage continuous_subtype_val
  obtain ⟨h, hh⟩ := exists_mul_mem_inertia K⟮ζ⟯.fixingSubgroup 𝔓 τ (hT τ)
  refine ⟨h * τ, hh, ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one ht.pow_eq_one
  have htE : ζ ^ i ∈ K⟮ζ⟯ := pow_mem (mem_adjoin_simple_self K ζ) i
  rw [AlgEquiv.mul_apply, hτ']
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 h.2 _ htE

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- An automorphism in the inertia group of a prime not containing `ℓ` is killed by the cyclotomic
character. -/
theorem χ_eq_one_of_mem_inertia (𝔓 : Ideal (𝓞 (AlgebraicClosure ℚ)))
    (h𝔓 : 𝔓.IsPrime) (hℓ : (ℓ : 𝓞 (AlgebraicClosure ℚ)) ∉ 𝔓) (σ : G) (hσ : σ ∈ 𝔓.inertia G) : χ ℓ σ = 1 := by
  have hℓp := (Fact.out : ℓ.Prime)
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  have hpos : 0 < ℓ ^ n := pow_pos hℓp.pos _
  have : NeZero (ℓ ^ n) := ⟨hpos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) (ℓ ^ n)
  let z : 𝓞 (AlgebraicClosure ℚ) := ⟨ζ, hζ.isIntegral hpos⟩
  set a := ((χ ℓ σ).val.toZModPow n).val with ha
  have h1 : σ ζ = ζ ^ a := χ_spec ℓ σ ζ hζ.pow_eq_one
  have h2 : σ • z - z ∈ 𝔓 := hσ z
  have h3 : σ • z = z ^ a := RingOfIntegers.ext h1
  have hz : z ^ (ℓ ^ n) = 1 := RingOfIntegers.ext hζ.pow_eq_one
  have hz' : z ^ (ℓ ^ n - 1) * z = 1 := by rw [← pow_succ, Nat.sub_add_cancel hpos, hz]
  have h4 : z ^ (ℓ ^ n - 1) * z ^ a - 1 ∈ 𝔓 := by
    have : z ^ (ℓ ^ n - 1) * z ^ a - 1 = z ^ (ℓ ^ n - 1) * (σ • z - z) := by
      rw [h3, mul_sub, hz']
    rw [this]
    exact 𝔓.mul_mem_left _ h2
  have h5 : z ^ (ℓ ^ n - 1) * z ^ a = 1 := by
    by_contra hne
    have hd := sub_one_dvd_natCast_of_pow_eq_one (n := ℓ ^ n)
      (show (z ^ (ℓ ^ n - 1) * z ^ a) ^ (ℓ ^ n) = 1 by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm _ (ℓ ^ n), mul_comm a, pow_mul, pow_mul, hz,
          one_pow, one_pow, one_mul]) hne
    have h6 : ((ℓ ^ n : ℕ) : 𝓞 (AlgebraicClosure ℚ)) ∈ 𝔓 := 𝔓.mem_of_dvd hd h4
    rw [Nat.cast_pow] at h6
    exact hℓ (h𝔓.mem_of_pow_mem n h6)
  have h6 : ζ ^ (ℓ ^ n - 1 + a) = 1 := by
    have := congrArg (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ)) h5
    rw [pow_add]
    rw [map_mul, map_pow, map_pow, map_one] at this
    exact this
  have h7 : ℓ ^ n ∣ ℓ ^ n - 1 + a := (hζ.pow_eq_one_iff_dvd _).1 h6
  have h8 : ((ℓ ^ n - 1 + a : ℕ) : ZMod (ℓ ^ n)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h7
  rw [Nat.cast_add, Nat.cast_pred hpos, ZMod.natCast_self, zero_sub, ha, ZMod.natCast_zmod_val] at h8
  rw [Units.val_one, map_one]
  linear_combination h8

/-- `span {ℓ}` is a maximal ideal of `ℤ`. -/
theorem span_isMaximal : (Ideal.span {(ℓ : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.1 (Fact.out : ℓ.Prime)).irreducible

/-- `ℓ ∉ (ℓ) ^ 2` in `ℤ`. -/
theorem natCast_notMem_span_sq : (ℓ : ℤ) ∉ Ideal.span {(ℓ : ℤ)} ^ 2 := by
  have hℓp := (Fact.out : ℓ.Prime)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  intro hdvd
  have h1 : ℓ ^ 2 ∣ ℓ := by exact_mod_cast hdvd
  have h2 := Nat.le_of_dvd hℓp.pos h1
  nlinarith [hℓp.one_lt]

/-- The only prime of `𝓞 ℚ` containing `ℓ` is the one corresponding to `(ℓ) ⊆ ℤ`. -/
theorem eq_comap_span (𝔭 : Ideal (𝓞 ℚ)) (h𝔭 : 𝔭.IsPrime) (hℓ : (ℓ : 𝓞 ℚ) ∈ 𝔭) :
    𝔭 = (Ideal.span {(ℓ : ℤ)}).comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) := by
  have hcomap : (𝔭.comap (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ)).IsPrime :=
    Ideal.comap_isPrime _ _
  have hle : Ideal.span {(ℓ : ℤ)} ≤ 𝔭.comap (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ) := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    simpa using hℓ
  have heq := (span_isMaximal ℓ).eq_of_le hcomap.ne_top hle
  rw [heq, Ideal.comap_comap]
  simp

/-- The cyclotomic character is unramified outside `ℓ`. -/
theorem finitely_ramified :
    {𝔭 : Ideal (𝓞 ℚ) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure ℚ)),
      𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
        ∃ σ ∈ 𝔓.inertia Gal(AlgebraicClosure ℚ/ℚ), Cyclo.ρ ℓ σ ≠ 1}.Finite := by
  refine (Set.finite_singleton
    ((Ideal.span {(ℓ : ℤ)}).comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ))).subset ?_
  rintro 𝔭 ⟨𝔓, h𝔓, hover, σ, hσ, hne⟩
  have hmem : (ℓ : 𝓞 (AlgebraicClosure ℚ)) ∈ 𝔓 := by
    by_contra h
    exact hne (by
      rw [ρ, MonoidHom.comp_apply, χ_eq_one_of_mem_inertia ℓ 𝔓 h𝔓.isPrime h σ hσ, map_one])
  have h𝔭 : 𝔭 = 𝔓.comap (algebraMap (𝓞 ℚ) (𝓞 (AlgebraicClosure ℚ))) := hover.over
  have hprime : 𝔭.IsPrime := h𝔭 ▸ Ideal.comap_isPrime _ _
  have hℓ𝔭 : (ℓ : 𝓞 ℚ) ∈ 𝔭 := by rw [h𝔭, Ideal.mem_comap, map_natCast]; exact hmem
  rw [Set.mem_singleton_iff]
  exact eq_comap_span ℓ 𝔭 hprime hℓ𝔭

/-- There is a maximal ideal of `𝓞 (AlgebraicClosure ℚ)` above `ℓ`. -/
theorem exists_maximal_above :
    ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure ℚ)), 𝔓.IsMaximal ∧ (ℓ : 𝓞 (AlgebraicClosure ℚ)) ∈ 𝔓 := by
  have hmax := span_isMaximal ℓ
  obtain ⟨𝔓, h𝔓, hcomap⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := 𝓞 (AlgebraicClosure ℚ)) (Ideal.span {(ℓ : ℤ)}) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective ℤ _)]
      exact bot_le)
  refine ⟨𝔓, h𝔓, ?_⟩
  have : (ℓ : ℤ) ∈ 𝔓.comap (algebraMap ℤ (𝓞 (AlgebraicClosure ℚ))) := by
    rw [← Ideal.under_def, hcomap]; exact Ideal.mem_span_singleton_self _
  simpa using this


/-- The inertia group at any prime above `ℓ` has infinite image under the cyclotomic character. -/
theorem infinite_inertia (𝔓 : Ideal (𝓞 (AlgebraicClosure ℚ)))
    (h𝔓 : 𝔓.IsMaximal) (hℓ : (ℓ : 𝓞 (AlgebraicClosure ℚ)) ∈ 𝔓) :
    (Cyclo.ρ ℓ '' 𝔓.inertia Gal(AlgebraicClosure ℚ/ℚ)).Infinite := by
  have hprime : 𝔓.IsPrime := h𝔓.isPrime
  have hmax := span_isMaximal ℓ
  have hunder : 𝔓.under ℤ = Ideal.span {(ℓ : ℤ)} := by
    refine (hmax.eq_of_le (Ideal.IsPrime.under ℤ 𝔓).ne_top ?_).symm
    rw [Ideal.span_singleton_le_iff_mem, Ideal.under_def, Ideal.mem_comap]
    simpa using hℓ
  have hℓ2 : ((ℓ : ℕ) : ℤ) ∉ (𝔓.under ℤ) ^ 2 := hunder ▸ natCast_notMem_span_sq ℓ
  refine infinite_of_transitive ℓ _ fun n ζ t hζ ht => ?_
  let _ : Algebra ℤ (AlgebraicClosure ℚ) := Ring.toIntAlgebra _
  exact exists_mem_inertia_of_isPrimitiveRoot (A := ℤ) (K := ℚ) ℓ 𝔓 hℓ hℓ2 n ζ t hζ ht

/-- The general theorem also applies with `A = 𝓞 ℚ`, `K = ℚ`, `B = 𝓞 (AlgebraicClosure ℚ)`. -/
example (𝔓 : Ideal (𝓞 (AlgebraicClosure ℚ))) [𝔓.IsPrime]
    (hℓ : (ℓ : 𝓞 (AlgebraicClosure ℚ)) ∈ 𝔓) (hℓ2 : (ℓ : 𝓞 ℚ) ∉ (𝔓.under (𝓞 ℚ)) ^ 2) (n : ℕ)
    (ζ t : AlgebraicClosure ℚ) (hζ : IsPrimitiveRoot ζ (ℓ ^ n)) (ht : IsPrimitiveRoot t (ℓ ^ n)) :
    ∃ σ ∈ 𝔓.inertia Gal(AlgebraicClosure ℚ/ℚ), σ ζ = t := by
  let _ : Algebra (𝓞 ℚ) (AlgebraicClosure ℚ) := RingOfIntegers.instAlgebra ℚ
  exact exists_mem_inertia_of_isPrimitiveRoot (A := 𝓞 ℚ) (K := ℚ) ℓ 𝔓 hℓ hℓ2 n ζ t hζ ht

/-- The third hypothesis of `Anchors.potentially_unramified_fontaine_mazur` fails for the
cyclotomic character. -/
theorem not_finite_inertia_above :
    ¬ ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure ℚ)), 𝔓.IsMaximal →
      (ℓ : 𝓞 (AlgebraicClosure ℚ)) ∈ 𝔓 →
        (Cyclo.ρ ℓ '' 𝔓.inertia Gal(AlgebraicClosure ℚ/ℚ)).Finite := by
  intro h
  obtain ⟨𝔓, h𝔓, hℓ⟩ := exists_maximal_above ℓ
  exact infinite_inertia ℓ 𝔓 h𝔓 hℓ (h 𝔓 h𝔓 hℓ)

section Local

open IsDedekindDomain WithZero

/-- In `ℤᵐ⁰`, an element `< 1` is `≤ exp (-1)`. -/
theorem le_exp_neg_one_of_lt_one {x : ℤᵐ⁰} (h : x < 1) : x ≤ exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le
  · rw [← exp_log hx] at h ⊢
    rw [exp_lt_one_iff] at h
    rw [exp_le_exp]; omega

variable (v : HeightOneSpectrum (𝓞 ℚ))

omit [Fact (Nat.Prime ℓ)] in
/-- `ℓ` lies in the maximal ideal of the local integers at a place above `ℓ`. -/
theorem natCast_mem_maximalIdeal (hv : (ℓ : 𝓞 ℚ) ∈ v.asIdeal) :
    (ℓ : v.adicCompletionIntegers ℚ) ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) := by
  have h1 : Valued.v (algebraMap (𝓞 ℚ) (v.adicCompletion ℚ) (ℓ : 𝓞 ℚ)) < 1 := by
    exact lt_of_eq_of_lt (HeightOneSpectrum.valuedAdicCompletion_eq_valuation v _)
      ((HeightOneSpectrum.valuation_lt_one_iff_mem v _).2 hv)
  refine (Valuation.mem_maximalIdeal_iff _ _).2 ?_
  simpa using h1

/-- `ℓ` is a uniformiser of the local integers at a place above `ℓ`. -/
theorem natCast_notMem_maximalIdeal_sq (hv : (ℓ : 𝓞 ℚ) ∈ v.asIdeal) :
    (ℓ : v.adicCompletionIntegers ℚ) ∉
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ 2 := by
  have hnot : (ℓ : 𝓞 ℚ) ∉ v.asIdeal ^ 2 := by
    intro h
    rw [eq_comap_span ℓ v.asIdeal v.isPrime hv] at h
    have h2 := Ideal.le_comap_pow _ 2 h
    rw [Ideal.mem_comap] at h2
    exact natCast_notMem_span_sq ℓ (by simpa using h2)
  have h1 : ¬ Valued.v (algebraMap (𝓞 ℚ) (v.adicCompletion ℚ) (ℓ : 𝓞 ℚ)) ≤
      exp (-(2 : ℕ) : ℤ) := by
    intro h
    have e : Valued.v (algebraMap (𝓞 ℚ) (v.adicCompletion ℚ) (ℓ : 𝓞 ℚ)) =
        v.intValuation (ℓ : 𝓞 ℚ) :=
      (HeightOneSpectrum.valuedAdicCompletion_eq_valuation v _).trans
        (HeightOneSpectrum.valuation_of_algebraMap v _)
    rw [e, HeightOneSpectrum.intValuation_le_pow_iff_mem] at h
    exact hnot h
  intro hmem
  apply h1
  let J : Ideal (v.adicCompletionIntegers ℚ) :=
    { carrier := {x | Valued.v (x : v.adicCompletion ℚ) ≤ exp (-(2 : ℕ) : ℤ)}
      add_mem' := fun {a b} ha hb =>
        show Valued.v ((a : v.adicCompletion ℚ) + b) ≤ _ from
          (Valuation.map_add _ _ _).trans (max_le ha hb)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        have hc : Valued.v (c : v.adicCompletion ℚ) ≤ 1 := c.2
        simpa using mul_le_mul' hc hx }
  have hle : IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ 2 ≤ J := by
    rw [pow_two, Ideal.mul_le]
    intro a ha b hb
    have ha' := le_exp_neg_one_of_lt_one ((Valuation.mem_maximalIdeal_iff _ _).1 ha)
    have hb' := le_exp_neg_one_of_lt_one ((Valuation.mem_maximalIdeal_iff _ _).1 hb)
    have h := mul_le_mul' ha' hb'
    rw [← exp_add] at h
    show Valued.v ((a : v.adicCompletion ℚ) * b) ≤ _
    refine (map_mul _ _ _).trans_le (h.trans (le_of_eq ?_))
    norm_num
  have h3 : Valued.v (((ℓ : v.adicCompletionIntegers ℚ)) : v.adicCompletion ℚ) ≤
      exp (-(2 : ℕ) : ℤ) := hle hmem
  simpa using h3

/-- Inertia at a place above `ℓ` acts transitively on primitive `ℓ ^ n`-th roots of unity, and
fixes the roots of unity of order prime to `ℓ`. -/
theorem local_transitive (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (ℓ : ℕ) [Fact ℓ.Prime]
    (hv : (ℓ : 𝓞 ℚ) ∈ v.asIdeal) (n : ℕ) (ζ t : AlgebraicClosure (v.adicCompletion ℚ))
    (hζ : IsPrimitiveRoot ζ (ℓ ^ n)) (ht : IsPrimitiveRoot t (ℓ ^ n)) :
    ∃ σ : AlgebraicClosure (v.adicCompletion ℚ) ≃ₐ[v.adicCompletion ℚ]
        AlgebraicClosure (v.adicCompletion ℚ),
      σ ζ = t ∧ ∀ (ξ : AlgebraicClosure (v.adicCompletion ℚ)) (m : ℕ), 0 < m → ξ ^ ℓ ^ m = ξ →
        σ ξ = ξ := by
  have hℓp := (Fact.out : ℓ.Prime)
  have hchar : CharZero (v.adicCompletion ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (v.adicCompletion ℚ)).injective
  have hℓ𝔭 := natCast_mem_maximalIdeal ℓ v hv
  have hℓ2 := natCast_notMem_maximalIdeal_sq ℓ v hv
  have hinj : Function.Injective (algebraMap (v.adicCompletionIntegers ℚ)
      (integralClosure (v.adicCompletionIntegers ℚ) (AlgebraicClosure (v.adicCompletion ℚ)))) := by
    refine Function.Injective.of_comp (f := algebraMap _ (AlgebraicClosure (v.adicCompletion ℚ))) ?_
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq _ (v.adicCompletion ℚ) _]
    exact (algebraMap (v.adicCompletion ℚ) _).injective.comp (IsFractionRing.injective _ _)
  obtain ⟨𝔓, h𝔓max, h𝔓⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := integralClosure (v.adicCompletionIntegers ℚ) (AlgebraicClosure (v.adicCompletion ℚ)))
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ)) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]
      exact bot_le)
  have hprime : 𝔓.IsPrime := h𝔓max.isPrime
  have hℓ𝔓 : (ℓ : integralClosure (v.adicCompletionIntegers ℚ)
      (AlgebraicClosure (v.adicCompletion ℚ))) ∈ 𝔓 := by
    have : (ℓ : v.adicCompletionIntegers ℚ) ∈ 𝔓.comap (algebraMap _ _) := by
      rw [← Ideal.under_def, h𝔓]; exact hℓ𝔭
    simpa using this
  have hℓ2' : (ℓ : v.adicCompletionIntegers ℚ) ∉ (𝔓.under (v.adicCompletionIntegers ℚ)) ^ 2 := by
    rw [h𝔓]; exact hℓ2
  obtain ⟨σ, hσ, hσζ⟩ := exists_mem_inertia_of_isPrimitiveRoot (A := v.adicCompletionIntegers ℚ)
    (K := v.adicCompletion ℚ) ℓ 𝔓 hℓ𝔓 hℓ2' n ζ t hζ ht
  refine ⟨σ, hσζ, fun ξ m hm hξ => ?_⟩
  rcases eq_or_ne ξ 0 with rfl | h0
  · simp
  have hM1 : ℓ ^ m - 1 + 1 = ℓ ^ m := Nat.sub_add_cancel (pow_pos hℓp.pos _)
  have hM0 : ℓ ^ m - 1 ≠ 0 := by
    have : ℓ ≤ ℓ ^ m := by simpa using Nat.pow_le_pow_right hℓp.pos hm
    have := hℓp.two_le
    omega
  have hM : ξ ^ (ℓ ^ m - 1) = 1 := by
    apply mul_left_cancel₀ h0
    rw [← pow_succ', hM1, mul_one, hξ]
  have hint : IsIntegral (v.adicCompletionIntegers ℚ) ξ :=
    ⟨X ^ (ℓ ^ m - 1) - 1, monic_X_pow_sub_C 1 hM0, by simp [hM]⟩
  let x : integralClosure (v.adicCompletionIntegers ℚ) (AlgebraicClosure (v.adicCompletion ℚ)) :=
    ⟨ξ, hint⟩
  have hx : σ • x - x ∈ 𝔓 := Ideal.mem_inertia.1 hσ x
  have hxM : x ^ (ℓ ^ m - 1) = 1 := Subtype.ext hM
  have hx1 : x * x ^ (ℓ ^ m - 1 - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hM0), hxM]
  have hy1 : σ • x * x ^ (ℓ ^ m - 1 - 1) - 1 = (σ • x - x) * x ^ (ℓ ^ m - 1 - 1) := by
    rw [sub_mul, hx1]
  have hyM : (σ • x * x ^ (ℓ ^ m - 1 - 1)) ^ (ℓ ^ m - 1) = 1 := by
    rw [mul_pow, ← smul_pow', hxM, smul_one, one_mul, ← pow_mul, mul_comm, pow_mul, hxM, one_pow]
  have hy : σ • x * x ^ (ℓ ^ m - 1 - 1) = 1 := by
    by_contra hne
    have hd := sub_one_dvd_natCast_of_pow_eq_one hyM hne
    have h1 : ((ℓ ^ m - 1 : ℕ) : integralClosure (v.adicCompletionIntegers ℚ)
        (AlgebraicClosure (v.adicCompletion ℚ))) ∈ 𝔓 :=
      𝔓.mem_of_dvd hd (hy1 ▸ 𝔓.mul_mem_right _ hx)
    have h2 : ((ℓ ^ m : ℕ) : integralClosure (v.adicCompletionIntegers ℚ)
        (AlgebraicClosure (v.adicCompletion ℚ))) ∈ 𝔓 := by
      rw [Nat.cast_pow]; exact 𝔓.pow_mem_of_mem hℓ𝔓 m hm
    apply hprime.ne_top
    rw [Ideal.eq_top_iff_one]
    have h3 : ((ℓ ^ m : ℕ) : integralClosure (v.adicCompletionIntegers ℚ)
        (AlgebraicClosure (v.adicCompletion ℚ))) = ((ℓ ^ m - 1 : ℕ) : _) + 1 := by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, hM1]
    have := 𝔓.sub_mem h2 h1
    rwa [h3, add_sub_cancel_left] at this
  have hfix : σ • x = x := by
    calc σ • x = σ • x * (x * x ^ (ℓ ^ m - 1 - 1)) := by rw [hx1, mul_one]
      _ = (σ • x * x ^ (ℓ ^ m - 1 - 1)) * x := by ring
      _ = x := by rw [hy, one_mul]
  exact congrArg Subtype.val hfix

end Local

end Cyclo

#print axioms Cyclo.finitely_ramified
#print axioms Cyclo.exists_maximal_above
#print axioms Cyclo.infinite_inertia
#print axioms Cyclo.not_finite_inertia_above
#print axioms Cyclo.exists_mem_inertia_of_isPrimitiveRoot
#print axioms Cyclo.local_transitive
