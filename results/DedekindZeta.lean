import Challenge

/-!
# The Riemann hypothesis for Dedekind zeta functions, from `Model.StrongArtin`

The clause `MainClauses.ArithmeticGeometry.Model.StrongArtin` of `Challenge.lean`, applied to the
trivial one-dimensional representation of the absolute Galois group of a number field `K`, yields
the Riemann hypothesis for the Dedekind zeta function of `K`, stated in Mathlib vocabulary.

* `DZ.eulerProduct`: the Euler product of `NumberField.dedekindZeta` (Mathlib only).
* `DZ.finite_factor`, `DZ.infinite_factor`: the local factors that the challenge attaches to a
  family `ψ` with `ψ.Gal 1` are `1 - N(v)^(-s)`, `(Gammaℝ s)⁻¹` and `(Gammaℂ s)⁻¹`.
* `DZ.core`, `DZ.riemann_of_strongArtin`, `DZ.exists_of_strongArtin`: the implication with explicit
  hypotheses; no `Results.*` theorem is used.
* `dedekindZeta_riemann_hypothesis`, `dedekindZeta_riemann_hypothesis'`: the same applied to
  `Results.words` and `Results.base_change_induction_strong_artin`.

The hypothesis `s.re < 1` of the final statements is not used: the clause gives that every zero
with `0 < re s` lies on the critical line.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Global instances of the challenge that compete with Mathlib's. -/
attribute [-instance] GeneralLinearForms.RamanujanBridge.ofRing
attribute [-instance] GeneralLinearForms.RamanujanBridge.Ops.toAdd
  GeneralLinearForms.RamanujanBridge.Ops.toMul GeneralLinearForms.RamanujanBridge.Ops.toNeg
  GeneralLinearForms.RamanujanBridge.Ops.toOne GeneralLinearForms.RamanujanBridge.Ops.toZero
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.ofGroup
attribute [-instance] TotallyRealModularity.FontaineLaffaille.h.instNeZeroNat_functoriality

noncomputable section

namespace DZ

/-! ## The Euler product of the Dedekind zeta function (Mathlib only) -/

section euler

open NumberField IsDedekindDomain Filter Topology

variable (K : Type) [Field K] [NumberField K]

/-- The summatory hypothesis: the number of ideals of norm `≤ n` is `O(n)`. -/
theorem lseriesSummable_card {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s := by
  have hf : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n,
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ)) / (n : ℝ)) atTop
      (𝓝 (dedekindZeta_residue K)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have := LSeriesSummable_of_sum_norm_bigO_and_nonneg
    (f := fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ)) (s := s)
    (Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hf))
    (fun _ ↦ Nat.cast_nonneg _) zero_le_one hs
  simpa using this

/-- `N(I)^(-s)`. -/
def chi (s : ℂ) (I : Ideal (𝓞 K)) : ℂ := (Ideal.absNorm I : ℂ) ^ (-s)

variable {K}

theorem chi_mul (s : ℂ) (I J : Ideal (𝓞 K)) : chi K s (I * J) = chi K s I * chi K s J := by
  simp [chi, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]

theorem chi_top (s : ℂ) : chi K s ⊤ = 1 := by simp [chi]

theorem chi_bot {s : ℂ} (hs : s ≠ 0) : chi K s ⊥ = 0 := by simp [chi, hs]

theorem chi_fiber (s : ℂ) (n : ℕ) (y : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) :
    chi K s y.1 = (n : ℂ) ^ (-s) := by rw [chi, y.2]

instance (n : ℕ) : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
  (Ideal.finite_setOfPred_absNorm_eq n).to_subtype

theorem term_eq {s : ℂ} (hs : s ≠ 0) (n : ℕ) :
    LSeries.term (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s n =
      ∑' y : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, chi K s y.1 := by
  simp_rw [chi_fiber, tsum_const, LSeries.term_def]
  split_ifs with h
  · subst h; simp [hs]
  · rw [Complex.cpow_neg, nsmul_eq_mul, div_eq_mul_inv]

theorem summable_norm_chi {s : ℂ} (hs : 1 < s.re) : Summable fun I : Ideal (𝓞 K) ↦ ‖chi K s I‖ := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
  rw [← (Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ)).summable_iff]
  refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨fun n ↦ Summable.of_finite, ?_⟩
  refine (lseriesSummable_card K hs).norm.congr fun n ↦ ?_
  simp only [Equiv.sigmaFiberEquiv_apply, chi_fiber, tsum_const]
  rw [LSeries.term_def]
  split_ifs with h
  · subst h; simp [hs0]
  · rw [Complex.cpow_neg, nsmul_eq_mul, div_eq_mul_inv, norm_mul, Complex.norm_natCast]

theorem tsum_chi {s : ℂ} (hs : 1 < s.re) : ∑' I : Ideal (𝓞 K), chi K s I = dedekindZeta K s := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
  have h := (summable_norm_chi (K := K) hs).of_norm
  have h' := (Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ)).summable_iff.2 h
  calc ∑' I : Ideal (𝓞 K), chi K s I
      = ∑' p : (Σ n : ℕ, {I : Ideal (𝓞 K) // Ideal.absNorm I = n}), chi K s p.2.1 :=
        ((Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ)).tsum_eq _).symm
    _ = ∑' n : ℕ, ∑' y : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, chi K s y.1 :=
        Summable.tsum_sigma' (fun n ↦ Summable.of_finite) h'
    _ = dedekindZeta K s := tsum_congr fun n ↦ (term_eq hs0 n).symm

/-- Ideals not divisible by any prime in `S`. -/
def A (S : Finset (HeightOneSpectrum (𝓞 K))) : Set (Ideal (𝓞 K)) := {I | ∀ v ∈ S, ¬ v.asIdeal ∣ I}

theorem mul_mem_A {S : Finset (HeightOneSpectrum (𝓞 K))} {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S)
    (I : Ideal (𝓞 K)) : v.asIdeal * I ∈ A S ↔ I ∈ A S := by
  refine forall₂_congr fun w hw ↦ not_congr ⟨fun h ↦ ?_, fun h ↦ h.mul_left _⟩
  refine (w.prime.dvd_or_dvd h).resolve_left fun h' ↦ hv ?_
  have : v = w := HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.dvd_iff_le.1 h'))
  exact this ▸ hw

theorem sieve {s : ℂ} (hs : 1 < s.re) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (∏ v ∈ S, (1 - chi K s v.asIdeal)) * ∑' I, chi K s I = ∑' I, (A S).indicator (chi K s) I := by
  classical
  have hsum := (summable_norm_chi (K := K) hs).of_norm
  induction S using Finset.induction_on with
  | empty => simp [A]
  | insert v S hv ih =>
    rw [Finset.prod_insert hv, mul_assoc, ih, sub_mul, one_mul]
    have h1 : A (insert v S) = A S \ (A S ∩ {J | v.asIdeal ∣ J}) := by
      ext J
      simp only [A, Finset.mem_insert, forall_eq_or_imp, Set.mem_ofPred_eq, Set.mem_sdiff,
        Set.mem_inter_iff, not_and]
      tauto
    have h2 : chi K s v.asIdeal * ∑' I, (A S).indicator (chi K s) I =
        ∑' J, (A S ∩ {J | v.asIdeal ∣ J}).indicator (chi K s) J := by
      rw [← tsum_mul_left, ← (mul_right_injective₀ v.ne_bot).tsum_eq (g := (v.asIdeal * ·))
        (f := (A S ∩ {J | v.asIdeal ∣ J}).indicator (chi K s))]
      · refine tsum_congr fun I ↦ ?_
        show chi K s v.asIdeal * (A S).indicator (chi K s) I =
          (A S ∩ {J | v.asIdeal ∣ J}).indicator (chi K s) (v.asIdeal * I)
        by_cases hI : I ∈ A S
        · rw [Set.indicator_of_mem hI, Set.indicator_of_mem, chi_mul]
          exact ⟨(mul_mem_A hv I).2 hI, dvd_mul_right _ _⟩
        · rw [Set.indicator_of_notMem hI, Set.indicator_of_notMem, mul_zero]
          exact fun h ↦ hI ((mul_mem_A hv I).1 h.1)
      · intro J hJ
        have : J ∈ A S ∩ {J | v.asIdeal ∣ J} := by
          by_contra h
          exact hJ (Set.indicator_of_notMem h _)
        obtain ⟨c, hc⟩ := this.2
        exact ⟨c, hc.symm⟩
    rw [h1, h2, ← (hsum.indicator _).tsum_sub (hsum.indicator _)]
    refine tsum_congr fun J ↦ ?_
    rw [Set.indicator_sdiff Set.inter_subset_left, Pi.sub_apply]

theorem tendsto_sieve {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 K)) ↦ ∑' I, (A S).indicator (chi K s) I) atTop
      (𝓝 1) := by
  classical
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
  have key := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (S : Finset (HeightOneSpectrum (𝓞 K))) I ↦ (A S).indicator (chi K s) I)
    (g := fun I ↦ if I = ⊤ then 1 else 0) (summable_norm_chi (K := K) hs) ?_ ?_
  · simpa using key
  · intro I
    by_cases h1 : I = ⊤
    · subst h1
      rw [ite_eq_left rfl]
      refine tendsto_const_nhds.congr fun S ↦ ?_
      rw [Set.indicator_of_mem, chi_top]
      exact fun v _ h ↦ v.isPrime.ne_top (top_le_iff.1 (Ideal.dvd_iff_le.1 h))
    rw [ite_eq_right h1]
    by_cases h0 : I = ⊥
    · subst h0
      refine tendsto_const_nhds.congr fun S ↦ ?_
      rw [Set.indicator_apply, chi_bot hs0, ite_self]
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I h1
    let v : HeightOneSpectrum (𝓞 K) := ⟨M, hM.isPrime, fun h ↦ h0 (le_bot_iff.1 (h ▸ hIM))⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop {v}] with S hS
    rw [Set.indicator_of_notMem]
    exact fun h ↦ h v (hS (Finset.mem_singleton_self v)) (Ideal.dvd_iff_le.2 hIM)
  · exact Eventually.of_forall fun S I ↦ by
      rw [Set.indicator_apply]; split_ifs <;> simp

/-- **Euler product** of the Dedekind zeta function. -/
theorem eulerProduct {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦ (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)
      (dedekindZeta K s) := by
  have h := tendsto_sieve (K := K) hs
  simp_rw [← sieve hs, tsum_chi hs] at h
  have hZ : dedekindZeta K s ≠ 0 := by
    intro h0
    simp only [h0, mul_zero] at h
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)
  have h' : HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦ 1 - chi K s v.asIdeal)
      (dedekindZeta K s)⁻¹ := by
    have := h.mul_const (dedekindZeta K s)⁻¹
    simp only [mul_assoc, mul_inv_cancel₀ hZ, mul_one, one_mul] at this
    exact this
  have h'' := h'.inv₀ (inv_ne_zero hZ)
  rw [inv_inv] at h''
  exact h''

theorem dedekindZeta_ne_zero {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  intro h0
  have h := tendsto_sieve (K := K) hs
  simp_rw [← sieve hs, tsum_chi hs, h0, mul_zero] at h
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

end euler

/-! ## The local factors of a family attached to the trivial character -/

open MainClauses.ArithmeticGeometry.Model
open AutomorphicRepresentation (Rep Fam)
open LocalCorrespondence (lf)
open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

/-- If the trivial character is attached to `ψ`, the Weil–Deligne parameters of `ψ` are trivial. -/
theorem fin_trivial (ψ : Fam F 1) (hψ : ψ.Gal 1) (v : HeightOneSpectrum (𝓞 F)) :
    (ψ.fin v).N = 0 ∧ ∀ w, (ψ.fin v).ρ w = 1 := by
  let ι : AlgebraicClosure F →ₐ[F] (lf v).Kb := IsAlgClosed.lift
  have hι : ∀ a : F, ι.toRingHom (algebraMap F _ a) =
      algebraMap (lf v).K (lf v).Kb (algebraMap F (lf v).K a) := fun a ↦ by
    rw [← IsScalarTower.algebraMap_apply]; exact ι.commutes a
  obtain ⟨hN, X, hX⟩ := hψ.1 v ι.toRingHom hι
  refine ⟨hN, fun w ↦ ?_⟩
  let _ : Algebra (AlgebraicClosure F) (lf v).Kb := ι.toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) (lf v).Kb :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (ι.commutes a).symm
  let g : Gal(AlgebraicClosure F/F) := (w.1.1.restrictScalars F).restrictNormal (AlgebraicClosure F)
  have hg : ∀ z, ι (g z) = w.1.1 (ι z) := fun z ↦
    AlgEquiv.restrictNormal_commutes (w.1.1.restrictScalars F) (AlgebraicClosure F) z
  have h := hX w g hg
  rw [MonoidHom.one_apply, Units.val_one, mul_one] at h
  exact (Units.mul_left_inj X).1 (h.trans (one_mul _).symm)

open CompletedLFunctionResults (Aux InverseLocalLFactor₂ HasCompletedEulerProduct wt sg overIrr
  ArchLocalLFactorInv)

/-- The inverse local factor at a finite place is `1 - N(v)^(-s)`. -/
theorem finite_factor (X : Aux F) (ψ : Fam F 1) (hψ : ψ.Gal 1) (v : HeightOneSpectrum (𝓞 F))
    (s : ℂ) : InverseLocalLFactor₂ X ψ (.inl v) s = 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) := by
  obtain ⟨hN, hρ⟩ := fin_trivial ψ hψ v
  have htop : (ψ.fin v).inertiaInvariantsKerMonodromy = ⊤ := by
    simp [LocalCorrespondence.WD.inertiaInvariantsKerMonodromy, LocalCorrespondence.WD.inv, hN, hρ]
  show LocalCorrespondence.detOn (1 - ((lf v).q : ℂ) ^ (-s) • (ψ.fin v).ρ (X.Φ v))
    (ψ.fin v).inertiaInvariantsKerMonodromy = _
  have hmem : ∀ a ∈ (⊤ : Submodule ℂ (Fin 1 → ℂ)),
      (1 - ((lf v).q : ℂ) ^ (-s) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).mulVecLin a ∈
        (⊤ : Submodule ℂ (Fin 1 → ℂ)) := fun _ _ ↦ Submodule.mem_top
  rw [htop, hρ, LocalCorrespondence.detOn, dite_eq_left hmem]
  have : (1 - ((lf v).q : ℂ) ^ (-s) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).mulVecLin.restrict hmem =
      (1 - ((lf v).q : ℂ) ^ (-s)) • LinearMap.id := by
    ext a i
    simp [sub_mul]
  rw [this, LinearMap.det_smul, LinearMap.det_id, finrank_top, Module.finrank_fin_fun, pow_one,
    mul_one]
  rfl

/-! ### The archimedean places

`exists_mem_W`, `quasiCharacter_exp`, `eq_zero_of_exp` and `quasiCharacter_eq_one` are copied from
`results/Witnesses.lean`, so that this file imports `Challenge` alone. -/

section arch

open ArchimedeanLanglandsParameter
open scoped Quaternion ComplexConjugate Matrix

omit [NumberField F] in
theorem exists_mem_W (τ : F →+* ℂ) (z : ℂ) (hz : z ≠ 0) : ∃ x : W τ, x.1.val = z := by
  let c : ℂˣ →* ℍˣ := Units.map (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ).toRingHom.toMonoidHom
  have hc : ∀ t : ℂˣ, (c t).val = ((t : ℂ) : ℍ) := fun t => rfl
  have comm : ∀ (t : ℂˣ) (x : ℍˣ), (∃ w : ℂ, x.val = w) → c t * x = x * c t := by
    rintro t x ⟨w, hw⟩
    ext1
    rw [Units.val_mul, Units.val_mul, hc, hw, ← Quaternion.coeComplex_mul,
      ← Quaternion.coeComplex_mul, mul_comm]
  refine ⟨⟨c (Units.mk0 z hz), ?_, ?_⟩, hc _⟩
  · have mem : ∀ t : ℂˣ, ∀ x : ℍˣ, (∃ w : ℂ, x.val = w) → ∃ w : ℂ, (c t * x * (c t)⁻¹).val = w := by
      intro t x hx
      rw [comm t x hx, mul_inv_cancel_right]
      exact hx
    intro x
    refine ⟨fun h => mem (Units.mk0 z hz) x h, fun h => ?_⟩
    have := mem (Units.mk0 z hz)⁻¹ _ h
    rwa [map_inv, inv_inv, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
      at this
  · rintro x ⟨y, hy⟩
    exact (comm _ x ⟨_, hy⟩).symm

theorem quasiCharacter_exp (l : ℤ) (u w : ℂ) :
    complexQuasiCharacter l u (Complex.exp w) =
      Complex.exp (l * (w.im * Complex.I) + 2 * u * w.re) := by
  have h1 : Complex.exp w / (‖Complex.exp w‖ : ℂ) = Complex.exp (w.im * Complex.I) := by
    rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub]
    congr 1
    apply Complex.ext <;> simp
  have h2 : (‖Complex.exp w‖ : ℂ) = Complex.exp (w.re : ℂ) := by
    rw [Complex.norm_exp, Complex.ofReal_exp]
  rw [complexQuasiCharacter, h1, h2, ← Complex.exp_int_mul, Complex.exp_add,
    Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), ← Complex.ofReal_exp,
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  ring_nf

theorem eq_zero_of_exp {c : ℂ} (h : ∀ s : ℝ, Complex.exp (c * s) = 1) : c = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => Complex.exp (c * s)) (Complex.exp (c * (0 : ℝ)) * (c * 1)) 0 :=
    ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul c).cexp
  have h2 : HasDerivAt (fun s : ℝ => Complex.exp (c * s)) 0 0 := by
    rw [funext h]; exact hasDerivAt_const _ _
  simpa using h1.unique h2

theorem quasiCharacter_eq_one {l : ℤ} {u : ℂ}
    (h : ∀ z : ℂ, z ≠ 0 → complexQuasiCharacter l u z = 1) : l = 0 ∧ u = 0 := by
  constructor
  · have : (l : ℂ) * Complex.I = 0 := eq_zero_of_exp fun s => by
      have := h _ (Complex.exp_ne_zero (s * Complex.I))
      rw [quasiCharacter_exp] at this
      simpa [mul_assoc, mul_comm, mul_left_comm] using this
    simpa using this
  · have : 2 * u = 0 := eq_zero_of_exp fun s => by
      have := h _ (Complex.exp_ne_zero (s : ℂ))
      rw [quasiCharacter_exp] at this
      simpa using this
    simpa using this

/-- The quaternion `j`. -/
abbrev qj : ℍ := ⟨0, 0, 1, 0⟩

theorem qj_mul (z : ℂ) : qj * (z : ℍ) = ((conj z : ℂ) : ℍ) * qj := by
  ext <;> simp

omit [NumberField F] in
/-- An element of `W τ` is a complex number, or `τ` is real and the element anticommutes with
`ℂ`. -/
theorem W_cases (τ : F →+* ℂ) (x : W τ) :
    (∃ z : ℂ, x.1.val = z) ∨
      ((∀ y, conj (τ y) = τ y) ∧ ∀ w : ℂ, x.1.val * (w : ℍ) = ((conj w : ℂ) : ℍ) * x.1.val) := by
  have hn := x.2.1
  have hc := x.2.2
  set q : ℍ := x.1.val with hq
  have hq0 : q ≠ 0 := x.1.ne_zero
  let iU : ℍˣ := Units.mk0 ((Complex.I : ℂ) : ℍ) (by
    intro h; simpa using congrArg (fun a : ℍ ↦ a.imI) h)
  obtain ⟨z, hz⟩ := (hn iU).1 ⟨Complex.I, rfl⟩
  have hz' : q * ((Complex.I : ℂ) : ℍ) = (z : ℍ) * q := by
    rw [← hz, hq, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul]
    rfl
  have e1 := congrArg (fun a : ℍ ↦ a.re) hz'
  have e2 := congrArg (fun a : ℍ ↦ a.imI) hz'
  have e3 := congrArg (fun a : ℍ ↦ a.imJ) hz'
  have e4 := congrArg (fun a : ℍ ↦ a.imK) hz'
  simp at e1 e2 e3 e4
  by_cases hab : q.re = 0 ∧ q.imI = 0
  · right
    obtain ⟨ha, hb⟩ := hab
    refine ⟨fun y ↦ ?_, fun w ↦ ?_⟩
    · by_cases hy : τ y = 0
      · simp [hy]
      let u : ℍˣ := Units.mk0 ((τ y : ℂ) : ℍ) (by
        intro h
        apply hy
        apply Complex.ext
        · simpa using congrArg (fun a : ℍ ↦ a.re) h
        · simpa using congrArg (fun a : ℍ ↦ a.imI) h)
      have hu := congrArg Units.val (hc u ⟨y, rfl⟩)
      rw [Units.val_mul, Units.val_mul] at hu
      change ((τ y : ℂ) : ℍ) * q = q * ((τ y : ℂ) : ℍ) at hu
      have f3 := congrArg (fun a : ℍ ↦ a.imJ) hu
      have f4 := congrArg (fun a : ℍ ↦ a.imK) hu
      simp [ha, hb] at f3 f4
      have him : (τ y).im = 0 := by
        by_contra him
        have hc0 : q.imJ = 0 := by
          have : (τ y).im * q.imJ = 0 := by linarith
          simpa [him] using this
        have hd0 : q.imK = 0 := by
          have : (τ y).im * q.imK = 0 := by linarith
          simpa [him] using this
        exact hq0 (by ext <;> simp [ha, hb, hc0, hd0])
      apply Complex.ext <;> simp [him]
    · ext <;> simp [ha, hb] <;> ring
  · left
    have hpos : q.re ^ 2 + q.imI ^ 2 ≠ 0 := by
      intro h
      apply hab
      constructor <;> nlinarith [sq_nonneg q.re, sq_nonneg q.imI]
    have hp : z.re = 0 := by
      have : z.re * (q.re ^ 2 + q.imI ^ 2) = 0 := by linear_combination (-q.re) * e1 - q.imI * e2
      simpa [hpos] using this
    have hr : z.im = 1 := by
      have : (z.im - 1) * (q.re ^ 2 + q.imI ^ 2) = 0 := by
        linear_combination q.imI * e1 - q.re * e2
      have := (mul_eq_zero.1 this).resolve_right hpos
      linarith
    rw [hp, hr] at e3 e4
    refine ⟨⟨q.re, q.imI⟩, ?_⟩
    ext <;> simp <;> linarith

/-- If the trivial character is attached to `ψ`, the archimedean parameters of `ψ` are trivial on
the whole group `W τ`. -/
theorem inf_trivial (ψ : Fam F 1) (hψ : ψ.Gal 1) (τ : F →+* ℂ) (x : W τ) : ψ.inf τ x = 1 := by
  obtain ⟨θ, rfl⟩ : ∃ θ : AlgebraicClosure F →+* ℂ, θ.comp (algebraMap F _) = τ := by
    let _ := τ.toAlgebra
    exact ⟨(IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).toRingHom,
      RingHom.ext fun a ↦ (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).commutes a⟩
  obtain ⟨X, hX⟩ := hψ.2 θ
  have key : ∃ g : Gal(AlgebraicClosure F/F),
      ∀ y, ((θ (g y) : ℂ) : ℍ) * x.1.val = x.1.val * ((θ y : ℂ) : ℍ) := by
    rcases W_cases _ x with ⟨z, hz⟩ | ⟨hreal, hconj⟩
    · exact ⟨1, fun y ↦ by
        rw [hz, ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul, mul_comm]; rfl⟩
    · let _ : Algebra F ℂ := (θ.comp (algebraMap F _)).toAlgebra
      let _ : Algebra (AlgebraicClosure F) ℂ := θ.toAlgebra
      have : IsScalarTower F (AlgebraicClosure F) ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      let c : ℂ ≃ₐ[F] ℂ := { (starRingAut : ℂ ≃+* ℂ) with commutes' := hreal }
      refine ⟨c.restrictNormal (AlgebraicClosure F), fun y ↦ ?_⟩
      have h : θ (c.restrictNormal (AlgebraicClosure F) y) = conj (θ y) :=
        AlgEquiv.restrictNormal_commutes c (AlgebraicClosure F) y
      rw [hconj, h]
  obtain ⟨g, hg⟩ := key
  refine LinearMap.ext fun u ↦ ?_
  have h := hX x g hg ((X⁻¹ : GL (Fin 1) ℂ).val *ᵥ u)
  rw [MonoidHom.one_apply, Units.val_one, Matrix.one_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at h
  exact h

open CompletedLFunctionResults (wt sg overIrr ArchLocalLFactorInv)

theorem eigenspace_one_one :
    Module.End.eigenspace (1 : Module.End ℂ (Fin 1 → ℂ)) 1 = ⊤ := by
  ext v; simp

omit [NumberField F] in
theorem wt_trivial {τ : F →+* ℂ} (a : Representation ℂ (W τ) (Fin 1 → ℂ)) (ha : ∀ x, a x = 1)
    (l : ℤ) (u : ℂ) : wt a l u = if l = 0 ∧ u = 0 then ⊤ else ⊥ := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp [wt, ha, complexQuasiCharacter, eigenspace_one_one]
  · by_contra hne
    apply h
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine quasiCharacter_eq_one fun z hz ↦ ?_
    obtain ⟨x, hx⟩ := exists_mem_W τ z hz
    simp only [wt, Submodule.mem_iInf] at hv
    have h1 := Module.End.mem_eigenspace_iff.1 (hv x z hx)
    rw [ha, Module.End.one_apply] at h1
    exact smul_left_injective ℂ hv0 (by simpa using h1.symm)

omit [NumberField F] in
theorem exists_qj_mem_W {τ : F →+* ℂ} (hτ : ∀ y, conj (τ y) = τ y) : ∃ x : W τ, x.1.val = qj := by
  have hj0 : qj ≠ 0 := fun h ↦ by simpa using congrArg (fun a : ℍ ↦ a.imJ) h
  refine ⟨⟨Units.mk0 qj hj0, ?_, ?_⟩, rfl⟩
  · intro n
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨conj z, ?_⟩
      rw [Units.val_mul, Units.val_mul, hz, Units.val_inv_eq_inv_val, Units.val_mk0, qj_mul,
        mul_inv_cancel_right₀ hj0]
    · rintro ⟨z, hz⟩
      refine ⟨conj z, ?_⟩
      rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0] at hz
      have : n.val = qj⁻¹ * (z : ℍ) * qj := by
        rw [← hz]; simp [mul_assoc, hj0]
      rw [this, mul_assoc, ← Complex.conj_conj z, ← qj_mul, Complex.conj_conj,
        inv_mul_cancel_left₀ hj0]
  · rintro u ⟨y, hy⟩
    ext1
    rw [Units.val_mul, Units.val_mul, hy, Units.val_mk0, qj_mul, hτ]

omit [NumberField F] in
theorem sg_trivial {τ : F →+* ℂ} (a : Representation ℂ (W τ) (Fin 1 → ℂ)) (ha : ∀ x, a x = 1)
    (hτ : ∀ y, conj (τ y) = τ y) (c : ℂ) : sg a c = if c = 1 then ⊤ else ⊥ := by
  split_ifs with h
  · subst h
    simp [sg, ha, eigenspace_one_one]
  · obtain ⟨x, hx⟩ := exists_qj_mem_W hτ
    rw [eq_bot_iff]
    refine (iInf₂_le x hx).trans ?_
    rw [ha, le_bot_iff]
    ext v
    rw [Module.End.mem_eigenspace_iff, Module.End.one_apply, Submodule.mem_bot]
    refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
    by_contra hv0
    exact h (smul_left_injective ℂ hv0 (by simpa using hv.symm))

open scoped Classical in
omit [NumberField F] in
theorem overIrr_trivial {τ : F →+* ℂ} (a : Representation ℂ (W τ) (Fin 1 → ℂ)) (ha : ∀ x, a x = 1)
    (real : Prop) (hτ : real → ∀ y, conj (τ y) = τ y) (f : ℕ → ℂ → ℂ) (g h : ℤ → ℂ → ℂ) :
    overIrr a real f g h = if real then f 0 0 else h 0 0 := by
  classical
  rw [overIrr]
  split_ifs with hr
  · have h1 : ∀ p : Fin 2 × ℂ, p ≠ (0, 0) →
        f p.1 p.2 ^ Module.finrank ℂ ↥(wt a 0 p.2 ⊓ sg a ((-1) ^ p.1.val)) = 1 := by
      rintro ⟨e, u⟩ hp
      rw [wt_trivial a ha, sg_trivial a ha (hτ hr)]
      by_cases hu : u = 0
      · subst hu
        have he : e = 1 := by
          fin_cases e
          · exact absurd rfl hp
          · rfl
        subst he
        rw [ite_eq_right (c := (-1 : ℂ) ^ (1 : Fin 2).val = 1) (by norm_num), inf_bot_eq,
          finrank_bot, pow_zero]
      · rw [ite_eq_right (c := (0 : ℤ) = 0 ∧ u = 0) (fun h ↦ hu h.2), bot_inf_eq, finrank_bot,
          pow_zero]
    have h2 : ∀ p : ℤ × ℂ, ∏ᶠ (_ : 0 < p.1), g p.1 p.2 ^ Module.finrank ℂ ↥(wt a p.1 p.2) = 1 := by
      intro p
      rw [finprod_eq_if]
      split_ifs with hp
      · rw [wt_trivial a ha, ite_eq_right (fun h ↦ hp.ne' h.1), finrank_bot, pow_zero]
      · rfl
    rw [finprod_eq_single _ _ h1, finprod_eq_one_of_forall_eq_one h2, mul_one,
      wt_trivial a ha, sg_trivial a ha (hτ hr)]
    rw [ite_eq_left (c := (0 : ℤ) = 0 ∧ ((0 : Fin 2), (0 : ℂ)).2 = 0) ⟨rfl, rfl⟩,
      ite_eq_left (c := (-1 : ℂ) ^ ((0 : Fin 2), (0 : ℂ)).1.val = 1) (pow_zero _), inf_idem,
      finrank_top, Module.finrank_fin_fun, pow_one]
    rfl
  · have h1 : ∀ p : ℤ × ℂ, p ≠ (0, 0) → h p.1 p.2 ^ Module.finrank ℂ ↥(wt a p.1 p.2) = 1 := by
      rintro ⟨l, u⟩ hp
      rw [wt_trivial a ha, ite_eq_right (fun h ↦ hp (Prod.ext h.1 h.2)), finrank_bot, pow_zero]
    rw [finprod_eq_single _ _ h1, wt_trivial a ha,
      ite_eq_left (c := ((0 : ℤ), (0 : ℂ)).1 = 0 ∧ ((0 : ℤ), (0 : ℂ)).2 = 0) ⟨rfl, rfl⟩,
      finrank_top, Module.finrank_fin_fun, pow_one]

end arch

/-! ## The completed Euler product of the challenge -/

section global

open CompletedLFunctionResults (Aux InverseLocalLFactor₂ HasCompletedEulerProduct ArchLocalLFactorInv
  CompletedLDataExist)
open scoped ComplexConjugate

open scoped Classical in
/-- The inverse Gamma factor at an infinite place. -/
def gammaInv (w : InfinitePlace F) (s : ℂ) : ℂ :=
  if w.IsReal then (Complex.Gammaℝ s)⁻¹ else (Complex.Gammaℂ s)⁻¹

/-- The inverse local factor at an infinite place is `(Gammaℝ s)⁻¹` or `(Gammaℂ s)⁻¹`. -/
theorem infinite_factor (X : Aux F) (ψ : Fam F 1) (hψ : ψ.Gal 1) (w : InfinitePlace F) (s : ℂ) :
    InverseLocalLFactor₂ X ψ (.inr w) s = gammaInv w s := by
  show ArchLocalLFactorInv (ψ.inf (X.t w)) w.IsReal s = _
  have hreal : w.IsReal → ∀ y, conj (X.t w y) = X.t w y := by
    intro hw y
    have hw' : (InfinitePlace.mk (X.t w)).IsReal := (X.pl w).symm ▸ hw
    rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff] at hw'
    rw [← ComplexEmbedding.conjugate_coe_eq, hw']
  rw [ArchLocalLFactorInv, overIrr_trivial _ (inf_trivial ψ hψ _) _ hreal]
  simp [gammaInv]

/-- The completed Euler product of a family attached to the trivial character is the Dedekind zeta
function times `Gammaℝ s` for every real place and `Gammaℂ s` for every complex place. -/
theorem completed_eq (X : Aux F) (ψ : Fam F 1) (hψ : ψ.Gal 1) {s x : ℂ} (hs : 1 < s.re)
    (hx : HasCompletedEulerProduct X ψ s x) :
    x = dedekindZeta F s * ∏ w : InfinitePlace F, (gammaInv w s)⁻¹ := by
  have h1 : HasProd ((fun v ↦ (InverseLocalLFactor₂ X ψ v s)⁻¹) ∘ Sum.inl) (dedekindZeta F s) := by
    have := eulerProduct (K := F) hs
    refine this.congr_fun fun v ↦ ?_
    simp only [Function.comp_apply, finite_factor X ψ hψ]
  have h2 : HasProd ((fun v ↦ (InverseLocalLFactor₂ X ψ v s)⁻¹) ∘ Sum.inr)
      (∏ w : InfinitePlace F, (gammaInv w s)⁻¹) := by
    have := hasProd_fintype fun w : InfinitePlace F ↦ (gammaInv w s)⁻¹
    refine this.congr_fun fun w ↦ ?_
    simp only [Function.comp_apply, infinite_factor X ψ hψ]
  exact hx.unique (h1.sum h2)

omit [NumberField F] in
theorem invariants_one : Module.finrank ℂ (MainClauses.ArithmeticGeometry.Artin.invariants
    ((Units.coeHom _).comp (1 : Gal(AlgebraicClosure F/F) →* GL (Fin 1) ℂ))) = 1 := by
  have : MainClauses.ArithmeticGeometry.Artin.invariants
      ((Units.coeHom _).comp (1 : Gal(AlgebraicClosure F/F) →* GL (Fin 1) ℂ)) = ⊤ := by
    simp [MainClauses.ArithmeticGeometry.Artin.invariants]
  rw [this, finrank_top, Module.finrank_fin_fun]

theorem pol_edge (s : ℂ) : CompletedLFunctionResults.pol
    (CompletedLFunctionResults.edge (Multiset.replicate 1 0)) s = s * (s - 1) := by
  simp [CompletedLFunctionResults.pol, CompletedLFunctionResults.edge]

/-- **The content of the clause.** `StrongArtin` for the trivial character, with an additive
character and a dual family from `CompletedLDataExist`, gives an entire function that agrees with
`s (s - 1) ζ_K(s) Γ_ℝ(s)^r₁ Γ_ℂ(s)^r₂` for `1 < re s` and vanishes only on `re s = 1 / 2`. -/
theorem core {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}
    (SA : StrongArtin ε rec F) (LD : CompletedLDataExist) :
    ∃ E₁ : ℂ → ℂ, Differentiable ℂ E₁ ∧
      (∀ s : ℂ, 1 < s.re →
        E₁ s = s * (s - 1) * (dedekindZeta F s * ∏ w : InfinitePlace F, (gammaInv w s)⁻¹)) ∧
      ∀ s : ℂ, E₁ s = 0 → s.re = 1 / 2 := by
  obtain ⟨⟨ψ, hψ⟩, H⟩ := (SA 1).1 1 continuous_const
  have R := (H ψ hψ).2.2.2 one_pos
  rw [invariants_one] at R
  obtain ⟨X, -⟩ := (LD F).1 1
  obtain ⟨ψ', hψ'⟩ := (LD F).2.1 1 ψ
  obtain ⟨E₁, E₁', dE₁, -, -, -, hE₁, -⟩ := R.1 X ψ' hψ'
  refine ⟨E₁, dE₁, fun s hs ↦ ?_, ?_⟩
  · obtain ⟨x, x', hx, -, hE, -⟩ := hE₁ s hs
    rw [hE, pol_edge, completed_eq X ψ hψ hs hx]
  · refine (R.2.2 X E₁ dE₁ fun s hs ↦ ?_).2
    obtain ⟨x, x', hx, -, hE, -⟩ := hE₁ s hs
    exact ⟨x, hx, hE⟩

end global

/-! ## From the completed function to the Dedekind zeta function (Mathlib only) -/

section analysis

open Complex

theorem Gammaℂ_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos hs)
  simp [Real.pi_ne_zero]

omit [NumberField F] in
theorem gammaInv_ne_zero (w : InfinitePlace F) {s : ℂ} (hs : 0 < s.re) : gammaInv w s ≠ 0 := by
  rw [gammaInv]
  split_ifs
  · exact inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs)
  · exact inv_ne_zero (Gammaℂ_ne_zero_of_re_pos hs)

omit [NumberField F] in
theorem differentiable_gammaInv (w : InfinitePlace F) : Differentiable ℂ (gammaInv w) := by
  unfold gammaInv
  split_ifs
  · exact differentiable_Gammaℝ_inv
  · exact differentiable_Gammaℂ_inv

open scoped Classical in
/-- `gammaInv w s / s`, as an entire function. -/
def gammaInvDiv (w : InfinitePlace F) (s : ℂ) : ℂ :=
  if w.IsReal then (Gammaℝ (s + 2))⁻¹ / (2 * Real.pi) else (Gammaℂ (s + 1))⁻¹ / (2 * Real.pi)

omit [NumberField F] in
theorem differentiable_gammaInvDiv (w : InfinitePlace F) : Differentiable ℂ (gammaInvDiv w) := by
  unfold gammaInvDiv
  split_ifs
  · exact (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 2)).div_const _
  · exact (differentiable_Gammaℂ_inv.comp (differentiable_id.add_const 1)).div_const _

omit [NumberField F] in
theorem mul_gammaInvDiv (w : InfinitePlace F) {s : ℂ} (hs : s ≠ 0) :
    s * gammaInvDiv w s = gammaInv w s := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [gammaInvDiv, gammaInv]
  split_ifs
  · rw [Gammaℝ_add_two hs]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    generalize (Gammaℝ s)⁻¹ = x
    field_simp
  · rw [Gammaℂ_add_one hs]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    generalize (Gammaℂ s)⁻¹ = x
    field_simp

variable (F) in
/-- The Riemann hypothesis for every entire continuation of `(s - 1) ζ_F(s)`, given an entire
continuation of the completed function with all its zeros on the critical line. -/
theorem riemann_of_completed {E₁ : ℂ → ℂ} (dE₁ : Differentiable ℂ E₁)
    (hE₁ : ∀ s : ℂ, 1 < s.re →
      E₁ s = s * (s - 1) * (dedekindZeta F s * ∏ w : InfinitePlace F, (gammaInv w s)⁻¹))
    (zeros : ∀ s : ℂ, E₁ s = 0 → s.re = 1 / 2) (E : ℂ → ℂ) (entire : Differentiable ℂ E)
    (continuation : ∀ s : ℂ, 1 < s.re → E s = (s - 1) * dedekindZeta F s)
    (s : ℂ) (pos : 0 < s.re) (zero : E s = 0) : s.re = 1 / 2 := by
  have dG : Differentiable ℂ fun s ↦ ∏ w : InfinitePlace F, gammaInv w s :=
    Differentiable.fun_finsetProd fun w _ ↦ differentiable_gammaInv w
  have key : (fun s ↦ s * E s) = fun s ↦ E₁ s * ∏ w : InfinitePlace F, gammaInv w s := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := 2)
      (fun z _ ↦ (differentiable_id.mul entire).analyticAt z)
      (fun z _ ↦ (dE₁.mul dG).analyticAt z) ?_
    have : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
    filter_upwards [this] with z hz
    have hz0 : 0 < z.re := zero_lt_one.trans hz
    have hne : ∏ w : InfinitePlace F, gammaInv w z ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun w _ ↦ gammaInv_ne_zero w hz0
    simp only [hE₁ z hz, continuation z hz, Finset.prod_inv_distrib]
    field_simp
  have h := congrFun key s
  simp only [zero, mul_zero] at h
  have hne : ∏ w : InfinitePlace F, gammaInv w s ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w _ ↦ gammaInv_ne_zero w pos
  exact zeros s ((mul_eq_zero.1 h.symm).resolve_right hne)

variable (F) in
/-- Existence of the entire continuation of `(s - 1) ζ_F(s)`, from one of the completed function. -/
theorem exists_of_completed {E₁ : ℂ → ℂ} (dE₁ : Differentiable ℂ E₁)
    (hE₁ : ∀ s : ℂ, 1 < s.re →
      E₁ s = s * (s - 1) * (dedekindZeta F s * ∏ w : InfinitePlace F, (gammaInv w s)⁻¹)) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ s : ℂ, 1 < s.re → E s = (s - 1) * dedekindZeta F s := by
  classical
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  refine ⟨fun s ↦ E₁ s * (gammaInvDiv w₀ s * ∏ w ∈ Finset.univ.erase w₀, gammaInv w s),
    dE₁.mul ((differentiable_gammaInvDiv w₀).mul
      (Differentiable.fun_finsetProd fun w _ ↦ differentiable_gammaInv w)), fun s hs ↦ ?_⟩
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hs' : s ≠ 0 := fun h ↦ by simp [h] at hs0
  have hne : ∏ w : InfinitePlace F, gammaInv w s ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w _ ↦ gammaInv_ne_zero w hs0
  have hprod : s * (gammaInvDiv w₀ s * ∏ w ∈ Finset.univ.erase w₀, gammaInv w s) =
      ∏ w : InfinitePlace F, gammaInv w s := by
    rw [← mul_assoc, mul_gammaInvDiv w₀ hs', Finset.mul_prod_erase _ (fun w ↦ gammaInv w s) (Finset.mem_univ w₀)]
  refine mul_left_cancel₀ hs' ?_
  show s * (E₁ s * (gammaInvDiv w₀ s * ∏ w ∈ Finset.univ.erase w₀, gammaInv w s)) = _
  rw [mul_left_comm, hprod, hE₁ s hs, Finset.prod_inv_distrib]
  field_simp

end analysis

/-! ## The implication, with explicit hypotheses -/

open CompletedLFunctionResults (CompletedLDataExist) in
set_option linter.unusedVariables false in
/-- `Model.StrongArtin` over `K` implies the Riemann hypothesis for every entire continuation of
`(s - 1) ζ_K(s)`. No `Results.*` theorem is used. -/
theorem riemann_of_strongArtin {ε : LocalCorrespondence.EpsilonFactorFunction}
    {rec : LocalCorrespondence.Rec} (K : Type) [Field K] [NumberField K]
    (SA : StrongArtin ε rec K) (LD : CompletedLDataExist) (E : ℂ → ℂ)
    (entire : Differentiable ℂ E)
    (continuation : ∀ s : ℂ, 1 < s.re → E s = (s - 1) * dedekindZeta K s)
    (s : ℂ) (pos : 0 < s.re) (lt_one : s.re < 1) (zero : E s = 0) : s.re = 1 / 2 := by
  obtain ⟨E₁, dE₁, hE₁, zeros⟩ := core (F := K) SA LD
  exact riemann_of_completed K dE₁ hE₁ zeros E entire continuation s pos zero

open CompletedLFunctionResults (CompletedLDataExist) in
/-- `Model.StrongArtin` over `K` implies that `(s - 1) ζ_K(s)` has an entire continuation, all of
whose zeros in the critical strip lie on the critical line. No `Results.*` theorem is used. -/
theorem exists_of_strongArtin {ε : LocalCorrespondence.EpsilonFactorFunction}
    {rec : LocalCorrespondence.Rec} (K : Type) [Field K] [NumberField K]
    (SA : StrongArtin ε rec K) (LD : CompletedLDataExist) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧
      (∀ s : ℂ, 1 < s.re → E s = (s - 1) * dedekindZeta K s) ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → E s = 0 → s.re = 1 / 2 := by
  obtain ⟨E₁, dE₁, hE₁, zeros⟩ := core (F := K) SA LD
  obtain ⟨E, dE, hE⟩ := exists_of_completed K dE₁ hE₁
  exact ⟨E, dE, hE, fun s pos _ zero ↦ riemann_of_completed K dE₁ hE₁ zeros E dE hE s pos zero⟩

end DZ

/-! ## The theorems -/

/-- The Riemann hypothesis for the Dedekind zeta function of a number field: `(s - 1) ζ_K(s)` has an
entire continuation whose zeros in the critical strip lie on the critical line. -/
theorem dedekindZeta_riemann_hypothesis (K : Type) [Field K] [NumberField K] :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧
      (∀ s : ℂ, 1 < s.re → E s = (s - 1) * NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → E s = 0 → s.re = 1 / 2 := by
  obtain ⟨a, ε, rec, h⟩ := Results.words.2.1.2.2.1
  exact DZ.exists_of_strongArtin K (Results.base_change_induction_strong_artin.1 a ε rec h K).2
    Results.words.2.2.1

/-- The same for every entire continuation. -/
theorem dedekindZeta_riemann_hypothesis' (K : Type) [Field K] [NumberField K] (E : ℂ → ℂ)
    (entire : Differentiable ℂ E)
    (continuation : ∀ s : ℂ, 1 < s.re → E s = (s - 1) * NumberField.dedekindZeta K s)
    (s : ℂ) (pos : 0 < s.re) (lt_one : s.re < 1) (zero : E s = 0) : s.re = 1 / 2 := by
  obtain ⟨a, ε, rec, h⟩ := Results.words.2.1.2.2.1
  exact DZ.riemann_of_strongArtin K
    (Results.base_change_induction_strong_artin.1 a ε rec h K).2 Results.words.2.2.1 E entire
    continuation s pos lt_one zero

#print axioms DZ.eulerProduct
#print axioms DZ.finite_factor
#print axioms DZ.infinite_factor
#print axioms DZ.core
#print axioms DZ.riemann_of_strongArtin
#print axioms DZ.exists_of_strongArtin
#print axioms dedekindZeta_riemann_hypothesis
#print axioms dedekindZeta_riemann_hypothesis'
