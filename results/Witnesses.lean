import Challenge

/-!
# Non-vacuity witnesses for `MainClauses.ArithmeticGeometry.Model.AdicReciprocity`

* `geometric_one`: the trivial representation is `Geometric`, proved from the definition.
* `exists_isobaric_algebraic`: an `Isobaric` and `Algebraic` family exists over every number field
  and in every rank. This one uses `Results.base_change_induction_strong_artin` (clause
  `Model.StrongArtin`).
* `exists_not_algebraic`: `Algebraic` is not automatic; proved from the definition.
* `exists_matching_one`: the trivial representation is matched by such a family. This one uses the
  reciprocity clause itself (`Results.automorphic_to_galois`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- See `Anchors.lean`: global instances of the challenge that compete with Mathlib's. -/
attribute [-instance] GeneralLinearForms.RamanujanBridge.ofRing
attribute [-instance] GeneralLinearForms.RamanujanBridge.Ops.toAdd
  GeneralLinearForms.RamanujanBridge.Ops.toMul GeneralLinearForms.RamanujanBridge.Ops.toNeg
  GeneralLinearForms.RamanujanBridge.Ops.toOne GeneralLinearForms.RamanujanBridge.Ops.toZero
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.ofGroup
attribute [-instance] TotallyRealModularity.FontaineLaffaille.h.instNeZeroNat_functoriality

noncomputable section

namespace Witnesses

open MainClauses.ArithmeticGeometry.Model
open AutomorphicRepresentation (Rep Fam)
open NumberField TensorProduct

/-! ## The Galois side

`Geometric` contains `FontaineMazurTheory.IsDeRham`, whose definition uses two facts that the
challenge file states with `sorry` as instances. They are proved here, so `geometric_one` rests on
nothing unproved: its `sorryAx` comes from these two instances only, and any two proofs of a
proposition are equal. -/

/-- `FontaineMazurTheory.charP_residueField_padicInt`. -/
theorem charP_residueField (ℓ : ℕ) [Fact ℓ.Prime] :
    CharP (IsLocalRing.ResidueField ℤ_[ℓ]) ℓ := by
  rw [CharP.charP_iff_prime_eq_zero Fact.out, ← map_natCast (IsLocalRing.residue ℤ_[ℓ]),
    IsLocalRing.residue_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self _

/-- The case of
`PeriodRingTheory.instFactNotIsUnitAlgClosureIntegersCastOfIsFractionRingOfCharPResidueField` that
`IsDeRham` uses. -/
theorem not_isUnit_integralClosure (ℓ : ℕ) [Fact ℓ.Prime] :
    Fact (¬ IsUnit (ℓ : PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ])) := by
  constructor
  intro h
  obtain ⟨u, hu⟩ := h.exists_right_inv
  have hu' : (ℓ : AlgebraicClosure ℚ_[ℓ]) * (u : AlgebraicClosure ℚ_[ℓ]) = 1 := by
    simpa using congrArg Subtype.val hu
  have hℓ : (ℓ : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  have hinv : (u : AlgebraicClosure ℚ_[ℓ]) = algebraMap ℚ_[ℓ] _ (ℓ : ℚ_[ℓ])⁻¹ := by
    rw [map_inv₀, map_natCast]
    exact eq_inv_of_mul_eq_one_right hu'
  have hint : IsIntegral ℤ_[ℓ] ((ℓ : ℚ_[ℓ])⁻¹) := by
    have := u.2
    rw [mem_integralClosure_iff, hinv] at this
    exact isIntegral_algebraMap_iff.1 this
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine PadicInt.p_nonunit (p := ℓ) (IsUnit.of_mul_eq_one y ?_)
  apply (IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ])
  rw [map_mul, hy, map_natCast, map_one, mul_inv_cancel₀ hℓ]

/-- The trivial representation of any dimension satisfies `Geometric`. No `Results.*` theorem is
used. -/
theorem geometric_one (F : Type) [Field F] (ℓ r : ℕ) [Fact ℓ.Prime] :
    Geometric (1 : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) where
  continuous := continuous_const
  ramified := by simp
  deRham := by
    intro e
    rw [eq_top_iff]
    rintro d -
    induction d using TensorProduct.inductionOn with
    | add x y hx hy => exact add_mem hx hy
    | tmul b v =>
      have key : b ⊗ₜ[ℚ_[ℓ]] v = b • ((1 : FontaineMazurTheory.DeRhamPeriods ℓ) ⊗ₜ[ℚ_[ℓ]] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [key]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      intro g σ φ _ _
      simp

/-! ## The automorphic side

`Fam` refers to the instance `LocalCorrespondence.instNumberFieldF`, stated with `sorry` in the
challenge file; it is a field of the structure. -/

theorem numberField_LF (x : LocalCorrespondence.LF) : NumberField x.F := x.nf

theorem isobaric_mono (rec : LocalCorrespondence.Rec) {F : Type} [Field F] [NumberField F] {n : ℕ}
    (ψ : Fam F n) {u u' : Set ℝ} (h : u ⊆ u') : Isobaric rec ψ u → Isobaric rec ψ u' := by
  rintro ⟨r, m, σ, x, e, P, h₁, h₂, h₃⟩
  exact ⟨r, m, σ, x, e, P, h₁, fun i => h (h₂ i), h₃⟩

section

open ArchimedeanLanglandsParameter
open scoped Quaternion

/-! Every nonzero complex number lies in `W τ`, and a quasi-character that is trivial on `ℂˣ` has
both parameters zero. -/

theorem exists_mem_W {F : Type} [Field F] (τ : F →+* ℂ) (z : ℂ) (hz : z ≠ 0) :
    ∃ x : W τ, x.1.val = z := by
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

/-- `exp (c s) = 1` for all real `s` forces `c = 0`. -/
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

/-- A family whose archimedean components are trivial on `ℂˣ` is `Algebraic`. -/
theorem algebraic_of_trivial_on_units {F : Type} [Field F] [NumberField F] {n : ℕ} (ψ : Fam F n)
    (h : ∀ τ (x : W τ) (z : ℂ), x.1.val = z → ψ.inf τ x = 1) : Algebraic ψ := by
  intro τ l u hne
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have key : ∀ z : ℂ, z ≠ 0 → complexQuasiCharacter l u z = 1 := by
    intro z hz
    obtain ⟨x, hx⟩ := exists_mem_W τ z hz
    simp only [CompletedLFunctionResults.wt, Submodule.mem_iInf] at hv
    have h1 := Module.End.mem_eigenspace_iff.1 (hv x z hx)
    rw [h τ x z hx, Module.End.one_apply] at h1
    exact smul_left_injective ℂ hv0 (by simpa using h1.symm)
  obtain ⟨rfl, rfl⟩ := quasiCharacter_eq_one key
  exact ⟨0, by simp⟩

/-- `Algebraic` can fail: scale by `‖x‖ ^ (2 / 3)` at every archimedean place. No `Results.*`
theorem is used. -/
theorem exists_not_algebraic (F : Type) [Field F] [NumberField F] (n : ℕ) (hn : 0 < n) :
    ∃ ψ : Fam F n, ¬ Algebraic ψ := by
  let ψ : Fam F n :=
    { fin := fun v =>
        { ρ := 1
          N := 0
          smooth := by simp
          nil := IsNilpotent.zero
          rel := by simp
          ss := fun w => by
            rw [MonoidHom.one_apply, Matrix.mulVecLin_one]
            exact Module.End.isSemisimple_id }
      inf := fun τ => tw (1 / 3) (Representation.trivial ℂ (W τ) (Fin n → ℂ)) }
  refine ⟨ψ, fun h => ?_⟩
  obtain ⟨τ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hv : (fun _ => 1 : Fin n → ℂ) ∈ CompletedLFunctionResults.wt (ψ.inf τ) 0 (1 / 3 : ℂ) := by
    simp only [CompletedLFunctionResults.wt, Submodule.mem_iInf]
    intro x z hx
    rw [Module.End.mem_eigenspace_iff]
    have hnorm : ‖x.1.val‖ = ‖z‖ := by
      rw [hx, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq ‖(z : ℍ)‖,
        ← Quaternion.normSq_eq_norm_mul_self, Complex.sq_norm]
      simp [Quaternion.normSq_def', Complex.normSq_apply, sq]
    have hx' : ψ.inf τ x (fun _ => 1) =
        ((‖x.1.val‖ ^ (2 * (1 / 3 : ℝ)) : ℝ) : ℂ) • (fun _ => 1 : Fin n → ℂ) := rfl
    rw [hx', hnorm, complexQuasiCharacter, zpow_zero, one_mul,
      Complex.ofReal_cpow (norm_nonneg _)]
    push_cast
    rfl
  obtain ⟨p, hp⟩ := h τ 0 (1 / 3) fun h0 => by
    rw [h0, Submodule.mem_bot] at hv
    exact one_ne_zero (congrFun hv ⟨0, hn⟩)
  have h3 : (3 * p : ℤ) = 1 := by
    have : (3 : ℂ) * p = 1 := by rw [← hp]; norm_num
    exact_mod_cast this
  omega

end

/-- Local Langlands data, over which the reciprocity clause is quantified, exist. -/
theorem exists_data : ∃ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec :=
  Results.words.2.1.2.2.1

/-- For all local Langlands data there is an `Isobaric` and `Algebraic` family in every rank: the
one that `Model.StrongArtin` attaches to the trivial complex representation. -/
theorem exists_isobaric_algebraic {a ε rec} (h : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (F : Type) [Field F] [NumberField F] (n : ℕ) :
    ∃ ψ : Fam F n, Isobaric rec ψ .univ ∧ Algebraic ψ := by
  have H := (Results.base_change_induction_strong_artin.1 a ε rec h F).2 n
  obtain ⟨⟨ψ, hψ⟩, H₁⟩ := H.1 1 continuous_const
  have iso := (H₁ ψ hψ).1
  exact ⟨ψ, isobaric_mono rec ψ (Set.subset_univ _) iso,
    algebraic_of_trivial_on_units ψ ((H.2 ψ iso).1 ⟨1, hψ, continuous_const⟩)⟩

/-! ## A matched pair -/

theorem isSemisimple_one {G E : Type} [Group G] [Field E] (n : ℕ) :
    MainClauses.ArithmeticGeometry.IsSemisimple (1 : G →* GL (Fin n) E) := by
  intro V _
  obtain ⟨V', hV'⟩ := Submodule.exists_isCompl V
  exact ⟨V', fun g v hv => by simpa using hv, hV'⟩

/-- The reciprocity clause applied to the trivial representation: some algebraic isobaric family
matches it. -/
theorem exists_matching_one {a ε rec} (h : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    (F : Type) [Field F] [NumberField F] (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) :
    ∃ ψ : Fam F r, Isobaric rec ψ .univ ∧ Algebraic ψ ∧
      Matching ι (1 : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) ψ := by
  have R := Results.automorphic_to_galois.1 a ε rec h F ℓ r ι
  obtain ⟨ψ, hψ, hm⟩ := R.automorphic 1 (geometric_one F ℓ r) (isSemisimple_one r)
  exact ⟨ψ, hψ, (R.cuspidal 1 ψ (geometric_one F ℓ r) (isSemisimple_one r) hψ hm).1, hm⟩

end Witnesses

#print axioms Witnesses.charP_residueField
#print axioms Witnesses.not_isUnit_integralClosure
#print axioms Witnesses.numberField_LF
#print axioms Witnesses.geometric_one
#print axioms Witnesses.algebraic_of_trivial_on_units
#print axioms Witnesses.exists_not_algebraic
#print axioms Witnesses.exists_data
#print axioms Witnesses.exists_isobaric_algebraic
#print axioms Witnesses.exists_matching_one
