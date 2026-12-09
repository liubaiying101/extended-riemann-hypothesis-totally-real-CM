module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
public import Lib.HilbertModularForms.Silliman.Dyadic.DiagRestrictForm
import Lib.BrumerStark.GroupRingForms.Conductor
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23Props
import Lib.HilbertModularForms.Silliman.CPkWitnessHelper
import Lib.HilbertModularForms.Silliman.ConductorConverse
import Lib.HilbertModularForms.Silliman.CuspHelper
import Lib.HilbertModularForms.Silliman.DVRRoots
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSixBridgeResult
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1Bridge
import Lib.HilbertModularForms.Silliman.Dyadic.CurvePrimeContradiction
import Lib.HilbertModularForms.Silliman.Dyadic.CuspPrimeEqLevelTwo
import Lib.HilbertModularForms.Silliman.Dyadic.DiagQExpansion
import Lib.HilbertModularForms.Silliman.Dyadic.DyadicD2Action
import Lib.HilbertModularForms.Silliman.Dyadic.DyadicD2Lambda
import Lib.HilbertModularForms.Silliman.Dyadic.DyadicDiamondSlash
import Lib.HilbertModularForms.Silliman.Dyadic.DyadicLambdaGood
import Lib.HilbertModularForms.Silliman.Dyadic.DyadicU2Descent
import Lib.HilbertModularForms.Silliman.DyadicDegenerate
import Lib.HilbertModularForms.Silliman.W1PUnramHelper
import TauCeti.RingTheory.Coherent.Basic

/-!
# Direct Proof of `DyadicPowerTwoProp`

Combines the `D₂`-invariant `λ/c` functional (`exists_invariant_dvr_functional`), the nebentypus
of the diagonal restrictions under `Γ₀(2^b) ∩ Γ₁(M')` (`exists_dyadic_diamond_slash`), the
`ϖ`-goodness of `λ`-combinations (`isGood_sum_smul_of_lambda`), the descent to level `2 M'`
(`exists_gamma1_two_descent`), the `f⁶ / E₆^g` comparison (`modularRatioSix_bridge`), the cusp-prime
equality at level `2 M'` (`cusp_primes_eq_levelTwo`) and `contradiction_of_cusp_prime_eq`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

open Complex CongruenceSubgroup Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing IsLocalRing ModularForm NumberField TauCeti.GlobalNumberFields
  TauCeti.ClassFieldTheory UpperHalfPlane Lib.BrumerStark Lib.HilbertModularForms
  Lib.HilbertModularForms.Silliman
open scoped Matrix MatrixGroups MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors NumberField
  IsMulCommutative Topology

/-- **`DyadicPowerTwoProp` (BS2 Lemma 5.0), unconditionally.** -/
theorem dyadicPowerTwo_unconditional : Lib.BrumerStark.DyadicPowerTwoProp := by
  classical
  intro F H _ _ _ _ _ _ _ _ D Θ_sharp hΘ
  by_cases hτ : D.τ = 1
  · exact dyadicPowerTwo_of_tau_eq_one D hτ Θ_sharp
  obtain ⟨P, hP⟩ := exists_polarizationData_t_one (F := F)
  obtain ⟨𝔠, hadm, h𝔠_iff⟩ := exists_admissible_modulus_exact D.S D.hS_ram
  have h𝔠 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔠.1 → v ∈ D.S := fun v hv ↦ (h𝔠_iff v).mp hv
  have hS_supp : (narrowRayModulus 𝔠).support = D.S := by
    ext v; rw [Modulus.mem_support_iff]; exact h𝔠_iff v
  have h𝔠_p : ∀ v ∈ (narrowRayModulus 𝔠).support, (2 : 𝓞 F) ∈ v.asIdeal := fun v hv ↦
    D.hS_two v (hS_supp ▸ hv)
  have hT_p : ∀ v ∈ D.T, (2 : 𝓞 F) ∉ v.asIdeal := fun v hv h2 ↦
    Finset.disjoint_left.mp D.hST (D.hS_all v h2) hv
  set 𝔫 := wkLevel 𝔠 D.T ∅ .one
  have hpPart_𝔫 : pPartIdeal 2 𝔫 = 𝔠 := (pPartIdeal_wkLevel_eq 2 h𝔠_p hT_p).2
  have hT_ne : D.T.Nonempty := nonempty_of_noRootsOfUnityCongOne D.hT_cond1
  have hdiv : 𝔠.1 ∣ 𝔫.1 := dvd_mul_right 𝔠.1 (prodIdeal D.T).1
  have h𝔠_ne1 : 𝔠 ≠ 1 := (dyadicData_dvd_conductor_iff_of_tau_ne_one D hτ hadm h𝔠).2
  have h𝔫 : 𝔫 ≠ 1 := fun h1 ↦ h𝔠_ne1 <| ideal0_eq_one_of_forall_not_dvd fun v hv ↦ by
    have hd := hv.trans hdiv
    rw [h1, Submonoid.coe_one, Ideal.one_eq_top] at hd
    exact v.isPrime.ne_top (top_unique (Ideal.le_of_dvd hd))
  obtain ⟨b, M', hb, hM'5, hM'odd, hN_dvd, h𝒜_unram, h𝒜_notInf⟩ :=
    exists_diag_level_and_cusp P hP h𝔠_p hT_p hT_ne
  let N : ℕ := 2 ^ b * M'
  have hN_pos : 0 < N := mul_pos (pow_pos (by decide) b) (by omega)
  have : NeZero N := ⟨hN_pos.ne'⟩
  let mRoot : ℕ := Nat.card (H ≃ₐ[F] H) * N
  have hmRoot_pos : 0 < mRoot := mul_pos Nat.card_pos hN_pos
  obtain ⟨O', _, _, _, _, _, _, _, _, ξ, hξ⟩ :=
    exists_finite_dvr_adjoin_roots (p := 2) ℤ_[2] hmRoot_pos
  have hω : IsPrimitiveRoot (ξ ^ N) (Nat.card (H ≃ₐ[F] H)) := by
    have := hξ.pow_of_dvd hN_pos.ne' (dvd_mul_left _ _)
    rwa [Nat.mul_div_cancel _ hN_pos] at this
  have hζN : IsPrimitiveRoot (ξ ^ Nat.card (H ≃ₐ[F] H)) N := by
    have := hξ.pow_of_dvd (Nat.card_pos (α := H ≃ₐ[F] H)).ne' (dvd_mul_right _ _)
    rwa [Nat.mul_div_cancel_left _ (Nat.card_pos (α := H ≃ₐ[F] H))] at this
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O'
  have : IsAdicComplete (maximalIdeal O') O' :=
    isAdicComplete_maximalIdeal_of_finite_padicInt (p := 2) O'
  obtain ⟨ζ, hζ, ιK, _, _⟩ :=
    exists_canonical_embedding_with_primRoot (p := 2) O' hN_pos hζN
  let R₁ := dyadicHiRingOver F H O' D.τ
  let K := FractionRing O'
  let Φ : R₁ →ₐ[O'] (dyadicHiChars D O' → K) := dyadicHiJointEvalK D O'
  have hΦ_inj : Function.Injective Φ := dyadicHiJointEvalK_injective D O' hω
  let B₁ : Submodule O' (dyadicHiChars D O' → K) := LinearMap.range Φ.toLinearMap
  let xK : dyadicHiChars D O' → K :=
    fun χ ↦ Φ (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₁ Θ_sharp) χ /
      (2 : K) ^ Module.finrank ℚ F
  have hxK_in_B₁ : xK ∈ B₁ := by
    by_contra hnot
    let ψR : NarrowRayClassGroup 𝔠 →* R₁ˣ := canonicalHMFChar hadm R₁
    let ιO : O' →+* ℂ := ιK.comp (algebraMap O' K)
    let evK (χ : dyadicHiChars D O') : R₁ →+* K := (Pi.evalRingHom _ χ).comp Φ.toRingHom
    let χC (χ : dyadicHiChars D O') : (H ≃ₐ[F] H) →* ℂˣ :=
      (Units.map ιO.toMonoidHom).comp χ.1
    have hχC_odd (χ : dyadicHiChars D O') : χC χ (cmConjAut F H) = -1 :=
      Units.ext <| by simp [χC, χ.2.1]
    let ψC (χ : dyadicHiChars D O') : NarrowRayClassGroup 𝔠 →* ℂˣ :=
      (χC χ).comp (rayClassArtinMap (narrowRayModulus 𝔠) hadm)
    have hψC_odd (χ : dyadicHiChars D O') : IsTotallyOddChar (ψC χ) :=
      isTotallyOddChar_of_artin hadm (hχC_odd χ)
    have hhas (χ : dyadicHiChars D O') : HasEisensteinVariant P 1 𝔠 ∅ (ψC χ) .one :=
      eisensteinConstTerm.hasEisenstein F P 1 le_rfl 𝔠 1 (ψC χ) 1
        (fun w ↦ by rw [hψC_odd χ w]; simp [charSign, map_one]) (by omega)
    let Wχ (χ : dyadicHiChars D O') : AdelicFn F := analyticWk P 1 𝔠 D.T ∅ (ψC χ) .one
    have hWχ_char (χ : dyadicHiChars D O') :
        Wχ χ ∈ ModularFormsChar 1 𝔫 (wkChar 𝔠 D.T ∅ .one (ψC χ)) :=
      analyticWk_mem_char P 1 𝔠 D.T ∅ (ψC χ) .one (hhas χ)
    have hWχ_mem (χ : dyadicHiChars D O') : Wχ χ ∈ ModularForms 1 (K1 𝔫) :=
      ModularFormsChar_le 1 𝔫 _ (hWχ_char χ)
    let g : ℕ := Module.finrank ℚ F
    have hg_pos : 1 ≤ g := Module.finrank_pos
    let Fχ (χ : dyadicHiChars D O') : ModularForm (Gamma1 N) (g : ℤ) :=
      ModularForm.mcast (mul_one (g : ℤ)) (diagRestrictForm P hP hN_dvd (hWχ_mem χ)) rfl
    let _ := Fintype.ofFinite (dyadicHiChars D O')
    have hq_diag (χ : dyadicHiChars D O') :=
      diagRestrictForm_qExpansion P hP hN_dvd (hWχ_mem χ)
    have hconst_χ (χ : dyadicHiChars D O') : (qExp P 1 (Wχ χ)).const 1 = ιK (xK χ) := by
      have hθ : ιK (evK χ (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₁ Θ_sharp)) =
          smoothedLValueT F H D.S D.T (χC χ) := by
        rw [← hΘ (χC χ)]
        change ιO (dyadicHiEval D O' χ (algebraMap _ R₁ Θ_sharp)) = _
        rw [dyadicHiEval_algebraMap, map_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ by simp [χC]
      rw [← normConstTerm_stdInftyCuspRep P (hWχ_mem χ) 1,
        analyticWk_constTerm_pUnram_general eisensteinConstTerm P 2 (ψC χ) (hψC_odd χ)
          h𝔠_p h𝔠_ne1 hT_p _ (stdInftyCusp_mem_CuspPUnram P 2 𝔫 1),
        show deltaCInfty P 𝔫 𝔫 (stdInftyCuspRep 1) = 1 from
          ite_eq_left (stdInftyCusp_mem_CInftySet P 𝔫 𝔫 1),
        evalSignedChar_stdInftyCuspRep, one_mul, one_mul, hS_supp,
        eisensteinConstTerm.rayCharLValueST_eq_smoothedLValueT F H 𝔠 hadm D.S D.T (χC χ),
        ← hθ]
      simp only [xK, map_div₀, map_pow, map_ofNat]
      rfl
    have hcoeff_χ (χ : dyadicHiChars D O') (𝔪 : (Ideal (𝓞 F))⁰) :
        (qExp P 1 (Wχ χ)).coeff 𝔪 = ιK (evK χ (wkCoeff 1 𝔠 D.T ∅ ψR .one 𝔪)) := by
      change (qExp P 1 (analyticWk P 1 𝔠 D.T ∅ (ψC χ) .one)).coeff 𝔪 = _
      rw [qExp_coeff_analyticWk P 1 𝔠 D.T ∅ (ψC χ) .one (hhas χ)]
      have hψ_eq : (Units.map ιK.toMonoidHom).comp ((Units.map (evK χ).toMonoidHom).comp ψR) =
          ψC χ := MonoidHom.ext fun a ↦ Units.ext <| by
        change ιK (algebraMap O' K (dyadicHiEval D O' χ (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₁
          (MonoidAlgebra.single (rayClassArtinMap (narrowRayModulus 𝔠) hadm a) 1)))) = _
        rw [dyadicHiEval_single, Int.cast_one, one_mul]; rfl
      rw [← hψ_eq, ← wkCoeff_map ιK, ← wkCoeff_map (evK χ)]
    have : NeZero M' := ⟨by omega⟩
    -- the `D₂`-invariant functional
    obtain ⟨δ, hδ⟩ := exists_dyadic_diamond_slash (T := D.T) P hP h𝔠_p hb hM'odd hN_dvd
    let ρ : (ZMod (2 ^ b))ˣ →* (H ≃ₐ[F] H) := (rayClassArtinMap (narrowRayModulus 𝔠) hadm).comp δ
    have := finite_residueField_of_padic O'
    have := charP_two_residueField_of_padic O'
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Module.Finite O' B₁ := by
      have : Module.Finite ℤ_[2] R₁ := moduleFinite_dyadicHiRingOver_padicInt O' D.τ
      have : Module.Finite O' R₁ := Module.Finite.of_restrictScalars_finite ℤ_[2] O' R₁
      exact Module.Finite.range Φ.toLinearMap
    have htors : ∃ r : O', r ≠ 0 ∧ (algebraMap O' K r) • xK ∈ B₁ := by
      have h2O : (2 : O') ^ Module.finrank ℚ F ≠ 0 := by
        have h2 : (2 : O') ≠ 0 := fun h0 ↦ (by norm_num : (2 : ℤ_[2]) ≠ 0)
          (Ribet.algebraMap_padicInt_injective_of_dvr (O := O') (by rw [map_ofNat, map_zero]; exact h0))
        exact pow_ne_zero _ h2
      have h2K : (2 : K) ^ Module.finrank ℚ F ≠ 0 := fun h0 ↦
        h2O (IsFractionRing.injective O' K (by simpa [map_pow, map_ofNat] using h0))
      refine ⟨(2 : O') ^ Module.finrank ℚ F, h2O,
        ⟨algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₁ Θ_sharp, ?_⟩⟩
      funext χ
      change Φ (algebraMap _ R₁ Θ_sharp) χ = algebraMap O' K ((2 : O') ^ Module.finrank ℚ F) *
        (Φ (algebraMap _ R₁ Θ_sharp) χ / (2 : K) ^ Module.finrank ℚ F)
      rw [map_pow, map_ofNat, mul_div_cancel₀ _ h2K]
    obtain ⟨μ, c, -, -, hT, hm⟩ := exists_invariant_dvr_functional (isPGroup_units_zmod_two_pow b)
      (dyadicCharAction D O' ρ) B₁ (dyadicCharAction_mem_range D O' ρ) hnot htors
    have hq0 (χ : dyadicHiChars D O') : (qExpansion 1 (⇑(Fχ χ) : ℍ → ℂ)).coeff 0 = ιK (xK χ) := by
      simp only [Fχ, ModularForm.qExpansion_mcast, (hq_diag χ).1, hconst_χ χ]
    let v : ℕ → F → dyadicHiChars D O' → K := fun _ bElem χ ↦
      Φ (wkCoeff 1 𝔠 D.T ∅ ψR .one (idealOfPosElem P 1 bElem)) χ
    have hqn (χ : dyadicHiChars D O') (n : ℕ) (hn : 1 ≤ n) :
        (qExpansion 1 (⇑(Fχ χ) : ℍ → ℂ)).coeff n =
          ∑ bElem ∈ diagTraceFiber P hP n, ιK (v n bElem χ) := by
      rw [show qExpansion 1 (⇑(Fχ χ) : ℍ → ℂ) =
        qExpansion 1 (diagRestrictForm P hP hN_dvd (hWχ_mem χ)) from rfl, (hq_diag χ).2 n hn]
      exact Finset.sum_congr rfl fun bElem _ ↦ hcoeff_χ χ _
    have hgood_tw (u : (ZMod (2 ^ b))ˣ) := isGood_sum_smul_of_lambda hϖ ιK Fχ xK B₁
      (diagTraceFiber P hP) v (fun _ _ ↦ ⟨_, rfl⟩) hq0 hqn
      (fun χ ↦ μ χ * algebraMap O' K ((χ.1 (ρ u) : O'ˣ) : O')) c
      (by simpa only [dyadicCharAction_apply, mul_assoc] using hT u)
      (fun m hm' ↦ by
        simpa only [dyadicCharAction_apply, mul_assoc] using
          hm _ (dyadicCharAction_mem_range D O' ρ u m hm'))
    let w (χ : dyadicHiChars D O') : ℂ := ιK (μ χ / c)
    let fLam : ModularForm (Gamma1 N) (g : ℤ) := ∑ χ : dyadicHiChars D O', w χ • Fχ χ
    have hgood : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 (2 ^ b) → γ ∈ Gamma1 M' →
        ∃ q : PowerSeries O', q - 1 ∈ Ideal.span {PowerSeries.C ϖ} ∧
          qExpansion 1 (⇑fLam ∣[(g : ℤ)] γ) = PowerSeries.map ιO q := by
      intro γ hγ0 hγ1
      obtain ⟨u, hu⟩ := hδ γ hγ0 hγ1
      obtain ⟨q, hq1, hqe⟩ := hgood_tw u
      refine ⟨q, hq1, ?_⟩
      have hfun : ⇑fLam ∣[(g : ℤ)] γ = ⇑(∑ χ : dyadicHiChars D O',
          ιK (μ χ * algebraMap O' K ((χ.1 (ρ u) : O'ˣ) : O') / c) • Fχ χ) := by
        rw [slash_sum_smul, coe_sum_smul]
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        have hχ : (⇑(Fχ χ) : ℍ → ℂ) ∣[(g : ℤ)] γ = ((ψC χ (δ u) : ℂˣ) : ℂ) • ⇑(Fχ χ) := by
          have h := hu (ψC χ) (hhas χ)
          set f : ℍ → ℂ := ⇑(diagRestrictForm P hP hN_dvd (ModularFormsChar_le 1 𝔫 _
            (analyticWk_mem_char P 1 𝔠 D.T ∅ (ψC χ) .one (hhas χ)))) with hf
          rw [show ((Module.finrank ℚ F : ℤ) * 1) = (g : ℤ) from mul_one _] at h
          exact h
        rw [hχ, smul_smul]
        congr 1
        change ιK (μ χ / c) * ιO ((χ.1 (ρ u) : O'ˣ) : O') = _
        rw [mul_div_right_comm, map_mul]
        rfl
      rw [hfun]; exact hqe
    have htend0 : Tendsto (fun τ : ℍ ↦ ((⇑fLam : ℍ → ℂ) ∣[(g : ℤ)]
        Matrix.SpecialLinearGroup.mapGL ℝ (gammaLowerTwoPow b)) τ)
        UpperHalfPlane.atImInfty (𝓝 0) := by
      have hfun : (fun τ : ℍ ↦ ((⇑fLam : ℍ → ℂ) ∣[(g : ℤ)]
          Matrix.SpecialLinearGroup.mapGL ℝ (gammaLowerTwoPow b)) τ) =
          fun τ : ℍ ↦ ∑ χ : dyadicHiChars D O', w χ *
            ((⇑(Fχ χ) : ℍ → ℂ) ∣[(g : ℤ)] (gammaLowerTwoPow b)) τ := by
        ext τ
        erw [← ModularForm.SL_slash]
        rw [slash_sum_smul, Finset.sum_apply]
        rfl
      rw [hfun]
      have hterm_tend (χ : dyadicHiChars D O') :
          Tendsto (fun τ : ℍ ↦ w χ * ((⇑(Fχ χ) : ℍ → ℂ) ∣[(g : ℤ)] (gammaLowerTwoPow b)) τ)
            UpperHalfPlane.atImInfty (𝓝 0) := by
        have ht := diagRestrictForm_W1_constTerm_gamma_eq_zero eisensteinConstTerm P hP
          (ψC χ) (hψC_odd χ) h𝔠_p h𝔠_ne1 hT_p hN_dvd h𝒜_unram h𝒜_notInf
        simpa [Fχ, mul_one] using ht.const_mul (w χ)
      have hsum_tend : ∀ s : Finset (dyadicHiChars D O'),
          Tendsto (fun τ : ℍ ↦ ∑ χ ∈ s, w χ * ((⇑(Fχ χ) : ℍ → ℂ) ∣[(g : ℤ)] (gammaLowerTwoPow b)) τ)
            UpperHalfPlane.atImInfty (𝓝 0) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simpa [Finset.sum_insert ha, add_zero] using (hterm_tend a).add ih
      exact hsum_tend Finset.univ
    -- descent to level `2 M'`
    obtain ⟨k₁, hk₁, F₁, hqF₁, htend₁⟩ :=
      exists_gamma1_two_descent ιO ϖ hb hM'5 hM'odd hg_pos fLam hgood htend0
    have hM'unit : IsUnit (M' : O') :=
      Geometry.Classical.X1.isUnit_natCast_of_odd_padicInt O' hM'odd
    have : CharZero O' := Geometry.Classical.X1.charZero_of_hom_complex O' ιK
    have : IsDomain (Geometry.Classical.X1.yOneBaseRing O' M') :=
      Geometry.Classical.X1.isDomain_yOneBaseRing_padic O' (by omega) hM'odd
    have hdvd2 : 2 ^ 1 * M' ∣ mRoot :=
      ⟨Nat.card (H ≃ₐ[F] H) * 2 ^ (b - 1), by
        have h2b : 2 ^ b = 2 ^ (b - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hb]
        simp only [mRoot, N, h2b]; ring⟩
    have hζ1₀ : IsPrimitiveRoot (ξ ^ (mRoot / (2 ^ 1 * M'))) (2 ^ 1 * M') := by
      have := hξ.pow_of_dvd (Nat.div_pos (Nat.le_of_dvd hmRoot_pos hdvd2) (by omega)).ne'
        (Nat.div_dvd_of_dvd hdvd2)
      rwa [Nat.div_div_self hdvd2 hmRoot_pos.ne'] at this
    obtain ⟨ζ1, hζ1, h0inf, hιζ1⟩ :=
      Geometry.Classical.X1.exists_twist_primitiveRoot O' ιK (b := 1) le_rfl hM'5 hM'odd hζ1₀
    obtain ⟨h_alg, m, b_alg, q_h, hmh, hqb, hqh1, hqGam_const⟩ :=
      Geometry.Classical.X1.modularRatioSix_bridge O' ιK (b := 1) le_rfl hM'5 hM'unit hϖ hζ1
        h0inf hιζ1 k₁ hk₁ F₁ hqF₁ htend₁
    have h0 : IsUnit (1 - PowerSeries.X ^ 0 * PowerSeries.C ζ1) := by
      simpa only [pow_zero, one_mul, map_sub, map_one] using h0inf.map PowerSeries.C
    have h0_gam : IsUnit (1 - PowerSeries.X ^ 1 * PowerSeries.C ζ1) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_mul, pow_one,
        PowerSeries.constantCoeff_X, zero_mul, sub_zero]
      exact isUnit_one
    have hprime :=
      Geometry.Classical.X1.cusp_primes_eq_levelTwo O' hM'5 hM'odd hM'unit hϖ hζ1 h0 h0_gam
    have hM'4 : 4 ≤ M' := by omega
    let A₀ := Geometry.Classical.X1.A₀Of O' hM'4 hM'unit
    let L := Geometry.Classical.X1.LOf O' (le_refl 1) hM'4
    let _ : Algebra A₀ L := (Geometry.Classical.X1.a₀ToLOf O' (le_refl 1) hM'4 hM'unit).toAlgebra
    let _ : Algebra (FractionRing A₀) L :=
      (Geometry.Classical.X1.fracA₀ToLOf O' (le_refl 1) hM'4 hM'unit).toAlgebra
    have _ : IsScalarTower A₀ (FractionRing A₀) L :=
      Geometry.Classical.X1.isScalarTower_A₀_frac_LOf O' (le_refl 1) hM'4 hM'unit
    have _ : FiniteDimensional (FractionRing A₀) L :=
      Geometry.Classical.X1.finiteDimensional_LOf O' (le_refl 1) hM'4 hM'unit
    have _ : IsNoetherianRing A₀ := Geometry.Classical.X1.isNoetherianRing_A₀Of O' hM'4 hM'unit
    have _ : IsIntegrallyClosed A₀ := Geometry.Classical.X1.isIntegrallyClosed_A₀Of O' hM'4 hM'unit
    have _ : FaithfulSMul O' A₀ := Geometry.Classical.X1.faithfulSMul_A₀Of O' hM'4 hM'unit
    let A := integralClosure A₀ L
    have _ : FaithfulSMul A₀ L := FaithfulSMul.trans A₀ (FractionRing A₀) L
    obtain ⟨hA_noeth, hA_ic, hA_frac⟩ := integralClosure_properties O' A₀ L ιK
    let _ : Algebra O' A := ((algebraMap A₀ A).comp (algebraMap O' A₀)).toAlgebra
    let inf := Geometry.Classical.X1.infCuspEval O' (le_refl 1) hM'5 hM'unit hϖ hζ1 h0
    let gam := Geometry.Classical.X1.gamCuspEval O' (le_refl 1) hM'5 hM'unit hϖ hζ1 h0_gam
    have hCϖ_prime := isPrime_span_C_uniformizer hϖ
    have hht1 : (Ideal.comap inf.q_int (Ideal.span {PowerSeries.C ϖ})).height = 1 :=
      height_eq_one_of_comap_span_ϖ hϖ
        (Geometry.Classical.X1.isDomain_A₀Of_quot O' hM'4 hM'unit hM'5 hϖ)
        (hCϖ_prime.comap _) inf.h𝔓_comap
    have hmh' : algebraMap A L (algebraMap O' A ϖ ^ m) * h_alg = algebraMap A L b_alg := by
      rw [map_pow]; exact hmh
    obtain ⟨s, a, hs_not, hsh, hqInf_cong⟩ := exists_mem_notMem_prime_of_qExpansion hϖ
      inf.q_int inf.hq_ϖ hht1 h_alg m b_alg hmh' q_h hqb hqh1
    exact contradiction_of_cusp_prime_eq hϖ inf.q_int gam.q_int gam.hq_ϖ h_alg s a hs_not
      hsh m b_alg hmh' hqInf_cong hqGam_const hprime
  obtain ⟨x', hx'⟩ := hxK_in_B₁
  change Φ x' = xK at hx'
  have hx'_eq : (2 : R₁) ^ Module.finrank ℚ F * x' =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₁ Θ_sharp := by
    apply hΦ_inj; funext χ
    have h1 := congrFun hx' χ
    have h2K : (2 : K) ^ Module.finrank ℚ F ≠ 0 := by
      have h2O : (2 : O') ≠ 0 := fun h0 ↦
        (by norm_num : (2 : ℤ_[2]) ≠ 0)
          (Ribet.algebraMap_padicInt_injective_of_dvr (O := O') (by rw [map_ofNat, map_zero]; exact h0))
      exact pow_ne_zero _ (fun h0 ↦ h2O (IsFractionRing.injective O' K (by rw [map_ofNat, map_zero]; exact h0)))
    rw [map_mul, map_pow, map_ofNat]
    change (2 : K) ^ Module.finrank ℚ F * Φ x' χ = _
    rw [h1]; exact mul_div_cancel₀ _ h2K
  obtain ⟨πHi, hπHi_mul, hπHi1⟩ := exists_dyadicHiRing_retraction (F := F) (H := H) O'
    Ribet.algebraMap_padicInt_injective_of_dvr D.τ
  let x : dyadicHiRing F H D.τ := πHi x'
  have hx_mul : (2 : dyadicHiRing F H D.τ) ^ Module.finrank ℚ F * x =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ) Θ_sharp := by
    have h1 := congrArg πHi hx'_eq
    have hbc2 : dyadicHiRingBaseChange (F := F) (H := H) O' D.τ
        ((2 : dyadicHiRing F H D.τ) ^ Module.finrank ℚ F) = (2 : R₁) ^ Module.finrank ℚ F := by
      rw [map_pow, map_ofNat]
    have hbcΘ : dyadicHiRingBaseChange (F := F) (H := H) O' D.τ
        (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ) Θ_sharp) =
        algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₁ Θ_sharp :=
      dyadicHiRingBaseChange_algebraMap O' D.τ Θ_sharp
    rw [← hbc2, hπHi_mul, ← hbcΘ, ← mul_one (dyadicHiRingBaseChange O' D.τ _),
      hπHi_mul, hπHi1, mul_one] at h1
    exact h1
  exact ⟨x, hx_mul, dyadicHiRing_mem_nonZeroDivisors_of_two_pow_mul_eq D hΘ hx_mul⟩

end Lib.HilbertModularForms.Silliman.Dyadic
