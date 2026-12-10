module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1Input
public import Lib.HilbertModularForms.Silliman.Dyadic.DiagRestrictForm
import Lib.BrumerStark.GroupRingForms.Conductor
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23Props
import Lib.HilbertModularForms.Silliman.CPkWitnessHelper
import Lib.HilbertModularForms.Silliman.ConductorConverse
import Lib.HilbertModularForms.Silliman.CuspHelper
import Lib.HilbertModularForms.Silliman.DVRRoots
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1Bridge
import Lib.HilbertModularForms.Silliman.Dyadic.CurvePrimeContradiction
import Lib.HilbertModularForms.Silliman.Dyadic.DiagQExpansion
import Lib.HilbertModularForms.Silliman.Dyadic.OpusLambdaDVR
import Lib.HilbertModularForms.Silliman.DyadicDegenerate
import Lib.HilbertModularForms.Silliman.W1PUnramHelper
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Proof of `DyadicPowerTwoProp` from `ClassicalX1Input`

Combines:
1. `DiagLevelCusp` + `DiagRestrictForm` + `DiagQExpansion` (diagonal restriction `F_χ` to `Γ₁(2^b M')`),
2. `OpusLambdaDVR` (`λ/c` reduction to construct `f_λ` with `qExp(f_λ) ∈ 1 + ϖ O'⟦q⟧` and `const_{γ·∞}(f_λ) = 0`),
3. `ClassicalX1Bridge` (`FrobVerschiebungEisenstein` + `IgusaCoverIrred` → `𝔓_∞ = 𝔓_{γ·∞}`),
4. `CurvePrimeContradiction` (`f_λ⁴ / E₄^g` ⇒ `False` if `xK ∉ B₁`),
to prove `dyadicPowerTwo_of_classicalX1 (hX1 : ClassicalX1Input) : Lib.BrumerStark.DyadicPowerTwoProp`.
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

section MainTheorem

private lemma one_mem_strictPeriods_Gamma1 (N : ℕ) :
    (1 : ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine Subgroup.mem_map.mpr ⟨ModularGroup.T, ?_, ?_⟩
  · rw [Gamma1_mem]; simp [ModularGroup.T]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [ModularGroup.T, Matrix.GeneralLinearGroup.upperRightHom]

private lemma qExpansion_one_finset_sum_smul {N : ℕ} {g : ℤ} {ι : Type*}
    (s : Finset ι) (w : ι → ℂ) (F : ι → ModularForm (Gamma1 N) g) :
    qExpansion 1 (⇑(∑ i ∈ s, w i • F i) : ℍ → ℂ) =
      ∑ i ∈ s, w i • qExpansion 1 (⇑(F i) : ℍ → ℂ) := by
  classical
  have h1 : (1 : ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods :=
    one_mem_strictPeriods_Gamma1 N
  induction s using Finset.induction_on with
  | empty => simp [UpperHalfPlane.qExpansion_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add,
      ModularForm.qExpansion_add one_pos h1, FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos h1, ih]

private lemma slash_finset_sum_smul {N : ℕ} {g : ℤ} {ι : Type*}
    (s : Finset ι) (w : ι → ℂ) (F : ι → ModularForm (Gamma1 N) g) (γ : SL(2, ℤ)) (τ : ℍ) :
    ((⇑(∑ i ∈ s, w i • F i) : ℍ → ℂ) ∣[g] γ) τ =
      ∑ i ∈ s, w i * ((⇑(F i) : ℍ → ℂ) ∣[g] γ) τ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [ModularForm.SL_slash_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, FunLike.coe_smul]
    simp only [ModularForm.SL_slash_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ih ⊢
    rw [← ih]
    ring

/-- **Main Wave B Track S5 Theorem:**
`DyadicPowerTwoProp` (`BS2 Lemma 5.0`) conditional ONLY on `ClassicalX1Input` (`X₁(M')_O` +
1D `Ig(2^b)` + `modularRatio` bridge), using `eisensteinConstTerm`, diagonal restriction,
Opus `λ/c` reduction, and `FrobVerschiebungEisenstein` + `IgusaCoverIrred`. -/
theorem dyadicPowerTwo_of_classicalX1 (hX1 : ClassicalX1Input) :
    Lib.BrumerStark.DyadicPowerTwoProp := by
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
    obtain ⟨μ, c, hc0, h1, hm⟩ := dyadic_opus_lambda_reduction D Θ_sharp O' hnot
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
    let w (χ : dyadicHiChars D O') : ℂ := ιK (μ χ / c)
    let fLam : ModularForm (Gamma1 N) (g : ℤ) := ∑ χ : dyadicHiChars D O', w χ • Fχ χ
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
    have hmax_span : maximalIdeal O' = Ideal.span {ϖ} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hϖ
    have hcoeff_0 : (qExpansion 1 (⇑fLam : ℍ → ℂ)).coeff 0 = 1 := by
      rw [qExpansion_one_finset_sum_smul, map_sum, Finset.sum_congr rfl fun χ _ ↦ ?_]
      · have hsum : (∑ χ : dyadicHiChars D O', w χ * ιK (xK χ)) =
            ιK ((∑ χ : dyadicHiChars D O', μ χ * xK χ) / c) := by
          simp only [w, map_div₀, div_mul_eq_mul_div, ← Finset.sum_div, ← map_mul, ← map_sum]
        rw [hsum, h1, map_one]
      · simp only [PowerSeries.coeff_smul, smul_eq_mul, Fχ, ModularForm.qExpansion_mcast,
          (hq_diag χ).1, hconst_χ χ]
    have hcoeff_pos (n : ℕ) (hn : 1 ≤ n) :
        ∃ d : O', (qExpansion 1 (⇑fLam : ℍ → ℂ)).coeff n = ιO (ϖ * d) := by
      have hterm (bElem : F) : ∃ a ∈ maximalIdeal O',
          (∑ χ : dyadicHiChars D O', μ χ *
            Φ (wkCoeff 1 𝔠 D.T ∅ ψR .one (idealOfPosElem P 1 bElem)) χ) / c =
          algebraMap O' K a := hm _
      choose a ha_mem ha_eq using hterm
      choose d hd using fun bElem ↦ Ideal.mem_span_singleton.mp (hmax_span ▸ ha_mem bElem)
      refine ⟨∑ bElem ∈ diagTraceFiber P hP n, d bElem, ?_⟩
      rw [qExpansion_one_finset_sum_smul, map_sum]
      have hswap : (∑ χ : dyadicHiChars D O',
          ((w χ • qExpansion 1 (⇑(Fχ χ) : ℍ → ℂ))).coeff n) =
          ∑ bElem ∈ diagTraceFiber P hP n, ∑ χ : dyadicHiChars D O',
            w χ * ιK (evK χ (wkCoeff 1 𝔠 D.T ∅ ψR .one (idealOfPosElem P 1 bElem))) := by
        calc (∑ χ : dyadicHiChars D O', ((w χ • qExpansion 1 (⇑(Fχ χ) : ℍ → ℂ))).coeff n)
            = ∑ χ : dyadicHiChars D O', ∑ bElem ∈ diagTraceFiber P hP n,
                w χ * ιK (evK χ (wkCoeff 1 𝔠 D.T ∅ ψR .one (idealOfPosElem P 1 bElem))) := by
                refine Finset.sum_congr rfl fun χ _ ↦ ?_
                rw [PowerSeries.coeff_smul, smul_eq_mul,
                  show qExpansion 1 (⇑(Fχ χ) : ℍ → ℂ) =
                    qExpansion 1 (diagRestrictForm P hP hN_dvd (hWχ_mem χ)) from rfl,
                  (hq_diag χ).2 n hn, Finset.mul_sum]
                exact Finset.sum_congr rfl fun bElem _ ↦ by rw [hcoeff_χ χ]
          _ = _ := Finset.sum_comm
      rw [hswap, map_mul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun bElem _ ↦ ?_
      have hsum_b : (∑ χ : dyadicHiChars D O',
          w χ * ιK (evK χ (wkCoeff 1 𝔠 D.T ∅ ψR .one (idealOfPosElem P 1 bElem)))) =
          ιK ((∑ χ : dyadicHiChars D O', μ χ *
            Φ (wkCoeff 1 𝔠 D.T ∅ ψR .one (idealOfPosElem P 1 bElem)) χ) / c) := by
        simp only [w, evK, map_div₀, div_mul_eq_mul_div, ← Finset.sum_div, ← map_mul, ← map_sum]
        rfl
      rw [hsum_b, ha_eq bElem, hd bElem, map_mul]; simp [ιO]
    have hd_all : ∀ n : ℕ, ∃ d : O',
        1 ≤ n → (qExpansion 1 (⇑fLam : ℍ → ℂ)).coeff n = ιO (ϖ * d) := fun n ↦
      if hn : 1 ≤ n then
        let ⟨d, hd⟩ := hcoeff_pos n hn
        ⟨d, fun _ ↦ hd⟩
      else ⟨0, fun hn' ↦ absurd hn' hn⟩
    choose d_seq hd_seq using hd_all
    let c_seq : ℕ → O' := fun n ↦ if n = 0 then 1 else ϖ * d_seq n
    let q_f : PowerSeries O' := PowerSeries.mk c_seq
    have hq_f_cong : q_f - 1 ∈ Ideal.span {PowerSeries.C ϖ} := by
      rw [Ideal.mem_span_singleton]
      refine ⟨PowerSeries.mk fun n ↦ if n = 0 then 0 else d_seq n, ?_⟩
      ext n; cases n with
      | zero => simp [q_f, c_seq]
      | succ n => simp [q_f, c_seq, PowerSeries.coeff_C_mul]
    have hq_f_eq : qExpansion 1 (⇑fLam : ℍ → ℂ) = q_f.map ιO := by
      ext n
      rw [PowerSeries.coeff_map]
      cases n with
      | zero => simp [q_f, c_seq, hcoeff_0]
      | succ n =>
        rw [hd_seq (n + 1) (by omega)]
        simp [q_f, c_seq]
    have htend0 : Tendsto (fun τ : ℍ ↦ ((⇑fLam : ℍ → ℂ) ∣[(g : ℤ)]
        Matrix.SpecialLinearGroup.mapGL ℝ (gammaLowerTwoPow b)) τ)
        UpperHalfPlane.atImInfty (𝓝 0) := by
      have hfun : (fun τ : ℍ ↦ ((⇑fLam : ℍ → ℂ) ∣[(g : ℤ)]
          Matrix.SpecialLinearGroup.mapGL ℝ (gammaLowerTwoPow b)) τ) =
          fun τ : ℍ ↦ ∑ χ : dyadicHiChars D O', w χ *
            ((⇑(Fχ χ) : ℍ → ℂ) ∣[(g : ℤ)] (gammaLowerTwoPow b)) τ := by
        ext τ
        erw [← ModularForm.SL_slash]
        exact slash_finset_sum_smul Finset.univ w Fχ (gammaLowerTwoPow b) τ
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
    obtain ⟨Dcl⟩ := hX1 O' ϖ hϖ ιK b M' hb hM'5 hM'odd (ξ ^ Nat.card (H ≃ₐ[F] H)) hζN
    obtain ⟨h_alg, m, b_alg, q_h, hmh, hqb, hqh1, hqGam_const⟩ :=
      Dcl.modularRatio_bridge g hg_pos fLam ⟨q_f, hq_f_cong, hq_f_eq⟩ htend0
    let A := integralClosure Dcl.A₀ Dcl.L
    have _ : FaithfulSMul Dcl.A₀ Dcl.L := FaithfulSMul.trans Dcl.A₀ (FractionRing Dcl.A₀) Dcl.L
    obtain ⟨hA_noeth, hA_ic, hA_frac⟩ :=
      integralClosure_properties O' Dcl.A₀ Dcl.L ιK
    let _ : Algebra O' A := ((algebraMap Dcl.A₀ A).comp (algebraMap O' Dcl.A₀)).toAlgebra
    have hCϖ_prime := isPrime_span_C_uniformizer hϖ
    have hht1 : (Ideal.comap Dcl.qInf (Ideal.span {PowerSeries.C ϖ})).height = 1 :=
      height_eq_one_of_comap_span_ϖ hϖ Dcl.A₀_k_dom (hCϖ_prime.comap Dcl.qInf) Dcl.h𝔓Inf_comap
    obtain ⟨s, a, hs_not, hsh, hqInf_cong⟩ := exists_mem_notMem_prime_of_qExpansion hϖ
      Dcl.qInf Dcl.hqInf_ϖ hht1 h_alg m b_alg hmh q_h hqb hqh1
    exact contradiction_of_cusp_prime_eq hϖ Dcl.qInf Dcl.qGam Dcl.hqGam_ϖ h_alg s a hs_not
      hsh m b_alg hmh hqInf_cong hqGam_const (cusp_primes_eq_of_classicalX1 Dcl)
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

end MainTheorem

end Lib.HilbertModularForms.Silliman.Dyadic
