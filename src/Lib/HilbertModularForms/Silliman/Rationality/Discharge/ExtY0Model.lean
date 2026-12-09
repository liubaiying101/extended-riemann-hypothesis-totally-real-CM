module

public import Lib.HilbertModularForms.Geometry.Engine.NormalizationCompact
public import Lib.HilbertModularForms.Geometry.Engine.OpenImmersionAmple
public import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactBaseChange
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtNullClosure
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.AugSchemeSide
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.SheetLiftsLe
public import TauCeti.RingTheory.UniversallyJapanese
import Lib.HilbertModularForms.Geometry.Engine.GAGA.ThetaKoecherPkg
import Lib.HilbertModularForms.Geometry.Engine.GAGA.ThetaModularLaw
import Lib.HilbertModularForms.Silliman.Rationality.GammaPrincipalLevels
import Lib.HilbertModularForms.Silliman.Rationality.SubgroupModularRing
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.Normalization.Regular

/-!
# Congruence Group `extThetaLevelGroup`, Forms `rmExtNullForm`, and Normalization `Y0Ext`

Defines `extThetaLevelGroup ep ≤ Gamma P 𝔫 cl` with `HasSubpolyGrowth`, proves that the extended
theta-null coordinates `rmExtNullForm ep j` are holomorphic weight-`2 · 2^g` forms for
`extThetaLevelGroup ep`, constructs the normalization `Y0Ext C_ext := Norm(C_ext)`, and verifies
`IsNormalScheme`, `IsIntegral`, `IsFinite`, `IsProper`, `IsAmple L0Ext`, and `Y0ℂ` normality.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField NumberField.InfinitePlace
  Over Submodule TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.Ring
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.GAGA Lib.HilbertModularForms.Geometry.RMModuli
  New New.LineBundle New.ProjSpace New.Variety New.Variety.ThetaNull
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section CongruenceAndForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

lemma ExtParams.hM_aug (ep : ExtParams P 𝔫 cl) :
    8 * (ep.r' * ep.r' * 1) * polDegree (P.t cl) ep.e ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) ep.hr2n_ne_zero)
    (odd_polDegree_of_isOddPolChoice ep.he).pos.ne'

lemma ExtParams.hM_even (ep : ExtParams P 𝔫 cl) :
    8 * (extEvenLevel F 𝔫 * extEvenLevel F 𝔫 * 4) * polDegree (P.t cl) ep.e ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num)
    (mul_ne_zero (mul_ne_zero (extEvenLevel_ne_zero F 𝔫) (extEvenLevel_ne_zero F 𝔫))
      (by norm_num))) (odd_polDegree_of_isOddPolChoice ep.he).pos.ne'

/-- Combined level congruence group `Γ_comb := augThetaLevelGroup(1, r') ⊓ augThetaLevelGroup(4, N₂)`. -/
def extThetaLevelGroup (ep : ExtParams P 𝔫 cl) : Subgroup (GL (Fin 2) F) :=
  augThetaLevelGroup P cl ep.e 1 ep.r' ep.hM_aug ⊓
    augThetaLevelGroup P cl ep.e 4 (extEvenLevel F 𝔫) ep.hM_even

theorem extThetaLevelGroup_le_gamma (ep : ExtParams P 𝔫 cl) :
    extThetaLevelGroup ep ≤ Gamma P 𝔫 cl := by
  refine inf_le_right.trans (inf_le_right.trans (gammaPrincipal_le_gamma P ?_ cl))
  have h1 : Ideal.absNorm 𝔫.1 ∣ 8 * (extEvenLevel F 𝔫 * extEvenLevel F 𝔫 * 4) *
      polDegree (P.t cl) ep.e := by
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _) _) _
    exact ⟨64 * 2 ^ Module.finrank ℚ F * (NumberField.discr F).natAbs, by
      dsimp only [extEvenLevel]; ring⟩
  obtain ⟨k, hk⟩ := h1
  rw [natIdeal, Ideal.span_singleton_le_iff_mem, hk, Nat.cast_mul]
  exact 𝔫.1.mul_mem_right _ (Ideal.absNorm_mem 𝔫.1)

theorem conj_mem_extThetaLevelGroup (ep : ExtParams P 𝔫 cl) {g γ : GL (Fin 2) F}
    (hg : g ∈ GammaPrincipal P 1 cl) (hγ : γ ∈ extThetaLevelGroup ep) :
    g * γ * g⁻¹ ∈ extThetaLevelGroup ep :=
  ⟨conj_mem_augThetaLevelGroup P cl ep.e 1 ep.r' ep.hM_aug hg hγ.1,
    conj_mem_augThetaLevelGroup P cl ep.e 4 (extEvenLevel F 𝔫) ep.hM_even hg hγ.2⟩

instance finiteIndex_extThetaLevelGroup_in_one (ep : ExtParams P 𝔫 cl) :
    ((extThetaLevelGroup ep).subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex := by
  have : ((augThetaLevelGroup P cl ep.e 1 ep.r' ep.hM_aug).subgroupOf
      (GammaPrincipal P 1 cl)).FiniteIndex :=
    finiteIndex_augThetaLevelGroup_in_one P cl ep.e 1 ep.r' ep.hM_aug
  have : ((augThetaLevelGroup P cl ep.e 4 (extEvenLevel F 𝔫) ep.hM_even).subgroupOf
      (GammaPrincipal P 1 cl)).FiniteIndex :=
    finiteIndex_augThetaLevelGroup_in_one P cl ep.e 4 (extEvenLevel F 𝔫) ep.hM_even
  change ((augThetaLevelGroup P cl ep.e 1 ep.r' ep.hM_aug).subgroupOf (GammaPrincipal P 1 cl) ⊓
    (augThetaLevelGroup P cl ep.e 4 (extEvenLevel F 𝔫) ep.hM_even).subgroupOf
      (GammaPrincipal P 1 cl)).FiniteIndex
  infer_instance

theorem extThetaLevelGroup_le_one (ep : ExtParams P 𝔫 cl) :
    extThetaLevelGroup ep ≤ GammaPrincipal P 1 cl :=
  inf_le_left.trans (augThetaLevelGroup_le_one P cl ep.e 1 ep.r' ep.hM_aug)

theorem hasSubpolyGrowth_extThetaLevelGroup (ep : ExtParams P 𝔫 cl) :
    HasSubpolyGrowth (extThetaLevelGroup ep) := by
  have hProd : (8 * (ep.r' * ep.r' * 1) * polDegree (P.t cl) ep.e) *
      (8 * (extEvenLevel F 𝔫 * extEvenLevel F 𝔫 * 4) * polDegree (P.t cl) ep.e) ≠ 0 :=
    mul_ne_zero ep.hM_aug ep.hM_even
  let 𝔪 := natIdeal F hProd
  let Γ₁ := extThetaLevelGroup ep ⊓ GammaPrincipal P 𝔪 cl
  have h𝔪_aug : 𝔪.1 ≤ (natIdeal F ep.hM_aug).1 :=
    Ideal.span_singleton_le_span_singleton.mpr (Nat.cast_dvd_cast (dvd_mul_right _ _))
  have h𝔪_even : 𝔪.1 ≤ (natIdeal F ep.hM_even).1 :=
    Ideal.span_singleton_le_span_singleton.mpr (Nat.cast_dvd_cast (dvd_mul_left _ _))
  have hfi : (Γ₁.subgroupOf (GammaPrincipal P 𝔪 cl)).FiniteIndex := by
    have : ((extThetaLevelGroup ep).subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex :=
      finiteIndex_extThetaLevelGroup_in_one ep
    have hfi_sub : ((extThetaLevelGroup ep).subgroupOf (GammaPrincipal P 𝔪 cl)).FiniteIndex := by
      change (((extThetaLevelGroup ep).subgroupOf (GammaPrincipal P 1 cl)).comap
        (Subgroup.inclusion (gammaPrincipal_mono P (by rw [one_coe_eq_top]; exact le_top) cl))).FiniteIndex
      infer_instance
    simpa [Γ₁, Subgroup.inf_subgroupOf_left] using hfi_sub
  refine hasSubpolyGrowth_of_commutator_le P 𝔪 cl (Γ₁ := Γ₁) (Γ := extThetaLevelGroup ep)
    inf_le_right (fun g hg h hh ↦ ⟨⟨?_, ?_⟩, ?_⟩) inf_le_left
  · exact commutator_mem_augThetaLevelGroup P cl ep.e 1 ep.r' ep.hM_aug
      (gammaPrincipal_mono P h𝔪_aug cl hg) (gammaPrincipal_mono P h𝔪_aug cl hh)
  · exact commutator_mem_augThetaLevelGroup P cl ep.e 4 (extEvenLevel F 𝔫) ep.hM_even
      (gammaPrincipal_mono P h𝔪_even cl hg) (gammaPrincipal_mono P h𝔪_even cl hh)
  · exact (GammaPrincipal P 𝔪 cl).mul_mem
      ((GammaPrincipal P 𝔪 cl).mul_mem ((GammaPrincipal P 𝔪 cl).mul_mem hg hh)
        ((GammaPrincipal P 𝔪 cl).inv_mem hg)) ((GammaPrincipal P 𝔪 cl).inv_mem hh)

private lemma rmLevelU0_mem_even_dual0 (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) :
    rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s ∈
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * extEvenLevel F 𝔫 * 4 : F) * ep.e))⁻¹ *
        (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
  have he0 := ne_zero_of_isTotallyPositive ep.he.2.1
  have hN2 : (extEvenLevel F 𝔫 : F) ≠ 0 := Nat.cast_ne_zero.mpr (extEvenLevel_ne_zero F 𝔫)
  have h0 : rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s ∈
      rmDualIdeal0 (P.t cl) ep.e (extEvenLevel F 𝔫) := by
    by_cases hs : s.1 = 0 <;> simp [rmLevelU0, hs, rmThetaLift_mem]
  rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
    FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h0
  obtain ⟨p, hp, hpy⟩ := h0
  rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
  refine ⟨(8 : 𝓞 F) • p, ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ hp, ?_⟩
  rw [Algebra.smul_def, map_ofNat, hpy]
  field_simp [hN2, he0]; ring

private lemma rmLevelU1_mem_even_dual1 (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) :
    rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s ∈
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * extEvenLevel F 𝔫 * 4 : F) * ep.e))⁻¹ *
        FractionalIdeal.dual ℤ ℚ 1 := by
  have he0 := ne_zero_of_isTotallyPositive ep.he.2.1
  have hN2 : (extEvenLevel F 𝔫 : F) ≠ 0 := Nat.cast_ne_zero.mpr (extEvenLevel_ne_zero F 𝔫)
  have h1 : rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s ∈
      rmDualIdeal1 ep.e (extEvenLevel F 𝔫) := by
    by_cases hs : s.2 = 0 <;> simp [rmLevelU1, hs]
    exact (Quotient.out s.2 : rmDualIdeal1 ep.e (extEvenLevel F 𝔫)).2
  rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
    FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h1
  obtain ⟨q, hq, hqy⟩ := h1
  rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
  refine ⟨(8 : 𝓞 F) • q,
    (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ hq, ?_⟩
  rw [Algebra.smul_def, map_ofNat, hqy]
  field_simp [hN2, he0]; ring

/-- Each extended theta-null coordinate as a holomorphic function on `ℍ^F`. -/
def rmExtNullForm (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep) : HolomorphicHalfSpaceRing F :=
  ⟨fun τ ↦ rmExtNullCoords ep τ j, by
    rcases j with j_aug | s | p
    · exact (rmAugNullForm P cl ep.he odd_one ep.hr' j_aug).2
    · exact (isHolomorphic_rmThetaAb ep.he.2.1 (by norm_num)
        (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
        (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s)).pow _
    · exact (rmLevelRatioForm (P.t cl) ep.he odd_one ep.r ep.i p.1 p.2).2⟩

theorem rmExtNullForm_inr_slash (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) {γ : GL (Fin 2) F}
    (hγ : γ ∈ rmThetaCongSubgroup (P.t cl) ep.e 4 (extEvenLevel F 𝔫)) :
    slash (((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)) γ (rmExtNullForm ep (Sum.inr (Sum.inl s))).1 =
      (rmExtNullForm ep (Sum.inr (Sum.inl s))).1 := by
  have h8 := slash_rmThetaAb_pow_eight ep.he (by norm_num) (extEvenLevel_ne_zero F 𝔫)
    hγ (rmLevelU0_mem_even_dual0 ep s) (rmLevelU1_mem_even_dual1 ep s)
  have hgm1 : 1 ≤ Module.finrank ℚ F := by omega
  let m := 2 ^ (Module.finrank ℚ F - 1)
  have hw : (((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)) = (m : ℤ) * 4 := by
    rw [show 2 ^ Module.finrank ℚ F = 2 * m by
      dsimp [m]; rw [← pow_succ', Nat.sub_add_cancel hgm1]]
    push_cast; ring
  have hpow : 4 * 2 ^ Module.finrank ℚ F = 8 * m := by
    rw [show 2 ^ Module.finrank ℚ F = 2 * m by
      dsimp [m]; rw [← pow_succ', Nat.sub_add_cancel hgm1]]
    ring
  have hfun : (rmExtNullForm ep (Sum.inr (Sum.inl s))).1 =
      fun τ ↦ (rmThetaAb ep.e 4 (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
        (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s) τ ^ 8) ^ m := by
    ext τ; simp [rmExtNullForm, rmExtNullCoords, hpow, pow_mul]
  rw [hfun, hw, slash_pow, h8]

/-- Every `rmExtNullForm ep j` is a weight-`2 · 2^g` form for `extThetaLevelGroup ep`. -/
theorem rmExtNullForm_mem (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep) :
    rmExtNullForm ep j ∈
      classicalSubgroupSubmodule (extThetaLevelGroup ep) (((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)) := by
  rcases j with j_aug | s | p
  · exact classicalSubgroupForms_anti inf_le_left _
      (rmAugNullForm_mem P cl ep.he odd_one ep.hr' hF ep.hr1' ep.hM_aug j_aug)
  · refine mem_classicalSubgroupForms_iff.mpr ⟨fun γ hγ ↦ rmExtNullForm_inr_slash hF ep s hγ.2.1,
      (rmExtNullForm ep (Sum.inr (Sum.inl s))).2, fun δ hδ ↦
      koecher_isBigO_slash_of_rmThetaCongSubgroup hF P cl ep.hM_even
        (rmExtNullForm ep (Sum.inr (Sum.inl s))).2 (fun γ hγ ↦ rmExtNullForm_inr_slash hF ep s hγ) δ hδ⟩
  · have hmem : rmLevelRatioForm (P.t cl) ep.he odd_one ep.r ep.i p.1 p.2 ∈
        classicalSubgroupSubmodule (augThetaLevelGroup P cl ep.e 1 ep.r' ep.hM_aug)
          (((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)) := by
      have hr3 := ep.hr3
      exact rmLevelRatioForm_mem hF P cl ep.he odd_one ep.hr (by omega) ep.i ep.hM_aug p.1 p.2
    exact classicalSubgroupForms_anti inf_le_left _ hmem

end CongruenceAndForms

section NormalizationAndBaseChange

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}
  {ep : ExtParams P 𝔫 cl} {O : Type} [CommRing O] {ιO : O →+* ℂ}

/-- Normalization `Y0Ext C_ext := Norm(C_ext)` over `Spec O`. -/
def Y0Ext [Countable O] (C_ext : RMExtNullClosure ep ιO) : Scheme.{0} :=
  haveI : AlgebraicGeometry.IsIntegral C_ext.scheme.left := isIntegral_rmExtNullClosure C_ext
  (C_ext.scheme.left.fromSpecStalk (genericPoint C_ext.scheme.left)).normalization

/-- Finite normalization morphism `ν0Ext : Y0Ext C_ext ⟶ C_ext.scheme.left`. -/
def ν0Ext [Countable O] (C_ext : RMExtNullClosure ep ιO) :
    Y0Ext C_ext ⟶ C_ext.scheme.left :=
  haveI : AlgebraicGeometry.IsIntegral C_ext.scheme.left := isIntegral_rmExtNullClosure C_ext
  (C_ext.scheme.left.fromSpecStalk (genericPoint C_ext.scheme.left)).fromNormalization

/-- Structure morphism `sY0Ext : Y0Ext C_ext ⟶ Spec (.of O)`. -/
def sY0Ext [Countable O] (C_ext : RMExtNullClosure ep ιO) : Y0Ext C_ext ⟶ Spec (.of O) :=
  ν0Ext C_ext ≫ C_ext.scheme.hom

/-- Ample pullback line bundle `L0Ext` on `Y0Ext C_ext` (`𝒪_{C_ext}(1)` pulled back along `ν0Ext`). -/
def L0Ext [Countable O] (C_ext : RMExtNullClosure ep ιO) : InvertibleSheaf (Y0Ext C_ext) :=
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  (InvertibleSheaf.pullback (ν0Ext C_ext ≫ (C_ext.proj ()).left ≫ prod.fst)).obj
    (projSpaceTwistingSheafOne (ExtIndex ep))

theorem isNormalScheme_Y0Ext [Countable O] [IsNoetherianRing O]
    (C_ext : RMExtNullClosure ep ιO) : IsNormalScheme (Y0Ext C_ext) := by
  have : IsLocallyNoetherian C_ext.scheme.left :=
    have : IsProper C_ext.scheme.hom := isProper_rmExtNullClosure C_ext
    LocallyOfFiniteType.isLocallyNoetherian C_ext.scheme.hom
  have : AlgebraicGeometry.IsIntegral C_ext.scheme.left := isIntegral_rmExtNullClosure C_ext
  exact isNormalScheme_normalization_of_field (K := C_ext.scheme.left.functionField) _

theorem isIntegral_Y0Ext [Countable O] [IsNoetherianRing O]
    (C_ext : RMExtNullClosure ep ιO) : AlgebraicGeometry.IsIntegral (Y0Ext C_ext) := by
  have : IsLocallyNoetherian C_ext.scheme.left :=
    have : IsProper C_ext.scheme.hom := isProper_rmExtNullClosure C_ext
    LocallyOfFiniteType.isLocallyNoetherian C_ext.scheme.hom
  have : AlgebraicGeometry.IsIntegral C_ext.scheme.left := isIntegral_rmExtNullClosure C_ext
  exact isIntegral_normalization_genericPoint

theorem isFinite_ν0Ext [Countable O] [IsNoetherianRing O] [IsUniversallyJapanese O]
    (C_ext : RMExtNullClosure ep ιO) : IsFinite (ν0Ext C_ext) := by
  have : AlgebraicGeometry.IsIntegral C_ext.scheme.left := isIntegral_rmExtNullClosure C_ext
  have : IsProper C_ext.scheme.hom := isProper_rmExtNullClosure C_ext
  dsimp only [ν0Ext]
  exact isFinite_normalization_over_universallyJapanese O C_ext.scheme.hom

theorem isProper_sY0Ext [Countable O] [IsNoetherianRing O] [IsUniversallyJapanese O]
    (C_ext : RMExtNullClosure ep ιO) : IsProper (sY0Ext C_ext) := by
  have : AlgebraicGeometry.IsIntegral C_ext.scheme.left := isIntegral_rmExtNullClosure C_ext
  have : IsProper C_ext.scheme.hom := isProper_rmExtNullClosure C_ext
  have hfin : IsFinite (ν0Ext C_ext) := isFinite_ν0Ext C_ext
  change IsProper ((ν0Ext C_ext) ≫ C_ext.scheme.hom)
  infer_instance

theorem isAmple_L0Ext [Countable O] [IsNoetherianRing O] [IsUniversallyJapanese O]
    (C_ext : RMExtNullClosure ep ιO) :
    (LineBundleClass.mk (L0Ext C_ext)).IsAmple := by
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  have : IsFinite (ν0Ext C_ext) := isFinite_ν0Ext C_ext
  have : IsClosedImmersion (C_ext.proj ()).left := isClosedImmersion_rmExtNullClosure_proj C_ext
  have h1 : (LineBundleClass.mk ((InvertibleSheaf.pullback (prod.fst :
      ProjSpace (ExtIndex ep) ⨯ Spec (.of O) ⟶ _)).obj
      (projSpaceTwistingSheafOne (ExtIndex ep)))).IsAmple := by
    have : IsAffineHom (prod.fst : ProjSpace (ExtIndex ep) ⨯ Spec (.of O) ⟶ _) :=
      isAffineHom_projSpace_fst (ExtIndex ep) O
    exact LineBundleClass.pullback_mk _ _ ▸ (isAmple_projSpaceTwistingSheafOne (ExtIndex ep)).pullback _
  have h2 : (LineBundleClass.mk ((InvertibleSheaf.pullback ((C_ext.proj ()).left ≫ prod.fst)).obj
      (projSpaceTwistingSheafOne (ExtIndex ep)))).IsAmple := by
    have heq : LineBundleClass.mk ((InvertibleSheaf.pullback ((C_ext.proj ()).left ≫ prod.fst)).obj
        (projSpaceTwistingSheafOne (ExtIndex ep))) =
        LineBundleClass.mk ((InvertibleSheaf.pullback (C_ext.proj ()).left).obj
          ((InvertibleSheaf.pullback (prod.fst :
            ProjSpace (ExtIndex ep) ⨯ Spec (.of O) ⟶ _)).obj
            (projSpaceTwistingSheafOne (ExtIndex ep)))) := by
      rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
        LineBundleClass.pullback_comp]
    rw [heq]
    exact isAmple_pullback_of_isFinite (C_ext.proj ()).left _ h1
  rw [L0Ext]
  have heq2 : LineBundleClass.mk ((InvertibleSheaf.pullback (ν0Ext C_ext ≫ (C_ext.proj ()).left ≫ prod.fst)).obj
      (projSpaceTwistingSheafOne (ExtIndex ep))) =
      LineBundleClass.mk ((InvertibleSheaf.pullback (ν0Ext C_ext)).obj
        ((InvertibleSheaf.pullback ((C_ext.proj ()).left ≫ prod.fst)).obj
          (projSpaceTwistingSheafOne (ExtIndex ep)))) := by
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      LineBundleClass.pullback_comp]
  rw [heq2]
  exact isAmple_pullback_of_isFinite (ν0Ext C_ext) _ h2

/-- Complex base change `Y0ℂ C_ext := Y0Ext C_ext ×_{Spec O} Spec ℂ`. -/
abbrev Y0ℂ [Countable O] (C_ext : RMExtNullClosure ep ιO) : Scheme.{0} :=
  pullback (sY0Ext C_ext) (Spec.map (CommRingCat.ofHom ιO))

/-- Line bundle `L0ℂ` on `Y0ℂ C_ext`. -/
abbrev L0ℂ [Countable O] (C_ext : RMExtNullClosure ep ιO) : InvertibleSheaf (Y0ℂ C_ext) :=
  (InvertibleSheaf.pullback (pullback.fst (sY0Ext C_ext) (Spec.map (CommRingCat.ofHom ιO)))).obj
    (L0Ext C_ext)

theorem isNormalScheme_and_locallyNoetherian_Y0ℂ [Countable O] [IsDomain O]
    [IsNoetherianRing O] [IsUniversallyJapanese O] (hιO : Function.Injective ιO)
    (C_ext : RMExtNullClosure ep ιO) :
    IsNormalScheme (Y0ℂ C_ext) ∧ IsLocallyNoetherian (Y0ℂ C_ext) := by
  have := isNormalScheme_Y0Ext C_ext
  have := isProper_sY0Ext C_ext
  exact isNormalScheme_and_locallyNoetherian_complexBaseChange (sY0Ext C_ext) ιO hιO

end NormalizationAndBaseChange

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
