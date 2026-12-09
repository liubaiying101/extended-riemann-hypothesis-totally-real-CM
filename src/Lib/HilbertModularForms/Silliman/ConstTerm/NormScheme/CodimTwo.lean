module

public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.UnramCuspTate
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.NormScheme
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.Tactic.HaveI

/-!
# Unconditional Boundary Codimension `≥ 2` & Multi-Cusp Transfer on `Y_norm U c L` (`CodimTwo`)

1. `generalizingMap_of_isIntegralHom_of_isDominant` & `coheight_map_le_coheight_of_isIntegralHom_of_isDominant`:
   Going-Down (`Mathlib.RingTheory.IntegralClosure.GoingDown`) for ANY integral dominant morphism
   `π : Y ⟶ Z` from an integral scheme `Y` to a normal integral scheme `Z`.
2. `two_le_coheight_Y_norm_boundary`: UNCONDITIONAL `∀ x ∉ U_norm U c L, 2 ≤ Order.coheight x`
   whenever `2 ≤ Module.finrank ℚ F`, together with `nonempty_U_norm` and `dense_U_norm`.
3. `formalCuspChartData_Y_norm` & `multiCuspTateModel_ofNormCover`: ready-to-plug transfer hooks
   from `FormalCuspChartData.ofFiniteCover` and `MultiCuspTateModel.ofLevelCover`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsLocalRing Limits NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
  TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.GAGA Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme

section GoingDownCodim

/-- **Going-Down for integral dominant morphisms to normal integral schemes:**
every integral dominant morphism `π : Y ⟶ Z` from an integral scheme `Y` to a normal integral
scheme `Z` is a generalizing map. -/
theorem generalizingMap_of_isIntegralHom_of_isDominant {Y Z : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Z] [IsNormalScheme Z]
    (π : Y ⟶ Z) [IsIntegralHom π] [IsDominant π] : GeneralizingMap π := by
  intro y z hz
  obtain ⟨W, hW, hπyW, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : Z.Opens))
    (Set.mem_univ (π y))
  have hzW : z ∈ W := hz.mem_open W.isOpen hπyW
  let W_Y := π ⁻¹ᵁ W
  have hW_Y : IsAffineOpen W_Y := hW.preimage π
  have hyW : y ∈ W_Y := hπyW
  have _ : Nonempty W := ⟨⟨π y, hπyW⟩⟩
  have _ : Nonempty W_Y := ⟨⟨y, hyW⟩⟩
  let A := Γ(Z, W)
  let B := Γ(Y, W_Y)
  let f : A →+* B := (π.app W).hom
  let _ : Algebra A B := f.toAlgebra
  have _ : IsDomain A := inferInstance
  have _ : IsDomain B := inferInstance
  have _ : Algebra.IsIntegral A B := ⟨π.isIntegral_app W hW⟩
  have _ : IsIntegrallyClosed A :=
    hW.isIntegrallyClosed_iff_forall_stalk.mpr fun x _ ↦ IsNormalScheme.isIntegrallyClosed_stalk x
  have hf_inj : Function.Injective f := by
    have hcomp := germToFunctionField_comp_dominantFunctionFieldMap π W
    have h1 : Function.Injective (Z.germToFunctionField W ≫ dominantFunctionFieldMap π) :=
      (dominantFunctionFieldMap π).hom.injective.comp (Z.germToFunctionField_injective W)
    rw [hcomp] at h1
    exact Function.Injective.of_comp h1
  have _ : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hf_inj
  have _ : Algebra.HasGoingDown A B := inferInstance
  have hgen_spec : GeneralizingMap (PrimeSpectrum.comap f) :=
    Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mp inferInstance
  have hcomm : Spec.map (π.app W) ≫ hW.fromSpec = hW_Y.fromSpec ≫ π := by
    have h := hW.SpecMap_appLE_fromSpec π hW_Y (le_refl W_Y)
    rwa [Scheme.Hom.appLE_eq_app] at h
  let p_y : Spec Γ(Y, W_Y) := hW_Y.primeIdealOf ⟨y, hyW⟩
  let p_z : Spec Γ(Z, W) := hW.primeIdealOf ⟨z, hzW⟩
  let p_πy : Spec Γ(Z, W) := hW.primeIdealOf ⟨π y, hπyW⟩
  have hp_comap : Spec.map (π.app W) p_y = p_πy := by
    apply hW.fromSpec.isOpenEmbedding.injective
    have h1 := congrArg (fun φ : Spec Γ(Y, W_Y) ⟶ Z ↦ φ p_y) hcomm
    change (Spec.map (π.app W) ≫ hW.fromSpec) p_y = _
    rw [h1, Scheme.Hom.comp_apply, hW_Y.fromSpec_primeIdealOf ⟨y, hyW⟩,
      hW.fromSpec_primeIdealOf ⟨π y, hπyW⟩]
  have hp_spec : (p_z : PrimeSpectrum A) ⤳ PrimeSpectrum.comap f p_y := by
    change (p_z : PrimeSpectrum A) ⤳ (Spec.map (π.app W) p_y : PrimeSpectrum A)
    rw [hp_comap]
    refine hW.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp ?_
    rwa [hW.fromSpec_primeIdealOf ⟨z, hzW⟩, hW.fromSpec_primeIdealOf ⟨π y, hπyW⟩]
  obtain ⟨q, hq_spec, hq_eq⟩ := hgen_spec hp_spec
  let q' : Spec Γ(Y, W_Y) := q
  refine ⟨hW_Y.fromSpec q', ?_, ?_⟩
  · have hsp : hW_Y.fromSpec q' ⤳ hW_Y.fromSpec p_y := hq_spec.map hW_Y.fromSpec.continuous
    rwa [hW_Y.fromSpec_primeIdealOf ⟨y, hyW⟩] at hsp
  · have h1 := congrArg (fun φ : Spec Γ(Y, W_Y) ⟶ Z ↦ φ q') hcomm.symm
    change (hW_Y.fromSpec ≫ π) q' = z
    rw [h1, Scheme.Hom.comp_apply]
    change hW.fromSpec (PrimeSpectrum.comap f q : Spec Γ(Z, W)) = z
    rw [hq_eq, hW.fromSpec_primeIdealOf ⟨z, hzW⟩]

/-- Coheight monotonicity under an integral dominant morphism from an integral scheme to a normal
integral scheme. -/
theorem coheight_map_le_coheight_of_isIntegralHom_of_isDominant {Y Z : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Z] [IsNormalScheme Z]
    (π : Y ⟶ Z) [IsIntegralHom π] [IsDominant π] (x : Y) :
    Order.coheight (π x) ≤ Order.coheight x :=
  (generalizingMap_of_isIntegralHom_of_isDominant π).coheight_apply_le_coheight π.continuous x

end GoingDownCodim

section BoundaryCodimTwo

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- **Unconditional `hcodim` on `Y_norm U c L` (`g ≥ 2`):**
every point of the closed complement `Y_norm U c L \ U_norm U c L` has `2 ≤ Order.coheight x`. -/
theorem two_le_coheight_Y_norm_boundary (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L]
    {x : Y_norm U c L} (hx : x ∉ U_norm U c L) :
    2 ≤ Order.coheight x := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsDedekindDomain U.G.OGlob := U.G.isDedekindDomain_OGlob
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  have : IsNormalScheme (Y_tame_unr U c) := isNormalScheme_Y_tame_unr U c
  let : AlgebraicGeometry.IsIntegral (Y_norm U c L) := isIntegral_Y_norm U c L
  have : IsIntegralHom (π_norm U c L) := isIntegralHom_π_norm U c L
  have : IsDominant (π_norm U c L) := isDominant_π_norm U c L
  have hx_tame : π_norm U c L x ∉ U_tame_unr U c := hx
  have h1 : 2 ≤ Order.coheight (π_norm U c L x) :=
    two_le_coheight_baseChange_rmMinCompactAug_boundary U.S.toUnr U.G.hιO hg
      (U.G.X c) (U.G.C_aug c) (U.G.hA3 c) U.S.flat_toUnr (π_norm U c L x) hx_tame
  exact h1.trans (coheight_map_le_coheight_of_isIntegralHom_of_isDominant (π_norm U c L) x)

theorem nonempty_U_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : (U_tame_unr U c : Set (Y_tame_unr U c)).Nonempty := by
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_rmMinCompactAug (U.G.X c) (U.G.C_aug c)
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  have : Flat (prY_tame_unr U c) := flat_prY_tame_unr U c
  have hdom_pr : IsDominant (prY_tame_unr U c) := by
    obtain ⟨y₀⟩ := (inferInstance : Nonempty (Y_tame_unr U c))
    obtain ⟨z, -, hzf⟩ := Flat.generalizingMap (prY_tame_unr U c)
      (genericPoint_specializes (prY_tame_unr U c y₀))
    refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset
      (closure_mono (Set.singleton_subset_iff.mpr ⟨z, hzf⟩))
      (genericPoint_spec (U.G.Y c)))⟩
  have hne_aug : (augMinCompactOpen (U.G.X c) (U.G.C_aug c) : Set (U.G.Y c)).Nonempty := by
    let τ₀ := (U.G.X c).τ₀
    let pt : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
    have hη_mem : genericPoint (U.G.Y c) ∈ augMinCompactOpen (U.G.X c) (U.G.C_aug c) := by
      have hdom_toNull : IsDominant (rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c)) :=
        (rmAugMinCompactData (U.G.X c) (U.G.C_aug c)).isDominant_toLo
      have hne_compl : (rmAugCuspLocusCompl (U.G.C0_aug c) : Set (U.G.C0_aug c).scheme.left).Nonempty := by
        refine ⟨rmAugNullMapToC0 (U.G.X c) (U.G.C0_aug c) ((U.G.X c).ηU τ₀ pt), ?_⟩
        change ((U.G.C0_aug c).proj ()).left (rmAugNullMapToC0 (U.G.X c) (U.G.C0_aug c) _) ∉
          rmAugCuspCharLocus U.G.OGlob _
        rw [← Scheme.Hom.comp_apply, rmAugNullMapToC0_comp_proj]
        exact rmAugNullMap_disjoint_rmAugCuspCharLocus (U.G.X c) _
      let : AlgebraicGeometry.IsIntegral (U.G.C0_aug c).scheme.left :=
        (rmAugMinCompactData (U.G.X c) (U.G.C_aug c)).integral_lo
      have hη0 : genericPoint (U.G.C0_aug c).scheme.left ∈ rmAugCuspLocusCompl (U.G.C0_aug c) :=
        ((genericPoint_spec _).mem_open_set_iff (rmAugCuspLocusCompl _).2).mpr
          (let ⟨w, hw⟩ := hne_compl; ⟨w, trivial, hw⟩)
      change rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c) (genericPoint (U.G.Y c)) ∈
        rmAugCuspLocusCompl (U.G.C0_aug c)
      rwa [Scheme.Hom.genericPoint_eq_of_isDominant]
    exact ⟨genericPoint (U.G.Y c), hη_mem⟩
  have hη_Y : genericPoint (U.G.Y c) ∈ augMinCompactOpen (U.G.X c) (U.G.C_aug c) :=
    ((genericPoint_spec (U.G.Y c)).mem_open_set_iff (augMinCompactOpen _ _).2).mpr
      (let ⟨w, hw⟩ := hne_aug; ⟨w, trivial, hw⟩)
  refine ⟨genericPoint (Y_tame_unr U c), ?_⟩
  change prY_tame_unr U c (genericPoint (Y_tame_unr U c)) ∈ augMinCompactOpen (U.G.X c) (U.G.C_aug c)
  rwa [(prY_tame_unr U c).genericPoint_eq_of_isDominant]

theorem nonempty_U_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] :
    (U_norm U c L : Set (Y_norm U c L)).Nonempty := by
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  let : AlgebraicGeometry.IsIntegral (Y_norm U c L) := isIntegral_Y_norm U c L
  have : IsDominant (π_norm U c L) := isDominant_π_norm U c L
  have hη_tame : genericPoint (Y_tame_unr U c) ∈ U_tame_unr U c :=
    ((genericPoint_spec (Y_tame_unr U c)).mem_open_set_iff (U_tame_unr U c).2).mpr
      (let ⟨w, hw⟩ := nonempty_U_tame_unr U c; ⟨w, trivial, hw⟩)
  refine ⟨genericPoint (Y_norm U c L), ?_⟩
  change π_norm U c L (genericPoint (Y_norm U c L)) ∈ U_tame_unr U c
  rwa [(π_norm U c L).genericPoint_eq_of_isDominant]

theorem dense_U_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] :
    Dense (U_norm U c L : Set (Y_norm U c L)) := by
  let : AlgebraicGeometry.IsIntegral (Y_norm U c L) := isIntegral_Y_norm U c L
  exact ((U_norm U c L).isOpen).dense (nonempty_U_norm U c L)

end BoundaryCodimTwo

section MultiCuspTransferHooks

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Transfers ANY `FormalCuspChartData` from `Y_tame_unr U c` to `Y_norm U c L` along the finite
normalization morphism `π_norm U c L` (automatically supplying normality, integrality, local
Noetherianity, stalk G-ring property, finiteness, and nonempty chart preimage). -/
def formalCuspChartData_Y_norm (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (L : Type) [Field L] [Algebra (K_tame_unr U c) L]
    [FiniteDimensional (K_tame_unr U c) L]
    (D_tame : FormalCuspChartData (F := F) U.S.OUnr (sY_tame_unr U c))
    (hdim_tame : ringKrullDim ((Y_tame_unr U c).presheaf.stalk D_tame.c) ≤ ringKrullDim D_tame.T)
    {L' : Submodule ℤ F} {M_hi' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL' : L' ≤ ((M_hi' : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U' : Subgroup (𝓞 F)ˣ} {hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L'}
    (ι_T : D_tame.T →+* FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' U.S.OUnr)
    (hι_inj : Function.Injective ι_T) (hι_int : ι_T.IsIntegral)
    (hι_const : ∀ o : U.S.OUnr,
      ι_T (FormalRingQ0Lat.constHom U.S.OUnr o) = FormalRingQ0Lat.constHom U.S.OUnr o)
    (qExpK : letI : AlgebraicGeometry.IsIntegral (Y_norm U c L) := isIntegral_Y_norm U c L
      letI : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' U.S.OUnr) :=
        isDomain_formalRingQ0Lat
      (Y_norm U c L).functionField →+*
        FractionRing (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' U.S.OUnr))
    (hqExpK : ∀ b : Γ(Y_tame_unr U c, D_tame.W),
      letI : AlgebraicGeometry.IsIntegral (Y_norm U c L) := isIntegral_Y_norm U c L
      letI : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' U.S.OUnr) :=
        isDomain_formalRingQ0Lat
      haveI : Nonempty (π_norm U c L ⁻¹ᵁ D_tame.W : (Y_norm U c L).Opens) := by
        let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
        have : IsDominant (π_norm U c L) := isDominant_π_norm U c L
        have hη : genericPoint (Y_tame_unr U c) ∈ D_tame.W :=
          ((genericPoint_spec _).mem_open_set_iff D_tame.W.2).mpr ⟨D_tame.c, trivial, D_tame.hc_mem⟩
        exact ⟨⟨genericPoint (Y_norm U c L), by
          change π_norm U c L (genericPoint (Y_norm U c L)) ∈ D_tame.W
          rwa [(π_norm U c L).genericPoint_eq_of_isDominant]⟩⟩
      qExpK ((Y_norm U c L).germToFunctionField (π_norm U c L ⁻¹ᵁ D_tame.W)
          ((π_norm U c L).app D_tame.W b)) =
        algebraMap _ _ (ι_T (D_tame.φ b))) :
    FormalCuspChartData (F := F) U.S.OUnr (sY_norm U c L) :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  letI : IsLocallyNoetherian (Y_tame_unr U c) := isLocallyNoetherian_Y_tame_unr U c
  letI : AlgebraicGeometry.IsIntegral (Y_norm U c L) := isIntegral_Y_norm U c L
  letI : IsLocallyNoetherian (Y_norm U c L) := isLocallyNoetherian_Y_norm U c L
  letI : IsFinite (π_norm U c L) := isFinite_π_norm U c L
  have hW_ne : Nonempty (π_norm U c L ⁻¹ᵁ D_tame.W : (Y_norm U c L).Opens) := by
    let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    have : IsDominant (π_norm U c L) := isDominant_π_norm U c L
    have hη : genericPoint (Y_tame_unr U c) ∈ D_tame.W :=
      ((genericPoint_spec _).mem_open_set_iff D_tame.W.2).mpr ⟨D_tame.c, trivial, D_tame.hc_mem⟩
    exact ⟨⟨genericPoint (Y_norm U c L), by
      change π_norm U c L (genericPoint (Y_norm U c L)) ∈ D_tame.W
      rwa [(π_norm U c L).genericPoint_eq_of_isDominant]⟩⟩
  FormalCuspChartData.ofFiniteCover D_tame hdim_tame (isNormalScheme_Y_norm U c L)
    (isGRing_stalk_Y_norm U c L) (π_norm U c L) rfl hW_ne ι_T hι_inj hι_int hι_const qExpK hqExpK

/-- Direct `MultiCuspTateModel` transfer hook specializing `MultiCuspTateModel.ofLevelCover` to any
`S7LevelCoverInput` over `U.E` (`U.E.O' = U.S.OUnr`). -/
def multiCuspTateModel_ofNormCover {𝔫 : (Ideal (𝓞 F))⁰}
    (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (Lcov : S7LevelCoverInput p F 𝔫) (hE : Lcov.E = U.E)
    (Q : S7QuotientProjModel Lcov)
    (hπ_over : projection Lcov.σY' Q.hσ ≫ Q.sBase = Lcov.sY')
    (chart : CuspPUnramFin p 𝔫 →
      letI : IsAdicComplete (maximalIdeal Lcov.E.O') Lcov.E.O' := hE ▸ U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) Lcov.E.O' Lcov.sY')
    (hsec_dia : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      letI : IsAdicComplete (maximalIdeal Lcov.E.O') Lcov.E.O' := hE ▸ U.S.isAdicComplete_oUnr
      (chart ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩).section_ ≫
          projection Lcov.σY' Q.hσ =
        (chart ⟨mkAdelicCusp 𝔫 g, hg⟩).section_ ≫ projection Lcov.σY' Q.hσ) :
    letI : IsAdicComplete (maximalIdeal Lcov.E.O') Lcov.E.O' := hE ▸ U.S.isAdicComplete_oUnr
    MultiCuspTateModel P p 𝔫 Lcov.E.O' :=
  letI : IsAdicComplete (maximalIdeal Lcov.E.O') Lcov.E.O' := hE ▸ U.S.isAdicComplete_oUnr
  MultiCuspTateModel.ofLevelCover Q hπ_over chart hsec_dia

end MultiCuspTransferHooks

end Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
