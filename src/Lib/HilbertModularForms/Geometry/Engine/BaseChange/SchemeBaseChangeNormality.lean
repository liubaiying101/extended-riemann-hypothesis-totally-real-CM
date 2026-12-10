module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.SerreNormalityGlue
import TauCeti.RingTheory.AdicCompletion.DiscreteValuationRing

/-!
# Scheme-Level Base Change Normality (`O_glob → R_loc → O_unr`)

Transfers normality of locally finite-type normal schemes along DVR-to-DVR local extensions with
`𝔪_R S = 𝔪_S` and surjective residue map, and applies it to
`O_glob → R_loc := Localization.AtPrime 𝔭 → O_unr := AdicCompletion (maximalIdeal R_loc) R_loc`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits
open TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange

/-- Scheme-level DVR-to-DVR base change of normality for locally finite-type normal schemes. -/
theorem isNormalScheme_pullback_of_locallyOfFiniteType_dvr
    {R S : Type} [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S]
    [Module.Flat R S] [Algebra (FractionRing R) (FractionRing S)]
    [IsScalarTower R (FractionRing R) (FractionRing S)]
    (hmaxRS : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (hsurj : Function.Surjective ((residue S).comp (algebraMap R S)))
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of R)) [LocallyOfFiniteType f] [IsNormalScheme Y] :
    IsNormalScheme (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R S)))) := by
  refine (isNormalScheme_iff_openCover
    (Scheme.Pullback.openCoverOfLeft Y.affineOpenCover.openCover f _)).mpr fun i₀ ↦ ?_
  let i : Y.affineOpenCover.I₀ := i₀
  have : IsOpenImmersion (Y.affineOpenCover.openCover.f i) := Y.affineOpenCover.map_prop i
  have h_comp_lft : LocallyOfFiniteType (Y.affineOpenCover.openCover.f i ≫ f) :=
    locallyOfFiniteType_comp _ _
  let B := Y.affineOpenCover.X i
  let φ : CommRingCat.of R ⟶ B := Spec.preimage (Y.affineOpenCover.openCover.f i ≫ f)
  have hφ_eq : Spec.map φ = Y.affineOpenCover.openCover.f i ≫ f := Spec.map_preimage _
  have h_lft : LocallyOfFiniteType (Spec.map φ) := hφ_eq.symm ▸ h_comp_lft
  have hφ_ft : φ.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp h_lft
  let _ : Algebra R B := φ.hom.toAlgebra
  have : Algebra.FiniteType R B := RingHom.finiteType_algebraMap.mp hφ_ft
  have hB := (isNormalScheme_Spec_iff_forall_localization B).mp
    (IsNormalScheme.openCover Y.affineOpenCover.openCover i)
  have hSB := (isNormalScheme_Spec_iff_forall_localization (.of (S ⊗[R] B))).mpr
    (forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_dvr_baseChange hmaxRS hsurj hB)
  let e : pullback (Y.affineOpenCover.openCover.f i ≫ f)
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) ≅ Spec (.of (S ⊗[R] B)) :=
    pullback.congrHom hφ_eq.symm rfl ≪≫ pullbackSymmetry _ _ ≪≫ pullbackSpecIso R S B
  have hU : IsNormalScheme (pullback (Y.affineOpenCover.openCover.f i ≫ f)
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :=
    @IsNormalScheme.of_isOpenImmersion _ _ e.hom (IsOpenImmersion.of_isIso e.hom) hSB
  exact hU

/-- Combined `O_glob → R_loc → O_unr` scheme normality transfer: for a Dedekind domain `O_glob`
of characteristic `0`, a prime `𝔭 ≠ ⊥`, `R_loc := Localization.AtPrime 𝔭`, and
`O_unr := AdicCompletion (maximalIdeal R_loc) R_loc`, any locally finite-type normal scheme
`Y ⟶ Spec O_glob` pulls back to a normal scheme over `Spec O_unr`. -/
theorem isNormalScheme_pullback_dedekind_to_adicCompletion
    {O : Type} [CommRing O] [CharZero O] [IsDedekindDomain O]
    (𝔭 : Ideal O) [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥)
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of O)) [LocallyOfFiniteType f] [IsNormalScheme Y] :
    let R_loc := Localization.AtPrime 𝔭
    let O_unr := AdicCompletion (maximalIdeal R_loc) R_loc
    IsNormalScheme (pullback f (Spec.map (CommRingCat.ofHom
      ((algebraMap R_loc O_unr).comp (algebraMap O R_loc))))) := by
  intro R_loc O_unr
  have : IsDiscreteValuationRing R_loc :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O h𝔭 R_loc
  have : CharZero R_loc := ⟨fun a b hab ↦ Nat.cast_injective (R := O)
    (IsLocalization.injective R_loc 𝔭.primeCompl_le_nonZeroDivisors
      (by simpa only [map_natCast] using hab))⟩
  have hinj : Function.Injective (algebraMap R_loc O_unr) :=
    AdicCompletion.of_injective_iff.mpr inferInstance
  have hinj_comp : Function.Injective
      ((algebraMap O_unr (FractionRing O_unr)).comp (algebraMap R_loc O_unr)) :=
    (IsFractionRing.injective O_unr (FractionRing O_unr)).comp hinj
  let φfrac : FractionRing R_loc →+* FractionRing O_unr :=
    IsFractionRing.lift hinj_comp
  let _ : Algebra (FractionRing R_loc) (FractionRing O_unr) := φfrac.toAlgebra
  have : IsScalarTower R_loc (FractionRing R_loc) (FractionRing O_unr) :=
    .of_algebraMap_eq fun r ↦
      (IsFractionRing.lift_algebraMap hinj_comp r).symm
  have hmax : (maximalIdeal R_loc).map (algebraMap R_loc O_unr) = maximalIdeal O_unr :=
    (TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le le_rfl (IsNoetherian.noetherian _)).symm
  have hsurj : Function.Surjective ((residue O_unr).comp (algebraMap R_loc O_unr)) := by
    intro y
    obtain ⟨x, rfl⟩ := residue_surjective y
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
      (AdicCompletion.evalOneₐ (maximalIdeal R_loc) x)
    refine ⟨r, ?_⟩
    rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      ← hmax, ← AdicCompletion.ker_evalOneₐ_eq_map _ (IsNoetherian.noetherian _),
      RingHom.mem_ker, map_sub, sub_eq_zero]
    exact hr.trans (by simp)
  have : IsNormalScheme (pullback f (Spec.map (CommRingCat.ofHom (algebraMap O R_loc)))) :=
    isNormalScheme_pullback_localization 𝔭.primeCompl f
  have hnorm_unr := isNormalScheme_pullback_of_locallyOfFiniteType_dvr hmax hsurj
    (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O R_loc))))
  let g₁ := Spec.map (CommRingCat.ofHom (algebraMap O R_loc))
  let g₂ := Spec.map (CommRingCat.ofHom (algebraMap R_loc O_unr))
  have hfac : Spec.map (CommRingCat.ofHom ((algebraMap R_loc O_unr).comp (algebraMap O R_loc))) =
      g₂ ≫ g₁ := by
    rw [← Spec.map_comp]; rfl
  let e : pullback f (Spec.map (CommRingCat.ofHom ((algebraMap R_loc O_unr).comp (algebraMap O R_loc)))) ≅
      pullback (pullback.snd f g₁) g₂ :=
    pullback.congrHom rfl hfac ≪≫ (pullbackLeftPullbackSndIso f g₁ g₂).symm
  have : IsOpenImmersion e.hom := IsOpenImmersion.of_isIso e.hom
  exact IsNormalScheme.of_isOpenImmersion e.hom

end Lib.HilbertModularForms.Geometry.Engine.BaseChange
