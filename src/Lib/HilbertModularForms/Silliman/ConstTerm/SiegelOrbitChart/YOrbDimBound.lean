module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.DVRDimRing
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.UnramifiedOrbitCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.UncondDimBound
public import TauCeti.RingTheory.KrullDimension.Integral
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Unconditional Stalk Dimension Bound `≤ g + 1` on `yOrbUnr` (`YOrbDimBound`)

Proves `ringKrullDim_stalk_yOrbUnr_le_finrank_add_one`: for any `x : yOrbUnr U 𝔫 o`,
`ringKrullDim ((yOrbUnr U 𝔫 o).presheaf.stalk x) ≤ [F : ℚ] + 1`, unconditionally
without `[IsFinite (yOrbμToMinCompact ...)]`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section YOrbDimBound

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma topologicalKrullDim_le_of_isIntegralHom {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsIntegralHom f] : topologicalKrullDim X ≤ topologicalKrullDim Y := by
  let U : Y.affineOpens → X.Opens := fun V ↦ f ⁻¹ᵁ V.1
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding (fun V ↦ (U V).ι)
    (fun V ↦ (U V).ι.isOpenEmbedding) fun x ↦ by
      obtain ⟨V, hV, hxV, _⟩ := exists_isAffineOpen_mem_and_subset
        (U := (⊤ : Y.Opens)) (TopologicalSpace.Opens.mem_top (f x))
      exact ⟨⟨V, hV⟩, ⟨x, hxV⟩, rfl⟩]
  refine iSup_le fun V ↦ ?_
  have hUV : IsAffineOpen (U V) := V.2.preimage f
  let _ : Algebra Γ(Y, V.1) Γ(X, f ⁻¹ᵁ V.1) := (f.app V.1).hom.toAlgebra
  have _ : Algebra.IsIntegral Γ(Y, V.1) Γ(X, f ⁻¹ᵁ V.1) := ⟨f.isIntegral_app V.1 V.2⟩
  have hdim_X : topologicalKrullDim (U V).toScheme = ringKrullDim Γ(X, f ⁻¹ᵁ V.1) := by
    rw [hUV.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq, topologicalKrullDim_Spec]
  have hdim_Y : ringKrullDim Γ(Y, V.1) = topologicalKrullDim V.1.toScheme := by
    rw [V.2.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq, topologicalKrullDim_Spec]
  rw [hdim_X]
  refine (@TauCeti.ringKrullDim_le_of_isIntegral Γ(Y, V.1) Γ(X, f ⁻¹ᵁ V.1) _ _ _ _).trans ?_
  rw [hdim_Y]
  exact V.1.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le

/-- Unconditional Krull-dimension bound `≤ [F : ℚ] + 1` at EVERY stalk of `yOrbUnr U 𝔫 o`. -/
theorem ringKrullDim_stalk_yOrbUnr_le_finrank_add_one
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (x : yOrbUnr U 𝔫 o) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    ringKrullDim ((yOrbUnr U 𝔫 o).presheaf.stalk x) ≤ (Module.finrank ℚ F : WithBot ℕ∞) + 1 := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let c₀ := orbitBaseClass 𝔫 o
  let KGlob := U.G.KGlob
  let KUnr := FractionRing U.S.OUnr
  let fK_glob := Spec.map (CommRingCat.ofHom (algebraMap U.G.OGlob KGlob))
  let fK_unr := Spec.map (CommRingCat.ofHom (algebraMap U.S.OUnr KUnr))
  have _ : IsProper (orbitBaseBase U.G 𝔫 c₀) := isProper_orbitBaseBase U.G 𝔫 c₀
  have _ : IsProper (yOrbBaseμ U.G 𝔫 c₀) := isProper_yOrbBaseμ U.G 𝔫 c₀
  have _ : IsProper (yOrbUnrBase U 𝔫 o) := isProper_yOrbUnrBase U 𝔫 o
  have _ : IsLocallyNoetherian (yOrbUnr U 𝔫 o) := isLocallyNoetherian_yOrbUnr U 𝔫 o
  have _ : IsNormalScheme (yOrbUnr U 𝔫 o) := isNormalScheme_yOrbUnr U 𝔫 o
  have hdim_yOrbμ : topologicalKrullDim (pullback (yOrbBaseμ U.G 𝔫 c₀) fK_glob : Scheme.{0}) ≤
      (Module.finrank ℚ F : WithBot ℕ∞) := by
    let p_K := pullback.map (yOrbBaseμ U.G 𝔫 c₀) fK_glob (orbitBaseBase U.G 𝔫 c₀) fK_glob
      (yOrbToBaseμ U.G 𝔫 c₀) (𝟙 _) (𝟙 _) rfl (Category.comp_id _)
    have hpb_pK : IsPullback (pullback.fst (yOrbBaseμ U.G 𝔫 c₀) fK_glob) p_K
        (yOrbToBaseμ U.G 𝔫 c₀) (pullback.fst (orbitBaseBase U.G 𝔫 c₀) fK_glob) := by
      have hbig := (IsPullback.of_hasPullback (yOrbBaseμ U.G 𝔫 c₀) fK_glob).flip
      rw [← show p_K ≫ pullback.snd (orbitBaseBase U.G 𝔫 c₀) fK_glob =
          pullback.snd (yOrbBaseμ U.G 𝔫 c₀) fK_glob from by simp [p_K]] at hbig
      exact (IsPullback.of_right hbig (by simp [p_K])
        (IsPullback.of_hasPullback (orbitBaseBase U.G 𝔫 c₀) fK_glob).flip).flip
    have _ : IsFinite (yOrbToBaseμ U.G 𝔫 c₀) := isFinite_yOrbToBaseμ U.G 𝔫 c₀
    have _ : IsFinite p_K := MorphismProperty.of_isPullback hpb_pK inferInstance
    exact (topologicalKrullDim_le_of_isIntegralHom p_K).trans
      (topologicalKrullDim_pullback_orbitBase_le hg U.G 𝔫 c₀)
  have _ : IsFractionRing U.G.OGlob KGlob := show IsFractionRing U.G.OGlob U.G.KGlob from inferInstance
  have hdim_yOrbUnr : topologicalKrullDim (pullback (yOrbUnrBase U 𝔫 o) fK_unr : Scheme.{0}) ≤
      (Module.finrank ℚ F : WithBot ℕ∞) := by
    rw [topologicalKrullDim_pullback_eq_of_isPullback' (K := KGlob) (K' := KUnr)
      U.S.toUnr U.S.toUnr_injective
      (IsPullback.of_hasPullback (yOrbBaseμ U.G 𝔫 c₀) (Spec.map (CommRingCat.ofHom U.S.toUnr)))]
    exact hdim_yOrbμ
  obtain ⟨W, hW, hxW, _⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : (yOrbUnr U 𝔫 o).Opens)) (TopologicalSpace.Opens.mem_top x)
  let S := Γ(yOrbUnr U 𝔫 o, W)
  let R_x := (yOrbUnr U 𝔫 o).presheaf.stalk x
  let Q := (hW.primeIdealOf ⟨x, hxW⟩).asIdeal
  have _ : IsDomain R_x := (isNormalScheme_iff_forall_stalk.mp inferInstance x).1
  let _ : Algebra S R_x := ((yOrbUnr U 𝔫 o).presheaf.germ W x hxW).hom.toAlgebra
  have _ : IsLocalization Q.primeCompl R_x := hW.isLocalization_stalk ⟨x, hxW⟩
  let _ : Algebra U.S.OUnr S := (Scheme.Spec.preimage (hW.fromSpec ≫ yOrbUnrBase U 𝔫 o)).unop.hom.toAlgebra
  have hφW : Spec.map (CommRingCat.ofHom (algebraMap U.S.OUnr S)) = hW.fromSpec ≫ yOrbUnrBase U 𝔫 o :=
    Scheme.Spec.map_preimage _
  have _ : Flat (yOrbUnrBase U 𝔫 o) := flat_yOrbUnrBase U 𝔫 o
  have _ : Flat (Spec.map (CommRingCat.ofHom (algebraMap U.S.OUnr S))) := hφW ▸ inferInstance
  have _ : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap U.S.OUnr S))) :=
    hφW ▸ inferInstance
  have _ : Algebra.FiniteType U.S.OUnr S := RingHom.finiteType_algebraMap.mp <|
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp inferInstance
  have _ : Module.Flat U.S.OUnr S := RingHom.flat_algebraMap_iff.mp <|
    (HasRingHomProperty.Spec_iff (P := @Flat)).mp inferInstance
  let p₀ : Ideal S := RingHom.ker (algebraMap S R_x)
  have _ : p₀.IsPrime := RingHom.ker_isPrime _
  let S₀ := S ⧸ p₀
  have _ : IsDomain S₀ := Ideal.Quotient.isDomain p₀
  let _ : Algebra U.S.OUnr S₀ := ((Ideal.Quotient.mk p₀).comp (algebraMap U.S.OUnr S)).toAlgebra
  have _ : IsScalarTower U.S.OUnr S S₀ := IsScalarTower.of_algebraMap_eq' rfl
  have _ : Algebra.FiniteType U.S.OUnr S₀ :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ U.S.OUnr p₀)
      (Ideal.Quotient.mkₐ_surjective U.S.OUnr p₀)
  let _ : Algebra U.S.OUnr R_x := ((algebraMap S R_x).comp (algebraMap U.S.OUnr S)).toAlgebra
  have _ : IsScalarTower U.S.OUnr S R_x := IsScalarTower.of_algebraMap_eq' rfl
  have _ : Module.Flat U.S.OUnr R_x :=
    have _ : Module.Flat S R_x := IsLocalization.flat R_x Q.primeCompl
    Module.Flat.trans U.S.OUnr S R_x
  have hOUnr_inj : Function.Injective (algebraMap U.S.OUnr S₀) := by
    intro r₁ r₂ hr
    have hr' : (algebraMap U.S.OUnr S₀) (r₁ - r₂) = 0 := by
      rw [RingHom.map_sub (algebraMap U.S.OUnr S₀), hr, sub_self]
    have hker : algebraMap U.S.OUnr S (r₁ - r₂) ∈ p₀ := Ideal.Quotient.eq_zero_iff_mem.mp hr'
    have h0_Rx : algebraMap U.S.OUnr R_x (r₁ - r₂) = 0 := hker
    by_contra hne
    have hne0 : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
    have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := R_x)
      (Algebra.linearMap U.S.OUnr KUnr) (IsFractionRing.injective U.S.OUnr KUnr)
    have h1_eq : (1 : R_x) ⊗ₜ[U.S.OUnr] algebraMap U.S.OUnr KUnr 1 =
        (1 : R_x) ⊗ₜ[U.S.OUnr] algebraMap U.S.OUnr KUnr 0 := by
      have hne_K : algebraMap U.S.OUnr KUnr (r₁ - r₂) ≠ 0 := by
        intro h0
        exact hne0 (IsFractionRing.injective U.S.OUnr KUnr (h0.trans (map_zero _).symm))
      have hu := IsUnit.mk0 (algebraMap U.S.OUnr KUnr (r₁ - r₂)) hne_K
      let inv : KUnr := (hu.unit⁻¹ : KUnrˣ)
      have hmul : algebraMap U.S.OUnr KUnr (r₁ - r₂) * inv = 1 := hu.mul_val_inv
      calc (1 : R_x) ⊗ₜ[U.S.OUnr] algebraMap U.S.OUnr KUnr 1
          = (1 : R_x) ⊗ₜ[U.S.OUnr] (1 : KUnr) := by rw [map_one]
        _ = (1 : R_x) ⊗ₜ[U.S.OUnr] (algebraMap U.S.OUnr KUnr (r₁ - r₂) * inv) := by rw [hmul]
        _ = (1 : R_x) ⊗ₜ[U.S.OUnr] ((r₁ - r₂) • inv) := by rw [Algebra.smul_def]
        _ = ((r₁ - r₂) • (1 : R_x)) ⊗ₜ[U.S.OUnr] inv := (TensorProduct.smul_tmul _ _ _).symm
        _ = (0 : R_x) ⊗ₜ[U.S.OUnr] inv := by
            rw [Algebra.smul_def (r₁ - r₂) (1 : R_x), mul_one, h0_Rx]
        _ = (1 : R_x) ⊗ₜ[U.S.OUnr] (0 : KUnr) := by simp
        _ = (1 : R_x) ⊗ₜ[U.S.OUnr] algebraMap U.S.OUnr KUnr 0 := by rw [map_zero]
    have htmul : (1 : R_x) ⊗ₜ[U.S.OUnr] (1 : U.S.OUnr) = (1 : R_x) ⊗ₜ[U.S.OUnr] (0 : U.S.OUnr) :=
      hinj h1_eq
    have hrid := congrArg (TensorProduct.rid U.S.OUnr R_x) htmul
    simp only [TensorProduct.rid_tmul, one_smul, zero_smul] at hrid
    exact one_ne_zero hrid
  have hF : FaithfulSMul U.S.OUnr S₀ :=
    (faithfulSMul_iff_algebraMap_injective U.S.OUnr S₀).mpr hOUnr_inj
  have hdim_loc_le : ringKrullDim (Localization ((nonZeroDivisors U.S.OUnr).map (algebraMap U.S.OUnr S₀))) ≤
      (Module.finrank ℚ F : WithBot ℕ∞) := by
    let M_S := (nonZeroDivisors U.S.OUnr).map (algebraMap U.S.OUnr S)
    let M_S₀ := (nonZeroDivisors U.S.OUnr).map (algebraMap U.S.OUnr S₀)
    let S_K := Localization M_S
    let S₀_K := Localization M_S₀
    let q_K : S_K →+* S₀_K := IsLocalization.map (M := M_S) (T := M_S₀) S₀_K (Ideal.Quotient.mk p₀)
      (by rintro _ ⟨o, ho, rfl⟩; exact Submonoid.mem_map.mpr ⟨o, ho, rfl⟩)
    have hq_surj : Function.Surjective q_K := by
      intro z
      obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.mk'_surjective
        ((nonZeroDivisors U.S.OUnr).map (algebraMap U.S.OUnr S₀)) z
      obtain ⟨o, ho, hso⟩ := s.2
      obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
      refine ⟨IsLocalization.mk' S_K a' ⟨algebraMap U.S.OUnr S o, Submonoid.mem_map.mpr ⟨o, ho, rfl⟩⟩, ?_⟩
      rw [← hz]; simp only [q_K, IsLocalization.map_mk']; congr 1
      exact Subtype.ext hso
    have hdim_q : ringKrullDim S₀_K ≤ ringKrullDim S_K := by
      refine iSup_le fun l ↦ ?_
      exact Order.LTSeries.length_le_krullDim
        ⟨l.length, fun i ↦ ⟨(l.toFun i).asIdeal.comap q_K, inferInstance⟩,
          fun i ↦ lt_of_le_of_ne (Ideal.comap_mono (l.step i).le) fun heq ↦
            (l.step i).ne (PrimeSpectrum.ext
              (Ideal.comap_injective_of_surjective q_K hq_surj (congrArg PrimeSpectrum.asIdeal heq)))⟩
    refine hdim_q.trans (le_trans ?_ hdim_yOrbUnr)
    let iW := pullback.map (hW.fromSpec ≫ yOrbUnrBase U 𝔫 o) fK_unr (yOrbUnrBase U 𝔫 o) fK_unr
      hW.fromSpec (𝟙 _) (𝟙 _) (by simp) (by simp)
    have hpbW : IsPullback iW (pullback.fst _ fK_unr) (pullback.fst (yOrbUnrBase U 𝔫 o) fK_unr) hW.fromSpec := by
      have hbig := (IsPullback.of_hasPullback (hW.fromSpec ≫ yOrbUnrBase U 𝔫 o) fK_unr).flip
      rw [← show iW ≫ pullback.snd (yOrbUnrBase U 𝔫 o) fK_unr =
          pullback.snd (hW.fromSpec ≫ yOrbUnrBase U 𝔫 o) fK_unr from by simp [iW]] at hbig
      exact IsPullback.of_right hbig (by simp [iW])
        (IsPullback.of_hasPullback (yOrbUnrBase U 𝔫 o) fK_unr).flip
    have _ : IsOpenImmersion iW := MorphismProperty.of_isPullback hpbW.flip inferInstance
    change ringKrullDim (Localization (Algebra.algebraMapSubmonoid S U.S.OUnr⁰)) ≤ _
    rw [ringKrullDim_eq_of_ringEquiv ((Localization.tensorLeftAlgEquiv U.S.OUnr⁰ S).symm.toRingEquiv.trans
        (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[U.S.OUnr] S)
          (IsLocalization.algEquiv U.S.OUnr⁰ (Localization U.S.OUnr⁰) KUnr)).toRingEquiv),
      ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (S ⊗[U.S.OUnr] KUnr)]
    change topologicalKrullDim (Spec (.of (S ⊗[U.S.OUnr] KUnr))) ≤ _
    rw [← (pullbackSpecIso U.S.OUnr S KUnr).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq, hφW]
    exact iW.isOpenEmbedding.isInducing.topologicalKrullDim_le
  have hdim_Rx_le : ringKrullDim R_x ≤ ringKrullDim S₀ := by
    refine iSup_le fun l ↦ ?_
    let f_loc : S₀ →+* R_x := Ideal.Quotient.lift p₀ (algebraMap S R_x) fun _ h ↦ h
    refine Order.LTSeries.length_le_krullDim
      ⟨l.length, fun i ↦ ⟨(l.toFun i).asIdeal.comap f_loc, inferInstance⟩,
        fun i ↦ lt_of_le_of_ne (Ideal.comap_mono (l.step i).le) fun heq ↦ ?_⟩
    let iso := IsLocalization.orderIsoOfPrime Q.primeCompl R_x
    have heq' : (l.toFun i.castSucc).asIdeal.comap (algebraMap S R_x) =
        (l.toFun i.succ).asIdeal.comap (algebraMap S R_x) := by
      have h1 := congrArg (Ideal.comap (Ideal.Quotient.mk p₀)) (congrArg PrimeSpectrum.asIdeal heq)
      have hfac : f_loc.comp (Ideal.Quotient.mk p₀) = algebraMap S R_x :=
        Ideal.Quotient.lift_comp_mk _ _ _
      rwa [Ideal.comap_comap, Ideal.comap_comap, hfac] at h1
    have hp_eq : (⟨(l.toFun i.castSucc).asIdeal, (l.toFun i.castSucc).isPrime⟩ : {p : Ideal R_x // p.IsPrime}) =
        ⟨(l.toFun i.succ).asIdeal, (l.toFun i.succ).isPrime⟩ :=
      iso.injective (Subtype.ext heq')
    exact (l.step i).ne (PrimeSpectrum.ext (congrArg Subtype.val hp_eq))
  refine hdim_Rx_le.trans ?_
  have h_succ := @ringKrullDim_le_succ_of_finiteType_over_dvr
    U.S.OUnr S₀ _ _ _ _ _ _ hF _ (Module.finrank ℚ F) hdim_loc_le
  simpa using h_succ

end YOrbDimBound

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
