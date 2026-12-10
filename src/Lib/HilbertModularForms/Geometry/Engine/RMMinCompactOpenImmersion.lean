module

public import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactDef
import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
import TauCeti.AlgebraicGeometry.Normalization.IsIso

/-!
# Identification of `ν⁻¹(X_0 ∖ C_fin)` with `U_ab^{norm}` and Open Immersion `U_ab ↪ M^min`

Over the open complement `V := rmCuspLocusCompl C0 ⊆ X_0`, where `Θ₀ : U_ab ⟶ V` is finite (under
`RMBadReductionCusp`), shows that the restriction of `M^min ⟶ X_0` to `V` factors through a finite
birational morphism `(rmMinCompactToNull π ⁻¹ᵁ V).toScheme ⟶ X.U_ab.toScheme`, which is an
isomorphism whenever `X.U_ab.toScheme` is normal (producing the open immersion `j : U_ab ↪ M^min`
whose complement is `ν⁻¹(rmCuspLocus C0)`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Over TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Over `V = rmCuspLocusCompl C0`, `ν⁻¹(V)` maps finitely onto `X.U_ab` compatibly with `π`, and
is isomorphic to `X.U_ab` whenever `X.U_ab` is normal. -/
theorem exists_finite_to_abelian_of_rmMinCompact {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ}
    {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] [Countable O]
    [TauCeti.Ring.IsUniversallyJapanese O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {π : C.scheme ⟶ C0.scheme} (hπ : π ≫ C0.proj () = C.proj 0)
    (hA3 : RMBadReductionCusp X π) :
    ∃ p : (rmMinCompactToNull π ⁻¹ᵁ rmCuspLocusCompl C0).toScheme ⟶ X.U_ab.toScheme,
      IsFinite p ∧
      p ≫ X.U_ab.ι ≫ π.left =
        (rmMinCompactToNull π ⁻¹ᵁ rmCuspLocusCompl C0).ι ≫ rmMinCompactToNull π ∧
      (IsNormalScheme X.U_ab.toScheme → IsIso p) := by
  have : AlgebraicGeometry.IsIntegral C.scheme.left := isIntegral_rmLevelClosure C
  have : AlgebraicGeometry.IsIntegral C0.scheme.left := isIntegral_rmNullClosure C C0
  have : IsProper π.left := isProper_thetaNullProjection π
  have : IsLocallyNoetherian C.scheme.left :=
    (rmLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO C).2
  have : QuasiCompact (rmMinCompactGenMap π) := inferInstance
  have : QuasiSeparated (rmMinCompactGenMap π) := inferInstance
  let V := rmCuspLocusCompl C0
  have h_eq := rmOpenAbelianLocus_eq_preimage_cuspLocusCompl X hπ hA3
  let f_V : X.U_ab.toScheme ⟶ V.toScheme := π.left.resLE V X.U_ab h_eq.le
  have : IsFinite f_V := isFinite_thetaNullProj_of_badReductionCusp X hπ hA3
  have : Nonempty X.U_ab := ⟨X.ηU X.τ₀ (IsLocalRing.closedPoint ℂ)⟩
  have : AlgebraicGeometry.IsIntegral X.U_ab.toScheme := isIntegral_of_isOpenImmersion X.U_ab.ι
  have hη_mem : genericPoint C.scheme.left ∈ X.U_ab :=
    TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem X.U_ab
  let η := C.scheme.left.fromSpecStalk (genericPoint C.scheme.left)
  have hrange : Set.range η ⊆ Set.range X.U_ab.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hx : x = IsLocalRing.closedPoint C.scheme.left.functionField := Subsingleton.elim _ _
    rw [hx, Scheme.fromSpecStalk_closedPoint]
    exact hη_mem
  let η_U : Spec C.scheme.left.functionField ⟶ X.U_ab.toScheme :=
    IsOpenImmersion.lift X.U_ab.ι η hrange
  have hηU : η_U ≫ X.U_ab.ι = η := IsOpenImmersion.lift_fac _ _ hrange
  let f := rmMinCompactGenMap π
  have hf_eq : f = (η_U ≫ f_V) ≫ V.ι := by
    dsimp [f, rmMinCompactGenMap]
    change η ≫ π.left = _
    rw [← hηU, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι]
  let s : Spec C.scheme.left.functionField ⟶ pullback f V.ι :=
    pullback.lift (𝟙 _) (η_U ≫ f_V) (by rw [Category.id_comp, hf_eq])
  have hfst_iso : IsIso (pullback.fst f V.ι) := ⟨⟨s, by
    apply pullback.hom_ext
    · simp [s]
    · rw [← cancel_mono V.ι, Category.assoc, Category.assoc, pullback.lift_snd_assoc,
        Category.id_comp, ← hf_eq, pullback.condition], by simp [s]⟩⟩
  let e₀ : pullback f V.ι ≅ Spec C.scheme.left.functionField := asIso (pullback.fst f V.ι)
  have hpb : pullback.snd f V.ι = (e₀.hom ≫ η_U) ≫ f_V := by
    rw [← cancel_mono V.ι, Category.assoc, Category.assoc, ← Category.assoc η_U f_V V.ι,
      ← hf_eq]
    dsimp [e₀]
    rw [pullback.condition]
  let q : (pullback.snd f V.ι).normalization ⟶ X.U_ab.toScheme :=
    (pullback.snd f V.ι).normalizationDesc (e₀.hom ≫ η_U) f_V hpb
  let e_norm : (rmMinCompactToNull π ⁻¹ᵁ V).toScheme ≅ (pullback.snd f V.ι).normalization :=
    (pullbackRestrictIsoRestrict f.fromNormalization V).symm ≪≫
      (asIso (f.normalizationPullback V.ι)).symm
  let p : (rmMinCompactToNull π ⁻¹ᵁ V).toScheme ⟶ X.U_ab.toScheme := e_norm.hom ≫ q
  have hp_fV : p ≫ f_V = (rmMinCompactToNull π).resLE V _ le_rfl := by
    rw [← cancel_mono V.ι, Scheme.Hom.resLE_comp_ι]
    have hq_fV : q ≫ f_V = (pullback.snd f V.ι).fromNormalization :=
      (pullback.snd f V.ι).normalizationDesc_comp _ _ hpb
    have h1 : (asIso (f.normalizationPullback V.ι)).inv ≫ (pullback.snd f V.ι).fromNormalization =
        pullback.snd f.fromNormalization V.ι := by
      rw [asIso_inv, IsIso.inv_comp_eq, Scheme.Hom.normalizationPullback_snd]
    change ((pullbackRestrictIsoRestrict f.fromNormalization V).inv ≫
      (asIso (f.normalizationPullback V.ι)).inv) ≫ q ≫ f_V ≫ V.ι =
      (f.fromNormalization ⁻¹ᵁ V).ι ≫ f.fromNormalization
    rw [Category.assoc, reassoc_of% hq_fV, reassoc_of% h1,
      ← pullback.condition, pullbackRestrictIsoRestrict_inv_fst_assoc]
  refine ⟨p, ?_, ?_, fun hNorm ↦ ?_⟩
  · have hfin_nu : IsFinite (rmMinCompactToNull π) :=
      (isFinite_and_isProper_rmMinCompact X hπ hA3).1
    have hfin_res : IsFinite (p ≫ f_V) := by
      rw [hp_fV, Scheme.Hom.resLE_eq_morphismRestrict]
      infer_instance
    exact IsFinite.of_comp p f_V
  · rw [← Scheme.Hom.resLE_comp_ι π.left h_eq.le, ← Category.assoc, hp_fV,
      Scheme.Hom.resLE_comp_ι]
  · suffices IsIso q by dsimp [p]; infer_instance
    rw [Scheme.Hom.isIso_normalizationDesc_iff]
    intro U hU
    set W := f_V ⁻¹ᵁ U
    have hW : IsAffineOpen W := hU.preimage f_V
    set g := e₀.hom ≫ η_U
    by_cases hW_ne : Nonempty W
    · set W' := X.U_ab.ι ''ᵁ W
      have hW' : IsAffineOpen W' := hW.image_of_isOpenImmersion X.U_ab.ι
      have hW'_ne : Nonempty W' := by
        obtain ⟨w, hw⟩ := hW_ne
        exact ⟨⟨X.U_ab.ι w, w, hw, rfl⟩⟩
      have hηW' : genericPoint C.scheme.left ∈ W' :=
        TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W'
      have hpre_eq : pullback.snd f V.ι ⁻¹ᵁ U = g ⁻¹ᵁ W := by simp [hpb, W]
      have hpre_eq' : pullback.snd f V.ι ⁻¹ᵁ U = e₀.hom ⁻¹ᵁ (η_U ⁻¹ᵁ W) := by
        rw [hpre_eq, Scheme.Hom.comp_preimage]
      have hg_app : g.appLE W (pullback.snd f V.ι ⁻¹ᵁ U) hpre_eq.le =
          (X.U_ab.ι.appIso W).inv ≫ η.app W' ≫
            (Spec C.scheme.left.functionField).presheaf.map
              (eqToHom (IsOpenImmersion.app_eq_invApp_app_of_comp_eq_aux η_U X.U_ab.ι η
                hηU.symm W)).op ≫
            e₀.hom.app (η_U ⁻¹ᵁ W) ≫
            (pullback f V.ι).presheaf.map (eqToHom hpre_eq').op := by
        rw [Scheme.Hom.appLE, Scheme.Hom.comp_app, IsOpenImmersion.lift_app]
        change ((X.U_ab.ι.appIso W).inv ≫ η.app W' ≫
            (Spec C.scheme.left.functionField).presheaf.map
              (eqToHom (IsOpenImmersion.app_eq_invApp_app_of_comp_eq_aux η_U X.U_ab.ι η
                hηU.symm W)).op ≫
            e₀.hom.app (η_U ⁻¹ᵁ W)) ≫
            (pullback f V.ι).presheaf.map (homOfLE hpre_eq'.le).op = _
        rw [Category.assoc, Category.assoc, Category.assoc,
          show (homOfLE hpre_eq'.le : pullback.snd f V.ι ⁻¹ᵁ U ⟶ e₀.hom ⁻¹ᵁ η_U ⁻¹ᵁ W) =
            eqToHom hpre_eq' from Subsingleton.elim _ _]
      let ψ : Γ(Spec C.scheme.left.functionField, η ⁻¹ᵁ W') ⟶
          Γ(pullback f V.ι, pullback.snd f V.ι ⁻¹ᵁ U) :=
        (Spec C.scheme.left.functionField).presheaf.map
            (eqToHom (IsOpenImmersion.app_eq_invApp_app_of_comp_eq_aux η_U X.U_ab.ι η
              hηU.symm W)).op ≫
          e₀.hom.app (η_U ⁻¹ᵁ W) ≫
          (pullback f V.ι).presheaf.map (eqToHom hpre_eq').op
      have : IsIso (e₀.hom.app (η_U ⁻¹ᵁ W)) :=
        Scheme.Hom.isIso_app e₀.hom _ (by simp [Scheme.Hom.opensRange_of_isIso])
      have hψ_iso : IsIso ψ := by dsimp [ψ]; infer_instance
      let eA : Γ(C.scheme.left, W') ≃+* Γ(X.U_ab.toScheme, W) :=
        (X.U_ab.ι.appIso W).commRingCatIsoToRingEquiv
      let eB : Γ(Spec C.scheme.left.functionField, η ⁻¹ᵁ W') ≃+*
          Γ(pullback f V.ι, pullback.snd f V.ι ⁻¹ᵁ U) :=
        (asIso ψ).commRingCatIsoToRingEquiv
      let : Algebra Γ(C.scheme.left, W') Γ(Spec C.scheme.left.functionField, η ⁻¹ᵁ W') :=
        (η.app W').hom.toAlgebra
      have hfrac_η : IsFractionRing Γ(C.scheme.left, W')
          Γ(Spec C.scheme.left.functionField, η ⁻¹ᵁ W') :=
        TauCeti.AlgebraicGeometry.Scheme.isFractionRing_app_fromSpecStalk_genericPoint hW'
      let : Algebra Γ(C.scheme.left, W') Γ(pullback f V.ι, pullback.snd f V.ι ⁻¹ᵁ U) :=
        (η.app W' ≫ ψ).hom.toAlgebra
      let eB_alg : Γ(Spec C.scheme.left.functionField, η ⁻¹ᵁ W') ≃ₐ[Γ(C.scheme.left, W')]
          Γ(pullback f V.ι, pullback.snd f V.ι ⁻¹ᵁ U) :=
        { toRingEquiv := eB, commutes' := fun _ ↦ rfl }
      have hfrac_W' : IsFractionRing Γ(C.scheme.left, W')
          Γ(pullback f V.ι, pullback.snd f V.ι ⁻¹ᵁ U) :=
        IsLocalization.isLocalization_of_algEquiv _ eB_alg
      let := (g.appLE W (pullback.snd f V.ι ⁻¹ᵁ U) hpre_eq.le).hom.toAlgebra
      have hfrac_W : IsFractionRing Γ(X.U_ab.toScheme, W)
          Γ(pullback f V.ι, pullback.snd f V.ι ⁻¹ᵁ U) := by
        refine IsFractionRing.of_ringEquiv_left eA.symm (fun x ↦ ?_)
        change (g.appLE W (pullback.snd f V.ι ⁻¹ᵁ U) hpre_eq.le).hom x =
          (η.app W' ≫ ψ).hom ((X.U_ab.ι.appIso W).inv x)
        rw [hg_app]
        rfl
      have : IsIntegrallyClosed Γ(X.U_ab.toScheme, W) :=
        hW.isIntegrallyClosed_iff_forall_stalk.mpr fun x _ ↦ IsNormalScheme.isIntegrallyClosed_stalk x
      refine ⟨IsFractionRing.injective _ _, fun s hs ↦ ?_⟩
      have h_comp_app : (pullback.snd f V.ι).app U =
          f_V.app U ≫ g.appLE W (pullback.snd f V.ι ⁻¹ᵁ U) hpre_eq.le := by
        rw [Scheme.Hom.congr_app hpb U, Scheme.Hom.comp_app]
        change (f_V.app U ≫ g.app W) ≫
            (pullback f V.ι).presheaf.map (eqToHom hpre_eq).op =
          f_V.app U ≫ g.app W ≫ (pullback f V.ι).presheaf.map (homOfLE hpre_eq.le).op
        rw [Category.assoc,
          show (eqToHom hpre_eq : pullback.snd f V.ι ⁻¹ᵁ U ⟶ g ⁻¹ᵁ W) =
            homOfLE hpre_eq.le from Subsingleton.elim _ _]
      have hs' : _root_.IsIntegral Γ(X.U_ab.toScheme, W) s := by
        obtain ⟨P, hP, hPe⟩ := hs
        refine ⟨P.map (f_V.app U).hom, hP.map _, ?_⟩
        rw [Polynomial.eval₂_map, RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp, ← h_comp_app]
        exact hPe
      exact IsIntegrallyClosed.isIntegral_iff.mp hs'
    · have hW_bot : W = ⊥ := by
        ext x
        exact ⟨fun hx ↦ (hW_ne ⟨⟨x, hx⟩⟩).elim, False.elim⟩
      have hpb_bot : pullback.snd f V.ι ⁻¹ᵁ U = ⊥ := by
        rw [hpb, Scheme.Hom.comp_preimage, show f_V ⁻¹ᵁ U = W from rfl, hW_bot,
          Scheme.Hom.preimage_bot]
      have : Subsingleton Γ(X.U_ab.toScheme, W) := by rw [hW_bot]; infer_instance
      have : Subsingleton Γ(pullback f V.ι, pullback.snd f V.ι ⁻¹ᵁ U) := by
        rw [hpb_bot]; infer_instance
      exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- When `X.U_ab.toScheme` is normal (e.g. smooth at odd `p ∤ d_F`), `U_ab` embeds as an open
subscheme `j : U_ab ↪ M^min` over `X_0` whose complement is `ν⁻¹(rmCuspLocus C0)`. -/
theorem exists_openImmersion_rmMinCompact_of_isNormalScheme {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] [Countable O]
    [TauCeti.Ring.IsUniversallyJapanese O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    [IsNormalScheme X.U_ab.toScheme]
    {π : C.scheme ⟶ C0.scheme} (hπ : π ≫ C0.proj () = C.proj 0)
    (hA3 : RMBadReductionCusp X π) :
    ∃ j : X.U_ab.toScheme ⟶ rmMinCompact π,
      IsOpenImmersion j ∧
      j ≫ rmMinCompactToNull π = X.U_ab.ι ≫ π.left ∧
      Set.range j = rmMinCompactToNull π ⁻¹' (rmCuspLocusCompl C0 : Set C0.scheme.left) := by
  obtain ⟨p, -, hp_comm, hp_iso⟩ := exists_finite_to_abelian_of_rmMinCompact X hπ hA3
  have : IsIso p := hp_iso inferInstance
  refine ⟨inv p ≫ (rmMinCompactToNull π ⁻¹ᵁ rmCuspLocusCompl C0).ι, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, ← hp_comm, IsIso.inv_hom_id_assoc]
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      (ConcreteCategory.bijective_of_isIso (inv p).base).2.range_eq,
      Set.image_univ, Scheme.Opens.range_ι]
    rfl

end Lib.HilbertModularForms.Geometry.Engine
