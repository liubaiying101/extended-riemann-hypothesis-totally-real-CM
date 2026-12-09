module

public import Lib.General.Geometry.DenseComplexPoints
public import Lib.HilbertModularForms.Geometry.Engine.MinCompactData
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Lib.HilbertModularForms.Geometry.Engine.CodimTwoFiniteFiber
import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactKrullAux
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Normalization.IsIso

/-!
# Open Immersion and Boundary Codimension ≥ 2 for `MinCompactData`

Ports `RMMinCompactOpenImmersion` and `RMMinCompactCodimTwo` to `MinCompactData O ιO`:
- `MinCompactData.exists_finite_to_U` and `MinCompactData.exists_openImmersion_of_isNormalScheme`;
- `MinCompactData.two_le_topologicalKrullDim_genericFiber`,
  `MinCompactData.isClosed_in_fiber_boundary`, and `MinCompactData.two_le_coheight_boundary`;
- `two_le_topologicalKrullDim_genericFiber_of_holomorphicImmersion`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Over TauCeti.AlgebraicGeometry TauCeti.Ring
open scoped nonZeroDivisors Topology TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

section FiniteToU
variable {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ} (D : MinCompactData O ιO)

/-- Generic-point morphism `Spec K(X_up) ⟶ D.U` lifting `fromSpecStalk (genericPoint D.X_up.left)`. -/
def MinCompactData.genU : Spec D.X_up.left.functionField ⟶ D.U.toScheme :=
  haveI : Nonempty D.U := ⟨D.ηU (IsLocalRing.closedPoint ℂ)⟩
  haveI : AlgebraicGeometry.IsIntegral D.U.toScheme := isIntegral_of_isOpenImmersion D.U.ι
  IsOpenImmersion.lift D.U.ι (D.X_up.left.fromSpecStalk (genericPoint D.X_up.left)) (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, show x = IsLocalRing.closedPoint D.X_up.left.functionField from
      Subsingleton.elim _ _, Scheme.fromSpecStalk_closedPoint]
    exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem D.U)

omit [IsNoetherianRing O] in
@[simp, reassoc]
lemma MinCompactData.genU_comp_ι :
    D.genU ≫ D.U.ι = D.X_up.left.fromSpecStalk (genericPoint D.X_up.left) :=
  IsOpenImmersion.lift_fac _ _ _

omit [IsNoetherianRing O] in
lemma MinCompactData.genMap_eq_genU [IsUniversallyJapanese O] (hA3 : D.BadReductionCusp) :
    D.genMap = (D.genU ≫ D.π.left.resLE D.C_finCompl D.U (D.U_eq_preimage_compl hA3).le) ≫
      D.C_finCompl.ι := by
  dsimp [MinCompactData.genMap]
  rw [← D.genU_comp_ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι]

omit [IsNoetherianRing O] in
lemma MinCompactData.fst_pullback_genMap_isIso [IsUniversallyJapanese O] (hA3 : D.BadReductionCusp) :
    IsIso (pullback.fst D.genMap D.C_finCompl.ι) := by
  let f_V := D.π.left.resLE D.C_finCompl D.U (D.U_eq_preimage_compl hA3).le
  refine ⟨⟨pullback.lift (𝟙 _) (D.genU ≫ f_V) (by rw [Category.id_comp, ← D.genMap_eq_genU hA3]),
    ?_, by simp⟩⟩
  apply pullback.hom_ext
  · simp
  · rw [← cancel_mono D.C_finCompl.ι, Category.assoc, Category.assoc, pullback.lift_snd_assoc,
      Category.id_comp, ← D.genMap_eq_genU hA3, pullback.condition]

/-- Auxiliary normalization morphism into `D.U.toScheme` for `MinCompactData.finiteToU`. -/
def MinCompactData.finiteToUq [IsUniversallyJapanese O] (hA3 : D.BadReductionCusp) :
    letI : IsLocallyNoetherian D.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D.X_up.hom
    letI : QuasiCompact D.genMap := inferInstance; letI : QuasiSeparated D.genMap := inferInstance
    (pullback.snd D.genMap D.C_finCompl.ι).normalization ⟶ D.U.toScheme :=
  letI : IsLocallyNoetherian D.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D.X_up.hom
  letI : QuasiCompact D.genMap := inferInstance; letI : QuasiSeparated D.genMap := inferInstance
  let V := D.C_finCompl; let f_V := D.π.left.resLE V D.U (D.U_eq_preimage_compl hA3).le
  haveI : IsFinite f_V := D.isFinite_resLE hA3; haveI : Nonempty D.U := ⟨D.ηU (IsLocalRing.closedPoint ℂ)⟩
  haveI : AlgebraicGeometry.IsIntegral D.U.toScheme := isIntegral_of_isOpenImmersion D.U.ι
  haveI : IsIso (pullback.fst D.genMap V.ι) := D.fst_pullback_genMap_isIso hA3
  let e₀ := asIso (pullback.fst D.genMap V.ι)
  (pullback.snd D.genMap V.ι).normalizationDesc (e₀.hom ≫ D.genU) f_V (by
    rw [← cancel_mono V.ι, Category.assoc, Category.assoc, ← Category.assoc D.genU f_V V.ι,
      ← D.genMap_eq_genU hA3]; dsimp [e₀]; rw [pullback.condition])

/-- Canonical finite morphism `(D.toLo ⁻¹ᵁ D.C_finCompl).toScheme ⟶ D.U.toScheme`
over `D.X_lo.left`. -/
def MinCompactData.finiteToU [IsUniversallyJapanese O] (hA3 : D.BadReductionCusp) :
    (D.toLo ⁻¹ᵁ D.C_finCompl).toScheme ⟶ D.U.toScheme :=
  letI : IsLocallyNoetherian D.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D.X_up.hom
  letI : QuasiCompact D.genMap := inferInstance; letI : QuasiSeparated D.genMap := inferInstance
  ((pullbackRestrictIsoRestrict D.genMap.fromNormalization D.C_finCompl).symm ≪≫
    (asIso (D.genMap.normalizationPullback D.C_finCompl.ι)).symm).hom ≫ D.finiteToUq hA3

end FiniteToU

/-- `D.finiteToU` is finite, commutes with `D.π.left` and `D.toLo`, is an isomorphism when
`D.U.toScheme` is normal, and maps any generic lift of `D.genMap.toNormalization` to `D.genU`. -/
theorem MinCompactData.finiteToU_spec {O : Type} [CommRing O] [IsNoetherianRing O]
    [IsUniversallyJapanese O] {ιO : O →+* ℂ}
    (D : MinCompactData O ιO) (hA3 : D.BadReductionCusp) :
    IsFinite (D.finiteToU hA3) ∧
      D.finiteToU hA3 ≫ D.U.ι ≫ D.π.left = (D.toLo ⁻¹ᵁ D.C_finCompl).ι ≫ D.toLo ∧
      (IsNormalScheme D.U.toScheme → IsIso (D.finiteToU hA3)) ∧
      (∀ g : Spec D.X_up.left.functionField ⟶ (D.toLo ⁻¹ᵁ D.C_finCompl).toScheme,
        letI : IsLocallyNoetherian D.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D.X_up.hom
        letI : QuasiCompact D.genMap := inferInstance; letI : QuasiSeparated D.genMap := inferInstance
        g ≫ (D.toLo ⁻¹ᵁ D.C_finCompl).ι = D.genMap.toNormalization → g ≫ D.finiteToU hA3 = D.genU) := by
  have : IsLocallyNoetherian D.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D.X_up.hom
  have : QuasiCompact D.genMap := inferInstance; have : QuasiSeparated D.genMap := inferInstance
  let V := D.C_finCompl; have h_eq := D.U_eq_preimage_compl hA3
  let f_V := D.π.left.resLE V D.U h_eq.le; have : IsFinite f_V := D.isFinite_resLE hA3
  have : Nonempty D.U := ⟨D.ηU (IsLocalRing.closedPoint ℂ)⟩
  have : AlgebraicGeometry.IsIntegral D.U.toScheme := isIntegral_of_isOpenImmersion D.U.ι
  let η := D.X_up.left.fromSpecStalk (genericPoint D.X_up.left)
  let η_U := D.genU; have hηU : η_U ≫ D.U.ι = η := D.genU_comp_ι; let f := D.genMap
  have : IsIso (pullback.fst f V.ι) := D.fst_pullback_genMap_isIso hA3; let e₀ := asIso (pullback.fst f V.ι)
  have hpb : pullback.snd f V.ι = (e₀.hom ≫ η_U) ≫ f_V := by
    rw [← cancel_mono V.ι, Category.assoc, Category.assoc, ← Category.assoc η_U f_V V.ι,
      ← D.genMap_eq_genU hA3]; dsimp [e₀]; rw [pullback.condition]
  let q := D.finiteToUq hA3
  let e_norm : (D.toLo ⁻¹ᵁ V).toScheme ≅ (pullback.snd f V.ι).normalization :=
    (pullbackRestrictIsoRestrict f.fromNormalization V).symm ≪≫ (asIso (f.normalizationPullback V.ι)).symm
  let p : (D.toLo ⁻¹ᵁ V).toScheme ⟶ D.U.toScheme := e_norm.hom ≫ q
  have hp_def : D.finiteToU hA3 = p := rfl; rw [hp_def]
  have hp_fV : p ≫ f_V = D.toLo.resLE V _ le_rfl := by
    rw [← cancel_mono V.ι, Scheme.Hom.resLE_comp_ι]
    have hq_fV : q ≫ f_V = (pullback.snd f V.ι).fromNormalization := by
      dsimp only [q, MinCompactData.finiteToUq]; exact (pullback.snd f V.ι).normalizationDesc_comp _ _ _
    have h1 : (asIso (f.normalizationPullback V.ι)).inv ≫ (pullback.snd f V.ι).fromNormalization =
        pullback.snd f.fromNormalization V.ι := by rw [asIso_inv, IsIso.inv_comp_eq, Scheme.Hom.normalizationPullback_snd]
    change ((pullbackRestrictIsoRestrict f.fromNormalization V).inv ≫ (asIso (f.normalizationPullback V.ι)).inv) ≫
      q ≫ f_V ≫ V.ι = (f.fromNormalization ⁻¹ᵁ V).ι ≫ f.fromNormalization
    rw [Category.assoc, reassoc_of% hq_fV, reassoc_of% h1, ← pullback.condition, pullbackRestrictIsoRestrict_inv_fst_assoc]
  refine ⟨?_, ?_, fun hNorm ↦ ?_, fun g0 hg0 ↦ ?_⟩
  · have hfin_nu : IsFinite D.toLo := (D.isFinite_and_isProper_minCompact hA3).1
    have hfin_res : IsFinite (p ≫ f_V) := by rw [hp_fV, Scheme.Hom.resLE_eq_morphismRestrict]; infer_instance
    exact IsFinite.of_comp p f_V
  · rw [← Scheme.Hom.resLE_comp_ι D.π.left h_eq.le, ← Category.assoc, hp_fV, Scheme.Hom.resLE_comp_ι]
  · suffices IsIso q by dsimp only [p]; exact IsIso.comp_isIso
    dsimp only [q, MinCompactData.finiteToUq]; rw [Scheme.Hom.isIso_normalizationDesc_iff]; intro W_lo hW_lo
    set W := f_V ⁻¹ᵁ W_lo; have hW : IsAffineOpen W := hW_lo.preimage f_V; set g := e₀.hom ≫ η_U
    by_cases hW_ne : Nonempty W
    · set W' := D.U.ι ''ᵁ W; have hW' : IsAffineOpen W' := hW.image_of_isOpenImmersion D.U.ι
      have hW'_ne : Nonempty W' := let ⟨w, hw⟩ := hW_ne; ⟨⟨D.U.ι w, w, hw, rfl⟩⟩
      have hηW' : genericPoint D.X_up.left ∈ W' := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W'
      have hpre_eq : pullback.snd f V.ι ⁻¹ᵁ W_lo = g ⁻¹ᵁ W := by simp [hpb, W]
      have hpre_eq' : pullback.snd f V.ι ⁻¹ᵁ W_lo = e₀.hom ⁻¹ᵁ (η_U ⁻¹ᵁ W) := by rw [hpre_eq, Scheme.Hom.comp_preimage]
      let ψ : Γ(Spec D.X_up.left.functionField, η ⁻¹ᵁ W') ⟶ Γ(pullback f V.ι, pullback.snd f V.ι ⁻¹ᵁ W_lo) :=
        (Spec D.X_up.left.functionField).presheaf.map
            (eqToHom (IsOpenImmersion.app_eq_invApp_app_of_comp_eq_aux η_U D.U.ι η hηU.symm W)).op ≫
          e₀.hom.app (η_U ⁻¹ᵁ W) ≫ (pullback f V.ι).presheaf.map (eqToHom hpre_eq').op
      have hg_app : g.appLE W (pullback.snd f V.ι ⁻¹ᵁ W_lo) hpre_eq.le = (D.U.ι.appIso W).inv ≫ η.app W' ≫ ψ := by
        rw [Scheme.Hom.appLE, Scheme.Hom.comp_app]
        dsimp only [η_U, MinCompactData.genU]; rw [IsOpenImmersion.lift_app]
        change ((D.U.ι.appIso W).inv ≫ η.app W' ≫ (Spec D.X_up.left.functionField).presheaf.map
            (eqToHom (IsOpenImmersion.app_eq_invApp_app_of_comp_eq_aux η_U D.U.ι η hηU.symm W)).op ≫
            e₀.hom.app (η_U ⁻¹ᵁ W)) ≫ (pullback f V.ι).presheaf.map (homOfLE hpre_eq'.le).op = _
        rw [Category.assoc, Category.assoc, Category.assoc,
          show (homOfLE hpre_eq'.le : pullback.snd f V.ι ⁻¹ᵁ W_lo ⟶ e₀.hom ⁻¹ᵁ η_U ⁻¹ᵁ W) =
            eqToHom hpre_eq' from Subsingleton.elim _ _]
      have : IsIso (e₀.hom.app (η_U ⁻¹ᵁ W)) := Scheme.Hom.isIso_app e₀.hom _ (by simp [Scheme.Hom.opensRange_of_isIso])
      have hψ_iso : IsIso ψ := by dsimp [ψ]; infer_instance
      let eA := (D.U.ι.appIso W).commRingCatIsoToRingEquiv; let eB := (asIso ψ).commRingCatIsoToRingEquiv
      let : Algebra Γ(D.X_up.left, W') Γ(Spec D.X_up.left.functionField, η ⁻¹ᵁ W') := (η.app W').hom.toAlgebra
      have hfrac_η : IsFractionRing Γ(D.X_up.left, W') Γ(Spec D.X_up.left.functionField, η ⁻¹ᵁ W') :=
        TauCeti.AlgebraicGeometry.Scheme.isFractionRing_app_fromSpecStalk_genericPoint hW'
      let : Algebra Γ(D.X_up.left, W') Γ(pullback f V.ι, pullback.snd f V.ι ⁻¹ᵁ W_lo) := (η.app W' ≫ ψ).hom.toAlgebra
      have hfrac_W' : IsFractionRing Γ(D.X_up.left, W') Γ(pullback f V.ι, pullback.snd f V.ι ⁻¹ᵁ W_lo) :=
        IsLocalization.isLocalization_of_algEquiv _ ({ toRingEquiv := eB, commutes' := fun _ ↦ rfl } :
          Γ(Spec D.X_up.left.functionField, η ⁻¹ᵁ W') ≃ₐ[Γ(D.X_up.left, W')] _)
      let := (g.appLE W (pullback.snd f V.ι ⁻¹ᵁ W_lo) hpre_eq.le).hom.toAlgebra
      have hfrac_W : IsFractionRing Γ(D.U.toScheme, W) Γ(pullback f V.ι, pullback.snd f V.ι ⁻¹ᵁ W_lo) :=
        IsFractionRing.of_ringEquiv_left eA.symm fun x ↦ by
          change (g.appLE W (pullback.snd f V.ι ⁻¹ᵁ W_lo) hpre_eq.le).hom x = (η.app W' ≫ ψ).hom ((D.U.ι.appIso W).inv x)
          rw [hg_app]; rfl
      have : IsIntegrallyClosed Γ(D.U.toScheme, W) :=
        hW.isIntegrallyClosed_iff_forall_stalk.mpr fun x _ ↦ IsNormalScheme.isIntegrallyClosed_stalk x
      refine ⟨IsFractionRing.injective _ _, fun s hs ↦ ?_⟩
      have h_comp_app : (pullback.snd f V.ι).app W_lo = f_V.app W_lo ≫ g.appLE W _ hpre_eq.le := by
        rw [Scheme.Hom.congr_app hpb W_lo, Scheme.Hom.comp_app]
        change (f_V.app W_lo ≫ g.app W) ≫ (pullback f V.ι).presheaf.map (eqToHom hpre_eq).op =
          f_V.app W_lo ≫ g.app W ≫ (pullback f V.ι).presheaf.map (homOfLE hpre_eq.le).op
        rw [Category.assoc]; congr 2
      have hs' : _root_.IsIntegral Γ(D.U.toScheme, W) s := by
        obtain ⟨P, hP, hPe⟩ := hs; refine ⟨P.map (f_V.app W_lo).hom, hP.map _, ?_⟩
        rw [Polynomial.eval₂_map, RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp, ← h_comp_app]; exact hPe
      exact IsIntegrallyClosed.isIntegral_iff.mp hs'
    · have hW_bot : W = ⊥ := by ext x; exact ⟨fun hx ↦ (hW_ne ⟨⟨x, hx⟩⟩).elim, False.elim⟩
      have hpb_bot : pullback.snd f V.ι ⁻¹ᵁ W_lo = ⊥ := by
        rw [hpb, Scheme.Hom.comp_preimage, show f_V ⁻¹ᵁ W_lo = W from rfl, hW_bot, Scheme.Hom.preimage_bot]
      have : Subsingleton Γ(D.U.toScheme, W) := by rw [hW_bot]; infer_instance
      have : Subsingleton Γ(pullback f V.ι, pullback.snd f V.ι ⁻¹ᵁ W_lo) := by rw [hpb_bot]; infer_instance
      exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · have hg_hom : g0 ≫ e_norm.hom = e₀.inv ≫ (pullback.snd f V.ι).toNormalization := by
      rw [← Iso.eq_comp_inv e_norm]; apply (cancel_mono (D.toLo ⁻¹ᵁ V).ι).mp
      change g0 ≫ (D.toLo ⁻¹ᵁ D.C_finCompl).ι = (e₀.inv ≫ (pullback.snd f V.ι).toNormalization) ≫
        (f.normalizationPullback V.ι ≫ (pullbackRestrictIsoRestrict f.fromNormalization V).hom) ≫ (f.fromNormalization ⁻¹ᵁ V).ι
      rw [hg0, Category.assoc, Category.assoc, pullbackRestrictIsoRestrict_hom_ι,
        Scheme.Hom.toNormalization_normalizationPullback_fst]
      change f.toNormalization = e₀.inv ≫ e₀.hom ≫ f.toNormalization; rw [e₀.inv_hom_id_assoc]
    change (g0 ≫ e_norm.hom) ≫ q = η_U; dsimp only [q, MinCompactData.finiteToUq]
    rw [hg_hom, Category.assoc, Scheme.Hom.toNormalization_normalizationDesc, e₀.inv_hom_id_assoc]

/-- Over `V = D.C_finCompl`, `toLo⁻¹(V)` maps finitely onto `D.U` compatibly with `D.π`,
and is isomorphic to `D.U` whenever `D.U.toScheme` is normal. -/
theorem MinCompactData.exists_finite_to_U {O : Type} [CommRing O] [IsNoetherianRing O]
    [IsUniversallyJapanese O] {ιO : O →+* ℂ} (D : MinCompactData O ιO) (hA3 : D.BadReductionCusp) :
    ∃ p : (D.toLo ⁻¹ᵁ D.C_finCompl).toScheme ⟶ D.U.toScheme, IsFinite p ∧
      p ≫ D.U.ι ≫ D.π.left = (D.toLo ⁻¹ᵁ D.C_finCompl).ι ≫ D.toLo ∧ (IsNormalScheme D.U.toScheme → IsIso p) :=
  let h := D.finiteToU_spec hA3; ⟨D.finiteToU hA3, h.1, h.2.1, h.2.2.1⟩

/-- When `D.U.toScheme` is normal, `D.U` embeds as an open subscheme `j : D.U ↪ D.minCompact`
over `D.X_lo` whose range is `D.toLo⁻¹(D.C_finCompl)`. -/
theorem MinCompactData.exists_openImmersion_of_isNormalScheme {O : Type} [CommRing O]
    [IsNoetherianRing O] [IsUniversallyJapanese O] {ιO : O →+* ℂ}
    (D : MinCompactData O ιO) [IsNormalScheme D.U.toScheme] (hA3 : D.BadReductionCusp) :
    ∃ j : D.U.toScheme ⟶ D.minCompact, IsOpenImmersion j ∧
      j ≫ D.toLo = D.U.ι ≫ D.π.left ∧ Set.range j = D.toLo ⁻¹' (D.C_finCompl : Set D.X_lo.left) := by
  obtain ⟨p, -, hp_comm, hp_iso⟩ := D.exists_finite_to_U hA3; have : IsIso p := hp_iso inferInstance
  refine ⟨inv p ≫ (D.toLo ⁻¹ᵁ D.C_finCompl).ι, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, ← hp_comm, IsIso.inv_hom_id_assoc]
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, (ConcreteCategory.bijective_of_isIso (inv p).base).2.range_eq,
      Set.image_univ, Scheme.Opens.range_ι]; rfl

/-- Generic-fibre Krull dimension lower bound from a holomorphic immersion of `ℂ^g` into an open
`U ⟶ Spec O` with dense image point `φ w₀`. -/
theorem two_le_topologicalKrullDim_genericFiber_of_holomorphicImmersion {g : ℕ}
    {O : Type} [CommRing O] [IsDedekindDomain O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (hg : 2 ≤ g) {U : Scheme.{0}} [IsReduced U] (s_U : U ⟶ Spec (.of O)) [LocallyOfFiniteType s_U]
    (φ : (Fin g → ℂ) → (Spec (.of ℂ) ⟶ U)) (w₀ : Fin g → ℂ)
    (h_imm : New.IsHolomorphicImmersionAt φ w₀)
    (h_sep : New.IsSeparatingFamily (fun _ : Unit ↦ φ w₀))
    (h_over : ∀ w, φ w ≫ s_U = Spec.map (CommRingCat.ofHom ιO)) :
    2 ≤ topologicalKrullDim (Limits.pullback s_U
      (Spec.map (CommRingCat.ofHom (algebraMap O (Localization (nonZeroDivisors O))))) : Scheme.{0}) := by
  let K := Localization (nonZeroDivisors O)
  let gK : Spec (.of K) ⟶ Spec (.of O) := Spec.map (CommRingCat.ofHom (algebraMap O K))
  obtain ⟨W, hW, hw₀⟩ := New.exists_isAffineOpen_landsIn (φ w₀)
  let B := Γ(U, W); let ev₀ : B →+* ℂ := (New.PointFn.evalSection (φ w₀) hw₀).hom
  have hev₀ : Function.Injective ev₀ := (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
    have h_ext := h_sep.pointFn_ext (New.PointFn.isRegularOn_ofSection a)
      (New.PointFn.isRegularOn_ofSection (0 : B))
      (fun _ _ ↦ by rw [New.PointFn.ofSection_eq hw₀, New.PointFn.ofSection_eq hw₀, map_zero]; exact ha)
      B hW.fromSpec (New.landsIn_fromSpec hW (𝟙 _))
    rwa [← Category.id_comp hW.fromSpec, ← Spec.map_id, New.PointFn.ofSection_map_fromSpec,
      New.PointFn.ofSection_map_fromSpec] at h_ext
  have _ : IsDomain B := hev₀.isDomain
  let ρ : CommRingCat.of O ⟶ B := Spec.preimage (hW.fromSpec ≫ s_U)
  let _ : Algebra O B := ρ.hom.toAlgebra; have hρ : Spec.map ρ = hW.fromSpec ≫ s_U := Spec.map_preimage _
  have hev₀_comp : ev₀.comp (algebraMap O B) = ιO := RingHom.ext fun o ↦ congrArg
    (fun (f : CommRingCat.of O ⟶ CommRingCat.of ℂ) ↦ f o) (Spec.map_injective (by
      change Spec.map (ρ ≫ New.PointFn.evalSection (φ w₀) hw₀) = Spec.map (CommRingCat.ofHom ιO)
      rw [Spec.map_comp, hρ, ← Category.assoc, New.PointFn.map_evalSection_fromSpec hW hw₀, h_over w₀]))
  have hOB : Function.Injective (algebraMap O B) := fun a b hab ↦
    hιO (by rw [← hev₀_comp, RingHom.comp_apply, RingHom.comp_apply, hab])
  have _ : LocallyOfFiniteType (Spec.map ρ) := by rw [hρ]; infer_instance
  have _ : Algebra.FiniteType O B :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := ρ)).mp (by rw [hρ]; infer_instance)
  have h_near : ∀ᶠ w in nhds w₀, New.LandsIn (φ w) W :=
    (h_imm.1 (New.PointFn.isRegularOn_ofSection (0 : B)) hw₀).1
  let δ (v : Fin g → ℂ) (b : B) : ℂ := fderiv ℂ (fun w ↦ New.PointFn.ofSection b (.of ℂ) (φ w)) w₀ v
  have h_diff (b : B) : DifferentiableAt ℂ (fun w ↦ New.PointFn.ofSection b (.of ℂ) (φ w)) w₀ :=
    (h_imm.1 (New.PointFn.isRegularOn_ofSection b) hw₀).2.differentiableAt
  have h_dim_tensor : (2 : WithBot ℕ∞) ≤ ringKrullDim (B ⊗[O] K) := by
    refine le_trans (WithBot.coe_le_coe.mpr (mod_cast hg))
      (finrank_le_ringKrullDim_of_deriv hOB ev₀ hev₀ δ ?_ ?_ ?_ ?_ ?_)
    · intro c v w b; simp [δ]
    · intro v a b
      have heq : (fun w ↦ New.PointFn.ofSection (a + b) (.of ℂ) (φ w)) =ᶠ[nhds w₀]
          fun w ↦ New.PointFn.ofSection a (.of ℂ) (φ w) + New.PointFn.ofSection b (.of ℂ) (φ w) :=
        h_near.mono fun w hw ↦ by simp [New.PointFn.ofSection_eq hw]
      dsimp only [δ]; rw [heq.fderiv_eq]; simp [fderiv_fun_add (h_diff a) (h_diff b)]
    · intro v a b
      have heq : (fun w ↦ New.PointFn.ofSection (a * b) (.of ℂ) (φ w)) =ᶠ[nhds w₀]
          fun w ↦ New.PointFn.ofSection a (.of ℂ) (φ w) * New.PointFn.ofSection b (.of ℂ) (φ w) :=
        h_near.mono fun w hw ↦ by simp [New.PointFn.ofSection_eq hw]
      dsimp only [δ]; rw [heq.fderiv_eq]; simp [fderiv_fun_mul (h_diff a) (h_diff b), New.PointFn.ofSection_eq hw₀, ev₀]
    · intro v o
      have hconst : (fun w ↦ New.PointFn.ofSection (algebraMap O B o) (.of ℂ) (φ w)) =ᶠ[nhds w₀] fun _ ↦ ιO o :=
        h_near.mono fun w hw ↦ by
          dsimp only; rw [New.PointFn.ofSection_eq hw]
          have hu : ρ ≫ New.PointFn.evalSection (φ w) hw = CommRingCat.ofHom ιO := Spec.map_injective (by
            rw [Spec.map_comp, hρ, ← Category.assoc, New.PointFn.map_evalSection_fromSpec hW hw, h_over w])
          exact CommRingCat.hom_ext_iff.mp hu |> fun h ↦ RingHom.congr_fun h o
      simp [δ, hconst.fderiv_eq]
    · intro v hv
      obtain ⟨τ, hτ⟩ := h_imm.1.exists_isJet (LinearMap.applyₗ v)
      have hτ_eq : τ = New.specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ φ w₀ := by
        refine New.PointFn.point_eq_of_ofSection_eq hW (hτ.landsIn hw₀) (hw₀.comp _) fun b ↦ ?_
        have hvb : (fderiv ℂ (fun w ↦ New.PointFn.ofSection b (.of ℂ) (φ w)) w₀) v = 0 := hv b
        rw [hτ.ofSection_eq hw₀ b, LinearMap.applyₗ_apply_apply, ContinuousLinearMap.coe_coe, hvb,
          TrivSqZeroExt.inr_zero, add_zero]
        simpa [TrivSqZeroExt.algebraMap_eq_inl, New.specMap] using
          (New.PointFn.isRegularOn_ofSection b (CommRingCat.ofHom (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)))
            (φ w₀) hw₀).symm
      rw [hτ_eq] at hτ; exact h_imm.2 v hτ
  have h_dim_BK : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (pullback (Spec.map ρ) gK : Scheme.{0}) := by
    let e_spec : (pullback (Spec.map ρ) gK : Scheme.{0}) ≅ Spec (.of (B ⊗[O] K)) := pullbackSpecIso O B K
    rw [e_spec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
    change (2 : WithBot ℕ∞) ≤ topologicalKrullDim (PrimeSpectrum (B ⊗[O] K))
    rwa [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  have h_dim_W : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (pullback (hW.fromSpec ≫ s_U) gK : Scheme.{0}) := by
    rwa [← (pullbackIsoLeft (hW.fromSpec ≫ s_U) (Spec.map ρ) gK (Iso.refl _) (by simp [hρ])).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  exact h_dim_W.trans (topologicalKrullDim_pullback_le_of_isOpenImmersion hW.fromSpec s_U gK)

/-- Generic-fibre Krull dimension `≥ 2` for `D.minCompact` over `Spec O`. -/
theorem MinCompactData.two_le_topologicalKrullDim_genericFiber {O : Type} [CommRing O]
    [IsDedekindDomain O] [IsUniversallyJapanese O] {ιO : O →+* ℂ}
    (D : MinCompactData O ιO) (hA3 : D.BadReductionCusp)
    (hU_dim : 2 ≤ topologicalKrullDim (Limits.pullback (D.U.ι ≫ D.X_up.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap O (Localization (nonZeroDivisors O))))) : Scheme.{0})) :
    2 ≤ topologicalKrullDim (Limits.pullback (D.toLo ≫ D.X_lo.hom)
      ((Spec (.of O)).fromSpecStalk (genericPoint (Spec (.of O)))) : Scheme.{0}) := by
  let S : Scheme.{0} := Spec (.of O); let K := Localization (nonZeroDivisors O)
  let gK : Spec (.of K) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap O K))
  let s_U : D.U.toScheme ⟶ S := D.U.ι ≫ D.X_up.hom
  let V := D.C_finCompl; have hV : D.U = D.π.left ⁻¹ᵁ V := D.U_eq_preimage_compl hA3
  let p_fin := D.π.left.resLE V D.U hV.le
  have _ : IsFinite p_fin := D.isFinite_resLE hA3
  have hp_over : p_fin ≫ (V.ι ≫ D.X_lo.hom) = s_U := by
    dsimp [p_fin, s_U]; rw [Scheme.Hom.resLE_comp_ι_assoc, Over.w D.π]
  have h_dim_V : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (pullback (V.ι ≫ D.X_lo.hom) gK : Scheme.{0}) := by
    change (2 : WithBot ℕ∞) ≤ topologicalKrullDim (pullback s_U gK : Scheme.{0}) at hU_dim
    rw [← hp_over] at hU_dim
    exact hU_dim.trans (topologicalKrullDim_pullback_le_of_isIntegralHom p_fin (V.ι ≫ D.X_lo.hom) gK)
  have h_dim_X0 : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (pullback D.X_lo.hom gK : Scheme.{0}) :=
    h_dim_V.trans (topologicalKrullDim_pullback_le_of_isOpenImmersion V.ι D.X_lo.hom gK)
  have h_fin_ν : IsFinite D.toLo := (D.isFinite_and_isProper_minCompact hA3).1
  have _ : IsDominant D.toLo := D.isDominant_toLo
  have _ : Surjective D.toLo :=
    surjective_of_isDominant_of_isClosed_range _ D.toLo.isClosedMap.isClosed_range
  let ν_K := pullback.fst (pullback.snd gK D.X_lo.hom) D.toLo
  have _ : IsFinite ν_K := inferInstance
  have h_dim_MminK : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (pullback (D.toLo ≫ D.X_lo.hom) gK : Scheme.{0}) := by
    rw [(pullbackCompIso D.toLo D.X_lo.hom gK).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
    exact h_dim_X0.trans ((pullbackSymmetry gK D.X_lo.hom).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm.le.trans
      (topologicalKrullDim_le_of_isClosedMap_of_surjective ν_K ν_K.isClosedMap (inferInstance : Surjective ν_K).1))
  let e_gK := pullbackIsoBase (D.toLo ≫ D.X_lo.hom) (S.fromSpecStalk (genericPoint S)) gK
    (TauCeti.specFractionRingIsoFunctionField O K)
    (TauCeti.specFractionRingIsoFunctionField_hom_fromSpecStalk O K)
  rw [← e_gK.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  exact h_dim_MminK

/-- Every point of `D.minCompact` lying over `D.C_fin` is closed in its fibre over `Spec O`. -/
theorem MinCompactData.isClosed_in_fiber_boundary {O : Type} [CommRing O] [IsNoetherianRing O]
    [IsUniversallyJapanese O] {ιO : O →+* ℂ}
    (D : MinCompactData O ιO) (hA3 : D.BadReductionCusp)
    {x y : D.minCompact} (hx : D.toLo x ∈ D.C_fin) (hxy : x ⤳ y)
    (hf : (D.toLo ≫ D.X_lo.hom) y = (D.toLo ≫ D.X_lo.hom) x) : y = x := by
  have _ : IsFinite D.toLo := (D.isFinite_and_isProper_minCompact hA3).1
  obtain ⟨Z, ι, hι_cl, hι_fin, zx, hzx⟩ := D.finite_closed_cover _ hx
  have hsp_proj := (hxy.map D.toLo.continuous).map D.i_lo.left.continuous
  obtain ⟨zy, hzy⟩ := hsp_proj.mem_closed hι_cl.isClosedEmbedding.isClosed_range ⟨zx, hzx⟩
  have hz_sp : zx ⤳ zy :=
    hι_cl.isClosedEmbedding.isEmbedding.isInducing.specializes_iff.mp (by simpa [hzx, hzy] using hsp_proj)
  have hz_eq : (ι ≫ prod.snd) zy = (ι ≫ prod.snd) zx := by
    let psnd : New.ProjSpace D.T' ⨯ Spec (.of O) ⟶ Spec (.of O) := prod.snd
    have hw : D.i_lo.left ≫ psnd = D.X_lo.hom := D.i_lo.w
    change psnd (ι zy) = psnd (ι zx)
    rw [hzy, hzx]; change (D.i_lo.left ≫ psnd) (D.toLo y) = (D.i_lo.left ≫ psnd) (D.toLo x)
    rw [hw]; exact hf
  have hzy_zx : zy = zx := eq_of_specializes_of_isIntegralHom (ι ≫ prod.snd) hz_sp hz_eq
  have hν_eq : D.toLo y = D.toLo x :=
    D.i_lo.left.isClosedEmbedding.injective (by rw [← hzy, ← hzx, hzy_zx])
  exact eq_of_specializes_of_isIntegralHom D.toLo hxy hν_eq

/-- Boundary codimension ≥ 2 on `D.minCompact`: every point `x` with `D.toLo x ∈ D.C_fin` has
`2 ≤ Order.coheight x`. -/
theorem MinCompactData.two_le_coheight_boundary {O : Type} [CommRing O] [IsDedekindDomain O]
    [IsUniversallyJapanese O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (D : MinCompactData O ιO) (hA3 : D.BadReductionCusp)
    (hU_dim : 2 ≤ topologicalKrullDim (Limits.pullback (D.U.ι ≫ D.X_up.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap O (Localization (nonZeroDivisors O))))) : Scheme.{0}))
    {x : D.minCompact} (hx : D.toLo x ∈ D.C_fin) : 2 ≤ Order.coheight x := by
  have _ : AlgebraicGeometry.IsIntegral D.minCompact := D.isIntegral_minCompact
  have hfin_prop := D.isFinite_and_isProper_minCompact hA3
  have _ : IsFinite D.toLo := hfin_prop.1
  have _ : IsProper (D.toLo ≫ D.X_lo.hom) := hfin_prop.2
  have _ : LocallyOfFiniteType (D.toLo ≫ D.X_lo.hom) := inferInstance
  have _ : IsDominant D.toLo := D.isDominant_toLo
  have _ : IsDominant D.X_lo.hom := by
    have h_inj_spec : IsDominant (Spec.map (CommRingCat.ofHom ιO)) :=
      ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
        (by simp [(RingHom.injective_iff_ker_eq_bot _).mp hιO])⟩
    have h_comp : (D.ηU ≫ D.U.ι ≫ D.π.left) ≫ D.X_lo.hom = Spec.map (CommRingCat.ofHom ιO) := by
      rw [Category.assoc, Category.assoc, Over.w D.π, D.ηU_over]
    rw [← h_comp] at h_inj_spec
    exact IsDominant.of_comp (D.ηU ≫ D.U.ι ≫ D.π.left) D.X_lo.hom
  exact two_le_coheight_of_closed_in_fiber_over_dedekind (D.toLo ≫ D.X_lo.hom)
    (D.toLo ≫ D.X_lo.hom).genericPoint_eq_of_isDominant
    (D.two_le_topologicalKrullDim_genericFiber hA3 hU_dim)
    fun y hxy hf ↦ D.isClosed_in_fiber_boundary hA3 hx hxy hf

end Lib.HilbertModularForms.Geometry.Engine
