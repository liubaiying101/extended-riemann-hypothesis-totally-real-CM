module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.BdryOrbSignAndAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.TateLocalEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.TrivPowArith
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.CocycleQExpCancel
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.CocycleTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SectionClearedDenomAux
import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.CocycleNaturality
import Mathlib.Tactic.HaveI

/-!
# Formal Trivialization Evaluation Comparison

Unifies `pullCuspSection` / `pullCuspFormalSeries`, `FormalTateHodgeTriv.tateQExp`, and
`evalTrivPow`, together with functoriality of `evalTrivPow` under unit-scaling (`unitSmulIso`),
base-map equality (`evalTrivPow_congr_map`), and line-bundle isomorphism (`evalTrivPow_mapIso`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing
  MonoidalCategory NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
  Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section PullCuspEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- `pullCuspSection` equals `evalTrivPow` at `triv_z ≪≫ InvertibleSheaf.trivialIsoTensorUnit _`. -/
theorem pullCuspSection_eq_evalTrivPow
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
    {z : L.Y'} {W : L.Y'.Opens} (hzW : z ∈ W) {T : Type} [CommRing T] {I_aug : Ideal T}
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) ≃+* T)
    (ι_z : (formalPuncturedCusp T I_aug).toScheme ⟶ H.U'.toScheme)
    (hι_z : ι_z ≫ H.U'.ι = (formalPuncturedCusp T I_aug).ι ≫
      Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))) ≫
      L.Y'.fromSpecStalk z)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H.ω ≅ InvertibleSheaf.trivial _)
    (k : ℕ) (hpre : (⊤ : (formalPuncturedCusp T I_aug).toScheme.Opens) ≤ ι_z ⁻¹ᵁ (H.U'.ι ⁻¹ᵁ W))
    (s : Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ W)) :
    pullCuspSection H hzW e ι_z hι_z triv_z k s =
      evalTrivPow ι_z H.ω (triv_z ≪≫ InvertibleSheaf.trivialIsoTensorUnit _) k
        (H.U'.ι ⁻¹ᵁ W) hpre s := by
  rw [pullCuspSection_eq_pullbackSectionsLE H hzW e ι_z hι_z triv_z k hpre s]
  let D : FormalTateHodgeTriv H.ω T I_aug := ⟨ι_z, triv_z⟩
  refine Eq.trans ?_ (trivSections_eq_evalTrivPow D k (H.U'.ι ⁻¹ᵁ W) hpre s)
  exact ConcreteCategory.congr_hom
    (congrArg (fun φ ↦ φ.app ⊤) (formalTateTrivPow_eq_pullbackPowUnitIso D k).symm) _

/-- `pullCuspFormalSeries` equals Hartogs applied to `evalTrivPow`. -/
theorem pullCuspFormalSeries_eq_evalTrivPow
    {L_cov : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L_cov}
    (H : S7HodgeSheafOData L_cov Q) (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub : Subgroup (𝓞 F)ˣ} {hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_sub, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (hU_fin : U_sub.FiniteIndex) (hL_ne : L ≠ ⊥)
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (hIC : IsIntegrallyClosed (FormalRingQ0Lat L M_hi hL U_sub hU hUL A))
    {z : L_cov.Y'} {W : L_cov.Y'.Opens} (hzW : z ∈ W)
    (e : AdicCompletion (maximalIdeal (L_cov.Y'.presheaf.stalk z))
        (L_cov.Y'.presheaf.stalk z) ≃+* FormalRingQ0Lat L M_hi hL U_sub hU hUL A)
    (ι_z : (formalPuncturedCusp (FormalRingQ0Lat L M_hi hL U_sub hU hUL A)
        (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (hι_z : ι_z ≫ H.U'.ι = (formalPuncturedCusp _ _).ι ≫
      Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L_cov.Y'.presheaf.stalk z) _))) ≫
      L_cov.Y'.fromSpecStalk z)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H.ω ≅ InvertibleSheaf.trivial _) (k : ℕ)
    (hpre : (⊤ : (formalPuncturedCusp (FormalRingQ0Lat L M_hi hL U_sub hU hUL A)
        (FormalRingQ0Lat.augIdeal A)).toScheme.Opens) ≤ ι_z ⁻¹ᵁ (H.U'.ι ⁻¹ᵁ W))
    (s : Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ W)) :
    let T := FormalRingQ0Lat L M_hi hL U_sub hU hUL A
    letI := hU_fin; letI := hIC
    pullCuspFormalSeries H hg hU_fin hL_ne A hIC hzW e ι_z hι_z triv_z k s =
      ((puncturedCuspToSpecSections T (FormalRingQ0Lat.augIdeal A)).trans
        (formalPuncturedCusp_sectionsEquiv hg hL_ne A))
        (evalTrivPow ι_z H.ω (triv_z ≪≫ InvertibleSheaf.trivialIsoTensorUnit _) k
          (H.U'.ι ⁻¹ᵁ W) hpre s) := by
  dsimp only [pullCuspFormalSeries]
  rw [pullCuspSection_eq_evalTrivPow H hzW e ι_z hι_z triv_z k hpre s]

/-- Specialization of `pullCuspFormalSeries_eq_evalTrivPow` to `W = ⊤` and `topToPreimageTop`
(matching `hasConvCuspSection`). -/
theorem pullCuspFormalSeries_top_eq_evalTrivPow
    {L_cov : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L_cov}
    (H : S7HodgeSheafOData L_cov Q) (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub : Subgroup (𝓞 F)ˣ} {hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_sub, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (hU_fin : U_sub.FiniteIndex) (hL_ne : L ≠ ⊥)
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (hIC : IsIntegrallyClosed (FormalRingQ0Lat L M_hi hL U_sub hU hUL A)) {z : L_cov.Y'}
    (e : AdicCompletion (maximalIdeal (L_cov.Y'.presheaf.stalk z))
        (L_cov.Y'.presheaf.stalk z) ≃+* FormalRingQ0Lat L M_hi hL U_sub hU hUL A)
    (ι : (formalPuncturedCusp (FormalRingQ0Lat L M_hi hL U_sub hU hUL A)
        (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (hι : ι ≫ H.U'.ι = (formalPuncturedCusp _ _).ι ≫
      Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L_cov.Y'.presheaf.stalk z) _))) ≫
      L_cov.Y'.fromSpecStalk z)
    (triv : (InvertibleSheaf.pullback ι).obj H.ω ≅ InvertibleSheaf.trivial _)
    (k : ℕ) (t : Γ((TauCeti.tensorPow H.ω k).obj, ⊤)) :
    let T := FormalRingQ0Lat L M_hi hL U_sub hU hUL A
    letI := hU_fin; letI := hIC
    let e_hart : Γ((formalPuncturedCusp T (FormalRingQ0Lat.augIdeal A)).toScheme, ⊤) ≃+* T :=
      (puncturedCuspToSpecSections T (FormalRingQ0Lat.augIdeal A)).trans
        (formalPuncturedCusp_sectionsEquiv hg hL_ne A)
    pullCuspFormalSeries H hg hU_fin hL_ne A hIC
        (show z ∈ (⊤ : L_cov.Y'.Opens) from trivial) e ι hι triv k
        (topToPreimageTop H.U'.ι (TauCeti.tensorPow H.ω k).obj t) =
      e_hart (evalTrivPow ι H.ω (triv ≪≫ InvertibleSheaf.trivialIsoTensorUnit _) k ⊤ le_top t) := by
  have hpre : (⊤ : (formalPuncturedCusp (FormalRingQ0Lat L M_hi hL U_sub hU hUL A)
      (FormalRingQ0Lat.augIdeal A)).toScheme.Opens) ≤ ι ⁻¹ᵁ (H.U'.ι ⁻¹ᵁ ⊤) := fun _ _ ↦ trivial
  rw [pullCuspFormalSeries_eq_evalTrivPow H hg hU_fin hL_ne A hIC
    (show z ∈ (⊤ : L_cov.Y'.Opens) from trivial) e ι hι triv k hpre]
  exact congrArg _ (evalTrivPow_res ι H.ω (triv ≪≫ InvertibleSheaf.trivialIsoTensorUnit _)
    k le_top hpre le_top t)

end PullCuspEval

section TateQExpEval

/-- `FormalTateHodgeTriv.tateQExp` over `FormalRingQ0Lat` equals Hartogs applied to `evalTrivPow`. -/
theorem tateQExp_eq_hartogs_evalTrivPow
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {L_q : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hg : 2 ≤ Module.finrank ℚ F)
    {hL : L_q ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} [U_grp.FiniteIndex]
    {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L_q, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_q}
    (hL_ne : L_q ≠ ⊥) (O' : Type) [CommRing O'] [IsDomain O'] [IsNoetherianRing O']
    [IsIntegrallyClosed (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')]
    {X : Scheme.{0}} {ω : InvertibleSheaf X}
    (D : FormalTateHodgeTriv ω (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')
      (FormalRingQ0Lat.augIdeal O'))
    (hcodim : ∀ x ∉ formalPuncturedSpec (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')
      (FormalRingQ0Lat.augIdeal O'), 2 ≤ Order.coheight x)
    (k : ℕ) (V : X.Opens) (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) (s : Γ((TauCeti.tensorPow ω k).obj, V)) :
    let T := FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O'
    letI : IsDomain T := isDomain_formalRingQ0Lat
    letI : IsNoetherianRing T := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O'
    let e_hart : Γ((formalPuncturedCusp T (FormalRingQ0Lat.augIdeal O')).toScheme, ⊤) ≃+* T :=
      (puncturedCuspToSpecSections T (FormalRingQ0Lat.augIdeal O')).trans
        (formalPuncturedCusp_sectionsEquiv hg hL_ne O')
    D.tateQExp hcodim k V hV s =
      e_hart (evalTrivPow D.ι ω (D.triv ≪≫ InvertibleSheaf.trivialIsoTensorUnit _) k V hV s) := by
  let T := FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O'
  let _ : IsDomain T := isDomain_formalRingQ0Lat
  let _ : IsNoetherianRing T := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O'
  change formalPuncturedTopEquiv T (FormalRingQ0Lat.augIdeal O') hcodim (D.trivSections k V hV s) = _
  rw [trivSections_eq_evalTrivPow D k V hV s]
  exact formalPuncturedTopEquiv_eq_hartogs hg hL_ne O' hcodim _

end TateQExpEval

section EvalTrivPowFunctoriality

/-- Unit-scaling automorphism of `𝟙_ (InvertibleSheaf Z)` induced by `trivialUnitSmulIso u`.
Its `.hom` acts as `globalSectionsSmul (u : Γ(Z, ⊤))` (not `u⁻¹`). -/
def unitSmulIso {Z : Scheme.{0}} (u : Γ(Z, ⊤)ˣ) :
    𝟙_ (InvertibleSheaf Z) ≅ 𝟙_ (InvertibleSheaf Z) :=
  (InvertibleSheaf.trivialIsoTensorUnit Z).symm ≪≫
    trivialUnitSmulIso u ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z

private lemma unitSmulIso_hom {Z : Scheme.{0}} (u : Γ(Z, ⊤)ˣ) :
    (unitSmulIso u).hom =
      ObjectProperty.homMk ((𝟙_ Z.Modules : Z.Modules).globalSectionsSmul (u : Γ(Z, ⊤))) := by
  apply ObjectProperty.hom_ext
  dsimp only [unitSmulIso, trivialUnitSmulIso, Iso.trans_hom, Iso.symm_hom,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
  have h1 : (InvertibleSheaf.trivialIsoTensorUnit Z).inv.hom ≫
      (InvertibleSheaf.trivialIsoTensorUnit Z).hom.hom = 𝟙 _ :=
    congrArg (·.hom) (InvertibleSheaf.trivialIsoTensorUnit Z).inv_hom_id
  simp only [← Category.assoc]; rw [h1, Category.id_comp, Category.assoc, h1, Category.comp_id]

private lemma tensorPowMap_globalSectionsSmul {Z : Scheme.{0}} (r : Γ(Z, ⊤)) (k : ℕ) :
    let φ : 𝟙_ (InvertibleSheaf Z) ⟶ 𝟙_ (InvertibleSheaf Z) :=
      ObjectProperty.homMk ((𝟙_ Z.Modules : Z.Modules).globalSectionsSmul r)
    TauCeti.tensorPowMap φ k ≫ (TauCeti.tensorPowUnitIso k).hom =
      (TauCeti.tensorPowUnitIso k).hom ≫
        ObjectProperty.homMk ((𝟙_ Z.Modules : Z.Modules).globalSectionsSmul (r ^ k)) := by
  intro φ; induction k with
  | zero =>
    simp only [TauCeti.tensorPowMap_zero, TauCeti.tensorPowUnitIso_zero, Iso.refl_hom,
      Category.id_comp, Category.comp_id, pow_zero]
    apply ObjectProperty.hom_ext
    exact (Scheme.Modules.globalSectionsSmul_one (𝟙_ Z.Modules : Z.Modules)).symm
  | succ k ih =>
    rw [TauCeti.tensorPowMap_succ, TauCeti.tensorPowUnitIso_succ_hom,
      MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc]
    have hL := leftUnitor_naturality (TauCeti.tensorPowMap φ k)
    have hR : (λ_ (TauCeti.tensorPow (𝟙_ (InvertibleSheaf Z)) k)).hom ≫
          (TauCeti.tensorPowUnitIso k).hom =
        𝟙_ (InvertibleSheaf Z) ◁ (TauCeti.tensorPowUnitIso k).hom ≫ (λ_ _).hom :=
      (leftUnitor_naturality (TauCeti.tensorPowUnitIso k).hom).symm
    have hunit : (φ ▷ 𝟙_ (InvertibleSheaf Z)) ≫ (λ_ _).hom = (λ_ _).hom ≫ φ := by
      rw [unitors_equal, rightUnitor_naturality]
    let ψ_k : 𝟙_ (InvertibleSheaf Z) ⟶ 𝟙_ (InvertibleSheaf Z) :=
      ObjectProperty.homMk ((𝟙_ Z.Modules : Z.Modules).globalSectionsSmul (r ^ k))
    have hφψ : φ ≫ ψ_k =
        ObjectProperty.homMk ((𝟙_ Z.Modules : Z.Modules).globalSectionsSmul (r ^ (k + 1))) := by
      apply ObjectProperty.hom_ext
      change (𝟙_ Z.Modules : Z.Modules).globalSectionsSmul r ≫
          (𝟙_ Z.Modules : Z.Modules).globalSectionsSmul (r ^ k) =
        (𝟙_ Z.Modules : Z.Modules).globalSectionsSmul (r ^ (k + 1))
      rw [← Scheme.Modules.globalSectionsSmul_mul, mul_comm (r ^ k) r, ← pow_succ']
    calc (φ ▷ _) ≫ (_ ◁ TauCeti.tensorPowMap φ k) ≫ (λ_ _).hom ≫ (TauCeti.tensorPowUnitIso k).hom
        = (φ ▷ _) ≫ (λ_ _).hom ≫ TauCeti.tensorPowMap φ k ≫ (TauCeti.tensorPowUnitIso k).hom := by
            simp only [reassoc_of% hL]
      _ = ((φ ▷ _) ≫ (λ_ _).hom ≫ (TauCeti.tensorPowUnitIso k).hom) ≫ ψ_k := by
            rw [ih, Category.assoc, Category.assoc]
      _ = ((_ ◁ (TauCeti.tensorPowUnitIso k).hom) ≫ (φ ▷ _) ≫ (λ_ _).hom) ≫ ψ_k := by
            rw [hR, ← Category.assoc (φ ▷ _), ← whisker_exchange]; simp only [Category.assoc]
      _ = ((λ_ _).hom ≫ (TauCeti.tensorPowUnitIso k).hom) ≫ (φ ≫ ψ_k) := by
            rw [hunit]; simp only [Category.assoc, hR]
      _ = ((λ_ _).hom ≫ (TauCeti.tensorPowUnitIso k).hom) ≫
            ObjectProperty.homMk ((𝟙_ Z.Modules : Z.Modules).globalSectionsSmul (r ^ (k + 1))) := by
            rw [hφψ]

/-- Scaling the trivialization `t` by `unitSmulIso u` multiplies `evalTrivPow` by `(u : Γ(Z, ⊤)) ^ k`. -/
theorem evalTrivPow_trans_unitSmul {Z X : Scheme.{0}} (f : Z ⟶ X) (L : InvertibleSheaf X)
    (t : (InvertibleSheaf.pullback f).obj L ≅ 𝟙_ (InvertibleSheaf Z))
    (u : Γ(Z, ⊤)ˣ) (k : ℕ) (V : X.Opens) (hV : ⊤ ≤ f ⁻¹ᵁ V)
    (s : Γ((TauCeti.tensorPow L k).obj, V)) :
    evalTrivPow f L (t ≪≫ unitSmulIso u) k V hV s =
      (u : Γ(Z, ⊤)) ^ k * evalTrivPow f L t k V hV s := by
  have hmor : (monoidalTensorPowIso (InvertibleSheaf.pullback f) L k).hom ≫
        (TauCeti.tensorPowMapIso (t ≪≫ unitSmulIso u) k).hom ≫
        (TauCeti.tensorPowUnitIso k).hom =
      ((monoidalTensorPowIso (InvertibleSheaf.pullback f) L k).hom ≫
          (TauCeti.tensorPowMapIso t k).hom ≫ (TauCeti.tensorPowUnitIso k).hom) ≫
        ObjectProperty.homMk
          ((𝟙_ Z.Modules : Z.Modules).globalSectionsSmul ((u : Γ(Z, ⊤)) ^ k)) := by
    simp only [TauCeti.tensorPowMapIso_hom, Iso.trans_hom, TauCeti.tensorPowMap_comp,
      unitSmulIso_hom, Category.assoc, tensorPowMap_globalSectionsSmul]
  dsimp only [evalTrivPow, Iso.trans_hom]
  rw [show ((monoidalTensorPowIso (InvertibleSheaf.pullback f) L k).hom ≫
        (TauCeti.tensorPowMapIso (t ≪≫ unitSmulIso u) k).hom ≫
        (TauCeti.tensorPowUnitIso k).hom).hom = _ from congrArg (·.hom) hmor]
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  exact (𝟙_ Z.Modules : Z.Modules).globalSectionsSmul_app_top_apply ((u : Γ(Z, ⊤)) ^ k) _

/-- Corollary for `InvertibleSheaf.trivial Z`-valued trivializations scaled by `trivialUnitSmulIso u`. -/
theorem evalTrivPow_trans_trivialUnitSmulIso {Z X : Scheme.{0}} (f : Z ⟶ X) (L : InvertibleSheaf X)
    (triv : (InvertibleSheaf.pullback f).obj L ≅ InvertibleSheaf.trivial Z)
    (u : Γ(Z, ⊤)ˣ) (k : ℕ) (V : X.Opens) (hV : ⊤ ≤ f ⁻¹ᵁ V)
    (s : Γ((TauCeti.tensorPow L k).obj, V)) :
    evalTrivPow f L ((triv ≪≫ trivialUnitSmulIso u) ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z)
        k V hV s =
      (u : Γ(Z, ⊤)) ^ k * evalTrivPow f L (triv ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z) k V hV s := by
  have hhom : ((triv ≪≫ trivialUnitSmulIso u) ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z).hom =
      ((triv ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z) ≪≫ unitSmulIso u).hom := by simp [unitSmulIso]
  rw [evalTrivPow_congr_hom f L hhom k V hV s]
  exact evalTrivPow_trans_unitSmul f L (triv ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z) u k V hV s

/-- `evalTrivPow` is invariant under replacing `f₁` by an equal morphism `f₂`. -/
theorem evalTrivPow_congr_map {Z X : Scheme.{0}} {f₁ f₂ : Z ⟶ X} (h : f₁ = f₂)
    (L : InvertibleSheaf X) (t : (InvertibleSheaf.pullback f₁).obj L ≅ 𝟙_ (InvertibleSheaf Z))
    (k : ℕ) (V : X.Opens) (hV₁ : ⊤ ≤ f₁ ⁻¹ᵁ V) (hV₂ : ⊤ ≤ f₂ ⁻¹ᵁ V)
    (s : Γ((TauCeti.tensorPow L k).obj, V)) :
    evalTrivPow f₂ L (eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj L) h.symm) ≪≫ t)
        k V hV₂ s =
      evalTrivPow f₁ L t k V hV₁ s := by
  subst h; exact evalTrivPow_congr_hom f₁ L (Category.id_comp t.hom) k V hV₁ s

private lemma eqToHom_app_heq' {Y : Scheme.{0}} {M₁ M₂ : Y.Modules} (h : M₁ = M₂)
    (U : Y.Opens) (x : Γ(M₁, U)) : HEq ((eqToHom h).app U x) x := by subst h; simp

/-- `evalTrivPow` is invariant under transporting `L` along an isomorphism `e : L ≅ L'`. -/
theorem evalTrivPow_mapIso {Z X : Scheme.{0}} (f : Z ⟶ X) {L L' : InvertibleSheaf X} (e : L ≅ L')
    (t : (InvertibleSheaf.pullback f).obj L ≅ 𝟙_ (InvertibleSheaf Z))
    (k : ℕ) (V : X.Opens) (hV : ⊤ ≤ f ⁻¹ᵁ V) (s : Γ((TauCeti.tensorPow L k).obj, V)) :
    evalTrivPow f L' ((InvertibleSheaf.pullback f).mapIso e.symm ≪≫ t) k V hV
        ((TauCeti.tensorPowMapIso e k).hom.hom.app V s) =
      evalTrivPow f L t k V hV s := by
  let Lk := TauCeti.tensorPow L k; let Lk' := TauCeti.tensorPow L' k
  let φ : Lk ⟶ Lk' := (TauCeti.tensorPowMapIso e k).hom
  have hnat : f.pullbackSectionsLE Lk'.obj V ⊤ hV (φ.hom.app V s) =
      ((Scheme.Modules.pullback f).map φ.hom).app ⊤ (f.pullbackSectionsLE Lk.obj V ⊤ hV s) :=
    (Scheme.Hom.pullbackSectionsLE_naturality f Lk.obj V ⊤ hV φ.hom s).symm
  have hpb : (eqToHom (InvertibleSheaf.pullback_obj_obj f Lk').symm).app ⊤
        (((Scheme.Modules.pullback f).map φ.hom).app ⊤ (f.pullbackSectionsLE Lk.obj V ⊤ hV s)) =
      (((InvertibleSheaf.pullback f).map φ).hom.app ⊤)
        ((eqToHom (InvertibleSheaf.pullback_obj_obj f Lk).symm).app ⊤
          (f.pullbackSectionsLE Lk.obj V ⊤ hV s)) := by
    rw [InvertibleSheaf.pullback_map, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    exact eq_of_heq ((eqToHom_app_heq' _ _ _).trans
      (congrArg (fun w ↦ ((Scheme.Modules.pullback f).map φ.hom).app ⊤ w)
        (eq_of_heq (eqToHom_app_heq' _ _ _))).symm.heq)
  have hmor_full : (InvertibleSheaf.pullback f).map φ ≫
        (monoidalTensorPowIso (InvertibleSheaf.pullback f) L' k).hom ≫
        (TauCeti.tensorPowMapIso ((InvertibleSheaf.pullback f).mapIso e.symm ≪≫ t) k).hom ≫
        (TauCeti.tensorPowUnitIso k).hom =
      (monoidalTensorPowIso (InvertibleSheaf.pullback f) L k).hom ≫
        (TauCeti.tensorPowMapIso t k).hom ≫ (TauCeti.tensorPowUnitIso k).hom := by
    rw [← Category.assoc,
      show φ = (TauCeti.tensorPowMap e.hom k) from TauCeti.tensorPowMapIso_hom e k,
      monoidalTensorPowIso_natural_hom (InvertibleSheaf.pullback f) e.hom k, Category.assoc]
    congr 1
    simp only [TauCeti.tensorPowMapIso_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [← Category.assoc _ _ (TauCeti.tensorPowUnitIso k).hom, ← TauCeti.tensorPowMap_comp,
      ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  dsimp only [evalTrivPow, Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom]
  rw [hnat, hpb]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have happ := ConcreteCategory.congr_hom (congrArg (fun m ↦ m.hom.app ⊤) hmor_full)
    ((eqToHom (InvertibleSheaf.pullback_obj_obj f Lk).symm).app ⊤
      (f.pullbackSectionsLE Lk.obj V ⊤ hV s))
  simp only [ObjectProperty.FullSubcategory.comp_hom, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply] at happ
  exact happ

end EvalTrivPowFunctoriality

section TateQExpTop

/-- When `D.ι = ι` and `D.triv = triv`, `D.tateQExp hcodim k ⊤ le_top t` coincides with
`pullCuspFormalSeries` on `topToPreimageTop H.U'.ι _ t`. -/
theorem tateQExp_top_eq_pullCuspFormalSeries
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {L_cov : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L_cov}
    (H : S7HodgeSheafOData L_cov Q) (hg : 2 ≤ Module.finrank ℚ F)
    {L_q : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L_q ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L_q, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_q}
    (hU_fin : U_grp.FiniteIndex) (hL_ne : L_q ≠ ⊥)
    (O' : Type) [CommRing O'] [IsDomain O'] [IsNoetherianRing O']
    (hIC : IsIntegrallyClosed (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')) {z : L_cov.Y'}
    (e : AdicCompletion (maximalIdeal (L_cov.Y'.presheaf.stalk z))
        (L_cov.Y'.presheaf.stalk z) ≃+* FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')
    (ι : (formalPuncturedCusp (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')
        (FormalRingQ0Lat.augIdeal O')).toScheme ⟶ H.U'.toScheme)
    (hι : ι ≫ H.U'.ι = (formalPuncturedCusp _ _).ι ≫
      Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L_cov.Y'.presheaf.stalk z) _))) ≫
      L_cov.Y'.fromSpecStalk z)
    (triv : (InvertibleSheaf.pullback ι).obj H.ω ≅ InvertibleSheaf.trivial _)
    (D : FormalTateHodgeTriv H.ω (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')
      (FormalRingQ0Lat.augIdeal O'))
    (hDι : D.ι = ι)
    (hDtriv : D.triv = eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj H.ω) hDι) ≪≫ triv)
    (hcodim : ∀ x ∉ formalPuncturedSpec (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')
      (FormalRingQ0Lat.augIdeal O'), 2 ≤ Order.coheight x)
    (k : ℕ) (t : Γ((TauCeti.tensorPow H.ω k).obj, ⊤)) :
    letI := hU_fin; letI := hIC
    letI : IsDomain (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O') := isDomain_formalRingQ0Lat
    letI : IsNoetherianRing (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O') :=
      isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O'
    D.tateQExp hcodim k ⊤ le_top t =
      pullCuspFormalSeries H hg hU_fin hL_ne O' hIC
        (show z ∈ (⊤ : L_cov.Y'.Opens) from trivial) e ι hι triv k
        (topToPreimageTop H.U'.ι (TauCeti.tensorPow H.ω k).obj t) := by
  let _ := hU_fin; let _ := hIC
  let _ : IsDomain (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O') := isDomain_formalRingQ0Lat
  let _ : IsNoetherianRing (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O') :=
    isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O'
  rw [tateQExp_eq_hartogs_evalTrivPow hg hL_ne O' D hcodim k ⊤ le_top t]
  refine Eq.trans (congrArg _ ?_)
    (pullCuspFormalSeries_top_eq_evalTrivPow H hg hU_fin hL_ne O' hIC e ι hι triv k t).symm
  let ιD : (formalPuncturedCusp (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')
      (FormalRingQ0Lat.augIdeal O')).toScheme ⟶ H.U'.toScheme := D.ι
  let trivD : (InvertibleSheaf.pullback ιD).obj H.ω ≅ InvertibleSheaf.trivial _ := D.triv
  have hhom : (trivD ≪≫ InvertibleSheaf.trivialIsoTensorUnit _).hom =
      (eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj H.ω) hDι) ≪≫
        (triv ≪≫ InvertibleSheaf.trivialIsoTensorUnit _)).hom := by
    change (D.triv ≪≫ InvertibleSheaf.trivialIsoTensorUnit _).hom = _
    rw [hDtriv]; exact Category.assoc _ _ _
  change evalTrivPow ιD H.ω (trivD ≪≫ InvertibleSheaf.trivialIsoTensorUnit _) k ⊤ le_top t = _
  rw [evalTrivPow_congr_hom ιD H.ω hhom k ⊤ le_top t]
  exact evalTrivPow_congr_map (f₁ := ι) (f₂ := ιD) hDι.symm H.ω
    (triv ≪≫ InvertibleSheaf.trivialIsoTensorUnit _) k ⊤ le_top le_top t

end TateQExpTop

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
