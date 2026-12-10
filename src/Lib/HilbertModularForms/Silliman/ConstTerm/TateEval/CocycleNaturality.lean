module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspHartogs
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.Interface
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.PuncturedTransport
import Mathlib.Tactic.Ring

/-!
# Naturality of Formal Punctured-Cusp Pullbacks and Cocycle Action

Shared lemmas used by `EvalBuilder` and `InvariantsDescent`:
1. `hartogs_comp_puncturedCuspGlobalRingHom`: Hartogs inverse cancels `puncturedCuspGlobalRingHom`.
2. `hartogs_formalPuncturedCuspIso_appTop`: `formalPuncturedCuspIsoOfRingEquiv` intertwines
   `τ.appTop` with `σ`.
3. `pullCuspSection_smul`: `𝒪_{Y'}`-linearity of `pullCuspSection`
   and identification of the ring multiplier with `e (globalToCompletedStalk ...)`.
4. `pullCuspSection_linAction`: `pullCuspSection` intertwines `SheafLinearization.pushforwardAction`
   of `H.linω.tensorPow k` with `evalUnitEndTop (formalCuspCocycleEnd ...) * τ.appTop (...)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing
  Limits MonoidalCategory NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section HartogsCompat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The Hartogs equivalence `(puncturedCuspToSpecSections ...).trans (formalPuncturedCusp_sectionsEquiv ...)`
is two-sided inverse to `puncturedCuspGlobalRingHom T I_aug`. -/
theorem hartogs_comp_puncturedCuspGlobalRingHom
    (T : Type) [CommRing T] [IsDomain T] [IsNoetherianRing T] [IsIntegrallyClosed T]
    (I_aug : Ideal T) (hcodim : ∀ x : Spec (.of T), I_aug ≤ x.asIdeal → 2 ≤ Order.coheight x)
    (t : T) :
    ((puncturedCuspToSpecSections T I_aug).trans
        (formalPuncturedCusp_sectionsEquiv_of_isNormal T I_aug hcodim))
      (puncturedCuspGlobalRingHom T I_aug t) = t := by
  let U_form := formalPuncturedCusp T I_aug
  let e1 := puncturedCuspToSpecSections T I_aug
  let e2 := formalPuncturedCusp_sectionsEquiv_of_isNormal T I_aug hcodim
  change e2 (e1 (U_form.ι.appTop ((Scheme.ΓSpecIso (.of T)).inv t))) = t
  have he1 : e1 (U_form.ι.appTop ((Scheme.ΓSpecIso (.of T)).inv t)) =
      (Spec (.of T)).presheaf.map U_form.leTop.op ((Scheme.ΓSpecIso (.of T)).inv t) := by
    have himg : U_form.ι ''ᵁ ⊤ = U_form := by
      rw [Scheme.Hom.image_top_eq_opensRange, U_form.opensRange_ι]
    dsimp only [e1, puncturedCuspToSpecSections, RingEquiv.coe_mk, Equiv.coe_fn_mk, Iso.trans_hom,
      ConcreteCategory.comp_apply, Iso.symm_hom, Functor.mapIso_hom]
    have htop_eq : U_form.ι.appTop ((Scheme.ΓSpecIso (.of T)).inv t) =
        U_form.ι.appLE ⊤ ⊤ (Scheme.Hom.preimage_top _).ge ((Scheme.ΓSpecIso (.of T)).inv t) :=
      congrArg (fun φ ↦ φ ((Scheme.ΓSpecIso (.of T)).inv t))
        (Scheme.Hom.appLE_eq_app U_form.ι (U := ⊤)).symm
    rw [htop_eq, ← CommRingCat.comp_apply, Scheme.Hom.appLE_appIso_inv_assoc,
      ← (Spec (.of T)).presheaf.map_comp]
    congr 2
  rw [he1]; conv_rhs => rw [← e2.apply_symm_apply t]
  congr 1

/-- `formalPuncturedCuspIsoOfRingEquiv` intertwines `τ.appTop` with `σ` under Hartogs. -/
theorem hartogs_formalPuncturedCuspIso_appTop
    {L₁ L₂ : Submodule ℤ F} {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₁ : L₁ ≤ ((M₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₂ : L₂ ≤ ((M₂ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U₁ U₂ : Subgroup (𝓞 F)ˣ}
    {hU₁ : U₁ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hU₂ : U₂ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    {hUL₂ : ∀ u ∈ U₂, ∀ ν ∈ L₂, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₂}
    (hg : 2 ≤ Module.finrank ℚ F)
    (hU₁_fin : U₁.FiniteIndex) (hL₁_ne : L₁ ≠ ⊥)
    (hU₂_fin : U₂.FiniteIndex) (hL₂_ne : L₂ ≠ ⊥)
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (hIC₁ : IsIntegrallyClosed (FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ A))
    (hIC₂ : IsIntegrallyClosed (FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A))
    (σ : FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A ≃+* FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ A)
    (hσ : ∀ x, FormalRingQ0Lat.constCoeffHom A (σ x) = FormalRingQ0Lat.constCoeffHom A x)
    (x : Γ((formalPuncturedCusp (FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A)
        (FormalRingQ0Lat.augIdeal A)).toScheme, ⊤)) :
    let T₁ := FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ A
    let T₂ := FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A
    let _ := hU₁_fin; have _ := hIC₁
    let _ := hU₂_fin; have _ := hIC₂
    let e_hart₁ := (puncturedCuspToSpecSections T₁ (FormalRingQ0Lat.augIdeal A)).trans
      (formalPuncturedCusp_sectionsEquiv hg hL₁_ne A)
    let e_hart₂ := (puncturedCuspToSpecSections T₂ (FormalRingQ0Lat.augIdeal A)).trans
      (formalPuncturedCusp_sectionsEquiv hg hL₂_ne A)
    e_hart₁ ((formalPuncturedCuspIsoOfRingEquiv A σ hσ).appTop x) = σ (e_hart₂ x) := by
  let T₁ := FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ A
  let T₂ := FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A
  let _ : IsDomain T₁ := isDomain_formalRingQ0Lat
  let _ : IsNoetherianRing T₁ := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL₁_ne A
  let _ : IsDomain T₂ := isDomain_formalRingQ0Lat
  let _ : IsNoetherianRing T₂ := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL₂_ne A
  let _ := hU₁_fin; have _ := hIC₁
  let _ := hU₂_fin; have _ := hIC₂
  let e_hart₁ := (puncturedCuspToSpecSections T₁ (FormalRingQ0Lat.augIdeal A)).trans
    (formalPuncturedCusp_sectionsEquiv hg hL₁_ne A)
  let e_hart₂ := (puncturedCuspToSpecSections T₂ (FormalRingQ0Lat.augIdeal A)).trans
    (formalPuncturedCusp_sectionsEquiv hg hL₂_ne A)
  have he2 : ∃ t₂ : T₂, x = puncturedCuspGlobalRingHom T₂ (FormalRingQ0Lat.augIdeal A) t₂ := by
    refine ⟨e_hart₂ x, ?_⟩
    apply e_hart₂.injective
    exact (hartogs_comp_puncturedCuspGlobalRingHom T₂ _
      (two_le_coheight_formalRingQ0Lat_augIdeal hg hL₂_ne) (e_hart₂ x)).symm
  dsimp only [e_hart₂, formalPuncturedCusp_sectionsEquiv] at he2 ⊢
  obtain ⟨t₂, rfl⟩ := he2
  rw [hartogs_comp_puncturedCuspGlobalRingHom T₂ _
    (two_le_coheight_formalRingQ0Lat_augIdeal hg hL₂_ne) t₂]
  have happ : (formalPuncturedCuspIsoOfRingEquiv A σ hσ).appTop
      (puncturedCuspGlobalRingHom T₂ (FormalRingQ0Lat.augIdeal A) t₂) =
      puncturedCuspGlobalRingHom T₁ (FormalRingQ0Lat.augIdeal A) (σ t₂) := by
    dsimp only [puncturedCuspGlobalRingHom, RingHom.comp_apply]
    have hc := formalPuncturedCuspIsoOfRingEquiv_comp_ι A σ hσ
    have happ_top := congrArg (fun f : (formalPuncturedCusp T₁ _).toScheme ⟶ Spec (.of T₂) ↦
      f.appTop ((Scheme.ΓSpecIso (.of T₂)).inv t₂)) hc
    change (formalPuncturedCuspIsoOfRingEquiv A σ hσ).appTop
        ((formalPuncturedCusp T₂ _).ι.appTop ((Scheme.ΓSpecIso (.of T₂)).inv t₂)) =
      (formalPuncturedCusp T₁ _).ι.appTop
        ((Spec.map (CommRingCat.ofHom σ.toRingHom)).appTop ((Scheme.ΓSpecIso (.of T₂)).inv t₂))
      at happ_top
    rw [happ_top]
    congr 1
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom σ.toRingHom)) t₂).symm
  rw [happ]
  erw [hartogs_comp_puncturedCuspGlobalRingHom T₁ _
    (two_le_coheight_formalRingQ0Lat_augIdeal hg hL₁_ne) (σ t₂)]

end HartogsCompat

section PullbackCompatibility

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- `pullCuspSection` equals `(pullbackPowUnitIso ι_z triv_z k).hom.app ⊤` applied to
`ι_z.pullbackSectionsLE`. -/
lemma pullCuspSection_eq_pullbackSectionsLE
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
    {z : L.Y'} {W : L.Y'.Opens} (hzW : z ∈ W)
    {T : Type} [CommRing T] {I_aug : Ideal T}
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) ≃+* T)
    (ι_z : (formalPuncturedCusp T I_aug).toScheme ⟶ H.U'.toScheme)
    (hι_z : ι_z ≫ H.U'.ι =
      (formalPuncturedCusp T I_aug).ι ≫
        Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))) ≫
        L.Y'.fromSpecStalk z)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H.ω ≅ InvertibleSheaf.trivial _)
    (k : ℕ) (hpre : (⊤ : (formalPuncturedCusp T I_aug).toScheme.Opens) ≤ ι_z ⁻¹ᵁ (H.U'.ι ⁻¹ᵁ W))
    (s : Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ W)) :
    pullCuspSection H hzW e ι_z hι_z triv_z k s =
      (pullbackPowUnitIso ι_z triv_z k).hom.app ⊤
        (ι_z.pullbackSectionsLE (TauCeti.tensorPow H.ω k).obj (H.U'.ι ⁻¹ᵁ W) ⊤ hpre s) := by
  rw [pullCuspSection, Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
  congr 2

/-- `pullCuspSection` is `𝒪_{Y'}`-linear, pulling out `b : Γ(L.Y', W)` as
`puncturedCuspGlobalRingHom T I_aug (e (globalToCompletedStalk L.Y' z (germ W z hzW b)))`. -/
theorem pullCuspSection_smul
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
    {z : L.Y'} {W : L.Y'.Opens} (hzW : z ∈ W)
    {T : Type} [CommRing T] {I_aug : Ideal T}
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) ≃+* T)
    (ι_z : (formalPuncturedCusp T I_aug).toScheme ⟶ H.U'.toScheme)
    (hι_z : ι_z ≫ H.U'.ι =
      (formalPuncturedCusp T I_aug).ι ≫
        Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))) ≫
        L.Y'.fromSpecStalk z)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H.ω ≅ InvertibleSheaf.trivial _)
    (k : ℕ) (b : Γ(L.Y', W)) (s : Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ W)) :
    pullCuspSection H hzW e ι_z hι_z triv_z k ((H.U'.ι.app W b) • s) =
      puncturedCuspGlobalRingHom T I_aug
          (e (algebraMap (L.Y'.presheaf.stalk z) _ (L.Y'.presheaf.germ W z hzW b))) *
        pullCuspSection H hzW e ι_z hι_z triv_z k s := by
  let U_form := formalPuncturedCusp T I_aug
  let W_U : H.U'.toScheme.Opens := H.U'.ι ⁻¹ᵁ W
  have hpre : (⊤ : U_form.toScheme.Opens) ≤ ι_z ⁻¹ᵁ W_U := fun u _ ↦ by
    have hcomp := congrArg (fun f : U_form.toScheme ⟶ L.Y' ↦ f u) hι_z
    change H.U'.ι (ι_z u) = _ at hcomp
    change H.U'.ι (ι_z u) ∈ W
    rw [hcomp]
    exact range_adicCompletion_fromSpecStalk_subset z W hzW T e U_form.ι ⟨u, rfl⟩
  rw [pullCuspSection_eq_pullbackSectionsLE H hzW e ι_z hι_z triv_z k hpre,
    pullCuspSection_eq_pullbackSectionsLE H hzW e ι_z hι_z triv_z k hpre,
    map_smulₛₗ]
  have hsmul := ((pullbackPowUnitIso ι_z triv_z k).hom.app_smul
    ((ι_z.appLE W_U ⊤ hpre) ((H.U'.ι.app W) b))
    (ι_z.pullbackSectionsLE (TauCeti.tensorPow H.ω k).obj W_U ⊤ hpre s))
  change (pullbackPowUnitIso ι_z triv_z k).hom.app ⊤ _ = _ at hsmul ⊢
  erw [hsmul]
  change (ι_z.appLE W_U ⊤ hpre ((H.U'.ι.app W) b)) * _ = _
  congr 1
  have hcomp_app : (ι_z.appLE W_U ⊤ hpre) ((H.U'.ι.app W) b) =
      ((ι_z ≫ H.U'.ι).appLE W ⊤ (by intro u hu; exact hpre hu)) b := by
    rw [Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  rw [hcomp_app]
  have hle_top : (⊤ : U_form.toScheme.Opens) ≤
      (U_form.ι ≫ Spec.map (CommRingCat.ofHom (e.toRingHom.comp
        (algebraMap (L.Y'.presheaf.stalk z) _))) ≫ L.Y'.fromSpecStalk z) ⁻¹ᵁ W := by
    rw [← hι_z]; exact hpre
  have happ_eq := Scheme.Hom.congr_appLE _ hι_z W ⊤ (by intro u hu; exact hpre hu) hle_top
  rw [ConcreteCategory.congr_hom happ_eq b]
  dsimp only [puncturedCuspGlobalRingHom, RingHom.comp_apply]
  let j := Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _)))
  have htop_j : (j ≫ L.Y'.fromSpecStalk z).appLE W ⊤ (fun q _ ↦ by
        exact range_adicCompletion_fromSpecStalk_subset z W hzW T e (𝟙 _) ⟨q, rfl⟩) b =
      (Scheme.ΓSpecIso (.of T)).inv
        (e (algebraMap (L.Y'.presheaf.stalk z) _ (L.Y'.presheaf.germ W z hzW b))) := by
    have hfrom_sub : (⊤ : (Spec (.of (L.Y'.presheaf.stalk z))).Opens) ≤
        L.Y'.fromSpecStalk z ⁻¹ᵁ W := fun q _ ↦ by
      obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hzW₀, hW₀W⟩ :=
        L.Y'.isBasis_affineOpens.exists_subset_of_mem_open hzW W.isOpen
      have hfs := hW₀.fromSpecStalk_eq_fromSpecStalk hzW₀
      dsimp only [IsAffineOpen.fromSpecStalk] at hfs
      change L.Y'.fromSpecStalk z q ∈ W
      rw [← hfs, Scheme.Hom.comp_apply]
      exact hW₀W (hW₀.range_fromSpec.le ⟨_, rfl⟩)
    have hcomp_app : (j ≫ L.Y'.fromSpecStalk z).appLE W ⊤ (fun q _ ↦
          range_adicCompletion_fromSpecStalk_subset z W hzW T e (𝟙 _) ⟨q, rfl⟩) =
        L.Y'.presheaf.germ W z hzW ≫ (Scheme.ΓSpecIso (.of (L.Y'.presheaf.stalk z))).inv ≫
          j.appTop := by
      rw [← Scheme.Hom.appLE_comp_appLE j (L.Y'.fromSpecStalk z) W ⊤ ⊤ hfrom_sub
        (Scheme.Hom.preimage_top _).ge]
      rw [Scheme.Hom.appLE, Scheme.Hom.appLE, Scheme.fromSpecStalk_app hzW, Category.assoc,
        Category.assoc, Category.assoc]
      congr 2
    rw [ConcreteCategory.congr_hom hcomp_app b]
    have hn := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))))
      (L.Y'.presheaf.germ W z hzW b)
    exact hn.symm
  have hcomp_uf : ((U_form.ι ≫ (j ≫ L.Y'.fromSpecStalk z)).appLE W ⊤ hle_top) b =
      U_form.ι.appTop ((j ≫ L.Y'.fromSpecStalk z).appLE W ⊤ (fun q _ ↦
        range_adicCompletion_fromSpecStalk_subset z W hzW T e (𝟙 _) (Set.mem_range_self q)) b) := by
    rw [← Scheme.Hom.appLE_comp_appLE U_form.ι (j ≫ L.Y'.fromSpecStalk z) W ⊤ ⊤
      (fun q _ ↦ range_adicCompletion_fromSpecStalk_subset z W hzW T e (𝟙 _)
        (Set.mem_range_self q))
      (Scheme.Hom.preimage_top _).ge, CommRingCat.comp_apply]
    erw [Scheme.Hom.appLE_eq_app U_form.ι (U := ⊤)]
  rw [hcomp_uf, htop_j]

/-- `pullCuspSection` intertwines the `H.linω.tensorPow k`-action on `(ℱ' k)` with
`evalUnitEndTop (formalCuspCocycleEnd ...) * τ.appTop (...)`. -/
theorem pullCuspSection_linAction
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
    (k : ℕ) (g : L.G) {z₁ z₂ : L.Y'} (_hz : ((L.σY' g⁻¹).asIso.hom) z₁ = z₂)
    {W₁ W₂ : L.Y'.Opens} (hz₁ : z₁ ∈ W₁) (hz₂ : z₂ ∈ W₂)
    (hW : ((L.σY' g⁻¹).asIso.hom) ⁻¹ᵁ W₂ = W₁)
    {T₁ T₂ : Type} [CommRing T₁] [CommRing T₂] {I₁ : Ideal T₁} {I₂ : Ideal T₂}
    (e₁ : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z₁)) (L.Y'.presheaf.stalk z₁) ≃+* T₁)
    (e₂ : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z₂)) (L.Y'.presheaf.stalk z₂) ≃+* T₂)
    (ι₁ : (formalPuncturedCusp T₁ I₁).toScheme ⟶ H.U'.toScheme)
    (ι₂ : (formalPuncturedCusp T₂ I₂).toScheme ⟶ H.U'.toScheme)
    (hι₁ : ι₁ ≫ H.U'.ι = (formalPuncturedCusp T₁ I₁).ι ≫ Spec.map (CommRingCat.ofHom
      (e₁.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z₁) _))) ≫ L.Y'.fromSpecStalk z₁)
    (hι₂ : ι₂ ≫ H.U'.ι = (formalPuncturedCusp T₂ I₂).ι ≫ Spec.map (CommRingCat.ofHom
      (e₂.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z₂) _))) ≫ L.Y'.fromSpecStalk z₂)
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj H.ω ≅ InvertibleSheaf.trivial _)
    (triv₂ : (InvertibleSheaf.pullback ι₂).obj H.ω ≅ InvertibleSheaf.trivial _)
    (τ : (formalPuncturedCusp T₁ I₁).toScheme ⟶ (formalPuncturedCusp T₂ I₂).toScheme)
    (hτ : τ ≫ ι₂ = ι₁ ≫ (restrictAction L.σY' H.hU'_inv g⁻¹).asIso.hom)
    (s₁ : Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ W₁))
    (s₂ : Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ W₂))
    (hs₁ : (((TauCeti.tensorPow H.ω k).obj).presheaf.map
        (eqToHom (show ((restrictAction L.σY' H.hU'_inv) g⁻¹).asIso.hom ⁻¹ᵁ (H.U'.ι ⁻¹ᵁ W₂) =
            H.U'.ι ⁻¹ᵁ W₁ by
          rw [← Scheme.Hom.comp_preimage, restrictAction_hom_ι,
            Scheme.Hom.comp_preimage, hW])).op s₁ :
        Γ((Scheme.Modules.pushforward ((restrictAction L.σY' H.hU'_inv) g⁻¹).asIso.hom).obj
          (TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ W₂)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction
        ((restrictAction L.σY' H.hU'_inv) g⁻¹).asIso.hom).homEquiv _ _
          ((H.linω.tensorPow k).β g)).app (H.U'.ι ⁻¹ᵁ W₂) s₂) :
    pullCuspSection H hz₁ e₁ ι₁ hι₁ triv₁ k s₁ =
      evalUnitEndTop (formalCuspCocycleEnd H.linω k g ι₁ ι₂ τ hτ triv₁ triv₂) *
        τ.appTop (pullCuspSection H hz₂ e₂ ι₂ hι₂ triv₂ k s₂) := by
  let U_form₁ := formalPuncturedCusp T₁ I₁
  let U_form₂ := formalPuncturedCusp T₂ I₂
  let σU := restrictAction L.σY' H.hU'_inv
  let fU : H.U'.toScheme ⟶ H.U'.toScheme := (σU g⁻¹).asIso.hom
  let ℳ := (TauCeti.tensorPow H.ω k).obj
  let W₁U : H.U'.toScheme.Opens := H.U'.ι ⁻¹ᵁ W₁
  let W₂U : H.U'.toScheme.Opens := H.U'.ι ⁻¹ᵁ W₂
  have hpre₁ : (⊤ : U_form₁.toScheme.Opens) ≤ ι₁ ⁻¹ᵁ W₁U := fun u _ ↦ by
    have hcomp := congrArg (fun f : U_form₁.toScheme ⟶ L.Y' ↦ f u) hι₁
    change H.U'.ι (ι₁ u) = _ at hcomp; change H.U'.ι (ι₁ u) ∈ W₁; rw [hcomp]
    exact range_adicCompletion_fromSpecStalk_subset z₁ W₁ hz₁ T₁ e₁ U_form₁.ι ⟨u, rfl⟩
  have hpre₂ : (⊤ : U_form₂.toScheme.Opens) ≤ ι₂ ⁻¹ᵁ W₂U := fun u _ ↦ by
    have hcomp := congrArg (fun f : U_form₂.toScheme ⟶ L.Y' ↦ f u) hι₂
    change H.U'.ι (ι₂ u) = _ at hcomp; change H.U'.ι (ι₂ u) ∈ W₂; rw [hcomp]
    exact range_adicCompletion_fromSpecStalk_subset z₂ W₂ hz₂ T₂ e₂ U_form₂.ι ⟨u, rfl⟩
  let φ := formalCuspCocycleEnd H.linω k g ι₁ ι₂ τ hτ triv₁ triv₂
  let y := pullCuspSection H hz₂ e₂ ι₂ hι₂ triv₂ k s₂
  have hy_smul : evalUnitEndTop φ * τ.appTop y = φ.app ⊤ (τ.appTop y) := by
    let u₁ : Γ(𝟙_ U_form₁.toScheme.Modules, ⊤) := (1 : Γ(U_form₁.toScheme, ⊤))
    have h1 := φ.app_smul (τ.appTop y) u₁
    have hsm1 : τ.appTop y • u₁ = τ.appTop y := (mul_one (τ.appTop y) :
      τ.appTop y * (1 : Γ(U_form₁.toScheme, ⊤)) = τ.appTop y)
    rw [hsm1] at h1
    change _ = _ * evalUnitEndTop φ at h1
    rw [h1]; ring
  rw [hy_smul]
  let y₀ : Γ(𝟙_ U_form₁.toScheme.Modules, ⊤) := τ.appTop y
  change _ = φ.app ⊤ y₀
  dsimp only [φ, formalCuspCocycleEnd]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  let y₂ : Γ(𝟙_ U_form₂.toScheme.Modules, ⊤) := y
  have h_unit : ((Scheme.Modules.pullbackObjUnitIso τ).symm.hom.app ⊤) y₀ =
      τ.pullbackSections (𝟙_ U_form₂.toScheme.Modules) ⊤ y₂ := by
    let u₁ : Γ(𝟙_ U_form₁.toScheme.Modules, ⊤) := (1 : Γ(U_form₁.toScheme, ⊤))
    have hsm := (Scheme.Modules.pullbackObjUnitIso τ).symm.hom.app_smul (τ.appTop y) u₁
    have hsm1 : τ.appTop y • u₁ = y₀ := (mul_one (τ.appTop y) :
      τ.appTop y * (1 : Γ(U_form₁.toScheme, ⊤)) = τ.appTop y)
    rw [hsm1] at hsm
    erw [Scheme.Hom.pullbackObjUnitIso_inv_app_one] at hsm
    let u₂ : Γ(𝟙_ U_form₂.toScheme.Modules, ⊤) := (1 : Γ(U_form₂.toScheme, ⊤))
    have hpb := (τ.pullbackSections (𝟙_ U_form₂.toScheme.Modules) ⊤).map_smulₛₗ y u₂
    have hsm2 : y • u₂ = y₂ := (mul_one y : y * (1 : Γ(U_form₂.toScheme, ⊤)) = y)
    rw [hsm2] at hpb
    exact hsm.trans hpb.symm
  rw [h_unit]
  -- Step 2: naturality of `τ.pullbackSections` with `(pullbackPowUnitIso ι₂ triv₂ k).inv`
  have h_nat2 : ((Scheme.Modules.pullback τ).map (pullbackPowUnitIso ι₂ triv₂ k).inv).app ⊤
        (τ.pullbackSections (𝟙_ U_form₂.toScheme.Modules) ⊤ y₂) =
      τ.pullbackSections ((Scheme.Modules.pullback ι₂).obj ℳ) ⊤
        (ι₂.pullbackSectionsLE ℳ W₂U ⊤ hpre₂ s₂) := by
    erw [← Scheme.Hom.pullbackSectionsLE_top (g := τ),
      ← Scheme.Hom.pullbackSectionsLE_top (g := τ)]
    rw [Scheme.Hom.pullbackSectionsLE_naturality]
    congr 1
    change (pullbackPowUnitIso ι₂ triv₂ k).inv.app ⊤ (pullCuspSection H hz₂ e₂ ι₂ hι₂ triv₂ k s₂) = _
    rw [pullCuspSection_eq_pullbackSectionsLE H hz₂ e₂ ι₂ hι₂ triv₂ k hpre₂]
    exact congrArg (fun f : (Scheme.Modules.pullback ι₂).obj ℳ ⟶
        (Scheme.Modules.pullback ι₂).obj ℳ ↦ f.app ⊤ _)
      (pullbackPowUnitIso ι₂ triv₂ k).hom_inv_id
  rw [h_nat2]
  -- Step 3: `(pullbackComp τ ι₂)` + `pullbackCongr hτ` + `(pullbackComp ι₁ fU).inv`
  have hpre_τ : (⊤ : U_form₁.toScheme.Opens) ≤ τ ⁻¹ᵁ (⊤ : U_form₂.toScheme.Opens) := by simp
  have h_comp1 : ((Scheme.Modules.pullbackComp τ ι₂).hom.app ℳ).app ⊤
        (τ.pullbackSections ((Scheme.Modules.pullback ι₂).obj ℳ) ⊤
          (ι₂.pullbackSectionsLE ℳ W₂U ⊤ hpre₂ s₂)) =
      (τ ≫ ι₂).pullbackSectionsLE ℳ W₂U ⊤ (hpre_τ.trans (Set.preimage_mono hpre₂)) s₂ := by
    rw [← Scheme.Hom.pullbackSectionsLE_top (g := τ)]
    exact Scheme.Hom.pullbackSectionsLE_comp_hom ι₂ ℳ W₂U τ ⊤ hpre₂ hpre_τ s₂
  rw [h_comp1, Scheme.Hom.pullbackSectionsLE_congr _ _ _ _ _ hτ]
  have hpre_ιf : (⊤ : U_form₁.toScheme.Opens) ≤ ι₁ ⁻¹ᵁ (fU ⁻¹ᵁ W₂U) := by
    intro u hu
    have hcomp := congrArg (fun f : U_form₁.toScheme ⟶ H.U'.toScheme ↦ f u) hτ
    change ι₂ (τ u) = fU (ι₁ u) at hcomp
    change fU (ι₁ u) ∈ W₂U
    rw [← hcomp]; exact hpre₂ (by trivial : τ u ∈ (⊤ : U_form₂.toScheme.Opens))
  have h_comp2 (hpre_c : (⊤ : U_form₁.toScheme.Opens) ≤ (ι₁ ≫ fU) ⁻¹ᵁ W₂U) :
      ((Scheme.Modules.pullbackComp ι₁ fU).inv.app ℳ).app ⊤
        ((ι₁ ≫ fU).pullbackSectionsLE ℳ W₂U ⊤ hpre_c s₂) =
      ι₁.pullbackSectionsLE ((Scheme.Modules.pullback fU).obj ℳ) (fU ⁻¹ᵁ W₂U) ⊤ hpre_ιf
        (fU.pullbackSections ℳ W₂U s₂) := by
    rw [← Scheme.Hom.pullbackSectionsLE_self fU ℳ W₂U s₂]
    exact Scheme.Hom.pullbackSectionsLE_comp fU ℳ W₂U ι₁ (fU ⁻¹ᵁ W₂U) le_rfl hpre_ιf s₂
  erw [h_comp2 _, Scheme.Hom.pullbackSectionsLE_naturality]
  have h_adj : ((H.linω.tensorPow k).β g).app (fU ⁻¹ᵁ W₂U) (fU.pullbackSections ℳ W₂U s₂) =
      (((Scheme.Modules.pullbackPushforwardAdjunction fU).homEquiv ℳ ℳ
        ((H.linω.tensorPow k).β g)).app W₂U s₂) :=
    (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply fU
      ((H.linω.tensorPow k).β g) W₂U s₂).symm
  rw [h_adj]
  have hWU : fU ⁻¹ᵁ W₂U = W₁U := by
    dsimp only [fU, σU, W₂U, W₁U]
    rw [← Scheme.Hom.comp_preimage, restrictAction_hom_ι, Scheme.Hom.comp_preimage, hW]
  have hs₁' : (((Scheme.Modules.pullbackPushforwardAdjunction fU).homEquiv ℳ ℳ
      ((H.linω.tensorPow k).β g)).app W₂U s₂ : Γ(ℳ, fU ⁻¹ᵁ W₂U)) =
      ℳ.presheaf.map (eqToHom hWU).op s₁ := hs₁.symm
  rw [hs₁']
  have h_map := Scheme.Hom.pullbackSectionsLE_map ι₁ ℳ W₁U ⊤ hpre₁
    (eqToHom hWU : fU ⁻¹ᵁ W₂U ⟶ W₁U) hpre_ιf s₁
  erw [h_map]
  exact pullCuspSection_eq_pullbackSectionsLE H hz₁ e₁ ι₁ hι₁ triv₁ k hpre₁ s₁

end PullbackCompatibility

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
