module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.AffineGluing
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DetExact
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.IterCupGlobalIntegralAux
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TopDirectImageIso
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.CechCupChangeBase
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.IterCupGlobalAux
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TopDirectImageAux
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Global Iterated Cup Product Isomorphism over Integral Schemes with `2 ≠ 0` (Link 7a)

Generalizes `IterCupGlobal.nonempty_det_firstDirectImageUnit_iso_topDirectImageUnit` from
`IsUnit (2 : Γ(S, ⊤))` to `[IsIntegral S]` with `(2 : Γ(S, ⊤)) ≠ 0` (valid integrally at `p = 2`!).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TopCat.Presheaf TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

private abbrev preimageOverInt {S : Scheme.{0}} (A : AbelianScheme S) {U : S.Opens}
    (hU : IsAffineOpen U) :
    (A.toOver.hom ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) :=
  ⟨(A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom⟩

private def iterCupLocalLinearOfTF (R : Type) [CommRing R]
    (W : Scheme.{0}) [W.Over (Spec (.of R))] [CompactSpace W] [IsSeparated (W ↘ Spec (.of R))]
    (g : ℕ) (htf : ∀ y : Cohomology (SheafOfModules.unit W.ringCatSheaf) g, y + y = 0 → y = 0)
    {Γ1 Γg : Type*} [AddCommGroup Γ1] [Module R Γ1] [AddCommGroup Γg] [Module R Γg]
    (e1 : letI := unitCohModule R W 1; Γ1 ≃ₗ[R] Cohomology (SheafOfModules.unit W.ringCatSheaf) 1)
    (eg : letI := unitCohModule R W g; Γg ≃ₗ[R] Cohomology (SheafOfModules.unit W.ringCatSheaf) g) :
    ⋀[R]^g Γ1 →ₗ[R] Γg :=
  let _ := unitCohModule R W 1
  let _ := unitCohModule R W g
  eg.symm.toLinearMap ∘ₗ exposedIterCupExtOfTF R W g htf ∘ₗ exteriorPower.map g e1.toLinearMap

private lemma iterCupLocalLinearOfTF_ιMulti (R : Type) [CommRing R]
    (W : Scheme.{0}) [W.Over (Spec (.of R))] [CompactSpace W] [IsSeparated (W ↘ Spec (.of R))]
    (g : ℕ) (htf : ∀ y : Cohomology (SheafOfModules.unit W.ringCatSheaf) g, y + y = 0 → y = 0)
    {Γ1 Γg : Type*} [AddCommGroup Γ1] [Module R Γ1] [AddCommGroup Γg] [Module R Γg]
    (e1 : letI := unitCohModule R W 1; Γ1 ≃ₗ[R] Cohomology (SheafOfModules.unit W.ringCatSheaf) 1)
    (eg : letI := unitCohModule R W g; Γg ≃ₗ[R] Cohomology (SheafOfModules.unit W.ringCatSheaf) g)
    (m : Fin g → Γ1) :
    letI := unitCohModule R W g
    iterCupLocalLinearOfTF R W g htf e1 eg (exteriorPower.ιMulti R g m) =
      eg.symm (exposedIterCupRing R W g (fun i ↦ e1 (m i))) := by
  let _ := unitCohModule R W 1
  let _ := unitCohModule R W g
  rw [iterCupLocalLinearOfTF, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, exteriorPower.map_apply_ιMulti, exposedIterCupExtOfTF_ιMulti]
  simp only [LinearEquiv.coe_toLinearMap]
  rfl

private def iterCupLocalLinearInt {S : Scheme.{0}} [IsLocallyNoetherian S] [IsIntegral S]
    (h2_ne : (2 : Γ(S, ⊤)) ≠ 0) (A : AbelianScheme S) {g : ℕ}
    [SmoothOfRelativeDimension g A.toOver.hom] {M : InvertibleSheaf A.toScheme} {d : ℕ}
    {s : Fin d → Γ(M.obj, ⊤)} (hF : FieldFiberDualityInput A g M s)
    (U : S.Opens) (hU : IsAffineOpen U) :
    ⋀[Γ(S, U)]^g Γ((firstDirectImageUnit A g).obj, U) →ₗ[Γ(S, U)]
      Γ((topDirectImageUnit A hF).obj, U) :=
  let _ := preimageOverInt A hU
  have : CompactSpace (A.toOver.hom ⁻¹ᵁ U).toScheme := compactSpace_preimage_of_affine A hU
  have : IsSeparated ((A.toOver.hom ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) :=
    isSeparated_preimage_of_affine A hU
  let _ := unitCohModule Γ(S, U) (A.toOver.hom ⁻¹ᵁ U).toScheme 1
  let _ := unitCohModule Γ(S, U) (A.toOver.hom ⁻¹ᵁ U).toScheme g
  iterCupLocalLinearOfTF Γ(S, U) (A.toOver.hom ⁻¹ᵁ U).toScheme g
    (twoTorsionFree_topCoh_preimage h2_ne A hF hU)
    (higherDirectImageSectionsLinearEquiv A 1 hU)
    (higherDirectImageSectionsLinearEquiv A g hU)

private def iterCupLocalAltInt {S : Scheme.{0}} [IsLocallyNoetherian S] [IsIntegral S]
    (h2_ne : (2 : Γ(S, ⊤)) ≠ 0) (A : AbelianScheme S) {g : ℕ}
    [SmoothOfRelativeDimension g A.toOver.hom] {M : InvertibleSheaf A.toScheme} {d : ℕ}
    {s : Fin d → Γ(M.obj, ⊤)} (hF : FieldFiberDualityInput A g M s)
    (U : S.Opens) (hU : IsAffineOpen U) :
    (Γ((firstDirectImageUnit A g).obj, U)) [⋀^Fin g]→ₗ[Γ(S, U)]
      Γ((topDirectImageUnit A hF).obj, U) :=
  (exteriorPower.alternatingMapLinearEquiv (R := Γ(S, U))).symm (iterCupLocalLinearInt h2_ne A hF U hU)

private lemma iterCupLocalAltInt_apply {S : Scheme.{0}} [IsLocallyNoetherian S] [IsIntegral S]
    (h2_ne : (2 : Γ(S, ⊤)) ≠ 0) (A : AbelianScheme S) {g : ℕ}
    [SmoothOfRelativeDimension g A.toOver.hom] {M : InvertibleSheaf A.toScheme} {d : ℕ}
    {s : Fin d → Γ(M.obj, ⊤)} (hF : FieldFiberDualityInput A g M s)
    (U : S.Opens) (hU : IsAffineOpen U)
    (m : Fin g → Γ((firstDirectImageUnit A g).obj, U)) :
    let W := A.toOver.hom ⁻¹ᵁ U
    letI : W.toScheme.Over (Spec (.of Γ(S, U))) := ⟨(A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom⟩
    have : CompactSpace W.toScheme := compactSpace_preimage_of_affine A hU
    have : IsSeparated (W.toScheme ↘ Spec (.of Γ(S, U))) := isSeparated_preimage_of_affine A hU
    iterCupLocalAltInt h2_ne A hF U hU m =
      (higherDirectImageSectionsLinearEquiv A g hU).symm
        (exposedIterCupRing Γ(S, U) W.toScheme g
          (fun i ↦ higherDirectImageSectionsLinearEquiv A 1 hU (m i))) := by
  dsimp only
  let _ := preimageOverInt A hU
  have : CompactSpace (A.toOver.hom ⁻¹ᵁ U).toScheme := compactSpace_preimage_of_affine A hU
  have : IsSeparated ((A.toOver.hom ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) :=
    isSeparated_preimage_of_affine A hU
  let _ := unitCohModule Γ(S, U) (A.toOver.hom ⁻¹ᵁ U).toScheme 1
  let _ := unitCohModule Γ(S, U) (A.toOver.hom ⁻¹ᵁ U).toScheme g
  have h0 : iterCupLocalAltInt h2_ne A hF U hU m =
      iterCupLocalLinearInt h2_ne A hF U hU (exteriorPower.ιMulti Γ(S, U) g m) :=
    exteriorPower.alternatingMapLinearEquiv_symm_apply _ m
  rw [h0]
  dsimp only [iterCupLocalLinearInt]
  refine (iterCupLocalLinearOfTF_ιMulti Γ(S, U) (A.toOver.hom ⁻¹ᵁ U).toScheme g
    (twoTorsionFree_topCoh_preimage h2_ne A hF hU)
    (higherDirectImageSectionsLinearEquiv A 1 hU)
    (higherDirectImageSectionsLinearEquiv A g hU) m).trans ?_
  congr 1

private lemma iterCupLocalAltInt_compat {S : Scheme.{0}} [IsLocallyNoetherian S] [IsIntegral S]
    (h2_ne : (2 : Γ(S, ⊤)) ≠ 0) (A : AbelianScheme S) {g : ℕ}
    [SmoothOfRelativeDimension g A.toOver.hom] {M : InvertibleSheaf A.toScheme} {d : ℕ}
    {s : Fin d → Γ(M.obj, ⊤)} (hF : FieldFiberDualityInput A g M s)
    {V U : S.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U) (hVU : V ≤ U)
    (m : Fin g → Γ((firstDirectImageUnit A g).obj, U)) :
    (topDirectImageUnit A hF).obj.presheaf.map (homOfLE hVU).op (iterCupLocalAltInt h2_ne A hF U hU m) =
      iterCupLocalAltInt h2_ne A hF V hV
        (fun i ↦ (firstDirectImageUnit A g).obj.presheaf.map (homOfLE hVU).op (m i)) := by
  let W := A.toOver.hom ⁻¹ᵁ U
  let W' := A.toOver.hom ⁻¹ᵁ V
  let instW : W.toScheme.Over (Spec (.of Γ(S, U))) := ⟨(A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom⟩
  let instW'U : W'.toScheme.Over (Spec (.of Γ(S, U))) :=
    ⟨(preimageInclusion A hVU) ≫ ((A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom)⟩
  let instW'V : W'.toScheme.Over (Spec (.of Γ(S, V))) := ⟨(A.toOver.hom ∣_ V) ≫ hV.isoSpec.hom⟩
  have hcompW : CompactSpace W.toScheme := compactSpace_preimage_of_affine A hU
  have hcompW' : CompactSpace W'.toScheme := compactSpace_preimage_of_affine A hV
  have hsepW : @IsSeparated _ _ (W.toScheme ↘ Spec (.of Γ(S, U))) := isSeparated_preimage_of_affine A hU
  have hsepW'V : @IsSeparated _ _ (W'.toScheme ↘ Spec (.of Γ(S, V))) :=
    isSeparated_preimage_of_affine A hV
  have hsepW'U : @IsSeparated _ _ (instW'U.hom) := by
    change IsSeparated (preimageInclusion A hVU ≫ (W.toScheme ↘ Spec (.of Γ(S, U))))
    have := isOpenImmersion_resInclusion A hVU
    have := isAffineHom_resInclusion A hV hU hVU
    infer_instance
  let j := preimageInclusion A hVU
  have : IsOpenImmersion j := isOpenImmersion_resInclusion A hVU
  have : IsAffineHom j := isAffineHom_resInclusion A hV hU hVU
  have : @Scheme.Hom.IsOver _ _ j (Spec (.of Γ(S, U))) instW'U instW := ⟨rfl⟩
  rw [iterCupLocalAltInt_apply, iterCupLocalAltInt_apply]
  apply (higherDirectImageSectionsLinearEquiv A g hV).injective
  rw [LinearEquiv.apply_symm_apply]
  have hres_g := higherDirectImageSectionsLinearEquiv_res A g hV hU hVU
    ((higherDirectImageSectionsLinearEquiv A g hU).symm
      (@exposedIterCupRing Γ(S, U) _ W.toScheme instW hcompW hsepW g
        (fun i ↦ higherDirectImageSectionsLinearEquiv A 1 hU (m i))))
  change higherDirectImageSectionsLinearEquiv A g hV
      (((A.toOver.hom.higherDirectImage g).obj (SheafOfModules.unit A.toScheme.ringCatSheaf)).presheaf.map
        (homOfLE hVU).op _) = _
  rw [hres_g, LinearEquiv.apply_symm_apply]
  change @exposedCechPullbackHom Γ(S, U) _ W'.toScheme W.toScheme instW'U instW hcompW' hcompW
      hsepW'U hsepW j ⟨rfl⟩ g (@exposedIterCupRing Γ(S, U) _ W.toScheme instW hcompW hsepW g
        (fun i ↦ higherDirectImageSectionsLinearEquiv A 1 hU (m i))) =
    @exposedIterCupRing Γ(S, V) _ W'.toScheme instW'V hcompW' hsepW'V g
      (fun i ↦ higherDirectImageSectionsLinearEquiv A 1 hV
        ((firstDirectImageUnit A g).obj.presheaf.map (homOfLE hVU).op (m i)))
  rw [@exposedCechPullbackHom_iterCupRing Γ(S, U) _ W'.toScheme W.toScheme instW'U instW
    hcompW' hcompW hsepW'U hsepW j ⟨rfl⟩ g]
  have hres_1 (i : Fin g) := higherDirectImageSectionsLinearEquiv_res A 1 hV hU hVU (m i)
  have hfn : (fun i ↦ @exposedCechPullbackHom Γ(S, U) _ W'.toScheme W.toScheme instW'U instW hcompW' hcompW
        hsepW'U hsepW j ⟨rfl⟩ 1 (higherDirectImageSectionsLinearEquiv A 1 hU (m i))) =
      fun i ↦ higherDirectImageSectionsLinearEquiv A 1 hV
        ((firstDirectImageUnit A g).obj.presheaf.map (homOfLE hVU).op (m i)) := by
    funext i; exact (hres_1 i).symm
  rw [hfn]
  exact @exposedIterCupRing_changeBase W'.toScheme hcompW' Γ(S, V) Γ(S, U) _ _ instW'V instW'U
    hsepW'V hsepW'U g _

private lemma iterCupLocalLinearInt_surjective {S : Scheme.{0}} [IsLocallyNoetherian S]
    [IsIntegral S] (h2_ne : (2 : Γ(S, ⊤)) ≠ 0) (A : AbelianScheme S) {g : ℕ}
    [SmoothOfRelativeDimension g A.toOver.hom] {M : InvertibleSheaf A.toScheme} {d : ℕ}
    {s : Fin d → Γ(M.obj, ⊤)} (hF : FieldFiberDualityInput A g M s)
    (U : S.Opens) (hU : IsAffineOpen U) :
    Function.Surjective (iterCupLocalLinearInt h2_ne A hF U hU) := by
  let W := A.toOver.hom ⁻¹ᵁ U
  let _ : W.toScheme.Over (Spec (.of Γ(S, U))) := ⟨(A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom⟩
  have : CompactSpace W.toScheme := compactSpace_preimage_of_affine A hU
  have : IsSeparated (W.toScheme ↘ Spec (.of Γ(S, U))) := isSeparated_preimage_of_affine A hU
  let _ : Module Γ(S, U) (Cohomology (SheafOfModules.unit W.toScheme.ringCatSheaf) 1) :=
    cohomologyBaseModule Γ(S, U) W.toScheme _ 1
  let _ : Module Γ(S, U) (Cohomology (SheafOfModules.unit W.toScheme.ringCatSheaf) g) :=
    cohomologyBaseModule Γ(S, U) W.toScheme _ g
  let e1 := higherDirectImageSectionsLinearEquiv A 1 hU
  let eg := higherDirectImageSectionsLinearEquiv A g hU
  have hcup := (exposedIterCupExtOfTF_bijective_over_affine h2_ne A hF hU).2
  have hmap : Function.Surjective (exteriorPower.map g e1.toLinearMap) :=
    (e1.exteriorPower g).bijective.2
  exact eg.symm.surjective.comp (hcup.comp hmap)

/-- **Link 7a (Integral, char-2 safe):** over a locally Noetherian integral scheme `S` with
`(2 : Γ(S, ⊤)) ≠ 0`, the iterated cup product induces a global isomorphism
`det (R¹ π_* 𝒪_A) ≅ R^g π_* 𝒪_A`. -/
theorem nonempty_det_firstDirectImageUnit_iso_topDirectImageUnit_integral
    {S : Scheme.{0}} [IsLocallyNoetherian S] [IsIntegral S] (h2_ne : (2 : Γ(S, ⊤)) ≠ 0)
    (A : AbelianScheme S) {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    {M : InvertibleSheaf A.toScheme} {d : ℕ} {s : Fin d → Γ(M.obj, ⊤)}
    (hF : FieldFiberDualityInput A g M s) :
    Nonempty ((FiniteLocallyFreeSheaf.det (firstDirectImageUnit A g)).obj ≅
      (topDirectImageUnit A hF).obj) := by
  let E := (firstDirectImageUnit A g).obj
  let G := (topDirectImageUnit A hF).obj
  let ψ_alt := altMapOfAffineOpens (iterCupLocalAltInt h2_ne A hF) (iterCupLocalAltInt_compat h2_ne A hF)
  let ψ : (SheafOfModules.exteriorPower S.sheaf g).obj E ⟶ G :=
    TauCeti.SheafOfModules.exteriorPowerDesc ψ_alt fun f m ↦
      altMapOfAffineOpens_res (iterCupLocalAltInt h2_ne A hF) (iterCupLocalAltInt_compat h2_ne A hF) f m
  let eDet : (FiniteLocallyFreeSheaf.det (firstDirectImageUnit A g)).obj ≅
      (SheafOfModules.exteriorPower S.sheaf g).obj E :=
    det_obj_iso_exteriorPower (firstDirectImageUnit A g) (firstDirectImageUnit_rank A g)
  let φ : (FiniteLocallyFreeSheaf.det (firstDirectImageUnit A g)).obj ⟶ G := eDet.hom ≫ ψ
  have hψ_surj (U : S.Opens) (hU : IsAffineOpen U) : Function.Surjective (ψ.val.app (op U)) := by
    intro y
    obtain ⟨z, hz⟩ := iterCupLocalLinearInt_surjective h2_ne A hF U hU y
    have hmem : z ∈ Submodule.span Γ(S, U)
        (Set.range (exteriorPower.ιMulti Γ(S, U) g (M := Γ(E, U)))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    have hex : ∃ a : ((SheafOfModules.exteriorPower S.sheaf g).obj E).val.obj (op U),
        ψ.val.app (op U) a = iterCupLocalLinearInt h2_ne A hF U hU z := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨m, rfl⟩
        refine ⟨E.exteriorPowerMk (R := S.sheaf) (op U) m, ?_⟩
        exact (TauCeti.SheafOfModules.exteriorPowerDesc_mk ψ_alt _ (op U) m).trans
          (altMapOfAffineOpens_eq (iterCupLocalAltInt h2_ne A hF) (iterCupLocalAltInt_compat h2_ne A hF) U hU m)
      · exact ⟨0, (ψ.val.app (op U)).hom.map_zero.trans (LinearMap.map_zero _).symm⟩
      · rintro u v _ _ ⟨au, hau⟩ ⟨av, hav⟩
        exact ⟨au + av, by rw [(ψ.val.app (op U)).hom.map_add, LinearMap.map_add, hau, hav]; rfl⟩
      · rintro r u _ ⟨au, hau⟩
        exact ⟨r • au, by rw [_root_.map_smul (ψ.val.app (op U)).hom, LinearMap.map_smul, hau]; rfl⟩
    obtain ⟨a, ha_eq⟩ := hex
    exact ⟨a, ha_eq.trans hz⟩
  have hφ_iso : IsIso φ := by
    refine (SheafOfModules.isIso_iff_forall_bijective_stalkMap φ).mpr fun x ↦ ?_
    let D_flf : FiniteLocallyFreeSheaf S :=
      (InvertibleSheaf.toFiniteLocallyFree S).obj (FiniteLocallyFreeSheaf.det (firstDirectImageUnit A g))
    let T_flf : FiniteLocallyFreeSheaf S :=
      (InvertibleSheaf.toFiniteLocallyFree S).obj (topDirectImageUnit A hF)
    have : Module.Finite (S.presheaf.stalk x)
        (TopCat.Presheaf.stalk (C := AddCommGrpCat) (FiniteLocallyFreeSheaf.det (firstDirectImageUnit A g)).obj.val.presheaf x) :=
      inferInstanceAs (Module.Finite (S.presheaf.stalk x) (D_flf.obj.presheaf.stalk x))
    have : Module.Projective (S.presheaf.stalk x)
        (TopCat.Presheaf.stalk (C := AddCommGrpCat) (FiniteLocallyFreeSheaf.det (firstDirectImageUnit A g)).obj.val.presheaf x) :=
      inferInstanceAs (Module.Projective (S.presheaf.stalk x) (D_flf.obj.presheaf.stalk x))
    have : Module.Free (S.presheaf.stalk x)
        (TopCat.Presheaf.stalk (C := AddCommGrpCat) (FiniteLocallyFreeSheaf.det (firstDirectImageUnit A g)).obj.val.presheaf x) :=
      inferInstanceAs (Module.Free (S.presheaf.stalk x) (D_flf.obj.presheaf.stalk x))
    have : Module.Finite (S.presheaf.stalk x) (TopCat.Presheaf.stalk (C := AddCommGrpCat) G.val.presheaf x) :=
      inferInstanceAs (Module.Finite (S.presheaf.stalk x) (T_flf.obj.presheaf.stalk x))
    have : Module.Projective (S.presheaf.stalk x) (TopCat.Presheaf.stalk (C := AddCommGrpCat) G.val.presheaf x) :=
      inferInstanceAs (Module.Projective (S.presheaf.stalk x) (T_flf.obj.presheaf.stalk x))
    have : Module.Free (S.presheaf.stalk x) (TopCat.Presheaf.stalk (C := AddCommGrpCat) G.val.presheaf x) :=
      inferInstanceAs (Module.Free (S.presheaf.stalk x) (T_flf.obj.presheaf.stalk x))
    have hrk_eq : ∀ p : PrimeSpectrum (S.presheaf.stalk x),
        Module.rankAtStalk (R := S.presheaf.stalk x)
          (TopCat.Presheaf.stalk (C := AddCommGrpCat) (FiniteLocallyFreeSheaf.det (firstDirectImageUnit A g)).obj.val.presheaf x) p =
        Module.rankAtStalk (R := S.presheaf.stalk x) (TopCat.Presheaf.stalk (C := AddCommGrpCat) G.val.presheaf x) p := by
      intro p
      change Module.rankAtStalk (R := S.presheaf.stalk x) (D_flf.obj.presheaf.stalk x) p =
        Module.rankAtStalk (R := S.presheaf.stalk x) (T_flf.obj.presheaf.stalk x) p
      rw [Module.rankAtStalk_eq_finrank_of_free, Module.rankAtStalk_eq_finrank_of_free,
        FiniteLocallyFreeSheaf.finrank_stalk, FiniteLocallyFreeSheaf.finrank_stalk,
        InvertibleSheaf.rank_toFiniteLocallyFree_apply,
        InvertibleSheaf.rank_toFiniteLocallyFree_apply]
    have hsurj_stalk : Function.Surjective
        (PresheafOfModules.stalkMapCommRing (S := S.presheaf) x φ.val) := by
      intro t
      obtain ⟨W, hxW, s₀, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.val.presheaf t
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩ :=
        S.isBasis_affineOpens.exists_subset_of_mem_open hxW W.isOpen
      have hUW' : U ≤ W := hUW
      obtain ⟨b, hb⟩ := hψ_surj U hU (G.presheaf.map (homOfLE hUW').op s₀)
      let eStalk := PresheafOfModules.stalkLinearEquivCommRing (S := S.presheaf) x
        ((SheafOfModules.forget _).mapIso eDet)
      let a := eStalk.symm (germ ((SheafOfModules.exteriorPower S.sheaf g).obj E).val.presheaf U x hxU b)
      have hcomp := LinearMap.congr_fun
        (PresheafOfModules.stalkMapCommRing_comp (S := S.presheaf) x eDet.hom.val ψ.val) a
      refine ⟨a, ?_⟩
      change PresheafOfModules.stalkMapCommRing (S := S.presheaf) x (eDet.hom.val ≫ ψ.val) a = _
      rw [hcomp]; erw [LinearMap.comp_apply]
      have ha1 : PresheafOfModules.stalkMapCommRing (S := S.presheaf) x eDet.hom.val a =
          germ ((SheafOfModules.exteriorPower S.sheaf g).obj E).val.presheaf U x hxU b :=
        (PresheafOfModules.stalkLinearEquivCommRing_apply x ((SheafOfModules.forget _).mapIso eDet) a).symm.trans
          (eStalk.apply_symm_apply _)
      rw [ha1]
      erw [PresheafOfModules.stalkMapCommRing_germ (S := S.presheaf) x ψ.val U hxU b]
      change germ G.val.presheaf U x hxU (ψ.val.app (op U) b) = germ G.val.presheaf W x hxW s₀
      rw [hb]
      exact TopCat.Presheaf.germ_res_apply G.val.presheaf (homOfLE hUW') x hxU s₀
    have hbi := bijective_of_surjective_same_rank
      (PresheafOfModules.stalkMapCommRing (S := S.presheaf) x φ.val) hsurj_stalk hrk_eq
    erw [← PresheafOfModules.coe_stalkMapCommRing]; exact hbi
  exact ⟨@asIso _ _ _ _ φ hφ_iso⟩

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
