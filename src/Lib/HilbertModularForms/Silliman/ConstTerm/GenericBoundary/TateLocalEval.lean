module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.FormalPuncturedBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.TateSheafGenerators
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspHartogs
public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.LocalTrivTensor
public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.TrivPowArith
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.HodgePull
import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.CocycleNaturality

/-!
# Local Trivialization Formula for Formal Tate `q`-Expansion (`TateLocalEval`)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory MonoidalCategory
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.HasseOdd
open Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary

section MonoidalTrivPow

private lemma pullbackTensorPowModIso_comp_pullbackPowUnitIso {Z U' Y : Scheme.{0}}
    (ι : Z ⟶ U') (jπ : U' ⟶ Y) (ℒ : InvertibleSheaf Y) (ℳ : InvertibleSheaf U')
    (eℒ : (InvertibleSheaf.pullback jπ).obj ℒ ≅ ℳ)
    (triv_ℳ : (InvertibleSheaf.pullback ι).obj ℳ ≅ InvertibleSheaf.trivial Z) (q : ℕ) :
    let e_tate : (InvertibleSheaf.pullback (ι ≫ jπ)).obj ℒ ≅ InvertibleSheaf.trivial Z :=
      (InvertibleSheaf.pullbackComp ι jπ).symm.app ℒ ≪≫
        (InvertibleSheaf.pullback ι).mapIso eℒ ≪≫ triv_ℳ
    (pullback ι).map ((pullbackTensorPowModIso jπ ℒ q).hom ≫
          (TauCeti.tensorPowMapIso eℒ q).hom.hom) ≫
        (pullbackPowUnitIso ι triv_ℳ q).hom =
      (pullbackComp ι jπ).hom.app (TauCeti.tensorPow ℒ q).obj ≫
        (pullbackPowUnitIso (ι ≫ jπ) e_tate q).hom := by
  intro e_tate
  induction q with
  | zero =>
    rw [pullbackPowUnitIso_zero_hom, pullbackPowUnitIso_zero_hom]
    have h1 : (pullback ι).map
        (eqToHom ((InvertibleSheaf.tensorPow_obj ℳ 0).trans (TauCeti.tensorPow_zero ℳ.obj))) = 𝟙 _ :=
      (pullback ι).map_id _
    have h2 : (pullback (ι ≫ jπ)).map
        (eqToHom ((InvertibleSheaf.tensorPow_obj ℒ 0).trans (TauCeti.tensorPow_zero ℒ.obj))) = 𝟙 _ :=
      (pullback (ι ≫ jπ)).map_id _
    rw [h1, Category.id_comp, h2, Category.id_comp,
      TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_zero]
    change (pullback ι).map ((pullbackObjUnitIso jπ).hom ≫ 𝟙 _) ≫ (pullbackObjUnitIso ι).hom =
      (pullbackComp ι jπ).hom.app (𝟙_ Y.Modules) ≫ (pullbackObjUnitIso (ι ≫ jπ)).hom
    rw [Category.comp_id, ← pullbackObjUnitIso_comp ι jπ, Iso.hom_inv_id_app_assoc]
  | succ q ih =>
    rw [pullbackPowUnitIso_succ_hom ι triv_ℳ q, pullbackPowUnitIso_succ_hom (ι ≫ jπ) e_tate q,
      eqToHom_refl, (pullback ι).map_id, Category.id_comp,
      eqToHom_refl, (pullback (ι ≫ jπ)).map_id, Category.id_comp]
    have hmod : (pullbackTensorPowModIso jπ ℒ (q + 1)).hom ≫
          (TauCeti.tensorPowMapIso eℒ (q + 1)).hom.hom =
        Functor.OplaxMonoidal.δ (pullback jπ) ℒ.obj (TauCeti.tensorPow ℒ q).obj ≫
          ((eqToHom (InvertibleSheaf.pullback_obj_obj jπ ℒ).symm ≫ eℒ.hom.hom) ⊗ₘ
            ((pullbackTensorPowModIso jπ ℒ q).hom ≫ (TauCeti.tensorPowMapIso eℒ q).hom.hom)) := by
      simp only [pullbackTensorPowModIso, Iso.trans_hom, asIso_hom,
        TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_succ, Category.assoc]
      change _ ≫ ((𝟙 _ ⊗ₘ _) ≫ (eℒ.hom.hom ⊗ₘ _)) = _
      rw [tensorHom_comp_tensorHom, Category.id_comp]; rfl
    rw [hmod, Functor.map_comp, Category.assoc]
    have hnat := (Functor.OplaxMonoidal.δ_natural (pullback ι)
      (eqToHom (InvertibleSheaf.pullback_obj_obj jπ ℒ).symm ≫ eℒ.hom.hom)
      ((pullbackTensorPowModIso jπ ℒ q).hom ≫ (TauCeti.tensorPowMapIso eℒ q).hom.hom)).symm
    rw [reassoc_of% hnat, tensorHom_comp_tensorHom_assoc, ih]
    rw [pullback_comp_δ ι jπ ℒ.obj (TauCeti.tensorPow ℒ q).obj]
    have hα : (pullback ι).map (eqToHom (InvertibleSheaf.pullback_obj_obj jπ ℒ).symm ≫ eℒ.hom.hom) ≫
          eqToHom (InvertibleSheaf.pullback_obj_obj ι ℳ).symm ≫
          ((SheafOfModules.isInvertible Z).ι.mapIso
            (triv_ℳ ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z)).hom =
        (pullbackComp ι jπ).hom.app ℒ.obj ≫
          eqToHom (InvertibleSheaf.pullback_obj_obj (ι ≫ jπ) ℒ).symm ≫
          ((SheafOfModules.isInvertible Z).ι.mapIso
            (e_tate ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z)).hom := by
      dsimp only [e_tate, Iso.trans_hom, Functor.mapIso_hom, ObjectProperty.ι_map,
        ObjectProperty.FullSubcategory.comp_hom]
      have hpc : (pullbackComp ι jπ).hom.app ℒ.obj ≫
          eqToHom (InvertibleSheaf.pullback_obj_obj (ι ≫ jπ) ℒ).symm ≫
          ((InvertibleSheaf.pullbackComp ι jπ).symm.app ℒ).hom.hom =
          (pullback ι).map (eqToHom (InvertibleSheaf.pullback_obj_obj jπ ℒ).symm) ≫
            eqToHom (InvertibleSheaf.pullback_obj_obj ι ((InvertibleSheaf.pullback jπ).obj ℒ)).symm := by
        rw [Iso.app_hom, Iso.symm_hom, InvertibleSheaf.pullbackComp_inv_app_hom ι jπ ℒ]
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.hom_inv_id_app_assoc,
          eqToHom_map, eqToHom_trans]
      have hmap : eqToHom (InvertibleSheaf.pullback_obj_obj ι ((InvertibleSheaf.pullback jπ).obj ℒ)).symm ≫
          ((InvertibleSheaf.pullback ι).map eℒ.hom).hom =
          (pullback ι).map eℒ.hom.hom ≫ eqToHom (InvertibleSheaf.pullback_obj_obj ι ℳ).symm := by
        rw [InvertibleSheaf.pullback_map]
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      simp only [Category.assoc] at hpc ⊢
      rw [reassoc_of% hpc, Functor.map_comp, Category.assoc, reassoc_of% hmap]
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, hα]
    exact (Iso.hom_inv_id_app_assoc (pullbackComp ι jπ)
      (ℒ.obj ⊗ (TauCeti.tensorPow ℒ q).obj) _).symm

/-- Evaluates `D.trivSections` on `liftSectionToHodgePowO H hπ_over eℒ q r s` via
`localTrivSection` on any trivializing open `V'` containing the image of `D.ι ≫ hodgeOpenProj H`. -/
theorem trivSections_liftSectionToHodgePowO_eq_local
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
    (hπ_over : projection L.σY' Q.hσ ≫ Q.sBase = L.sY')
    (eℒ : (InvertibleSheaf.pullback (hodgeOpenProj H)).obj Q.ℒ_even ≅
      TauCeti.tensorPow H.ω (2 * H.m))
    {T : Type} [CommRing T] {I : Ideal T} (D : FormalTateHodgeTriv H.ω T I)
    (V' : (quotient L.σY').Opens)
    (hV' : Set.range (D.ι ≫ hodgeOpenProj H).base ⊆ (V' : Set (quotient L.σY')))
    (eV' : (InvertibleSheaf.pullback V'.ι).obj Q.ℒ_even ≅ InvertibleSheaf.trivial V'.toScheme)
    (q : ℕ) (r : Fin H.m) (s : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r, ⊤)) :
    let jπ := hodgeOpenProj H
    let gV' : (formalPuncturedSpec T I).toScheme ⟶ V'.toScheme :=
      IsOpenImmersion.lift V'.ι (D.ι ≫ jπ) (by rwa [Scheme.Opens.range_ι])
    let e_V' := pullbackTrivAlong gV' V'.ι (D.ι ≫ jπ) (IsOpenImmersion.lift_fac _ _ _) eV'
    let e_tate : (InvertibleSheaf.pullback (D.ι ≫ jπ)).obj Q.ℒ_even ≅ InvertibleSheaf.trivial _ :=
      (InvertibleSheaf.pullbackComp D.ι jπ).symm.app Q.ℒ_even ≪≫
        (InvertibleSheaf.pullback D.ι).mapIso eℒ ≪≫ D.trivPow (2 * H.m)
    have hpreU : (⊤ : (formalPuncturedSpec T I).toScheme.Opens) ≤
        D.ι ⁻¹ᵁ (H.U'.ι ⁻¹ᵁ (projection L.σY' Q.hσ ⁻¹ᵁ V')) := fun z _ ↦ hV' ⟨z, rfl⟩
    D.trivSections (2 * (H.m * q + r.1) + 1) ⊤ le_top
        (liftSectionToHodgePowO H hπ_over eℒ q r s) =
      ((trivAutUnit (e_V'.symm ≪≫ e_tate) : Γ((formalPuncturedSpec T I).toScheme, ⊤)) ^ q) *
        (show Γ((formalPuncturedSpec T I).toScheme, ⊤) from
          (pullbackPowUnitIso D.ι D.triv (2 * r.1 + 1)).hom.app ⊤
            (D.ι.pullbackSectionsLE (TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj
              (H.U'.ι ⁻¹ᵁ (projection L.σY' Q.hσ ⁻¹ᵁ V')) ⊤ hpreU
              (pullHodgeSection H r V' (localTrivSection V' Q.ℒ_even (H.ℰ_O r) eV' q s)))) := by
  intro jπ gV' e_V' e_tate hpreU
  let k := 2 * (H.m * q + r.1) + 1
  have hk : 2 * H.m * q + (2 * r.1 + 1) = k := by dsimp [k]; ring
  have hmor : (pullback D.ι).map (liftToHodgePowMor H eℒ q r) ≫
        (pullbackPowUnitIso D.ι D.triv k).hom =
      (pullbackComp D.ι jπ).hom.app _ ≫
        trivTensorMor (D.ι ≫ jπ) Q.ℒ_even (H.ℰ_O r) e_tate q ≫
        (pullbackComp D.ι jπ).inv.app (H.ℰ_O r) ≫
        (pullback D.ι).map (counitℰ_O H r) ≫
        (pullbackPowUnitIso D.ι D.triv (2 * r.1 + 1)).hom := by
    dsimp only [liftToHodgePowMor]
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      Category.assoc, pullbackPowUnitIso_eqToHom D.ι D.triv hk,
      pullbackPowUnitIso_tensorPowAddIso_inv D.ι D.triv (2 * H.m * q) (2 * r.1 + 1),
      ← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom_assoc]
    have hleft : (pullback D.ι).map
          ((pullbackTensorPowModIso jπ Q.ℒ_even q).hom ≫
            (TauCeti.tensorPowMapIso eℒ q).hom.hom ≫
            (Rationality.HodgeFrame.tensorPowMulIso H.ω (2 * H.m) q).inv.hom) ≫
          (pullbackPowUnitIso D.ι D.triv (2 * H.m * q)).hom =
        (pullbackComp D.ι jπ).hom.app (TauCeti.tensorPow Q.ℒ_even q).obj ≫
          (pullbackPowUnitIso (D.ι ≫ jπ) e_tate q).hom := by
      rw [← Category.assoc ((pullbackTensorPowModIso jπ Q.ℒ_even q).hom), Functor.map_comp,
        Category.assoc,
        pullbackPowUnitIso_tensorPowMulIso_inv D.ι D.triv (2 * H.m) (D.trivPow (2 * H.m))
          (by simpa [InvertibleSheaf.trivialIsoTensorUnit_hom_hom] using
            formalTateTrivPow_eq_pullbackPowUnitIso D (2 * H.m)) q]
      exact pullbackTensorPowModIso_comp_pullbackPowUnitIso D.ι jπ Q.ℒ_even
        (TauCeti.tensorPow H.ω (2 * H.m)) eℒ (D.trivPow (2 * H.m)) q
    rw [hleft]
    dsimp only [trivTensorMor]
    rw [pullback_comp_δ D.ι jπ (TauCeti.tensorPow Q.ℒ_even q).obj (H.ℰ_O r)]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, tensorHom_comp_tensorHom_assoc,
      Category.comp_id]
    congr 2
    let fR := (pullbackComp D.ι jπ).inv.app (H.ℰ_O r) ≫
      (pullback D.ι).map (counitℰ_O H r) ≫ (pullbackPowUnitIso D.ι D.triv (2 * r.1 + 1)).hom
    have hnat := leftUnitor_naturality fR
    rw [← id_tensorHom] at hnat
    change _ = _ ≫ (λ_ _).hom ≫ fR
    rw [← hnat, tensorHom_comp_tensorHom_assoc, Category.comp_id, Iso.hom_inv_id_app_assoc]
  have htriv_eq : D.trivSections k ⊤ le_top (liftSectionToHodgePowO H hπ_over eℒ q r s) =
      ((pullback D.ι).map (liftToHodgePowMor H eℒ q r) ≫
        (pullbackPowUnitIso D.ι D.triv k).hom).app ⊤
          (D.ι.pullbackSectionsLE _ ⊤ ⊤ le_top (jπ.pullbackSectionsLE _ ⊤ ⊤ le_top s)) := by
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      D.ι.pullbackSectionsLE_naturality _ ⊤ ⊤ le_top (liftToHodgePowMor H eℒ q r),
      jπ.pullbackSectionsLE_top _ s, ← formalTateTrivPow_eq_pullbackPowUnitIso D k]
    rfl
  let t := localTrivSection V' Q.ℒ_even (H.ℰ_O r) eV' q s
  have hpre_j : H.U'.ι ⁻¹ᵁ (projection L.σY' Q.hσ ⁻¹ᵁ V') ≤ jπ ⁻¹ᵁ V' :=
    (Scheme.Hom.comp_preimage H.U'.ι (projection L.σY' Q.hσ) V').ge
  have hcounit : (counitℰ_O H r).app (H.U'.ι ⁻¹ᵁ (projection L.σY' Q.hσ ⁻¹ᵁ V'))
      (jπ.pullbackSectionsLE (H.ℰ_O r) V' _ hpre_j t) = pullHodgeSection H r V' t := by
    have h := adj_symm_app_pullbackSectionsLE jπ
      (H.ℰ_O_incl r ≫ (hodgePushforwardCompIso H (2 * r.1 + 1)).hom) V' _ hpre_j t
    exact h
  rw [htriv_eq, hmor]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [jπ.pullbackSectionsLE_comp_hom _ ⊤ D.ι ⊤ le_top le_top s,
    trivTensorMor_change_triv_app_top (D.ι ≫ jπ) Q.ℒ_even (H.ℰ_O r) e_V' e_tate q,
    (D.ι ≫ jπ).pullbackSectionsLE_top _ s,
    Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul,
    trivTensorMor_pullbackSections_eq_local V' gV' (D.ι ≫ jπ) (IsOpenImmersion.lift_fac _ _ _)
      Q.ℒ_even (H.ℰ_O r) eV' q s,
    jπ.pullbackSectionsLE_comp (H.ℰ_O r) V' D.ι _ hpre_j hpreU t,
    D.ι.pullbackSectionsLE_naturality _ _ ⊤ hpreU (counitℰ_O H r),
    hcounit]
  rfl

/-- `formalPuncturedTopEquiv` agrees with `(puncturedCuspToSpecSections T I).trans
(formalPuncturedCusp_sectionsEquiv hg hL_ne O')` since both invert `puncturedCuspGlobalRingHom`. -/
theorem formalPuncturedTopEquiv_eq_hartogs
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {L_q : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hg : 2 ≤ Module.finrank ℚ F)
    {hL : L_q ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} [U_grp.FiniteIndex]
    {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L_q, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_q}
    (hL_ne : L_q ≠ ⊥) (O' : Type) [CommRing O'] [IsDomain O'] [IsNoetherianRing O']
    [IsIntegrallyClosed (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')]
    (hcodim : ∀ x ∉ formalPuncturedSpec (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')
        (FormalRingQ0Lat.augIdeal O'), 2 ≤ Order.coheight x)
    (x : Γ((formalPuncturedCusp (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')
      (FormalRingQ0Lat.augIdeal O')).toScheme, ⊤)) :
    letI : IsDomain (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O') := isDomain_formalRingQ0Lat
    letI : IsNoetherianRing (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O') :=
      isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O'
    formalPuncturedTopEquiv (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')
        (FormalRingQ0Lat.augIdeal O') hcodim x =
      ((puncturedCuspToSpecSections (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')
          (FormalRingQ0Lat.augIdeal O')).trans
        (formalPuncturedCusp_sectionsEquiv hg hL_ne O')) x := by
  let _ : IsDomain (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O') := isDomain_formalRingQ0Lat
  let _ : IsNoetherianRing (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O') :=
    isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O'
  let T := FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O'
  let I := FormalRingQ0Lat.augIdeal (L := L_q) (M_hi := M_hi) (hL_hi := hL)
    (U := U_grp) (hU := hU) (hUL := hUL) O'
  let e2 := (puncturedCuspToSpecSections T I).trans (formalPuncturedCusp_sectionsEquiv hg hL_ne O')
  have hx : x = puncturedCuspGlobalRingHom T I (e2 x) :=
    e2.injective (hartogs_comp_puncturedCuspGlobalRingHom T I
      (two_le_coheight_formalRingQ0Lat_augIdeal hg hL_ne) (e2 x)).symm
  conv_lhs => rw [hx]
  exact formalPuncturedTopEquiv_pullback_const T I hcodim (e2 x)

end MonoidalTrivPow

end Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary
