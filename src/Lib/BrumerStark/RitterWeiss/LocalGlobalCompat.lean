module

public import Lib.BrumerStark.RitterWeiss.LocalModules
public import Lib.BrumerStark.RitterWeiss.SplittingFunctoriality
public import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
import Lib.BrumerStark.RitterWeiss.LocalGlobalFinite
import Lib.BrumerStark.RitterWeiss.LocalGlobalInfinite
import Lib.BrumerStark.RitterWeiss.LocalGlobalLayer
import TauCeti.RepresentationTheory.Homological.TateCohomology.SplittingModule

/-!
# Global Fundamental Class, Splitting Module `𝔒`, and Local–Global `H²` Compatibility

For a finite Galois extension `H / F` of number fields with Galois group `G = Gal(H/F)`:

* `globalFundamentalClass`: `u_{H/F} ∈ H²(G, C_H)` from `globalClassFormation`.
* `globalSplittingModule`: `𝔒 := Rep.splittingModule (ideleClassRep F H) (globalFundamentalClass F H)`,
  with cohomological triviality (`isZero_tateCohomology_res_globalSplittingModule`).
* `localUnitsToIdeleClass` and `infiniteLocalUnitsToIdeleClass`: `D_w`-equivariant inclusions
  `H_wˣ ⟶ Res_{D_w}(C_H)` at finite and infinite places.
* `localFundamentalClass_map_eq_res_global` and `infiniteLocalFundamentalClass_map_eq_res_global`:
  local-to-global `H²` compatibility `u_{H_w/F_v} ↦ res_{G → D_w}(u_{H/F})`, proved via
  `globalInv_injective` and `ideleSumLocalInv`.
* `exists_localToGlobalSplittingMap` and `exists_infiniteLocalToGlobalSplittingMap`: induced
  `D_w`-equivariant morphisms `V_w ⟶ Res_{D_w}(𝔒)` commuting with `H_wˣ → C_H` and `ΔD_w → ΔG`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra AdicCompletionExtension AdeleGaloisAction Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.RitterWeiss

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

/-- The Galois group `G = Gal(H/F)`. -/
abbrev GalG := H ≃ₐ[F] H

/-- The augmentation ideal `ΔG = I_G` as a `Rep ℤ Gal(H/F)`. -/
abbrev augIdeal : Rep ℤ (GalG F H) :=
  Rep.augmentationIdeal ℤ (GalG F H)

/-- The global fundamental class `u_{H/F} ∈ H²(Gal(H/F), C_H)`. -/
def globalFundamentalClass : groupCohomology (ideleClassRep F H) 2 :=
  let ι : H →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let L := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)
  globalLayerCohomologyEquiv ι 2 ((globalClassFormation F).fundamentalClass L)

/-- The global Ritter–Weiss splitting module `𝔒 := Rep.splittingModule C_H u_{H/F}` sitting in
`0 → C_H → 𝔒 → ΔG → 0` (DK Appendix A, eq. (135)). -/
abbrev globalSplittingModule : Rep ℤ (GalG F H) :=
  Rep.splittingModule (ideleClassRep F H) (globalFundamentalClass F H)

/-- The global splitting module `𝔒` is cohomologically trivial on every subgroup of `Gal(H/F)`. -/
theorem isZero_tateCohomology_res_globalSplittingModule
    (S : Subgroup (GalG F H)) [Fintype S] (n : ℤ) :
    IsZero (tateCohomology (Rep.res S.subtype (globalSplittingModule F H)) n) := by
  let ι : H →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let L := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)
  refine TauCeti.TateCohomology.isZero_res_splittingModule (ideleClassRep F H) (globalFundamentalClass F H)
    (fun p _ T _ ↦ by
      have := (globalClassFormation F).h1_subgroupLayer L (T.comap (layerGalEquiv ι).toMonoidHom)
      exact (ModuleCat.isZero_of_subsingleton _).of_iso (globalLayerSubgroupIso F H T 1).symm)
    (fun p _ T _ x ↦ by
      let S' := T.comap (layerGalEquiv ι).toMonoidHom
      obtain ⟨m, hm⟩ := (globalClassFormation F).fundamentalClass_restrict_generates L S'
        ((globalLayerSubgroupIso F H T 2).inv x)
      refine ⟨m, ?_⟩; have h := congrArg (globalLayerSubgroupIso F H T 2).hom hm
      rw [Iso.inv_hom_id_apply, ← Int.cast_smul_eq_zsmul ℤ m, Int.cast_id] at h
      have h' := h.trans ((globalLayerSubgroupIso F H T 2).hom.hom.map_smul m
        ((L.subgroupRestriction S').cohomologyRes (globalFormation F) 2
          ((globalClassFormation F).fundamentalClass L)))
      rw [globalLayerSubgroupIso_hom_res] at h'; exact h'.symm)
    (fun p _ T _ ↦ Finite.of_equiv (ZMod (Nat.card T))
      (Int.quotientSpanNatEquivZMod (Nat.card T)).toEquiv.symm)
    (fun p _ T _ ↦ by
      let S' := T.comap (layerGalEquiv ι).toMonoidHom
      rw [← Nat.card_congr (globalLayerSubgroupIso F H T 2).toLinearEquiv.toEquiv,
        (globalClassFormation F).card_H2_subgroupLayer L S']
      refine (Nat.card_congr (subgroupComapEquiv (layerGalEquiv (K := F) (L := H) ι) T).toEquiv).trans ?_
      rw [Nat.card_congr (Int.quotientSpanNatEquivZMod (Nat.card T)).toEquiv, Nat.card_zmod]) S n

/-- Transport `I_{G_loc} ⟶ I_G` along a group isomorphism `f : D ≃* G_loc` and inclusion
`i : D →* G`, yielding a morphism `Res_f(I_{G_loc}) ⟶ Res_i(I_G)`. -/
def resAugIdealMapOfBijective {D G_loc G : Type} [Group D] [Group G_loc] [Group G]
    (f : D →* G_loc) (hf : Function.Bijective f) (i : D →* G) :
    Rep.res f (Rep.augmentationIdeal ℤ G_loc) ⟶ Rep.res i (Rep.augmentationIdeal ℤ G) :=
  let e := MulEquiv.ofBijective f hf
  let m := augIdealMap (k := ℤ) (i.comp e.symm.toMonoidHom)
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _ m.hom.toLinearMap
    fun d x ↦ by
      have h := Rep.hom_comm_apply m (f d) x
      have he : e.symm (f d) = d := e.symm_apply_apply d
      simpa only [Rep.res_obj_ρ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        Representation.IntertwiningMap.coe_toLinearMap, he] using h

private theorem exists_resSplittingModuleMapOfBijective
    {D G_loc G : Type} [Group D] [Group G_loc] [Group G]
    (f : D →* G_loc) (hf : Function.Bijective f) (i : D →* G)
    {A : Rep ℤ G_loc} {B : Rep ℤ G} (φ : Rep.res f A ⟶ Rep.res i B)
    (uA : groupCohomology A 2) (uB : groupCohomology B 2)
    (hu : groupCohomology.map (MonoidHom.id D) φ 2 (groupCohomology.map f (𝟙 _) 2 uA) =
      groupCohomology.map i (𝟙 _) 2 uB) :
    ∃ ψ : Rep.res f (Rep.splittingModule A uA) ⟶ Rep.res i (Rep.splittingModule B uB),
      (Rep.resFunctor f).map (Rep.splittingModuleIncl A uA) ≫ ψ =
        φ ≫ (Rep.resFunctor i).map (Rep.splittingModuleIncl B uB) ∧
      ψ ≫ (Rep.resFunctor i).map (Rep.splittingModuleProj B uB) =
        (Rep.resFunctor f).map (Rep.splittingModuleProj A uA) ≫
          resAugIdealMapOfBijective f hf i := by
  let e := MulEquiv.ofBijective f hf; let g := i.comp e.symm.toMonoidHom
  have hgf : ∀ d, g (f d) = i d := fun d ↦ congrArg i (e.symm_apply_apply d)
  let φ' : A ⟶ Rep.res g B := Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    φ.hom.toLinearMap fun γ x ↦ by simpa [e, g] using Rep.hom_comm_apply φ (e.symm γ) x
  let idf : Rep.res f (Rep.res g B) ⟶ Rep.res i B :=
    Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _ LinearMap.id fun d _ ↦ by simp [hgf d]
  let ides : Rep.res e.symm.toMonoidHom (Rep.res i B) ⟶ Rep.res g B :=
    Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _ LinearMap.id fun _ _ ↦ rfl
  have hcompat : groupCohomology.map (MonoidHom.id G_loc) φ' 2 uA =
      groupCohomology.map g (𝟙 (Rep.res g B)) 2 uB := by
    have h1 : groupCohomology.map f idf 2 (groupCohomology.map (MonoidHom.id G_loc) φ' 2 uA) =
        groupCohomology.map f idf 2 (groupCohomology.map g (𝟙 (Rep.res g B)) 2 uB) := by
      rw [← ModuleCat.comp_apply, ← groupCohomology.map_comp, ← ModuleCat.comp_apply,
        ← groupCohomology.map_comp]
      calc _ = groupCohomology.map (MonoidHom.id D) φ 2 (groupCohomology.map f (𝟙 _) 2 uA) := by
            rw [← ModuleCat.comp_apply, ← groupCohomology.map_comp]
            exact ConcreteCategory.congr_hom (groupCohomology.map_congr (by ext; rfl) rfl 2) uA
        _ = groupCohomology.map i (𝟙 _) 2 uB := hu
        _ = _ := ConcreteCategory.congr_hom (groupCohomology.map_congr
            (MonoidHom.ext fun d ↦ (hgf d).symm) (by ext; rfl) 2) uB
    have h2 := congrArg (groupCohomology.map e.symm.toMonoidHom ides 2) h1
    simp only [← ModuleCat.comp_apply, ← groupCohomology.map_comp] at h2
    have hL : groupCohomology.map (MonoidHom.id G_loc) φ' 2 =
        groupCohomology.map (((MonoidHom.id G_loc).comp f).comp e.symm.toMonoidHom)
          (Rep.resMap e.symm.toMonoidHom (Rep.resMap f φ' ≫ idf) ≫ ides) 2 :=
      groupCohomology.map_congr (MonoidHom.ext fun γ ↦ (e.apply_symm_apply γ).symm) (by ext x; rfl) 2
    have hR : groupCohomology.map g (𝟙 (Rep.res g B)) 2 =
        groupCohomology.map ((g.comp f).comp e.symm.toMonoidHom)
          (Rep.resMap e.symm.toMonoidHom (Rep.resMap f (𝟙 (Rep.res g B)) ≫ idf) ≫ ides) 2 :=
      groupCohomology.map_congr (MonoidHom.ext fun γ ↦ by simp [MonoidHom.comp_apply, hgf]; rfl)
        (by ext x; rfl) 2
    rw [ConcreteCategory.congr_hom hL uA, ConcreteCategory.congr_hom hR uB]; exact h2
  obtain ⟨ψ₀, hinc, hproj⟩ := exists_splittingModuleMap g φ' uA uB hcompat
  exact ⟨Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _ ψ₀.hom.toLinearMap
    fun d x ↦ by simpa [e, hgf d] using Rep.hom_comm_apply ψ₀ (f d) x,
    by ext x; exact ConcreteCategory.congr_hom hinc x,
    by ext x; exact ConcreteCategory.congr_hom hproj x⟩

section FinitePlace

variable {F H}

/-- Equivariance of `IdeleGroup.ofAdicCompletion` under the decomposition group `D_w`. -/
theorem ofAdicCompletion_smul (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [w.asIdeal.LiesOver v.asIdeal]
    (d : MulAction.stabilizer (GalG F H) w.asIdeal) (x : (w.adicCompletion H)ˣ) :
    (d : GalG F H) • IdeleGroup.ofAdicCompletion (𝓞 H) H w x =
      IdeleGroup.ofAdicCompletion (𝓞 H) H w (decompositionHom v w d • x) :=
  let _ := ‹IsGalois F H›
  ofAdicCompletion_smul_aux v w d x

/-- The `D_w`-equivariant inclusion `H_wˣ ⟶ Res_{D_w}(I_H)` at a finite place `w ∣ v`. -/
def localUnitsToIdeles (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [w.asIdeal.LiesOver v.asIdeal] :
    Rep.res (decompositionHom v w) (localUnitsRep (F := F) (H := H) v w) ⟶
      Rep.res (MulAction.stabilizer (GalG F H) w.asIdeal).subtype (idelesRep F H) :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (IdeleGroup.ofAdicCompletion (𝓞 H) H w).toAdditive.toIntLinearMap
    fun d x ↦ congrArg Additive.ofMul (ofAdicCompletion_smul v w d x.toMul).symm

/-- The `D_w`-equivariant map `H_wˣ ⟶ Res_{D_w}(C_H)` at a finite place `w ∣ v`. -/
def localUnitsToIdeleClass (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [w.asIdeal.LiesOver v.asIdeal] :
    Rep.res (decompositionHom v w) (localUnitsRep (F := F) (H := H) v w) ⟶
      Rep.res (MulAction.stabilizer (GalG F H) w.asIdeal).subtype (ideleClassRep F H) :=
  localUnitsToIdeles v w ≫
    (Rep.resFunctor (MulAction.stabilizer (GalG F H) w.asIdeal).subtype).map
      (idelesToIdeleClass F H)

/-- **Local-to-global `H²` compatibility at a finite place**: pushing `u_{H_w/F_v}` along
`H_wˣ → C_H` produces `res_{G → D_w}(u_{H/F})` in `H²(D_w, C_H)`. -/
theorem localFundamentalClass_map_eq_res_global
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [w.asIdeal.LiesOver v.asIdeal] :
    groupCohomology.map (MonoidHom.id _) (localUnitsToIdeleClass (F := F) (H := H) v w) 2
      (groupCohomology.map (decompositionHom v w) (𝟙 _) 2
        (localFundamentalClass (F := F) (H := H) v w)) =
      groupCohomology.map (MulAction.stabilizer (GalG F H) w.asIdeal).subtype
        (𝟙 (Rep.res (MulAction.stabilizer (GalG F H) w.asIdeal).subtype (ideleClassRep F H))) 2
        (globalFundamentalClass F H) :=
  localFundamentalClass_map_eq_res_global_aux v w

/-- Induced `D_w`-equivariant local-to-global splitting map `V_w ⟶ Res_{D_w}(𝔒)` at a finite
place `w ∣ v`. -/
theorem exists_localToGlobalSplittingMap
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [w.asIdeal.LiesOver v.asIdeal] :
    ∃ ψ : Rep.res (decompositionHom v w) (localSplittingModule (F := F) (H := H) v w) ⟶
        Rep.res (MulAction.stabilizer (GalG F H) w.asIdeal).subtype (globalSplittingModule F H),
      (Rep.resFunctor (decompositionHom v w)).map (Rep.splittingModuleIncl _ _) ≫ ψ =
        localUnitsToIdeleClass (F := F) (H := H) v w ≫
          (Rep.resFunctor (MulAction.stabilizer (GalG F H) w.asIdeal).subtype).map
            (Rep.splittingModuleIncl _ _) ∧
      ψ ≫ (Rep.resFunctor (MulAction.stabilizer (GalG F H) w.asIdeal).subtype).map
          (Rep.splittingModuleProj _ _) =
        (Rep.resFunctor (decompositionHom v w)).map (Rep.splittingModuleProj _ _) ≫
          resAugIdealMapOfBijective (decompositionHom v w)
            ⟨decompositionHom_injective v w, decompositionHom_surjective v w⟩
            (MulAction.stabilizer (GalG F H) w.asIdeal).subtype :=
  exists_resSplittingModuleMapOfBijective (decompositionHom v w)
    ⟨decompositionHom_injective v w, decompositionHom_surjective v w⟩
    (MulAction.stabilizer (GalG F H) w.asIdeal).subtype
    (localUnitsToIdeleClass v w) (localFundamentalClass v w) (globalFundamentalClass F H)
    (localFundamentalClass_map_eq_res_global v w)

end FinitePlace

section InfinitePlace

variable {F H}

/-- Equivariance of `IdeleGroup.ofCompletion` under the archimedean decomposition group `D_w`. -/
theorem ofCompletion_smul (v : InfinitePlace F) (w : InfinitePlace H) [w.LiesOver v]
    (d : MulAction.stabilizer (GalG F H) w) (x : w.Completionˣ) :
    (d : GalG F H) • IdeleGroup.ofCompletion (𝓞 H) H w x =
      IdeleGroup.ofCompletion (𝓞 H) H w (InfinitePlace.decompositionHom v w d • x) :=
  let _ := ‹NumberField F›; let _ := ‹IsGalois F H›
  ofCompletion_smul_aux v w d x

/-- The `D_w`-equivariant inclusion `H_wˣ ⟶ Res_{D_w}(I_H)` at an infinite place `w ∣ v`. -/
def infiniteLocalUnitsToIdeles (v : InfinitePlace F) (w : InfinitePlace H) [w.LiesOver v] :
    Rep.res (InfinitePlace.decompositionHom v w) (infiniteLocalUnitsRep (F := F) (H := H) v w) ⟶
      Rep.res (MulAction.stabilizer (GalG F H) w).subtype (idelesRep F H) :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (IdeleGroup.ofCompletion (𝓞 H) H w).toAdditive.toIntLinearMap
    fun d x ↦ congrArg Additive.ofMul (ofCompletion_smul v w d x.toMul).symm

/-- The `D_w`-equivariant map `H_wˣ ⟶ Res_{D_w}(C_H)` at an infinite place `w ∣ v`. -/
def infiniteLocalUnitsToIdeleClass (v : InfinitePlace F) (w : InfinitePlace H) [w.LiesOver v] :
    Rep.res (InfinitePlace.decompositionHom v w) (infiniteLocalUnitsRep (F := F) (H := H) v w) ⟶
      Rep.res (MulAction.stabilizer (GalG F H) w).subtype (ideleClassRep F H) :=
  infiniteLocalUnitsToIdeles v w ≫
    (Rep.resFunctor (MulAction.stabilizer (GalG F H) w).subtype).map
      (idelesToIdeleClass F H)

/-- **Local-to-global `H²` compatibility at an infinite place**: pushing `u_{H_w/F_v}` along
`H_wˣ → C_H` produces `res_{G → D_w}(u_{H/F})` in `H²(D_w, C_H)`. -/
theorem infiniteLocalFundamentalClass_map_eq_res_global
    (v : InfinitePlace F) (w : InfinitePlace H) [w.LiesOver v] :
    groupCohomology.map (MonoidHom.id _)
        (infiniteLocalUnitsToIdeleClass (F := F) (H := H) v w) 2
      (groupCohomology.map (InfinitePlace.decompositionHom v w) (𝟙 _) 2
        (infiniteLocalFundamentalClass (F := F) (H := H) v w)) =
      groupCohomology.map (MulAction.stabilizer (GalG F H) w).subtype
        (𝟙 (Rep.res (MulAction.stabilizer (GalG F H) w).subtype (ideleClassRep F H))) 2
        (globalFundamentalClass F H) :=
  infiniteLocalFundamentalClass_map_eq_res_global_aux v w

/-- Induced `D_w`-equivariant local-to-global splitting map `V_w ⟶ Res_{D_w}(𝔒)` at an infinite
place `w ∣ v`. -/
theorem exists_infiniteLocalToGlobalSplittingMap
    (v : InfinitePlace F) (w : InfinitePlace H) [w.LiesOver v] :
    ∃ ψ : Rep.res (InfinitePlace.decompositionHom v w)
          (infiniteLocalSplittingModule (F := F) (H := H) v w) ⟶
        Rep.res (MulAction.stabilizer (GalG F H) w).subtype (globalSplittingModule F H),
      (Rep.resFunctor (InfinitePlace.decompositionHom v w)).map (Rep.splittingModuleIncl _ _) ≫ ψ =
        infiniteLocalUnitsToIdeleClass (F := F) (H := H) v w ≫
          (Rep.resFunctor (MulAction.stabilizer (GalG F H) w).subtype).map
            (Rep.splittingModuleIncl _ _) ∧
      ψ ≫ (Rep.resFunctor (MulAction.stabilizer (GalG F H) w).subtype).map
          (Rep.splittingModuleProj _ _) =
        (Rep.resFunctor (InfinitePlace.decompositionHom v w)).map (Rep.splittingModuleProj _ _) ≫
          resAugIdealMapOfBijective (InfinitePlace.decompositionHom v w)
            ⟨InfinitePlace.decompositionHom_injective v w,
              InfinitePlace.decompositionHom_surjective v w⟩
            (MulAction.stabilizer (GalG F H) w).subtype :=
  exists_resSplittingModuleMapOfBijective (InfinitePlace.decompositionHom v w)
    ⟨InfinitePlace.decompositionHom_injective v w, InfinitePlace.decompositionHom_surjective v w⟩
    (MulAction.stabilizer (GalG F H) w).subtype
    (infiniteLocalUnitsToIdeleClass v w) (infiniteLocalFundamentalClass v w)
    (globalFundamentalClass F H) (infiniteLocalFundamentalClass_map_eq_res_global v w)

end InfinitePlace

section RepLinear

variable {G : Type} [Group G]

/-- View a morphism of integral representations as a `ℤ[G]`-linear map on `asModule`. -/
def repHomAsLinear {A B : Rep ℤ G} (f : A ⟶ B) :
    A.ρ.asModule →ₗ[MonoidAlgebra ℤ G] B.ρ.asModule where
  toFun x := B.ρ.asModuleEquiv.symm (f.hom (A.ρ.asModuleEquiv x))
  map_add' x y := by
    apply B.ρ.asModuleEquiv.injective
    rw [LinearEquiv.apply_symm_apply, B.ρ.asModuleEquiv.map_add,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, A.ρ.asModuleEquiv.map_add]
    exact f.hom.toLinearMap.map_add _ _
  map_smul' r x := by
    simp only [RingHom.id_apply]
    apply B.ρ.asModuleEquiv.injective
    rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
      Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]
    induction r using MonoidAlgebra.induction_linear with
    | zero =>
      rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
      exact f.hom.toLinearMap.map_zero
    | add a b ha hb =>
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ← ha, ← hb]
      exact f.hom.toLinearMap.map_add _ _
    | single g c =>
      rw [Representation.asAlgebraHom_single, Representation.asAlgebraHom_single]
      exact (f.hom.toLinearMap.map_smul c (A.ρ g (A.ρ.asModuleEquiv x))).trans
        (congrArg _ (Rep.hom_comm_apply f g _))

@[simp]
theorem repHomAsLinear_apply {A B : Rep ℤ G} (f : A ⟶ B) (x : A.ρ.asModule) :
    B.ρ.asModuleEquiv (repHomAsLinear f x) = f.hom (A.ρ.asModuleEquiv x) :=
  B.ρ.asModuleEquiv.apply_symm_apply _

/-- Canonical `ℤ[G]`-linear equivalence `(Rep.leftRegular ℤ G).ρ.asModule ≃ₗ[ℤ[G]] ℤ[G]`. -/
def leftRegularAsModuleEquiv (G : Type) [Group G] :
    (Rep.leftRegular ℤ G).ρ.asModule ≃ₗ[MonoidAlgebra ℤ G] MonoidAlgebra ℤ G where
  toFun x := (Rep.leftRegular ℤ G).ρ.asModuleEquiv x
  invFun y := (Rep.leftRegular ℤ G).ρ.asModuleEquiv.symm y
  left_inv x := (Rep.leftRegular ℤ G).ρ.asModuleEquiv.symm_apply_apply x
  right_inv y := (Rep.leftRegular ℤ G).ρ.asModuleEquiv.apply_symm_apply y
  map_add' _ _ := map_add _ _ _
  map_smul' r x := by
    simp only [RingHom.id_apply, smul_eq_mul, Representation.asModuleEquiv_map_smul]
    generalize (Rep.leftRegular ℤ G).ρ.asModuleEquiv x = y
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, add_mul, LinearMap.add_apply, ha, hb]
    | single g c =>
      rw [Representation.asAlgebraHom_single, LinearMap.smul_apply]
      have hs : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : ℤ) := by ext; simp
      rw [hs, smul_mul_assoc]
      congr 1
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp [map_add, mul_add, ha, hb]
      | single h d =>
        change Representation.leftRegular ℤ G g (MonoidAlgebra.single h d) = _
        simp [Representation.leftRegular_apply_eq_single_mul, MonoidAlgebra.single_mul_single]

@[simp]
theorem leftRegularAsModuleEquiv_apply (G : Type) [Group G]
    (x : (Rep.leftRegular ℤ G).ρ.asModule) :
    leftRegularAsModuleEquiv G x = (Rep.leftRegular ℤ G).ρ.asModuleEquiv x :=
  rfl

end RepLinear

section PlaceChoice

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

/-- Choice of one prime `w_v ∣ v` of `H` and local-to-global splitting map `ψ_v : V_{w_v} ⟶ 𝔒`
for every finite place `v` of `F`. -/
structure PlaceChoice where
  wFin : ∀ v : HeightOneSpectrum (𝓞 F),
    { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }
  ψ : ∀ v : HeightOneSpectrum (𝓞 F),
    letI := (wFin v).2
    Rep.res (HeightOneSpectrum.decompositionHom v (wFin v).1)
      (localSplittingModule (F := F) (H := H) v (wFin v).1) ⟶
      Rep.res (MulAction.stabilizer (GalG F H) (wFin v).1.asIdeal).subtype
        (globalSplittingModule F H)
  ψ_incl : ∀ v : HeightOneSpectrum (𝓞 F),
    letI := (wFin v).2
    (Rep.resFunctor (HeightOneSpectrum.decompositionHom v (wFin v).1)).map
        (Rep.splittingModuleIncl (localUnitsRep (F := F) (H := H) v (wFin v).1)
          (localFundamentalClass (F := F) (H := H) v (wFin v).1)) ≫ ψ v =
      localUnitsToIdeleClass (F := F) (H := H) v (wFin v).1 ≫
        (Rep.resFunctor (MulAction.stabilizer (GalG F H) (wFin v).1.asIdeal).subtype).map
          (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
  ψ_proj : ∀ v : HeightOneSpectrum (𝓞 F),
    letI := (wFin v).2
    ψ v ≫ (Rep.resFunctor (MulAction.stabilizer (GalG F H) (wFin v).1.asIdeal).subtype).map
        (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)) =
      (Rep.resFunctor (HeightOneSpectrum.decompositionHom v (wFin v).1)).map
        (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v (wFin v).1)
          (localFundamentalClass (F := F) (H := H) v (wFin v).1)) ≫
      resAugIdealMapOfBijective (HeightOneSpectrum.decompositionHom v (wFin v).1)
        ⟨HeightOneSpectrum.decompositionHom_injective v (wFin v).1,
          HeightOneSpectrum.decompositionHom_surjective v (wFin v).1⟩
        (MulAction.stabilizer (GalG F H) (wFin v).1.asIdeal).subtype

/-- Every finite Galois extension `H / F` of number fields admits a `PlaceChoice`. -/
theorem exists_placeChoice : Nonempty (PlaceChoice F H) := by
  have hexFin (v : HeightOneSpectrum (𝓞 F)) :
      ∃ w : HeightOneSpectrum (𝓞 H), w.asIdeal.LiesOver v.asIdeal := by
    obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 H) v
    exact ⟨w, ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩⟩
  let wFin (v : HeightOneSpectrum (𝓞 F)) :
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal } :=
    ⟨(hexFin v).choose, (hexFin v).choose_spec⟩
  have hψ (v : HeightOneSpectrum (𝓞 F)) :=
    letI := (wFin v).2
    exists_localToGlobalSplittingMap (F := F) (H := H) v (wFin v).1
  exact ⟨{
    wFin := wFin
    ψ := fun v ↦ (hψ v).choose
    ψ_incl := fun v ↦ (hψ v).choose_spec.1
    ψ_proj := fun v ↦ (hψ v).choose_spec.2
  }⟩

/-- Canonical choice of `PlaceChoice F H`. -/
def canonicalPlaceChoice : PlaceChoice F H :=
  Classical.choice (exists_placeChoice F H)

/-- The composite `𝔒 —proj→ ΔG —ι→ ℤ[G]` as a `ℤ[G]`-linear map. -/
def splittingToGroupRing :
    (globalSplittingModule F H).ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)]
      MonoidAlgebra ℤ (GalG F H) :=
  (leftRegularAsModuleEquiv (GalG F H)).toLinearMap ∘ₗ
    repHomAsLinear (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H) ≫
      Rep.augmentationι ℤ (GalG F H))

end PlaceChoice

end Lib.BrumerStark.RitterWeiss
