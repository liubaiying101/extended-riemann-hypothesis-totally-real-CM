module

public import Lib.BrumerStark.RitterWeiss.LocalGlobalCompat
public import Lib.BrumerStark.RitterWeiss.LocalGlobalLayer
public import Lib.ClassField.ClassFormationDuality.FiniteDescent
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Lib.BrumerStark.DyadicRW.CocycleBridgeAux
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The global coinflation `𝔒_E → 𝔒_H` attached to the cocycle-dual splitting map

From the data used to build `f_κ` in `exists_splittingHom_of_cocycle_aux` (the coinflation `e` of
`exists_coinflation_splittingEquiv_strong`, the identification `ψH` of the layer splitting module
of `H` with `𝔒_H`), `cocycleBridge_exists_coinf` builds an additive map `Coinf : 𝔒_E → 𝔒_H`,
equivariant along `Gal(E/F) → Gal(H/F)`, compatible with the projections to the augmentation
ideals and with the extension of idele classes, such that `f_κ ∘ Coinf = Φ ∘ proj`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss Lib.ClassField.ClassFormationDuality
open scoped NumberField MonoidAlgebra AdicCompletionExtension AdeleGaloisAction Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

theorem cocycleBridge_mapDomain_comp {A B C : Type} (f : A → B) (g : B → C) (z : MonoidAlgebra ℤ A) :
    MonoidAlgebra.mapDomain g (MonoidAlgebra.mapDomain f z) = MonoidAlgebra.mapDomain (g ∘ f) z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, ha, hb,
      MonoidAlgebra.mapDomain_add]
  | single a r => simp [MonoidAlgebra.mapDomain_single]

theorem cocycleBridge_mapDomainLinearMap_eq {A B : Type} (f : A → B) (z : MonoidAlgebra ℤ A) :
    MonoidAlgebra.mapDomainLinearMap ℤ ℤ f z = MonoidAlgebra.mapDomain f z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, MonoidAlgebra.mapDomain_add, ha, hb]
  | single a r => simp [MonoidAlgebra.mapDomain_single]

section Coinf

variable (F H E : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  [IsAbelianGalois F H] [Field E] [NumberField E] [Algebra F E] [Algebra H E]
  [IsScalarTower F H E] [IsGalois F E]

/-- The Galois-group map of the refinement `T` from the layer of `E` to the layer of `H` is
restriction `Gal(E/F) → Gal(H/F)`. -/
theorem cocycleBridge_galHom_eq
    (T : LayerRefinement (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H))
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)))
    (γ₀ : H ≃ₐ[F] H)
    (hγ₀ : (IsSepClosed.lift : H →ₐ[F] SeparableClosure F).comp (γ₀ : H →ₐ[F] H) =
      (IsSepClosed.lift : E →ₐ[F] SeparableClosure F).comp (IsScalarTower.toAlgHom F H E))
    (g : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)).Gal) :
    layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F) (T.galHom g) =
      AlgEquiv.restrictNormalHom H (layerGalEquiv (IsSepClosed.lift : E →ₐ[F] SeparableClosure F) g) := by
  let ιH : H →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let ιE : E →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let ιH' : H →ₐ[F] SeparableClosure F := ιE.comp (IsScalarTower.toAlgHom F H E)
  have hh2 (x : H) : ιH (γ₀ x) = ιH' x := congrFun (congrArg DFunLike.coe hγ₀) x
  obtain ⟨s, rfl⟩ := Quot.exists_rep g
  have he1 : layerGalEquiv ιE (Quot.mk _ s) = ιE.restrictNormalHom s.1 := layerGalEquiv_mk ιE s
  have he2 : layerGalEquiv ιH (T.galHom (Quot.mk _ s)) = ιH.restrictNormalHom s.1 := by
    rw [show T.galHom (Quot.mk _ s) = QuotientGroup.mk (Subgroup.inclusion T.same_ground_toSubgroup.ge s)
      from T.galHom_mk s]
    exact layerGalEquiv_mk ιH _
  rw [he1, he2]
  have hA : ιH'.restrictNormalHom s.1 = AlgEquiv.restrictNormalHom H (ιE.restrictNormalHom s.1) := by
    ext h; apply ιH'.injective; change ιH' ((ιH'.restrictNormalHom s.1) h) = ιH' _
    rw [AlgHom.restrictNormalHom_commutes]
    change s.1 (ιE (algebraMap H E h)) = ιE (algebraMap H E ((ιE.restrictNormalHom s.1).restrictNormal H h))
    rw [AlgEquiv.restrictNormal_commutes, AlgHom.restrictNormalHom_commutes]
  have hc : γ₀ * ιH'.restrictNormalHom s.1 = ιH.restrictNormalHom s.1 * γ₀ := by
    ext h; apply ιH.injective
    change ιH (γ₀ ((ιH'.restrictNormalHom s.1) h)) = ιH ((ιH.restrictNormalHom s.1) (γ₀ h))
    rw [hh2, AlgHom.restrictNormalHom_commutes ιH' s.1 h, AlgHom.restrictNormalHom_commutes ιH s.1 (γ₀ h), hh2]
  rw [(inferInstance : IsAbelianGalois F H).is_comm.comm (ιH.restrictNormalHom s.1) γ₀, mul_right_inj] at hc
  rw [← hc, hA]

theorem cocycleBridge_mapDomain_id {A : Type} (z : MonoidAlgebra ℤ A) :
    MonoidAlgebra.mapDomain id z = z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [MonoidAlgebra.mapDomain_add, ha, hb]
  | single a r => simp [MonoidAlgebra.mapDomain_single]

/-- **The global coinflation `𝔒_E → 𝔒_H`** attached to the data of
`exists_splittingHom_of_cocycle_aux`. -/
theorem cocycleBridge_exists_coinf
    (T : LayerRefinement (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H))
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)))
    (γ₀ : H ≃ₐ[F] H)
    (hγ₀ : (IsSepClosed.lift : H →ₐ[F] SeparableClosure F).comp (γ₀ : H →ₐ[F] H) =
      (IsSepClosed.lift : E →ₐ[F] SeparableClosure F).comp (IsScalarTower.toAlgHom F H E))
    (ψH : tateSplittingModule (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)) ⟶
      Rep.res (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom
        (globalSplittingModule F H))
    (hψH_inc : ∀ a, ψH.hom ((tateSplittingIncl (globalClassFormation F) _).hom a) =
      (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom
        ((ideleClassRep F H).ρ γ₀⁻¹ (globalLayerClassEquiv F H a)))
    (hψH_proj : ∀ x, (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom
        (ψH.hom x) =
      (augIdealMap (k := ℤ)
        (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom).hom
        ((tateSplittingProj (globalClassFormation F) _).hom x))
    (e : SplittingCoinvariants (globalClassFormation F) T ≃+
      (tateSplittingModule (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H))).V)
    (he₂ : ∀ (g : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)).Gal)
        (v : (tateSplittingModule (globalClassFormation F) _).V),
      e (Representation.Coinvariants.mk _
          ((tateSplittingModule (globalClassFormation F) _).ρ g v)) =
        (tateSplittingModule (globalClassFormation F) _).ρ (T.galHom g)
          (e (Representation.Coinvariants.mk _ v)))
    (he₃ : ∀ (a : (globalFormation F).level
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).top)
        (w : SplittingCoinvariants (globalClassFormation F) T),
      ((splittingNormCoinvariantsToInvariants (globalClassFormation F) T) w).1 =
          (tateSplittingIncl (globalClassFormation F) _).hom ((T.repHom (globalFormation F)).hom a) →
        e w = (tateSplittingIncl (globalClassFormation F) _).hom a)
    (he₄ : ∀ v : (tateSplittingModule (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E))).V,
      (Rep.augmentationι ℤ _).hom ((tateSplittingProj (globalClassFormation F) _).hom
          (e (Representation.Coinvariants.mk _ v))) =
        MonoidAlgebra.mapDomainLinearMap ℤ ℤ T.galHom
          ((Rep.augmentationι ℤ _).hom ((tateSplittingProj (globalClassFormation F) _).hom v))) :
    ∃ Coinf : (globalSplittingModule F E).V →+ (globalSplittingModule F H).V,
      (∀ g y, Coinf ((globalSplittingModule F E).ρ g y) =
        (globalSplittingModule F H).ρ (AlgEquiv.restrictNormalHom H g) (Coinf y)) ∧
      (∀ y, (Rep.augmentationι ℤ (GalG F H)).hom
          ((Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom (Coinf y)) =
        MonoidAlgebra.mapDomain (AlgEquiv.restrictNormalHom H) ((Rep.augmentationι ℤ (GalG F E)).hom
          ((Rep.splittingModuleProj (ideleClassRep F E) (globalFundamentalClass F E)).hom y))) ∧
      (∀ y (c : IdeleClassGroup (𝓞 H) H),
        (∑ n : E ≃ₐ[H] E, (globalSplittingModule F E).ρ (AlgEquiv.restrictScalars F n) y) =
          (Rep.splittingModuleIncl (ideleClassRep F E) (globalFundamentalClass F E)).hom
            (Additive.ofMul (ideleClassExtension H E c)) →
        Coinf y = (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom
          (Additive.ofMul c)) ∧
      (∀ y, ∃ v, Coinf y = ψH.hom (e (Representation.Coinvariants.mk _ v)) ∧
        (tateSplittingProj (globalClassFormation F) _).hom v =
          (augIdealMap (k := ℤ)
            (layerGalEquiv (IsSepClosed.lift : E →ₐ[F] SeparableClosure F)).symm.toMonoidHom).hom
            ((Rep.splittingModuleProj (ideleClassRep F E) (globalFundamentalClass F E)).hom y)) := by
  classical
  let ιE : E →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let cf := globalClassFormation F
  let new := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)
  let eE : new.Gal ≃* (E ≃ₐ[F] E) := layerGalEquiv ιE
  let eclsE : Rep.res eE.symm.toMonoidHom (new.rep (globalFormation F)) ⟶ ideleClassRep F E :=
    Rep.ofHom ⟨(globalLayerClassEquiv F E).toLinearMap, fun g ↦ LinearMap.ext fun x ↦ by
      have h := LinearMap.congr_fun (globalLayerClassEquiv_ρ F E (eE.symm g)) x
      rwa [MulEquiv.apply_symm_apply] at h⟩
  have hfund : groupCohomology.map eE.symm.toMonoidHom eclsE 2 (cf.fundamentalClass new) =
      globalFundamentalClass F E := cocycleGlobalFund_eq F E
  obtain ⟨ψE, hψE_bij, hψE_inc, hψE_proj⟩ := cocycleSplittingEquivOfIso eE.symm eclsE
    (globalLayerClassEquiv F E).bijective (cf.fundamentalClass new) (globalFundamentalClass F E) hfund
  let eψ := AddEquiv.ofBijective ψE.hom hψE_bij
  let Coinf : (globalSplittingModule F E).V →+ (globalSplittingModule F H).V :=
    ψH.hom.toAddMonoidHom.comp (e.toAddMonoidHom.comp
      ((Representation.Coinvariants.mk _).toAddMonoidHom.comp eψ.symm.toAddMonoidHom))
  have hgal := cocycleBridge_galHom_eq F H E T γ₀ hγ₀
  have hψE_ρ (t : new.Gal) (v : (tateSplittingModule cf new).V) :
      ψE.hom ((tateSplittingModule cf new).ρ t v) = (globalSplittingModule F E).ρ (eE t) (ψE.hom v) :=
    Rep.hom_comm_apply ψE t v
  refine ⟨Coinf, fun g y ↦ ?_, fun y ↦ ?_, fun y c hc ↦ ?_, fun y ↦ ⟨eψ.symm y, rfl, ?_⟩⟩
  · obtain ⟨v, rfl⟩ := eψ.surjective y
    have h1 : eψ.symm ((globalSplittingModule F E).ρ g (eψ v)) = (tateSplittingModule cf new).ρ (eE.symm g) v := by
      rw [AddEquiv.symm_apply_eq]
      change (globalSplittingModule F E).ρ g (ψE.hom v) = ψE.hom _
      rw [hψE_ρ, MulEquiv.apply_symm_apply]
    change ψH.hom (e (Representation.Coinvariants.mk _ (eψ.symm ((globalSplittingModule F E).ρ g (eψ v))))) =
      (globalSplittingModule F H).ρ _ (ψH.hom (e (Representation.Coinvariants.mk _ (eψ.symm (eψ v)))))
    rw [h1, AddEquiv.symm_apply_apply, he₂, Rep.hom_comm_apply]
    change (globalSplittingModule F H).ρ (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)
      (T.galHom (eE.symm g))) _ = _
    rw [hgal, MulEquiv.apply_symm_apply]
  · obtain ⟨v, rfl⟩ := eψ.surjective y
    change (Rep.augmentationι ℤ (GalG F H)).hom ((Rep.splittingModuleProj (ideleClassRep F H)
      (globalFundamentalClass F H)).hom (ψH.hom (e (Representation.Coinvariants.mk _
        (eψ.symm (eψ v)))))) = MonoidAlgebra.mapDomain _ ((Rep.augmentationι ℤ (GalG F E)).hom
          ((Rep.splittingModuleProj (ideleClassRep F E) (globalFundamentalClass F E)).hom (ψE.hom v)))
    rw [AddEquiv.symm_apply_apply, hψH_proj, augmentationι_augIdealMap, he₄,
      cocycleBridge_mapDomainLinearMap_eq, hψE_proj, augmentationι_augIdealMap,
      cocycleBridge_mapDomain_comp, cocycleBridge_mapDomain_comp]
    congr 1; funext t; exact hgal t
  · obtain ⟨v, rfl⟩ := eψ.surjective y
    let : Fintype T.galHom.ker := Fintype.ofFinite _
    have hNres (n : T.galHom.ker) : AlgEquiv.restrictNormalHom H (eE n.1) = 1 := by
      rw [← hgal, MonoidHom.mem_ker.1 n.2, map_one]
    let toGalEH (n : T.galHom.ker) : E ≃ₐ[H] E :=
      { (eE n.1 : E ≃ₐ[F] E) with
        commutes' := fun h ↦ by
          have h1 := AlgEquiv.restrictNormal_commutes (eE n.1) H h
          rw [show (eE n.1).restrictNormal H = 1 from hNres n] at h1
          exact h1.symm }
    have htoGal (n : T.galHom.ker) (z : E) : toGalEH n z = eE n.1 z := rfl
    have hbij : Function.Bijective toGalEH := by
      refine ⟨fun n m hnm ↦ Subtype.ext (eE.injective (AlgEquiv.ext fun z ↦ by
        rw [← htoGal, ← htoGal, hnm])), fun σ ↦ ?_⟩
      have hσ : AlgEquiv.restrictNormalHom H (AlgEquiv.restrictScalars F σ) = 1 := by
        ext x; apply (algebraMap H E).injective
        exact (AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars F σ) H x).trans (σ.commutes x)
      refine ⟨⟨eE.symm (AlgEquiv.restrictScalars F σ), MonoidHom.mem_ker.2
        ((layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).injective ?_)⟩, ?_⟩
      · rw [hgal, MulEquiv.apply_symm_apply, hσ, map_one]
      · exact AlgEquiv.ext fun z ↦ by
          rw [htoGal]; change (eE (eE.symm (AlgEquiv.restrictScalars F σ))) z = σ z
          rw [MulEquiv.apply_symm_apply]; rfl
    have hρρ (x : (ideleClassRep F H).V) : (ideleClassRep F H).ρ γ₀⁻¹ ((ideleClassRep F H).ρ γ₀ x) = x := by
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
    let a : ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).rep (globalFormation F)).V :=
      (globalLayerClassEquiv F H).symm ((ideleClassRep F H).ρ γ₀ (Additive.ofMul c))
    have hw : ((splittingNormCoinvariantsToInvariants cf T) (Representation.Coinvariants.mk _ v)).1 =
        (tateSplittingIncl cf new).hom ((T.repHom (globalFormation F)).hom a) := by
      have hval : ((splittingNormCoinvariantsToInvariants cf T) (Representation.Coinvariants.mk _ v)).1 =
          (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).ρ.norm v := by
        simp only [splittingNormCoinvariantsToInvariants, Representation.Coinvariants.mk]
        erw [QuotientAddGroup.lift_mk']; convert rfl
      rw [hval, Representation.norm, LinearMap.sum_apply]
      apply hψE_bij.1
      rw [map_sum, show ψE.hom ((tateSplittingIncl cf new).hom _) = _ from hψE_inc _]
      refine (Finset.sum_congr rfl fun n _ ↦ hψE_ρ n.1 v).trans ?_
      have hsum : ∑ n : T.galHom.ker, (globalSplittingModule F E).ρ (eE n.1) (ψE.hom v) =
          ∑ σ : E ≃ₐ[H] E, (globalSplittingModule F E).ρ (AlgEquiv.restrictScalars F σ) (ψE.hom v) :=
        Fintype.sum_bijective toGalEH hbij _ _ (fun n ↦ rfl)
      rw [hsum]
      refine hc.trans (congrArg _ ?_)
      change _ = globalLayerClassEquiv F E ((T.repHom (globalFormation F)).hom a)
      rw [cocycleBridge_layerClass_ext F H E γ₀ hγ₀ T a, LinearEquiv.apply_symm_apply]
      erw [hρρ]; rfl
    change ψH.hom (e (Representation.Coinvariants.mk _ (eψ.symm (eψ v)))) = _
    rw [AddEquiv.symm_apply_apply, he₃ a _ hw, hψH_inc, LinearEquiv.apply_symm_apply]
    exact congrArg _ (hρρ _)
  · obtain ⟨v, rfl⟩ := eψ.surjective y
    rw [AddEquiv.symm_apply_apply]
    apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ _
    rw [augmentationι_augIdealMap]
    change _ = MonoidAlgebra.mapDomain _ ((Rep.augmentationι ℤ (GalG F E)).hom
      ((Rep.splittingModuleProj (ideleClassRep F E) (globalFundamentalClass F E)).hom (ψE.hom v)))
    rw [hψE_proj, augmentationι_augIdealMap, cocycleBridge_mapDomain_comp]
    have hid : (⇑eE.symm.toMonoidHom ∘ ⇑eE.symm.symm.toMonoidHom) = id :=
      funext fun t ↦ eE.symm_apply_apply t
    rw [hid, cocycleBridge_mapDomain_id]; rfl

end Coinf

end Lib.BrumerStark.DyadicRW
