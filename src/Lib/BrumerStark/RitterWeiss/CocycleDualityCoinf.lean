module

public import Lib.BrumerStark.RitterWeiss.LocalGlobalCompat
public import Lib.BrumerStark.RitterWeiss.LocalGlobalLayer
public import Lib.ClassField.ClassFormationDuality.FiniteDescent
import Lib.BrumerStark.RitterWeiss.CocycleDualityAux
import Lib.BrumerStark.RitterWeiss.CoinflationAux

/-!
# Global Coinflation `𝔒_L → 𝔒_H` for `CocycleDuality`

From `exists_coinflation_splittingEquiv_strong` on `T : LayerRefinement (layer H) (layer L)`
(with `H / F` abelian Galois and `L / F` general Galois) and the identification `ψH` of
`tateSplittingModule (globalClassFormation F) (layer H)` with `𝔒_H`, constructs the global
coinflation map `Coinf : 𝔒_L →+ 𝔒_H` satisfying:

1. `Gal(L/F) → Gal(H/F)` equivariance;
2. compatibility with projections to the augmentation ideals;
3. compatibility with `ideleClassExtension H L` on `Gal(L/H)`-norm preimages (`he₃`);
4. lifting to `(tateSplittingModule cf new).V` preserving the projection to `I_{new.Gal}`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.ClassField.ClassFormationDuality
open scoped NumberField MonoidAlgebra AdicCompletionExtension Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.RitterWeiss

section GlobalCoinf

variable (F H L : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  [IsAbelianGalois F H] [Field L] [NumberField L] [Algebra F L] [Algebra H L]
  [IsScalarTower F H L] [IsGalois F L]

/-- The Galois-group map of the refinement `T` from the layer of `L` to the layer of `H` is
restriction `Gal(L/F) → Gal(H/F)` (using commutativity of `Gal(H/F)`). -/
theorem rwCocycle_galHom_eq
    (T : LayerRefinement (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H))
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F L)))
    (γ₀ : H ≃ₐ[F] H)
    (hγ₀ : (IsSepClosed.lift : H →ₐ[F] SeparableClosure F).comp (γ₀ : H →ₐ[F] H) =
      (IsSepClosed.lift : L →ₐ[F] SeparableClosure F).comp (IsScalarTower.toAlgHom F H L))
    (g : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F L)).Gal) :
    layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F) (T.galHom g) =
      AlgEquiv.restrictNormalHom H (layerGalEquiv (IsSepClosed.lift : L →ₐ[F] SeparableClosure F) g) := by
  let ιH : H →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let ιL : L →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let ιH' : H →ₐ[F] SeparableClosure F := ιL.comp (IsScalarTower.toAlgHom F H L)
  have hh2 (x : H) : ιH (γ₀ x) = ιH' x := congrFun (congrArg DFunLike.coe hγ₀) x
  obtain ⟨s, rfl⟩ := Quot.exists_rep g
  have he1 : layerGalEquiv ιL (Quot.mk _ s) = ιL.restrictNormalHom s.1 := layerGalEquiv_mk ιL s
  have he2 : layerGalEquiv ιH (T.galHom (Quot.mk _ s)) = ιH.restrictNormalHom s.1 := by
    rw [show T.galHom (Quot.mk _ s) = QuotientGroup.mk (Subgroup.inclusion T.same_ground_toSubgroup.ge s)
      from T.galHom_mk s]
    exact layerGalEquiv_mk ιH _
  rw [he1, he2]
  have hA : ιH'.restrictNormalHom s.1 = AlgEquiv.restrictNormalHom H (ιL.restrictNormalHom s.1) := by
    ext h; apply ιH'.injective; change ιH' ((ιH'.restrictNormalHom s.1) h) = ιH' _
    rw [AlgHom.restrictNormalHom_commutes]
    change s.1 (ιL (algebraMap H L h)) = ιL (algebraMap H L ((ιL.restrictNormalHom s.1).restrictNormal H h))
    rw [AlgEquiv.restrictNormal_commutes, AlgHom.restrictNormalHom_commutes]
  have hc : γ₀ * ιH'.restrictNormalHom s.1 = ιH.restrictNormalHom s.1 * γ₀ := by
    ext h; apply ιH.injective
    change ιH (γ₀ ((ιH'.restrictNormalHom s.1) h)) = ιH ((ιH.restrictNormalHom s.1) (γ₀ h))
    rw [hh2, AlgHom.restrictNormalHom_commutes ιH' s.1 h, AlgHom.restrictNormalHom_commutes ιH s.1 (γ₀ h), hh2]
  rw [(inferInstance : IsAbelianGalois F H).is_comm.comm (ιH.restrictNormalHom s.1) γ₀, mul_right_inj] at hc
  rw [← hc, hA]

/-- **The global coinflation `𝔒_L → 𝔒_H`** attached to `(T, γ₀, ψH, e)` for a general Galois
extension `L / F` over an abelian extension `H / F`. -/
theorem rwCocycle_exists_coinf
    (T : LayerRefinement (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H))
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F L)))
    (γ₀ : H ≃ₐ[F] H)
    (hγ₀ : (IsSepClosed.lift : H →ₐ[F] SeparableClosure F).comp (γ₀ : H →ₐ[F] H) =
      (IsSepClosed.lift : L →ₐ[F] SeparableClosure F).comp (IsScalarTower.toAlgHom F H L))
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
    (he₂ : ∀ (g : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F L)).Gal)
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
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F L))).V,
      (Rep.augmentationι ℤ _).hom ((tateSplittingProj (globalClassFormation F) _).hom
          (e (Representation.Coinvariants.mk _ v))) =
        MonoidAlgebra.mapDomainLinearMap ℤ ℤ T.galHom
          ((Rep.augmentationι ℤ _).hom ((tateSplittingProj (globalClassFormation F) _).hom v))) :
    ∃ Coinf : (globalSplittingModule F L).V →+ (globalSplittingModule F H).V,
      (∀ g y, Coinf ((globalSplittingModule F L).ρ g y) =
        (globalSplittingModule F H).ρ (AlgEquiv.restrictNormalHom H g) (Coinf y)) ∧
      (∀ y, (Rep.augmentationι ℤ (GalG F H)).hom
          ((Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom (Coinf y)) =
        MonoidAlgebra.mapDomain (AlgEquiv.restrictNormalHom H) ((Rep.augmentationι ℤ (GalG F L)).hom
          ((Rep.splittingModuleProj (ideleClassRep F L) (globalFundamentalClass F L)).hom y))) ∧
      (∀ y (c : IdeleClassGroup (𝓞 H) H),
        (∑ n : L ≃ₐ[H] L, (globalSplittingModule F L).ρ (AlgEquiv.restrictScalars F n) y) =
          (Rep.splittingModuleIncl (ideleClassRep F L) (globalFundamentalClass F L)).hom
            (Additive.ofMul (ideleClassExtension H L c)) →
        Coinf y = (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom
          (Additive.ofMul c)) ∧
      (∀ y, ∃ v, Coinf y = ψH.hom (e (Representation.Coinvariants.mk _ v)) ∧
        (tateSplittingProj (globalClassFormation F) _).hom v =
          (augIdealMap (k := ℤ)
            (layerGalEquiv (IsSepClosed.lift : L →ₐ[F] SeparableClosure F)).symm.toMonoidHom).hom
            ((Rep.splittingModuleProj (ideleClassRep F L) (globalFundamentalClass F L)).hom y)) := by
  classical
  let ιL : L →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let cf := globalClassFormation F
  let new := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F L)
  let eL : new.Gal ≃* (L ≃ₐ[F] L) := layerGalEquiv ιL
  let eclsL : Rep.res eL.symm.toMonoidHom (new.rep (globalFormation F)) ⟶ ideleClassRep F L :=
    Rep.ofHom ⟨(globalLayerClassEquiv F L).toLinearMap, fun g ↦ LinearMap.ext fun x ↦ by
      have h := LinearMap.congr_fun (globalLayerClassEquiv_ρ F L (eL.symm g)) x
      rwa [MulEquiv.apply_symm_apply] at h⟩
  have hfund : groupCohomology.map eL.symm.toMonoidHom eclsL 2 (cf.fundamentalClass new) =
      globalFundamentalClass F L := tateCoinf_globalFund_eq F L
  obtain ⟨ψL, hψL_bij, hψL_inc, hψL_proj⟩ := tateCoinfSplittingEquivOfIso eL.symm eclsL
    (globalLayerClassEquiv F L).bijective (cf.fundamentalClass new) (globalFundamentalClass F L) hfund
  let eψ := AddEquiv.ofBijective ψL.hom hψL_bij
  let Coinf : (globalSplittingModule F L).V →+ (globalSplittingModule F H).V :=
    ψH.hom.toAddMonoidHom.comp (e.toAddMonoidHom.comp
      ((Representation.Coinvariants.mk _).toAddMonoidHom.comp eψ.symm.toAddMonoidHom))
  have hgal := rwCocycle_galHom_eq F H L T γ₀ hγ₀
  have hψL_ρ (t : new.Gal) (v : (tateSplittingModule cf new).V) :
      ψL.hom ((tateSplittingModule cf new).ρ t v) = (globalSplittingModule F L).ρ (eL t) (ψL.hom v) :=
    Rep.hom_comm_apply ψL t v
  refine ⟨Coinf, fun g y ↦ ?_, fun y ↦ ?_, fun y c hc ↦ ?_, fun y ↦ ⟨eψ.symm y, rfl, ?_⟩⟩
  · obtain ⟨v, rfl⟩ := eψ.surjective y
    have h1 : eψ.symm ((globalSplittingModule F L).ρ g (eψ v)) = (tateSplittingModule cf new).ρ (eL.symm g) v := by
      rw [AddEquiv.symm_apply_eq]
      change (globalSplittingModule F L).ρ g (ψL.hom v) = ψL.hom _
      rw [hψL_ρ, MulEquiv.apply_symm_apply]
    change ψH.hom (e (Representation.Coinvariants.mk _ (eψ.symm ((globalSplittingModule F L).ρ g (eψ v))))) =
      (globalSplittingModule F H).ρ _ (ψH.hom (e (Representation.Coinvariants.mk _ (eψ.symm (eψ v)))))
    rw [h1, AddEquiv.symm_apply_apply, he₂, Rep.hom_comm_apply]
    change (globalSplittingModule F H).ρ (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)
      (T.galHom (eL.symm g))) _ = _
    rw [hgal, MulEquiv.apply_symm_apply]
  · obtain ⟨v, rfl⟩ := eψ.surjective y
    change (Rep.augmentationι ℤ (GalG F H)).hom ((Rep.splittingModuleProj (ideleClassRep F H)
      (globalFundamentalClass F H)).hom (ψH.hom (e (Representation.Coinvariants.mk _
        (eψ.symm (eψ v)))))) = MonoidAlgebra.mapDomain _ ((Rep.augmentationι ℤ (GalG F L)).hom
          ((Rep.splittingModuleProj (ideleClassRep F L) (globalFundamentalClass F L)).hom (ψL.hom v)))
    rw [AddEquiv.symm_apply_apply, hψH_proj, tateCoinf_augIdealMap_apply, he₄,
      rwCocycle_mapDomainLinearMap_eq, hψL_proj, tateCoinf_augIdealMap_apply,
      rwCocycle_mapDomain_comp, rwCocycle_mapDomain_comp]
    congr 1; funext t; exact hgal t
  · obtain ⟨v, rfl⟩ := eψ.surjective y
    let : Fintype T.galHom.ker := Fintype.ofFinite _
    have hNres (n : T.galHom.ker) : AlgEquiv.restrictNormalHom H (eL n.1) = 1 := by
      rw [← hgal, MonoidHom.mem_ker.1 n.2, map_one]
    let toGalHL (n : T.galHom.ker) : L ≃ₐ[H] L :=
      { (eL n.1 : L ≃ₐ[F] L) with
        commutes' := fun h ↦ by
          have h1 := AlgEquiv.restrictNormal_commutes (eL n.1) H h
          rw [show (eL n.1).restrictNormal H = 1 from hNres n] at h1
          exact h1.symm }
    have htoGal (n : T.galHom.ker) (z : L) : toGalHL n z = eL n.1 z := rfl
    have hbij : Function.Bijective toGalHL := by
      refine ⟨fun n m hnm ↦ Subtype.ext (eL.injective (AlgEquiv.ext fun z ↦ by
        rw [← htoGal, ← htoGal, hnm])), fun σ ↦ ?_⟩
      have hσ : AlgEquiv.restrictNormalHom H (AlgEquiv.restrictScalars F σ) = 1 := by
        ext x; apply (algebraMap H L).injective
        exact (AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars F σ) H x).trans (σ.commutes x)
      refine ⟨⟨eL.symm (AlgEquiv.restrictScalars F σ), MonoidHom.mem_ker.2
        ((layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).injective ?_)⟩, ?_⟩
      · rw [hgal, MulEquiv.apply_symm_apply, hσ, map_one]
      · exact AlgEquiv.ext fun z ↦ by
          rw [htoGal]; change (eL (eL.symm (AlgEquiv.restrictScalars F σ))) z = σ z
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
      apply hψL_bij.1
      rw [map_sum, show ψL.hom ((tateSplittingIncl cf new).hom _) = _ from hψL_inc _]
      refine (Finset.sum_congr rfl fun n _ ↦ hψL_ρ n.1 v).trans ?_
      have hsum : ∑ n : T.galHom.ker, (globalSplittingModule F L).ρ (eL n.1) (ψL.hom v) =
          ∑ σ : L ≃ₐ[H] L, (globalSplittingModule F L).ρ (AlgEquiv.restrictScalars F σ) (ψL.hom v) :=
        Fintype.sum_bijective toGalHL hbij _ _ (fun n ↦ rfl)
      rw [hsum]
      refine hc.trans (congrArg _ ?_)
      change _ = globalLayerClassEquiv F L ((T.repHom (globalFormation F)).hom a)
      rw [rwCocycle_layerClass_ext F H L γ₀ hγ₀ T a, LinearEquiv.apply_symm_apply]
      erw [hρρ]; rfl
    change ψH.hom (e (Representation.Coinvariants.mk _ (eψ.symm (eψ v)))) = _
    rw [AddEquiv.symm_apply_apply, he₃ a _ hw, hψH_inc, LinearEquiv.apply_symm_apply]
    exact congrArg _ (hρρ _)
  · obtain ⟨v, rfl⟩ := eψ.surjective y
    rw [AddEquiv.symm_apply_apply]
    apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ _
    rw [tateCoinf_augIdealMap_apply]
    change _ = MonoidAlgebra.mapDomain _ ((Rep.augmentationι ℤ (GalG F L)).hom
      ((Rep.splittingModuleProj (ideleClassRep F L) (globalFundamentalClass F L)).hom (ψL.hom v)))
    rw [hψL_proj, tateCoinf_augIdealMap_apply, rwCocycle_mapDomain_comp]
    have hid : (⇑eL.symm.toMonoidHom ∘ ⇑eL.symm.symm.toMonoidHom) = id :=
      funext fun t ↦ eL.symm_apply_apply t
    rw [hid, rwCocycle_mapDomain_id]; rfl

end GlobalCoinf

end Lib.BrumerStark.RitterWeiss
