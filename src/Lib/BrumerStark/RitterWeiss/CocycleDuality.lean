module

public import Lib.BrumerStark.Interface.RitterWeissDatum
public import Lib.BrumerStark.RitterWeiss.LocalGlobalLayer
public import Lib.BrumerStark.RitterWeiss.ReciprocitySign
public import Lib.BrumerStark.RitterWeiss.RichData
public import Lib.ClassField.ClassFormationDuality.Functoriality
import Lib.BrumerStark.RitterWeiss.CocycleDualityAux
import Lib.BrumerStark.RitterWeiss.CocycleDualityCoinf
import Lib.BrumerStark.RitterWeiss.CocycleDualityDescent
import Lib.BrumerStark.RitterWeiss.CocycleDualityRigid
import Lib.BrumerStark.RitterWeiss.CoinflationAux
import Lib.BrumerStark.RitterWeiss.CoinflationOrbit
import Lib.BrumerStark.RitterWeiss.LocalGlobalFinite
import Lib.ClassField.ClassFormationDuality.AugCoinv
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleLocalization
import TauCeti.NumberTheory.ClassFieldTheory.Global.LayerInvariant
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.FinitePlace
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Norm
import TauCeti.NumberTheory.ClassFieldTheory.Local.ClassFormation
import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Open
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.Frobenius
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Global-to-Local Cocycle Duality on the Splitting Module `𝔒`

Constructs the `G`-equivariant homomorphism `Φ : globalSplittingModule F H ⟶ Rep.of repB`
attached to a `1`-cocycle `κ_E : Gal(E/F) → B₀` via `exists_coinflation_splittingEquiv_strong`
(`buildCocycleCore`), and derives:

1. `exists_splittingHom_for_placeChoice` (general finite `ℤ[G]`-module `N`, `PlaceChoice F H`,
   DKSW Thm 5.1 / BS2 Lemma 3.3): factors `κ : Gal(L/F) → N` through `E = fixedField M_sub`,
   producing `f : 𝔒_H →ₗ[ℤ[G]] N` with `range f = span(range κ)`, killing idele classes in
   `ker(cocycleOnAbelianization ∘ globalArtinMap)`, and matching local coboundary conditions on
   `C.ψ v` up to a global idele class `c_v ∈ C_H`.
2. `exists_splittingHom_of_cocycle` (odd-prime `ellMinusGroupRing` instantiation for `ExtensionClass`):
   specializes `buildCocycleCore` at `E = L`, matching `α` on `C_H` via
   `ideleClassGroup_hom_ext_of_raySubgroup_le` and matching `κ` up to a `G_v`-coboundary on
   `C.ψ v` at every `v ∈ Sram`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.ClassField.ClassFormationDuality
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct AdicCompletionExtension Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.RitterWeiss

section GlobalFH

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsAbelianGalois F H]

omit [NumberField F] [NumberField H] in
/-- Restricting an element of the decomposition group of `Q ∣ w` in `Gal(L/F)` to `H` lands in the
decomposition group of `w` in `Gal(H/F)`. -/
theorem restrictNormal_mem_stabilizer_of_isInDecompGroup
    {L : Type} [Field L] [NumberField L] [Algebra F L] [Algebra H L] [IsScalarTower F H L]
    [IsGalois F L] {w : HeightOneSpectrum (𝓞 H)} {Q : Ideal (𝓞 L)} [Q.IsPrime]
    [Q.LiesOver w.asIdeal] {g : L ≃ₐ[F] L} (hg : IsInDecompGroup g Q) :
    AlgEquiv.restrictNormalHom H g ∈ MulAction.stabilizer (GalG F H) w.asIdeal := by
  rw [MulAction.mem_stabilizer_iff, Ideal.ext_iff]; intro x
  have hmem (y : 𝓞 H) : y ∈ w.asIdeal ↔ algebraMap (𝓞 H) (𝓞 L) y ∈ Q := by
    rw [Ideal.LiesOver.over (P := Q) (p := w.asIdeal), Ideal.mem_comap]
  have hcomm_inv :
      algebraMap (𝓞 H) (𝓞 L)
          (RingOfIntegers.mapRingEquiv (AlgEquiv.restrictNormalHom H g)⁻¹.toRingEquiv x) =
        RingOfIntegers.mapRingEquiv g⁻¹.toRingEquiv (algebraMap (𝓞 H) (𝓞 L) x) :=
    Subtype.ext <| by
      change algebraMap H L ((AlgEquiv.restrictNormalHom H g)⁻¹ (x : H)) = g⁻¹ (algebraMap H L (x : H))
      rw [← map_inv]; exact AlgEquiv.restrictNormal_commutes g⁻¹ H (x : H)
  have hsmul : x ∈ AlgEquiv.restrictNormalHom H g • w.asIdeal ↔
      RingOfIntegers.mapRingEquiv g⁻¹.toRingEquiv (algebraMap (𝓞 H) (𝓞 L) x) ∈ Q := by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    change RingOfIntegers.mapRingEquiv (AlgEquiv.restrictNormalHom H g)⁻¹.toRingEquiv x ∈ w.asIdeal ↔ _
    exact (hmem _).trans (by rw [hcomm_inv])
  rw [hsmul, hmem]; have h1 : Ideal.map (RingOfIntegers.mapRingEquiv g.toRingEquiv).toRingHom Q = Q := hg
  constructor
  · intro hx
    rw [← h1, Ideal.mem_map_iff_of_surjective (RingOfIntegers.mapRingEquiv g.toRingEquiv).toRingHom
      (RingOfIntegers.mapRingEquiv g.toRingEquiv).surjective]
    exact ⟨_, hx, Subtype.ext (by
      change g (g⁻¹ (algebraMap H L (x : H))) = algebraMap H L (x : H)
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])⟩
  · intro hx; rw [← h1] at hx
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _
      (RingOfIntegers.mapRingEquiv g.toRingEquiv).surjective).mp hx
    rwa [show RingOfIntegers.mapRingEquiv g⁻¹.toRingEquiv (algebraMap (𝓞 H) (𝓞 L) x) = y from
      Subtype.ext <| by
        have hval := congrArg Subtype.val hyx; change g (y : L) = algebraMap H L (x : H) at hval
        change g⁻¹ (algebraMap H L (x : H)) = (y : L)
        rw [← hval, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]]

section Core

/-- Data bundled by the core layer-coinflation construction. -/
private structure CocycleData
    (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra H E] [IsScalarTower F H E]
    [IsGalois F E] (B₀ : Type) [AddCommGroup B₀] (repB : Representation ℤ (GalG F H) B₀) where
  γ₀ : H ≃ₐ[F] H
  T : LayerRefinement (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H))
    (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E))
  ψH : tateSplittingModule (globalClassFormation F)
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)) ⟶
    Rep.res (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom
      (globalSplittingModule F H)
  e_coinv : SplittingCoinvariants (globalClassFormation F) T ≃+
    (tateSplittingModule (globalClassFormation F)
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H))).V
  f_I : Rep.augmentationIdeal ℤ
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)).Gal ⟶
    Rep.res ((layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom.comp T.galHom)
      (Rep.of repB)
  Φ : globalSplittingModule F H ⟶ Rep.of repB

/-- Prop-level specification for `CocycleData` (`Prop` structure avoids `injEq`/`congr` bloat). -/
private structure CocycleSpec
    (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra H E] [IsScalarTower F H E]
    [IsGalois F E] (B₀ : Type) [AddCommGroup B₀] (repB : Representation ℤ (GalG F H) B₀)
    (κ_E : (E ≃ₐ[F] E) → B₀) (D : CocycleData F H E B₀ repB) : Prop where
  hγ₀ : (IsSepClosed.lift : H →ₐ[F] SeparableClosure F).comp (D.γ₀ : H →ₐ[F] H) =
    (IsSepClosed.lift : E →ₐ[F] SeparableClosure F).comp (IsScalarTower.toAlgHom F H E)
  hψH_inc : ∀ a, D.ψH.hom ((tateSplittingIncl (globalClassFormation F)
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H))).hom a) =
    (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom
      ((ideleClassRep F H).ρ D.γ₀⁻¹ (globalLayerClassEquiv F H a))
  hψH_proj : ∀ x, (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom
      (D.ψH.hom x) =
    (augIdealMap (k := ℤ)
      (layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F)).toMonoidHom).hom
      ((tateSplittingProj (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H))).hom x)
  he₂ : ∀ (g : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)).Gal)
      (v : (tateSplittingModule (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E))).V),
    D.e_coinv (Representation.Coinvariants.mk
        (Rep.res D.T.galHom.ker.subtype (tateSplittingModule (globalClassFormation F)
          (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)))).ρ
        ((tateSplittingModule (globalClassFormation F)
          (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E))).ρ g v)) =
      (tateSplittingModule (globalClassFormation F)
          (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H))).ρ (D.T.galHom g)
        (D.e_coinv (Representation.Coinvariants.mk
          (Rep.res D.T.galHom.ker.subtype (tateSplittingModule (globalClassFormation F)
            (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)))).ρ v))
  he₃ : ∀ (a : (globalFormation F).level
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).top)
      (w : SplittingCoinvariants (globalClassFormation F) D.T),
    ((splittingNormCoinvariantsToInvariants (globalClassFormation F) D.T) w).1 =
        (tateSplittingIncl (globalClassFormation F)
          (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E))).hom
          ((D.T.repHom (globalFormation F)).hom a) →
      D.e_coinv w = (tateSplittingIncl (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H))).hom a
  he₄ : ∀ v : (tateSplittingModule (globalClassFormation F)
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E))).V,
    (Rep.augmentationι ℤ (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)).Gal).hom
        ((tateSplittingProj (globalClassFormation F)
          (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H))).hom
        (D.e_coinv (Representation.Coinvariants.mk
          (Rep.res D.T.galHom.ker.subtype (tateSplittingModule (globalClassFormation F)
            (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)))).ρ v))) =
      MonoidAlgebra.mapDomainLinearMap ℤ ℤ D.T.galHom
        ((Rep.augmentationι ℤ (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)).Gal).hom
          ((tateSplittingProj (globalClassFormation F)
            (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E))).hom v))
  hf_I_univ : ∀ g : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)).Gal,
    D.f_I.hom (univCocycleOne
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)).Gal g) =
      κ_E (layerGalEquiv (IsSepClosed.lift : E →ₐ[F] SeparableClosure F) g)
  hΦ_proj : ∀ y, ∃ v : (tateSplittingModule (globalClassFormation F)
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E))).V,
    D.Φ.hom y = D.f_I.hom ((tateSplittingProj (globalClassFormation F)
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E))).hom v)
  hΦ_coinf : ∀ v : (tateSplittingModule (globalClassFormation F)
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E))).V,
    D.Φ.hom (D.ψH.hom (D.e_coinv (Representation.Coinvariants.mk
        (Rep.res D.T.galHom.ker.subtype (tateSplittingModule (globalClassFormation F)
          (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)))).ρ v))) =
      D.f_I.hom ((tateSplittingProj (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E))).hom v)
  hΦ_lift : ∀ σ : E ≃ₐ[F] E, ∃ y : (globalSplittingModule F H).V,
    D.Φ.hom y = κ_E σ ∧
    (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom y =
      univCocycleOne (GalG F H) (AlgEquiv.restrictNormalHom H σ)
  hΦ_norm : ∀ d : IdeleClassGroup (𝓞 E) E,
    D.Φ.hom ((Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom
      (Additive.ofMul (ideleClassNormMap H E d))) = 0

private theorem buildCocycleCore
    (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra H E] [IsScalarTower F H E]
    [IsGalois F E] (B₀ : Type) [AddCommGroup B₀] (repB : Representation ℤ (GalG F H) B₀)
    (κ_E : (E ≃ₐ[F] E) → B₀)
    (hκ_E : ∀ σ τ : E ≃ₐ[F] E,
      κ_E (σ * τ) = κ_E σ + repB (AlgEquiv.restrictNormalHom H σ) (κ_E τ)) :
    ∃ D : CocycleData F H E B₀ repB, CocycleSpec F H E B₀ repB κ_E D := by
  classical
  have : IsGalois H E := IsGalois.tower_top_of_isGalois F H E
  let ιH : H →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let ιE : E →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let ιH' : H →ₐ[F] SeparableClosure F := ιE.comp (IsScalarTower.toAlgHom F H E)
  obtain ⟨γ₀, hγ₀⟩ := AlgHom.exists_comp_eq_of_normal ιH ιH'
  let cf := globalClassFormation F
  let old := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H)
  let new := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)
  have htop_le : new.top ≤ old.top := by
    change new.top.toSubgroup ≤ old.top.toSubgroup
    rw [NormalLayer.top_ofOpenNormal, NormalLayer.top_ofOpenNormal,
      fixingOpenNormalSubgroup_toSubgroup ιE, fixingOpenNormalSubgroup_toSubgroup ιH']
    exact IntermediateField.fixingSubgroup_antitone
      (by rintro _ ⟨h, rfl⟩; exact ⟨algebraMap H E h, rfl⟩)
  let T : LayerRefinement old new :=
    ⟨(NormalLayer.ground_ofOpenNormal _).trans (NormalLayer.ground_ofOpenNormal _).symm, htop_le⟩
  let eG : old.Gal ≃* GalG F H := layerGalEquiv ιH
  let eE : new.Gal ≃* (E ≃ₐ[F] E) := layerGalEquiv ιE
  have heG_gal := rwCocycle_galHom_eq F H E T γ₀ hγ₀
  let eclsH : Rep.res eG.symm.toMonoidHom (old.rep (globalFormation F)) ⟶ ideleClassRep F H :=
    Rep.ofHom ⟨(globalLayerClassEquiv F H).toLinearMap, fun g ↦ LinearMap.ext fun x ↦ by
      have h := LinearMap.congr_fun (globalLayerClassEquiv_ρ F H (eG.symm g)) x
      rwa [MulEquiv.apply_symm_apply] at h⟩
  let actγ : ideleClassRep F H ⟶ ideleClassRep F H :=
    Rep.ofHom ⟨(ideleClassRep F H).ρ γ₀⁻¹, fun g ↦ LinearMap.ext fun a ↦ by
      change ((ideleClassRep F H).ρ γ₀⁻¹ * (ideleClassRep F H).ρ g) a =
        ((ideleClassRep F H).ρ g * (ideleClassRep F H).ρ γ₀⁻¹) a
      rw [← map_mul, ← map_mul, (inferInstance : IsAbelianGalois F H).is_comm.comm γ₀⁻¹ g]⟩
  let eclsH' := eclsH ≫ actγ
  have hfundH' : groupCohomology.map eG.symm.toMonoidHom eclsH' 2 (cf.fundamentalClass old) =
      globalFundamentalClass F H := by
    have h1 := tateCoinf_globalFund_eq F H
    change groupCohomology.map eG.symm.toMonoidHom (eclsH ≫ actγ) 2 (cf.fundamentalClass old) = _
    rw [show groupCohomology.map eG.symm.toMonoidHom (eclsH ≫ actγ) 2 =
        groupCohomology.map eG.symm.toMonoidHom eclsH 2 ≫
          groupCohomology.map (MonoidHom.id _) actγ 2 from by
      rw [← groupCohomology.map_comp]; exact groupCohomology.map_congr (by ext; rfl) (by ext x; rfl) 2]
    rw [ModuleCat.comp_apply]; erw [h1]
    exact tateCoinf_H2_map_rho_central (ideleClassRep F H) γ₀⁻¹
      (fun g ↦ (inferInstance : IsAbelianGalois F H).is_comm.comm γ₀⁻¹ g) _
  have hρbij : Function.Bijective ((ideleClassRep F H).ρ γ₀⁻¹) :=
    Function.bijective_iff_has_inverse.2 ⟨(ideleClassRep F H).ρ γ₀,
      fun x ↦ by rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl,
      fun x ↦ by rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl⟩
  obtain ⟨ψH, hψH_bij, hψH_inc, hψH_proj⟩ := tateCoinfSplittingEquivOfIso eG.symm eclsH'
    (hρbij.comp (globalLayerClassEquiv F H).bijective) (cf.fundamentalClass old)
    (globalFundamentalClass F H) hfundH'
  let e_ψH := AddEquiv.ofBijective ψH.hom hψH_bij
  obtain ⟨e_coinv, he₁, he₂, he₃, he₄⟩ := exists_coinflation_splittingEquiv_strong cf T
  let B_N : Rep ℤ new.Gal := Rep.res (eG.toMonoidHom.comp T.galHom) (Rep.of repB)
  let z_cocycle : groupCohomology.cocycles₁ B_N :=
    ⟨fun g ↦ κ_E (eE g), (groupCohomology.mem_cocycles₁_iff _).2 fun g₁ g₂ ↦ by
      change κ_E (eE (g₁ * g₂)) = repB (eG (T.galHom g₁)) (κ_E (eE g₂)) + κ_E (eE g₁)
      rw [map_mul, hκ_E, heG_gal g₁, add_comm]⟩
  let f_I : Rep.augmentationIdeal ℤ new.Gal ⟶ B_N :=
    (AddEquiv.ofBijective (homAugmentationIdealToCocycles₁ B_N)
      (homAugmentationIdealToCocycles₁_bijective B_N)).symm z_cocycle
  have hf_I_univ (g : new.Gal) : f_I.hom (univCocycleOne new.Gal g) = κ_E (eE g) :=
    congrArg (fun z : groupCohomology.cocycles₁ B_N ↦ z.1 g)
      ((AddEquiv.ofBijective _ (homAugmentationIdealToCocycles₁_bijective B_N)).apply_symm_apply z_cocycle)
  let f_coinv : AugIdealCoinvariants T →+ B₀ := QuotientAddGroup.lift
    (Representation.Coinvariants.ker
      (Rep.res T.galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ).toAddSubgroup
    f_I.hom.toAddMonoidHom fun x hx ↦ coinvariantsKer_augIdeal_le T.galHom.ker
      f_I.hom.toAddMonoidHom (fun n hn v ↦ by
        change f_I.hom ((Rep.augmentationIdeal ℤ new.Gal).ρ n v) = f_I.hom v
        rw [Rep.hom_comm_apply]
        change (Rep.of repB).ρ (eG (T.galHom n)) (f_I.hom v) = f_I.hom v
        rw [MonoidHom.mem_ker.1 hn, map_one, map_one]; rfl) hx
  have hf_mk (z : (Rep.augmentationIdeal ℤ new.Gal).V) :
      f_coinv (Representation.Coinvariants.mk _ z) = f_I.hom z := by
    simp only [f_coinv, Representation.Coinvariants.mk]; erw [QuotientAddGroup.lift_mk']
  let Φ_add : (globalSplittingModule F H).V →+ B₀ :=
    f_coinv.comp ((splittingCoinvProj cf T).comp
      (e_coinv.symm.toAddMonoidHom.comp e_ψH.symm.toAddMonoidHom))
  have hΦ_equiv (γ : GalG F H) (y : (globalSplittingModule F H).V) :
      Φ_add ((globalSplittingModule F H).ρ γ y) = (Rep.of repB).ρ γ (Φ_add y) := by
    obtain ⟨g, hg⟩ := T.galHom_surjective (eG.symm γ)
    have hγ : eG (T.galHom g) = γ := by rw [hg, eG.apply_symm_apply]
    have h1 : e_ψH.symm ((globalSplittingModule F H).ρ γ y) =
        (tateSplittingModule cf old).ρ (T.galHom g) (e_ψH.symm y) :=
      e_ψH.injective (by
        simp only [e_ψH, AddEquiv.apply_symm_apply]
        exact ((Rep.hom_comm_apply ψH (T.galHom g) _).trans
          (by simp [hg]; exact congrArg _ (e_ψH.apply_symm_apply y))).symm)
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (e_coinv.symm (e_ψH.symm y))
    have h2 : e_coinv.symm ((tateSplittingModule cf old).ρ (T.galHom g) (e_ψH.symm y)) =
        Representation.Coinvariants.mk _ ((tateSplittingModule cf new).ρ g v) :=
      e_coinv.injective (by
        rw [e_coinv.apply_symm_apply, he₂]
        change _ = (tateSplittingModule cf old).ρ _ (e_coinv (Submodule.Quotient.mk v))
        rw [hv, e_coinv.apply_symm_apply])
    change f_coinv (splittingCoinvProj cf T (e_coinv.symm (e_ψH.symm ((globalSplittingModule F H).ρ γ y)))) = _
    rw [h1, h2, splittingCoinvProj_mk, hf_mk, Rep.hom_comm_apply]; erw [Rep.hom_comm_apply f_I]
    change (Rep.of repB).ρ (eG (T.galHom g)) (f_I.hom ((tateSplittingProj cf new).hom v)) = _
    rw [hγ]; congr 1; change _ = f_coinv (splittingCoinvProj cf T (e_coinv.symm (e_ψH.symm y)))
    rw [← hv, show Submodule.Quotient.mk v = Representation.Coinvariants.mk _ v from rfl,
      splittingCoinvProj_mk, hf_mk]
  let Φ : globalSplittingModule F H ⟶ Rep.of repB := rwMkRepHomOfAddHom _ _ Φ_add hΦ_equiv
  have hΦ_proj (y : (globalSplittingModule F H).V) :
      ∃ v : (tateSplittingModule cf new).V,
        Φ_add y = f_I.hom ((tateSplittingProj cf new).hom v) := by
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk'_surjective _ (e_coinv.symm (e_ψH.symm y))
    refine ⟨v, ?_⟩
    change f_coinv (splittingCoinvProj cf T (e_coinv.symm (e_ψH.symm y))) = _
    rw [← show Representation.Coinvariants.mk _ v = e_coinv.symm (e_ψH.symm y) from hv,
      splittingCoinvProj_mk, hf_mk]
  have hΦ_coinf (v : (tateSplittingModule cf new).V) :
      Φ_add (ψH.hom (e_coinv (Representation.Coinvariants.mk _ v))) =
        f_I.hom ((tateSplittingProj cf new).hom v) := by
    change f_coinv (splittingCoinvProj cf T (e_coinv.symm (e_ψH.symm
      (e_ψH (e_coinv (Representation.Coinvariants.mk _ v)))))) = _
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, splittingCoinvProj_mk, hf_mk]
  have hΦ_lift (σ : E ≃ₐ[F] E) : ∃ y : (globalSplittingModule F H).V,
      Φ.hom y = κ_E σ ∧
      (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom y =
        univCocycleOne (GalG F H) (AlgEquiv.restrictNormalHom H σ) := by
    let g := eE.symm σ
    obtain ⟨v, hv⟩ := (Rep.epi_iff_surjective _).1 (tateSplittingModule_shortExact cf new).epi_g
      (univCocycleOne new.Gal g)
    have hpz : (tateSplittingProj cf old).hom (e_coinv (Representation.Coinvariants.mk _ v)) =
        univCocycleOne old.Gal (T.galHom g) :=
      TauCeti.AugmentationIdeal.augmentationι_injective ℤ old.Gal (by
        rw [he₄, hv, univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub, map_sub,
          MonoidAlgebra.mapDomainLinearMap_single, MonoidAlgebra.mapDomainLinearMap_single,
          map_one, univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub])
    have hglob_se : (ShortComplex.mk
        (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
        (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H))
        (Rep.splittingModuleIncl_comp_splittingModuleProj _ _)).ShortExact := by
      simpa [Rep.splittingModuleSES_def] using
        Rep.splittingModuleSES_shortExact (ideleClassRep F H) (globalFundamentalClass F H)
    obtain ⟨y₀, hy₀⟩ := (Rep.epi_iff_surjective _).1 hglob_se.epi_g
      (univCocycleOne (GalG F H) (AlgEquiv.restrictNormalHom H σ))
    have hdiff_p : (tateSplittingProj cf old).hom
        (e_coinv (Representation.Coinvariants.mk _ v) - e_ψH.symm y₀) = 0 := by
      rw [map_sub, hpz, sub_eq_zero]
      apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ old.Gal
      apply MonoidAlgebra.mapDomain_injective (R := ℤ)
        (f := (eG.symm.symm.toMonoidHom : old.Gal → GalG F H)) (fun a b h ↦ eG.injective h)
      have hpr : (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom
          (ψH.hom (e_ψH.symm y₀)) =
          (augIdealMap (k := ℤ) eG.symm.symm.toMonoidHom).hom
            ((tateSplittingProj cf old).hom (e_ψH.symm y₀)) := hψH_proj _
      have hψy : ψH.hom (e_ψH.symm y₀) = y₀ := e_ψH.apply_symm_apply y₀
      rw [hψy, hy₀] at hpr
      have h2 := congrArg (Rep.augmentationι ℤ (GalG F H)).hom hpr
      rw [tateCoinf_augIdealMap_apply] at h2
      rw [← h2, univCocycleOne, univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub,
        TauCeti.AugmentationIdeal.ι_singleSub, rwCocycle_mapDomain_single_sub_single]
      congr 2; change eG (T.galHom g) = _
      rw [heG_gal, show eE g = σ from eE.apply_symm_apply _]
    obtain ⟨a, ha⟩ := ((Rep.exact_iff_function_exact _).1
      (tateSplittingModule_shortExact cf old).exact _).1 hdiff_p
    let y_V : (globalSplittingModule F H).V :=
      y₀ + (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom (eclsH'.hom a)
    have hy_V : e_ψH.symm y_V = e_coinv (Representation.Coinvariants.mk _ v) := by
      rw [AddEquiv.symm_apply_eq]
      have h1 : e_ψH ((tateSplittingIncl cf old).hom a) =
          (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom
            (eclsH'.hom a) := hψH_inc a
      have h2 : (tateSplittingIncl cf old).hom a =
          e_coinv (Representation.Coinvariants.mk _ v) - e_ψH.symm y₀ := ha
      rw [h2, map_sub, AddEquiv.apply_symm_apply] at h1
      show y₀ + _ = _; rw [← h1]; abel
    refine ⟨y_V, ?_, ?_⟩
    · change f_coinv (splittingCoinvProj cf T (e_coinv.symm (e_ψH.symm y_V))) = κ_E σ
      rw [hy_V, e_coinv.symm_apply_apply, splittingCoinvProj_mk, hf_mk]
      change f_I.hom ((tateSplittingProj cf new).hom v) = κ_E σ
      rw [hv, hf_I_univ, show eE g = σ from eE.apply_symm_apply _]
    · dsimp only [y_V]
      rw [map_add, ← ConcreteCategory.comp_apply, Rep.splittingModuleIncl_comp_splittingModuleProj]
      simp [hy₀]
  have hΦ_norm (d : IdeleClassGroup (𝓞 E) E) :
      Φ.hom ((Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom
        (Additive.ofMul (ideleClassNormMap H E d))) = 0 := by
    let c := ideleClassNormMap H E d
    let : Fintype T.galHom.ker := Fintype.ofFinite _
    let toGalEH (n : T.galHom.ker) : E ≃ₐ[H] E :=
      { (eE n.1 : E ≃ₐ[F] E) with
        commutes' := fun h ↦ by
          have h1 := AlgEquiv.restrictNormal_commutes (eE n.1) H h
          rw [show (eE n.1).restrictNormal H = 1 from by
            change AlgEquiv.restrictNormalHom H (eE n.1) = 1
            rw [← heG_gal, MonoidHom.mem_ker.1 n.2, map_one]] at h1
          exact h1.symm }
    have hbij : Function.Bijective toGalEH :=
      ⟨fun n m hnm ↦ Subtype.ext (eE.injective (AlgEquiv.ext fun z ↦ DFunLike.congr_fun hnm z)),
       fun σ ↦
        ⟨⟨eE.symm (AlgEquiv.restrictScalars F σ), MonoidHom.mem_ker.2 (eG.injective (by
          rw [heG_gal, MulEquiv.apply_symm_apply, rwCoinf_restrictNormalHom_restrictScalars, map_one]))⟩,
          AlgEquiv.ext fun z ↦ by
            change (eE (eE.symm (AlgEquiv.restrictScalars F σ))) z = _
            rw [MulEquiv.apply_symm_apply]; rfl⟩⟩
    have hρρ (x : (ideleClassRep F H).V) :
        (ideleClassRep F H).ρ γ₀⁻¹ ((ideleClassRep F H).ρ γ₀ x) = x := by
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
    let a_old : (old.rep (globalFormation F)).V :=
      (globalLayerClassEquiv F H).symm ((ideleClassRep F H).ρ γ₀ (Additive.ofMul c))
    have ha_old : eclsH'.hom a_old = Additive.ofMul c := by
      change (ideleClassRep F H).ρ γ₀⁻¹ (globalLayerClassEquiv F H a_old) = _
      rw [LinearEquiv.apply_symm_apply]; exact hρρ _
    let b : (new.rep (globalFormation F)).V := (globalLayerClassEquiv F E).symm (Additive.ofMul d)
    have hrep : (T.repHom (globalFormation F)).hom a_old =
        ∑ n : T.galHom.ker, (new.rep (globalFormation F)).ρ n.1 b := by
      apply (globalLayerClassEquiv F E).injective
      rw [rwCocycle_layerClass_ext F H E γ₀ hγ₀ T a_old, map_sum, LinearEquiv.apply_symm_apply]
      erw [hρρ]; show Additive.ofMul (ideleClassExtension H E c) = _
      have hterm (n : T.galHom.ker) :
          globalLayerClassEquiv F E ((new.rep (globalFormation F)).ρ n.1 b) =
            Additive.ofMul (ideleClassEquiv (eE n.1).toRingEquiv d) := by
        have h1 := LinearMap.congr_fun (globalLayerClassEquiv_ρ F E n.1) b
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] at h1; rw [h1]
        change (ideleClassRep F E).ρ _
          (globalLayerClassEquiv F E ((globalLayerClassEquiv F E).symm (Additive.ofMul d))) = _
        erw [LinearEquiv.apply_symm_apply]; exact tateCoinf_ideleClassRep_ρ_apply _ _
      have key : ideleClassExtension H E c =
          ∏ n : T.galHom.ker, ideleClassEquiv (eE n.1).toRingEquiv d := by
        dsimp only [c]; induction d using QuotientGroup.induction_on with | H x =>
        exact (ideleClassExtension_ideleClassNormMap (K := H) (L := E) x).trans
          (Fintype.prod_bijective toGalEH hbij
            (fun n ↦ ideleClassEquiv (eE n.1).toRingEquiv (x : IdeleClassGroup (𝓞 E) E)) _
            (fun n ↦ by
              rw [ideleClassEquiv_mk]
              exact congrArg _ (Units.ext (adeleGaloisAction_apply H E (toGalEH n) x).symm))).symm
      rw [Finset.sum_congr rfl fun n _ ↦ hterm n, key]; exact rwCocycle_ofMul_prod _ _
    let w : SplittingCoinvariants cf T :=
      Representation.Coinvariants.mk _ ((tateSplittingIncl cf new).hom b)
    have hw : ((splittingNormCoinvariantsToInvariants cf T) w).1 =
        (tateSplittingIncl cf new).hom ((T.repHom (globalFormation F)).hom a_old) := by
      have hval : ((splittingNormCoinvariantsToInvariants cf T) w).1 =
          (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).ρ.norm
            ((tateSplittingIncl cf new).hom b) := by
        simp only [w, splittingNormCoinvariantsToInvariants, Representation.Coinvariants.mk]
        erw [QuotientAddGroup.lift_mk']; convert rfl
      rw [hval, hrep, map_sum, Representation.norm, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun n _ ↦ (Rep.hom_comm_apply (tateSplittingIncl cf new) n.1 b).symm
    have he_ψ : e_ψH.symm ((Rep.splittingModuleIncl (ideleClassRep F H)
        (globalFundamentalClass F H)).hom (Additive.ofMul c)) =
        (tateSplittingIncl cf old).hom a_old := by
      rw [AddEquiv.symm_apply_eq]; exact ((hψH_inc a_old).trans (congrArg _ ha_old)).symm
    rw [rwMkRepHomOfAddHom_apply]
    change f_coinv (splittingCoinvProj cf T (e_coinv.symm (e_ψH.symm _))) = 0
    rw [he_ψ, ← he₃ a_old w hw, AddEquiv.symm_apply_apply]; dsimp only [w]
    rw [splittingCoinvProj_mk]
    change f_coinv (Representation.Coinvariants.mk _
      ((tateSplittingProj cf new).hom ((tateSplittingIncl cf new).hom b))) = 0
    rw [← ConcreteCategory.comp_apply, tateSplittingIncl_comp_proj]; exact map_zero _
  exact ⟨⟨γ₀, T, ψH, e_coinv, f_I, Φ⟩,
    ⟨hγ₀, hψH_inc, hψH_proj, he₂, he₃, he₄, hf_I_univ, hΦ_proj, hΦ_coinf, hΦ_lift, hΦ_norm⟩⟩

end Core

section PlaceChoiceCocycle

/-- **Finite class-formation duality on `𝔒_H` (DKSW Thm 5.1, BS2 Lemma 3.3)** with arbitrary
`Additive (Group.Abelianization (L ≃ₐ[H] L)) →+ N` agreeing with `κ` on `Gal(L/H)`. -/
theorem exists_splittingHom_for_placeChoice_aux
    (C : PlaceChoice F H)
    (N : Type) [AddCommGroup N] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) N]
    (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra H L] [IsScalarTower F H L]
    [IsGalois F L] (κ : (L ≃ₐ[F] L) → N)
    (hκ : ∀ σ τ : L ≃ₐ[F] L, κ (σ * τ) =
      κ σ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) • κ τ)
    (φ : Additive (Group.Abelianization (L ≃ₐ[H] L)) →+ N)
    (hφ : ∀ τ : L ≃ₐ[H] L,
      φ (Additive.ofMul (Group.Abelianization.of τ)) = κ (AlgEquiv.restrictScalars F τ)) :
    letI : IsGalois H L := IsGalois.tower_top_of_isGalois F H L
    let ι : L →ₐ[H] SeparableClosure H := IsSepClosed.lift
    ∃ f : (globalSplittingModule F H).ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)] N,
      LinearMap.range f = Submodule.span (MonoidAlgebra ℤ (GalG F H)) (Set.range κ) ∧
      (∀ σ : L ≃ₐ[F] L, ∃ y : (globalSplittingModule F H).ρ.asModule,
        f y = κ σ ∧
        splittingToGroupRing F H y =
          MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) -
            MonoidAlgebra.single (1 : GalG F H) (1 : ℤ)) ∧
      (∀ c : IdeleClassGroup (𝓞 H) H,
        φ (globalArtinMap H L ι c) = 0 →
        f (repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
          ((ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul c))) = 0) ∧
      (∀ (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 L)) [Q.IsPrime]
          [Q.LiesOver (C.wFin v).1.asIdeal],
        letI : (C.wFin v).1.asIdeal.LiesOver v.asIdeal := (C.wFin v).2
        ∃ c_v : IdeleClassGroup (𝓞 H) H,
          let n_v : N := f (repHomAsLinear
            (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
            ((ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul c_v)))
          ∀ x' : N,
            (∀ g : L ≃ₐ[F] L, IsInDecompGroup g Q →
              κ g = MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ) • x' - x') →
            ∀ x : (localSplittingModule (F := F) (H := H) v (C.wFin v).1).V,
              let y : (globalSplittingModule F H).ρ.asModule :=
                (globalSplittingModule F H).ρ.asModuleEquiv.symm ((C.ψ v).hom x)
              f y = splittingToGroupRing F H y • (x' + n_v)) := by
  classical
  intro ι
  have hκ1 : κ 1 = 0 := by
    have h := hκ 1 1
    rw [mul_one, map_one, ← MonoidAlgebra.one_def, one_smul] at h
    exact left_eq_add.mp h
  have hκ_inv (σ : L ≃ₐ[F] L) :
      κ σ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) • κ σ⁻¹ = 0 := by
    rw [← hκ σ σ⁻¹, mul_inv_cancel, hκ1]
  let M_sub : Subgroup (L ≃ₐ[F] L) :=
    { carrier := { g | AlgEquiv.restrictNormalHom H g = 1 ∧ κ g = 0 }
      one_mem' := ⟨map_one _, hκ1⟩
      mul_mem' := fun {a b} ha hb ↦
        ⟨by rw [map_mul, ha.1, hb.1, mul_one],
         by rw [hκ, ha.1, ha.2, hb.2, ← MonoidAlgebra.one_def, one_smul, add_zero]⟩
      inv_mem' := fun {a} ha ↦
        ⟨by rw [map_inv, ha.1, inv_one],
         by have h := hκ_inv a; rw [ha.1, ha.2, ← MonoidAlgebra.one_def, one_smul, zero_add] at h; exact h⟩ }
  have hM_norm : M_sub.Normal := ⟨fun τ hτ σ ↦ ⟨by simp [hτ.1], by
    rw [mul_assoc, hκ, hκ, hτ.1, ← MonoidAlgebra.one_def, one_smul, hτ.2, zero_add, ← hκ,
      mul_inv_cancel, hκ1]⟩⟩
  let E := IntermediateField.fixedField M_sub
  have : IsGalois F E := IsGalois.of_fixedField_normal_subgroup M_sub
  have : NumberField E := .of_module_finite F E
  let hH_alg : H →+* E :=
    { toFun := fun h ↦ ⟨algebraMap H L h, fun ⟨τ, hτ⟩ ↦
        (AlgEquiv.restrictNormal_commutes τ H h).symm.trans
          (by rw [show τ.restrictNormal H = 1 from hτ.1]; rfl)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  let : Algebra H E := hH_alg.toAlgebra
  have : IsScalarTower F H E :=
    IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext (IsScalarTower.algebraMap_apply F H L x)
  have : IsScalarTower H E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let resE := AlgEquiv.restrictNormalHom (F := F) (K₁ := L) E
  have hsurjE : Function.Surjective resE := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := E) L
  have hresE_ker : resE.ker = M_sub := by
    rw [IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
  have hresH := rwCocycle_restrictNormal_restrictNormal F H L E
  let κ_E (σ : E ≃ₐ[F] E) : N := κ (Function.surjInv hsurjE σ)
  have hκ_E_res (g : L ≃ₐ[F] L) : κ_E (resE g) = κ g := by
    let g₀ := Function.surjInv hsurjE (resE g)
    have hmem : g₀⁻¹ * g ∈ M_sub :=
      hresE_ker ▸ by simp [g₀, resE, MonoidHom.mem_ker, Function.surjInv_eq hsurjE]
    calc κ g₀ = κ g₀ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g₀) (1 : ℤ) • κ (g₀⁻¹ * g) := by
          rw [hmem.2, smul_zero, add_zero]
      _ = κ (g₀ * (g₀⁻¹ * g)) := (hκ g₀ _).symm
      _ = κ g := by rw [mul_inv_cancel_left]
  have hκ_E (σ τ : E ≃ₐ[F] E) :
      κ_E (σ * τ) = κ_E σ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) • κ_E τ := by
    obtain ⟨g, rfl⟩ := hsurjE σ; obtain ⟨h, rfl⟩ := hsurjE τ
    rw [← map_mul, hκ_E_res, hκ_E_res, hκ_E_res, hκ, hresH]
  let repN := repOfModuleAction (GalG F H) N
  obtain ⟨core, hcore⟩ := buildCocycleCore F H E N repN κ_E hκ_E
  let eN_lin := repOfModuleAsLinear (GalG F H) N
  let f : (globalSplittingModule F H).ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)] N :=
    eN_lin.toLinearMap ∘ₗ repHomAsLinear core.Φ
  have hf_apply (y : (globalSplittingModule F H).V) :
      f ((globalSplittingModule F H).ρ.asModuleEquiv.symm y) = core.Φ.hom y := by
    change (Rep.of repN).ρ.asModuleEquiv
      (repHomAsLinear core.Φ ((globalSplittingModule F H).ρ.asModuleEquiv.symm y)) = _
    rw [repHomAsLinear_apply, LinearEquiv.apply_symm_apply]
  have hf_cond2 : ∀ σ : L ≃ₐ[F] L, ∃ y : (globalSplittingModule F H).ρ.asModule,
      f y = κ σ ∧
      splittingToGroupRing F H y =
        MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) -
          MonoidAlgebra.single (1 : GalG F H) (1 : ℤ) := fun σ ↦ by
    obtain ⟨y_V, hy_κ, hy_proj⟩ := hcore.hΦ_lift (resE σ)
    refine ⟨(globalSplittingModule F H).ρ.asModuleEquiv.symm y_V, ?_, ?_⟩
    · rw [hf_apply, hy_κ, hκ_E_res]
    · change leftRegularAsModuleEquiv (GalG F H) (repHomAsLinear _ _) = _
      rw [leftRegularAsModuleEquiv_apply, repHomAsLinear_apply, LinearEquiv.apply_symm_apply]
      change (Rep.augmentationι ℤ (GalG F H)).hom
        ((Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom y_V) = _
      rw [hy_proj, univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub, hresH]
  refine ⟨f, le_antisymm ?_ ?_, hf_cond2, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨y_V, rfl⟩ := (globalSplittingModule F H).ρ.asModuleEquiv.symm.surjective y
    rw [hf_apply]
    obtain ⟨v, hv⟩ := hcore.hΦ_proj y_V
    rw [hv, rwCocycle_augIdeal_eq_sum_univCocycleOne ((tateSplittingProj (globalClassFormation F) _).hom v),
      Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun g _ ↦ ?_
    rw [map_zsmul, hcore.hf_I_univ]
    obtain ⟨σ, hσ⟩ := hsurjE (layerGalEquiv (IsSepClosed.lift : E →ₐ[F] SeparableClosure F) g)
    exact zsmul_mem (Submodule.subset_span (show κ_E (layerGalEquiv (IsSepClosed.lift : E →ₐ[F] SeparableClosure F) g) ∈ Set.range κ from ⟨σ, by rw [← hκ_E_res, hσ]⟩)) _
  · rw [Submodule.span_le]
    rintro _ ⟨σ, rfl⟩
    obtain ⟨y, hy, _⟩ := hf_cond2 σ
    exact LinearMap.mem_range.2 ⟨y, hy⟩
  · intro c hc
    have : IsGalois H L := IsGalois.tower_top_of_isGalois F H L
    have : IsGalois H E := IsGalois.tower_top_of_isGalois F H E
    obtain ⟨τ, hτ⟩ := QuotientGroup.mk'_surjective (commutator (L ≃ₐ[H] L))
      (Additive.toMul (globalArtinMap H L ι c))
    have hτ' : Additive.ofMul (Group.Abelianization.of τ) = globalArtinMap H L ι c :=
      congrArg Additive.ofMul hτ
    have hres1 : AlgEquiv.restrictNormalHom H (AlgEquiv.restrictScalars F τ) = 1 := by
      ext x; apply (algebraMap H L).injective
      exact (AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars F τ) H x).trans (τ.commutes x)
    have hτ0 : κ (AlgEquiv.restrictScalars F τ) = 0 := by
      have h1 := hc; rw [← hτ', hφ] at h1; exact h1
    have hfres : (IsScalarTower.toAlgHom H E L).restrictNormalHom τ = 1 := by
      ext z
      change (IsScalarTower.toAlgHom H E L) (((IsScalarTower.toAlgHom H E L).restrictNormalHom τ) z) =
        (z : L)
      rw [AlgHom.restrictNormalHom_commutes]
      exact z.2 ⟨_, ⟨hres1, hτ0⟩⟩
    have hc_E : globalArtinMap H E (ι.comp (IsScalarTower.toAlgHom H E L)) c = 0 := by
      rw [← globalArtinMap_comp H L (IsScalarTower.toAlgHom H E L) ι]
      change (MonoidHom.toAdditive (Group.Abelianization.map
          (IsScalarTower.toAlgHom H E L).restrictNormalHom)) (globalArtinMap H L ι c) = 0
      rw [← hτ', MonoidHom.toAdditive_apply_apply, toMul_ofMul, Group.Abelianization.map_of,
        hfres, map_one, ofMul_one]
    obtain ⟨d, hd⟩ := (globalArtinMap_eq_zero_iff H E _ c).1 hc_E
    have hinc_eq : repHomAsLinear
        (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
        ((ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul c)) =
        (globalSplittingModule F H).ρ.asModuleEquiv.symm
          ((Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom
            (Additive.ofMul c)) := by
      change (globalSplittingModule F H).ρ.asModuleEquiv.symm
          ((Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom
            ((ideleClassRep F H).ρ.asModuleEquiv ((ideleClassRep F H).ρ.asModuleEquiv.symm _))) = _
      exact congrArg (fun t ↦ (globalSplittingModule F H).ρ.asModuleEquiv.symm
        ((Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom t))
        ((ideleClassRep F H).ρ.asModuleEquiv.apply_symm_apply _)
    rw [hinc_eq, hf_apply, ← hd]
    exact hcore.hΦ_norm d
  · have hf_b (v : (tateSplittingModule (globalClassFormation F)
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E))).V) :
        f ((globalSplittingModule F H).ρ.asModuleEquiv.symm
          (core.ψH.hom (core.e_coinv (Representation.Coinvariants.mk _ v)))) =
        core.f_I.hom ((tateSplittingProj (globalClassFormation F) _).hom v) := by
      rw [hf_apply, hcore.hΦ_coinf]
    have hΦ (g : L ≃ₐ[F] L) :
        core.f_I.hom (univCocycleOne _
          ((layerGalEquiv (IsSepClosed.lift : E →ₐ[F] SeparableClosure F)).symm (resE g))) = κ g :=
      (hcore.hf_I_univ _).trans (by rw [MulEquiv.apply_symm_apply, hκ_E_res])
    exact rwCocycle_localCoboundary F H L C N κ E core.T core.γ₀ hcore.hγ₀ core.ψH
      hcore.hψH_inc hcore.hψH_proj core.e_coinv hcore.he₂ hcore.he₃ hcore.he₄
      core.f_I.hom.toAddMonoidHom hΦ f hf_b

/-- **Finite class-formation duality on `𝔒_H` (DKSW Thm 5.1, BS2 Lemma 3.3)**: every `1`-cocycle
`κ : Gal(L/F) → N` induces `f : 𝔒_H →ₗ[ℤ[G]] N` with `range f = span(range κ)`, killing idele
classes in `ker(cocycleOnAbelianization ∘ globalArtinMap)`, and matching local coboundary
conditions on `C.ψ v` up to a global idele class `c_v ∈ C_H`. -/
theorem exists_splittingHom_for_placeChoice
    (C : PlaceChoice F H)
    (N : Type) [AddCommGroup N] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) N]
    (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra H L] [IsScalarTower F H L]
    [IsGalois F L] (κ : (L ≃ₐ[F] L) → N)
    (hκ : ∀ σ τ : L ≃ₐ[F] L, κ (σ * τ) =
      κ σ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) • κ τ)
    (φ : Additive (Group.Abelianization (L ≃ₐ[H] L)) →+ N)
    (hφ : ∀ τ : L ≃ₐ[H] L,
      φ (Additive.ofMul (Group.Abelianization.of τ)) = κ (AlgEquiv.restrictScalars F τ)) :
    letI : IsGalois H L := IsGalois.tower_top_of_isGalois F H L
    let ι : L →ₐ[H] SeparableClosure H := IsSepClosed.lift
    ∃ f : (globalSplittingModule F H).ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)] N,
      LinearMap.range f = Submodule.span (MonoidAlgebra ℤ (GalG F H)) (Set.range κ) ∧
      (∀ σ : L ≃ₐ[F] L, ∃ y : (globalSplittingModule F H).ρ.asModule,
        f y = κ σ ∧
        splittingToGroupRing F H y =
          MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) -
            MonoidAlgebra.single (1 : GalG F H) (1 : ℤ)) ∧
      (∀ c : IdeleClassGroup (𝓞 H) H,
        φ (globalArtinMap H L ι c) = 0 →
        f (repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
          ((ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul c))) = 0) ∧
      (∀ (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 L)) [Q.IsPrime]
          [Q.LiesOver (C.wFin v).1.asIdeal],
        letI : (C.wFin v).1.asIdeal.LiesOver v.asIdeal := (C.wFin v).2
        ∃ c_v : IdeleClassGroup (𝓞 H) H,
          let n_v : N := f (repHomAsLinear
            (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
            ((ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul c_v)))
          ∀ x' : N,
            (∀ g : L ≃ₐ[F] L, IsInDecompGroup g Q →
              κ g = MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ) • x' - x') →
            ∀ x : (localSplittingModule (F := F) (H := H) v (C.wFin v).1).V,
              let y : (globalSplittingModule F H).ρ.asModule :=
                (globalSplittingModule F H).ρ.asModuleEquiv.symm ((C.ψ v).hom x)
              f y = splittingToGroupRing F H y • (x' + n_v)) :=
  exists_splittingHom_for_placeChoice_aux F H C N L κ hκ φ hφ

end PlaceChoiceCocycle

section EllMinusCocycle

private theorem exists_splittingHom_of_cocycle_aux
    (Sram T_set : Finset (HeightOneSpectrum (𝓞 F))) {C : PlaceChoice F H}
    (rd : RichDiagram F H Sram T_set C)
    (B₀ : Type) [AddCommGroup B₀] (repB : Representation ℤ (GalG F H) B₀)
    (α₀ : rayClassSModule F H Sram T_set →+ B₀)
    (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra H L] [IsScalarTower F H L]
    [IsGalois F L] (κ : (L ≃ₐ[F] L) → B₀)
    (hκ_coc : ∀ σ τ : L ≃ₐ[F] L, κ (σ * τ) = κ σ + repB (AlgEquiv.restrictNormalHom H σ) (κ τ))
    (hκ_frob : ∀ (τ : L ≃ₐ[H] L) (𝔓 : HeightOneSpectrum (𝓞 H))
      (h𝔓 : 𝔓.asIdeal ∈ integralIdealsPrimeTo (smoothingModulusT F H T_set)),
      𝔓 ∉ primesOverFinset F H Sram →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔓.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 H) Q →
        (∀ x : 𝓞 L, RingOfIntegers.mapRingEquiv τ.toRingEquiv x - x ^ Ideal.absNorm 𝔓.asIdeal ∈ Q) →
        κ (AlgEquiv.restrictScalars F τ) = α₀ (rayClassSModuleClass F H Sram T_set 𝔓 h𝔓)) :
    ∃ Φ : globalSplittingModule F H ⟶ Rep.of repB,
      (∀ c : (ideleClassRep F H).V,
        Φ.hom ((Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom c) =
          α₀ ((rayClassSRep F H Sram T_set).asModuleEquiv.symm
            (Additive.ofMul (ideleClassToRayClassSHom F H Sram T_set c.toMul)))) ∧
      (∀ (v : Sram) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (C.wFin v.1).1.asIdeal],
        (∀ g : L ≃ₐ[F] L, IsInDecompGroup g Q → AlgEquiv.restrictNormalHom H g = 1 → κ g = 0) →
        letI := (C.wFin v.1).2
        ∃ b_v : B₀, ∀ (g : L ≃ₐ[F] L) (hg : IsInDecompGroup g Q)
          (u_g : (localSplittingModule (F := F) (H := H) v.1 (C.wFin v.1).1).V),
          (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v.1 (C.wFin v.1).1)
            (localFundamentalClass (F := F) (H := H) v.1 (C.wFin v.1).1)).hom u_g =
            TauCeti.AugmentationIdeal.singleSub ℤ _ 1
              (HeightOneSpectrum.decompositionHom v.1 (C.wFin v.1).1
                ⟨AlgEquiv.restrictNormalHom H g,
                  restrictNormal_mem_stabilizer_of_isInDecompGroup F H hg⟩) →
          Φ.hom ((C.ψ v.1).hom u_g) = κ g + (repB (AlgEquiv.restrictNormalHom H g) b_v - b_v)) := by
  classical
  have : IsGalois H L := IsGalois.tower_top_of_isGalois F H L
  let _ := rd
  obtain ⟨core, hcore⟩ := buildCocycleCore F H L B₀ repB κ hκ_coc
  let eL := layerGalEquiv (IsSepClosed.lift : L →ₐ[F] SeparableClosure F)
  obtain ⟨Coinf, hC_eq, hC_proj, hC_ext, hC_v⟩ :=
    rwCocycle_exists_coinf F H L core.T core.γ₀ hcore.hγ₀ core.ψH hcore.hψH_inc hcore.hψH_proj
      core.e_coinv hcore.he₂ hcore.he₃ hcore.he₄
  let f_IL : (Rep.augmentationIdeal ℤ (GalG F L)).V →+ B₀ :=
    core.f_I.hom.toAddMonoidHom.comp (augIdealMap (k := ℤ) eL.symm.toMonoidHom).hom.toAddMonoidHom
  have hf_IL_inv (n : L ≃ₐ[H] L) (z : (Rep.augmentationIdeal ℤ (GalG F L)).V) :
      f_IL ((Rep.augmentationIdeal ℤ (GalG F L)).ρ (AlgEquiv.restrictScalars F n) z) = f_IL z := by
    change core.f_I.hom ((augIdealMap (k := ℤ) eL.symm.toMonoidHom).hom
      ((Rep.augmentationIdeal ℤ (GalG F L)).ρ (AlgEquiv.restrictScalars F n) z)) = _
    rw [Rep.hom_comm_apply (augIdealMap (k := ℤ) eL.symm.toMonoidHom)]
    erw [Rep.hom_comm_apply core.f_I]
    change (Rep.of repB).ρ
      ((layerGalEquiv (IsSepClosed.lift : H →ₐ[F] SeparableClosure F))
        (core.T.galHom (eL.symm (AlgEquiv.restrictScalars F n))))
      (f_IL z) = _
    rw [rwCocycle_galHom_eq F H L core.T core.γ₀ hcore.hγ₀, MulEquiv.apply_symm_apply,
      rwCoinf_restrictNormalHom_restrictScalars, map_one]; rfl
  have hf_IL_univ (g : L ≃ₐ[F] L) : f_IL (univCocycleOne (GalG F L) g) = κ g := by
    change core.f_I.hom ((augIdealMap (k := ℤ) eL.symm.toMonoidHom).hom
      (TauCeti.AugmentationIdeal.singleSub ℤ (GalG F L) 1 g)) = κ g
    rw [augIdealMap_singleSub]; exact (hcore.hf_I_univ (eL.symm g)).trans (congrArg κ (eL.apply_symm_apply g))
  have hΦ_Coinf (y : (globalSplittingModule F L).V) :
      core.Φ.hom (Coinf y) =
        f_IL ((Rep.splittingModuleProj (ideleClassRep F L) (globalFundamentalClass F L)).hom y) := by
    obtain ⟨v, hv₁, hv₂⟩ := hC_v y
    rw [hv₁, hcore.hΦ_coinf]; change core.f_I.hom ((tateSplittingProj (globalClassFormation F) _).hom v) = _
    rw [hv₂]; rfl
  refine ⟨core.Φ, fun c ↦ ?_, fun v Q _ _ hκ_loc ↦ ?_⟩
  · let f_add : (ideleClassRep F H).V →+ B₀ :=
      core.Φ.hom.toAddMonoidHom.comp
        (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom.toAddMonoidHom
    let f_hom : IdeleClassGroup (𝓞 H) H →* Multiplicative B₀ :=
      { toFun := fun x ↦ Multiplicative.ofAdd (f_add (Additive.ofMul x))
        map_one' := Multiplicative.toAdd.injective (by change f_add 0 = 0; exact map_zero f_add)
        map_mul' := fun x y ↦ Multiplicative.toAdd.injective (by
          change f_add (Additive.ofMul x + Additive.ofMul y) = f_add (Additive.ofMul x) + f_add (Additive.ofMul y)
          exact map_add f_add _ _) }
    let g_hom : IdeleClassGroup (𝓞 H) H →* Multiplicative B₀ :=
      { toFun := fun x ↦ Multiplicative.ofAdd (α₀ ((rayClassSRep F H Sram T_set).asModuleEquiv.symm
          (Additive.ofMul (ideleClassToRayClassSHom F H Sram T_set x))))
        map_one' := Multiplicative.toAdd.injective (by
          change α₀ ((rayClassSRep F H Sram T_set).asModuleEquiv.symm
            (Additive.ofMul ((ideleClassToRayClassSHom F H Sram T_set) 1))) = 0
          rw [map_one]; erw [ofMul_one]; rw [map_zero, map_zero])
        map_mul' := fun x y ↦ Multiplicative.toAdd.injective (by
          change α₀ ((rayClassSRep F H Sram T_set).asModuleEquiv.symm
            (Additive.ofMul (ideleClassToRayClassSHom F H Sram T_set (x * y)))) = _
          rw [map_mul]; erw [ofMul_mul]; rw [map_add, map_add]; rfl) }
    obtain ⟨𝔪₀, h𝔪₀⟩ := exists_raySubgroup_le_of_isOpen _ (isOpen_range_ideleClassNormMap H L)
    let 𝔪₁ : Modulus H := Modulus.lcm (Modulus.lcm 𝔪₀ (smoothingModulusT F H T_set)) (smoothingModulusT F H Sram)
    let 𝔪 : Modulus H :=
      { finitePart := 𝔪₁.finitePart * ∏ 𝔓 ∈ TauCeti.NumberField.ramifiedSupport H L, 𝔓.asIdeal
        finitePart_ne_bot := by
          rw [← Ideal.zero_eq_bot, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
          exact ⟨𝔪₁.finitePart_ne_zero, fun 𝔓 _ ↦ by simpa using 𝔓.ne_bot⟩
        infinitePart := 𝔪₁.infinitePart }
    have h𝔪₁𝔪 : 𝔪₁ ∣ 𝔪 := Modulus.dvd_iff.mpr ⟨dvd_mul_right _ _, Finset.Subset.refl _⟩
    have h𝔪₀𝔪 : 𝔪₀ ∣ 𝔪 := Modulus.dvd_trans (Modulus.dvd_lcm_left _ _) (Modulus.dvd_trans (Modulus.dvd_lcm_left _ _) h𝔪₁𝔪)
    have hT𝔪 : smoothingModulusT F H T_set ∣ 𝔪 := Modulus.dvd_trans (Modulus.dvd_lcm_right _ _) (Modulus.dvd_trans (Modulus.dvd_lcm_left _ _) h𝔪₁𝔪)
    have hS𝔪 : smoothingModulusT F H Sram ∣ 𝔪 := Modulus.dvd_trans (Modulus.dvd_lcm_right _ _) h𝔪₁𝔪
    have hf_ker : raySubgroup 𝔪 ≤ f_hom.ker := fun x hx ↦ by
      obtain ⟨d, hd⟩ := (raySubgroup_antitone h𝔪₀𝔪).trans h𝔪₀ hx
      exact Multiplicative.toAdd.injective (by
        change core.Φ.hom ((Rep.splittingModuleIncl (ideleClassRep F H)
          (globalFundamentalClass F H)).hom (Additive.ofMul x)) = 0
        rw [← hd]; exact hcore.hΦ_norm d)
    have hg_ker : raySubgroup 𝔪 ≤ g_hom.ker := fun x hx ↦ by
      have hray := (ker_rayClassQuotient (smoothingModulusT F H T_set)).symm.le (raySubgroup_antitone hT𝔪 hx)
      rw [MonoidHom.mem_ker] at hray ⊢
      change Multiplicative.ofAdd (α₀ ((rayClassSRep F H Sram T_set).asModuleEquiv.symm
        (Additive.ofMul (QuotientGroup.mk (rayClassQuotient (smoothingModulusT F H T_set) x))))) = 1
      rw [hray, QuotientGroup.mk_one]; erw [ofMul_one]; rw [map_zero, map_zero, ofAdd_zero]
    have hfg : f_hom = g_hom := ideleClassGroup_hom_ext_of_raySubgroup_le hf_ker hg_ker fun 𝔓 h𝔓_supp π hπ ↦ by
      have h𝔓T_supp : 𝔓 ∉ (smoothingModulusT F H T_set).support := fun hm ↦ h𝔓_supp (Modulus.support_mono hT𝔪 hm)
      have h𝔓S_supp : 𝔓 ∉ (smoothingModulusT F H Sram).support := fun hm ↦ h𝔓_supp (Modulus.support_mono hS𝔪 hm)
      have h𝔓 : 𝔓.asIdeal ∈ integralIdealsPrimeTo (smoothingModulusT F H T_set) := by
        rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
        refine ⟨𝔓.ne_bot, by
          by_contra htop
          exact h𝔓T_supp ((Modulus.mem_support_iff _ 𝔓).mpr
            (Ideal.dvd_iff_le.mpr (le_sup_right.trans (𝔓.isMaximal.eq_of_le htop le_sup_left).symm.le)))⟩
      have h𝔓_not_Sram : 𝔓 ∉ primesOverFinset F H Sram := by
        rintro ⟨v, hv, hlo⟩; apply h𝔓S_supp; rw [Modulus.mem_support_iff]
        refine dvd_trans ?_ (Finset.dvd_prod_of_mem (rayIdeal F H) hv)
        rw [Ideal.dvd_iff_le, rayIdeal, Ideal.map_le_iff_le_comap]; exact hlo.over.le
      have h𝔓_unram : 𝔓 ∉ TauCeti.NumberField.ramifiedSupport H L := fun hm ↦
        h𝔓_supp ((Modulus.mem_support_iff 𝔪 𝔓).mpr (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hm) _))
      obtain ⟨Q, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 H) (𝓞 L) 𝔓
      have : Algebra.IsUnramifiedAt (𝓞 H) Q.asIdeal :=
        TauCeti.NumberField.isUnramifiedAway_ramifiedSupport _ h𝔓_unram Q.asIdeal
      obtain ⟨τ, hτ⟩ := NumberField.exists_isArithFrobAt H Q.asIdeal Q.ne_bot
      have hτ_frob : ∀ x : 𝓞 L,
          RingOfIntegers.mapRingEquiv τ.toRingEquiv x - x ^ Ideal.absNorm (Q.under (𝓞 H)).asIdeal ∈ Q.asIdeal :=
        fun x ↦ by
          have hcard : Nat.card (𝓞 H ⧸ Q.asIdeal.under (𝓞 H)) = Ideal.absNorm (Q.under (𝓞 H)).asIdeal := by
            rw [Ideal.absNorm_eq_natCard]; rfl
          rw [← hcard]; exact hτ x
      let v := (Q.under (𝓞 H)).under (𝓞 F)
      have : Q.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans Q.asIdeal (Q.under (𝓞 H)).asIdeal v.asIdeal
      have : IsUnramified ((Q.under (𝓞 H)).adicCompletion H) (Q.adicCompletion L) :=
        HeightOneSpectrum.isUnramified_adicCompletion_of_isUnramifiedAt (Q.under (𝓞 H)) Q
      obtain ⟨-, -, -, hloc_eval, -⟩ := rwCocycle_eval_local_of_coinf F H L κ
        core.Φ.hom.toAddMonoidHom f_IL hf_IL_inv hf_IL_univ Coinf hC_eq hC_proj hC_ext hΦ_Coinf
        v (Q.under (𝓞 H)) Q
      have hfrob : (HeightOneSpectrum.decompositionEquiv (Q.under (𝓞 H)) Q).symm
          (frobeniusAlgEquiv (K := (Q.under (𝓞 H)).adicCompletion H) (L := Q.adicCompletion L)) =
          ⟨τ, hτ.mem_stabilizer⟩ :=
        (HeightOneSpectrum.decompositionEquiv (Q.under (𝓞 H)) Q).symm_apply_eq.2 <|
          (HeightOneSpectrum.decompositionHom_eq_frobeniusAlgEquiv (Q.under (𝓞 H)) Q hτ).symm.trans
            (congrFun (HeightOneSpectrum.coe_decompositionEquiv (Q.under (𝓞 H)) Q) _).symm
      have hf_val : f_hom (IdeleClassGroup.ofAdicCompletion (𝓞 H) H (Q.under (𝓞 H)) π) =
          Multiplicative.ofAdd (κ (AlgEquiv.restrictScalars F τ)) := by
        have hev := hloc_eval π
          (frobeniusAlgEquiv (K := (Q.under (𝓞 H)).adicCompletion H) (L := Q.adicCompletion L))
          (normResidue_uniformizer ((Q.under (𝓞 H)).adicCompletion H) (Q.adicCompletion L) hπ).symm
        rw [hfrob] at hev
        dsimp only at hev
        exact congrArg Multiplicative.ofAdd hev
      have hg_val : g_hom (IdeleClassGroup.ofAdicCompletion (𝓞 H) H (Q.under (𝓞 H)) π) =
          Multiplicative.ofAdd (α₀ (rayClassSModuleClass F H Sram T_set (Q.under (𝓞 H)) h𝔓)) := by
        let I := NumberFieldArithmetic.integralIdealsAwayHom H (smoothingModulusT F H T_set).support
          ⟨(Q.under (𝓞 H)).asIdeal, h𝔓⟩
        have hI : ((I : (FractionalIdeal (nonZeroDivisors (𝓞 H)) H)ˣ) :
            FractionalIdeal (nonZeroDivisors (𝓞 H)) H) =
            ((Q.under (𝓞 H)).asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 H)) H) :=
          NumberFieldArithmetic.coe_integralIdealsAwayHom _ _
        have hq := rayClassQuotient_ofAdicCompletion_of_isUniformizer hπ I hI; rw [← idealClass_apply] at hq
        change Multiplicative.ofAdd (α₀ ((rayClassSRep F H Sram T_set).asModuleEquiv.symm (Additive.ofMul
          (QuotientGroup.mk (rayClassQuotient (smoothingModulusT F H T_set)
            (IdeleClassGroup.ofAdicCompletion (𝓞 H) H (Q.under (𝓞 H)) π)))))) = _
        rw [hq]; rfl
      rw [hf_val, hg_val, hκ_frob τ (Q.under (𝓞 H)) h𝔓 h𝔓_not_Sram Q.asIdeal inferInstance hτ_frob]
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hfg c.toMul)
  · have : (C.wFin v.1).1.asIdeal.LiesOver v.1.asIdeal := (C.wFin v.1).2
    have hQ_ne_bot : Q ≠ ⊥ := fun h ↦ (C.wFin v.1).1.ne_bot <| by
      have hov := Ideal.LiesOver.over (P := Q) (p := (C.wFin v.1).1.asIdeal)
      rw [hov, h]; exact Ideal.comap_bot_of_injective _ fun x y hxy ↦
        Subtype.ext ((algebraMap H L).injective (congrArg Subtype.val hxy))
    let wL : HeightOneSpectrum (𝓞 L) := ⟨Q, ‹Q.IsPrime›, hQ_ne_bot⟩
    have : wL.asIdeal.LiesOver v.1.asIdeal :=
      Ideal.LiesOver.trans wL.asIdeal (C.wFin v.1).1.asIdeal v.1.asIdeal
    obtain ⟨ψ', hψ'_incl, hψ'_proj, -, hψ'_eval⟩ := rwCocycle_eval_local_of_coinf F H L κ
      core.Φ.hom.toAddMonoidHom f_IL hf_IL_inv hf_IL_univ Coinf hC_eq hC_proj hC_ext hΦ_Coinf v.1
      (C.wFin v.1).1 wL
    obtain ⟨c₀, hc₀⟩ := rwCocycle_exists_splittingDiff_coboundary F H v.1 (C.wFin v.1).1
      (C.ψ v.1) ψ' ((C.ψ_incl v.1).trans hψ'_incl.symm) (C.ψ_proj v.1) hψ'_proj
    refine ⟨core.Φ.hom ((Rep.splittingModuleIncl (ideleClassRep F H)
      (globalFundamentalClass F H)).hom c₀), fun g hg u_g hu_g ↦ ?_⟩
    have hg_stab : g ∈ MulAction.stabilizer (GalG F L) wL.asIdeal :=
      MulAction.mem_stabilizer_iff.mpr (by rw [Ideal.pointwise_smul_def]; exact hg)
    let d : MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal :=
      ⟨AlgEquiv.restrictNormalHom H g, restrictNormal_mem_stabilizer_of_isInDecompGroup F H hg⟩
    have hd : d = rwCoinfResStab v.1 (C.wFin v.1).1 wL ⟨g, hg_stab⟩ :=
      Subtype.ext (coe_rwCoinfResStab v.1 (C.wFin v.1).1 wL ⟨g, hg_stab⟩).symm
    have hdiff := hc₀ d u_g hu_g
    have hψ'g : core.Φ.hom (ψ'.hom u_g) = κ g := by
      have hu_g' := hu_g
      change (Rep.splittingModuleProj _ _).hom u_g =
        TauCeti.AugmentationIdeal.singleSub ℤ _ 1 (HeightOneSpectrum.decompositionHom v.1 (C.wFin v.1).1 d) at hu_g'
      rw [hd] at hu_g'
      exact hψ'_eval hκ_loc g hg_stab u_g hu_g'
    have hsub : (C.ψ v.1).hom u_g = ψ'.hom u_g +
        ((globalSplittingModule F H).ρ d.1 ((Rep.splittingModuleIncl (ideleClassRep F H)
          (globalFundamentalClass F H)).hom c₀) -
          (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom c₀) :=
      eq_add_of_sub_eq' hdiff
    rw [hsub, map_add, map_sub, hψ'g, Rep.hom_comm_apply]

end EllMinusCocycle
end GlobalFH

section
open scoped IsMulCommutative

variable (ℓ : ℕ) [Fact ℓ.Prime] (F H : Type) [Field F] [NumberField F]
  [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- Galois representation of `Gal(H/F)` on an `ellMinusGroupRing F H ℓ`-module `M`. -/
def repOfMinusModuleAction (M : Type) [AddCommGroup M] [Module (ellMinusGroupRing F H ℓ) M] :
    Representation ℤ (GalG F H) M where
  toFun g := (AddMonoidHom.mk' (fun m : M ↦ groupRingSMul (ellMinusGroupRing F H ℓ) g m)
    (fun x y ↦ smul_add _ x y)).toIntLinearMap
  map_one' := LinearMap.ext fun m ↦ by
    change groupRingSMul (ellMinusGroupRing F H ℓ) (1 : H ≃ₐ[F] H) m = m; simp only [groupRingSMul]
    have h1 : (MonoidAlgebra.single (1 : GalG F H) (1 : ℤ)) = 1 := rfl; rw [h1, map_one, one_smul]
  map_mul' g₁ g₂ := LinearMap.ext fun m ↦ by
    change groupRingSMul (ellMinusGroupRing F H ℓ) (g₁ * g₂) m =
      groupRingSMul (ellMinusGroupRing F H ℓ) g₁ (groupRingSMul (ellMinusGroupRing F H ℓ) g₂ m)
    simp only [groupRingSMul, smul_smul, ← map_mul, MonoidAlgebra.single_mul_single, one_mul]

/-- View an `ellMinusGroupRing F H ℓ`-module `M` as a `Rep ℤ (GalG F H)` via `groupRingSMul`. -/
abbrev repOfMinusModule (M : Type) [AddCommGroup M] [Module (ellMinusGroupRing F H ℓ) M] :
    Rep ℤ (GalG F H) :=
  Rep.of (repOfMinusModuleAction ℓ F H M)

/-- Main cocycle-duality theorem for `(P2)`: constructs `Φ : 𝔒 ⟶ repOfMinusModule B₀` matching
`α` on `C_H` and matching `κ` up to a `G_v`-coboundary on `C.ψ v` at every `v ∈ Sram`. -/
theorem exists_splittingHom_of_cocycle
    (D : DKSData ℓ F H) {C : PlaceChoice F H} (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (rd : RichDiagram F H Sram D.T C)
    (B₀ : Type) [AddCommGroup B₀] [Module (ellMinusGroupRing F H ℓ) B₀]
    (α : ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] rayClassSModule F H Sram D.T
      →ₗ[ellMinusGroupRing F H ℓ] B₀)
    (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra H L] [IsScalarTower F H L]
    [IsGalois F L] (κ : (L ≃ₐ[F] L) → B₀)
    (hκ_coc : ∀ σ τ : L ≃ₐ[F] L, κ (σ * τ) =
      κ σ + groupRingSMul (ellMinusGroupRing F H ℓ) (AlgEquiv.restrictNormalHom H σ) (κ τ))
    (hκ_frob : ∀ (τ : L ≃ₐ[H] L) (𝔓 : HeightOneSpectrum (𝓞 H))
      (h𝔓 : 𝔓.asIdeal ∈ integralIdealsPrimeTo (smoothingModulusT F H D.T)),
      𝔓 ∉ primesOverFinset F H Sram →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔓.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 H) Q →
        (∀ x : 𝓞 L, RingOfIntegers.mapRingEquiv τ.toRingEquiv x -
          x ^ Ideal.absNorm 𝔓.asIdeal ∈ Q) →
        κ (AlgEquiv.restrictScalars F τ) =
          α ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ rayClassSModuleClass F H Sram D.T 𝔓 h𝔓)) :
    ∃ Φ : globalSplittingModule F H ⟶ repOfMinusModule ℓ F H B₀,
      (∀ c : (ideleClassRep F H).V,
        Φ.hom ((Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom c) =
          α ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ
            (rayClassSRep F H Sram D.T).asModuleEquiv.symm
              (Additive.ofMul (ideleClassToRayClassSHom F H Sram D.T c.toMul)))) ∧
      (∀ (v : Sram) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (C.wFin v.1).1.asIdeal],
        (∀ g : L ≃ₐ[F] L, IsInDecompGroup g Q → AlgEquiv.restrictNormalHom H g = 1 → κ g = 0) →
        letI := (C.wFin v.1).2
        ∃ b_v : B₀, ∀ (g : L ≃ₐ[F] L) (hg : IsInDecompGroup g Q)
          (u_g : (localSplittingModule (F := F) (H := H) v.1 (C.wFin v.1).1).V),
          (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v.1 (C.wFin v.1).1)
            (localFundamentalClass (F := F) (H := H) v.1 (C.wFin v.1).1)).hom u_g =
            TauCeti.AugmentationIdeal.singleSub ℤ _ 1
              (HeightOneSpectrum.decompositionHom v.1 (C.wFin v.1).1
                ⟨AlgEquiv.restrictNormalHom H g,
                  restrictNormal_mem_stabilizer_of_isInDecompGroup F H hg⟩) →
          Φ.hom ((C.ψ v.1).hom u_g) =
            κ g + (groupRingSMul (ellMinusGroupRing F H ℓ) (AlgEquiv.restrictNormalHom H g) b_v - b_v)) :=
  exists_splittingHom_of_cocycle_aux F H Sram D.T rd B₀ (repOfMinusModuleAction ℓ F H B₀)
    { toFun := fun x ↦ α ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ x)
      map_zero' := by rw [TensorProduct.tmul_zero, map_zero]
      map_add' := fun x y ↦ by rw [TensorProduct.tmul_add, map_add] }
    L κ hκ_coc (fun τ 𝔓 h𝔓 hS Q _ _ hU hFrob ↦ hκ_frob τ 𝔓 h𝔓 hS Q hU hFrob)

end

end Lib.BrumerStark.RitterWeiss
