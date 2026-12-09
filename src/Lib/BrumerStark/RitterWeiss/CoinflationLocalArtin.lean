module

public import Lib.BrumerStark.RitterWeiss.CoinflationLocal
public import Lib.BrumerStark.RitterWeiss.ReciprocitySignKernel
public import TauCeti.NumberTheory.ClassFieldTheory.Local.ArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Reciprocity
import Lib.BrumerStark.RitterWeiss.CoinflationAux
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.NumberTheory.ClassFieldTheory.Local.ClassFormation
import TauCeti.NumberTheory.ClassFieldTheory.Local.Restriction

/-!
# Local Coinflation Projection and Local Artin Map

For a tower `Kv ⊆ M ⊆ L` of finite Galois extensions of nonarchimedean local fields, identifies
the image under any `Gal(L/M)`-invariant homomorphism `Λ : I_{Gal(L/Kv)} →+ B` of `proj_L(x)`
(where `∑_{Gal(L/M)} n · x = incl_L(u)` for `u ∈ Mˣ`) with `Λ([σ] - [1])`, where `σ ∈ Gal(L/M)`
represents `normResidue M L u ∈ Gal(L/M)^ab`.

Proved by combining `reciprocityKernelMap_eq_artinMap` (from `ReciprocitySignKernel`) with
`artinMap_localFormationLayerEquiv` (from `TauCeti.NumberTheory.ClassFieldTheory.Local.Restriction`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open TauCeti TauCeti.ClassFieldTheory
open Lib.ClassField.ClassFormationDuality
open scoped MonoidAlgebra Pointwise

namespace Lib.BrumerStark.RitterWeiss

/-- **Local coinflation projection evaluates via local reciprocity**: if `x ∈ V_L` has
`Gal(L/M)`-norm `incl_L(u)` for `u ∈ Mˣ`, and `σ ∈ Gal(L/M)` represents `normResidue M L u`,
then every `Gal(L/M)`-invariant additive map `Λ : I_{Gal(L/Kv)} →+ B` takes the same value on
`proj_L(x)` and on `univCocycleOne Gal(L/Kv) (restrictScalars Kv σ)`. -/
theorem tateCoinf_localProj_eq_artinMap
    {Kv M L : Type}
    [Field Kv] [ValuativeRel Kv] [TopologicalSpace Kv] [IsNonarchimedeanLocalField Kv]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra Kv M] [Algebra M L] [Algebra Kv L] [IsScalarTower Kv M L]
    [ValuativeExtension Kv M] [ValuativeExtension M L] [ValuativeExtension Kv L]
    [FiniteDimensional Kv M] [FiniteDimensional Kv L] [FiniteDimensional M L]
    [IsGalois Kv M] [IsGalois Kv L] [IsGalois M L]
    {B : Type} [AddCommGroup B]
    (Λ : (Rep.augmentationIdeal ℤ (L ≃ₐ[Kv] L)).V →+ B)
    (hΛ : ∀ (n : L ≃ₐ[M] L) (z : (Rep.augmentationIdeal ℤ (L ≃ₐ[Kv] L)).V),
      Λ ((Rep.augmentationIdeal ℤ (L ≃ₐ[Kv] L)).ρ (AlgEquiv.restrictScalars Kv n) z) = Λ z)
    (u : Mˣ) (x : (tateCoinfLocV (localClassFormation Kv) L).V)
    (hx : (∑ n : L ≃ₐ[M] L,
        (tateCoinfLocV (localClassFormation Kv) L).ρ (AlgEquiv.restrictScalars Kv n) x) =
      (Rep.splittingModuleIncl _ (tateCoinfLocClass (localClassFormation Kv) L)).hom
        (Rep.toAdditive.symm (Additive.ofMul (Units.map (algebraMap M L : M →* L) u))))
    (σ : L ≃ₐ[M] L)
    (hσ : Group.Abelianization.of σ = normResidue M L (u : Mˣ ⧸ normGroup M L)) :
    Λ ((Rep.splittingModuleProj _ (tateCoinfLocClass (localClassFormation Kv) L)).hom x) =
      Λ (univCocycleOne (L ≃ₐ[Kv] L) (AlgEquiv.restrictScalars Kv σ)) := by
  classical
  let cf := localClassFormation Kv
  let ιL : L →ₐ[Kv] SeparableClosure Kv := IsSepClosed.lift
  let ιM' : M →ₐ[Kv] SeparableClosure Kv := ιL.comp (IsScalarTower.toAlgHom Kv M L)
  let old := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup Kv M)
  let new := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup Kv L)
  have htop_le : new.top ≤ old.top := by
    change new.top.toSubgroup ≤ old.top.toSubgroup
    rw [NormalLayer.top_ofOpenNormal, NormalLayer.top_ofOpenNormal,
      fixingOpenNormalSubgroup_toSubgroup ιL, fixingOpenNormalSubgroup_toSubgroup ιM']
    intro g hg
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
    rintro _ ⟨k, rfl⟩
    exact hg _ ⟨algebraMap M L k, rfl⟩
  let T : LayerRefinement old new :=
    ⟨(NormalLayer.ground_ofOpenNormal _).trans (NormalLayer.ground_ofOpenNormal _).symm, htop_le⟩
  let eL : new.Gal ≃* (L ≃ₐ[Kv] L) := layerGalEquiv ιL
  let eM' : old.Gal ≃* (M ≃ₐ[Kv] M) := layerGalEquiv ιM'
  have heM_gal (g : new.Gal) : eM' (T.galHom g) = AlgEquiv.restrictNormalHom M (eL g) := by
    induction g using QuotientGroup.induction_on with | H s =>
    rw [T.galHom_mk]
    change layerGalEquiv ιM' _ = AlgEquiv.restrictNormalHom M (layerGalEquiv ιL s)
    rw [layerGalEquiv_mk, layerGalEquiv_mk]
    ext k
    apply ιM'.injective
    change ιM' ((ιM'.restrictNormalHom s.1) k) =
      ιM' ((AlgEquiv.restrictNormalHom M (ιL.restrictNormalHom s.1)) k)
    rw [AlgHom.restrictNormalHom_commutes]
    change s.1 (ιL (algebraMap M L k)) = ιL (algebraMap M L _)
    rw [← AlgHom.restrictNormalHom_commutes]
    exact congrArg ιL (AlgEquiv.restrictNormal_commutes (ιL.restrictNormalHom s.1) M k).symm
  let cohL : Rep.res eL.symm.toMonoidHom (new.rep (unitsFormation Kv)) ⟶
      Rep.ofMulDistribMulAction (L ≃ₐ[Kv] L) Lˣ := layerCoefficientHom ιL
  have hcohL (z : new.rep (unitsFormation Kv)) : cohL.hom z = layerCoefficientEquiv ιL z :=
    layerCoefficientHom_apply ιL z
  have hbijL : Function.Bijective cohL.hom := by
    rw [show ⇑cohL.hom = ⇑(layerCoefficientEquiv ιL) from funext hcohL]
    exact (layerCoefficientEquiv ιL).bijective
  obtain ⟨ψL, hψL_bij, hψL_inc, hψL_proj⟩ := tateCoinfSplittingEquivOfIso eL.symm
    cohL hbijL (cf.fundamentalClass new) (tateCoinfLocClass cf L)
    (layerCohomologyEquiv_apply ιL 2 _).symm
  let ψLe := AddEquiv.ofBijective ψL.hom hψL_bij
  have hψL_comm (g : new.Gal) (z : (tateSplittingModule cf new).V) :
      ψL.hom ((tateSplittingModule cf new).ρ g z) = (tateCoinfLocV cf L).ρ (eL g) (ψL.hom z) :=
    Rep.hom_comm_apply ψL g z
  have hres1 (n : L ≃ₐ[M] L) :
      AlgEquiv.restrictNormalHom M (AlgEquiv.restrictScalars Kv n) = 1 := by
    ext k; apply (algebraMap M L).injective
    rw [AlgEquiv.one_apply, ← n.commutes k]
    exact AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars Kv n) M k
  let i : (L ≃ₐ[M] L) → T.galHom.ker := fun n ↦ ⟨eL.symm (AlgEquiv.restrictScalars Kv n), by
    rw [MonoidHom.mem_ker]; apply eM'.injective
    rw [heM_gal, MulEquiv.apply_symm_apply, hres1, map_one]⟩
  have hi : Function.Bijective i := by
    refine ⟨fun n₁ n₂ hn ↦ AlgEquiv.restrictScalars_injective Kv
      (eL.symm.injective (congrArg Subtype.val hn)), fun n ↦ ?_⟩
    have hn : AlgEquiv.restrictNormalHom M (eL n.1) = 1 := by
      rw [← heM_gal, MonoidHom.mem_ker.1 n.2, map_one]
    have hfix (k : M) : eL n.1 (algebraMap M L k) = algebraMap M L k := by
      rw [← AlgEquiv.restrictNormal_commutes]
      exact congrArg (algebraMap M L) (DFunLike.congr_fun hn k)
    refine ⟨AlgEquiv.ofRingEquiv (f := (eL n.1).toRingEquiv) hfix, Subtype.ext ?_⟩
    change eL.symm _ = n.1
    rw [MulEquiv.symm_apply_eq]; ext y; rfl
  have hsumψ (z : (tateSplittingModule cf new).V) :
      (∑ n : L ≃ₐ[M] L, (tateCoinfLocV cf L).ρ (AlgEquiv.restrictScalars Kv n) (ψL.hom z)) =
        ψL.hom (∑ n : T.galHom.ker, (tateSplittingModule cf new).ρ n.1 z) := by
    rw [map_sum]
    simp_rw [hψL_comm]
    exact Fintype.sum_bijective i hi _ _ (fun n ↦ by
      change _ = (tateCoinfLocV cf L).ρ (eL (eL.symm _)) _
      rw [MulEquiv.apply_symm_apply])
  let v : (tateSplittingModule cf new).V := ψLe.symm x
  have hM' := fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ιM'
  have hL := fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ιL
  let a : (unitsFormation Kv).level old.top := unitsLevelEquiv ιM' hM' (Additive.ofMul u)
  have hT : (T.repHom (unitsFormation Kv)).hom a =
      unitsLevelEquiv ιL hL (Additive.ofMul (Units.map (algebraMap M L : M →* L) u)) := by
    apply Subtype.ext
    rw [T.repHom_hom_apply_coe, unitsLevelEquiv_apply_coe, unitsLevelEquiv_apply_coe]
    rfl
  have hinc : ψL.hom ((tateSplittingIncl cf new).hom ((T.repHom (unitsFormation Kv)).hom a)) =
      (Rep.splittingModuleIncl _ (tateCoinfLocClass cf L)).hom
        (Rep.toAdditive.symm (Additive.ofMul (Units.map (algebraMap M L : M →* L) u))) := by
    change ψL.hom ((Rep.splittingModuleIncl _ _).hom _) = _
    rw [hψL_inc, hcohL, hT, layerCoefficientEquiv_unitsLevelEquiv]; rfl
  let mkN := Representation.Coinvariants.mk
    (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).ρ
  have hnorm : (splittingNormCoinvariantsToInvariants cf T (mkN v)).1 =
      (tateSplittingIncl cf new).hom ((T.repHom (unitsFormation Kv)).hom a) := by
    rw [tateCoinf_splittingNorm_mk]
    apply ψLe.injective
    change ψL.hom _ = ψL.hom _
    rw [← hsumψ, hinc, show ψL.hom v = x from ψLe.apply_symm_apply x, hx]
  have hrec : reciprocityKernelMap cf T (Submodule.Quotient.mk a) =
      Representation.Coinvariants.mk
        (Rep.res T.galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ
        ((tateSplittingProj cf new).hom v) := by
    rw [reciprocityKernelMap_apply cf T a (mkN v) hnorm, splittingCoinvProj_mk]
  let V' := fixingOpenNormalSubgroup M L
  let L_M := NormalLayer.ofOpenNormal V'
  let K_M := L_M.localFormationMap Kv M ιM'
  let ιML : L →ₐ[M] SeparableClosure M :=
    { toRingHom := (separableClosureRingEquiv Kv M ιM').symm.toRingHom.comp ιL.toRingHom
      commutes' := fun m ↦ by
        change (separableClosureRingEquiv Kv M ιM').symm (ιL (algebraMap M L m)) =
          algebraMap M (SeparableClosure M) m
        exact separableClosureRingEquiv_symm_apply_eq_algebraMap Kv M ιM' m }
  have hK_ground : K_M.ground.toSubgroup = (kernelLayer T).ground.toSubgroup := by
    rw [localFormationMap_ofOpenNormal_ground_toSubgroup Kv M ιM' V', galoisSubgroup_toSubgroup,
      ← fixingOpenNormalSubgroup_toSubgroup ιM', kernelLayer_ground, NormalLayer.top_ofOpenNormal]
  have hK_top : K_M.top.toSubgroup = (kernelLayer T).top.toSubgroup := by
    rw [NormalLayer.localFormationMap_top_toSubgroup, NormalLayer.top_ofOpenNormal,
      kernelLayer_top, NormalLayer.top_ofOpenNormal, fixingOpenNormalSubgroup_toSubgroup ιL]
    ext g
    rw [Subgroup.mem_map, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩ _ ⟨y, rfl⟩
      have hsy : s (ιML y) = ιML y := (mem_fixingOpenNormalSubgroup_iff ιML).1 hs y
      rw [localFormationHom_apply, galoisSubgroupEquiv_apply]
      change separableClosureRingEquiv Kv M ιM' (s (ιML y)) = ιL y
      rw [hsy]
      exact (separableClosureRingEquiv Kv M ιM').apply_symm_apply (ιL y)
    · intro hg
      have hgM : g ∈ galoisSubgroup Kv M ιM' := (mem_galoisSubgroup_iff Kv M ιM').2 fun m ↦
        hg (ιM' m) ⟨algebraMap M L m, rfl⟩
      refine ⟨(galoisSubgroupEquiv Kv M ιM').symm ⟨g, hgM⟩, ?_, ?_⟩
      · change _ ∈ fixingOpenNormalSubgroup M L
        rw [mem_fixingOpenNormalSubgroup_iff ιML]
        intro y
        rw [galoisSubgroupEquiv_symm_apply]
        change (separableClosureRingEquiv Kv M ιM').symm (g ((separableClosureRingEquiv Kv M ιM')
          ((separableClosureRingEquiv Kv M ιM').symm (ιL y)))) = _
        rw [RingEquiv.apply_symm_apply, hg (ιL y) ⟨y, rfl⟩]; rfl
      · rw [localFormationHom_apply, ContinuousMulEquiv.apply_symm_apply]
  have hK_eq : K_M = kernelLayer T :=
    NormalLayer.ext (OpenSubgroup.toSubgroup_injective hK_ground)
      (OpenSubgroup.toSubgroup_injective hK_top)
  let E_M := localFormationLayerEquiv Kv M ιM' L_M
  let a_M := unitsLevelEquiv ιM' (fixedField_localFormationMap_ofOpenNormal_ground Kv M ιM' V')
    (Additive.ofMul u)
  have ha_M : E_M.groundEquiv (localGroundEquiv M V' (Additive.ofMul u)) = a_M :=
    groundEquiv_localFormationLayerEquiv_localGroundEquiv Kv M ιM' V' (Additive.ofMul u)
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective ((layerGalEquiv ιML).symm σ)
  have hw_res : ιML.restrictNormalHom (w : AbsoluteGaloisGroup M) = σ := by
    rw [← layerGalEquiv_mk ιML w, hw, MulEquiv.apply_symm_apply]
  have hw'_mem : localFormationHom Kv M ιM' (w : AbsoluteGaloisGroup M) ∈ K_M.ground := by
    rw [← OpenSubgroup.mem_toSubgroup, localFormationMap_ofOpenNormal_ground_toSubgroup,
      ← range_localFormationHom]
    exact ⟨w, rfl⟩
  let w' : K_M.ground := ⟨localFormationHom Kv M ιM' (w : AbsoluteGaloisGroup M), hw'_mem⟩
  have hArtin_M : (localClassFormation M).artinMap L_M (localGroundEquiv M V' (Additive.ofMul u)) =
      Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk w : L_M.Gal)) := by
    apply (MulEquiv.toAdditive (layerGalEquiv ιML).abelianizationCongr).injective
    have hloc_eq : localGroundEquiv M V' (Additive.ofMul u) =
        unitsLevelEquiv (Algebra.ofId M (SeparableClosure M))
          (fixedField_ground_ofOpenNormal M V') (Additive.ofMul u) :=
      Subtype.ext (by rw [localGroundEquiv_apply_coe, unitsLevelEquiv_apply_coe])
    have h1 : MulEquiv.toAdditive (layerGalEquiv ιML).abelianizationCongr
        ((localClassFormation M).artinMap L_M (localGroundEquiv M V' (Additive.ofMul u))) =
        localArtinEquiv M L ιML (Additive.ofMul (u : Mˣ ⧸ normGroup M L)) := by
      rw [hloc_eq]; exact (localArtinEquiv_mk M L ιML u).symm
    rw [h1, ← toAdditive_normResidue M L ιML, MulEquiv.toAdditive_apply_apply, toMul_ofMul,
      ← hσ, hw, MulEquiv.toAdditive_apply_apply, toMul_ofMul, Group.abelianizationCongr_of,
      MulEquiv.apply_symm_apply]
  have hArtin_KM : cf.artinMap K_M a_M =
      Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk w' : K_M.Gal)) := by
    rw [← ha_M, artinMap_localFormationLayerEquiv Kv M ιM' L_M, hArtin_M,
      MulEquiv.toAdditive_apply_apply, toMul_ofMul, Group.abelianizationCongr_of,
      localFormationLayerEquiv_galEquiv_mk Kv M ιM' L_M w w' rfl]
  let w'' : (kernelLayer T).ground := ⟨w', by rw [← hK_eq]; exact w'.2⟩
  have hArtin_K : cf.artinMap (kernelLayer T) a =
      Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk w'' : (kernelLayer T).Gal)) := by
    have hgen : ∀ (K' : NormalLayer (AbsoluteGaloisGroup Kv)) (hK : K_M = K')
        (a' : (unitsFormation Kv).level K'.ground)
        (ha' : (a' : (unitsFormation Kv).toRep.V) = (a_M : (unitsFormation Kv).toRep.V))
        (g' : K'.ground) (hg' : (g' : AbsoluteGaloisGroup Kv) = (w' : AbsoluteGaloisGroup Kv)),
        cf.artinMap K' a' = Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk g' : K'.Gal)) := by
      intro K' hK; cases hK; intro a' ha' g' hg'
      rw [show a' = a_M from Subtype.ext ha', show g' = w' from Subtype.ext hg']; exact hArtin_KM
    exact hgen (kernelLayer T) hK_eq a (by
      rw [unitsLevelEquiv_apply_coe, unitsLevelEquiv_apply_coe]) w'' rfl
  let h : T.galHom.ker := i σ
  have heL_w'' :
      ((kernelLayerGalEquiv T (QuotientGroup.mk w'') : T.galHom.ker) : new.Gal) = h.1 := by
    rw [kernelLayerGalEquiv_apply_coe, LayerRestriction.galHom_mk]
    apply eL.injective
    change layerGalEquiv ιL (QuotientGroup.mk _) = eL (eL.symm (AlgEquiv.restrictScalars Kv σ))
    rw [layerGalEquiv_mk, MulEquiv.apply_symm_apply]
    ext y
    refine ιL.injective ?_
    change ιL ((ιL.restrictNormalHom _) y) = ιL (σ y)
    rw [AlgHom.restrictNormalHom_commutes]
    change localFormationHom Kv M ιM' (w : AbsoluteGaloisGroup M) (ιL y) = ιL (σ y)
    rw [localFormationHom_apply, galoisSubgroupEquiv_apply]
    change separableClosureRingEquiv Kv M ιM' ((w : AbsoluteGaloisGroup M) (ιML y)) = ιL (σ y)
    rw [← hw_res, ← AlgHom.restrictNormalHom_commutes]
    exact (separableClosureRingEquiv Kv M ιM').apply_symm_apply (ιL (ιML.restrictNormalHom w y))
  have hh : Group.Abelianization.of ((kernelLayerGalEquiv T).symm h) =
      Additive.toMul (cf.artinMap (kernelLayer T) a) := by
    rw [hArtin_K, toMul_ofMul]
    exact congrArg Group.Abelianization.of ((MulEquiv.symm_apply_eq _).2 (Subtype.ext heL_w'').symm)
  have hcoinv : Representation.Coinvariants.mk
        (Rep.res T.galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ
        ((tateSplittingProj cf new).hom v) =
      Representation.Coinvariants.mk
        (Rep.res T.galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ
        (univCocycleOne new.Gal h.1) :=
    hrec.symm.trans (reciprocityKernelMap_eq_artinMap cf T a h hh)
  let Λ' : (Rep.augmentationIdeal ℤ new.Gal).V →+ B :=
    Λ.comp (augIdealMap (k := ℤ) eL.toMonoidHom).hom.toAddMonoidHom
  have hΛ' : ∀ n ∈ T.galHom.ker, ∀ z : (Rep.augmentationIdeal ℤ new.Gal).V,
      Λ' ((Rep.augmentationIdeal ℤ new.Gal).ρ n z) = Λ' z := by
    intro n hn z
    obtain ⟨n₀, hn₀⟩ := hi.2 ⟨n, hn⟩
    have heL_n : eL n = AlgEquiv.restrictScalars Kv n₀ := by
      have hsub := congrArg Subtype.val hn₀
      change eL.symm (AlgEquiv.restrictScalars Kv n₀) = n at hsub
      rw [← hsub, MulEquiv.apply_symm_apply]
    change Λ ((augIdealMap (k := ℤ) eL.toMonoidHom).hom ((Rep.augmentationIdeal ℤ new.Gal).ρ n z)) =
      Λ ((augIdealMap (k := ℤ) eL.toMonoidHom).hom z)
    rw [Rep.hom_comm_apply]
    change Λ ((Rep.augmentationIdeal ℤ (L ≃ₐ[Kv] L)).ρ (eL n) _) = _
    rw [heL_n]; exact hΛ n₀ _
  let Λbar : AugIdealCoinvariants T →+ B :=
    QuotientAddGroup.lift (Representation.Coinvariants.ker
      (Rep.res T.galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ).toAddSubgroup
      Λ' (fun _ hx ↦ coinvariantsKer_augIdeal_le T.galHom.ker Λ' hΛ' hx)
  have hfinal := congrArg Λbar hcoinv
  change Λ ((augIdealMap (k := ℤ) eL.toMonoidHom).hom ((tateSplittingProj cf new).hom v)) =
    Λ ((augIdealMap (k := ℤ) eL.toMonoidHom).hom (univCocycleOne new.Gal h.1)) at hfinal
  have hlhs : (augIdealMap (k := ℤ) eL.toMonoidHom).hom ((tateSplittingProj cf new).hom v) =
      (Rep.splittingModuleProj _ (tateCoinfLocClass cf L)).hom x := by
    rw [← show ψL.hom v = x from ψLe.apply_symm_apply x, hψL_proj]; rfl
  have hrhs : (augIdealMap (k := ℤ) eL.toMonoidHom).hom (univCocycleOne new.Gal h.1) =
      univCocycleOne (L ≃ₐ[Kv] L) (AlgEquiv.restrictScalars Kv σ) := by
    change (augIdealMap (k := ℤ) eL.toMonoidHom).hom
      (TauCeti.AugmentationIdeal.singleSub ℤ new.Gal 1 h.1) =
      TauCeti.AugmentationIdeal.singleSub ℤ (L ≃ₐ[Kv] L) 1 (AlgEquiv.restrictScalars Kv σ)
    rw [augIdealMap_singleSub]; congr 1; exact eL.apply_symm_apply _
  rwa [hlhs, hrhs] at hfinal

end Lib.BrumerStark.RitterWeiss
