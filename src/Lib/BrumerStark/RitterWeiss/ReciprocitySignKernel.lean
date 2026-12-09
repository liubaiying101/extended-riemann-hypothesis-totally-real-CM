module

public import Lib.BrumerStark.Interface.RitterWeissDatum
public import Lib.BrumerStark.RitterWeiss.ReciprocitySignLayer
public import Lib.BrumerStark.RitterWeiss.RichTop
public import Lib.ClassField.ClassFormationDuality.AugCoinv
public import Lib.ClassField.ClassFormationDuality.CanonicalDescent
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.ArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
import Lib.BrumerStark.RitterWeiss.SplittingFunctoriality
import Lib.Speed
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Combinatorics.Quiver.ReflQuiver
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.ArtinLowDegree
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.FinitePlace
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Norm
import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import TauCeti.NumberTheory.NumberField.LocalGlobal.Frobenius
import TauCeti.RepresentationTheory.Homological.TateCohomology.Connecting.GroupHomology
import TauCeti.RepresentationTheory.Homological.TateCohomology.Connecting.LowDegree
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.TateNakayama

/-!
# Exact Sign of the Reciprocity Kernel Map

Proves `reciprocityKernelMap_eq_artinMap`: in any class formation `cf` and layer refinement `T`,
`reciprocityKernelMap cf T` sends `[a]` to `+ [univCocycleOne (artinMap a)]`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.ClassField.ClassFormationDuality
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.RitterWeiss

section AbstractSign
open MonoidalCategory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G}

/-- **Exact sign of `reciprocityKernelMap`**: for `a ∈ F.level old.top` and `h ∈ T.galHom.ker`
whose abelianization represents `cf.artinMap (kernelLayer T) a`, we have
`reciprocityKernelMap cf T [a] = [univCocycleOne new.Gal h]` with sign `+1`. -/
theorem reciprocityKernelMap_eq_artinMap (cf : ClassFormation F)
    {old new : NormalLayer G} (T : LayerRefinement old new)
    (a : F.level old.top) (h : T.galHom.ker)
    (hh : Group.Abelianization.of ((kernelLayerGalEquiv T).symm h) =
      Additive.toMul (cf.artinMap (kernelLayer T) a)) :
    reciprocityKernelMap cf T (Submodule.Quotient.mk a) =
      Representation.Coinvariants.mk
        (Rep.res T.galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ
        (univCocycleOne new.Gal h.1) := by
  classical
  let N := T.galHom.ker
  let : Fintype N := Subgroup.fintypeOfFinite N
  let K := kernelLayer T
  let R : LayerRestriction K new := ⟨rfl, T.same_ground ▸ old.top_le_ground⟩
  let eN := kernelLayerGalEquiv T
  let MA := Rep.res N.subtype (new.rep F)
  let MV := Rep.res N.subtype (tateSplittingModule cf new)
  let MI := Rep.res N.subtype (Rep.augmentationIdeal ℤ new.Gal)
  let MT := Rep.res N.subtype (Rep.trivial ℤ new.Gal ℤ)
  have : MT.IsTrivial := ⟨fun _ ↦ by ext; rfl⟩
  let eNorm := AddEquiv.ofBijective _ (splittingNormCoinvariantsToInvariants_bijective cf T)
  let a_inv : MA.ρ.invariants := ⟨(T.repHom F).hom a, fun n => by
    change (new.rep F).ρ n.1 ((T.repHom F).hom a) = _
    rw [← Rep.hom_comm_apply]
    change (T.repHom F).hom ((old.rep F).ρ (T.galHom n.1) a) = _
    rw [n.2, map_one, one_apply_eq_self]⟩
  let w := eNorm.symm ⟨(tateSplittingIncl cf new).hom a_inv.1, incl_repHom_mem_invariants cf T a⟩
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk'_surjective _ w
  have hv_mk : Representation.Coinvariants.mk MV.ρ v = w := hv
  have hv_norm : MV.ρ.norm v = (tateSplittingIncl cf new).hom a_inv.1 := by
    have hval : (eNorm (Representation.Coinvariants.mk MV.ρ v)).1 = MV.ρ.norm v := by
      change (splittingNormCoinvariantsToInvariants cf T (Representation.Coinvariants.mk _ v)).1 = _
      simp only [splittingNormCoinvariantsToInvariants, Representation.Coinvariants.mk]
      erw [QuotientAddGroup.lift_mk']; rfl
    rw [← hval, hv_mk]; exact congrArg Subtype.val (eNorm.apply_symm_apply _)
  let z : MI.V := (tateSplittingProj cf new).hom v
  have hz_norm : z ∈ LinearMap.ker MI.ρ.norm := by
    rw [LinearMap.mem_ker]
    have hsum : MI.ρ.norm z = (tateSplittingProj cf new).hom (MV.ρ.norm v) := by
      simp only [Representation.norm, LinearMap.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun n _ ↦ (Rep.hom_comm_apply (tateSplittingProj cf new) n.1 v).symm
    rw [hsum, hv_norm]
    exact ConcreteCategory.congr_hom (tateSplittingIncl_comp_proj cf new) a_inv.1
  let SSpl_new := ShortComplex.mk (tateSplittingIncl cf new) (tateSplittingProj cf new)
    (tateSplittingIncl_comp_proj cf new)
  let SAug_new := ShortComplex.mk (Rep.augmentationι ℤ new.Gal) (Rep.augmentation ℤ new.Gal)
    (Rep.augmentationι_comp_augmentation ℤ new.Gal)
  let hSpl_new : SSpl_new.ShortExact := tateSplittingModule_shortExact cf new
  let hAug_new : SAug_new.ShortExact := by
    simpa [Rep.augmentationSES_def] using Rep.augmentationSES_shortExact ℤ new.Gal
  let SSpl_N := SSpl_new.map (Rep.resFunctor N.subtype)
  let SAug_N := SAug_new.map (Rep.resFunctor N.subtype)
  let hSpl_N : SSpl_N.ShortExact := hSpl_new.map_of_exact (Rep.resFunctor N.subtype)
  let hAug_N : SAug_N.ShortExact := hAug_new.map_of_exact (Rep.resFunctor N.subtype)
  let x_N : tateCohomology MT (-2) :=
    (_root_.TateCohomology.isoGroupHomology (-2) 1 rfl).inv.app MT
      (groupHomology.H1π MT ((groupHomology.cycles₁IsoOfIsTrivial MT).inv (Finsupp.single h⁻¹ 1)))
  have hδAug_x : TauCeti.TateCohomology.toGroupHomology MI 0
      (_root_.TateCohomology.δ hAug_N (-2) x_N) =
      groupHomology.H0π MI (univCocycleOne new.Gal h.1) := by
    have hcomp := TauCeti.TateCohomology.δ_comp_toGroupHomology hAug_N 0
    change _root_.TateCohomology.δ hAug_N (-2) ≫ TauCeti.TateCohomology.toGroupHomology MI 0 =
      TauCeti.TateCohomology.toGroupHomology MT 1 ≫ groupHomology.δ hAug_N 1 0 rfl at hcomp
    rw [← ModuleCat.comp_apply, hcomp, ModuleCat.comp_apply]
    have hxN_hom : TauCeti.TateCohomology.toGroupHomology MT 1 x_N =
        groupHomology.H1π MT
          ((groupHomology.cycles₁IsoOfIsTrivial MT).inv (Finsupp.single h⁻¹ 1)) := by
      rw [TauCeti.TateCohomology.toGroupHomology_eq_negSuccIso_hom,
        TauCeti.TateCohomology.negSuccIso_hom]
      exact ((_root_.TateCohomology.isoGroupHomology (-2) 1 rfl).app MT).inv_hom_id_apply _
    rw [hxN_hom]
    refine groupHomology.δ₀_apply hAug_N _
      (Finsupp.single h⁻¹ (MonoidAlgebra.single (1 : new.Gal) (1 : ℤ)))
      (by
        rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
        congr 1
        change (Rep.augmentation ℤ new.Gal).hom (MonoidAlgebra.single (1 : new.Gal) (1 : ℤ)) = 1
        simp)
      (univCocycleOne new.Gal h.1) ?_
    have hinv : (h⁻¹)⁻¹ = h := inv_inv h
    rw [groupHomology.d₁₀_single]
    change (Rep.augmentationι ℤ new.Gal).hom (univCocycleOne new.Gal h.1) =
      (Rep.leftRegular ℤ new.Gal).ρ ((h⁻¹)⁻¹).1 (MonoidAlgebra.single 1 1) - MonoidAlgebra.single 1 1
    rw [hinv, univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub]; simp [Rep.leftRegular]
  let one_new : (Rep.trivial ℤ new.Gal ℤ).ρ.invariants := ⟨1, fun _ ↦ rfl⟩
  let one_N : MT.ρ.invariants := ⟨1, fun _ ↦ rfl⟩
  have hres_fund : TauCeti.TateCohomology.res (new.rep F) N 2 (cf.tateFundamentalClass new) =
      _root_.TateCohomology.δ hSpl_N 1 (_root_.TateCohomology.δ hAug_N 0
        (TauCeti.TateCohomology.H0π MT one_N)) := by
    have h1 : cf.tateFundamentalClass new =
        _root_.TateCohomology.δ hSpl_new 1 (_root_.TateCohomology.δ hAug_new 0
          (TauCeti.TateCohomology.H0π (Rep.trivial ℤ new.Gal ℤ) one_new)) := by
      have h0 := (splittingModule_δ_δ_one (new.rep F) (cf.fundamentalClass new)).symm
      have hfund : ((_root_.TateCohomology.isoGroupCohomology 2).app (new.rep F)).inv
          (cf.fundamentalClass new) = cf.tateFundamentalClass new := by
        rw [← ClassFormation.tateHIsoH_hom_tateFundamentalClass cf new, NormalLayer.tateHIsoH_def,
          ((_root_.TateCohomology.isoGroupCohomology 2).app (new.rep F)).hom_inv_id_apply]
      rw [hfund] at h0
      refine h0.trans ?_
      congr!
    have hr1 : _root_.TateCohomology.δ hSpl_new 1 ≫ TauCeti.TateCohomology.res (new.rep F) N 2 =
        TauCeti.TateCohomology.res (Rep.augmentationIdeal ℤ new.Gal) N 1 ≫
          _root_.TateCohomology.δ hSpl_N 1 := by
      simpa only [Int.reduceAdd] using TauCeti.TateCohomology.δ_comp_res hSpl_new N 1
    have hr2 : _root_.TateCohomology.δ hAug_new 0 ≫
          TauCeti.TateCohomology.res (Rep.augmentationIdeal ℤ new.Gal) N 1 =
        TauCeti.TateCohomology.res (Rep.trivial ℤ new.Gal ℤ) N 0 ≫
          _root_.TateCohomology.δ hAug_N 0 := by
      simpa only [Int.reduceAdd] using TauCeti.TateCohomology.δ_comp_res hAug_new N 0
    rw [h1, ← ModuleCat.comp_apply, hr1, ModuleCat.comp_apply,
      ← ModuleCat.comp_apply (f := _root_.TateCohomology.δ hAug_new 0), hr2,
      ModuleCat.comp_apply, TauCeti.TateCohomology.res_zero,
      TauCeti.TateCohomology.H0π_comp_H0Res_apply]; rfl
  have hcup_δ : (tateCohomologyFunctor 0).map (λ_ MA).hom
      (TauCeti.TateCohomology.cup MT MA (-2) 2 0 rfl x_N
        (TauCeti.TateCohomology.res (new.rep F) N 2 (cf.tateFundamentalClass new))) =
      _root_.TateCohomology.δ hSpl_N (-1) (_root_.TateCohomology.δ hAug_N (-2) x_N) := by
    rw [hres_fund]
    let rSpl : (tateSplittingModule cf new).V →ₗ[ℤ] (new.rep F).V :=
      { toFun := fun x ↦ (Rep.splittingModuleEquiv (new.rep F) (cf.fundamentalClass new) x).2
        map_add' := fun x y ↦ by simp
        map_smul' := fun r x ↦ by dsimp; rw [LinearEquiv.map_smul]; rfl }
    have hrSpl : Function.LeftInverse rSpl
        ((ShortComplex.mk (tateSplittingIncl cf new) (tateSplittingProj cf new)
          (tateSplittingIncl_comp_proj cf new)).map (Rep.resFunctor N.subtype)).f.hom := fun c ↦ by
      change (Rep.splittingModuleEquiv (new.rep F) (cf.fundamentalClass new)
        (Rep.splittingModuleIncl (new.rep F) (cf.fundamentalClass new) c)).2 = c
      rw [Rep.splittingModuleEquiv_incl_apply]
    have := hAug_new.mono_f
    obtain ⟨ra, hra⟩ := Rep.exists_leftInverse_of_rightInverse hAug_new.exact
      (s := (MonoidAlgebra.lsingle (R := ℤ) (1 : new.Gal) : ℤ →ₗ[ℤ] MonoidAlgebra ℤ new.Gal))
      fun r ↦ by
        change (Rep.augmentation ℤ new.Gal).hom (MonoidAlgebra.single (1 : new.Gal) r) = r
        simp
    have := hSpl_N.epi_g; have := hAug_N.epi_g
    let Ts := Rep.shortExact_map_tensorLeft_of_leftInverse hSpl_N.exact MT hrSpl
    let Ta := Rep.shortExact_map_tensorLeft_of_leftInverse hAug_N.exact MT hra
    have hc1 := TauCeti.TateCohomology.cup_δ_of_leftInverse MT hSpl_N hrSpl (p := -2) (q := 1) (n := -1) rfl x_N
      (_root_.TateCohomology.δ hAug_N 0 (TauCeti.TateCohomology.H0π MT one_N))
    have hc2 := TauCeti.TateCohomology.cup_δ_of_leftInverse MT hAug_N hra (p := -2) (q := 0) (n := -2) rfl x_N
      (TauCeti.TateCohomology.H0π MT one_N)
    have hneg : ((-2 : ℤ)).negOnePow = 1 := rfl
    erw [hneg, one_smul] at hc1
    erw [hneg, one_smul] at hc2
    let Φ₁ : SSpl_N.map (tensorLeft MT) ⟶ SSpl_N :=
      { τ₁ := (λ_ _).hom, τ₂ := (λ_ _).hom, τ₃ := (λ_ _).hom
        comm₁₂ := (leftUnitor_naturality _).symm
        comm₂₃ := (leftUnitor_naturality _).symm }
    let Φ₂ : SAug_N.map (tensorLeft MT) ⟶ SAug_N :=
      { τ₁ := (λ_ _).hom, τ₂ := (λ_ _).hom, τ₃ := (λ_ _).hom
        comm₁₂ := (leftUnitor_naturality _).symm
        comm₂₃ := (leftUnitor_naturality _).symm }
    have hn1 := ConcreteCategory.congr_hom (_root_.TateCohomology.δ_naturality Ts hSpl_N Φ₁ (-1))
      (TauCeti.TateCohomology.cup MT SSpl_N.X₃ (-2) 1 (-1) rfl x_N
        (_root_.TateCohomology.δ hAug_N 0 (TauCeti.TateCohomology.H0π MT one_N)))
    have hn2 := ConcreteCategory.congr_hom (_root_.TateCohomology.δ_naturality Ta hAug_N Φ₂ (-2))
      (TauCeti.TateCohomology.cup MT SAug_N.X₃ (-2) 0 (-2) rfl x_N (TauCeti.TateCohomology.H0π MT one_N))
    refine (congrArg ((tateCohomologyFunctor 0).map (λ_ MA).hom) hc1).trans ?_
    refine hn1.trans ?_
    refine congrArg (_root_.TateCohomology.δ hSpl_N (-1))
      ((congrArg ((tateCohomologyFunctor (-1)).map (λ_ MI).hom) hc2).trans (hn2.trans ?_))
    refine congrArg (_root_.TateCohomology.δ hAug_N (-2)) ?_
    have hc_unit : TauCeti.TateCohomology.cup MT SAug_N.X₃ (-2) 0 (-2) rfl x_N
        (TauCeti.TateCohomology.H0π MT one_N) =
        (tateCohomologyFunctor (-2)).map
          (Rep.tensorInvariant (𝟙_ (Rep ℤ N)) (one_N : SAug_N.X₃.ρ.invariants)) x_N := by
      rw [TauCeti.TateCohomology.cup_zero_right]
      exact TauCeti.TateCohomology.cupH0_H0π (M := MT) (N := MT) (-2) x_N one_N
    rw [hc_unit]
    erw [← ModuleCat.comp_apply, ← Functor.map_comp]
    have htr : Rep.tensorInvariant (𝟙_ (Rep ℤ N)) (one_N : SAug_N.X₃.ρ.invariants) ≫
        Φ₂.τ₃ = 𝟙 (𝟙_ (Rep ℤ N)) := by
      ext
      change (Φ₂.τ₃).hom
        ((Rep.tensorInvariant (𝟙_ (Rep ℤ N)) (one_N : SAug_N.X₃.ρ.invariants)).hom (1 : ℤ)) =
        (1 : ℤ)
      rw [Rep.tensorInvariant_hom_apply]
      change ((λ_ (Rep.trivial ℤ N ℤ)).hom).hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) = (1 : ℤ)
      rw [res_leftUnitor_eq_rightUnitor]
      simp
    erw [htr, CategoryTheory.Functor.map_id]; rfl
  let hTriv : (Rep.trivial ℤ K.Gal ℤ).ρ.IsIntertwiningMap (MT.ρ.comp (eN : K.Gal →* ↥N)) LinearMap.id :=
    ⟨fun _ _ ↦ rfl⟩
  let hRep : (K.rep F).ρ.IsIntertwiningMap (MA.ρ.comp (eN : K.Gal →* ↥N)) LinearMap.id :=
    ⟨fun γ x ↦ by
      change (K.rep F).ρ γ x = (new.rep F).ρ (eN γ).1 x
      rw [kernelLayerGalEquiv_apply_coe]
      induction γ using QuotientGroup.induction_on with | H u =>
      rw [R.galHom_mk]
      ext
      exact (NormalLayer.rep_ρ_mk_apply_coe K F u x).trans
        (NormalLayer.rep_ρ_mk_apply_coe new F (Subgroup.inclusion R.ground_le u) x).symm⟩
  let x_K := K.tateHMinusTwoEquivAbelianization.symm (cf.artinMap K a)
  have hxK_map : TauCeti.TateCohomology.map hTriv (-2) x_K = x_N := by
    have hxK_eq : x_K = K.tateHMinusTwoEquivAbelianization.symm
        (Additive.ofMul (Group.Abelianization.of (eN.symm h))) :=
      congrArg K.tateHMinusTwoEquivAbelianization.symm (congrArg Additive.ofMul hh).symm
    rw [hxK_eq, NormalLayer.tateHMinusTwoEquivAbelianization_symm_of]
    have hmap := TauCeti.TateCohomology.map_comp_isoGroupHomology_hom hTriv (-2) 1 rfl
    have hmap_inv : ((_root_.TateCohomology.isoGroupHomology (-2) 1 rfl).inv.app
        (Rep.trivial ℤ K.Gal ℤ)) ≫ TauCeti.TateCohomology.map hTriv (-2) =
        groupHomology.map (eN : K.Gal →* ↥N) hTriv.toRes 1 ≫
          ((_root_.TateCohomology.isoGroupHomology (-2) 1 rfl).inv.app MT) := by
      change ((_root_.TateCohomology.isoGroupHomology (-2) 1 rfl).app
          (Rep.trivial ℤ K.Gal ℤ)).inv ≫ TauCeti.TateCohomology.map hTriv (-2) =
        groupHomology.map (eN : K.Gal →* ↥N) hTriv.toRes 1 ≫
          ((_root_.TateCohomology.isoGroupHomology (-2) 1 rfl).app MT).inv
      rw [Iso.inv_comp_eq, ← Category.assoc]
      erw [← hmap]
      rw [Category.assoc]
      erw [Iso.hom_inv_id, Category.comp_id]
    have heq := ConcreteCategory.congr_hom hmap_inv
      (groupHomology.H1π (Rep.trivial ℤ K.Gal ℤ)
        ((groupHomology.cycles₁IsoOfIsTrivial _).inv (Finsupp.single (eN.symm h)⁻¹ 1)))
    simp only [ModuleCat.comp_apply] at heq
    refine heq.trans ?_; congr 1
    rw [← ModuleCat.comp_apply, groupHomology.H1π_comp_map, ModuleCat.comp_apply]; congr 1
    apply Subtype.ext
    rw [groupHomology.coe_mapCycles₁]
    change Finsupp.mapRange hTriv.toRes.hom.toLinearMap (map_zero _)
      (Finsupp.mapDomain (eN : K.Gal →* ↥N) (Finsupp.single (eN.symm h)⁻¹ (1 : ℤ))) =
      Finsupp.single h⁻¹ (1 : ℤ)
    rw [Finsupp.mapDomain_single, Finsupp.mapRange_single]
    congr 1
    · exact (eN.map_inv (eN.symm h)).trans (congrArg Inv.inv (eN.apply_symm_apply h))
    · simp [Representation.IsIntertwiningMap.toRes_hom_toLinearMap]
  have hfund_map : TauCeti.TateCohomology.map hRep 2 (cf.tateFundamentalClass K) =
      TauCeti.TateCohomology.res (new.rep F) N 2 (cf.tateFundamentalClass new) := by
    apply (ModuleCat.mono_iff_injective ((_root_.TateCohomology.isoGroupCohomology 2).hom.app MA)).1
      inferInstance
    have hm : TauCeti.TateCohomology.map hRep 2 ≫
        (_root_.TateCohomology.isoGroupCohomology 2).hom.app MA =
        (_root_.TateCohomology.isoGroupCohomology 2).hom.app (K.rep F) ≫
          groupCohomology.map (eN.symm : ↥N →* K.Gal) hRep.ofRes 2 := by
      simpa only [Nat.cast_ofNat] using
        TauCeti.TateCohomology.map_comp_isoGroupCohomology_hom hRep 2
    have hres2 : TauCeti.TateCohomology.res (new.rep F) N 2 =
        TauCeti.TateCohomology.posRes (new.rep F) N 1 := by
      convert TauCeti.TateCohomology.res_ofNat_succ (new.rep F) N 1 <;> omega
    have hr : TauCeti.TateCohomology.res (new.rep F) N 2 ≫
        (_root_.TateCohomology.isoGroupCohomology 2).hom.app MA =
        (_root_.TateCohomology.isoGroupCohomology 2).hom.app (new.rep F) ≫
          groupCohomology.map N.subtype (𝟙 MA) 2 := by
      rw [hres2]
      simpa only [Int.reduceAdd] using
        TauCeti.TateCohomology.posRes_comp_isoGroupCohomology_hom (new.rep F) N 1
    have hL : ((_root_.TateCohomology.isoGroupCohomology 2).hom.app MA)
        (TauCeti.TateCohomology.map hRep 2 (cf.tateFundamentalClass K)) =
        groupCohomology.map (eN.symm : ↥N →* K.Gal) hRep.ofRes 2
          (((_root_.TateCohomology.isoGroupCohomology 2).hom.app (K.rep F))
            (cf.tateFundamentalClass K)) := by
      simpa only [ModuleCat.comp_apply] using
        ConcreteCategory.congr_hom hm (cf.tateFundamentalClass K)
    have hR : ((_root_.TateCohomology.isoGroupCohomology 2).hom.app MA)
        (TauCeti.TateCohomology.res (new.rep F) N 2 (cf.tateFundamentalClass new)) =
        groupCohomology.map N.subtype (𝟙 MA) 2
          (((_root_.TateCohomology.isoGroupCohomology 2).hom.app (new.rep F))
            (cf.tateFundamentalClass new)) := by
      simpa only [ModuleCat.comp_apply] using
        ConcreteCategory.congr_hom hr (cf.tateFundamentalClass new)
    refine hL.trans (Eq.trans ?_ hR.symm)
    have hKI : ((_root_.TateCohomology.isoGroupCohomology 2).hom.app (K.rep F)) =
        (K.tateHIsoH F 2).hom :=
      congrArg Iso.hom (K.tateHIsoH_def F 2).symm
    have hNI : ((_root_.TateCohomology.isoGroupCohomology 2).hom.app (new.rep F)) =
        (new.tateHIsoH F 2).hom :=
      congrArg Iso.hom (new.tateHIsoH_def F 2).symm
    erw [hKI, hNI]
    rw [ClassFormation.tateHIsoH_hom_tateFundamentalClass,
      ClassFormation.tateHIsoH_hom_tateFundamentalClass, ← cf.fundamentalClass_restrict R,
      LayerRestriction.cohomologyRes_def, ← ModuleCat.comp_apply, ← groupCohomology.map_comp]
    refine ConcreteCategory.congr_hom (groupCohomology.map_congr ?_ ?_ 2) (cf.fundamentalClass new)
    · ext γ
      change R.galHom (eN.symm γ) = γ.1
      rw [← kernelLayerGalEquiv_apply_coe T (eN.symm γ), eN.apply_symm_apply]
    · ext x
      change (((Rep.Hom.hom hRep.ofRes).toLinearMap ((Rep.Hom.hom (R.repIso F).inv) x) : MA.V) :
          F.toRep.V) = (x : F.toRep.V)
      erw [Representation.IsIntertwiningMap.ofRes_hom_toLinearMap, LinearMap.id_apply]
      exact LayerRestriction.repIso_inv_apply_coe R F x
  have hcup_K : (tateCohomologyFunctor 0).map (λ_ MA).hom
      (TauCeti.TateCohomology.cup MT MA (-2) 2 0 rfl x_N
        (TauCeti.TateCohomology.res (new.rep F) N 2 (cf.tateFundamentalClass new))) =
      TauCeti.TateCohomology.H0π MA a_inv := by
    rw [← hxK_map, ← hfund_map, ← TauCeti.TateCohomology.map_cup hTriv hRep (-2) 2 0 rfl x_K
        (cf.tateFundamentalClass K)]
    have hnat := ConcreteCategory.congr_hom
      (TauCeti.TateCohomology.tateCohomologyFunctor_map_comp_map (hTriv.tensor hRep) hRep
        (λ_ (K.rep F)).hom (λ_ MA).hom (LinearMap.ext fun x ↦ by
          induction x using TensorProduct.inductionOn with
          | tmul _ _ =>
            change ((TensorProduct.lid ℤ (K.rep F).V) (_ ⊗ₜ _)) =
              (TensorProduct.lid ℤ MA.V) (_ ⊗ₜ _)
            simp only [TensorProduct.lid_tmul]; rfl
          | add _ _ hx hy => erw [map_add, map_add, hx, hy]) 0)
      (TauCeti.TateCohomology.cup (Rep.trivial ℤ K.Gal ℤ) (K.rep F) (-2) 2 0 rfl x_K
        (cf.tateFundamentalClass K))
    simp only [ModuleCat.comp_apply] at hnat
    refine hnat.symm.trans ?_
    have hcf : (tateCohomologyFunctor 0).map (λ_ (K.rep F)).hom
        (TauCeti.TateCohomology.cup (Rep.trivial ℤ K.Gal ℤ) (K.rep F) (-2) 2 0 rfl x_K
          (cf.tateFundamentalClass K)) = K.zeroTateClass F a := by
      have h0 := cf.cupFundamentalClass_artinMap K a
      rw [ClassFormation.cupFundamentalClass_apply, TauCeti.ClassFieldTheory.cupClass_apply] at h0
      rw [← ClassFormation.tateHIsoH_hom_tateFundamentalClass cf K,
        (K.tateHIsoH F 2).hom_inv_id_apply] at h0
      simpa only [Int.reduceAdd] using h0
    rw [hcf, ← (K.groundLevelEquiv F).apply_symm_apply a, NormalLayer.zeroTateClass_groundLevelEquiv]
    erw [← ModuleCat.comp_apply, TauCeti.TateCohomology.H0π_comp_map]
    refine congrArg (TauCeti.TateCohomology.H0π MA) (Subtype.ext (Subtype.ext ?_))
    have h1 : (((ModuleCat.ofHom (TauCeti.TateCohomology.mapInvariants hRep))
        ((K.groundLevelEquiv F).symm a) : MA.V) : F.toRep.V) =
        ((K.groundLevelEquiv F).symm a : F.toRep.V) :=
      congrArg Subtype.val
        (TauCeti.TateCohomology.mapInvariants_apply_coe hRep ((K.groundLevelEquiv F).symm a))
    have h2 : ((K.groundLevelEquiv F).symm a : F.toRep.V) = ((a_inv : MA.V) : F.toRep.V) :=
      (NormalLayer.groundLevelEquiv_symm_apply_coe K F a).trans
        (LayerRefinement.repHom_hom_apply_coe T F a).symm
    exact h1.trans h2
  have hδ_eq : _root_.TateCohomology.δ hSpl_N (-1) (TauCeti.TateCohomology.HNegOneπ MI ⟨z, hz_norm⟩) =
      _root_.TateCohomology.δ hSpl_N (-1) (_root_.TateCohomology.δ hAug_N (-2) x_N) :=
    (TauCeti.TateCohomology.δ_neg_one_HNegOneπ hSpl_N ⟨z, hz_norm⟩ v rfl a_inv hv_norm.symm).trans
      (hcup_δ.symm.trans hcup_K).symm
  have hneg1 : TauCeti.TateCohomology.HNegOneπ MI ⟨z, hz_norm⟩ =
      _root_.TateCohomology.δ hAug_N (-2) x_N :=
    (TauCeti.TateCohomology.δ_bijective_of_isZero_X₂ hSpl_N (-1)
      (isZero_tateCohomology_tateSplittingModule cf new N (-1))
      (isZero_tateCohomology_tateSplittingModule cf new N 0)).1 hδ_eq
  have h0 : groupHomology.H0π MI z = groupHomology.H0π MI (univCocycleOne new.Gal h.1) := by
    have hz0 := congrArg (TauCeti.TateCohomology.toGroupHomology MI 0) hneg1
    rw [← ModuleCat.comp_apply, TauCeti.TateCohomology.HNegOneπ_comp_toGroupHomology,
      ModuleCat.comp_apply] at hz0
    exact hz0.trans hδAug_x
  have hcoinv := congrArg (groupHomology.H0Iso MI).hom h0
  rw [← ModuleCat.comp_apply, groupHomology.H0π_comp_H0Iso_hom,
    ← ModuleCat.comp_apply, groupHomology.H0π_comp_H0Iso_hom] at hcoinv
  change Representation.Coinvariants.mk MI.ρ z =
    Representation.Coinvariants.mk MI.ρ (univCocycleOne new.Gal h.1) at hcoinv
  rw [reciprocityKernelMap_apply cf T a w (congrArg Subtype.val (eNorm.apply_symm_apply _)),
    ← hv_mk, splittingCoinvProj_mk]
  exact hcoinv

end AbstractSign

end Lib.BrumerStark.RitterWeiss
