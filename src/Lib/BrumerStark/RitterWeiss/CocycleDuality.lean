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

Constructs the `G`-equivariant homomorphism `Φ : globalSplittingModule F H ⟶ repOfMinusModule B₀`
attached to a `1`-cocycle `κ : Gal(L/F) → B₀` via `exists_coinflation_splittingEquiv_strong`, and
establishes:

1. Global reciprocity on `C_H ↪ 𝔒`: `Φ(incl(c)) = α(1 ⊗ rayClassS(c))` via
   `ideleClassGroup_hom_ext_of_raySubgroup_le`, `rwCocycle_eval_local_of_coinf`, and `hκ_frob`.
2. Local evaluation at `v ∈ Sram`: via local-global coinflation on `L_Q / H_w / F_v` and
   `H¹(G_v, C_H) = 0`, `Φ(rd.top.ψFin v u_g) = κ(g) + (g_H · b_v - b_v)` for a constant `b_v ∈ B₀`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.ClassField.ClassFormationDuality
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct AdicCompletionExtension Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.RitterWeiss

variable (ℓ : ℕ) [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

omit [NumberField F] [IsTotallyReal F] [NumberField H] [IsCMField H] in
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
  have hcomm_inv : algebraMap (𝓞 H) (𝓞 L) (RingOfIntegers.mapRingEquiv (AlgEquiv.restrictNormalHom H g)⁻¹.toRingEquiv x) =
      RingOfIntegers.mapRingEquiv g⁻¹.toRingEquiv (algebraMap (𝓞 H) (𝓞 L) x) := Subtype.ext <| by
    change algebraMap H L ((AlgEquiv.restrictNormalHom H g)⁻¹ (x : H)) = g⁻¹ (algebraMap H L (x : H))
    rw [← map_inv]; exact AlgEquiv.restrictNormal_commutes g⁻¹ H (x : H)
  have hsmul : x ∈ AlgEquiv.restrictNormalHom H g • w.asIdeal ↔ RingOfIntegers.mapRingEquiv g⁻¹.toRingEquiv (algebraMap (𝓞 H) (𝓞 L) x) ∈ Q := by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]; change RingOfIntegers.mapRingEquiv (AlgEquiv.restrictNormalHom H g)⁻¹.toRingEquiv x ∈ w.asIdeal ↔ _; exact (hmem _).trans (by rw [hcomm_inv])
  rw [hsmul, hmem]; have h1 : Ideal.map (RingOfIntegers.mapRingEquiv g.toRingEquiv).toRingHom Q = Q := hg
  constructor
  · intro hx
    rw [← h1, Ideal.mem_map_iff_of_surjective (RingOfIntegers.mapRingEquiv g.toRingEquiv).toRingHom (RingOfIntegers.mapRingEquiv g.toRingEquiv).surjective]
    exact ⟨_, hx, Subtype.ext (by change g (g⁻¹ (algebraMap H L (x : H))) = algebraMap H L (x : H); rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])⟩
  · intro hx; rw [← h1] at hx
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ (RingOfIntegers.mapRingEquiv g.toRingEquiv).surjective).mp hx
    rwa [show RingOfIntegers.mapRingEquiv g⁻¹.toRingEquiv (algebraMap (𝓞 H) (𝓞 L) x) = y from Subtype.ext <| by
      have hval := congrArg Subtype.val hyx; change g (y : L) = algebraMap H L (x : H) at hval
      change g⁻¹ (algebraMap H L (x : H)) = (y : L); rw [← hval, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]]

omit ℓ [Fact ℓ.Prime] [IsTotallyReal F] [IsCMField H] in
private theorem exists_splittingHom_of_cocycle_aux
    (Sram T_set : Finset (HeightOneSpectrum (𝓞 F)))
    (rd : RichDiagram F H Sram T_set)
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
      (∀ (v : Sram) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (rd.top.wFin v.1).1.asIdeal],
        (∀ g : L ≃ₐ[F] L, IsInDecompGroup g Q → AlgEquiv.restrictNormalHom H g = 1 → κ g = 0) →
        letI := (rd.top.wFin v.1).2
        ∃ b_v : B₀, ∀ (g : L ≃ₐ[F] L) (hg : IsInDecompGroup g Q)
          (u_g : (localSplittingModule (F := F) (H := H) v.1 (rd.top.wFin v.1).1).V),
          (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v.1 (rd.top.wFin v.1).1)
            (localFundamentalClass (F := F) (H := H) v.1 (rd.top.wFin v.1).1)).hom u_g =
            TauCeti.AugmentationIdeal.singleSub ℤ _ 1
              (HeightOneSpectrum.decompositionHom v.1 (rd.top.wFin v.1).1
                ⟨AlgEquiv.restrictNormalHom H g,
                  restrictNormal_mem_stabilizer_of_isInDecompGroup F H hg⟩) →
          Φ.hom ((rd.top.ψFin v.1).hom u_g) = κ g + (repB (AlgEquiv.restrictNormalHom H g) b_v - b_v)) := by
  classical
  have : IsGalois H L := IsGalois.tower_top_of_isGalois F H L
  let ιH : H →ₐ[F] SeparableClosure F := IsSepClosed.lift; let ιL : L →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let ιH' : H →ₐ[F] SeparableClosure F := ιL.comp (IsScalarTower.toAlgHom F H L); obtain ⟨γ₀, hγ₀⟩ := AlgHom.exists_comp_eq_of_normal ιH ιH'
  let cf := globalClassFormation F; let old := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F H); let new := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F L)
  have htop_le : new.top ≤ old.top := by
    change new.top.toSubgroup ≤ old.top.toSubgroup
    rw [NormalLayer.top_ofOpenNormal, NormalLayer.top_ofOpenNormal, fixingOpenNormalSubgroup_toSubgroup ιL, fixingOpenNormalSubgroup_toSubgroup ιH']
    exact IntermediateField.fixingSubgroup_antitone (by rintro _ ⟨h, rfl⟩; exact ⟨algebraMap H L h, rfl⟩)
  let T : LayerRefinement old new := ⟨(NormalLayer.ground_ofOpenNormal _).trans (NormalLayer.ground_ofOpenNormal _).symm, htop_le⟩
  let eG : old.Gal ≃* GalG F H := layerGalEquiv ιH; let eL : new.Gal ≃* (L ≃ₐ[F] L) := layerGalEquiv ιL
  have heG_gal := rwCocycle_galHom_eq F H L T γ₀ hγ₀
  let eclsH : Rep.res eG.symm.toMonoidHom (old.rep (globalFormation F)) ⟶ ideleClassRep F H :=
    Rep.ofHom ⟨(globalLayerClassEquiv F H).toLinearMap, fun g ↦ LinearMap.ext fun x ↦ by
      have h := LinearMap.congr_fun (globalLayerClassEquiv_ρ F H (eG.symm g)) x; rwa [MulEquiv.apply_symm_apply] at h⟩
  let actγ : ideleClassRep F H ⟶ ideleClassRep F H :=
    Rep.ofHom ⟨(ideleClassRep F H).ρ γ₀⁻¹, fun g ↦ LinearMap.ext fun a ↦ by
      change ((ideleClassRep F H).ρ γ₀⁻¹ * (ideleClassRep F H).ρ g) a = ((ideleClassRep F H).ρ g * (ideleClassRep F H).ρ γ₀⁻¹) a
      rw [← map_mul, ← map_mul, (inferInstance : IsAbelianGalois F H).is_comm.comm γ₀⁻¹ g]⟩
  let eclsH' := eclsH ≫ actγ
  have hfundH' : groupCohomology.map eG.symm.toMonoidHom eclsH' 2 (cf.fundamentalClass old) = globalFundamentalClass F H := by
    have h1 := tateCoinf_globalFund_eq F H
    change groupCohomology.map eG.symm.toMonoidHom (eclsH ≫ actγ) 2 (cf.fundamentalClass old) = _
    rw [show groupCohomology.map eG.symm.toMonoidHom (eclsH ≫ actγ) 2 = groupCohomology.map eG.symm.toMonoidHom eclsH 2 ≫ groupCohomology.map (MonoidHom.id _) actγ 2 from by
      rw [← groupCohomology.map_comp]; exact groupCohomology.map_congr (by ext; rfl) (by ext x; rfl) 2]
    rw [ModuleCat.comp_apply]; erw [h1]; exact tateCoinf_H2_map_rho_central (ideleClassRep F H) γ₀⁻¹ (fun g ↦ (inferInstance : IsAbelianGalois F H).is_comm.comm γ₀⁻¹ g) _
  have hρbij : Function.Bijective ((ideleClassRep F H).ρ γ₀⁻¹) := Function.bijective_iff_has_inverse.2 ⟨(ideleClassRep F H).ρ γ₀,
    fun x ↦ by rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl,
    fun x ↦ by rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl⟩
  obtain ⟨ψH, hψH_bij, hψH_inc, hψH_proj⟩ := tateCoinfSplittingEquivOfIso eG.symm eclsH'
    (hρbij.comp (globalLayerClassEquiv F H).bijective) (cf.fundamentalClass old) (globalFundamentalClass F H) hfundH'
  let e_ψH := AddEquiv.ofBijective ψH.hom hψH_bij; obtain ⟨e_coinv, he₁, he₂, he₃, he₄⟩ := exists_coinflation_splittingEquiv_strong cf T
  let B_N : Rep ℤ new.Gal := Rep.res (eG.toMonoidHom.comp T.galHom) (Rep.of repB)
  let z_cocycle : groupCohomology.cocycles₁ B_N := ⟨fun g ↦ κ (eL g), (groupCohomology.mem_cocycles₁_iff _).2 fun g₁ g₂ ↦ by
    change κ (eL (g₁ * g₂)) = repB (eG (T.galHom g₁)) (κ (eL g₂)) + κ (eL g₁); rw [map_mul, hκ_coc, heG_gal g₁, add_comm]⟩
  let f_I : Rep.augmentationIdeal ℤ new.Gal ⟶ B_N := (AddEquiv.ofBijective (homAugmentationIdealToCocycles₁ B_N) (homAugmentationIdealToCocycles₁_bijective B_N)).symm z_cocycle
  have hf_I_univ (g : new.Gal) : f_I.hom (univCocycleOne new.Gal g) = κ (eL g) :=
    congrArg (fun z : groupCohomology.cocycles₁ B_N ↦ z.1 g) ((AddEquiv.ofBijective _ (homAugmentationIdealToCocycles₁_bijective B_N)).apply_symm_apply z_cocycle)
  let f_coinv : AugIdealCoinvariants T →+ B₀ := QuotientAddGroup.lift
    (Representation.Coinvariants.ker (Rep.res T.galHom.ker.subtype (Rep.augmentationIdeal ℤ new.Gal)).ρ).toAddSubgroup
    f_I.hom.toAddMonoidHom fun x hx ↦ coinvariantsKer_augIdeal_le T.galHom.ker f_I.hom.toAddMonoidHom (fun n hn v ↦ by
      change f_I.hom ((Rep.augmentationIdeal ℤ new.Gal).ρ n v) = f_I.hom v; rw [Rep.hom_comm_apply]
      change (Rep.of repB).ρ (eG (T.galHom n)) (f_I.hom v) = f_I.hom v; rw [MonoidHom.mem_ker.1 hn, map_one, map_one]; rfl) hx
  have hf_mk (z : (Rep.augmentationIdeal ℤ new.Gal).V) : f_coinv (Representation.Coinvariants.mk _ z) = f_I.hom z := by
    simp only [f_coinv, Representation.Coinvariants.mk]; erw [QuotientAddGroup.lift_mk']
  let Φ_add : (globalSplittingModule F H).V →+ B₀ := f_coinv.comp ((splittingCoinvProj cf T).comp (e_coinv.symm.toAddMonoidHom.comp e_ψH.symm.toAddMonoidHom))
  have hΦ_equiv (γ : GalG F H) (y : (globalSplittingModule F H).V) : Φ_add ((globalSplittingModule F H).ρ γ y) = (Rep.of repB).ρ γ (Φ_add y) := by
    obtain ⟨g, hg⟩ := T.galHom_surjective (eG.symm γ); have hγ : eG (T.galHom g) = γ := by rw [hg, eG.apply_symm_apply]
    have h1 : e_ψH.symm ((globalSplittingModule F H).ρ γ y) = (tateSplittingModule cf old).ρ (T.galHom g) (e_ψH.symm y) :=
      e_ψH.injective (by simp only [e_ψH, AddEquiv.apply_symm_apply]; exact ((Rep.hom_comm_apply ψH (T.galHom g) _).trans (by simp [hg]; exact congrArg _ (e_ψH.apply_symm_apply y))).symm)
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (e_coinv.symm (e_ψH.symm y))
    have h2 : e_coinv.symm ((tateSplittingModule cf old).ρ (T.galHom g) (e_ψH.symm y)) = Representation.Coinvariants.mk _ ((tateSplittingModule cf new).ρ g v) :=
      e_coinv.injective (by rw [e_coinv.apply_symm_apply, he₂]; change _ = (tateSplittingModule cf old).ρ _ (e_coinv (Submodule.Quotient.mk v)); rw [hv, e_coinv.apply_symm_apply])
    change f_coinv (splittingCoinvProj cf T (e_coinv.symm (e_ψH.symm ((globalSplittingModule F H).ρ γ y)))) = _
    rw [h1, h2, splittingCoinvProj_mk, hf_mk, Rep.hom_comm_apply]; erw [Rep.hom_comm_apply f_I]
    change (Rep.of repB).ρ (eG (T.galHom g)) (f_I.hom ((tateSplittingProj cf new).hom v)) = _
    rw [hγ]; congr 1; change _ = f_coinv (splittingCoinvProj cf T (e_coinv.symm (e_ψH.symm y)))
    rw [← hv, show Submodule.Quotient.mk v = Representation.Coinvariants.mk _ v from rfl, splittingCoinvProj_mk, hf_mk]
  let Φ : globalSplittingModule F H ⟶ Rep.of repB := rwMkRepHomOfAddHom _ _ Φ_add hΦ_equiv
  obtain ⟨Coinf, hC_eq, hC_proj, hC_ext, hC_v⟩ := rwCocycle_exists_coinf F H L T γ₀ hγ₀ ψH hψH_inc hψH_proj e_coinv he₂ he₃ he₄
  let f_IL : (Rep.augmentationIdeal ℤ (GalG F L)).V →+ B₀ := f_I.hom.toAddMonoidHom.comp (augIdealMap (k := ℤ) eL.symm.toMonoidHom).hom.toAddMonoidHom
  have hf_IL_inv (n : L ≃ₐ[H] L) (z : (Rep.augmentationIdeal ℤ (GalG F L)).V) : f_IL ((Rep.augmentationIdeal ℤ (GalG F L)).ρ (AlgEquiv.restrictScalars F n) z) = f_IL z := by
    change f_I.hom ((augIdealMap (k := ℤ) eL.symm.toMonoidHom).hom ((Rep.augmentationIdeal ℤ (GalG F L)).ρ (AlgEquiv.restrictScalars F n) z)) = _
    rw [Rep.hom_comm_apply (augIdealMap (k := ℤ) eL.symm.toMonoidHom)]; erw [Rep.hom_comm_apply f_I]
    change (Rep.of repB).ρ (eG (T.galHom (eL.symm (AlgEquiv.restrictScalars F n)))) (f_IL z) = _
    rw [heG_gal, MulEquiv.apply_symm_apply, rwCoinf_restrictNormalHom_restrictScalars, map_one]; rfl
  have hf_IL_univ (g : L ≃ₐ[F] L) : f_IL (univCocycleOne (GalG F L) g) = κ g := by
    change f_I.hom ((augIdealMap (k := ℤ) eL.symm.toMonoidHom).hom (TauCeti.AugmentationIdeal.singleSub ℤ (GalG F L) 1 g)) = κ g
    rw [augIdealMap_singleSub]; exact (hf_I_univ (eL.symm g)).trans (congrArg κ (eL.apply_symm_apply g))
  have hΦ_Coinf (y : (globalSplittingModule F L).V) : Φ_add (Coinf y) = f_IL ((Rep.splittingModuleProj (ideleClassRep F L) (globalFundamentalClass F L)).hom y) := by
    obtain ⟨v, hv₁, hv₂⟩ := hC_v y; change f_coinv (splittingCoinvProj cf T (e_coinv.symm (e_ψH.symm (Coinf y)))) = _; rw [hv₁]
    change f_coinv (splittingCoinvProj cf T (e_coinv.symm (e_ψH.symm (e_ψH (e_coinv _))))) = _
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, splittingCoinvProj_mk, hf_mk]; change f_I.hom ((tateSplittingProj cf new).hom v) = _; rw [hv₂]; rfl
  have hΦ_norm (d : IdeleClassGroup (𝓞 L) L) :
      Φ.hom ((Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom (Additive.ofMul (ideleClassNormMap H L d))) = 0 := by
    let c := ideleClassNormMap H L d; let : Fintype T.galHom.ker := Fintype.ofFinite _
    let toGalLH (n : T.galHom.ker) : L ≃ₐ[H] L :=
      { (eL n.1 : L ≃ₐ[F] L) with
        commutes' := fun h ↦ by
          have h1 := AlgEquiv.restrictNormal_commutes (eL n.1) H h
          rw [show (eL n.1).restrictNormal H = 1 from by change AlgEquiv.restrictNormalHom H (eL n.1) = 1; rw [← heG_gal, MonoidHom.mem_ker.1 n.2, map_one]] at h1
          exact h1.symm }
    have hbij : Function.Bijective toGalLH :=
      ⟨fun n m hnm ↦ Subtype.ext (eL.injective (AlgEquiv.ext fun z ↦ DFunLike.congr_fun hnm z)), fun σ ↦
        ⟨⟨eL.symm (AlgEquiv.restrictScalars F σ), MonoidHom.mem_ker.2 (eG.injective (by
          rw [heG_gal, MulEquiv.apply_symm_apply, rwCoinf_restrictNormalHom_restrictScalars, map_one]))⟩,
          AlgEquiv.ext fun z ↦ by change (eL (eL.symm (AlgEquiv.restrictScalars F σ))) z = _; rw [MulEquiv.apply_symm_apply]; rfl⟩⟩
    have hρρ (x : (ideleClassRep F H).V) : (ideleClassRep F H).ρ γ₀⁻¹ ((ideleClassRep F H).ρ γ₀ x) = x := by
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
    let a_old : (old.rep (globalFormation F)).V := (globalLayerClassEquiv F H).symm ((ideleClassRep F H).ρ γ₀ (Additive.ofMul c))
    have ha_old : eclsH'.hom a_old = Additive.ofMul c := by
      change (ideleClassRep F H).ρ γ₀⁻¹ (globalLayerClassEquiv F H a_old) = _; rw [LinearEquiv.apply_symm_apply]; exact hρρ _
    let b : (new.rep (globalFormation F)).V := (globalLayerClassEquiv F L).symm (Additive.ofMul d)
    have hrep : (T.repHom (globalFormation F)).hom a_old = ∑ n : T.galHom.ker, (new.rep (globalFormation F)).ρ n.1 b := by
      apply (globalLayerClassEquiv F L).injective
      rw [rwCocycle_layerClass_ext F H L γ₀ hγ₀ T a_old, map_sum, LinearEquiv.apply_symm_apply]; erw [hρρ]; show Additive.ofMul (ideleClassExtension H L c) = _
      have hterm (n : T.galHom.ker) : globalLayerClassEquiv F L ((new.rep (globalFormation F)).ρ n.1 b) =
          Additive.ofMul (ideleClassEquiv (eL n.1).toRingEquiv d) := by
        have h1 := LinearMap.congr_fun (globalLayerClassEquiv_ρ F L n.1) b; rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] at h1; rw [h1]
        change (ideleClassRep F L).ρ _ (globalLayerClassEquiv F L ((globalLayerClassEquiv F L).symm (Additive.ofMul d))) = _
        erw [LinearEquiv.apply_symm_apply]; exact tateCoinf_ideleClassRep_ρ_apply _ _
      have key : ideleClassExtension H L c = ∏ n : T.galHom.ker, ideleClassEquiv (eL n.1).toRingEquiv d := by
        dsimp only [c]; induction d using QuotientGroup.induction_on with | H x =>
        exact (ideleClassExtension_ideleClassNormMap (K := H) (L := L) x).trans (Fintype.prod_bijective toGalLH hbij
          (fun n ↦ ideleClassEquiv (eL n.1).toRingEquiv (x : IdeleClassGroup (𝓞 L) L)) _ (fun n ↦ by
            rw [ideleClassEquiv_mk]; exact congrArg _ (Units.ext (adeleGaloisAction_apply H L (toGalLH n) x).symm))).symm
      rw [Finset.sum_congr rfl fun n _ ↦ hterm n, key]; exact rwCocycle_ofMul_prod _ _
    let w : SplittingCoinvariants cf T := Representation.Coinvariants.mk _ ((tateSplittingIncl cf new).hom b)
    have hw : ((splittingNormCoinvariantsToInvariants cf T) w).1 = (tateSplittingIncl cf new).hom ((T.repHom (globalFormation F)).hom a_old) := by
      have hval : ((splittingNormCoinvariantsToInvariants cf T) w).1 = (Rep.res T.galHom.ker.subtype (tateSplittingModule cf new)).ρ.norm ((tateSplittingIncl cf new).hom b) := by
        simp only [w, splittingNormCoinvariantsToInvariants, Representation.Coinvariants.mk]; erw [QuotientAddGroup.lift_mk']; convert rfl
      rw [hval, hrep, map_sum, Representation.norm, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun n _ ↦ (Rep.hom_comm_apply (tateSplittingIncl cf new) n.1 b).symm
    have he_ψ : e_ψH.symm ((Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom (Additive.ofMul c)) =
        (tateSplittingIncl cf old).hom a_old := by rw [AddEquiv.symm_apply_eq]; exact ((hψH_inc a_old).trans (congrArg _ ha_old)).symm
    rw [rwMkRepHomOfAddHom_apply]; change f_coinv (splittingCoinvProj cf T (e_coinv.symm (e_ψH.symm _))) = 0
    rw [he_ψ, ← he₃ a_old w hw, AddEquiv.symm_apply_apply]; dsimp only [w]; rw [splittingCoinvProj_mk]
    change f_coinv (Representation.Coinvariants.mk _ ((tateSplittingProj cf new).hom ((tateSplittingIncl cf new).hom b))) = 0
    rw [← ConcreteCategory.comp_apply, tateSplittingIncl_comp_proj]; exact map_zero _
  refine ⟨Φ, fun c ↦ ?_, fun v Q _ _ hκ_loc ↦ ?_⟩
  · let f_add : (ideleClassRep F H).V →+ B₀ := Φ.hom.toAddMonoidHom.comp (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom.toAddMonoidHom
    let f_hom : IdeleClassGroup (𝓞 H) H →* Multiplicative B₀ :=
      { toFun := fun x ↦ Multiplicative.ofAdd (f_add (Additive.ofMul x))
        map_one' := Multiplicative.toAdd.injective (by change f_add 0 = 0; exact map_zero f_add)
        map_mul' := fun x y ↦ Multiplicative.toAdd.injective (by change f_add (Additive.ofMul x + Additive.ofMul y) = f_add (Additive.ofMul x) + f_add (Additive.ofMul y); exact map_add f_add _ _) }
    let g_hom : IdeleClassGroup (𝓞 H) H →* Multiplicative B₀ :=
      { toFun := fun x ↦ Multiplicative.ofAdd (α₀ ((rayClassSRep F H Sram T_set).asModuleEquiv.symm (Additive.ofMul (ideleClassToRayClassSHom F H Sram T_set x))))
        map_one' := Multiplicative.toAdd.injective (by change α₀ ((rayClassSRep F H Sram T_set).asModuleEquiv.symm (Additive.ofMul ((ideleClassToRayClassSHom F H Sram T_set) 1))) = 0; rw [map_one]; erw [ofMul_one]; rw [map_zero, map_zero])
        map_mul' := fun x y ↦ Multiplicative.toAdd.injective (by change α₀ ((rayClassSRep F H Sram T_set).asModuleEquiv.symm (Additive.ofMul (ideleClassToRayClassSHom F H Sram T_set (x * y)))) = _; rw [map_mul]; erw [ofMul_mul]; rw [map_add, map_add]; rfl) }
    obtain ⟨𝔪₀, h𝔪₀⟩ := exists_raySubgroup_le_of_isOpen _ (isOpen_range_ideleClassNormMap H L)
    let 𝔪₁ : Modulus H := Modulus.lcm (Modulus.lcm 𝔪₀ (smoothingModulusT F H T_set)) (smoothingModulusT F H Sram)
    let 𝔪 : Modulus H := { finitePart := 𝔪₁.finitePart * ∏ 𝔓 ∈ TauCeti.NumberField.ramifiedSupport H L, 𝔓.asIdeal, finitePart_ne_bot := by rw [← Ideal.zero_eq_bot, mul_ne_zero_iff, Finset.prod_ne_zero_iff]; exact ⟨𝔪₁.finitePart_ne_zero, fun 𝔓 _ ↦ by simpa using 𝔓.ne_bot⟩, infinitePart := 𝔪₁.infinitePart }
    have h𝔪₁𝔪 : 𝔪₁ ∣ 𝔪 := Modulus.dvd_iff.mpr ⟨dvd_mul_right _ _, Finset.Subset.refl _⟩
    have h𝔪₀𝔪 : 𝔪₀ ∣ 𝔪 := Modulus.dvd_trans (Modulus.dvd_lcm_left _ _) (Modulus.dvd_trans (Modulus.dvd_lcm_left _ _) h𝔪₁𝔪)
    have hT𝔪 : smoothingModulusT F H T_set ∣ 𝔪 := Modulus.dvd_trans (Modulus.dvd_lcm_right _ _) (Modulus.dvd_trans (Modulus.dvd_lcm_left _ _) h𝔪₁𝔪)
    have hS𝔪 : smoothingModulusT F H Sram ∣ 𝔪 := Modulus.dvd_trans (Modulus.dvd_lcm_right _ _) h𝔪₁𝔪
    have hf_ker : raySubgroup 𝔪 ≤ f_hom.ker := fun x hx ↦ by
      obtain ⟨d, hd⟩ := (raySubgroup_antitone h𝔪₀𝔪).trans h𝔪₀ hx
      exact Multiplicative.toAdd.injective (by change Φ.hom ((Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom (Additive.ofMul x)) = 0; rw [← hd]; exact hΦ_norm d)
    have hg_ker : raySubgroup 𝔪 ≤ g_hom.ker := fun x hx ↦ by
      have hray := (ker_rayClassQuotient (smoothingModulusT F H T_set)).symm.le (raySubgroup_antitone hT𝔪 hx); rw [MonoidHom.mem_ker] at hray ⊢
      change Multiplicative.ofAdd (α₀ ((rayClassSRep F H Sram T_set).asModuleEquiv.symm (Additive.ofMul (QuotientGroup.mk (rayClassQuotient (smoothingModulusT F H T_set) x))))) = 1
      rw [hray, QuotientGroup.mk_one]; erw [ofMul_one]; rw [map_zero, map_zero, ofAdd_zero]
    have hfg : f_hom = g_hom := ideleClassGroup_hom_ext_of_raySubgroup_le hf_ker hg_ker fun 𝔓 h𝔓_supp π hπ ↦ by
      have h𝔓T_supp : 𝔓 ∉ (smoothingModulusT F H T_set).support := fun hm ↦ h𝔓_supp (Modulus.support_mono hT𝔪 hm)
      have h𝔓S_supp : 𝔓 ∉ (smoothingModulusT F H Sram).support := fun hm ↦ h𝔓_supp (Modulus.support_mono hS𝔪 hm)
      have h𝔓 : 𝔓.asIdeal ∈ integralIdealsPrimeTo (smoothingModulusT F H T_set) := by
        rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
        refine ⟨𝔓.ne_bot, by by_contra htop; exact h𝔓T_supp ((Modulus.mem_support_iff _ 𝔓).mpr (Ideal.dvd_iff_le.mpr (le_sup_right.trans (𝔓.isMaximal.eq_of_le htop le_sup_left).symm.le)))⟩
      have h𝔓_not_Sram : 𝔓 ∉ primesOverFinset F H Sram := by
        rintro ⟨v, hv, hlo⟩; apply h𝔓S_supp; rw [Modulus.mem_support_iff]
        refine dvd_trans ?_ (Finset.dvd_prod_of_mem (rayIdeal F H) hv); rw [Ideal.dvd_iff_le, rayIdeal, Ideal.map_le_iff_le_comap]; exact hlo.over.le
      have h𝔓_unram : 𝔓 ∉ TauCeti.NumberField.ramifiedSupport H L := fun hm ↦ h𝔓_supp ((Modulus.mem_support_iff 𝔪 𝔓).mpr (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hm) _))
      obtain ⟨Q, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 H) (𝓞 L) 𝔓
      have : Algebra.IsUnramifiedAt (𝓞 H) Q.asIdeal := TauCeti.NumberField.isUnramifiedAway_ramifiedSupport _ h𝔓_unram Q.asIdeal
      obtain ⟨τ, hτ⟩ := NumberField.exists_isArithFrobAt H Q.asIdeal Q.ne_bot
      have hτ_frob : ∀ x : 𝓞 L, RingOfIntegers.mapRingEquiv τ.toRingEquiv x - x ^ Ideal.absNorm (Q.under (𝓞 H)).asIdeal ∈ Q.asIdeal := fun x ↦ by
        have hcard : Nat.card (𝓞 H ⧸ Q.asIdeal.under (𝓞 H)) = Ideal.absNorm (Q.under (𝓞 H)).asIdeal := by rw [Ideal.absNorm_eq_natCard]; rfl
        rw [← hcard]; exact hτ x
      let v := (Q.under (𝓞 H)).under (𝓞 F); have : Q.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans Q.asIdeal (Q.under (𝓞 H)).asIdeal v.asIdeal
      have : IsUnramified ((Q.under (𝓞 H)).adicCompletion H) (Q.adicCompletion L) := HeightOneSpectrum.isUnramified_adicCompletion_of_isUnramifiedAt (Q.under (𝓞 H)) Q
      obtain ⟨-, -, -, hloc_eval, -⟩ := rwCocycle_eval_local_of_coinf F H L κ Φ_add f_IL hf_IL_inv hf_IL_univ Coinf hC_eq hC_proj hC_ext hΦ_Coinf v (Q.under (𝓞 H)) Q
      have hfrob : (HeightOneSpectrum.decompositionEquiv (Q.under (𝓞 H)) Q).symm (frobeniusAlgEquiv (K := (Q.under (𝓞 H)).adicCompletion H) (L := Q.adicCompletion L)) = ⟨τ, hτ.mem_stabilizer⟩ :=
        (HeightOneSpectrum.decompositionEquiv (Q.under (𝓞 H)) Q).symm_apply_eq.2 <| (HeightOneSpectrum.decompositionHom_eq_frobeniusAlgEquiv (Q.under (𝓞 H)) Q hτ).symm.trans (congrFun (HeightOneSpectrum.coe_decompositionEquiv (Q.under (𝓞 H)) Q) _).symm
      have hf_val : f_hom (IdeleClassGroup.ofAdicCompletion (𝓞 H) H (Q.under (𝓞 H)) π) = Multiplicative.ofAdd (κ (AlgEquiv.restrictScalars F τ)) := by
        have hev := hloc_eval π (frobeniusAlgEquiv (K := (Q.under (𝓞 H)).adicCompletion H) (L := Q.adicCompletion L)) (normResidue_uniformizer ((Q.under (𝓞 H)).adicCompletion H) (Q.adicCompletion L) hπ).symm
        rw [hfrob] at hev; exact congrArg Multiplicative.ofAdd hev
      have hg_val : g_hom (IdeleClassGroup.ofAdicCompletion (𝓞 H) H (Q.under (𝓞 H)) π) =
          Multiplicative.ofAdd (α₀ (rayClassSModuleClass F H Sram T_set (Q.under (𝓞 H)) h𝔓)) := by
        let I := NumberFieldArithmetic.integralIdealsAwayHom H (smoothingModulusT F H T_set).support ⟨(Q.under (𝓞 H)).asIdeal, h𝔓⟩
        have hI : ((I : (FractionalIdeal (nonZeroDivisors (𝓞 H)) H)ˣ) : FractionalIdeal (nonZeroDivisors (𝓞 H)) H) = ((Q.under (𝓞 H)).asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 H)) H) := NumberFieldArithmetic.coe_integralIdealsAwayHom _ _
        have hq := rayClassQuotient_ofAdicCompletion_of_isUniformizer hπ I hI; rw [← idealClass_apply] at hq
        change Multiplicative.ofAdd (α₀ ((rayClassSRep F H Sram T_set).asModuleEquiv.symm (Additive.ofMul (QuotientGroup.mk (rayClassQuotient (smoothingModulusT F H T_set) (IdeleClassGroup.ofAdicCompletion (𝓞 H) H (Q.under (𝓞 H)) π)))))) = _; rw [hq]; rfl
      rw [hf_val, hg_val, hκ_frob τ (Q.under (𝓞 H)) h𝔓 h𝔓_not_Sram Q.asIdeal inferInstance hτ_frob]
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hfg c.toMul)
  · have : (rd.top.wFin v.1).1.asIdeal.LiesOver v.1.asIdeal := (rd.top.wFin v.1).2
    have hQ_ne_bot : Q ≠ ⊥ := fun h ↦ (rd.top.wFin v.1).1.ne_bot <| by
      have hov := Ideal.LiesOver.over (P := Q) (p := (rd.top.wFin v.1).1.asIdeal)
      rw [hov, h]; exact Ideal.comap_bot_of_injective _ fun x y hxy ↦ Subtype.ext ((algebraMap H L).injective (congrArg Subtype.val hxy))
    let wL : HeightOneSpectrum (𝓞 L) := ⟨Q, ‹Q.IsPrime›, hQ_ne_bot⟩
    have : wL.asIdeal.LiesOver v.1.asIdeal := Ideal.LiesOver.trans wL.asIdeal (rd.top.wFin v.1).1.asIdeal v.1.asIdeal
    obtain ⟨ψ', hψ'_incl, hψ'_proj, -, hψ'_eval⟩ := rwCocycle_eval_local_of_coinf F H L κ Φ_add f_IL hf_IL_inv hf_IL_univ Coinf hC_eq hC_proj hC_ext hΦ_Coinf v.1 (rd.top.wFin v.1).1 wL
    obtain ⟨c₀, hc₀⟩ := rwCocycle_exists_splittingDiff_coboundary F H v.1 (rd.top.wFin v.1).1 (rd.top.ψFin v.1) ψ' ((rd.top.ψFin_incl v.1).trans hψ'_incl.symm) (rd.top.ψFin_proj v.1) hψ'_proj
    refine ⟨Φ.hom ((Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom c₀), fun g hg u_g hu_g ↦ ?_⟩
    have hg_stab : g ∈ MulAction.stabilizer (GalG F L) wL.asIdeal := MulAction.mem_stabilizer_iff.mpr (by rw [Ideal.pointwise_smul_def]; exact hg)
    let d : MulAction.stabilizer (GalG F H) (rd.top.wFin v.1).1.asIdeal := ⟨AlgEquiv.restrictNormalHom H g, restrictNormal_mem_stabilizer_of_isInDecompGroup F H hg⟩
    have hd : d = rwCoinfResStab v.1 (rd.top.wFin v.1).1 wL ⟨g, hg_stab⟩ := Subtype.ext (coe_rwCoinfResStab v.1 (rd.top.wFin v.1).1 wL ⟨g, hg_stab⟩).symm
    have hdiff := hc₀ d u_g hu_g
    have hψ'g : Φ.hom (ψ'.hom u_g) = κ g := by
      have hu_g' := hu_g; change (Rep.splittingModuleProj _ _).hom u_g = TauCeti.AugmentationIdeal.singleSub ℤ _ 1 (HeightOneSpectrum.decompositionHom v.1 (rd.top.wFin v.1).1 d) at hu_g'
      rw [hd] at hu_g'; dsimp only [Φ]; rw [rwMkRepHomOfAddHom_apply]; exact hψ'_eval hκ_loc g hg_stab u_g hu_g'
    have hsub : (rd.top.ψFin v.1).hom u_g = ψ'.hom u_g + ((globalSplittingModule F H).ρ d.1 ((Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom c₀) - (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom c₀) := eq_add_of_sub_eq' hdiff
    rw [hsub, map_add, map_sub, hψ'g, Rep.hom_comm_apply]

section
open scoped IsMulCommutative

/-- Galois representation of `Gal(H/F)` on an `ellMinusGroupRing F H ℓ`-module `M`. -/
def repOfMinusModuleAction (M : Type) [AddCommGroup M] [Module (ellMinusGroupRing F H ℓ) M] :
    Representation ℤ (GalG F H) M where
  toFun g := (AddMonoidHom.mk' (fun m : M ↦ groupRingSMul (ellMinusGroupRing F H ℓ) g m) (fun x y ↦ smul_add _ x y)).toIntLinearMap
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
`α` on `C_H` and matching `κ` up to a `G_v`-coboundary on `rd.top.ψFin v` at every `v ∈ Sram`. -/
theorem exists_splittingHom_of_cocycle
    (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (rd : RichDiagram F H Sram D.T)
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
      (∀ (v : Sram) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (rd.top.wFin v.1).1.asIdeal],
        (∀ g : L ≃ₐ[F] L, IsInDecompGroup g Q → AlgEquiv.restrictNormalHom H g = 1 → κ g = 0) →
        letI := (rd.top.wFin v.1).2
        ∃ b_v : B₀, ∀ (g : L ≃ₐ[F] L) (hg : IsInDecompGroup g Q)
          (u_g : (localSplittingModule (F := F) (H := H) v.1 (rd.top.wFin v.1).1).V),
          (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v.1 (rd.top.wFin v.1).1)
            (localFundamentalClass (F := F) (H := H) v.1 (rd.top.wFin v.1).1)).hom u_g =
            TauCeti.AugmentationIdeal.singleSub ℤ _ 1
              (HeightOneSpectrum.decompositionHom v.1 (rd.top.wFin v.1).1
                ⟨AlgEquiv.restrictNormalHom H g,
                  restrictNormal_mem_stabilizer_of_isInDecompGroup F H hg⟩) →
          Φ.hom ((rd.top.ψFin v.1).hom u_g) =
            κ g + (groupRingSMul (ellMinusGroupRing F H ℓ) (AlgEquiv.restrictNormalHom H g) b_v - b_v)) :=
  exists_splittingHom_of_cocycle_aux F H Sram D.T rd B₀ (repOfMinusModuleAction ℓ F H B₀)
    { toFun := fun x ↦ α ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ x)
      map_zero' := by rw [TensorProduct.tmul_zero, map_zero]
      map_add' := fun x y ↦ by rw [TensorProduct.tmul_add, map_add] }
    L κ hκ_coc (fun τ 𝔓 h𝔓 hS Q _ _ hU hFrob ↦ hκ_frob τ 𝔓 h𝔓 hS Q hU hFrob)

end

end Lib.BrumerStark.RitterWeiss
