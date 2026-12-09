module

public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.RationalPoint.Basic
public import TauCeti.AlgebraicGeometry.TangentSpace.Basic
public import TauCeti.RingTheory.LocalRing.Basic
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxLowerBridge3
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.TangentSpace.Affine

/-!
# Zariski tangent vectors at a rational point as derivations of an affine chart

For an `L`-scheme `Q` with a section `q₀sec` landing in an affine open `U`, the augmentation
`Γ(Q, U) →ₐ[L] L` and an injective `L`-linear map from the Zariski tangent space at the rational
point into `Derivation L Γ(Q, U) L`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Opposite DualNumber TrivSqZeroExt TauCeti TauCeti.AlgebraicGeometry TauCeti.GroupScheme
open AlgebraicGeometry.Scheme.Modules Lib.HilbertModularForms.Geometry.Engine
open scoped TensorProduct MonObj

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- The augmentation `Γ(Q, U) →ₐ[L] L` of an affine chart `U` at a section `q₀sec` of `Q`. -/
def augAlgHom {L : Type u} [Field L] (Q : Over (Spec (.of L))) (q₀sec : Spec (.of L) ⟶ Q.left)
    (hq₀sec : q₀sec ≫ Q.hom = 𝟙 (Spec (.of L))) {U : Q.left.Opens} (hq₀U : q₀sec (IsLocalRing.closedPoint L) ∈ U) :
    letI : Algebra L Γ(Q.left, U) := ((Q.left.baseRingToStructurePresheaf L).app (op U)).hom.toAlgebra
    Γ(Q.left, U) →ₐ[L] L :=
  letI : Algebra L Γ(Q.left, U) := ((Q.left.baseRingToStructurePresheaf L).app (op U)).hom.toAlgebra
  let hle : ⊤ ≤ q₀sec ⁻¹ᵁ U := fun x _ ↦ by rw [Subsingleton.elim x (IsLocalRing.closedPoint L)]; exact hq₀U
  let augRing := q₀sec.appLE U ⊤ hle ≫ (Scheme.ΓSpecIso (.of L)).hom
  { __ := augRing.hom
    commutes' := fun r ↦ by
      let _ : Q.left.Over (Spec (.of L)) := ⟨Q.hom⟩
      let hUtop : U ≤ Q.hom ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
      show augRing.hom (((Q.left.baseRingToStructurePresheaf L).app (op U)).hom r) = r
      rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, ← RingHom.comp_apply, ← CommRingCat.hom_comp]
      change (((Scheme.ΓSpecIso (.of L)).inv ≫ Q.hom.appLE ⊤ U hUtop) ≫ q₀sec.appLE U ⊤ hle ≫ (Scheme.ΓSpecIso (.of L)).hom).hom r = r
      rw [Category.assoc, Scheme.Hom.appLE_comp_appLE_assoc, Scheme.Hom.appLE_eq_id_of_eq_id hq₀sec]
      simp }

/-- An injective `L`-linear map from the Zariski tangent space at a rational point to derivations of an affine chart. -/
lemma exists_inj_linear_derivation {L : Type u} [Field L] (Q : Over (Spec (.of L))) (q₀sec : Spec (.of L) ⟶ Q.left) (hq₀sec : q₀sec ≫ Q.hom = 𝟙 (Spec (.of L)))
    {U : Q.left.Opens} (hU : IsAffineOpen U) (hq₀U : q₀sec (IsLocalRing.closedPoint L) ∈ U) :
    letI : Module L (ZariskiTangentSpace Q.left (q₀sec (IsLocalRing.closedPoint L))) := Module.compHom _ (residueFieldRingEquivOfSection hq₀sec).symm.toRingHom
    letI : Algebra L Γ(Q.left, U) := ((Q.left.baseRingToStructurePresheaf L).app (op U)).hom.toAlgebra
    let aug : Γ(Q.left, U) →ₐ[L] L := augAlgHom Q q₀sec hq₀sec hq₀U
    letI : Algebra Γ(Q.left, U) L := aug.toRingHom.toAlgebra
    letI : IsScalarTower L Γ(Q.left, U) L := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r ↦ (aug.commutes r).symm)
    let hle : ⊤ ≤ q₀sec ⁻¹ᵁ U := fun x _ ↦ by rw [Subsingleton.elim x (IsLocalRing.closedPoint L)]; exact hq₀U
    let augRing := q₀sec.appLE U ⊤ hle ≫ (Scheme.ΓSpecIso (.of L)).hom
    (∃ f : ZariskiTangentSpace Q.left (q₀sec (IsLocalRing.closedPoint L)) →ₗ[L] Derivation L Γ(Q.left, U) L, Function.Injective f) ∧
      Spec.map augRing ≫ hU.fromSpec = q₀sec ∧ hU.fromSpec ≫ Q.hom = Spec.map (CommRingCat.ofHom (algebraMap L Γ(Q.left, U))) := by
  let hle : ⊤ ≤ q₀sec ⁻¹ᵁ U := fun x _ ↦ by rw [Subsingleton.elim x (IsLocalRing.closedPoint L)]; exact hq₀U
  let augRing := q₀sec.appLE U ⊤ hle ≫ (Scheme.ΓSpecIso (.of L)).hom
  let _ : Algebra L Γ(Q.left, U) := ((Q.left.baseRingToStructurePresheaf L).app (op U)).hom.toAlgebra
  let aug : Γ(Q.left, U) →ₐ[L] L := augAlgHom Q q₀sec hq₀sec hq₀U
  have hfac : Spec.map augRing ≫ hU.fromSpec = q₀sec := by dsimp only [augRing]; rw [Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec q₀sec hU (isAffineOpen_top _) hle, IsAffineOpen.fromSpec_top, ← Category.assoc, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  have hfrom : hU.fromSpec ≫ Q.hom = Spec.map (CommRingCat.ofHom (algebraMap L Γ(Q.left, U))) := by
    let _ : Q.left.Over (Spec (.of L)) := ⟨Q.hom⟩; rw [← IsAffineOpen.SpecMap_appLE_fromSpec Q.hom (isAffineOpen_top _) hU (by simp), IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv (.of L), ← Spec.map_comp]
    congr 1; exact CommRingCat.hom_ext (RingHom.ext fun r ↦ by change (Q.hom.appLE ⊤ U (by simp)).hom ((Scheme.ΓSpecIso (.of L)).inv r) = ((Q.left.baseRingToStructurePresheaf L).app (op U)).hom r; rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]; rfl)
  refine ⟨?_, hfac, hfrom⟩
  let pt : Spec (.of L) := IsLocalRing.closedPoint L; let x₁ := AlgHom.kernelPoint aug; let A := Γ(Q.left, U)
  have hx₁ : Spec.map augRing pt = x₁ := PrimeSpectrum.ext <| by change Ideal.comap augRing.hom (IsLocalRing.closedPoint L).asIdeal = x₁.asIdeal; rw [AlgHom.kernelPoint_asIdeal, show (IsLocalRing.closedPoint L).asIdeal = ⊥ from IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot]; rfl
  have hq₀_eq : hU.fromSpec x₁ = q₀sec pt := (congrArg hU.fromSpec hx₁.symm).trans (by change (Spec.map augRing ≫ hU.fromSpec) pt = _; rw [hfac])
  let S₀ := Q.left.presheaf.stalk (q₀sec pt); let S₁ := (Spec (.of A)).presheaf.stalk x₁
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec; have : IsIso (hU.fromSpec.stalkMap x₁) := inferInstance
  let eStalk : S₀ ≃+* S₁ := (Q.left.presheaf.stalkCongr (Inseparable.of_eq hq₀_eq.symm)).commRingCatIsoToRingEquiv.trans (asIso (hU.fromSpec.stalkMap x₁)).commRingCatIsoToRingEquiv
  let eRes₀ := residueFieldRingEquivOfSection hq₀sec; let m₀ := IsLocalRing.maximalIdeal S₀; let m₁ := IsLocalRing.maximalIdeal S₁
  have hm₁₀ (x : S₁) (hx : x ∈ m₁) : eStalk.symm x ∈ m₀ := (IsLocalRing.mem_maximalIdeal _).mpr fun hu ↦ (IsLocalRing.mem_maximalIdeal _).mp hx (by simpa using hu.map eStalk.toRingHom)
  have hsq₁₀ (x : S₁) (hx : x ∈ m₁ ^ 2) : eStalk.symm x ∈ m₀ ^ 2 := by
    change x ∈ Ideal.comap eStalk.symm.toRingHom (m₀ ^ 2)
    exact (pow_two m₁ ▸ Ideal.mul_le.mpr fun a ha b hb ↦ by rw [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_mul, pow_two]; exact Ideal.mul_mem_mul (hm₁₀ a ha) (hm₁₀ b hb)) hx
  let cotAdd : m₁.Cotangent →+ ZariskiCotangentSpace Q.left (q₀sec pt) := QuotientAddGroup.lift _
    { toFun := fun x ↦ m₀.toCotangent ⟨eStalk.symm x.1, hm₁₀ x.1 x.2⟩
      map_zero' := by change m₀.toCotangent ⟨eStalk.symm 0, _⟩ = 0; rw [show (⟨eStalk.symm 0, hm₁₀ 0 (Submodule.zero_mem m₁)⟩ : m₀) = 0 from Subtype.ext (map_zero eStalk.symm), map_zero]
      map_add' := fun a b ↦ by simp only [Submodule.coe_add, map_add]; rw [show (⟨eStalk.symm a.1 + eStalk.symm b.1, _⟩ : m₀) = ⟨eStalk.symm a.1, _⟩ + ⟨eStalk.symm b.1, _⟩ from rfl, map_add] }
    (fun x hx ↦ by
      change m₀.toCotangent ⟨eStalk.symm x.1, hm₁₀ x.1 x.2⟩ = 0
      rw [Ideal.toCotangent_eq_zero]; refine hsq₁₀ x.1 ?_; rw [pow_two]
      exact Submodule.smul_induction_on hx (fun r hr y _ ↦ Ideal.mul_mem_mul hr y.2) (fun _ _ ha hb ↦ Ideal.add_mem _ ha hb))
  have hcotAdd_surj : Function.Surjective cotAdd := fun z ↦ by
    obtain ⟨⟨y, hy⟩, rfl⟩ := m₀.toCotangent_surjective z
    refine ⟨m₁.toCotangent ⟨eStalk y, (IsLocalRing.mem_maximalIdeal _).mpr fun hu ↦ (IsLocalRing.mem_maximalIdeal _).mp hy (by simpa using hu.map eStalk.symm.toRingHom)⟩, ?_⟩
    exact congrArg m₀.toCotangent (Subtype.ext (eStalk.symm_apply_apply y))
  have hres_base (c : L) : eRes₀ (IsLocalRing.residue S₀ (eStalk.symm (algebraMap L S₁ c))) = c := by
    have hg_eq : eStalk ((Q.left.presheaf.germ U (q₀sec pt) hq₀U).hom (algebraMap L A c)) = algebraMap L S₁ c := by
      change ((Q.left.presheaf.germ U (q₀sec pt) hq₀U ≫
          (Q.left.presheaf.stalkCongr (Inseparable.of_eq hq₀_eq.symm)).hom) ≫
          hU.fromSpec.stalkMap x₁).hom (algebraMap L A c) = _
      rw [TopCat.Presheaf.stalkCongr_hom]
      erw [TopCat.Presheaf.germ_stalkSpecializes]
      rw [Scheme.Hom.germ_stalkMap, hU.fromSpec_app_self, Category.assoc]
      erw [TopCat.Presheaf.germ_res]
      rfl
    have hsymm : eStalk.symm (algebraMap L S₁ c) = (Q.left.presheaf.germ U (q₀sec pt) hq₀U).hom (algebraMap L A c) :=
      eStalk.symm_apply_eq.mpr hg_eq.symm
    rw [hsymm, residueFieldRingEquivOfSection_apply]
    change ((Q.left.residue (q₀sec pt) ≫ Scheme.descResidueField (Scheme.stalkClosedPointTo q₀sec)).hom)
      ((Q.left.presheaf.germ U (q₀sec pt) hq₀U).hom (algebraMap L A c)) = c
    rw [Scheme.residue_descResidueField, ← ConcreteCategory.comp_apply, Scheme.germ_stalkClosedPointTo q₀sec U hq₀U]
    have happ : q₀sec.app U ≫ ((Spec (.of L)).presheaf.mapIso
        (eqToIso (Scheme.preimage_eq_top_of_closedPoint_mem q₀sec hq₀U).symm).op ≪≫
        Scheme.ΓSpecIso (.of L)).hom = augRing := by
      rw [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
        Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map_assoc]
    rw [happ]; exact aug.commutes c
  have hcot_smul (c : L) (m : m₁.Cotangent) : cotAdd (c • m) = eRes₀.symm c • cotAdd m := by
    obtain ⟨⟨x, hx⟩, rfl⟩ := m₁.toCotangent_surjective m
    rw [← algebraMap_smul S₁ c, ← (m₁.toCotangent).map_smul, show algebraMap L S₁ c • (⟨x, hx⟩ : m₁) = ⟨algebraMap L S₁ c * x, Ideal.mul_mem_left _ _ hx⟩ from rfl]
    change m₀.toCotangent ⟨eStalk.symm (algebraMap L S₁ c * x), _⟩ = _
    have hsm : (⟨eStalk.symm (algebraMap L S₁ c * x), hm₁₀ _ (Ideal.mul_mem_left _ _ hx)⟩ : m₀) = eStalk.symm (algebraMap L S₁ c) • ⟨eStalk.symm x, hm₁₀ x hx⟩ := Subtype.ext (map_mul _ _ _)
    rw [hsm, ← IsLocalRing.toCotangentSpace_apply, map_smulₛₗ (IsLocalRing.toCotangentSpace S₀), ← eRes₀.symm_apply_apply (IsLocalRing.residue S₀ _), hres_base c]; rfl
  let _ : Module L (ZariskiTangentSpace Q.left (q₀sec pt)) := Module.compHom _ (residueFieldRingEquivOfSection hq₀sec).symm.toRingHom
  let tanToDual : ZariskiTangentSpace Q.left (q₀sec pt) →ₗ[L] Module.Dual L (RingHom.ker aug.toRingHom).Cotangent :=
    { toFun := fun v ↦
        { toFun := fun m ↦ eRes₀ (v (cotAdd (AlgHom.kernelCotangentLinearEquivZariski aug m)))
          map_add' := fun _ _ ↦ by erw [(AlgHom.kernelCotangentLinearEquivZariski aug).map_add, cotAdd.map_add, _root_.map_add, _root_.map_add]
          map_smul' := fun c m ↦ by erw [(AlgHom.kernelCotangentLinearEquivZariski aug).map_smul, hcot_smul, LinearMap.map_smul, smul_eq_mul, map_mul, eRes₀.apply_symm_apply]; rfl }
      map_add' := fun v₁ v₂ ↦ by ext m; exact map_add eRes₀ _ _
      map_smul' := fun c v ↦ by ext m; change eRes₀ ((eRes₀.symm c • v) _) = c • eRes₀ (v _); simp [smul_eq_mul, map_mul, eRes₀.apply_symm_apply] }
  refine ⟨(dualToDerivation aug).comp tanToDual, (dualToDerivation_injective aug).comp fun v₁ v₂ h ↦ LinearMap.ext fun z ↦ eRes₀.injective ?_⟩
  obtain ⟨m₁', hm₁'⟩ := hcotAdd_surj z; obtain ⟨m, hm⟩ := (AlgHom.kernelCotangentLinearEquivZariski aug).surjective m₁'
  have h1 := LinearMap.congr_fun h m; dsimp only [tanToDual, LinearMap.coe_mk, AddHom.coe_mk] at h1; rwa [hm, hm₁'] at h1

end Lib.HilbertModularForms.Geometry.Crystalline
