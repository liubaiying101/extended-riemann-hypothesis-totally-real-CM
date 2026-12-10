module

public import Lib.HilbertModularForms.Silliman.ConstTerm.RMDiamondOrbitGroup
import Mathlib.Tactic.Lemma

/-!
# Exact Quotient Identification `D_prin(𝔭) ≃* (𝓞 F ⧸ 𝔭)ˣ / im((𝓞 F)ˣ_+)` (`DPrinGroup`)

Constructs `h1UnitSubgroup F 𝔭 : Subgroup (𝓞 F ⧸ 𝔭.1)ˣ` (the image of totally positive units
`(𝓞 F)ˣ_+`) and the canonical isomorphism
`dPrinEquivQuot F 𝔭 : ((𝓞 F ⧸ 𝔭.1)ˣ ⧸ h1UnitSubgroup F 𝔭) ≃* (narrowRayToNarrowClass 𝔭).ker`.
-/

@[expose] public section

noncomputable section

open NumberField TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Silliman.ConstTerm
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section DPrinGroup

variable (F : Type) [Field F] [NumberField F] (𝔭 : (Ideal (𝓞 F))⁰)

/-- Image of totally positive global units `(𝓞 F)ˣ_+ → (𝓞 F ⧸ 𝔭.1)ˣ`. -/
def h1UnitSubgroup : Subgroup (𝓞 F ⧸ 𝔭.1)ˣ :=
  (MonoidHom.range (unitsResidueSignHom (narrowRayModulus 𝔭))).comap
    (MonoidHom.inl (𝓞 F ⧸ (narrowRayModulus 𝔭).finitePart)ˣ ((narrowRayModulus 𝔭).infinitePart → ℤˣ))

instance h1UnitSubgroup_normal : (h1UnitSubgroup F 𝔭).Normal :=
  Subgroup.normal_of_isMulCommutative _

lemma mem_h1UnitSubgroup_iff (u : (𝓞 F ⧸ 𝔭.1)ˣ) :
    u ∈ h1UnitSubgroup F 𝔭 ↔
      ∃ ε : (𝓞 F)ˣ, unitsResidueSignHom (narrowRayModulus 𝔭) ε = (u, 1) :=
  Iff.rfl

lemma ker_residueRayClass_eq_h1UnitSubgroup :
    (residueRayClass (narrowRayModulus 𝔭)).ker = h1UnitSubgroup F 𝔭 := by
  ext u
  rw [MonoidHom.mem_ker, residueRayClass_apply, ← MonoidHom.mem_ker,
    ker_residueSignRayClass (narrowRayModulus 𝔭)]
  rfl

private lemma narrowRayToNarrowClass_dvd (𝔭 : (Ideal (𝓞 F))⁰) :
    narrowModulus F ∣ narrowRayModulus 𝔭 :=
  (Modulus.dvd_iff (K := F) (𝔪 := narrowModulus F) (𝔫 := narrowRayModulus 𝔭)).mpr
    ⟨by rw [narrowModulus_finitePart, narrowRayModulus_finitePart]; exact Ideal.dvd_iff_le.mpr le_top,
      Finset.Subset.refl _⟩

lemma residueRayClass_mem_ker_narrowRayToNarrowClass (u : (𝓞 F ⧸ 𝔭.1)ˣ) :
    residueRayClass (narrowRayModulus 𝔭) u ∈ (narrowRayToNarrowClass 𝔭).ker := by
  rw [MonoidHom.mem_ker, narrowRayToNarrowClass, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, narrowEquivNarrowClassGroup.map_eq_one_iff]
  erw [residueRayClass_apply, classMap_residueSignRayClass (narrowRayToNarrowClass_dvd F 𝔭)]
  have hsub : Subsingleton (𝓞 F ⧸ (narrowModulus F).finitePart) :=
    Ideal.Quotient.subsingleton_iff.mpr narrowModulus_finitePart
  dsimp only
  have h1 : finiteUnitsMap (K := F) (Modulus.dvd_iff.mp (narrowRayToNarrowClass_dvd F 𝔭)).1
      (u : (𝓞 F ⧸ (narrowRayModulus 𝔭).finitePart)ˣ) = 1 := Subsingleton.elim _ _
  rw [h1]
  change (residueSignRayClass (narrowModulus F)) (1, 1) = 1
  rw [show ((1, 1) : (𝓞 F ⧸ (narrowModulus F).finitePart)ˣ × ((narrowModulus F).infinitePart → ℤˣ)) = 1 from rfl,
    map_one]

lemma residueRayClass_surj_ker_narrowRayToNarrowClass :
    Function.Surjective (MonoidHom.codRestrict (residueRayClass (narrowRayModulus 𝔭))
      (narrowRayToNarrowClass 𝔭).ker (residueRayClass_mem_ker_narrowRayToNarrowClass F 𝔭)) := by
  rintro ⟨d, hd⟩
  have hcls : classMap (narrowRayToNarrowClass_dvd F 𝔭) d = 1 := by
    rw [MonoidHom.mem_ker, narrowRayToNarrowClass, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom] at hd
    exact narrowEquivNarrowClassGroup.injective (hd.trans (map_one _).symm)
  have hwide : rayClassToClassGroup (narrowRayModulus 𝔭) d = 1 := by
    have hcomp : rayClassToClassGroup (narrowRayModulus 𝔭) =
        (rayClassToClassGroup (narrowModulus F)).comp
          (classMap (narrowRayToNarrowClass_dvd F 𝔭)) := by
      refine MonoidHom.ext fun x ↦ ?_
      obtain ⟨I, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔭) x
      rw [MonoidHom.comp_apply, classMap_rayClassMk, rayClassToClassGroup_rayClassMk,
        rayClassToClassGroup_rayClassMk]
      exact congrArg (ClassGroup.mk F)
        (Units.ext (by rw [TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion]))
    rw [hcomp, MonoidHom.comp_apply, hcls, map_one]
  rw [← MonoidHom.mem_ker, ← range_residueSignRayClass (narrowRayModulus 𝔭),
    MonoidHom.mem_range] at hwide
  obtain ⟨⟨u, s⟩, hus⟩ := hwide
  have hns : residueSignRayClass (narrowModulus F) (1, fun w ↦ s w) = 1 := by
    have hc := congrArg (classMap (narrowRayToNarrowClass_dvd F 𝔭)) hus
    rw [hcls, classMap_residueSignRayClass] at hc
    have hsub : Subsingleton (𝓞 F ⧸ (narrowModulus F).finitePart) :=
      Ideal.Quotient.subsingleton_iff.mpr narrowModulus_finitePart
    have h1 : finiteUnitsMap (K := F) (Modulus.dvd_iff.mp (narrowRayToNarrowClass_dvd F 𝔭)).1 u = 1 :=
      Subsingleton.elim _ _
    have heq_p : (finiteUnitsMap (K := F) (Modulus.dvd_iff.mp (narrowRayToNarrowClass_dvd F 𝔭)).1 u,
        fun w : (narrowModulus F).infinitePart ↦ s ⟨w.1, w.2⟩) = (1, fun w ↦ s w) :=
      Prod.ext h1 rfl
    rw [heq_p] at hc
    exact hc
  rw [← MonoidHom.mem_ker, ker_residueSignRayClass (narrowModulus F), MonoidHom.mem_range] at hns
  obtain ⟨ε, hε⟩ := hns
  let uε := unitsResidueSignHom (narrowRayModulus 𝔭) ε
  have huε_snd : uε.2 = s := by
    ext w
    let w' : ↥(narrowModulus F).infinitePart := w
    have h2 : (unitsResidueSignHom (narrowModulus F) ε).2 w' = s w :=
      congrFun (congrArg Prod.snd hε) w'
    rw [unitsResidueSignHom_apply, residueSignHom_snd, modulusSignHom_apply,
      coe_unitsToPrimeToSubgroup] at h2
    have h1 : uε.2 w = (unitsResidueSignHom (narrowRayModulus 𝔭) ε).2 w := rfl
    rw [h1, unitsResidueSignHom_apply, residueSignHom_snd, modulusSignHom_apply,
      coe_unitsToPrimeToSubgroup]
    exact congrArg Units.val h2
  have hu_mem : residueSignRayClass (narrowRayModulus 𝔭) uε = 1 := by
    rw [← MonoidHom.mem_ker, ker_residueSignRayClass (narrowRayModulus 𝔭)]
    exact ⟨ε, rfl⟩
  refine ⟨u * uε.1⁻¹, Subtype.ext ?_⟩
  change residueRayClass (narrowRayModulus 𝔭) (u * uε.1⁻¹) = d
  rw [residueRayClass_apply]
  have hpair : ((u * uε.1⁻¹, (1 : (narrowRayModulus 𝔭).infinitePart → ℤˣ)) :
      (𝓞 F ⧸ (narrowRayModulus 𝔭).finitePart)ˣ × ((narrowRayModulus 𝔭).infinitePart → ℤˣ)) =
      (u, s) * uε⁻¹ := by
    apply Prod.ext
    · rfl
    · change (1 : (narrowRayModulus 𝔭).infinitePart → ℤˣ) = s * uε.2⁻¹
      rw [huε_snd, mul_inv_cancel]
  rw [hpair, map_mul, map_inv, hu_mem, inv_one, mul_one, hus]

/-- Canonical isomorphism `(𝓞 F ⧸ 𝔭.1)ˣ / im((𝓞 F)ˣ_+) ≃* D_prin(𝔭)`. -/
def dPrinEquivQuot :
    ((𝓞 F ⧸ 𝔭.1)ˣ ⧸ h1UnitSubgroup F 𝔭) ≃* (narrowRayToNarrowClass 𝔭).ker :=
  let φ : (𝓞 F ⧸ 𝔭.1)ˣ →* (narrowRayToNarrowClass 𝔭).ker :=
    MonoidHom.codRestrict (residueRayClass (narrowRayModulus 𝔭))
      (narrowRayToNarrowClass 𝔭).ker (residueRayClass_mem_ker_narrowRayToNarrowClass F 𝔭)
  have hker : h1UnitSubgroup F 𝔭 ≤ φ.ker := fun u hu ↦ by
    rw [MonoidHom.mem_ker]
    change (⟨residueRayClass (narrowRayModulus 𝔭) u, _⟩ : (narrowRayToNarrowClass 𝔭).ker) = 1
    apply Subtype.ext
    erw [← ker_residueRayClass_eq_h1UnitSubgroup F 𝔭, MonoidHom.mem_ker] at hu
    exact hu
  let toFun : ((𝓞 F ⧸ 𝔭.1)ˣ ⧸ h1UnitSubgroup F 𝔭) →* (narrowRayToNarrowClass 𝔭).ker :=
    QuotientGroup.lift (h1UnitSubgroup F 𝔭) φ hker
  have hsurj : Function.Surjective toFun := fun y ↦ by
    obtain ⟨u, rfl⟩ := residueRayClass_surj_ker_narrowRayToNarrowClass F 𝔭 y
    exact ⟨QuotientGroup.mk u, rfl⟩
  have hinj : Function.Injective toFun := (MonoidHom.ker_eq_bot_iff toFun).mp <| by
    rw [eq_bot_iff]; intro q hq
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    rw [MonoidHom.mem_ker] at hq
    dsimp only [toFun] at hq
    rw [QuotientGroup.lift_mk] at hq
    have hφ : residueRayClass (narrowRayModulus 𝔭) u = 1 := congrArg Subtype.val hq
    erw [← MonoidHom.mem_ker, ker_residueRayClass_eq_h1UnitSubgroup F 𝔭] at hφ
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff u).mpr hφ)
  MulEquiv.ofBijective toFun ⟨hinj, hsurj⟩

end DPrinGroup
end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
