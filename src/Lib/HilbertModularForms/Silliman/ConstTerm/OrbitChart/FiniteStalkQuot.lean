module

public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.FormalCuspChartTransfer
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactCuspChartProps
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Finite Stalk Quotients along Finite Morphisms (`FiniteStalkQuot`)

`moduleFinite_stalk_quotient_of_isFinite`: for a finite morphism `π : Y ⟶ X` and a point `y` whose
image is a closed point of an affine open `W ∋ π y`, the fibre ring `𝒪_{Y,y} ⧸ 𝔪_{π y} 𝒪_{Y,y}` is a
finite `𝒪_{X, π y}`-module (transport of `moduleFinite_quotient_localization_of_moduleFinite`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits
open Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section FiniteStalkQuot

/-- Transport of quotient finiteness along compatible ring isomorphisms of local rings. -/
lemma moduleFinite_quot_of_ringEquiv {R₁ S₁ R₂ S₂ : Type*} [CommRing R₁] [CommRing S₁]
    [CommRing R₂] [CommRing S₂] [IsLocalRing R₁] [IsLocalRing R₂]
    (f₁ : R₁ →+* S₁) (f₂ : R₂ →+* S₂) (eR : R₁ ≃+* R₂) (eS : S₁ ≃+* S₂)
    (hcomm : f₂.comp eR.toRingHom = eS.toRingHom.comp f₁)
    (hfin : letI : Algebra R₁ S₁ := f₁.toAlgebra
      Module.Finite R₁ (S₁ ⧸ (maximalIdeal R₁).map f₁)) :
    letI : Algebra R₂ S₂ := f₂.toAlgebra
    Module.Finite R₂ (S₂ ⧸ (maximalIdeal R₂).map f₂) := by
  let _ : Algebra R₁ S₁ := f₁.toAlgebra
  let _ : Algebra R₂ S₂ := f₂.toAlgebra
  have hunit (z : R₁) : IsUnit (eR z) ↔ IsUnit z :=
    ⟨fun h ↦ by simpa using h.map eR.symm.toRingHom, fun h ↦ h.map eR.toRingHom⟩
  have hmax : (maximalIdeal R₁).map eR.toRingHom = maximalIdeal R₂ := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_) fun x hx ↦ ?_
    · exact (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hx ((hunit x).mp hu)
    · have hx' : eR.symm x ∈ maximalIdeal R₁ :=
        (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hx (by
          simpa using (hunit (eR.symm x)).mpr hu)
      simpa using Ideal.mem_map_of_mem eR.toRingHom hx'
  have hI : ((maximalIdeal R₁).map f₁).map eS.toRingHom = (maximalIdeal R₂).map f₂ := by
    rw [Ideal.map_map, ← hcomm, ← Ideal.map_map, hmax]
  let eQ : (S₁ ⧸ (maximalIdeal R₁).map f₁) ≃+* (S₂ ⧸ (maximalIdeal R₂).map f₂) :=
    Ideal.quotientEquiv _ _ eS hI.symm
  refine Module.Finite.of_equiv_equiv eR eQ ?_
  ext r
  change Ideal.Quotient.mk _ (f₂ (eR r)) = eQ (Ideal.Quotient.mk _ (f₁ r))
  have h : eQ (Ideal.Quotient.mk _ (f₁ r)) = Ideal.Quotient.mk _ (eS (f₁ r)) := rfl
  rw [h]
  exact congrArg _ (RingHom.congr_fun hcomm r)

/-- Fibre-ring finiteness for finite morphisms at closed points of affine opens. -/
theorem moduleFinite_stalk_quotient_of_isFinite {X Y : Scheme.{0}} (π : Y ⟶ X) [IsFinite π]
    (y : Y) {W : X.Opens} (hW : IsAffineOpen W) (hy : π y ∈ W)
    (hmax : (hW.primeIdealOf ⟨π y, hy⟩).asIdeal.IsMaximal) :
    letI : Algebra (X.presheaf.stalk (π y)) (Y.presheaf.stalk y) := (π.stalkMap y).hom.toAlgebra
    Module.Finite (X.presheaf.stalk (π y))
      (Y.presheaf.stalk y ⧸ (maximalIdeal (X.presheaf.stalk (π y))).map (π.stalkMap y).hom) := by
  have hWY : IsAffineOpen (π ⁻¹ᵁ W) := hW.preimage π
  have hy' : y ∈ π ⁻¹ᵁ W := hy
  let φ : Γ(X, W) →+* Γ(Y, π ⁻¹ᵁ W) := (π.app W).hom
  let _ : Algebra Γ(X, W) Γ(Y, π ⁻¹ᵁ W) := φ.toAlgebra
  have : Module.Finite Γ(X, W) Γ(Y, π ⁻¹ᵁ W) := π.finite_app W hW
  let c := (hW.primeIdealOf ⟨π y, hy⟩).asIdeal
  let p := (hWY.primeIdealOf ⟨y, hy'⟩).asIdeal
  have hover : p.comap φ = c := by
    ext a
    rw [Ideal.mem_comap, mem_primeIdealOf_iff_not_isUnit_germ hWY hy',
      mem_primeIdealOf_iff_not_isUnit_germ hW hy]
    change ¬IsUnit (Y.presheaf.germ (π ⁻¹ᵁ W) y hy' (π.app W a)) ↔ _
    rw [show Y.presheaf.germ (π ⁻¹ᵁ W) y hy' (π.app W a) =
      π.stalkMap y (X.presheaf.germ W (π y) hy a) from
        (Scheme.Hom.germ_stalkMap_apply π W y hy a).symm]
    exact ⟨fun h hu ↦ h (hu.map _), fun h hu ↦ h (isUnit_of_map_unit _ _ hu)⟩
  have : p.LiesOver c := ⟨hover.symm⟩
  have hloc := moduleFinite_quotient_localization_of_moduleFinite c p
  let _ : Algebra Γ(X, W) (X.presheaf.stalk (π y)) := (X.presheaf.germ W (π y) hy).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk (π y)) c := hW.isLocalization_stalk ⟨π y, hy⟩
  let _ : Algebra Γ(Y, π ⁻¹ᵁ W) (Y.presheaf.stalk y) :=
    (Y.presheaf.germ (π ⁻¹ᵁ W) y hy').hom.toAlgebra
  have : IsLocalization.AtPrime (Y.presheaf.stalk y) p := hWY.isLocalization_stalk ⟨y, hy'⟩
  let eR : Localization.AtPrime c ≃+* X.presheaf.stalk (π y) :=
    (IsLocalization.algEquiv c.primeCompl (Localization.AtPrime c) _).toRingEquiv
  let eS : Localization.AtPrime p ≃+* Y.presheaf.stalk y :=
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) _).toRingEquiv
  refine moduleFinite_quot_of_ringEquiv
    (Localization.localRingHom c p φ Ideal.LiesOver.over) (π.stalkMap y).hom eR eS ?_ hloc
  refine IsLocalization.ringHom_ext c.primeCompl (RingHom.ext fun a ↦ ?_)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    Localization.localRingHom_to_map]
  change π.stalkMap y (eR (algebraMap _ _ a)) = eS (algebraMap _ _ (φ a))
  have h1 : eR (algebraMap _ (Localization.AtPrime c) a) =
      algebraMap Γ(X, W) (X.presheaf.stalk (π y)) a :=
    (IsLocalization.algEquiv c.primeCompl (Localization.AtPrime c) _).commutes a
  have h2 : eS (algebraMap _ (Localization.AtPrime p) (φ a)) =
      algebraMap Γ(Y, π ⁻¹ᵁ W) (Y.presheaf.stalk y) (φ a) :=
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) _).commutes (φ a)
  rw [h1, h2]
  exact Scheme.Hom.germ_stalkMap_apply π W y hy a

end FiniteStalkQuot

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
