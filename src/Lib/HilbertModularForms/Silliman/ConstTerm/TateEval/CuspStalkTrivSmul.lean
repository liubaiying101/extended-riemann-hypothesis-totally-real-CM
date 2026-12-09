module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.CuspStalkTriv
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.HodgeSectionAction
import Mathlib.Tactic.HaveI

/-!
# Semilinearity of Cusp-Stalk Trivializations

1. `cuspStalkTrivEquiv_smul`: `cuspStalkTrivEquiv` is `e`-semilinear over `Ô_{Y',z}`.
2. `cuspStalkTrivAdd`: its additive version (avoiding `Module.compHom` instance search).
-/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Opposite TauCeti
  TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.InvariantQuotient
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open scoped NumberField nonZeroDivisors TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section CuspStalkTrivSmul

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
  {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}

private lemma linearEquiv_compHom_smul {R T M : Type*} [CommRing R] [CommRing T]
    [AddCommGroup M] [Module R M] (e : R ≃+* T)
    (f : letI : Module T M := Module.compHom M e.symm.toRingHom; M ≃ₗ[T] T)
    (r : R) (x : M) : f (r • x) = e r * f x := by
  let _ : Module T M := Module.compHom M e.symm.toRingHom
  have h1 := f.map_smul (e r) x
  have hx : (e r • x : M) = r • x := congrArg (· • x) (e.symm_apply_apply r)
  rw [hx, smul_eq_mul] at h1
  exact h1

theorem cuspStalkTrivEquiv_smul (H : S7HodgeSheafOData L Q) (hg : 2 ≤ Module.finrank ℚ F)
    {L_lat : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L_lat ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub : Subgroup (𝓞 F)ˣ} {hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_sub, ∀ ν ∈ L_lat, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_lat}
    (hU_fin : U_sub.FiniteIndex) (hL_ne : L_lat ≠ ⊥)
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (hIC : IsIntegrallyClosed (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A))
    {z : L.Y'} (hzU : z ∉ H.U') [IsGRing (L.Y'.presheaf.stalk z)]
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) ≃+*
      FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A)
    (ι_z : (formalPuncturedCusp (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A)
      (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (hι_z : ι_z ≫ H.U'.ι = (formalPuncturedCusp (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A)
      (FormalRingQ0Lat.augIdeal A)).ι ≫ Spec.map (CommRingCat.ofHom
        (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))) ≫ L.Y'.fromSpecStalk z)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H.ω ≅ InvertibleSheaf.trivial _) (k : ℕ)
    (r : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z))
    (x : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z))
      ((hodgeℳY H k).presheaf.stalk z)) :
    cuspStalkTrivEquiv H hg hU_fin hL_ne A hIC hzU e ι_z hι_z triv_z k (r • x) =
      e r * cuspStalkTrivEquiv H hg hU_fin hL_ne A hIC hzU e ι_z hι_z triv_z k x :=
  linearEquiv_compHom_smul e (cuspStalkTrivEquiv H hg hU_fin hL_ne A hIC hzU e ι_z hι_z triv_z k) r x

/-- Additive version of `cuspStalkTrivEquiv` (avoids `Module.compHom` instance search). -/
def cuspStalkTrivAdd (H : S7HodgeSheafOData L Q) (hg : 2 ≤ Module.finrank ℚ F)
    {L_lat : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L_lat ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub : Subgroup (𝓞 F)ˣ} {hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_sub, ∀ ν ∈ L_lat, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_lat}
    (hU_fin : U_sub.FiniteIndex) (hL_ne : L_lat ≠ ⊥)
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (hIC : IsIntegrallyClosed (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A))
    {z : L.Y'} (hzU : z ∉ H.U') [IsGRing (L.Y'.presheaf.stalk z)]
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) ≃+*
      FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A)
    (ι_z : (formalPuncturedCusp (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A)
      (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (hι_z : ι_z ≫ H.U'.ι = (formalPuncturedCusp (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A)
      (FormalRingQ0Lat.augIdeal A)).ι ≫ Spec.map (CommRingCat.ofHom
        (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))) ≫ L.Y'.fromSpecStalk z)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H.ω ≅ InvertibleSheaf.trivial _) (k : ℕ) :
    AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) ((hodgeℳY H k).presheaf.stalk z) ≃+
      FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A :=
  letI : Module (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A)
      (AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) ((hodgeℳY H k).presheaf.stalk z)) :=
    Module.compHom _ e.symm.toRingHom
  (cuspStalkTrivEquiv H hg hU_fin hL_ne A hIC hzU e ι_z hι_z triv_z k).toAddEquiv


theorem cuspStalkTrivAdd_apply (H : S7HodgeSheafOData L Q) (hg : 2 ≤ Module.finrank ℚ F)
    {L_lat : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L_lat ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub : Subgroup (𝓞 F)ˣ} {hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_sub, ∀ ν ∈ L_lat, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_lat}
    (hU_fin : U_sub.FiniteIndex) (hL_ne : L_lat ≠ ⊥)
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (hIC : IsIntegrallyClosed (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A))
    {z : L.Y'} (hzU : z ∉ H.U') [IsGRing (L.Y'.presheaf.stalk z)]
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) ≃+*
      FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A)
    (ι_z : (formalPuncturedCusp (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A)
      (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (hι_z : ι_z ≫ H.U'.ι = (formalPuncturedCusp (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A)
      (FormalRingQ0Lat.augIdeal A)).ι ≫ Spec.map (CommRingCat.ofHom
        (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))) ≫ L.Y'.fromSpecStalk z)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H.ω ≅ InvertibleSheaf.trivial _) (k : ℕ)
    (x : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) ((hodgeℳY H k).presheaf.stalk z)) :
    cuspStalkTrivAdd H hg hU_fin hL_ne A hIC hzU e ι_z hι_z triv_z k x = cuspStalkTrivEquiv H hg hU_fin hL_ne A hIC hzU e ι_z hι_z triv_z k x := by
  unfold cuspStalkTrivAdd
  rfl

theorem cuspStalkTrivAdd_smul (H : S7HodgeSheafOData L Q) (hg : 2 ≤ Module.finrank ℚ F)
    {L_lat : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L_lat ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub : Subgroup (𝓞 F)ˣ} {hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_sub, ∀ ν ∈ L_lat, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_lat}
    (hU_fin : U_sub.FiniteIndex) (hL_ne : L_lat ≠ ⊥)
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (hIC : IsIntegrallyClosed (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A))
    {z : L.Y'} (hzU : z ∉ H.U') [IsGRing (L.Y'.presheaf.stalk z)]
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) ≃+*
      FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A)
    (ι_z : (formalPuncturedCusp (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A)
      (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (hι_z : ι_z ≫ H.U'.ι = (formalPuncturedCusp (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A)
      (FormalRingQ0Lat.augIdeal A)).ι ≫ Spec.map (CommRingCat.ofHom
        (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))) ≫ L.Y'.fromSpecStalk z)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H.ω ≅ InvertibleSheaf.trivial _) (k : ℕ)
    (r : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z))
    (x : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) ((hodgeℳY H k).presheaf.stalk z)) :
    cuspStalkTrivAdd H hg hU_fin hL_ne A hIC hzU e ι_z hι_z triv_z k (r • x) = e r * cuspStalkTrivAdd H hg hU_fin hL_ne A hIC hzU e ι_z hι_z triv_z k x := by
  rw [cuspStalkTrivAdd_apply, cuspStalkTrivAdd_apply, cuspStalkTrivEquiv_smul]

theorem cuspStalkTrivAdd_germ (H : S7HodgeSheafOData L Q) (hg : 2 ≤ Module.finrank ℚ F)
    {L_lat : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L_lat ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub : Subgroup (𝓞 F)ˣ} {hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_sub, ∀ ν ∈ L_lat, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_lat}
    (hU_fin : U_sub.FiniteIndex) (hL_ne : L_lat ≠ ⊥)
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (hIC : IsIntegrallyClosed (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A))
    {z : L.Y'} (hzU : z ∉ H.U') [IsGRing (L.Y'.presheaf.stalk z)]
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) ≃+*
      FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A)
    (ι_z : (formalPuncturedCusp (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A)
      (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (hι_z : ι_z ≫ H.U'.ι = (formalPuncturedCusp (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A)
      (FormalRingQ0Lat.augIdeal A)).ι ≫ Spec.map (CommRingCat.ofHom
        (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))) ≫ L.Y'.fromSpecStalk z)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H.ω ≅ InvertibleSheaf.trivial _) (k : ℕ) [IsLocalRing A]
    (W : L.Y'.Opens) (hzW : z ∈ W) (s : Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ W)) :
    cuspStalkTrivAdd H hg hU_fin hL_ne A hIC hzU e ι_z hι_z triv_z k (AdicCompletion.of _ _
        (((Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω k).obj).presheaf.germ
          W z hzW s)) =
      pullCuspFormalSeries H hg hU_fin hL_ne A hIC hzW e ι_z hι_z triv_z k s := by
  rw [cuspStalkTrivAdd_apply, cuspStalkTrivEquiv_germ]

end CuspStalkTrivSmul

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
