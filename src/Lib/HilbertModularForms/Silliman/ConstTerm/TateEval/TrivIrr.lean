module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.CuspStalkTrivSmul
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.FiberActionMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.TrivEquivariance

/-!
# Kernel-Opaque Cusp-Stalk Trivialization

`cuspTriv` is a `Classical.choose`-wrapped copy of `cuspStalkTrivAdd`, making it opaque to both
the elaborator and the kernel. Unification problems between two
applications of `cuspTriv` whose arguments differ only up to definitional unfolding
(e.g. `(⟨z, hz⟩ : S).1` vs `z`) are then solved by comparing arguments, instead of unfolding
`cuspStalkTrivEquiv`. API: `cuspTriv_eq`,
`cuspTriv_smul`, `cuspTriv_germ`, `cuspTriv_fiberActMap`, `cuspTriv_fiberActMap_pt`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Opposite TauCeti
  TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.InvariantQuotient
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open scoped NumberField nonZeroDivisors TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section CuspTriv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
  {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}

theorem cuspTriv_exists (H : S7HodgeSheafOData L Q) (hg : 2 ≤ Module.finrank ℚ F)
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
    ∃ f : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) ((hodgeℳY H k).presheaf.stalk z) ≃+
      FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A,
      f = cuspStalkTrivAdd H hg hU_fin hL_ne A hIC hzU e ι_z hι_z triv_z k :=
  ⟨cuspStalkTrivAdd H hg hU_fin hL_ne A hIC hzU e ι_z hι_z triv_z k, rfl⟩

/-- Kernel-opaque copy of `cuspStalkTrivAdd` via `Classical.choose`. -/
def cuspTriv (H : S7HodgeSheafOData L Q) (hg : 2 ≤ Module.finrank ℚ F)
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
  (cuspTriv_exists H hg hU_fin hL_ne A hIC hzU e ι_z hι_z triv_z k).choose

theorem cuspTriv_eq (H : S7HodgeSheafOData L Q) (hg : 2 ≤ Module.finrank ℚ F)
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
    cuspTriv H hg hU_fin hL_ne A hIC hzU e ι_z hι_z triv_z k =
      cuspStalkTrivAdd H hg hU_fin hL_ne A hIC hzU e ι_z hι_z triv_z k :=
  (cuspTriv_exists H hg hU_fin hL_ne A hIC hzU e ι_z hι_z triv_z k).choose_spec

theorem cuspTriv_smul (H : S7HodgeSheafOData L Q) (hg : 2 ≤ Module.finrank ℚ F)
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
    cuspTriv H hg hU_fin hL_ne A hIC hzU e ι_z hι_z triv_z k (r • x) = e r * cuspTriv H hg hU_fin hL_ne A hIC hzU e ι_z hι_z triv_z k x := by
  rw [cuspTriv_eq]
  exact cuspStalkTrivAdd_smul H hg hU_fin hL_ne A hIC hzU e ι_z hι_z triv_z k r x

theorem cuspTriv_germ (H : S7HodgeSheafOData L Q) (hg : 2 ≤ Module.finrank ℚ F)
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
    cuspTriv H hg hU_fin hL_ne A hIC hzU e ι_z hι_z triv_z k (AdicCompletion.of _ _
        (((Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω k).obj).presheaf.germ
          W z hzW s)) =
      pullCuspFormalSeries H hg hU_fin hL_ne A hIC hzW e ι_z hι_z triv_z k s := by
  rw [cuspTriv_eq]
  exact cuspStalkTrivAdd_germ H hg hU_fin hL_ne A hIC hzU e ι_z hι_z triv_z k W hzW s

end CuspTriv

section CuspTrivAct

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
  {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}

variable (H : S7HodgeSheafOData L Q) (hg : 2 ≤ Module.finrank ℚ F) (k : ℕ) (g : L.G)
  {L₁ L₂ : Submodule ℤ F} {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
  {hL₁ : L₁ ≤ ((M₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
  {hL₂ : L₂ ≤ ((M₂ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
  {U₁ U₂ : Subgroup (𝓞 F)ˣ}
  {hU₁ : U₁ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
  {hU₂ : U₂ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
  {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
  {hUL₂ : ∀ u ∈ U₂, ∀ ν ∈ L₂, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₂}
  (hU_fin₁ : U₁.FiniteIndex) (hU_fin₂ : U₂.FiniteIndex) (hL_ne₁ : L₁ ≠ ⊥) (hL_ne₂ : L₂ ≠ ⊥)
  (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
  (hIC₁ : IsIntegrallyClosed (FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ A))
  (hIC₂ : IsIntegrallyClosed (FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A))

theorem cuspTriv_fiberActMap [IsLocalRing A] {V : (quotient L.σY').Opens}
    (hV : IsAffineOpen V) (z w : ↥(projection L.σY' Q.hσ ⁻¹ᵁ V))
    (h : (L.σY' g⁻¹).asIso.hom w.1 = z.1) (hzU₁ : w.1 ∉ H.U') (hzU₂ : z.1 ∉ H.U')
    [IsGRing (L.Y'.presheaf.stalk w.1)] [IsGRing (L.Y'.presheaf.stalk z.1)]
    (e₁ : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk w.1)) (L.Y'.presheaf.stalk w.1) ≃+*
      FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ A)
    (e₂ : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1) ≃+*
      FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A)
    (ι₁ : (formalPuncturedCusp (FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ A)
        (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (ι₂ : (formalPuncturedCusp (FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A)
        (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (hι₁ : ι₁ ≫ H.U'.ι = (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom
      (e₁.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk w.1) _))) ≫ L.Y'.fromSpecStalk w.1)
    (hι₂ : ι₂ ≫ H.U'.ι = (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom
      (e₂.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z.1) _))) ≫ L.Y'.fromSpecStalk z.1)
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj H.ω ≅ InvertibleSheaf.trivial _)
    (triv₂ : (InvertibleSheaf.pullback ι₂).obj H.ω ≅ InvertibleSheaf.trivial _)
    (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom A
        (formalCuspRingEquivOfAut ((L.σY' g⁻¹).asIso.hom) h e₁ e₂ x) =
      FormalRingQ0Lat.constCoeffHom A x)
    (c : A)
    (hcocycle : evalUnitEndTop (formalCuspCocycleEnd H.linω k g ι₁ ι₂
        (formalPuncturedCuspIsoOfRingEquiv A
          (formalCuspRingEquivOfAut (L.σY' g⁻¹).asIso.hom h e₁ e₂) hconst)
        (formalPuncturedCuspIsoOfAut_comp_ι H g h A e₁ e₂ hconst ι₁ ι₂ hι₁ hι₂)
        triv₁ triv₂) =
      puncturedCuspGlobalRingHom _ (FormalRingQ0Lat.augIdeal A) (FormalRingQ0Lat.constHom A c))
    (x : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1))
      ((hodgeℳY H k).presheaf.stalk z.1)) :
    cuspTriv H hg hU_fin₁ hL_ne₁ A hIC₁ hzU₁ e₁ ι₁ hι₁ triv₁ k
        (fiberActMap H k hV g z w h x) =
      FormalRingQ0Lat.constHom A c * formalCuspRingEquivOfAut (L.σY' g⁻¹).asIso.hom h e₁ e₂
        (cuspTriv H hg hU_fin₂ hL_ne₂ A hIC₂ hzU₂ e₂ ι₂ hι₂ triv₂ k x) := by
  rw [cuspTriv_eq, cuspTriv_eq]
  exact cuspStalkTriv_fiberActMap H hg k g hU_fin₁ hU_fin₂ hL_ne₁ hL_ne₂ A hIC₁ hIC₂ hV z w h
    hzU₁ hzU₂ e₁ e₂ ι₁ ι₂ hι₁ hι₂ triv₁ triv₂ hconst c hcocycle x

/-- `cuspTriv_fiberActMap` with plain points `z w : L.Y'` (instances at concrete points then
match syntactically). -/
theorem cuspTriv_fiberActMap_pt [IsLocalRing A] {V : (quotient L.σY').Opens}
    (hV : IsAffineOpen V) {z w : L.Y'} (hz : z ∈ projection L.σY' Q.hσ ⁻¹ᵁ V)
    (hw : w ∈ projection L.σY' Q.hσ ⁻¹ᵁ V)
    (h : (L.σY' g⁻¹).asIso.hom w = z) (hzU₁ : w ∉ H.U') (hzU₂ : z ∉ H.U')
    [IsGRing (L.Y'.presheaf.stalk w)] [IsGRing (L.Y'.presheaf.stalk z)]
    (e₁ : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk w)) (L.Y'.presheaf.stalk w) ≃+*
      FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ A)
    (e₂ : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) ≃+*
      FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A)
    (ι₁ : (formalPuncturedCusp (FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ A)
        (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (ι₂ : (formalPuncturedCusp (FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A)
        (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (hι₁ : ι₁ ≫ H.U'.ι = (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom
      (e₁.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk w) _))) ≫ L.Y'.fromSpecStalk w)
    (hι₂ : ι₂ ≫ H.U'.ι = (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom
      (e₂.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))) ≫ L.Y'.fromSpecStalk z)
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj H.ω ≅ InvertibleSheaf.trivial _)
    (triv₂ : (InvertibleSheaf.pullback ι₂).obj H.ω ≅ InvertibleSheaf.trivial _)
    (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom A
        (formalCuspRingEquivOfAut ((L.σY' g⁻¹).asIso.hom) h e₁ e₂ x) =
      FormalRingQ0Lat.constCoeffHom A x)
    (c : A)
    (hcocycle : evalUnitEndTop (formalCuspCocycleEnd H.linω k g ι₁ ι₂
        (formalPuncturedCuspIsoOfRingEquiv A
          (formalCuspRingEquivOfAut (L.σY' g⁻¹).asIso.hom h e₁ e₂) hconst)
        (formalPuncturedCuspIsoOfAut_comp_ι H g h A e₁ e₂ hconst ι₁ ι₂ hι₁ hι₂)
        triv₁ triv₂) =
      puncturedCuspGlobalRingHom _ (FormalRingQ0Lat.augIdeal A) (FormalRingQ0Lat.constHom A c))
    (x : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z))
      ((hodgeℳY H k).presheaf.stalk z)) :
    cuspTriv H hg hU_fin₁ hL_ne₁ A hIC₁ hzU₁ e₁ ι₁ hι₁ triv₁ k
        (fiberActMap H k hV g ⟨z, hz⟩ ⟨w, hw⟩ h x) =
      FormalRingQ0Lat.constHom A c * formalCuspRingEquivOfAut (L.σY' g⁻¹).asIso.hom h e₁ e₂
        (cuspTriv H hg hU_fin₂ hL_ne₂ A hIC₂ hzU₂ e₂ ι₂ hι₂ triv₂ k x) := by
  obtain ⟨zz, rfl⟩ : ∃ zz : ↥(projection L.σY' Q.hσ ⁻¹ᵁ V), zz.1 = z := ⟨⟨z, hz⟩, rfl⟩
  obtain ⟨ww, rfl⟩ : ∃ ww : ↥(projection L.σY' Q.hσ ⁻¹ᵁ V), ww.1 = w := ⟨⟨w, hw⟩, rfl⟩
  have hfa : fiberActMap H k hV g ⟨zz.1, hz⟩ ⟨ww.1, hw⟩ h x = fiberActMap H k hV g zz ww h x := rfl
  rw [hfa]
  exact cuspTriv_fiberActMap H hg k g hU_fin₁ hU_fin₂ hL_ne₁ hL_ne₂ A hIC₁ hIC₂ hV zz ww h
    hzU₁ hzU₂ e₁ e₂ ι₁ ι₂ hι₁ hι₂ triv₁ triv₂ hconst c hcocycle x

end CuspTrivAct

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
