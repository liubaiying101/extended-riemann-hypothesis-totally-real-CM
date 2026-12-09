module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.CuspStalkTrivSmul
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.FiberActionMap
import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.CocycleNaturality
import Mathlib.Tactic.Ring

/-!
# Equivariance of Cusp-Stalk Trivializations

1. `pullCuspFormalSeries_act`: `pullCuspFormalSeries` of `g • s` equals `constHom c * σ_T (...)`
   whenever the formal cocycle evaluates to the constant `c`.
2. `cuspStalkTriv_fiberActMap`: `cuspStalkTrivEquiv ∘ fiberActMap = constHom c * σ_T ∘ cuspStalkTrivEquiv`.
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

section TrivEquivariance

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

/-- **Formal `q`-expansion of `g • s`:** if the formal cocycle of `g` evaluates to the constant
`c`, then `pullCuspFormalSeries (g • s) = constHom c * σ_T (pullCuspFormalSeries s)`. -/
theorem pullCuspFormalSeries_act {z₁ z₂ : L.Y'} (hz_g : (L.σY' g⁻¹).asIso.hom z₁ = z₂)
    {V : (quotient L.σY').Opens} (hz₁ : z₁ ∈ projection L.σY' Q.hσ ⁻¹ᵁ V)
    (hz₂ : z₂ ∈ projection L.σY' Q.hσ ⁻¹ᵁ V)
    (e₁ : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z₁)) (L.Y'.presheaf.stalk z₁) ≃+*
      FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ A)
    (e₂ : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z₂)) (L.Y'.presheaf.stalk z₂) ≃+*
      FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A)
    (ι₁ : (formalPuncturedCusp (FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ A)
        (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (ι₂ : (formalPuncturedCusp (FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A)
        (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (hι₁ : ι₁ ≫ H.U'.ι = (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom
      (e₁.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z₁) _))) ≫ L.Y'.fromSpecStalk z₁)
    (hι₂ : ι₂ ≫ H.U'.ι = (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom
      (e₂.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z₂) _))) ≫ L.Y'.fromSpecStalk z₂)
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj H.ω ≅ InvertibleSheaf.trivial _)
    (triv₂ : (InvertibleSheaf.pullback ι₂).obj H.ω ≅ InvertibleSheaf.trivial _)
    (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom A
        (formalCuspRingEquivOfAut ((L.σY' g⁻¹).asIso.hom) hz_g e₁ e₂ x) =
      FormalRingQ0Lat.constCoeffHom A x)
    (c : A)
    (hcocycle : evalUnitEndTop (formalCuspCocycleEnd H.linω k g ι₁ ι₂
        (formalPuncturedCuspIsoOfRingEquiv A
          (formalCuspRingEquivOfAut (L.σY' g⁻¹).asIso.hom hz_g e₁ e₂) hconst)
        (formalPuncturedCuspIsoOfAut_comp_ι H g hz_g A e₁ e₂ hconst ι₁ ι₂ hι₁ hι₂)
        triv₁ triv₂) =
      puncturedCuspGlobalRingHom _ (FormalRingQ0Lat.augIdeal A) (FormalRingQ0Lat.constHom A c))
    (s : Γ(hodgeℳY H k, projection L.σY' Q.hσ ⁻¹ᵁ V)) :
    pullCuspFormalSeries H hg hU_fin₁ hL_ne₁ A hIC₁ hz₁ e₁ ι₁ hι₁ triv₁ k
        (hodgeSecω H k V (hodgeActY H k g V s)) =
      FormalRingQ0Lat.constHom A c *
        formalCuspRingEquivOfAut (L.σY' g⁻¹).asIso.hom hz_g e₁ e₂
          (pullCuspFormalSeries H hg hU_fin₂ hL_ne₂ A hIC₂ hz₂ e₂ ι₂ hι₂ triv₂ k
            (hodgeSecω H k V s)) := by
  let T₁ := FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ A
  let T₂ := FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A
  let _ : IsDomain T₁ := isDomain_formalRingQ0Lat
  let _ : IsNoetherianRing T₁ := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne₁ A
  let _ : IsDomain T₂ := isDomain_formalRingQ0Lat
  let _ : IsNoetherianRing T₂ := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne₂ A
  let _ := hU_fin₁; have _ := hIC₁
  let _ := hU_fin₂; have _ := hIC₂
  let σ_T := formalCuspRingEquivOfAut (L.σY' g⁻¹).asIso.hom hz_g e₁ e₂
  let τ := formalPuncturedCuspIsoOfRingEquiv A σ_T hconst
  have hτ := formalPuncturedCuspIsoOfAut_comp_ι H g hz_g A e₁ e₂ hconst ι₁ ι₂ hι₁ hι₂
  have hW : (L.σY' g⁻¹).asIso.hom ⁻¹ᵁ (projection L.σY' Q.hσ ⁻¹ᵁ V) =
      projection L.σY' Q.hσ ⁻¹ᵁ V := (preimage_projection_aut (Q := Q) g V).symm
  have hlin := pullCuspSection_linAction H k g hz_g hz₁ hz₂ hW e₁ e₂ ι₁ ι₂ hι₁ hι₂ triv₁ triv₂
    τ hτ (hodgeSecω H k V (hodgeActY H k g V s)) (hodgeSecω H k V s)
    (hodgeActY_restrict H k g V s)
  let s_pt := pullCuspSection H hz₂ e₂ ι₂ hι₂ triv₂ k (hodgeSecω H k V s)
  dsimp only [pullCuspFormalSeries]
  rw [hlin, map_mul, hcocycle]
  have hτ_top := hartogs_formalPuncturedCuspIso_appTop hg hU_fin₁ hL_ne₁ hU_fin₂ hL_ne₂ A
    hIC₁ hIC₂ σ_T hconst s_pt
  erw [hτ_top, hartogs_comp_puncturedCuspGlobalRingHom T₁ _
    (two_le_coheight_formalRingQ0Lat_augIdeal hg hL_ne₁) (FormalRingQ0Lat.constHom A c)]

private lemma fiberActMap_equiv_abstract
    {R₁ R₂ O_V S M₁ M₂ T₁ T₂ : Type*}
    [CommRing R₁] [CommRing R₂] [CommRing O_V] [CommRing T₁] [CommRing T₂]
    [AddCommGroup S] [AddCommGroup M₁] [AddCommGroup M₂]
    [Algebra O_V R₂] [Module O_V S] [Module R₁ M₁] [Module R₂ M₂]
    (e₁ : R₁ ≃+* T₁) (e₂ : R₂ ≃+* T₂) (σ : T₂ ≃+* T₁) (c : T₁)
    (ten : R₂ ⊗[O_V] S ≃+ M₂)
    (triv₁ : M₁ ≃+ T₁) (triv₂ : M₂ ≃+ T₂)
    (fAct : M₂ → M₁) (hact_add : ∀ a b, fAct (a + b) = fAct a + fAct b)
    (ringAct : R₂ → R₁) (secAct : S → S)
    (germ₁ : S → M₁) (germ₂ : S → M₂)
    (pull₁ : S → T₁) (pull₂ : S → T₂)
    (hten : ∀ r s, ten (r ⊗ₜ[O_V] s) = r • germ₂ s)
    (hact_tmul : ∀ r s, fAct (r • germ₂ s) = ringAct r • germ₁ (secAct s))
    (hsmul₁ : ∀ r m, triv₁ (r • m) = e₁ r * triv₁ m)
    (hsmul₂ : ∀ r m, triv₂ (r • m) = e₂ r * triv₂ m)
    (hgerm₁ : ∀ s, triv₁ (germ₁ s) = pull₁ s)
    (hgerm₂ : ∀ s, triv₂ (germ₂ s) = pull₂ s)
    (hpull_act : ∀ s, pull₁ (secAct s) = c * σ (pull₂ s))
    (hσ_e : ∀ r, σ (e₂ r) = e₁ (ringAct r))
    (x : M₂) :
    triv₁ (fAct x) = c * σ (triv₂ x) := by
  obtain ⟨t, rfl⟩ := ten.surjective x
  induction t using TensorProduct.inductionOn with
  | tmul r s =>
    rw [hten, hact_tmul, hsmul₁, hsmul₂, hgerm₁, hgerm₂, hpull_act, map_mul, hσ_e]
    ring
  | add a b ha hb =>
    rw [map_add, hact_add, map_add, map_add, map_add, mul_add, ha, hb]

/-- **Equivariance of the cusp-stalk trivializations** along `fiberActMap`. -/
theorem cuspStalkTriv_fiberActMap [IsLocalRing A] {V : (quotient L.σY').Opens}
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
    cuspStalkTrivAdd H hg hU_fin₁ hL_ne₁ A hIC₁ hzU₁ e₁ ι₁ hι₁ triv₁ k
        (fiberActMap H k hV g z w h x) =
      FormalRingQ0Lat.constHom A c * formalCuspRingEquivOfAut (L.σY' g⁻¹).asIso.hom h e₁ e₂
        (cuspStalkTrivAdd H hg hU_fin₂ hL_ne₂ A hIC₂ hzU₂ e₂ ι₂ hι₂ triv₂ k x) :=
  fiberActMap_equiv_abstract e₁ e₂ (formalCuspRingEquivOfAut (L.σY' g⁻¹).asIso.hom h e₁ e₂)
    (FormalRingQ0Lat.constHom A c)
    (hodgeℳYTensor H k hV z).symm.toAddEquiv
    (cuspStalkTrivAdd H hg hU_fin₁ hL_ne₁ A hIC₁ hzU₁ e₁ ι₁ hι₁ triv₁ k)
    (cuspStalkTrivAdd H hg hU_fin₂ hL_ne₂ A hIC₂ hzU₂ e₂ ι₂ hι₂ triv₂ k)
    (fiberActMap H k hV g z w h) (map_add _)
    (stalkAutAdic (L.σY' g⁻¹).asIso.hom h)
    (hodgeActY H k g V)
    (fun s ↦ AdicCompletion.of (maximalIdeal (L.Y'.presheaf.stalk w.1)) _
      ((hodgeℳY H k).presheaf.germ (projection L.σY' Q.hσ ⁻¹ᵁ V) w.1 w.2 s))
    (fun s ↦ AdicCompletion.of (maximalIdeal (L.Y'.presheaf.stalk z.1)) _
      ((hodgeℳY H k).presheaf.germ (projection L.σY' Q.hσ ⁻¹ᵁ V) z.1 z.2 s))
    (fun s ↦ pullCuspFormalSeries H hg hU_fin₁ hL_ne₁ A hIC₁ w.2 e₁ ι₁ hι₁ triv₁ k (hodgeSecω H k V s))
    (fun s ↦ pullCuspFormalSeries H hg hU_fin₂ hL_ne₂ A hIC₂ z.2 e₂ ι₂ hι₂ triv₂ k (hodgeSecω H k V s))
    (hodgeℳYTensor_symm_tmul H k hV z)
    (fiberActMap_smul_of H k hV g z w h)
    (cuspStalkTrivAdd_smul H hg hU_fin₁ hL_ne₁ A hIC₁ hzU₁ e₁ ι₁ hι₁ triv₁ k)
    (cuspStalkTrivAdd_smul H hg hU_fin₂ hL_ne₂ A hIC₂ hzU₂ e₂ ι₂ hι₂ triv₂ k)
    (fun s ↦ cuspStalkTrivAdd_germ H hg hU_fin₁ hL_ne₁ A hIC₁ hzU₁ e₁ ι₁ hι₁ triv₁ k
      (projection L.σY' Q.hσ ⁻¹ᵁ V) w.2 (hodgeSecω H k V s))
    (fun s ↦ cuspStalkTrivAdd_germ H hg hU_fin₂ hL_ne₂ A hIC₂ hzU₂ e₂ ι₂ hι₂ triv₂ k
      (projection L.σY' Q.hσ ⁻¹ᵁ V) z.2 (hodgeSecω H k V s))
    (pullCuspFormalSeries_act H hg k g hU_fin₁ hU_fin₂ hL_ne₁ hL_ne₂ A hIC₁ hIC₂ h w.2 z.2
      e₁ e₂ ι₁ ι₂ hι₁ hι₂ triv₁ triv₂ hconst c hcocycle)
    (fun r ↦ by rw [formalCuspRingEquivOfAut_eq _ h e₁ e₂ (e₂ r), e₂.symm_apply_apply])
    x

end TrivEquivariance

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
