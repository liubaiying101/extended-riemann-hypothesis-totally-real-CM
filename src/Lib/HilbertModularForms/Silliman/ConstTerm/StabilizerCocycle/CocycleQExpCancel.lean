module

public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeLinPowerIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.BorelStabSupp
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.CocycleComplexEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.CocycleTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.CocycleNaturality
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.Interface
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.SplitIfs

/-!
# Formal-to-Complex Cocycle Cancellation via `q`-Series Uniqueness

1. `borelPlus_smul_eq_borelMat`: any `b ∈ BorelPlus F` acts on `ℍ^F` as `borelMat (b₀₀/b₁₁) (b₀₁/b₁₁)`.
2. `pullCuspSection_linSectionsAct_top`: relates `pullCuspSection` at `W = ⊤` to `linSectionsAct`.
3. `formalCuspCocycleEnd_eq_constHom_of_convergent`: deduces the formal cocycle scalar
   `puncturedCuspGlobalRingHom (constHom ε)` in `Γ(formalPuncturedCusp T, ⊤)` from analytic
   `q`-series convergence of a single nonzero weight-`k` global section `s` and `g • s`, using
   Hartogs + `formalQSeries_eq_of_isConvergentQSeries_eq` + domain cancellation.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex IsLocalRing
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateCuspData
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle

section BorelActionAndCancel

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma borelPlus_diag_ratio_isTotallyPositive {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F) :
    NumberField.IsTotallyPositive
      ((b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1) := by
  have hδ0 : (b : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := (borel_diag_entries_ne_zero hb).2
  have hdet : NumberField.IsTotallyPositive
      ((b : Matrix (Fin 2) (Fin 2) F) 0 0 * (b : Matrix (Fin 2) (Fin 2) F) 1 1) := by
    have hd := mem_GL2Plus_iff.mp hb.1
    rwa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hb.2, mul_zero,
      sub_zero] at hd
  rw [NumberField.isTotallyPositive_iff]; intro w hw
  have h1 := NumberField.isTotallyPositive_iff.mp hdet w hw
  have h2 : w.embedding_of_isReal hw
        ((b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1) =
      w.embedding_of_isReal hw
        ((b : Matrix (Fin 2) (Fin 2) F) 0 0 * (b : Matrix (Fin 2) (Fin 2) F) 1 1) /
      (w.embedding_of_isReal hw ((b : Matrix (Fin 2) (Fin 2) F) 1 1)) ^ 2 := by
    rw [map_div₀, map_mul, sq, mul_div_mul_right _ _ ((map_ne_zero _).mpr hδ0)]
  rw [h2]
  exact div_pos h1 (sq_pos_of_ne_zero ((map_ne_zero _).mpr hδ0))

/-- Any `b ∈ BorelPlus F` acts on `HilbertHalfSpace F` as `borelMat (b 0 0 / b 1 1) (b 0 1 / b 1 1)`. -/
lemma borelPlus_smul_eq_borelMat {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    (τ : HilbertHalfSpace F) :
    b • τ = borelMat
      ((b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1)
      ((b : Matrix (Fin 2) (Fin 2) F) 0 1 / (b : Matrix (Fin 2) (Fin 2) F) 1 1)
      (div_ne_zero (borel_diag_entries_ne_zero hb).1 (borel_diag_entries_ne_zero hb).2) • τ := by
  funext w; apply UpperHalfPlane.ext
  have hpos := borelPlus_diag_ratio_isTotallyPositive hb
  rw [borelMat_smul_coe hpos _ τ w, smul_apply, UpperHalfPlane.coe_smul_of_det_pos
    (toGLReal_det_pos hb.1 w)]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal, Matrix.GeneralLinearGroup.map_apply,
    hb.2, map_zero, Complex.ofReal_zero, zero_mul, zero_add, map_div₀, Complex.ofReal_div]
  have hδ : (realEmb w ((b : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((map_ne_zero _).mpr (borel_diag_entries_ne_zero hb).2)
  field_simp [hδ]

/-- Restricts a global section `s : Γ(ℳ, ⊤)` to `H.U'.ι ⁻¹ᵁ ⊤` (which equals `⊤`). -/
abbrev topToPreimageTop {U' Y : Scheme.{0}} (ι : U' ⟶ Y) (ℳ : U'.Modules)
    (s : Γ(ℳ, ⊤)) : Γ(ℳ, ι ⁻¹ᵁ ⊤) :=
  ℳ.presheaf.map (eqToHom (Scheme.Hom.preimage_top ι)).op s

/-- `pullCuspSection` at `W = ⊤` intertwines `linSectionsAct` with the formal cocycle. -/
lemma pullCuspSection_linSectionsAct_top
    {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
    (k : ℕ) (g : L.G) {z₁ z₂ : L.Y'} (hz : ((L.σY' g⁻¹).asIso.hom) z₁ = z₂)
    {T₁ T₂ : Type} [CommRing T₁] [CommRing T₂] {I₁ : Ideal T₁} {I₂ : Ideal T₂}
    (e₁ : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z₁)) (L.Y'.presheaf.stalk z₁) ≃+* T₁)
    (e₂ : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z₂)) (L.Y'.presheaf.stalk z₂) ≃+* T₂)
    (ι₁ : (formalPuncturedCusp T₁ I₁).toScheme ⟶ H.U'.toScheme)
    (ι₂ : (formalPuncturedCusp T₂ I₂).toScheme ⟶ H.U'.toScheme)
    (hι₁ : ι₁ ≫ H.U'.ι = (formalPuncturedCusp T₁ I₁).ι ≫ Spec.map (CommRingCat.ofHom
      (e₁.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z₁) _))) ≫ L.Y'.fromSpecStalk z₁)
    (hι₂ : ι₂ ≫ H.U'.ι = (formalPuncturedCusp T₂ I₂).ι ≫ Spec.map (CommRingCat.ofHom
      (e₂.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z₂) _))) ≫ L.Y'.fromSpecStalk z₂)
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj H.ω ≅ InvertibleSheaf.trivial _)
    (triv₂ : (InvertibleSheaf.pullback ι₂).obj H.ω ≅ InvertibleSheaf.trivial _)
    (τ : (formalPuncturedCusp T₁ I₁).toScheme ⟶ (formalPuncturedCusp T₂ I₂).toScheme)
    (hτ : τ ≫ ι₂ = ι₁ ≫ (restrictAction L.σY' H.hU'_inv g⁻¹).asIso.hom)
    (s : Γ((TauCeti.tensorPow H.ω k).obj, ⊤)) :
    pullCuspSection H (show z₁ ∈ (⊤ : L.Y'.Opens) from trivial) e₁ ι₁ hι₁ triv₁ k
        (topToPreimageTop H.U'.ι _ (linSectionsAct (H.linω.tensorPow k) g s)) =
      evalUnitEndTop (formalCuspCocycleEnd H.linω k g ι₁ ι₂ τ hτ triv₁ triv₂) *
        τ.appTop (pullCuspSection H (show z₂ ∈ (⊤ : L.Y'.Opens) from trivial) e₂ ι₂ hι₂ triv₂ k
          (topToPreimageTop H.U'.ι _ s)) := by
  let fU := (restrictAction L.σY' H.hU'_inv g⁻¹).asIso.hom
  let ℳ := (TauCeti.tensorPow H.ω k).obj
  let β := (H.linω.tensorPow k).β g
  refine pullCuspSection_linAction H k g hz trivial trivial (Scheme.Hom.preimage_top _)
    e₁ e₂ ι₁ ι₂ hι₁ hι₂ triv₁ triv₂ τ hτ _ _ ?_
  change ℳ.presheaf.map (𝟙 _) (ℳ.presheaf.map (𝟙 _) (β.app ⊤ (fU.pullbackSections ℳ ⊤ s))) =
    (((Scheme.Modules.pullbackPushforwardAdjunction fU).unit.app ℳ ≫
      (Scheme.Modules.pushforward fU).map β).app ⊤) (ℳ.presheaf.map (𝟙 _) s)
  simp only [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Hom.pullbackSections_apply]
  rfl

private lemma mapFormalQSeries_constHom {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) :
    mapFormalQSeries (F := F) (M := M) φ (FormalQSeries.constHom a) =
      FormalQSeries.constHom (φ a) := by
  classical
  ext ν
  change φ (if ν = PosSupport.zero M then a else 0) = if ν = PosSupport.zero M then φ a else 0
  split_ifs <;> simp

/-- **Formal cocycle determination via convergent `q`-series and domain cancellation:**
if a nonzero global section `s` of `H.ω^{⊗ k}` and `g • s` have convergent `q`-expansions at `z`
related by `F_gs τ = φO ε * F_s (borelMat u t • τ)`, and `σ_T` acts on the `q`-expansion of `s`
as `borelQSeriesHom u t`, then `evalUnitEndTop (formalCuspCocycleEnd ...)` equals `constHom ε`. -/
theorem formalCuspCocycleEnd_eq_constHom_of_convergent
    {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {L_cov : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L_cov}
    (H : S7HodgeSheafOData L_cov Q) (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (hU_fin : U.FiniteIndex) (hL_ne : L ≠ ⊥)
    {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (hIC : IsIntegrallyClosed (FormalRingQ0Lat L M_hi hL U hU hUL A))
    {z : L_cov.Y'}
    (e : AdicCompletion (maximalIdeal (L_cov.Y'.presheaf.stalk z)) (L_cov.Y'.presheaf.stalk z) ≃+*
      FormalRingQ0Lat L M_hi hL U hU hUL A)
    (ι : (formalPuncturedCusp (FormalRingQ0Lat L M_hi hL U hU hUL A)
      (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (hι : ι ≫ H.U'.ι = (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom
      (e.toRingHom.comp (algebraMap (L_cov.Y'.presheaf.stalk z) _))) ≫ L_cov.Y'.fromSpecStalk z)
    (triv : (InvertibleSheaf.pullback ι).obj H.ω ≅ InvertibleSheaf.trivial _)
    (g : L_cov.G) (hz : ((L_cov.σY' g⁻¹).asIso.hom) z = z)
    (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom A
        (formalCuspRingEquivOfAut ((L_cov.σY' g⁻¹).asIso.hom) hz e e x) =
      FormalRingQ0Lat.constCoeffHom A x)
    (φA : A →+* ℂ) (hφA : Function.Injective φA)
    (k : ℕ) (ε : A)
    {u : (𝓞 F)ˣ} (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) (t : F)
    (C_k : ℂ) (F_s F_gs : HilbertHalfSpace F → ℂ)
    (hF : ∀ τ, F_gs τ = φA ε * F_s (borelMat ((u : 𝓞 F) : F) t
      (RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero) • τ))
    (s : Γ((TauCeti.tensorPow H.ω k).obj, ⊤))
    (hconv_s : IsConvergentQSeries (mapFormalQSeries φA
        (pullCuspFormalSeries H hg hU_fin hL_ne A hIC (show z ∈ (⊤ : L_cov.Y'.Opens) from trivial)
          e ι hι triv k (topToPreimageTop H.U'.ι _ s)).1.1)
      (fun τ ↦ C_k * F_s τ))
    (hconv_gs : IsConvergentQSeries (mapFormalQSeries φA
        (pullCuspFormalSeries H hg hU_fin hL_ne A hIC (show z ∈ (⊤ : L_cov.Y'.Opens) from trivial)
          e ι hι triv k (topToPreimageTop H.U'.ι _ (linSectionsAct (H.linω.tensorPow k) g s))).1.1)
      (fun τ ↦ C_k * F_gs τ))
    (hσ : mapFormalQSeries φA
        (formalCuspRingEquivOfAut ((L_cov.σY' g⁻¹).asIso.hom) hz e e
          (pullCuspFormalSeries H hg hU_fin hL_ne A hIC (show z ∈ (⊤ : L_cov.Y'.Opens) from trivial)
            e ι hι triv k (topToPreimageTop H.U'.ι _ s))).1.1 =
      borelQSeriesHom (NumberField.mem_totallyPositiveIntegerUnits.mp hu) t
        (unit_mul_mem_fracIdeal u M_hi)
        (mapFormalQSeries φA
          (pullCuspFormalSeries H hg hU_fin hL_ne A hIC (show z ∈ (⊤ : L_cov.Y'.Opens) from trivial)
            e ι hι triv k (topToPreimageTop H.U'.ι _ s)).1.1))
    (hs_ne : pullCuspFormalSeries H hg hU_fin hL_ne A hIC
        (show z ∈ (⊤ : L_cov.Y'.Opens) from trivial)
        e ι hι triv k (topToPreimageTop H.U'.ι _ s) ≠ 0) :
    evalUnitEndTop (formalCuspCocycleEnd H.linω k g ι ι
        (formalPuncturedCuspIsoOfRingEquiv A
          (formalCuspRingEquivOfAut ((L_cov.σY' g⁻¹).asIso.hom) hz e e) hconst)
        (formalPuncturedCuspIsoOfAut_comp_ι H g hz A e e hconst ι ι hι hι) triv triv) =
      puncturedCuspGlobalRingHom _ (FormalRingQ0Lat.augIdeal A) (FormalRingQ0Lat.constHom A ε) := by
  let T := FormalRingQ0Lat L M_hi hL U hU hUL A
  let : IsDomain T := isDomain_formalRingQ0Lat
  let : IsNoetherianRing T := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne A
  let := hU_fin; have := hIC
  let σ_T := formalCuspRingEquivOfAut ((L_cov.σY' g⁻¹).asIso.hom) hz e e
  let τ_g := formalPuncturedCuspIsoOfRingEquiv A σ_T hconst
  have hτ_g := formalPuncturedCuspIsoOfAut_comp_ι H g hz A e e hconst ι ι hι hι
  let e_hart := (puncturedCuspToSpecSections T (FormalRingQ0Lat.augIdeal A)).trans
    (formalPuncturedCusp_sectionsEquiv hg hL_ne A)
  let q_s : T := pullCuspFormalSeries H hg hU_fin hL_ne A hIC
    (show z ∈ (⊤ : L_cov.Y'.Opens) from trivial) e ι hι triv k (topToPreimageTop H.U'.ι _ s)
  let q_gs : T := pullCuspFormalSeries H hg hU_fin hL_ne A hIC
    (show z ∈ (⊤ : L_cov.Y'.Opens) from trivial) e ι hι triv k
    (topToPreimageTop H.U'.ι _ (linSectionsAct (H.linω.tensorPow k) g s))
  let coc := evalUnitEndTop (formalCuspCocycleEnd H.linω k g ι ι τ_g hτ_g triv triv)
  have hconv_rhs : IsConvergentQSeries
      (FormalQSeries.constHom (φA ε) *
        borelQSeriesHom (NumberField.mem_totallyPositiveIntegerUnits.mp hu) t
          (unit_mul_mem_fracIdeal u M_hi) (mapFormalQSeries φA q_s.1.1))
      (fun τ ↦ C_k * F_gs τ) := by
    have hm := hasSum_formalQSeries_mul (isConvergentQSeries_constHom (M := M_hi) (φA ε))
      (isConvergentQSeries_borelQSeriesHom (NumberField.mem_totallyPositiveIntegerUnits.mp hu) t
        (unit_mul_mem_fracIdeal u M_hi) hconv_s)
    have hfun : (fun τ ↦ φA ε * (C_k * F_s (borelMat ((u : 𝓞 F) : F) t _ • τ))) =
        (fun τ ↦ C_k * F_gs τ) := funext fun τ ↦ by rw [hF τ, mul_left_comm]
    exact hfun ▸ hm
  have hq_C : mapFormalQSeries φA q_gs.1.1 =
      mapFormalQSeries φA (FormalRingQ0Lat.constHom A ε * σ_T q_s).1.1 := by
    have heq := formalQSeries_eq_of_isConvergentQSeries_eq hconv_gs hconv_rhs
    rw [← hσ, ← mapFormalQSeries_constHom φA ε, ← map_mul] at heq
    exact heq
  have hq_T : q_gs = FormalRingQ0Lat.constHom A ε * σ_T q_s :=
    Subtype.ext (Subtype.ext (mapFormalQSeries_injective hφA hq_C))
  have hq_coc : q_gs = e_hart coc * σ_T q_s := by
    have hlin := pullCuspSection_linSectionsAct_top H k g hz e e ι ι hι hι triv triv τ_g hτ_g s
    have hτ_top := hartogs_formalPuncturedCuspIso_appTop hg hU_fin hL_ne hU_fin hL_ne A hIC hIC
      σ_T hconst (pullCuspSection H (show z ∈ (⊤ : L_cov.Y'.Opens) from trivial) e ι hι triv k
        (topToPreimageTop H.U'.ι _ s))
    change e_hart (pullCuspSection H _ e ι hι triv k _) = e_hart coc * σ_T q_s
    rw [hlin, map_mul]
    exact congrArg (e_hart coc * ·) hτ_top
  have hσ_ne : σ_T q_s ≠ 0 := fun h0 ↦ hs_ne (σ_T.injective (h0.trans (map_zero σ_T).symm))
  have hcoc_T : e_hart coc = FormalRingQ0Lat.constHom A ε :=
    mul_right_cancel₀ hσ_ne (hq_coc.symm.trans hq_T)
  apply e_hart.injective
  exact hcoc_T.trans (hartogs_comp_puncturedCuspGlobalRingHom T (FormalRingQ0Lat.augIdeal A)
    (two_le_coheight_formalRingQ0Lat_augIdeal hg hL_ne) (FormalRingQ0Lat.constHom A ε)).symm

end BorelActionAndCancel

end Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
