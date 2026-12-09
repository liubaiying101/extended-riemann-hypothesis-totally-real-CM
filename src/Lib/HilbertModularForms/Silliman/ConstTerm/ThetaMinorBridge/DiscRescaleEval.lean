module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.DualBasisDet

/-!
# Uniform `|disc(F)|^{1/(2g)}` Complex Evaluation Rescaling

Uniformly rescales `evalDataGlob_trueSetup` by `discScale F = |disc(F)|^{1/(2g)}` (independent of
the narrow ideal class `c`), preserving `hgamma₁_glob` and `hdia₁_glob`, so that
`normFactor P k c * evalHodgeRaw C k s c τ` carries `((N(P.t c) * √|disc(F)|)⁻¹)^k`, cancelling
`(rmThetaDualBasisMatrix (P.t c) he).det ^ k` up to `(±1)^k`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex MonoidalCategory
  NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
open Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
open Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section DiscScale

variable (F : Type) [Field F] [NumberField F]

/-- Positive real uniform rescaling constant `|disc(F)|^{1/(2g)}`. -/
def discScale : ℂ :=
  (((|(NumberField.discr F : ℝ)|) ^ (1 / (2 * (Module.finrank ℚ F : ℝ))) : ℝ) : ℂ)

lemma abs_discr_pos : (0 : ℝ) < |(NumberField.discr F : ℝ)| :=
  abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))

lemma discScale_ne_zero : discScale F ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_discr_pos F) _).ne'

lemma discScale_pow_finrank :
    (discScale F) ^ Module.finrank ℚ F = (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ) := by
  unfold discScale
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_discr_pos F).le,
    Real.sqrt_eq_rpow]
  congr 2
  have hg : (Module.finrank ℚ F : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne'
  field_simp [hg]

end DiscScale

section GlobalEvalRescale

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private abbrev unitSmulEnd (a : ℂ) :
    𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
  ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ a))

private lemma unitSmulEnd_comm (a b : ℂ) :
    unitSmulEnd a ≫ unitSmulEnd b = unitSmulEnd b ≫ unitSmulEnd a := by
  apply ObjectProperty.hom_ext
  change (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ a) ≫
      (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ b) =
    (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ b) ≫
      (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ a)
  rw [← Scheme.Modules.globalSectionsSmul_mul, ← Scheme.Modules.globalSectionsSmul_mul, mul_comm]

private lemma equivariance_rescale_aux {C : Type*} [Category C] {A B D₁ D₂ E : C}
    {f₁ : A ⟶ B} {f₂ : B ⟶ D₁} {t₁ t₁' : D₁ ⟶ E} {e : A ⟶ D₂} {t₂ t₂' : D₂ ⟶ E}
    {s₁ s₂ u : E ⟶ E}
    (heq : f₁ ≫ f₂ ≫ t₁ = e ≫ t₂ ≫ u)
    (hr₁ : t₁' = t₁ ≫ s₁) (hr₂ : t₂' = t₂ ≫ s₂)
    (hs : s₁ = s₂) (hcomm : u ≫ s₂ = s₂ ≫ u) :
    f₁ ≫ f₂ ≫ t₁' = e ≫ t₂' ≫ u := by
  rw [hr₁, hr₂, hs, ← Category.assoc f₂ t₁ s₂, ← Category.assoc f₁ (f₂ ≫ t₁) s₂,
    heq, Category.assoc, Category.assoc, hcomm, ← Category.assoc t₂ s₂ u]

/-- Uniformly rescale every component family of a `GlobalComplexHodgeEvalData` by a single nonzero
complex scalar `α` (independent of the narrow ideal class `c`). Preserves `hgamma₁_glob` and
`hdia₁_glob`. -/
def rescaleGlobalComplexHodgeEvalData {M : S7CommonGlobalModels P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {ω_glob : InvertibleSheaf (yTrueAbelianOpenμ M 𝔫).toScheme}
    {lin_glob : SheafLinearization
      (restrictAction (yTrueActμ M 𝔫) (isInvariant_yTrueAbelianOpenμ M 𝔫)) ω_glob.obj}
    {ι_glob : M.OGlob →+* ℂ}
    (Gdata : GlobalComplexHodgeEvalData M 𝔫 ω_glob lin_glob ι_glob)
    (α : ℂ) (hα : α ≠ 0) :
    GlobalComplexHodgeEvalData M 𝔫 ω_glob lin_glob ι_glob where
  fam c := rescaleHodgePullbackFamily (Gdata.fam c) α hα
  q_glob := Gdata.q_glob
  hq_glob_over := Gdata.hq_glob_over
  eω_glob := Gdata.eω_glob
  hgamma₁_glob c γ hγ τ := by
    obtain ⟨h, hη, heq⟩ := Gdata.hgamma₁_glob c γ hγ τ
    exact ⟨h, hη, equivariance_rescale_aux heq
      (fiberTriv₁_rescale ω_glob (Gdata.fam c) (Gdata.q_glob c) (Gdata.eω_glob c) α hα (γ • τ))
      (fiberTriv₁_rescale ω_glob (Gdata.fam c) (Gdata.q_glob c) (Gdata.eω_glob c) α hα τ)
      rfl (unitSmulEnd_comm _ _)⟩
  hdia₁_glob 𝔞 c := by
    obtain ⟨c', γ, u, hγ, hu, hrep, hτ_all⟩ := Gdata.hdia₁_glob 𝔞 c
    refine ⟨c', γ, u, hγ, hu, hrep, fun τ ↦ ?_⟩
    obtain ⟨g, hg, hη, heq⟩ := hτ_all τ
    have hg_eq : (Gdata.fam c).g = (Gdata.fam c').g :=
      (Gdata.fam c).hg.symm.trans (Gdata.fam c').hg
    exact ⟨g, hg, hη, equivariance_rescale_aux heq
      (fiberTriv₁_rescale ω_glob (Gdata.fam c) (Gdata.q_glob c) (Gdata.eω_glob c) α hα τ)
      (fiberTriv₁_rescale ω_glob (Gdata.fam c') (Gdata.q_glob c') (Gdata.eω_glob c') α hα (γ⁻¹ • τ))
      (congrArg (fun n ↦ unitSmulEnd ((α ^ n)⁻¹)) hg_eq)
      (unitSmulEnd_comm _ _)⟩

/-- Post-U4 `evalDataGlob_trueSetup` already carries the uniform `|disc(F)|^{1/(2g)}` rescaling. -/
abbrev evalDataGlob_discRescaled (hg : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) (hpos : HPosProp F p 𝔫) :
    GlobalComplexHodgeEvalData (mkTrueSetup P p 𝔫).G 𝔫
      (trueCoverHodgeLinInput_trueSetup P p 𝔫).ω_glob
      (trueCoverHodgeLinInput_trueSetup P p 𝔫).lin_glob
      (mkTrueSetup P p 𝔫).G.ιO :=
  evalDataGlob_trueSetup hg P p 𝔫 hpos

/-- Combined `normFactor * evalHodgeRaw` comparison for `evalDataGlob_discRescaled` against the
unrescaled `evalViaTriv₁` on `famUnres_trueSetup`: cancels both `N(P.t c)` and `√|disc(F)|`. -/
theorem normFactor_mul_evalHodgeRaw_evalDataGlob_discRescaled {hg : 2 ≤ Module.finrank ℚ F}
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) (hpos : HPosProp F p 𝔫)
    (Q : S7QuotientProjModel (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫))
    (m : ℕ) (hm : 0 < m) (φO : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ)
    (hφO : φO.comp (trueToUnr (mkTrueSetup P p 𝔫) 𝔫) = (mkTrueSetup P p 𝔫).G.ιO)
    (k : ℕ)
    (s : Γ((TauCeti.tensorPow (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 Q
      (trueCoverHodgeLinInput_trueSetup P p 𝔫).ω_glob
      (trueCoverHodgeLinInput_trueSetup P p 𝔫).lin_glob m hm).ω k).obj, ⊤))
    (c : NarrowClassGroup F) (τ : HilbertHalfSpace F) :
    let U := mkTrueSetup P p 𝔫
    let ω_glob := (trueCoverHodgeLinInput_trueSetup P p 𝔫).ω_glob
    let lin_glob := (trueCoverHodgeLinInput_trueSetup P p 𝔫).lin_glob
    let C₁ := (evalDataGlob_discRescaled hg P p 𝔫 hpos).ofCanonicalEmbedding
      U 𝔫 Q ω_glob lin_glob m hm φO hφO
    ∃ (q₀ : (famUnres_trueSetup P p 𝔫 c).Y ⟶
          (mkS7HodgeSheafODataTrue hg U 𝔫 Q ω_glob lin_glob m hm).U'.toScheme)
      (eω₀ : (InvertibleSheaf.pullback ((famUnres_trueSetup P p 𝔫 c).U.ι ≫ q₀)).obj
          (mkS7HodgeSheafODataTrue hg U 𝔫 Q ω_glob lin_glob m hm).ω ≅
        (InvertibleSheaf.pullback (famUnres_trueSetup P p 𝔫 c).p_U).obj
          (globalHodgeLine (famUnres_trueSetup P p 𝔫 c).S (famUnres_trueSetup P p 𝔫 c).A
            (famUnres_trueSetup P p 𝔫 c).g)),
      HEq q₀ (C₁.q c) ∧ HEq eω₀ (C₁.eω c) ∧
      normFactor P (k : ℤ) c * evalHodgeRaw C₁ k s c τ =
        ((((FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) *
            (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ))⁻¹) ^ k *
          evalViaTriv₁ ((famUnres_trueSetup P p 𝔫 c).D.η τ ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫ q₀)
            (fiberTriv₁ (mkS7HodgeSheafODataTrue hg U 𝔫 Q ω_glob lin_glob m hm).ω
              (famUnres_trueSetup P p 𝔫 c) q₀ eω₀ τ) k s := by
  intro U ω_glob lin_glob C₁
  obtain ⟨q₀, eω₀, hq₀, heω₀, hev⟩ :=
    normFactor_mul_evalHodgeRaw_evalDataGlob_trueSetup (hg := hg) P p 𝔫 hpos Q m hm φO hφO k s c τ
  refine ⟨q₀, eω₀, hq₀, heω₀, ?_⟩
  rw [hev, mul_inv]

end GlobalEvalRescale

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
