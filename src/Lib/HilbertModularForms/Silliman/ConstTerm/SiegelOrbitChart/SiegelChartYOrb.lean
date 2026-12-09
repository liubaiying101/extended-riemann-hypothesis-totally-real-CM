module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.SiegelChartComplex
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.CanonCuspChartComp
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexEmbedding
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.SiegelChartBuild
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ChartQExpInj
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.GammaCoreIdeal
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.OrbitK1AbGen
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.SiegelChartBuildAux
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioChartLift
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Bundled Complex Siegel Chart Package on `yOrbUnr` (`SiegelChartYOrb`)

1. `FracHomℂ` and `ExtendsιO`: opaque-to-reducible wrappers for `FractionRing O' →+* ℂ` and
   `(complexBaseHom U.S.OUnr φ).comp U.S.toUnr = U.G.ιO` that prevent DAG blowup in kernel
   checking of downstream `def` signatures on `U.S.OUnr`.
2. `FormalChartSiegelPkg`: bundled `SiegelChartComplexData Γ_stab (ℂ ⊗[O'] Γ(Y, D.W))` with
   domain/normality/finite-type instances, congruence bounds `GammaPrincipal P M_core c_star ≤
   Γ_stab ≤ GammaPrincipal P 1 c_star`, cleared-denominator `q`-expansion compatibility
   (`hqExp_cleared`), and `Γ_stab`-invariance of `S.η`.
3. `exists_siegelChartPkg_yOrbUnr`: unconditional existence of `FormalChartSiegelPkg` on the
   compositum-compatible chart `canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsLocalRing NumberField
  TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

/-- Semireducible alias for `FractionRing O' →+* ℂ` keeping concrete `U.S.OUnr` signatures small. -/
def FracHomℂ (O' : Type) [CommRing O'] : Type := FractionRing O' →+* ℂ

section GenericPkg

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Bundled complex Siegel chart package for a `FormalCuspChartData O' toBase`, abstracting over
`O'`, `Y`, `toBase`, `D`, and `φ`. -/
structure FormalChartSiegelPkg (P : PolarizationData F) (c_star : NarrowClassGroup F)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}
    (D : FormalCuspChartData (F := F) O' toBase) (φ : FractionRing O' →+* ℂ) where
  hdom :
    letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
    letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
    IsDomain (ℂ ⊗[O'] Γ(Y, D.W))
  hint :
    letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
    letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
    IsIntegrallyClosed (ℂ ⊗[O'] Γ(Y, D.W))
  hft :
    letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
    letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
    Algebra.FiniteType ℂ (ℂ ⊗[O'] Γ(Y, D.W))
  Γ_stab : Subgroup (GL (Fin 2) F)
  S :
    letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
    letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
    letI : IsDomain (ℂ ⊗[O'] Γ(Y, D.W)) := hdom
    SiegelChartComplexData (F := F) Γ_stab (ℂ ⊗[O'] Γ(Y, D.W))
  hcore : ∃ M_core : (Ideal (𝓞 F))⁰, GammaPrincipal P M_core c_star ≤ Γ_stab
  hle_one : Γ_stab ≤ GammaPrincipal P 1 c_star
  hqExp_cleared :
    letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
    letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
    ∀ b : ℂ ⊗[O'] Γ(Y, D.W),
      ∃ (N_b D_b : FormalQSeries F D.M_hi ℂ) (fN_b fD_b : HilbertHalfSpace F → ℂ),
        D_b ≠ 0 ∧ IsConvergentQSeries N_b fN_b ∧ IsConvergentQSeries D_b fD_b ∧
        D_b * (chartQExpℂ D φ b).1.1 = N_b ∧
        ∀ z : HilbertHalfSpace F, S.Δ z ≠ 0 → fN_b z = fD_b z * S.η z b
  hη_inv : ∀ γ ∈ Γ_stab, ∀ z, S.Δ z ≠ 0 → S.Δ (γ • z) ≠ 0 ∧ S.η (γ • z) = S.η z

private lemma exists_formalChartSiegelPkg_abstract
    {P : PolarizationData F} {c_star : NarrowClassGroup F}
    {M_big : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {M_core : (Ideal (𝓞 F))⁰}
    (hg : 2 ≤ Module.finrank ℚ F) (abc : AugBaseCoords P c_star M_core)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}
    (D : FormalCuspChartData (F := F) O' toBase)
    (hM_le : (M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ D.M_hi)
    (φ : FractionRing O' →+* ℂ)
    (hinst :
      letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
      letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
      IsDomain (ℂ ⊗[O'] Γ(Y, D.W)) ∧ IsIntegrallyClosed (ℂ ⊗[O'] Γ(Y, D.W)) ∧
        Algebra.FiniteType ℂ (ℂ ⊗[O'] Γ(Y, D.W)))
    (E_S0 : FormalQSeries F M_big ℂ) (E_Fn0 : HilbertHalfSpace F → ℂ)
    (hES0_ne : E_S0 ≠ 0) (hEFn0_ne : E_Fn0 ≠ 0)
    (hE0_conv : IsConvergentQSeries E_S0 E_Fn0)
    (hE0_mod : ClassicalModularForm (GammaPrincipal P M_core c_star) ((4 * 1 : ℕ) : ℤ) E_Fn0)
    {ι_ab : Type} [Fintype ι_ab]
    (denS : ι_ab → FormalQSeries F M_big ℂ) (denFn : ι_ab → HilbertHalfSpace F → ℂ)
    (w_ab : ι_ab → ℕ)
    (hdenS_ne : ∀ fg, denS fg ≠ 0) (hden_ne : ∀ fg, denFn fg ≠ 0)
    (hden_conv : ∀ fg, IsConvergentQSeries (denS fg) (denFn fg))
    (hden_mod : ∀ fg, ClassicalModularForm (GammaPrincipal P M_core c_star)
      ((4 * w_ab fg : ℕ) : ℤ) (denFn fg))
    (hmem :
      letI : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
      ∀ b, algebraMap (FormalQSeries F D.M_hi ℂ) _ (chartQSeriesHomℂ D φ b) ∈
        modFracSubfield P D.M_hi M_core c_star)
    (hnb_sep :
      letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
      letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
      letI : IsDomain (ℂ ⊗[O'] Γ(Y, D.W)) := hinst.1
      ∀ tb : ThetaRatioBData P D.M_hi M_core c_star (ℂ ⊗[O'] Γ(Y, D.W)) (chartQSeriesHomℂ D φ),
        (∀ τ, tb.Δ₀_Fn τ ≠ 0 → ∀ fg, denFn fg τ ≠ 0) →
        Nonempty (NoetherBData P (ℂ ⊗[O'] Γ(Y, D.W)) (chartQSeriesHomℂ D φ) tb) ∧
        ∃ b_den : ι_ab → ℂ ⊗[O'] Γ(Y, D.W), (∀ fg, b_den fg ≠ 0) ∧
          ∀ τ₁ τ₂ (h₁ : tb.Δ₀_Fn τ₁ ≠ 0) (h₂ : tb.Δ₀_Fn τ₂ ≠ 0),
            (∀ fg, tb.η₀ τ₁ h₁ (b_den fg) ≠ 0) → tb.η₀ τ₁ h₁ = tb.η₀ τ₂ h₂ →
            ∃ γ ∈ GammaPrincipal P 1 c_star, γ • τ₁ = τ₂) :
    Nonempty (FormalChartSiegelPkg P c_star D φ) := by
  let _ : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
  let _ : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
  let _ : IsDomain (ℂ ⊗[O'] Γ(Y, D.W)) := hinst.1
  let _ : Algebra.FiniteType ℂ (ℂ ⊗[O'] Γ(Y, D.W)) := hinst.2.2
  let _ : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
  have hqExpB_alg (c : ℂ) : chartQSeriesHomℂ D φ (algebraMap ℂ _ c) = FormalQSeries.constHom c := by
    dsimp only [chartQSeriesHomℂ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [chartQExpℂ_algebraMap]; rfl
  have hqExpB_inj : Function.Injective (chartQSeriesHomℂ D φ) := fun _ _ hab ↦
    chartQExpℂ_injective D φ D.genericChartHom_injective (Subtype.ext (Subtype.ext hab))
  let tb₀ := mkThetaRatioBData P D.M_hi M_core c_star (ℂ ⊗[O'] Γ(Y, D.W)) (chartQSeriesHomℂ D φ)
    hqExpB_alg hmem 1 one_pos (formalQSeriesOfLe hM_le ℂ E_S0) E_Fn0
    (fun h0 ↦ hES0_ne (formalQSeriesOfLe_inj hM_le ℂ (h0.trans (map_zero _).symm)))
    hEFn0_ne (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM_le hE0_conv) hE0_mod
  let ab_S : FormalQSeries F D.M_hi ℂ := ∏ fg, formalQSeriesOfLe hM_le ℂ (denS fg)
  let ab_Fn : HilbertHalfSpace F → ℂ := fun τ ↦ ∏ fg, denFn fg τ
  have hab_Sne : ab_S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun fg _ h0 ↦
    hdenS_ne fg (formalQSeriesOfLe_inj hM_le ℂ (h0.trans (map_zero _).symm))
  have hab_ne : ab_Fn ≠ 0 :=
    (isHolomorphic_prod_ne_zero Finset.univ denFn (fun fg _ ↦ (hden_mod fg).1)
      (fun fg _ ↦ hden_ne fg)).2
  have hab_conv : IsConvergentQSeries ab_S ab_Fn :=
    isConvergentQSeries_prod_finset Finset.univ _ _ fun fg _ ↦
      OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM_le (hden_conv fg)
  have hab_mod := cmf_finset_prod M_core c_star Finset.univ w_ab denFn (fun fg _ ↦ hden_mod fg)
  obtain ⟨tb, hΔ_den⟩ :
      ∃ tb : ThetaRatioBData P D.M_hi M_core c_star (ℂ ⊗[O'] Γ(Y, D.W)) (chartQSeriesHomℂ D φ),
        ∀ τ, tb.Δ₀_Fn τ ≠ 0 → ∀ fg, denFn fg τ ≠ 0 :=
    ⟨tb₀.mulDen hab_Sne hab_ne hab_conv hab_mod, fun _ hτ fg ↦
      Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hτ) fg (Finset.mem_univ fg)⟩
  obtain ⟨⟨nb⟩, b_den, hb_den_ne, hsep⟩ := hnb_sep tb hΔ_den
  obtain ⟨Γ_stab, S, hcore_le, hstab_le, hclr, hinv⟩ :=
    exists_siegelChartComplexData_abstract hg abc hqExpB_inj hqExpB_alg tb nb b_den hb_den_ne hsep
  exact ⟨⟨hinst.1, hinst.2.1, hinst.2.2, Γ_stab, S, ⟨M_core, hcore_le⟩, hstab_le, hclr, hinv⟩⟩

end GenericPkg

section YOrbPkg

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma complexOUnrHom_eq_complexBaseHom (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (φ : FracHomℂ U.S.OUnr) :
    complexOUnrHom U φ = complexBaseHom U.S.OUnr φ := by
  dsimp only [FracHomℂ] at φ
  ext x; exact congrArg φ rfl

/-- Condition that `φ : FractionRing U.S.OUnr →+* ℂ` extends the global embedding `U.G.ιO`. -/
def ExtendsιO (U : S7CommonUnramifiedSetup P p m_aux hpm) (φ : FracHomℂ U.S.OUnr) : Prop :=
  (complexBaseHom U.S.OUnr φ).comp U.S.toUnr = U.G.ιO

lemma extendsιO_iff (U : S7CommonUnramifiedSetup P p m_aux hpm) (φ : FracHomℂ U.S.OUnr) :
    ExtendsιO U φ ↔ (complexOUnrHom U φ).comp U.S.toUnr = U.G.ιO := by
  rw [ExtendsιO, complexOUnrHom_eq_complexBaseHom U φ]

theorem exists_fracHomℂ_extendsιO (U : S7CommonUnramifiedSetup P p m_aux hpm) :
    ∃ φ : FracHomℂ U.S.OUnr, ExtendsιO U φ := by
  obtain ⟨φ, hφ⟩ := exists_complex_embedding_extending_ιO U
  exact ⟨φ, (extendsιO_iff U φ).mpr hφ⟩

private lemma tensor_props_of_eq {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {f g : R →+* ℂ} (hfg : f = g) :
    (letI : Algebra R ℂ := f.toAlgebra
     IsDomain (ℂ ⊗[R] B) ∧ IsIntegrallyClosed (ℂ ⊗[R] B) ∧ Algebra.FiniteType ℂ (ℂ ⊗[R] B)) →
    (letI : Algebra R ℂ := g.toAlgebra
     IsDomain (ℂ ⊗[R] B) ∧ IsIntegrallyClosed (ℂ ⊗[R] B) ∧ Algebra.FiniteType ℂ (ℂ ⊗[R] B)) := by
  subst hfg; exact id

lemma chartB_instances_base (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    (φ : FracHomℂ U.S.OUnr) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
    letI : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
    IsDomain (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) ∧
      IsIntegrallyClosed (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) ∧
      Algebra.FiniteType ℂ (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
  have h := chartB_instances U hg 𝔫 o D φ
  exact @tensor_props_of_eq U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) _ _
    (openAlgebraO (yOrbUnrBase U 𝔫 o) D.W) (complexOUnrHom U φ) (complexBaseHom U.S.OUnr φ)
    (complexOUnrHom_eq_complexBaseHom U φ) ⟨h.1, h.2.1, h.2.2.1⟩

/-- Unconditional existence of `FormalChartSiegelPkg` on `canonCuspChart_yOrbUnr_comp`. -/
theorem exists_siegelChartPkg_yOrbUnr
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)]
    (φ : FracHomℂ U.S.OUnr) (hφ : ExtendsιO U φ) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    Nonempty (FormalChartSiegelPkg P (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
      (canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr) φ) := by
  classical
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  have hφ' : (complexOUnrHom U φ).comp U.S.toUnr = U.G.ιO := (extendsιO_iff U φ).mp hφ
  let c₀ := orbitBaseClass 𝔫 o; let c_star := orbitClass 𝔫 c₀ j.2
  let cp := yOrbUnrStdCuspParams U 𝔫 o j; let ref := yOrbUnrChartRefine U 𝔫 o j
  let td := yOrbUnrStdTwistedQExp_comp U 𝔫 o j hpr
  let D := canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr
  obtain ⟨M_core, -, hcore⟩ := exists_gammaCore_ideal U 𝔫 c₀ c_star
    (fun k ↦ E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * (orbitElem U.G 𝔫 c₀ j.1 j.2)⁻¹))
    (fun k ↦ (cp.hγ'_pu k).1) 1
  obtain ⟨mf⟩ := exists_orbitK1ModFormData hg U 𝔫 c₀ td.qd.ch cp M_core c_star hcore
  obtain ⟨E_S0, E_Fn0, hES0_ne, hEFn0_ne, hE0_conv, hE0_mod⟩ :=
    exists_pos_weight_theta_form hg U 𝔫 o j hpr M_core hcore
  obtain ⟨abc⟩ := exists_augBaseCoords hg (U.G.X c_star) M_core
  refine exists_formalChartSiegelPkg_abstract hg abc D ref.hM₁_le φ
    (chartB_instances_base U hg 𝔫 o D φ)
    E_S0 E_Fn0 hES0_ne hEFn0_ne hE0_conv hE0_mod
    (fun fg : OrbitΩ U.G c_star → OrbitT U.G c_star ↦ mf.denS (.ab j fg))
    (fun fg ↦ mf.denFn (.ab j fg))
    (fun fg ↦ mf.weightMult (.ab j fg))
    (fun fg ↦ mf.hdenS_ne (.ab j fg))
    (fun fg ↦ mf.hden_ne (.ab j fg))
    (fun fg ↦ mf.hden_conv (.ab j fg))
    (fun fg ↦ mf.hden_mod (.ab j fg))
    (fun b ↦ chartQExpℂ_mem_modFracSubfield U hg 𝔫 o j hpr mf φ hφ' b)
    (fun tb hΔ_den ↦ ?_)
  refine ⟨exists_noetherBData U hg 𝔫 o j hpr mf φ hφ' tb hΔ_den, ?_⟩
  choose b_num b_den hb_den_ne hcleared using
    fun fg ↦ abGen_exists_b_num_den U hg 𝔫 o j hpr mf φ hφ' fg
  exact ⟨b_den, hb_den_ne, fun τ₁ τ₂ h₁ h₂ hb₁ hη ↦
    exists_gammaPrincipal_one_of_eta0_eq_ab U hg 𝔫 o j hpr mf φ
      tb b_num b_den hcleared h₁ h₂ hb₁ (hΔ_den τ₁ h₁) (hΔ_den τ₂ h₂) hη⟩

end YOrbPkg

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
