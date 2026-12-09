module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspSkyscraperProd
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.BorelQExpEquiv
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartOrb
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.CommonAffine
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OUnrComplexEmb
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Stabilizer Action (`hstab_orb_raw` ← Direction) via Borel Equivariance (`StabBorelAct`)

1. `exists_orbitG0_borel_of_cuspDiaAct_eq`: if `cuspDiaAct p 𝔞 (Quotient.out q) = Quotient.out q`,
   there exists `γ ∈ diamondOrbitSubgroup P 𝔫 c₀` lifting `⟨rayClassMk 𝔫 𝔞, hd⟩` (WITHOUT `⁻¹`)
   such that `γ * ch.g_q = ch.g_q * b` for some `b ∈ BorelPlus F`.
2. `chartOrbOfChoice_section_comp_act_eq_of_borel`: any `γ ∈ diamondOrbitSubgroup` satisfying
   `γ * ch.g_q = ch.g_q * b` (`b ∈ BorelPlus F`) fixes `(chartOrbOfChoice U hg 𝔫 ch).section_`.
3. `chartOrbOfChoice_hstab_orb_mpr` & `chartOrb_hstab_orb_mpr`: the `←` direction of `hstab_orb_raw`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsLocalRing Limits NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section StabBorelAct

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

omit [NumberField.IsTotallyReal F] in
private lemma scalarGL_comm_gl (s : 𝔸ᶠ[𝓞 F, F]ˣ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    scalarGL s * g = g * scalarGL s :=
  Units.ext (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm])

/-- If `cuspDiaAct p 𝔞 (Quotient.out q) = Quotient.out q`, there exists `γ ∈ diamondOrbitSubgroup`
projecting to `⟨rayClassMk 𝔫 𝔞, hd⟩` (WITHOUT `⁻¹`) with `γ * ch.g_q = ch.g_q * b`, `b ∈ BorelPlus F`. -/
theorem exists_orbitG0_borel_of_cuspDiaAct_eq (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (hfix : cuspDiaAct p 𝔞 (Quotient.out q) = Quotient.out q) :
    let c₀ := orbitBaseClass 𝔫 (orbIdx ch.pkg q)
    ∃ (hd : rayClassMk (narrowRayModulus 𝔫) 𝔞 ∈ diamondStab 𝔫)
      (γ : diamondOrbitSubgroup P 𝔫 c₀) (b : GL (Fin 2) F),
      b ∈ BorelPlus F ∧
      orbitG0Proj U.G 𝔫 c₀ (QuotientGroup.mk γ) = ⟨rayClassMk (narrowRayModulus 𝔫) 𝔞, hd⟩ ∧
      (γ : GL (Fin 2) F) * ch.g_q = ch.g_q * b := by
  let ch' := ch.normalize
  let o := orbIdx ch.pkg q
  let c₀ := orbitBaseClass 𝔫 o
  have hd : rayClassMk (narrowRayModulus 𝔫) 𝔞 ∈ diamondStab 𝔫 :=
    rayClass_mem_diamondStab_of_cuspDiaAct_eq hfix
  -- 1. `cuspRepToGL P ch'.𝒜_P * scalarGL (primeToIdele 𝔫 𝔞)` defines the same adelic cusp as `cuspRepToGL P ch'.𝒜_P`.
  have hcusp_out : mkAdelicCusp 𝔫 (cuspRepToGL P ch'.𝒜_P) = mkAdelicCusp 𝔫 (Quotient.out q).1.out :=
    ch'.h𝒜_cusp.trans (mkAdelicCusp_out_eq (Quotient.out q)).symm
  have hcusp_fix : mkAdelicCusp 𝔫 ((Quotient.out q).1.out * scalarGL (primeToIdele 𝔫 𝔞)) =
      mkAdelicCusp 𝔫 (Quotient.out q).1.out :=
    (congrArg Subtype.val hfix).trans (mkAdelicCusp_out_eq (Quotient.out q)).symm
  have hcusp_mul : mkAdelicCusp 𝔫 (cuspRepToGL P ch'.𝒜_P * scalarGL (primeToIdele 𝔫 𝔞)) =
      mkAdelicCusp 𝔫 (cuspRepToGL P ch'.𝒜_P) := by
    obtain ⟨b₀, hb₀, u₀, hu₀, hgu₀⟩ := Quotient.exact hcusp_out
    have h1 : mkAdelicCusp 𝔫 (cuspRepToGL P ch'.𝒜_P * scalarGL (primeToIdele 𝔫 𝔞)) =
        mkAdelicCusp 𝔫 ((Quotient.out q).1.out * scalarGL (primeToIdele 𝔫 𝔞)) := by
      refine Quotient.sound (s := adelicCuspSetoid F 𝔫) ⟨b₀, hb₀, u₀, hu₀, ?_⟩
      calc (Quotient.out q).1.out * scalarGL (primeToIdele 𝔫 𝔞)
          = (diagEmb b₀ * cuspRepToGL P ch'.𝒜_P * u₀) * scalarGL (primeToIdele 𝔫 𝔞) := by rw [hgu₀]
        _ = diagEmb b₀ * (cuspRepToGL P ch'.𝒜_P * scalarGL (primeToIdele 𝔫 𝔞)) * u₀ := by
            rw [mul_assoc, mul_assoc, ← scalarGL_comm_gl (primeToIdele 𝔫 𝔞) u₀]; simp only [mul_assoc]
    exact h1.trans (hcusp_fix.trans hcusp_out.symm)
  obtain ⟨b₁, hb₁, u₁, hu₁, hgu₁⟩ := Quotient.exact hcusp_mul.symm
  -- `hgu₁ : cuspRepToGL P ch'.𝒜_P * scalarGL (primeToIdele 𝔫 𝔞) = diagEmb b₁ * cuspRepToGL P ch'.𝒜_P * u₁`
  -- 2. Relate `cuspRepToGL P ch'.𝒜_P` to `diagEmb ch'.g_q⁻¹ * componentRep P c₀`.
  obtain ⟨u_j, s_j, hu_j, hdec⟩ := orbitElem_adelic_decomp U.G 𝔫 c₀ 1 (compQ ch'.pkg q)
  have hgq_rel : diagEmb ch'.g_q⁻¹ * componentRep P c₀ =
      cuspRepToGL P ch'.𝒜_P * u_j * (scalarGL s_j)⁻¹ := by
    have hinv : ch'.g_q⁻¹ = ch'.𝒜_P.mat⁻¹ * orbitElem U.G 𝔫 c₀ 1 (compQ ch'.pkg q) := by
      rw [ch'.hg_q, mul_inv_rev, inv_inv]; rfl
    rw [hinv, map_mul, mul_assoc, hdec]
    change diagEmb ch'.𝒜_P.mat⁻¹ * (componentRep P (orbitClass 𝔫 ch'.c₀ (compQ ch'.pkg q)) * u_j * (scalarGL s_j)⁻¹) = _
    rw [← ch'.hc_q, ← ch'.h𝒜_cl]
    simp only [cuspRepToGL, mul_assoc]
  -- 3. Deduce `componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞) = diagEmb (g_q * b₁ * g_q⁻¹) * componentRep P c₀ * u'`.
  let u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := u_j⁻¹ * u₁ * u_j
  have hu' : u' ∈ K1 𝔫 := (K1 𝔫).mul_mem ((K1 𝔫).mul_mem ((K1 𝔫).inv_mem hu_j) hu₁) hu_j
  have hcomp_eq : componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞) =
      diagEmb (ch'.g_q * b₁ * ch'.g_q⁻¹) * componentRep P c₀ * u' := by
    have hstep1 : diagEmb ch'.g_q⁻¹ * componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞) =
        diagEmb b₁ * (diagEmb ch'.g_q⁻¹ * componentRep P c₀) * u' := by
      have h𝒜 : cuspRepToGL P ch'.𝒜_P =
          diagEmb ch'.g_q⁻¹ * componentRep P c₀ * scalarGL s_j * u_j⁻¹ := by
        rw [hgq_rel]; simp only [mul_assoc, inv_mul_cancel, mul_inv_cancel, mul_one]
      calc diagEmb ch'.g_q⁻¹ * componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞)
          = cuspRepToGL P ch'.𝒜_P * u_j * (scalarGL s_j)⁻¹ * scalarGL (primeToIdele 𝔫 𝔞) := by rw [hgq_rel]
        _ = (cuspRepToGL P ch'.𝒜_P * scalarGL (primeToIdele 𝔫 𝔞)) * u_j * (scalarGL s_j)⁻¹ := by
            simp only [mul_assoc]
            rw [← scalarGL_comm_gl (primeToIdele 𝔫 𝔞) (scalarGL s_j)⁻¹,
              ← mul_assoc u_j, ← scalarGL_comm_gl (primeToIdele 𝔫 𝔞) u_j, mul_assoc]
        _ = (diagEmb b₁ * cuspRepToGL P ch'.𝒜_P * u₁) * u_j * (scalarGL s_j)⁻¹ := by rw [hgu₁]
        _ = diagEmb b₁ * (diagEmb ch'.g_q⁻¹ * componentRep P c₀ * scalarGL s_j * u_j⁻¹) * u₁ * u_j * (scalarGL s_j)⁻¹ := by
            rw [h𝒜]
        _ = diagEmb b₁ * (diagEmb ch'.g_q⁻¹ * componentRep P c₀) *
              ((scalarGL s_j * (u_j⁻¹ * u₁ * u_j)) * (scalarGL s_j)⁻¹) := by simp only [mul_assoc]
        _ = diagEmb b₁ * (diagEmb ch'.g_q⁻¹ * componentRep P c₀) * u' := by
            rw [scalarGL_comm_gl s_j u', mul_assoc u', mul_inv_cancel, mul_one, mul_assoc]
    have hstep2 := congrArg (diagEmb ch'.g_q * ·) hstep1
    simp only [← mul_assoc] at hstep2
    rw [← map_mul diagEmb, mul_inv_cancel, map_one, one_mul] at hstep2
    rw [hstep2]; simp only [map_mul, mul_assoc]
  -- 4. Package `γ := g_q * b₁⁻¹ * g_q⁻¹ ∈ diamondOrbitSubgroup P 𝔫 c₀`.
  let γ_mat : GL (Fin 2) F := ch'.g_q * b₁⁻¹ * ch'.g_q⁻¹
  have hγ_pos : γ_mat ∈ GL2Plus F :=
    (GL2Plus F).mul_mem ((GL2Plus F).mul_mem ch'.hg_q_gl2 ((GL2Plus F).inv_mem hb₁.1))
      ((GL2Plus F).inv_mem ch'.hg_q_gl2)
  have hγ_inv : γ_mat⁻¹ = ch'.g_q * b₁ * ch'.g_q⁻¹ := by
    simp [γ_mat, mul_inv_rev, mul_assoc]
  let γ : diamondOrbitSubgroup P 𝔫 c₀ :=
    ⟨γ_mat, hγ_pos, 𝔞, u', hu', hγ_inv.symm ▸ hcomp_eq⟩
  refine ⟨hd, γ, b₁⁻¹, (BorelPlus F).inv_mem hb₁, Subtype.ext ?_, ?_⟩
  · change rayClassMk (narrowRayModulus 𝔫) (diamondOrbitIdeal P 𝔫 c₀ γ) = _
    rw [diamondOrbitIdeal_eq γ hu' (hγ_inv.symm ▸ hcomp_eq)]
  · change ch.g_q * b₁⁻¹ * ch.g_q⁻¹ * ch.g_q = ch.g_q * b₁⁻¹
    simp [mul_assoc]

/-- Any `γ ∈ diamondOrbitSubgroup` with `γ * ch.g_q = ch.g_q * b` (`b ∈ BorelPlus F`) fixes
`(chartOrbOfChoice U hg 𝔫 ch).section_`. -/
theorem chartOrbOfChoice_section_comp_act_eq_of_borel (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q)
    {γ : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q))}
    {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    (hγg : (γ : GL (Fin 2) F) * ch.g_q = ch.g_q * b) :
    let o := orbIdx ch.pkg q
    let h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) := QuotientGroup.mk γ
    (chartOrbOfChoice U hg 𝔫 ch).section_ ≫ (yOrbUnrAct U 𝔫 o h).asIso.hom =
      (chartOrbOfChoice U hg 𝔫 ch).section_ := by
  let ch' := ch.normalize
  let o := orbIdx ch.pkg q
  let c₀ := orbitBaseClass 𝔫 o
  let Y := yOrbUnr U 𝔫 o
  let D := chartOrbOfChoice U hg 𝔫 ch
  have hspec := chartOrbOfChoice_spec U hg 𝔫 ch
  let h : OrbitG0 U.G 𝔫 c₀ := QuotientGroup.mk γ
  let σ : Y ⟶ Y := (yOrbUnrAct U 𝔫 o h).asIso.hom
  obtain ⟨φO, hφO_inj, hφO⟩ := exists_oUnr_complex_embedding U
  let s := (b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1
  let t := (b : Matrix (Fin 2) (Fin 2) F) 0 1 / (b : Matrix (Fin 2) (Fin 2) F) 1 1
  obtain ⟨hs, -⟩ := borelMat_of_mem_borelPlus hb
  -- Construct `M_sup` containing `D.M_hi` and `s • D.M_hi`.
  let I_sup : FractionalIdeal (𝓞 F)⁰ F :=
    (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) ⊔
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ s * (D.M_hi : FractionalIdeal (𝓞 F)⁰ F))
  have hI_ne : I_sup ≠ 0 := fun h0 ↦ D.M_hi.ne_zero (le_antisymm (h0 ▸ le_sup_left) bot_le)
  let M_sup : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 I_sup hI_ne
  have hle_D : (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M_sup := le_sup_left
  have hle_big : (ch'.cp_q.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ M_sup := hspec.hM.trans hle_D
  have hMs_D : ∀ ν ∈ (D.M_hi : FractionalIdeal (𝓞 F)⁰ F), s * ν ∈ (M_sup : FractionalIdeal (𝓞 F)⁰ F) :=
    fun ν hν ↦ Submodule.mem_sup_right (FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ s) hν)
  have hMs_big : ∀ ν ∈ (ch'.cp_q.M_big : FractionalIdeal (𝓞 F)⁰ F), s * ν ∈ (M_sup : FractionalIdeal (𝓞 F)⁰ F) :=
    fun ν hν ↦ hMs_D ν (hspec.hM hν)
  -- Pick a common affine open `V ∋ σ D.c, D.c`.
  obtain ⟨V, hV_aff, h₁, h₂⟩ := exists_isAffineOpen_mem_two_yOrbUnr U 𝔫 o (σ D.c) D.c
  refine section_comp_eq_of_stalk_eval_eq D σ hV_aff h₁ h₂ fun a ↦ hφO_inj ?_
  -- Helper: relate `chartToFQS D D.M_hi le_rfl (D.ψ (germ U₀ D.c hU₀ x))` to `yOrbUnrQExpO`.
  have hgerm_qexp (U₀ : Y.Opens) (hU₀ : D.c ∈ U₀) (x : Γ(Y, U₀)) :
      letI : Nonempty U₀ := ⟨⟨D.c, hU₀⟩⟩
      let f := chartToFQS D D.M_hi le_rfl (D.ψ (Y.presheaf.germ U₀ D.c hU₀ x))
      algebraMap (FormalQSeries F D.M_hi U.S.OUnr) (FractionRing (FormalQSeries F D.M_hi U.S.OUnr)) f =
        formalQSeriesFracOfLe hspec.hM U.S.OUnr
          (yOrbUnrQExpO U 𝔫 o ch'.td_q ((Y.germToFunctionField U₀).hom x)) := by
    let _ : Nonempty U₀ := ⟨⟨D.c, hU₀⟩⟩
    dsimp only
    rw [← chartFracMap_algebraMap (chartToFQS D D.M_hi le_rfl) (chartToFQS_injective D D.M_hi le_rfl),
      ← chartFuncFieldQExp_stalk D, TopCat.Presheaf.germ_stalkSpecializes_apply, hspec.hFF]
  -- Apply to `x₁ := σ.app V a` on `σ ⁻¹ᵁ V` and `x₂ := a` on `V`.
  let f₁ : FormalQSeries F D.M_hi U.S.OUnr :=
    chartToFQS D D.M_hi le_rfl (D.ψ (Y.presheaf.germ (σ ⁻¹ᵁ V) D.c h₁ (σ.app V a)))
  let f₂ : FormalQSeries F D.M_hi U.S.OUnr :=
    chartToFQS D D.M_hi le_rfl (D.ψ (Y.presheaf.germ V D.c h₂ a))
  let _ : Nonempty V := ⟨⟨D.c, h₂⟩⟩
  let _ : Nonempty (σ ⁻¹ᵁ V : Y.Opens) := ⟨⟨D.c, h₁⟩⟩
  have hq₁ := hgerm_qexp (σ ⁻¹ᵁ V) h₁ (σ.app V a)
  have hq₂ := hgerm_qexp V h₂ a
  have hgerm_σ : ((Y.germToFunctionField (σ ⁻¹ᵁ V)).hom (σ.app V a)) =
      (dominantFunctionFieldMap σ).hom ((Y.germToFunctionField V).hom a) :=
    (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap σ V) a).symm
  -- Lift equality into `FractionRing (FormalQSeries F M_sup ℂ)`.
  have hcomm_le : ∀ z : FractionRing (FormalQSeries F ch'.cp_q.M_big U.S.OUnr),
      formalQSeriesFracOfLe hle_D ℂ
        (mapFracFormalQSeriesRing D.M_hi hφO_inj (formalQSeriesFracOfLe hspec.hM U.S.OUnr z)) =
      formalQSeriesFracOfLe hle_big ℂ (mapFracFormalQSeriesRing ch'.cp_q.M_big hφO_inj z) := by
    classical
    refine RingHom.congr_fun (IsFractionRing.ringHom_ext
      (A := FormalQSeries F ch'.cp_q.M_big U.S.OUnr)
      (K := FractionRing (FormalQSeries F ch'.cp_q.M_big U.S.OUnr))
      (f1 := (formalQSeriesFracOfLe hle_D ℂ).comp
        ((mapFracFormalQSeriesRing D.M_hi hφO_inj).comp (formalQSeriesFracOfLe hspec.hM U.S.OUnr)))
      (f2 := (formalQSeriesFracOfLe hle_big ℂ).comp (mapFracFormalQSeriesRing ch'.cp_q.M_big hφO_inj))
      fun q ↦ ?_)
    change formalQSeriesFracOfLe hle_D ℂ (mapFracFormalQSeriesRing D.M_hi hφO_inj
        (formalQSeriesFracOfLe hspec.hM U.S.OUnr (algebraMap _ _ q))) =
      formalQSeriesFracOfLe hle_big ℂ (mapFracFormalQSeriesRing ch'.cp_q.M_big hφO_inj (algebraMap _ _ q))
    rw [formalQSeriesFracOfLe_algebraMap, mapFracFormalQSeriesRing_algebraMap,
      formalQSeriesFracOfLe_algebraMap, mapFracFormalQSeriesRing_algebraMap, formalQSeriesFracOfLe_algebraMap]
    congr 1; ext ν
    change (if h1 : ν.1 ∈ (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) then
        φO (if h2 : ν.1 ∈ (ch'.cp_q.M_big : FractionalIdeal (𝓞 F)⁰ F) then q.coeff ⟨ν.1, h2, ν.2.2⟩ else 0)
        else 0) =
      if h2 : ν.1 ∈ (ch'.cp_q.M_big : FractionalIdeal (𝓞 F)⁰ F) then φO (q.coeff ⟨ν.1, h2, ν.2.2⟩) else 0
    by_cases h2 : ν.1 ∈ (ch'.cp_q.M_big : FractionalIdeal (𝓞 F)⁰ F)
    · have h1 : ν.1 ∈ (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) := hspec.hM h2
      simp [h1, h2]
    · simp [h2]
  have hcomm_borel : ∀ z : FractionRing (FormalQSeries F ch'.cp_q.M_big U.S.OUnr),
      borelQSeriesFracHom hs t hMs_D
        (mapFracFormalQSeriesRing D.M_hi hφO_inj (formalQSeriesFracOfLe hspec.hM U.S.OUnr z)) =
      borelQSeriesFracHom hs t hMs_big (mapFracFormalQSeriesRing ch'.cp_q.M_big hφO_inj z) := by
    classical
    refine RingHom.congr_fun (IsFractionRing.ringHom_ext
      (A := FormalQSeries F ch'.cp_q.M_big U.S.OUnr)
      (K := FractionRing (FormalQSeries F ch'.cp_q.M_big U.S.OUnr))
      (f1 := (borelQSeriesFracHom hs t hMs_D).comp
        ((mapFracFormalQSeriesRing D.M_hi hφO_inj).comp (formalQSeriesFracOfLe hspec.hM U.S.OUnr)))
      (f2 := (borelQSeriesFracHom hs t hMs_big).comp (mapFracFormalQSeriesRing ch'.cp_q.M_big hφO_inj))
      fun q ↦ ?_)
    change borelQSeriesFracHom hs t hMs_D (mapFracFormalQSeriesRing D.M_hi hφO_inj
        (formalQSeriesFracOfLe hspec.hM U.S.OUnr (algebraMap _ _ q))) =
      borelQSeriesFracHom hs t hMs_big (mapFracFormalQSeriesRing ch'.cp_q.M_big hφO_inj (algebraMap _ _ q))
    rw [formalQSeriesFracOfLe_algebraMap, mapFracFormalQSeriesRing_algebraMap,
      borelQSeriesFracHom_algebraMap, mapFracFormalQSeriesRing_algebraMap, borelQSeriesFracHom_algebraMap]
    congr 1; ext ν
    change (if h1 : s⁻¹ * ν.1 ∈ (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) then
        φO (if h2 : s⁻¹ * ν.1 ∈ (ch'.cp_q.M_big : FractionalIdeal (𝓞 F)⁰ F) then
          q.coeff (posSupportInv hs ν h2) else 0) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w ((s⁻¹ * ν.1) * t) : ℂ))
        else 0) =
      if h2 : s⁻¹ * ν.1 ∈ (ch'.cp_q.M_big : FractionalIdeal (𝓞 F)⁰ F) then
        φO (q.coeff (posSupportInv hs ν h2)) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w ((s⁻¹ * ν.1) * t) : ℂ))
      else 0
    by_cases h2 : s⁻¹ * ν.1 ∈ (ch'.cp_q.M_big : FractionalIdeal (𝓞 F)⁰ F)
    · have h1 : s⁻¹ * ν.1 ∈ (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) := hspec.hM h2
      simp [h1, h2]
    · simp [h2]
  have hfrac_eq : algebraMap (FormalQSeries F M_sup ℂ) (FractionRing (FormalQSeries F M_sup ℂ))
        (formalQSeriesOfLe hle_D ℂ (TateCuspData.mapFormalQSeries φO f₁)) =
      algebraMap (FormalQSeries F M_sup ℂ) (FractionRing (FormalQSeries F M_sup ℂ))
        (borelQSeriesHom hs t hMs_D (TateCuspData.mapFormalQSeries φO f₂)) := by
    have hL1 : algebraMap (FormalQSeries F M_sup ℂ) (FractionRing (FormalQSeries F M_sup ℂ))
          (formalQSeriesOfLe hle_D ℂ (TateCuspData.mapFormalQSeries φO f₁)) =
        formalQSeriesFracOfLe hle_D ℂ (mapFracFormalQSeriesRing D.M_hi hφO_inj
          (algebraMap (FormalQSeries F D.M_hi U.S.OUnr) _ f₁)) := by
      rw [mapFracFormalQSeriesRing_algebraMap, formalQSeriesFracOfLe_algebraMap]
    have hR1 : algebraMap (FormalQSeries F M_sup ℂ) (FractionRing (FormalQSeries F M_sup ℂ))
          (borelQSeriesHom hs t hMs_D (TateCuspData.mapFormalQSeries φO f₂)) =
        borelQSeriesFracHom hs t hMs_D (mapFracFormalQSeriesRing D.M_hi hφO_inj
          (algebraMap (FormalQSeries F D.M_hi U.S.OUnr) _ f₂)) := by
      rw [mapFracFormalQSeriesRing_algebraMap, borelQSeriesFracHom_algebraMap]
    rw [hL1, hR1, hq₁, hq₂, hgerm_σ, hcomm_le, hcomm_borel]
    have hγg' : (γ : GL (Fin 2) F) * ch'.g_q = ch'.g_q * b := hγg
    exact yOrbUnrQExpO_comp_yOrbUnrAct_borel U 𝔫 o ch'.hg_q_gl2 ch'.td_q hb hγg' hφO_inj hφO
      hle_big hs hMs_big ((Y.germToFunctionField V).hom a)
  have hser_eq : formalQSeriesOfLe hle_D ℂ (TateCuspData.mapFormalQSeries φO f₁) =
      borelQSeriesHom hs t hMs_D (TateCuspData.mapFormalQSeries φO f₂) :=
    IsFractionRing.injective (FormalQSeries F M_sup ℂ) _ hfrac_eq
  -- Read off the constant coefficient `ν = 0`.
  have h0 := congrArg (fun q : FormalQSeries F M_sup ℂ ↦ q.coeff (PosSupport.zero M_sup)) hser_eq
  have h0D : (0 : F) ∈ (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) := (D.M_hi : FractionalIdeal (𝓞 F)⁰ F).zero_mem
  have hm0 : (PosSupport.zero M_sup).1 ∈ (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) := h0D
  have hm0' : s⁻¹ * (PosSupport.zero M_sup).1 ∈ (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) := by
    change s⁻¹ * 0 ∈ _; rw [mul_zero]; exact h0D
  have hL : (formalQSeriesOfLe hle_D ℂ (TateCuspData.mapFormalQSeries φO f₁)).coeff (PosSupport.zero M_sup) =
      φO (D.evalStalkHom (Y.presheaf.germ (σ ⁻¹ᵁ V) D.c h₁ (σ.app V a))) := by
    classical
    change (if h : (PosSupport.zero M_sup).1 ∈ (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) then
      φO (f₁.coeff ⟨(PosSupport.zero M_sup).1, h, (PosSupport.zero M_sup).2.2⟩) else 0) = _
    simp only [hm0, ↓reduceDIte]; congr 1
    change (if h : (0 : F) ∈ (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) then
      (D.ψ (Y.presheaf.germ (σ ⁻¹ᵁ V) D.c h₁ (σ.app V a))).1.1.coeff ⟨0, h, Or.inl rfl⟩ else 0) = _
    simp [h0D, FormalCuspChartData.evalStalkHom, FormalRingQ0Lat.constCoeffHom,
      FormalQSeries.constCoeffHom, PosSupport.zero]
  have hR : (borelQSeriesHom hs t hMs_D (TateCuspData.mapFormalQSeries φO f₂)).coeff (PosSupport.zero M_sup) =
      φO (D.evalStalkHom (Y.presheaf.germ V D.c h₂ a)) := by
    classical
    change (if h : s⁻¹ * (PosSupport.zero M_sup).1 ∈ (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) then
      φO (f₂.coeff (posSupportInv hs (PosSupport.zero M_sup) h)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ w : InfinitePlace F, (realEmb w ((s⁻¹ * (PosSupport.zero M_sup).1) * t) : ℂ)) else 0) = _
    simp only [hm0', ↓reduceDIte]
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I *
        ∑ w : InfinitePlace F, (realEmb w ((s⁻¹ * (PosSupport.zero M_sup).1) * t) : ℂ)) = 1 := by
      simp [PosSupport.zero]
    rw [hexp1, mul_one]; congr 1
    have hinv0 : posSupportInv hs (PosSupport.zero M_sup) hm0' = PosSupport.zero D.M_hi :=
      Subtype.ext (by change s⁻¹ * 0 = 0; ring)
    rw [hinv0]
    change (if h : (0 : F) ∈ (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) then
      (D.ψ (Y.presheaf.germ V D.c h₂ a)).1.1.coeff ⟨0, h, Or.inl rfl⟩ else 0) = _
    simp [h0D, FormalCuspChartData.evalStalkHom, FormalRingQ0Lat.constCoeffHom,
      FormalQSeries.constCoeffHom, PosSupport.zero]
  exact hL.symm.trans (h0.trans hR)

/-- The `←` direction of `hstab_orb_raw` (corrected sign WITHOUT `⁻¹`) for any `GeneralCuspLiftChoice`. -/
theorem chartOrbOfChoice_hstab_orb_mpr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (hfix : cuspDiaAct p 𝔞 (Quotient.out q) = Quotient.out q) :
    ∃ (hd : rayClassMk (narrowRayModulus 𝔫) 𝔞 ∈ diamondStab 𝔫)
      (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q))),
      orbitG0Proj U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q)) h =
        ⟨rayClassMk (narrowRayModulus 𝔫) 𝔞, hd⟩ ∧
      (chartOrbOfChoice U hg 𝔫 ch).section_ ≫
          (yOrbUnrAct U 𝔫 (orbIdx ch.pkg q) h).asIso.hom =
        (chartOrbOfChoice U hg 𝔫 ch).section_ := by
  obtain ⟨hd, γ, b, hb, hproj, hγg⟩ := exists_orbitG0_borel_of_cuspDiaAct_eq U 𝔫 ch 𝔞 hfix
  exact ⟨hd, QuotientGroup.mk γ, hproj,
    chartOrbOfChoice_section_comp_act_eq_of_borel U hg 𝔫 ch hb hγg⟩

/-- The `←` direction of `hstab_orb_raw` for the default `chartOrb`. -/
theorem chartOrb_hstab_orb_mpr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    (q : Quotient (cuspDiaSetoid p 𝔫)) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (hfix : cuspDiaAct p 𝔞 (Quotient.out q) = Quotient.out q) :
    let ch := mkGeneralCuspLiftChoice U 𝔫 hpr q
    ∃ (hd : rayClassMk (narrowRayModulus 𝔫) 𝔞 ∈ diamondStab 𝔫)
      (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q))),
      orbitG0Proj U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q)) h =
        ⟨rayClassMk (narrowRayModulus 𝔫) 𝔞, hd⟩ ∧
      (chartOrb U hg 𝔫 hpr q).section_ ≫
          (yOrbUnrAct U 𝔫 (orbIdx ch.pkg q) h).asIso.hom =
        (chartOrb U hg 𝔫 hpr q).section_ :=
  chartOrbOfChoice_hstab_orb_mpr U hg 𝔫 (mkGeneralCuspLiftChoice U 𝔫 hpr q) 𝔞 hfix

end StabBorelAct

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
