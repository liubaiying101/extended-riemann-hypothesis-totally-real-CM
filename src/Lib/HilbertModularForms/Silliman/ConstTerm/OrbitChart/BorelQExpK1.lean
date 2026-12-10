module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.BorelQExpAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExp
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartPointFFQ
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Instances
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination

/-!
# Borel Equivariance of `OrbitK1QExpData.qExp` (`BorelQExpK1`)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits
  NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section BorelQExpK1

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Borel equivariance of `td.qd.qExp` on `K(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫))`. -/
lemma orbitK1QExp_borel_equiv (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F)
    {cp : OrbitCuspParams M 𝔫 c₀ g} (qd : OrbitK1QExpData M 𝔫 c₀ cp)
    {γ : diamondOrbitSubgroup P 𝔫 c₀} {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    (hγg : (γ : GL (Fin 2) F) * g = g * b)
    {M_sup : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hle : (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ M_sup)
    (hs : NumberField.IsTotallyPositive ((b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1))
    (hMs : ∀ ν ∈ (cp.M_big : FractionalIdeal (𝓞 F)⁰ F),
      ((b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1) * ν ∈
        (M_sup : FractionalIdeal (𝓞 F)⁰ F)) :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M_sup ℂ) := isDomain_formalQSeries
    let h : OrbitG0 M 𝔫 c₀ := QuotientGroup.mk γ
    let ιℂ := bigCycToComplex M 𝔫 cp.D cp.hD_div
    let t := (b : Matrix (Fin 2) (Fin 2) F) 0 1 / (b : Matrix (Fin 2) (Fin 2) F) 1 1
    ∀ a : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField,
      formalQSeriesFracOfLe hle ℂ (mapFracFormalQSeries cp.M_big ιℂ.injective
        (qd.qExp (orbitK1G0Aut M 𝔫 c₀ h a))) =
      borelQSeriesFracHom hs t hMs (mapFracFormalQSeries cp.M_big ιℂ.injective (qd.qExp a)) := by
  let _ : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let _ : IsDomain M.OGlob := M.isDomain_OGlob
  let U' := orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let _ : AlgebraicGeometry.IsIntegral U' := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let h : OrbitG0 M 𝔫 c₀ := QuotientGroup.mk γ
  let act : U' ⟶ U' := (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h).asIso.hom
  let ιℂ := bigCycToComplex M 𝔫 cp.D cp.hD_div
  let s := (b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1
  let t := (b : Matrix (Fin 2) (Fin 2) F) 0 1 / (b : Matrix (Fin 2) (Fin 2) F) 1 1
  obtain ⟨hs', hb_smul⟩ := borelMat_of_mem_borelPlus hb
  have hW_ne : Nonempty qd.ch.W_K1 :=
    ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point qd.ch.τ₀).left (closedPoint ℂ),
      qd.ch.hW_K1_pt trivial⟩⟩
  let _ : Algebra Γ(U', qd.ch.W_K1) U'.functionField := (U'.germToFunctionField qd.ch.W_K1).hom.toAlgebra
  have _ : IsFractionRing Γ(U', qd.ch.W_K1) U'.functionField :=
    functionField_isFractionRing_of_isAffineOpen U' qd.ch.W_K1 qd.ch.hW_K1_aff
  let φL : U'.functionField →+* FractionRing (FormalQSeries F M_sup ℂ) :=
    (formalQSeriesFracOfLe hle ℂ).comp ((mapFracFormalQSeries cp.M_big ιℂ.injective).comp
      (qd.qExp.comp (orbitK1G0Aut M 𝔫 c₀ h).toRingHom))
  let φR : U'.functionField →+* FractionRing (FormalQSeries F M_sup ℂ) :=
    (borelQSeriesFracHom hs t hMs).comp ((mapFracFormalQSeries cp.M_big ιℂ.injective).comp qd.qExp)
  change ∀ a, φL a = φR a
  refine RingHom.congr_fun
    (IsFractionRing.ringHom_ext (A := Γ(U', qd.ch.W_K1)) (K := U'.functionField) (f1 := φL) (f2 := φR)
      fun sec ↦ ?_)
  change formalQSeriesFracOfLe hle ℂ (mapFracFormalQSeries cp.M_big ιℂ.injective
      (qd.qExp (orbitK1G0Aut M 𝔫 c₀ h ((U'.germToFunctionField qd.ch.W_K1).hom sec)))) =
    borelQSeriesFracHom hs t hMs (mapFracFormalQSeries cp.M_big ιℂ.injective
      (qd.qExp ((U'.germToFunctionField qd.ch.W_K1).hom sec)))
  obtain ⟨b₁, b₂, hb₂, hrat⟩ := IsFractionRing.div_surjective (A := Γ(U', qd.ch.W_K1))
    (orbitK1G0Aut M 𝔫 c₀ h ((U'.germToFunctionField qd.ch.W_K1).hom sec))
  have hb₂_ne : b₂ ≠ 0 := nonZeroDivisors.ne_zero hb₂
  let W' : U'.Opens := qd.ch.W_K1 ⊓ act ⁻¹ᵁ qd.ch.W_K1
  have hW'_ne : (W' : Set U').Nonempty := by
    have h1 : (qd.ch.W_K1 : Set U').Nonempty :=
      ⟨_, qd.ch.hW_K1_pt (x := closedPoint ℂ) trivial⟩
    have h2 : (act ⁻¹ᵁ qd.ch.W_K1 : Set U').Nonempty := by
      let act_inv := (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h).asIso.inv
      refine ⟨act_inv (((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point qd.ch.τ₀).left (closedPoint ℂ)), ?_⟩
      change act (act_inv _) ∈ qd.ch.W_K1
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
      exact qd.ch.hW_K1_pt (x := closedPoint ℂ) trivial
    exact (PreirreducibleSpace.isPreirreducible_univ (X := U')
      qd.ch.W_K1 (act ⁻¹ᵁ qd.ch.W_K1) qd.ch.W_K1.isOpen (act ⁻¹ᵁ qd.ch.W_K1).isOpen
      (by rwa [Set.univ_inter]) (by rwa [Set.univ_inter])).mono Set.inter_subset_right
  have _ : Nonempty W' := ⟨⟨hW'_ne.some, hW'_ne.some_mem⟩⟩
  -- Pick `τ₁` with `point τ₁ ∈ W'`, and set `τ₀ = g⁻¹ • τ₁`.
  have hdense := (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).isSeparatingFamily.2.closure_range
  obtain ⟨_, hτ₁_W', τ₁, rfl⟩ := (mem_closure_iff.mp (hdense ▸ Set.mem_univ hW'_ne.some))
    W' W'.isOpen hW'_ne.some_mem
  let τ₀ : HilbertHalfSpace F := g⁻¹ • τ₁
  have hgτ₀ : g • τ₀ = τ₁ := by rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
  have hpt_act (τ : HilbertHalfSpace F) :
      ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left ≫ act =
        ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • (b • τ))).left := by
    change ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ) ≫
      orbitK1ActOver M 𝔫 c₀ (muLine P 𝔫) h).left = _
    rw [orbitK1ActOver_point,
      orbitK1Closure_point_eq_of_mk_eq M 𝔫 c₀ (mk_orbitG0Rep M 𝔫 c₀ h),
      ← gl2_mul_smul, hγg, gl2_mul_smul]
  have hsec_eq : act.appLE qd.ch.W_K1 W' inf_le_right sec *
      U'.presheaf.map (homOfLE inf_le_left).op b₂ =
      U'.presheaf.map (homOfLE inf_le_left).op b₁ := by
    apply U'.germToFunctionField_injective W'
    rw [map_mul]
    have hres (x : Γ(U', qd.ch.W_K1)) :
        U'.germToFunctionField W' (U'.presheaf.map (homOfLE inf_le_left).op x) =
          U'.germToFunctionField qd.ch.W_K1 x :=
      ConcreteCategory.congr_hom (U'.presheaf.germ_res (homOfLE inf_le_left) (genericPoint U')
        (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W')) x
    have hact_g : U'.germToFunctionField W' (act.appLE qd.ch.W_K1 W' inf_le_right sec) =
        orbitK1G0Aut M 𝔫 c₀ h (U'.germToFunctionField qd.ch.W_K1 sec) :=
      (ConcreteCategory.congr_hom (U'.presheaf.germ_res (homOfLE inf_le_right) (genericPoint U')
        (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W')) (act.app qd.ch.W_K1 sec)).trans
        (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap act qd.ch.W_K1).symm sec)
    rw [hres, hres, hact_g, ← hrat]
    exact div_mul_cancel₀ _ ((map_ne_zero_iff _ (U'.germToFunctionField_injective qd.ch.W_K1)).mpr hb₂_ne)
  obtain ⟨N, D, hD0, -, -, hq_sec, fN, fD, hfN_c, hfD_c, hev_sec⟩ := qd.hqExp_eval_W sec
  obtain ⟨N₁, D₁, hD1_0, -, -, hq_1, fN₁, fD₁, hfN1_c, hfD1_c, hev_1⟩ := qd.hqExp_eval_W b₁
  obtain ⟨N₂, D₂, hD2_0, -, -, hq_2, fN₂, fD₂, hfN2_c, hfD2_c, hev_2⟩ := qd.hqExp_eval_W b₂
  let NC := TateCuspData.mapFormalQSeries ιℂ N
  let DC := TateCuspData.mapFormalQSeries ιℂ D
  let N₁C := TateCuspData.mapFormalQSeries ιℂ N₁
  let D₁C := TateCuspData.mapFormalQSeries ιℂ D₁
  let N₂C := TateCuspData.mapFormalQSeries ιℂ N₂
  let D₂C := TateCuspData.mapFormalQSeries ιℂ D₂
  let diffS : FormalQSeries F M_sup ℂ :=
    borelQSeriesHom hs t hMs NC * formalQSeriesOfLe hle ℂ N₂C * formalQSeriesOfLe hle ℂ D₁C -
    borelQSeriesHom hs t hMs DC * formalQSeriesOfLe hle ℂ D₂C * formalQSeriesOfLe hle ℂ N₁C
  have hN_b : IsConvergentQSeries (borelQSeriesHom hs t hMs NC) (fun τ ↦ fN (b • τ)) := by
    have h1 := isConvergentQSeries_borelQSeriesHom hs t hMs hfN_c
    convert h1 using 1; ext τ; rw [hb_smul τ]
  have hD_b : IsConvergentQSeries (borelQSeriesHom hs t hMs DC) (fun τ ↦ fD (b • τ)) := by
    have h1 := isConvergentQSeries_borelQSeriesHom hs t hMs hfD_c
    convert h1 using 1; ext τ; rw [hb_smul τ]
  have hdiff_c : IsConvergentQSeries diffS
      (fun τ ↦ fN (b • τ) * fN₂ τ * fD₁ τ - fD (b • τ) * fD₂ τ * fN₁ τ) :=
    (hasSum_formalQSeries_mul (hasSum_formalQSeries_mul hN_b
      (isConvergentQSeries_formalQSeriesOfLe hle hfN2_c))
      (isConvergentQSeries_formalQSeriesOfLe hle hfD1_c)).sub
    (hasSum_formalQSeries_mul (hasSum_formalQSeries_mul hD_b
      (isConvergentQSeries_formalQSeriesOfLe hle hfD2_c))
      (isConvergentQSeries_formalQSeriesOfLe hle hfN1_c))
  have hlands1 : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ₀)).left qd.ch.W_K1 := by
    intro x _
    have hx : x = closedPoint ℂ := @Subsingleton.elim (PrimeSpectrum ℂ) inferInstance x (closedPoint ℂ)
    rw [hx, hgτ₀]; exact hτ₁_W'.1
  have hlands2 : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point ((g * b) • τ₀)).left qd.ch.W_K1 := by
    intro x _
    have hx : x = closedPoint ℂ := @Subsingleton.elim (PrimeSpectrum ℂ) inferInstance x (closedPoint ℂ)
    rw [gl2_mul_smul, ← hpt_act τ₀]
    change (((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ₀)).left ≫ act) x ∈ qd.ch.W_K1
    rw [Scheme.Hom.comp_apply, hx, hgτ₀]; exact hτ₁_W'.2
  have hnhd1 := landsIn_orbitK1_g_nhd qd.ch hg τ₀ hlands1
  have hnhd2 := landsIn_orbitK1_g_nhd qd.ch ((GL2Plus F).mul_mem hg hb.1) τ₀ hlands2
  have hdiff_zero : diffS = 0 :=
    formalQSeries_eq_zero_of_isConvergentQSeries_nhd (RingHom.id ℂ).injective
      (by simpa [TateCuspData.mapFormalQSeries] using hdiff_c) (by
        filter_upwards [hnhd1, hnhd2] with z h1 h2
        set τ := fun w ↦ UpperHalfPlane.ofComplex (z w)
        have h2' : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • (b • τ))).left qd.ch.W_K1 := by
          rwa [← gl2_mul_smul]
        have hW'_l : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left W' := fun x _ ↦
          ⟨h1 trivial, by
            change act (((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left x) ∈ qd.ch.W_K1
            rw [← Scheme.Hom.comp_apply, hpt_act τ]; exact h2' trivial⟩
        have hres_ev (x : Γ(U', qd.ch.W_K1)) :
            ofSection (U'.presheaf.map (homOfLE (show W' ≤ qd.ch.W_K1 from inf_le_left)).op x) (.of ℂ)
              ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left =
            ofSection x (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left :=
          (show Scheme.Hom.appLE (𝟙 U') qd.ch.W_K1 W' (show W' ≤ (𝟙 U') ⁻¹ᵁ qd.ch.W_K1 from inf_le_left) x =
              U'.presheaf.map (homOfLE (show W' ≤ qd.ch.W_K1 from inf_le_left)).op x from
            by rw [Scheme.Hom.appLE]; exact ConcreteCategory.congr_hom (Category.id_comp _) x) ▸
            ofSection_appLE (𝟙 U') (show W' ≤ (𝟙 U') ⁻¹ᵁ qd.ch.W_K1 from inf_le_left) x hW'_l
        have hmul_ev := congrArg (evalAtComplexPoint ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left hW'_l) hsec_eq
        rw [map_mul] at hmul_ev
        change ofSection (act.appLE qd.ch.W_K1 W' inf_le_right sec) (.of ℂ) _ *
            ofSection (U'.presheaf.map (homOfLE (show W' ≤ qd.ch.W_K1 from inf_le_left)).op b₂) (.of ℂ) _ =
          ofSection (U'.presheaf.map (homOfLE (show W' ≤ qd.ch.W_K1 from inf_le_left)).op b₁) (.of ℂ) _ at hmul_ev
        rw [ofSection_appLE act inf_le_right sec hW'_l, hpt_act τ, hres_ev, hres_ev] at hmul_ev
        rw [(hev_sec (b • τ) h2').2, (hev_2 τ h1).2, (hev_1 τ h1).2]
        linear_combination (fD (b • τ) * fD₂ τ * fD₁ τ) * hmul_ev)
  -- Convert `diffS = 0` to fraction-field equality.
  change formalQSeriesFracOfLe hle ℂ (mapFracFormalQSeries cp.M_big ιℂ.injective
      (qd.qExp (orbitK1G0Aut M 𝔫 c₀ h ((U'.germToFunctionField qd.ch.W_K1).hom sec)))) =
    borelQSeriesFracHom hs t hMs (mapFracFormalQSeries cp.M_big ιℂ.injective
      (qd.qExp ((U'.germToFunctionField qd.ch.W_K1).hom sec)))
  have hq_1' : qd.qExp (algebraMap Γ(U', qd.ch.W_K1) U'.functionField b₁) =
      algebraMap (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) _ N₁ /
        algebraMap (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) _ D₁ := hq_1
  have hq_2' : qd.qExp (algebraMap Γ(U', qd.ch.W_K1) U'.functionField b₂) =
      algebraMap (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) _ N₂ /
        algebraMap (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) _ D₂ := hq_2
  rw [← hrat, map_div₀, map_div₀, map_div₀, hq_sec, hq_1', hq_2', map_div₀, map_div₀, map_div₀,
    map_div₀, map_div₀, map_div₀]
  simp only [mapFracFormalQSeries_algebraMap, formalQSeriesFracOfLe_algebraMap,
    borelQSeriesFracHom_algebraMap]
  have hinj_C : Function.Injective (TateCuspData.mapFormalQSeries (M := cp.M_big) ιℂ) := fun x y hxy ↦
    FormalQSeries.ext (funext fun ν ↦ ιℂ.injective (congrArg (fun q ↦ q.coeff ν) hxy))
  have hD_ne : algebraMap (FormalQSeries F M_sup ℂ) (FractionRing (FormalQSeries F M_sup ℂ))
      (borelQSeriesHom hs t hMs DC) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (FormalQSeries F M_sup ℂ)
      (FractionRing (FormalQSeries F M_sup ℂ)))).mpr fun h0 ↦ hD0 <|
      hinj_C (borelQSeriesHom_injective hs t hMs (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm)
  have hD1_ne : algebraMap (FormalQSeries F M_sup ℂ) (FractionRing (FormalQSeries F M_sup ℂ))
      (formalQSeriesOfLe hle ℂ D₁C) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (FormalQSeries F M_sup ℂ)
      (FractionRing (FormalQSeries F M_sup ℂ)))).mpr fun h0 ↦ hD1_0 <|
      hinj_C (formalQSeriesOfLe_injective' hle ℂ (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm)
  have hN2_ne : algebraMap (FormalQSeries F M_sup ℂ) (FractionRing (FormalQSeries F M_sup ℂ))
      (formalQSeriesOfLe hle ℂ N₂C) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (FormalQSeries F M_sup ℂ)
      (FractionRing (FormalQSeries F M_sup ℂ)))).mpr fun h0 ↦ hb₂_ne <| by
      have hN20 : N₂ = 0 := hinj_C (formalQSeriesOfLe_injective' hle ℂ (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm)
      have hq0 : qd.qExp ((U'.germToFunctionField qd.ch.W_K1).hom b₂) = 0 := by rw [hq_2, hN20, map_zero, zero_div]
      exact U'.germToFunctionField_injective qd.ch.W_K1 (qd.qExp.injective (hq0.trans (map_zero _).symm) |>.trans (map_zero _).symm)
  have hmul0 := congrArg (algebraMap (FormalQSeries F M_sup ℂ) (FractionRing (FormalQSeries F M_sup ℂ)))
    (sub_eq_zero.mp hdiff_zero)
  simp only [map_mul] at hmul0
  rw [div_div_div_eq, div_eq_div_iff (mul_ne_zero hD1_ne hN2_ne) hD_ne]
  linear_combination -hmul0

end BorelQExpK1

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
