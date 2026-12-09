module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.TwistedQExpRange
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.CanonCuspChartComp
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ChartQExpInj
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexChartRing
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexChartRingHom
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioGen
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioModFrac
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# General-`g_q` Cusp-Chart Compatibility & Subfield Membership (`GenChartCompat`)

Defines `GenOrbitChartCompat` relating any `FormalCuspChartData` `D` on `yOrbUnr U 𝔫 o` to a general
`p`-unramified cusp `g_q ∈ GL2Plus F`, `cp : OrbitCuspParams`, and `td : OrbitTwistedQExpData` (no
`htd_comp`), and proves `gen_chartQExpℂ_mem_subfield` and `gen_chartQExpℂ_mem_modFracSubfield`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing NumberField
  TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
  Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge New New.PointFn
open scoped Matrix nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section Compat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Compatibility data equipping a general cusp chart `D` on `yOrbUnr U 𝔫 o` with a `p`-unramified
cusp matrix `g_q ∈ GL2Plus F`, `OrbitCuspParams`, and descended `OrbitTwistedQExpData`. -/
structure GenOrbitChartCompat (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)) : Type 1 where
  g_q : GL (Fin 2) F
  hg_pos : g_q ∈ GL2Plus F
  cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g_q
  td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp
  hM_le : (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ D.M_hi
  hφ_spec :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F D.M_hi U.S.OUnr) := isDomain_formalQSeries
    letI : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
    ∀ a : Γ(yOrbUnr U 𝔫 o, D.W),
      algebraMap (FormalQSeries F D.M_hi U.S.OUnr) (FractionRing (FormalQSeries F D.M_hi U.S.OUnr))
          (D.φ a).1.1 =
        formalQSeriesFracOfLe hM_le U.S.OUnr
          (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField D.W).hom a))

lemma formalQSeriesOfLe_constHom {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) (R : Type*) [CommRing R] (c : R) :
    formalQSeriesOfLe hM R (FormalQSeries.constHom c) = FormalQSeries.constHom c := by
  classical
  apply FormalQSeries.ext; funext ν
  change (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then
      (if (⟨ν.1, h, ν.2.2⟩ : PosSupport M₁) = PosSupport.zero M₁ then c else 0) else 0) =
    if ν = PosSupport.zero M₂ then c else 0
  by_cases h0 : ν.1 = 0
  · have hm : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [h0]; exact (M₁ : FractionalIdeal (𝓞 F)⁰ F).zero_mem
    rw [dite_eq_left hm, ite_eq_left (Subtype.ext h0), ite_eq_left (Subtype.ext h0)]
  · rw [ite_eq_right (fun h ↦ h0 (congrArg Subtype.val h))]
    split_ifs with hm h1
    · exact absurd (congrArg Subtype.val h1) h0
    · rfl
    · rfl

lemma mapFrac_oGlob_to_complex_eq
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {c₀ : NarrowClassGroup F} {g_q : GL (Fin 2) F} (cp : OrbitCuspParams U.G 𝔫 c₀ g_q)
    (φ : FractionRing U.S.OUnr →+* ℂ) (hφ : (complexOUnrHom U φ).comp U.S.toUnr = U.G.ιO) :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
    (mapFracFormalQSeriesRing (F := F) cp.M_big (complexOUnrHom_injective U φ)).comp
        (mapFracFormalQSeriesRing cp.M_big U.S.toUnr_injective) =
      (mapFracFormalQSeries cp.M_big (bigCycToComplex U.G 𝔫 cp.D cp.hD_div).injective).comp
        (mapFracFormalQSeriesRing cp.M_big
          (show Function.Injective (oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div) from
            (kGlobToBigCyc U.G 𝔫 cp.D cp.hD_div).injective.comp
              (IsFractionRing.injective U.G.OGlob U.G.KGlob))) := by
  let _ : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  refine IsFractionRing.ringHom_ext (A := FormalQSeries F cp.M_big U.G.OGlob) fun s ↦ ?_
  simp only [RingHom.comp_apply, mapFracFormalQSeriesRing_algebraMap, mapFracFormalQSeries_algebraMap]
  congr 1; apply FormalQSeries.ext; funext ν
  exact (RingHom.congr_fun hφ (s.coeff ν)).trans
    (RingHom.congr_fun (bigCycToComplex_comp_oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div).symm (s.coeff ν))

lemma chartToB_qExp_eq_yOrbUnrQExpO
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    (C : GenOrbitChartCompat U 𝔫 o D)
    (φ : FractionRing U.S.OUnr →+* ℂ) (a : Γ(yOrbUnr U 𝔫 o, D.W)) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
    letI : IsDomain (FormalQSeries F C.cp.M_big U.S.OUnr) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F C.cp.M_big ℂ) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
    letI : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
    algebraMap (FormalQSeries F D.M_hi ℂ) (FractionRing (FormalQSeries F D.M_hi ℂ))
        (chartQExpℂ D φ (chartToB D φ a)).1.1 =
      formalQSeriesFracOfLe C.hM_le ℂ
        (mapFracFormalQSeriesRing C.cp.M_big (complexOUnrHom_injective U φ)
          (yOrbUnrQExpO U 𝔫 o C.td (((yOrbUnr U 𝔫 o).germToFunctionField D.W).hom a))) := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let _ : IsDomain (FormalQSeries F C.cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F C.cp.M_big ℂ) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F D.M_hi U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
  let _ : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
  let φO := complexOUnrHom U φ; have hφO_inj := complexOUnrHom_injective U φ
  have h1 : (chartQExpℂ D φ (chartToB D φ a)).1.1 = TateCuspData.mapFormalQSeries φO (D.φ a).1.1 := by
    rw [chartQExpℂ_compat]; ext ν; rfl
  have h2 := congrArg (mapFracFormalQSeriesRing D.M_hi hφO_inj) (C.hφ_spec a)
  exact (congrArg _ h1).trans
    (((mapFracFormalQSeriesRing_algebraMap D.M_hi hφO_inj _).symm.trans h2).trans
      (formalQSeriesFracOfLe_comm_mapFrac C.hM_le hφO_inj _))

private lemma orbitK1_qExp_mem_subfield
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g_q : GL (Fin 2) F} (hg_pos : g_q ∈ GL2Plus F) {cp : OrbitCuspParams U.G 𝔫 c₀ g_q}
    (qd : OrbitK1QExpData U.G 𝔫 c₀ cp) {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    (mf : OrbitK1ModFormData U 𝔫 c₀ qd.ch cp M_core c_star)
    (K₀ : letI : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
      Subfield (FractionRing (FormalQSeries F cp.M_big ℂ)))
    (hK₀_const : letI : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
      ∀ c : ℂ, algebraMap (FormalQSeries F cp.M_big ℂ) _ (FormalQSeries.constHom c) ∈ K₀)
    (hK₀_gen : letI : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
      ∀ idx : OrbitK1GenIdx U.G 𝔫 c₀,
        algebraMap (FormalQSeries F cp.M_big ℂ) _ (mf.numS idx) /
          algebraMap (FormalQSeries F cp.M_big ℂ) _ (mf.denS idx) ∈ K₀)
    (a : letI := isIntegral_orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
      (orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).functionField) :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
    mapFracFormalQSeries cp.M_big (bigCycToComplex U.G 𝔫 cp.D cp.hD_div).injective (qd.qExp a) ∈
      K₀ := by
  classical
  let _ : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let _ := isIntegral_orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
  let _ : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let _ : Nonempty qd.ch.W_K1 :=
    ⟨⟨((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point qd.ch.τ₀).left (closedPoint ℂ),
      qd.ch.hW_K1_pt trivial⟩⟩
  let _ : Algebra Γ(orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫), qd.ch.W_K1)
      (orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).functionField :=
    ((orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).germToFunctionField qd.ch.W_K1).hom.toAlgebra
  have _ : IsFractionRing Γ(orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫), qd.ch.W_K1)
      (orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).functionField :=
    functionField_isFractionRing_of_isAffineOpen _ qd.ch.W_K1 qd.ch.hW_K1_aff
  let ιℂ := bigCycToComplex U.G 𝔫 cp.D cp.hD_div
  let Φ := (mapFracFormalQSeries cp.M_big ιℂ.injective).comp qd.qExp
  change Φ a ∈ K₀
  have hsec (b : Γ(orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫), qd.ch.W_K1)) :
      Φ (((orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).germToFunctionField qd.ch.W_K1).hom b) ∈ K₀ := by
    obtain ⟨Q, rfl⟩ := qd.ch.hπ_K1_surj b
    induction Q using MvPolynomial.induction_on with
    | C r =>
      obtain ⟨N₀, D₀, hD0_ne, -, -, hq₀, fN₀, fD₀, hcN₀, hcD₀, hev₀⟩ :=
        qd.hqExp_eval_W (qd.ch.π_K1 (MvPolynomial.C r))
      have heq_const : Φ (((orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).germToFunctionField qd.ch.W_K1).hom
          (qd.ch.π_K1 (MvPolynomial.C r))) =
          algebraMap (FormalQSeries F cp.M_big ℂ) _ (FormalQSeries.constHom (U.G.ιO r)) := by
        dsimp only [Φ]
        rw [RingHom.comp_apply, hq₀, map_div₀, mapFracFormalQSeries_algebraMap,
          mapFracFormalQSeries_algebraMap]
        have hD0_inj : algebraMap (FormalQSeries F cp.M_big ℂ)
            (FractionRing (FormalQSeries F cp.M_big ℂ)) (TateCuspData.mapFormalQSeries ιℂ D₀) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ hD0_ne (FormalQSeries.ext
            (funext fun ν ↦ ιℂ.injective
              ((congrArg (fun q : FormalQSeries F cp.M_big ℂ ↦ q.coeff ν) h0).trans (map_zero ιℂ).symm)))
        rw [div_eq_iff hD0_inj, ← map_mul]; congr 1; apply sub_eq_zero.mp
        let diffS := TateCuspData.mapFormalQSeries ιℂ N₀ -
          FormalQSeries.constHom (U.G.ιO r) * TateCuspData.mapFormalQSeries ιℂ D₀
        have h2c := hasSum_formalQSeries_mul
          (isConvergentQSeries_constHom (M := cp.M_big) (U.G.ιO r)) hcD₀
        have hdiff_c : IsConvergentQSeries diffS (fun τ ↦ fN₀ τ - U.G.ιO r * fD₀ τ) := fun τ ↦
          ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ by
            change ‖(_ - _) * eF ν.1 τ‖ ≤ _; rw [sub_mul]; exact norm_sub_le _ _)
            ((hcN₀ τ).1.add (h2c τ).1),
           ((hcN₀ τ).2.sub (h2c τ).2).congr_fun fun ν ↦ by
            change (_ - _) * eF ν.1 τ = _ * eF ν.1 τ - _ * eF ν.1 τ; ring⟩
        let τ_g : HilbertHalfSpace F := g_q⁻¹ • qd.ch.τ₀
        have hgtg : g_q • τ_g = qd.ch.τ₀ := by
          dsimp only [τ_g]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
        let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
          fun z w ↦ ((g_q • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
        have hmob_eq : mob (fun w ↦ (τ_g w : ℂ)) = fun w ↦ (qd.ch.τ₀ w : ℂ) := by
          ext w; dsimp only [mob]
          rw [show (fun v ↦ UpperHalfPlane.ofComplex (τ_g v : ℂ)) = τ_g from
            funext fun v ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ_g v).im_pos, hgtg]
        refine formalQSeries_eq_zero_of_isConvergentQSeries_nhd (φ := RingHom.id ℂ)
          Function.injective_id
          (by rw [show TateCuspData.mapFormalQSeries (RingHom.id ℂ) diffS = diffS from
              FormalQSeries.ext (funext fun _ ↦ rfl)]; exact hdiff_c) <| by
          filter_upwards [(analyticAt_gl2Plus_mobius hg_pos
            (fun w ↦ (τ_g w).im_pos)).continuousAt.eventually
            (hmob_eq.symm ▸ qd.ch.hW_K1_nhd qd.ch.τ₀ qd.ch.hW_K1_pt)] with z hz
          have hz' : LandsIn ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point
              (g_q • fun w ↦ UpperHalfPlane.ofComplex (z w))).left qd.ch.W_K1 := by
            rwa [show (fun w ↦ UpperHalfPlane.ofComplex (mob z w)) =
                g_q • fun w ↦ UpperHalfPlane.ofComplex (z w) from
              funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos
                ((g_q • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos] at hz
          let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
          have h1 := (hev₀ τ hz').2
          have h2 : ofSection (qd.ch.π_K1 (MvPolynomial.C r)) (.of ℂ)
              ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point (g_q • τ)).left = U.G.ιO r := by
            simpa only [MvPolynomial.eval₂_C] using
              qd.ch.hπ_K1_eval_one (g_q • τ) hz' (MvPolynomial.C r)
          rw [h2] at h1; rw [h1]; ring
      rw [heq_const]; exact hK₀_const (U.G.ιO r)
    | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add]; exact add_mem hp₁ hp₂
    | mul_X p₁ idx hp₁ =>
      rw [map_mul, map_mul, map_mul]; refine mul_mem hp₁ ?_
      dsimp only [Φ]; rw [RingHom.comp_apply, qExp_gen_eq_modFormFrac U 𝔫 c₀ hg_pos qd mf idx]
      exact hK₀_gen idx
  obtain ⟨b, d, -, hbd⟩ :=
    IsFractionRing.div_surjective (A := Γ(orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫), qd.ch.W_K1)) a
  rw [← hbd, map_div₀ Φ]; exact div_mem (hsec b) (hsec d)

/-- Every `b : ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)` maps under `chartQExpℂ` into ANY subfield
`K ⊆ Frac(FormalQSeries F D.M_hi ℂ)` containing `ℂ` and all `OrbitK1GenIdx` modular-form ratios. -/
theorem gen_chartQExpℂ_mem_subfield
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    (C : GenOrbitChartCompat U 𝔫 o D)
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    (mf : OrbitK1ModFormData U 𝔫 (orbitBaseClass 𝔫 o) C.td.qd.ch C.cp M_core c_star)
    (φ : FractionRing U.S.OUnr →+* ℂ) (hφ : (complexOUnrHom U φ).comp U.S.toUnr = U.G.ιO)
    (K : letI : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
      Subfield (FractionRing (FormalQSeries F D.M_hi ℂ)))
    (hK_const : letI : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
      ∀ c : ℂ, algebraMap (FormalQSeries F D.M_hi ℂ) _ (FormalQSeries.constHom c) ∈ K)
    (hK_gen : letI : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
      ∀ idx : OrbitK1GenIdx U.G 𝔫 (orbitBaseClass 𝔫 o),
        algebraMap (FormalQSeries F D.M_hi ℂ) _ (formalQSeriesOfLe C.hM_le ℂ (mf.numS idx)) /
          algebraMap (FormalQSeries F D.M_hi ℂ) _ (formalQSeriesOfLe C.hM_le ℂ (mf.denS idx)) ∈ K)
    (b : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      letI : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
      letI : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
      ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) :
    letI : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
    algebraMap (FormalQSeries F D.M_hi ℂ) _ (chartQExpℂ D φ b).1.1 ∈ K := by
  classical
  let c₀ := orbitBaseClass 𝔫 o
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : NeZero C.cp.D := ⟨C.cp.hD_pos.ne'⟩; let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ := isIntegral_orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
  let _ := isIntegral_yOrbμ U.G 𝔫 c₀; let _ := isIntegral_yOrbUnr U 𝔫 o
  have _ : IsDominant (yOrbUnrToGlobal U 𝔫 o) := isDominant_yOrbUnrToGlobal U 𝔫 o
  let _ := kGlobAlgOrbitK1 U.G 𝔫 c₀ (muLine P 𝔫); let _ := kGlobAlgOrbitEcyc U.G 𝔫
  let _ : IsDomain (FormalQSeries F C.cp.M_big U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F C.cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F C.cp.M_big (CyclotomicField C.cp.D ℚ)) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F C.cp.M_big ℂ) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
  let K₀ := K.comap (formalQSeriesFracOfLe C.hM_le ℂ)
  have hK₀_const (c : ℂ) :
      algebraMap (FormalQSeries F C.cp.M_big ℂ) _ (FormalQSeries.constHom c) ∈ K₀ := by
    change formalQSeriesFracOfLe C.hM_le ℂ _ ∈ K
    rw [formalQSeriesFracOfLe_algebraMap, formalQSeriesOfLe_constHom]; exact hK_const c
  have hK₀_gen (idx) : algebraMap (FormalQSeries F C.cp.M_big ℂ) _ (mf.numS idx) /
      algebraMap (FormalQSeries F C.cp.M_big ℂ) _ (mf.denS idx) ∈ K₀ := by
    change formalQSeriesFracOfLe C.hM_le ℂ _ ∈ K
    rw [map_div₀, formalQSeriesFracOfLe_algebraMap, formalQSeriesFracOfLe_algebraMap]; exact hK_gen idx
  let ιℂ := bigCycToComplex U.G 𝔫 C.cp.D C.cp.hD_div
  have hcomp_mem (z : OrbitCompositumRing U.G 𝔫 c₀) :
      mapFracFormalQSeries C.cp.M_big ιℂ.injective (orbitCompQExpPub C.td.qd z) ∈ K₀ := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [(orbitCompQExpPub C.td.qd).map_add, (mapFracFormalQSeries C.cp.M_big _).map_add]
      exact add_mem hx hy
    | tmul a e =>
      rw [orbitCompQExpPub_tmul, map_mul, mapFracFormalQSeries_algebraMap, OrbitQExp.mapFormalQSeries_constHom]
      exact mul_mem (orbitK1_qExp_mem_subfield U 𝔫 c₀ C.hg_pos C.td.qd mf K₀ hK₀_const hK₀_gen a)
        (hK₀_const _)
  let φO := complexOUnrHom U φ; have hφO_inj := complexOUnrHom_injective U φ
  have htw_mem (x : OrbitTwistedField U.G 𝔫 c₀) :
      mapFracFormalQSeriesRing C.cp.M_big hφO_inj
        (mapFracFormalQSeriesRing C.cp.M_big U.S.toUnr_injective (C.td.qExpO x)) ∈ K₀ := by
    have h1 := RingHom.congr_fun (mapFrac_oGlob_to_complex_eq U 𝔫 C.cp φ hφ) (C.td.qExpO x)
    obtain ⟨y, hy⟩ := exists_comp_eq_qExpO C.td x
    dsimp only [RingHom.comp_apply] at h1; rw [h1, hy]; exact hcomp_mem _
  let W_μ := (yOrbAffineChart U 𝔫 o).1; let W_unr := yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W_μ
  have hW_unr_mem := (yOrbUnrChart_isAffine_and_mem U 𝔫 o).2
  let _ : Nonempty W_μ := ⟨⟨genericPoint (yOrbμ U.G 𝔫 c₀), (yOrbAffineChart U 𝔫 o).2.2⟩⟩
  let _ : Nonempty W_unr := ⟨⟨genericPoint (yOrbUnr U 𝔫 o), hW_unr_mem⟩⟩
  have hsec_unr (s : Γ(yOrbUnr U 𝔫 o, W_unr)) :
      mapFracFormalQSeriesRing C.cp.M_big hφO_inj
        (yOrbUnrQExpO U 𝔫 o C.td (((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom s)) ∈ K₀ := by
    let _ : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
    let _ : Module U.G.OGlob U.S.OUnr := Algebra.toModule
    let _ := openAlgebraO (yOrbBaseμ U.G 𝔫 c₀) W_μ
    let _ := bcOpenAlgebraO (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W_unr
    let e_w := pullbackTensorEquivOfIsAffineOpen (yOrbBaseμ U.G 𝔫 c₀) (R' := U.S.OUnr)
      (yOrbAffineChart U 𝔫 o).2.1
    obtain ⟨t, rfl⟩ := e_w.surjective s
    induction t using TensorProduct.inductionOn with
    | add u v hu hv =>
      rw [map_add e_w, (((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom).map_add,
        (yOrbUnrQExpO U 𝔫 o C.td).map_add, (mapFracFormalQSeriesRing C.cp.M_big hφO_inj).map_add]
      exact add_mem hu hv
    | tmul s₀ r =>
      have hm : e_w (s₀ ⊗ₜ[U.G.OGlob] r) =
          (yOrbUnrToGlobal U 𝔫 o).app W_μ s₀ * toOpenR' (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W_unr r :=
        pullbackTensorHom_tmul (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W_μ s₀ r
      have hg_l : ((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom
            ((yOrbUnrToGlobal U 𝔫 o).app W_μ s₀) =
          (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom
            (((yOrbμ U.G 𝔫 c₀).germToFunctionField W_μ).hom s₀) :=
        (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap
          (yOrbUnrToGlobal U 𝔫 o) W_μ) s₀).symm
      have hg_r : ((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom
            (toOpenR' (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W_unr r) =
          toStalkO (yOrbUnrBase U 𝔫 o) (genericPoint (yOrbUnr U 𝔫 o)) r := by
        change ((yOrbUnr U 𝔫 o).presheaf.map (homOfLE le_top).op ≫
            (yOrbUnr U 𝔫 o).presheaf.germ W_unr (genericPoint _) hW_unr_mem)
            (toGlobalO (yOrbUnrBase U 𝔫 o) r) = _
        rw [(yOrbUnr U 𝔫 o).presheaf.germ_res]; rfl
      rw [hm, (((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom).map_mul, hg_l, hg_r,
        (yOrbUnrQExpO U 𝔫 o C.td).map_mul, yOrbUnrQExpO_toGlobal, yOrbUnrQExpO_const,
        (mapFracFormalQSeriesRing C.cp.M_big hφO_inj).map_mul,
        mapFracFormalQSeriesRing_algebraMap, OrbitQExp.mapFormalQSeries_constHom]
      exact mul_mem (htw_mem _) (hK₀_const _)
  have hff_unr (f : (yOrbUnr U 𝔫 o).functionField) :
      mapFracFormalQSeriesRing C.cp.M_big hφO_inj (yOrbUnrQExpO U 𝔫 o C.td f) ∈ K₀ := by
    let _ : Algebra Γ(yOrbUnr U 𝔫 o, W_unr) (yOrbUnr U 𝔫 o).functionField :=
      ((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom.toAlgebra
    have _ : IsFractionRing Γ(yOrbUnr U 𝔫 o, W_unr) (yOrbUnr U 𝔫 o).functionField :=
      functionField_isFractionRing_of_isAffineOpen _ W_unr (yOrbUnrChart_isAffine_and_mem U 𝔫 o).1
    obtain ⟨s, d, -, hsd⟩ := IsFractionRing.div_surjective (A := Γ(yOrbUnr U 𝔫 o, W_unr)) f
    rw [← hsd, map_div₀ (yOrbUnrQExpO U 𝔫 o C.td), map_div₀ (mapFracFormalQSeriesRing C.cp.M_big hφO_inj)]
    exact div_mem (hsec_unr s) (hsec_unr d)
  let _ : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
  let _ : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
  let _ : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
  induction b using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [(chartQExpℂ D φ).map_add]
    change algebraMap _ _ ((chartQExpℂ D φ x).1.1 + (chartQExpℂ D φ y).1.1) ∈ K
    rw [map_add]; exact add_mem hx hy
  | tmul c a =>
    have h1 : c ⊗ₜ[U.S.OUnr] a =
        algebraMap ℂ (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) c * chartToB D φ a := by
      change c ⊗ₜ[U.S.OUnr] a = (c ⊗ₜ[U.S.OUnr] 1) * (1 ⊗ₜ[U.S.OUnr] a)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h1, (chartQExpℂ D φ).map_mul]
    change algebraMap _ _ ((chartQExpℂ D φ (algebraMap ℂ _ c)).1.1 *
      (chartQExpℂ D φ (chartToB D φ a)).1.1) ∈ K
    rw [map_mul, chartQExpℂ_algebraMap, chartToB_qExp_eq_yOrbUnrQExpO U 𝔫 o D C φ a]
    exact mul_mem (hK_const c) (hff_unr _)

end Compat

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
