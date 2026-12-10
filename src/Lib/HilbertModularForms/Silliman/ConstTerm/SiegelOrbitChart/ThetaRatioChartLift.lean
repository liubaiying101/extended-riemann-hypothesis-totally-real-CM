module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.CanonCuspChartComp
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioGen
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioModFrac
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexQExpRepSec
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits NumberField
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
  Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge New New.PointFn
open scoped Matrix nonZeroDivisors NumberField Topology TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section TowerMem

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma mapFrac_eq_mapFracRing {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {K L : Type*}
    [Field K] [Field L] {f : K →+* L} (hf : Function.Injective f) :
    letI : IsDomain (FormalQSeries F M K) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M L) := isDomain_formalQSeries
    mapFracFormalQSeries (F := F) M hf = mapFracFormalQSeriesRing (F := F) M hf := by
  let _ : IsDomain (FormalQSeries F M K) := isDomain_formalQSeries; let _ : IsDomain (FormalQSeries F M L) := isDomain_formalQSeries
  exact IsFractionRing.ringHom_ext (A := FormalQSeries F M K) fun s ↦ by
    rw [mapFracFormalQSeries_algebraMap, mapFracFormalQSeriesRing_algebraMap]

private lemma mapFracRing_congr {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {f g : R →+* S} (hf : Function.Injective f)
    (hg : Function.Injective g) (h : f = g)
    (x : letI : IsDomain (FormalQSeries F M R) := isDomain_formalQSeries
      FractionRing (FormalQSeries F M R)) :
    letI : IsDomain (FormalQSeries F M R) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M S) := isDomain_formalQSeries
    mapFracFormalQSeriesRing (F := F) M hf x = mapFracFormalQSeriesRing (F := F) M hg x := by subst h; rfl

private lemma orbitK1_qExp_mem_modFracSubfield
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g_q : GL (Fin 2) F} (hg_pos : g_q ∈ GL2Plus F) {cp : OrbitCuspParams U.G 𝔫 c₀ g_q}
    (qd : OrbitK1QExpData U.G 𝔫 c₀ cp) {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    (mf : OrbitK1ModFormData U 𝔫 c₀ qd.ch cp M_core c_star)
    (a : letI := isIntegral_orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
      (orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).functionField) :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI := isIntegral_orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
    mapFracFormalQSeries cp.M_big (bigCycToComplex U.G 𝔫 cp.D cp.hD_div).injective (qd.qExp a) ∈
      modFracSubfield P cp.M_big M_core c_star := by
  let _ : NeZero cp.D := ⟨cp.hD_pos.ne'⟩; let _ := isIntegral_orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
  let _ : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries; let _ : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let _ : Nonempty qd.ch.W_K1 := ⟨⟨((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point qd.ch.τ₀).left
    (IsLocalRing.closedPoint ℂ), qd.ch.hW_K1_pt trivial⟩⟩
  let _ : Algebra Γ(orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫), qd.ch.W_K1)
      (orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).functionField :=
    ((orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).germToFunctionField qd.ch.W_K1).hom.toAlgebra
  have _ : IsFractionRing Γ(orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫), qd.ch.W_K1)
      (orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).functionField :=
    functionField_isFractionRing_of_isAffineOpen _ qd.ch.W_K1 qd.ch.hW_K1_aff
  let ιℂ := bigCycToComplex U.G 𝔫 cp.D cp.hD_div
  let Φ : (orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).functionField →+* FractionRing (FormalQSeries F cp.M_big ℂ) :=
    (mapFracFormalQSeries cp.M_big ιℂ.injective).comp qd.qExp
  change Φ a ∈ modFracSubfield P cp.M_big M_core c_star
  have hsec (b : Γ(orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫), qd.ch.W_K1)) :
      Φ (((orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).germToFunctionField qd.ch.W_K1).hom b) ∈
        modFracSubfield P cp.M_big M_core c_star := by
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
            (funext fun ν ↦ ιℂ.injective ((congrArg (fun q : FormalQSeries F cp.M_big ℂ ↦ q.coeff ν) h0).trans
              (map_zero ιℂ).symm)))
        rw [div_eq_iff hD0_inj, ← map_mul]; congr 1; apply sub_eq_zero.mp
        let diffS := TateCuspData.mapFormalQSeries ιℂ N₀ -
          FormalQSeries.constHom (U.G.ιO r) * TateCuspData.mapFormalQSeries ιℂ D₀
        have h2c := hasSum_formalQSeries_mul (isConvergentQSeries_constHom (M := cp.M_big) (U.G.ιO r)) hcD₀
        have hdiff_c : IsConvergentQSeries diffS (fun τ ↦ fN₀ τ - U.G.ιO r * fD₀ τ) := fun τ ↦
          ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ by
            change ‖(_ - _) * eF ν.1 τ‖ ≤ _; rw [sub_mul]; exact norm_sub_le _ _) ((hcN₀ τ).1.add (h2c τ).1),
           by
            rw [show (fun ν ↦ diffS.coeff ν * eF ν.1 τ) =
                (fun ν ↦ (TateCuspData.mapFormalQSeries ιℂ N₀).coeff ν * eF ν.1 τ -
                  (FormalQSeries.constHom (U.G.ιO r) * TateCuspData.mapFormalQSeries ιℂ D₀).coeff ν * eF ν.1 τ)
              from funext fun ν ↦ sub_mul _ _ _]
            exact (hcN₀ τ).2.sub (h2c τ).2⟩
        let τ_g : HilbertHalfSpace F := g_q⁻¹ • qd.ch.τ₀
        have hgtg : g_q • τ_g = qd.ch.τ₀ := by dsimp only [τ_g]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
        let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
          fun z w ↦ ((g_q • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
        have hmob_eq : mob (fun w ↦ (τ_g w : ℂ)) = fun w ↦ (qd.ch.τ₀ w : ℂ) := by
          ext w; dsimp only [mob]
          rw [show (fun v ↦ UpperHalfPlane.ofComplex (τ_g v : ℂ)) = τ_g from
            funext fun v ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ_g v).im_pos, hgtg]
        refine formalQSeries_eq_zero_of_isConvergentQSeries_nhd (φ := RingHom.id ℂ) Function.injective_id
          (by rw [show TateCuspData.mapFormalQSeries (RingHom.id ℂ) diffS = diffS from
              FormalQSeries.ext (funext fun _ ↦ rfl)]; exact hdiff_c) <| by
          filter_upwards [(analyticAt_gl2Plus_mobius hg_pos
            (fun w ↦ (τ_g w).im_pos)).continuousAt.eventually
            (hmob_eq.symm ▸ qd.ch.hW_K1_nhd qd.ch.τ₀ qd.ch.hW_K1_pt)] with z hz
          have hz' : LandsIn ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point
              (g_q • fun w ↦ UpperHalfPlane.ofComplex (z w))).left qd.ch.W_K1 := by
            rwa [show (fun w ↦ UpperHalfPlane.ofComplex (mob z w)) = g_q • fun w ↦ UpperHalfPlane.ofComplex (z w) from
              funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos
                ((g_q • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos] at hz
          let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
          have h1 := (hev₀ τ hz').2
          have h2 : ofSection (qd.ch.π_K1 (MvPolynomial.C r)) (.of ℂ)
              ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point (g_q • τ)).left = U.G.ιO r :=
            (qd.ch.hπ_K1_eval_one (g_q • τ) hz' (MvPolynomial.C r)).trans (MvPolynomial.eval₂_C _ _ _)
          rw [h2] at h1; rw [h1]; ring
      rw [heq_const]; exact constHom_mem_modFracSubfield P cp.M_big M_core c_star _
    | add p q hp hq => rw [map_add, map_add, map_add]; exact add_mem hp hq
    | mul_X p idx hp =>
      rw [map_mul, map_mul, map_mul]; refine mul_mem hp ?_
      dsimp only [Φ]; rw [RingHom.comp_apply, qExp_gen_eq_modFormFrac U 𝔫 c₀ hg_pos qd mf idx]
      exact ⟨mf.weightMult idx, mf.numS idx, mf.denS idx, mf.numFn idx, mf.denFn idx,
        mf.hdenS_ne idx, mf.hden_ne idx, mf.hnum_conv idx, mf.hden_conv idx,
        mf.hnum_mod idx, mf.hden_mod idx, rfl⟩
  obtain ⟨b, d, -, hbd⟩ := IsFractionRing.div_surjective (A := Γ(orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫), qd.ch.W_K1)) a
  rw [← hbd, map_div₀ Φ]; exact div_mem (hsec b) (hsec d)

private lemma orbitComp_qExp_mem_modFracSubfield
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g_q : GL (Fin 2) F} (hg_pos : g_q ∈ GL2Plus F) {cp : OrbitCuspParams U.G 𝔫 c₀ g_q}
    (qd : OrbitK1QExpData U.G 𝔫 c₀ cp) {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    (mf : OrbitK1ModFormData U 𝔫 c₀ qd.ch cp M_core c_star) (z : OrbitCompositumRing U.G 𝔫 c₀) :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
    mapFracFormalQSeries cp.M_big (bigCycToComplex U.G 𝔫 cp.D cp.hD_div).injective
      (orbitCompQExpPub qd z) ∈ modFracSubfield P cp.M_big M_core c_star := by
  let _ : NeZero cp.D := ⟨cp.hD_pos.ne'⟩; let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ := isIntegral_orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
  let _ := kGlobAlgOrbitK1 U.G 𝔫 c₀ (muLine P 𝔫); let _ := kGlobAlgOrbitEcyc U.G 𝔫
  let _ : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [(orbitCompQExpPub qd).map_add, (mapFracFormalQSeries cp.M_big _).map_add]
    exact add_mem hx hy
  | tmul a b =>
    rw [orbitCompQExpPub_tmul, map_mul, mapFracFormalQSeries_algebraMap, mapFormalQSeries_constHom]
    exact mul_mem (orbitK1_qExp_mem_modFracSubfield U 𝔫 c₀ hg_pos qd mf a)
      (constHom_mem_modFracSubfield P cp.M_big M_core c_star _)

private abbrev HtdComp (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) {g_q : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g_q}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp) : Prop :=
  letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩; letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  letI : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  ∀ x : OrbitTwistedField U.G 𝔫 (orbitBaseClass 𝔫 o),
    mapFracFormalQSeriesRing (f := oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div) cp.M_big
      (show Function.Injective (oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div) from
        (kGlobToBigCyc U.G 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective U.G.OGlob U.G.KGlob))
      (td.qExpO x) = orbitCompQExpPub td.qd (orbitTwistedValHom U.G 𝔫 (orbitBaseClass 𝔫 o) x)

private lemma yOrbUnr_qExp_mem_modFracSubfield_aux
    {O_glob O_unr : Type} [CommRing O_glob] [IsDomain O_glob] [CommRing O_unr] [IsDomain O_unr]
    (toUnr : O_glob →+* O_unr) (htoUnr_inj : Function.Injective toUnr)
    {Y_glob : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y_glob]
    (toBase_glob : Y_glob ⟶ Spec (.of O_glob)) :
    let Y_unr := pullback toBase_glob (Spec.map (CommRingCat.ofHom toUnr))
    let toGlob := pullback.fst toBase_glob (Spec.map (CommRingCat.ofHom toUnr))
    let toBase_unr := pullback.snd toBase_glob (Spec.map (CommRingCat.ofHom toUnr))
    ∀ [IsDominant toGlob] [AlgebraicGeometry.IsIntegral Y_unr]
      (W_glob : Y_glob.Opens), IsAffineOpen W_glob → [Nonempty W_glob] →
      IsAffineOpen (toGlob ⁻¹ᵁ W_glob) →
      [Nonempty (toGlob ⁻¹ᵁ W_glob)] → genericPoint Y_unr ∈ toGlob ⁻¹ᵁ W_glob →
      ∀ (M_big : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
      (qExpGlob : Y_glob.functionField →+* FractionRing (FormalQSeries F M_big O_glob))
      (qExpUnr : Y_unr.functionField →+* FractionRing (FormalQSeries F M_big O_unr)),
      (letI : IsDomain (FormalQSeries F M_big O_glob) := isDomain_formalQSeries
       letI : IsDomain (FormalQSeries F M_big O_unr) := isDomain_formalQSeries
       ∀ x : Y_glob.functionField,
         qExpUnr ((dominantFunctionFieldMap toGlob).hom x) =
           mapFracFormalQSeriesRing M_big htoUnr_inj (qExpGlob x)) →
      (letI : IsDomain (FormalQSeries F M_big O_unr) := isDomain_formalQSeries
       ∀ r : O_unr,
         qExpUnr (toStalkO toBase_unr (genericPoint Y_unr) r) =
           algebraMap (FormalQSeries F M_big O_unr) _ (FormalQSeries.constHom r)) →
      ∀ (φO : O_unr →+* ℂ) (hφO_inj : Function.Injective φO),
      (letI : IsDomain (FormalQSeries F M_big O_glob) := isDomain_formalQSeries
       letI : IsDomain (FormalQSeries F M_big ℂ) := isDomain_formalQSeries
       ∀ x : Y_glob.functionField,
         mapFracFormalQSeriesRing M_big (f := φO.comp toUnr) (hφO_inj.comp htoUnr_inj) (qExpGlob x) ∈
           modFracSubfield P M_big M_core c_star) →
      ∀ (f : Y_unr.functionField),
      letI : IsDomain (FormalQSeries F M_big O_unr) := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F M_big ℂ) := isDomain_formalQSeries
      mapFracFormalQSeriesRing M_big hφO_inj (qExpUnr f) ∈
        modFracSubfield P M_big M_core c_star := by
  intro Y_unr toGlob toBase_unr _ _ W_glob hW_glob _ hW_unr_aff _ hW_unr_mem M_big M_core c_star
    qExpGlob qExpUnr hqExpUnr_glob hqExpUnr_const φO hφO_inj hq_mem f
  let _ : IsDomain (FormalQSeries F M_big O_glob) := isDomain_formalQSeries; let _ : IsDomain (FormalQSeries F M_big O_unr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M_big ℂ) := isDomain_formalQSeries; let _ : Algebra O_glob O_unr := toUnr.toAlgebra; let _ : Module O_glob O_unr := Algebra.toModule
  let W_unr := toGlob ⁻¹ᵁ W_glob
  let _ := openAlgebraO toBase_glob W_glob; let _ := bcOpenAlgebraO toBase_glob O_unr W_unr
  let e_w := (pullbackTensorEquivOfIsAffineOpen toBase_glob (R' := O_unr) hW_glob).symm
  have htmul : ∀ (s₀ : Γ(Y_glob, W_glob)) (r : O_unr),
      mapFracFormalQSeriesRing M_big hφO_inj
        (qExpUnr ((Y_unr.germToFunctionField W_unr).hom
          (toGlob.app W_glob s₀ * toOpenR' toBase_glob O_unr W_unr r))) ∈
        modFracSubfield P M_big M_core c_star := fun s₀ r ↦ by
    have hg_l : (Y_unr.germToFunctionField W_unr).hom (toGlob.app W_glob s₀) =
        (dominantFunctionFieldMap toGlob).hom ((Y_glob.germToFunctionField W_glob).hom s₀) :=
      (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap toGlob W_glob) s₀).symm
    have hg_r : (Y_unr.germToFunctionField W_unr).hom (toOpenR' toBase_glob O_unr W_unr r) =
        toStalkO toBase_unr (genericPoint Y_unr) r := by
      change (Y_unr.presheaf.map (homOfLE le_top).op ≫
          Y_unr.presheaf.germ W_unr (genericPoint _) hW_unr_mem)
          (toGlobalO toBase_unr r) = _
      rw [Y_unr.presheaf.germ_res]; rfl
    rw [(Y_unr.germToFunctionField W_unr).hom.map_mul, hg_l, hg_r, qExpUnr.map_mul,
      hqExpUnr_glob, hqExpUnr_const, (mapFracFormalQSeriesRing M_big hφO_inj).map_mul]
    have h1 := RingHom.congr_fun (mapFracFormalQSeriesRing_comp M_big htoUnr_inj hφO_inj)
      (qExpGlob ((Y_glob.germToFunctionField W_glob).hom s₀))
    rw [RingHom.comp_apply] at h1
    rw [h1, mapFracFormalQSeriesRing_algebraMap, mapFormalQSeries_constHom]
    exact mul_mem (hq_mem _) (constHom_mem_modFracSubfield P M_big M_core c_star _)
  have hsec : ∀ s : Γ(Y_unr, W_unr),
      mapFracFormalQSeriesRing M_big hφO_inj
        (qExpUnr ((Y_unr.germToFunctionField W_unr).hom s)) ∈
        modFracSubfield P M_big M_core c_star := fun s ↦ by
    obtain ⟨t, rfl⟩ := e_w.symm.surjective s
    induction t using TensorProduct.inductionOn with
    | add u v hu hv =>
      rw [map_add e_w.symm, (Y_unr.germToFunctionField W_unr).hom.map_add,
        qExpUnr.map_add, (mapFracFormalQSeriesRing M_big hφO_inj).map_add]
      exact add_mem hu hv
    | tmul s₀ r =>
      have hm : e_w.symm (s₀ ⊗ₜ[O_glob] r) = toGlob.app W_glob s₀ * toOpenR' toBase_glob O_unr W_unr r :=
        pullbackTensorHom_tmul toBase_glob O_unr W_glob s₀ r
      rw [hm]; exact htmul s₀ r
  let _ : Algebra Γ(Y_unr, W_unr) Y_unr.functionField := (Y_unr.germToFunctionField W_unr).hom.toAlgebra
  have _ : IsFractionRing Γ(Y_unr, W_unr) Y_unr.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y_unr W_unr hW_unr_aff
  obtain ⟨s, d, -, hsd⟩ := IsFractionRing.div_surjective (A := Γ(Y_unr, W_unr)) f
  rw [← hsd, map_div₀ qExpUnr, map_div₀ (mapFracFormalQSeriesRing M_big hφO_inj)]
  exact div_mem (hsec s) (hsec d)

private lemma chartQExpℂ_mem_modFracSubfield_aux
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    {toBase : Y ⟶ Spec (.of O')} (D : FormalCuspChartData (F := F) O' toBase)
    (φ : FractionRing O' →+* ℂ)
    {M_big : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (hM_le : (M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ D.M_hi)
    (qExpO : Y.functionField →+* FractionRing (FormalQSeries F M_big O'))
    (hφ_spec :
      letI : IsDomain (FormalQSeries F M_big O') := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F D.M_hi O') := isDomain_formalQSeries
      letI : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
      ∀ a : Γ(Y, D.W),
        algebraMap (FormalQSeries F D.M_hi O') (FractionRing (FormalQSeries F D.M_hi O')) (D.φ a).1.1 =
          formalQSeriesFracOfLe hM_le O' (qExpO ((Y.germToFunctionField D.W).hom a)))
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    (hq_mem :
      letI : IsDomain (FormalQSeries F M_big O') := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F M_big ℂ) := isDomain_formalQSeries
      ∀ f : Y.functionField, mapFracFormalQSeriesRing M_big (f := complexBaseHom O' φ)
          (fun _ _ hxy ↦ IsFractionRing.injective O' (FractionRing O') (φ.injective hxy)) (qExpO f) ∈
          modFracSubfield P M_big M_core c_star)
    (b : letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
      letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W; ℂ ⊗[O'] Γ(Y, D.W)) :
    letI : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
    letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra; letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
    algebraMap (FormalQSeries F D.M_hi ℂ) _ (chartQExpℂ D φ b).1.1 ∈ modFracSubfield P D.M_hi M_core c_star := by
  let _ : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra; let _ : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
  let _ : IsDomain (FormalQSeries F M_big O') := isDomain_formalQSeries; let _ : IsDomain (FormalQSeries F M_big ℂ) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F D.M_hi O') := isDomain_formalQSeries; let _ : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
  let _ : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩; let φO := complexBaseHom O' φ
  have hφO_inj : Function.Injective φO := fun _ _ hxy ↦ IsFractionRing.injective O' (FractionRing O') (φ.injective hxy)
  induction b using TensorProduct.inductionOn with
  | add x y hx hy =>
    have heq : algebraMap (FormalQSeries F D.M_hi ℂ) (FractionRing (FormalQSeries F D.M_hi ℂ)) (chartQExpℂ D φ (x + y)).1.1 =
        algebraMap (FormalQSeries F D.M_hi ℂ) _ (chartQExpℂ D φ x).1.1 +
        algebraMap (FormalQSeries F D.M_hi ℂ) _ (chartQExpℂ D φ y).1.1 := by
      rw [(chartQExpℂ D φ).map_add]
      exact (algebraMap (FormalQSeries F D.M_hi ℂ) _).map_add (chartQExpℂ D φ x).1.1 (chartQExpℂ D φ y).1.1
    change algebraMap (FormalQSeries F D.M_hi ℂ) _ (chartQExpℂ D φ (x + y)).1.1 ∈ _; rw [heq]; exact add_mem hx hy
  | tmul c a =>
    have hmul : algebraMap (FormalQSeries F D.M_hi ℂ) (FractionRing (FormalQSeries F D.M_hi ℂ)) (chartQExpℂ D φ (c ⊗ₜ[O'] a)).1.1 =
        algebraMap (FormalQSeries F D.M_hi ℂ) _ (FormalQSeries.constHom c) *
        algebraMap (FormalQSeries F D.M_hi ℂ) _ (chartQExpℂ D φ (chartToB D φ a)).1.1 := by
      have h1 : c ⊗ₜ[O'] a = algebraMap ℂ (ℂ ⊗[O'] Γ(Y, D.W)) c * chartToB D φ a := by
        change c ⊗ₜ[O'] a = (c ⊗ₜ[O'] 1) * (1 ⊗ₜ[O'] a); rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h1, (chartQExpℂ D φ).map_mul]
      exact ((algebraMap (FormalQSeries F D.M_hi ℂ) _).map_mul _ _).trans
        (congrArg (· * _) (congrArg _ (congrArg (fun x ↦ x.1.1) (chartQExpℂ_algebraMap D φ c))))
    have hq_chart : algebraMap (FormalQSeries F D.M_hi ℂ) (FractionRing (FormalQSeries F D.M_hi ℂ)) (chartQExpℂ D φ (chartToB D φ a)).1.1 =
        formalQSeriesFracOfLe hM_le ℂ (mapFracFormalQSeriesRing M_big hφO_inj (qExpO ((Y.germToFunctionField D.W).hom a))) := by
      have h1 : (chartQExpℂ D φ (chartToB D φ a)).1.1 = TateCuspData.mapFormalQSeries φO (D.φ a).1.1 := by
        rw [chartQExpℂ_compat]; ext ν; rfl
      have h2 := congrArg (mapFracFormalQSeriesRing D.M_hi hφO_inj) (hφ_spec a)
      exact (congrArg _ h1).trans (((mapFracFormalQSeriesRing_algebraMap D.M_hi hφO_inj _).symm.trans h2).trans
        (formalQSeriesFracOfLe_comm_mapFrac hM_le hφO_inj _))
    change algebraMap (FormalQSeries F D.M_hi ℂ) _ (chartQExpℂ D φ (c ⊗ₜ[O'] a)).1.1 ∈ _; rw [hmul, hq_chart]
    exact mul_mem (constHom_mem_modFracSubfield P D.M_hi M_core _ c) (formalQSeriesFracOfLe_mem_modFracSubfield P hM_le M_core _ (hq_mem _))

/-- Every `b : ComplexChartB` maps under `chartQExpℂ` into `modFracSubfield`. -/
theorem chartQExpℂ_mem_modFracSubfield (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)]
    {M_core : (Ideal (𝓞 F))⁰}
    (mf : OrbitK1ModFormData U 𝔫 (orbitBaseClass 𝔫 o)
      (yOrbUnrStdTwistedQExp_comp U 𝔫 o j hpr).qd.ch (yOrbUnrStdCuspParams U 𝔫 o j)
      M_core (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
    (φ : FractionRing U.S.OUnr →+* ℂ) (hφ : (complexOUnrHom U φ).comp U.S.toUnr = U.G.ιO)
    (b : ComplexChartB U 𝔫 o (canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr) φ) :
    letI : IsDomain (FormalQSeries F (yOrbUnrChartRefine U 𝔫 o j).M_hi ℂ) := isDomain_formalQSeries
    algebraMap (FormalQSeries F (yOrbUnrChartRefine U 𝔫 o j).M_hi ℂ) _
      (chartQExpℂ (canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr) φ b).1.1 ∈
      modFracSubfield P (yOrbUnrChartRefine U 𝔫 o j).M_hi M_core
        (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr; let _ := isIntegral_yOrbUnr U 𝔫 o
  let c₀ := orbitBaseClass 𝔫 o; let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob; let _ := isIntegral_yOrbμ U.G 𝔫 c₀
  let ref := yOrbUnrChartRefine U 𝔫 o j; let cp := yOrbUnrStdCuspParams U 𝔫 o j
  let td := yOrbUnrStdTwistedQExp_comp U 𝔫 o j hpr
  let D := canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr
  have _ : IsDominant (yOrbUnrToGlobal U 𝔫 o) := isDominant_yOrbUnrToGlobal U 𝔫 o
  have _ : Nonempty (yOrbAffineChart U 𝔫 o).1 :=
    ⟨⟨genericPoint (yOrbμ U.G 𝔫 c₀), (yOrbAffineChart U 𝔫 o).2.2⟩⟩
  have _ : Nonempty (yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ (yOrbAffineChart U 𝔫 o).1) :=
    ⟨⟨genericPoint (yOrbUnr U 𝔫 o), (yOrbUnrChart_isAffine_and_mem U 𝔫 o).2⟩⟩
  have hq_mem :
      letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
      ∀ f : (yOrbUnr U 𝔫 o).functionField,
        mapFracFormalQSeriesRing cp.M_big (complexOUnrHom_injective U φ) (yOrbUnrQExpO U 𝔫 o td f) ∈
          modFracSubfield P cp.M_big M_core (orbitClass 𝔫 c₀ j.2) := fun f ↦ by
    refine yOrbUnr_qExp_mem_modFracSubfield_aux U.S.toUnr U.S.toUnr_injective (yOrbBaseμ U.G 𝔫 c₀)
      (yOrbAffineChart U 𝔫 o).1 (yOrbAffineChart U 𝔫 o).2.1
      (yOrbUnrChart_isAffine_and_mem U 𝔫 o).1 (yOrbUnrChart_isAffine_and_mem U 𝔫 o).2
      cp.M_big (td.qExpO.comp (yOrbμFunctionFieldEquiv U.G 𝔫 c₀).toRingHom) (yOrbUnrQExpO U 𝔫 o td)
      (fun x ↦ by
        change yOrbUnrQExpO U 𝔫 o td ((dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom x) = _
        rw [yOrbUnrQExpO_toGlobal]; rfl)
      (fun r ↦ yOrbUnrQExpO_const U 𝔫 o td r)
      (complexOUnrHom U φ) (complexOUnrHom_injective U φ) (fun x ↦ ?_) f
    let _ : NeZero cp.D := ⟨cp.hD_pos.ne'⟩; let _ : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
    let _ : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries; let _ : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
    let x₀ := td.qExpO (yOrbμFunctionFieldEquiv U.G 𝔫 c₀ x)
    let ιℂ := bigCycToComplex U.G 𝔫 cp.D cp.hD_div
    have hιOD : Function.Injective (oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div) :=
      (kGlobToBigCyc U.G 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective U.G.OGlob U.G.KGlob)
    have h2 := RingHom.congr_fun (mapFracFormalQSeriesRing_comp cp.M_big hιOD ιℂ.injective) x₀
    have hsame := mapFracRing_congr cp.M_big (f := (complexOUnrHom U φ).comp U.S.toUnr)
      (g := ιℂ.comp (oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div))
      ((complexOUnrHom_injective U φ).comp U.S.toUnr_injective) (ιℂ.injective.comp hιOD)
      (hφ.trans (bigCycToComplex_comp_oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div).symm) x₀
    change mapFracFormalQSeriesRing cp.M_big (f := (complexOUnrHom U φ).comp U.S.toUnr)
      ((complexOUnrHom_injective U φ).comp U.S.toUnr_injective) x₀ ∈ _
    rw [hsame, ← h2, RingHom.comp_apply, yOrbUnrStdTwistedQExp_comp_spec U 𝔫 o j hpr,
      ← mapFrac_eq_mapFracRing ιℂ.injective]
    exact orbitComp_qExp_mem_modFracSubfield U 𝔫 c₀
      (inv_mem (orbitElem_mem_GL2Plus U.G 𝔫 c₀ j.1 j.2)) td.qd mf _
  exact chartQExpℂ_mem_modFracSubfield_aux D φ ref.hM₁_le (yOrbUnrQExpO U 𝔫 o td)
    (canonCuspChart_yOrbUnr_comp_φ_spec U hg 𝔫 o j hpr) hq_mem b

end TowerMem

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
