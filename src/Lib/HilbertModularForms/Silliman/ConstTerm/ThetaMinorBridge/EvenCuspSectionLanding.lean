module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspChartLanding
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.Spec
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCodim.CuspDichotomy
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.ComplexEmbedding
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspGauss
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.QExpAnalyticMatch
import Mathlib.Tactic.ByContra

/-!
# Even-Cusp Section and Closed-Point Landing

1. `orbitChart_section_genericPoint_mem_inl0` & `orbitChart_closedPoint_mem_inl0`: proves that for
   any `FormalCuspChartData` `D` on `yOrbUnr U 𝔫 o` satisfying `ChartOrbQExpCompatProp` and any
   even-cusp factor `k`, `π_k (D.section_ η) ∈ D₊(Sum.inl 0)` and (given cusp-locus membership on
   some factor) `π_k D.c ∈ D₊(Sum.inl 0)`.
2. `chooseEvenFactor` & `mkRMThetaChartCtx_of_OC`: constructs `j c` and `ctx c : RMThetaChartCtx`
   (with `m₀ = 0`) for every `c : CuspPUnramFin p 𝔫` under `hsqf : PrimeToPSquarefreeProp F p 𝔫`.
3. `mkPuncturedQExpHom` & `puncturedFun_mkPuncturedQExpHom`: Hartogs `q`-expansion ring hom
   from `formalPuncturedTopEquiv`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits
  NumberField Opposite Over TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn New.LineBundle
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section ChartLanding

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma section_genericPoint_mem_basicOpen_iff {Y : Scheme.{0}}
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O]
    {toBase : Y ⟶ Spec (.of O)} (D : FormalCuspChartData (F := F) O toBase)
    (u : Γ(Y, D.W)) :
    D.section_ (genericPoint (Spec (.of O))) ∈ Y.basicOpen u ↔ D.evalHom u ≠ 0 := by
  let p : Spec Γ(Y, D.W) := Spec.map (CommRingCat.ofHom D.evalHom) (genericPoint (Spec (.of O)))
  have hmem : D.section_ (genericPoint (Spec (.of O))) = D.hW.fromSpec p := rfl
  have hbot : (genericPoint (Spec (.of O))).asIdeal = ⊥ :=
    congrArg PrimeSpectrum.asIdeal (genericPoint_eq_bot_of_affine (.of O))
  rw [hmem, ← Scheme.Hom.mem_preimage, D.hW.fromSpec_preimage_basicOpen]
  change D.evalHom u ∉ (genericPoint (Spec (.of O))).asIdeal ↔ D.evalHom u ≠ 0
  rw [hbot, Ideal.mem_bot]

private lemma ofSection_fromSpecStalk_genericPoint {Z : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Z] (V : Z.Opens) [Nonempty V] (r : Γ(Z, V)) :
    ofSection r Z.functionField (Z.fromSpecStalk (genericPoint Z)) =
      (Z.germToFunctionField V).hom r := by
  have hη : genericPoint Z ∈ V := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V
  have hpre : Z.fromSpecStalk (genericPoint Z) ⁻¹ᵁ V = ⊤ :=
    Scheme.fromSpecStalk_preimage_eq_top hη
  have hL : LandsIn (Z.fromSpecStalk (genericPoint Z)) V :=
    (landsIn_iff_preimage_eq_top_gen _ _).mpr hpre
  rw [ofSection_eq hL]
  have h1 : (Z.fromSpecStalk (genericPoint Z)).appLE V ⊤ hpre.ge =
      Z.germToFunctionField V ≫ (Scheme.ΓSpecIso Z.functionField).inv := by
    change _ ≫ (Spec _).presheaf.map _ = _
    rw [Scheme.fromSpecStalk_app hη, Category.assoc, Category.assoc, ← Functor.map_comp, ← op_comp]
    rfl
  change ((Z.fromSpecStalk (genericPoint Z)).appLE V ⊤ hpre.ge ≫
    (Scheme.ΓSpecIso Z.functionField).hom) r = _
  rw [h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma ofSection_fromSpecResidueField_ne_zero {Z : Scheme.{0}} {V : Z.Opens}
    (r : Γ(Z, V)) {y : Z} (hy : y ∈ Z.basicOpen r) :
    ofSection r (Z.residueField y) (Z.fromSpecResidueField y) ≠ 0 := by
  have hyV : y ∈ V := Z.basicOpen_le r hy
  have hL : LandsIn (Z.fromSpecResidueField y) V := fun s _ ↦ by
    change Z.fromSpecResidueField y s ∈ V
    rwa [Scheme.fromSpecResidueField_apply]
  have hpre : Z.fromSpecResidueField y ⁻¹ᵁ V = ⊤ := (landsIn_iff_preimage_eq_top_gen _ _).mp hL
  rw [ofSection_eq hL]
  intro h0
  obtain ⟨s⟩ := (inferInstance : Nonempty (Spec (Z.residueField y)))
  have hbo : s ∈ (Spec (Z.residueField y)).basicOpen
      ((Z.fromSpecResidueField y).appLE V ⊤ hpre.ge r) := by
    rw [Scheme.Hom.appLE, ConcreteCategory.comp_apply, Scheme.basicOpen_res]
    refine ⟨trivial, ?_⟩
    rw [← Scheme.Hom.preimage_basicOpen]
    change Z.fromSpecResidueField y s ∈ Z.basicOpen r
    rwa [Scheme.fromSpecResidueField_apply]
  have happ0 : (Z.fromSpecResidueField y).appLE V ⊤ hpre.ge r = 0 :=
    (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.injective (h0.trans (map_zero _).symm)
  rw [happ0, Scheme.basicOpen_zero] at hbo
  exact hbo

/-- Generic-point landing: at an even-cusp factor `k`, `π_k (D.section_ η) ∈ D₊(Sum.inl 0)`. -/
theorem orbitChart_section_genericPoint_mem_inl0 (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {o : OrbitIndex 𝔫}
    [IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr]
    (D : FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    {g : GL (Fin 2) F} (hg_gl2 : g ∈ GL2Plus F)
    {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp)
    (hM : (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ D.M_hi)
    (hφ : ChartOrbQExpCompatProp U 𝔫 o D td hM)
    (k : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hev : IsEvenCuspMat P (orbitClass 𝔫 (orbitBaseClass 𝔫 o) k.2)
      (orbitElem U.G 𝔫 (orbitBaseClass 𝔫 o) k.1 k.2 * g)) :
    (yOrbUnrToGlobal U 𝔫 o ≫ yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 o) k)
      (D.section_ (genericPoint (Spec (.of U.S.OUnr)))) ∈
      (rmAugC0Bundle (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) k.2))).opens (Sum.inl 0) := by
  classical
  let c₀ := orbitBaseClass 𝔫 o
  let c_k := orbitClass 𝔫 c₀ k.2
  let C0 := U.G.C0_aug c_k
  let B0 := rmAugC0Bundle C0
  let V₀ := B0.opens (Sum.inl 0)
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let instI_u : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  have : IrreducibleSpace (yOrbUnr U 𝔫 o) :=
    (fun (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] ↦ (inferInstance : IrreducibleSpace Z))
      (yOrbUnr U 𝔫 o)
  let : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 c₀) := isIntegral_yOrbμ U.G 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (U.G.Y c_k) := isIntegral_Y_glob U.G c_k
  let : AlgebraicGeometry.IsIntegral C0.scheme.left := isIntegral_C0_aug U.G c_k
  let : AlgebraicGeometry.IsIntegral (U.G.C_aug c_k).scheme.left := isIntegral_C_aug_glob U.G c_k
  have : IsDominant (yOrbUnrToGlobal U 𝔫 o) := isDominant_yOrbUnrToGlobal U 𝔫 o
  have : IsDominant (yOrbμToMinCompact U.G 𝔫 c₀ k) := isDominant_yOrbμToMinCompact U.G 𝔫 c₀ k
  have : IsDominant (rmMinCompactAugToNull (U.G.X c_k) (U.G.C_aug c_k)) :=
    (rmAugMinCompactData (U.G.X c_k) (U.G.C_aug c_k)).isDominant_toLo
  have : IsDominant (rmAugProjNull (U.G.C_aug c_k)).left := isDominant_rmAugProjNull (U.G.C_aug c_k)
  let : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F D.M_hi U.S.OUnr) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
  have : IsDominant (yOrbFactorμ U.G 𝔫 c₀ k) := by
    rw [← yOrbμToMinCompact_toNull U.G 𝔫 c₀ k]; infer_instance
  let π_k : yOrbUnr U 𝔫 o ⟶ C0.scheme.left := yOrbUnrToGlobal U 𝔫 o ≫ yOrbFactorμ U.G 𝔫 c₀ k
  let x_gen := D.section_ (genericPoint (Spec (.of U.S.OUnr)))
  have hx_W : x_gen ∈ D.W := D.hW.range_fromSpec.le ⟨_, rfl⟩
  let : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
  obtain ⟨a, ha_mem⟩ := B0.isOpenCover.exists_mem (π_k x_gen)
  let V_a := B0.opens a
  have : Nonempty V_a := ⟨⟨π_k x_gen, ha_mem⟩⟩
  obtain ⟨s, hs_le, hx_s⟩ := D.hW.exists_basicOpen_le (V := D.W ⊓ π_k ⁻¹ᵁ V_a)
    ⟨x_gen, hx_W, ha_mem⟩ hx_W
  have hs_Va : (yOrbUnr U 𝔫 o).basicOpen s ≤ π_k ⁻¹ᵁ V_a := hs_le.trans inf_le_right
  have hs_W : (yOrbUnr U 𝔫 o).basicOpen s ≤ D.W := (yOrbUnr U 𝔫 o).basicOpen_le s
  have : Nonempty ((yOrbUnr U 𝔫 o).basicOpen s) := ⟨⟨x_gen, hx_s⟩⟩
  have hes_ne : D.evalHom s ≠ 0 := (section_genericPoint_mem_basicOpen_iff D s).mp hx_s
  obtain ⟨-, π₀, -, -, hπ₀_eval⟩ := (isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0)
  obtain ⟨-, π_a, -, -, hπa_eval⟩ := (isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart a
  let r_0a : Γ(C0.scheme.left, V₀) := π₀ (MvPolynomial.X a)
  let r_a0 : Γ(C0.scheme.left, V_a) := π_a (MvPolynomial.X (Sum.inl 0))
  obtain ⟨hV₀, Q_r, -, -, hQr_eq, -⟩ :=
    exists_augNull_section_qSeries_on_tube hg hg_gl2 td k hev r_0a
  let : Nonempty V₀ := hV₀
  let r_pull : Γ(yOrbUnr U 𝔫 o, (yOrbUnr U 𝔫 o).basicOpen s) :=
    π_k.appLE V_a ((yOrbUnr U 𝔫 o).basicOpen s) hs_Va r_a0
  obtain ⟨t, N, hmul_bo⟩ : ∃ (t : Γ(yOrbUnr U 𝔫 o, D.W)) (N : ℕ),
      (yOrbUnr U 𝔫 o).presheaf.map (homOfLE hs_W).op t =
        (yOrbUnr U 𝔫 o).presheaf.map (homOfLE hs_W).op (s ^ N) * r_pull := by
    have hloc := D.hW.isLocalization_basicOpen s
    let : Algebra Γ(yOrbUnr U 𝔫 o, D.W) Γ(yOrbUnr U 𝔫 o, (yOrbUnr U 𝔫 o).basicOpen s) :=
      ((yOrbUnr U 𝔫 o).presheaf.map (homOfLE hs_W).op).hom.toAlgebra
    obtain ⟨⟨t, s_pow⟩, ht_eq⟩ := @IsLocalization.surj _ _ _ _ _ _ hloc r_pull
    obtain ⟨N, hN_eq⟩ : ∃ n : ℕ, s ^ n = (s_pow : Γ(yOrbUnr U 𝔫 o, D.W)) := s_pow.2
    exact ⟨t, N, ht_eq.symm.trans ((mul_comm r_pull _).trans
      (congrArg (fun x ↦ (yOrbUnr U 𝔫 o).presheaf.map (homOfLE hs_W).op x * r_pull) hN_eq.symm))⟩
  -- In `C0.functionField`, `germ r_a0 * germ r_0a = 1`.
  have hB0_ls : B0.IsLinearSystem :=
    (isProjEmbedding_rmAugC0Bundle C0).isLinearSystem
  have hprod_one : (C0.scheme.left.germToFunctionField V_a).hom r_a0 *
      (C0.scheme.left.germToFunctionField V₀).hom r_0a = 1 := by
    let p_η := C0.scheme.left.fromSpecStalk (genericPoint C0.scheme.left)
    have hLa : LandsIn p_η V_a := (landsIn_iff_preimage_eq_top_gen _ _).mpr
      (Scheme.fromSpecStalk_preimage_eq_top (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V_a))
    have hL0 : LandsIn p_η V₀ := (landsIn_iff_preimage_eq_top_gen _ _).mpr
      (Scheme.fromSpecStalk_preimage_eq_top (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V₀))
    rw [← ofSection_fromSpecStalk_genericPoint V_a r_a0,
      ← ofSection_fromSpecStalk_genericPoint V₀ r_0a,
      hπa_eval hLa (MvPolynomial.X (Sum.inl 0)), hπ₀_eval hL0 (MvPolynomial.X a)]
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    have hc := hB0_ls.isHomogeneousCoords_transition hLa
    have hu0 : IsUnit (B0.transition a (Sum.inl 0) C0.scheme.left.functionField p_η) :=
      (hc.landsIn_iff_isUnit (Sum.inl 0)).mp hL0
    rw [hc.transition_eq_mul_inverse hu0 a, Ring.inverse_eq_inv',
      B0.transition_self a _ p_η hLa, one_mul, mul_inv_cancel₀ hu0.ne_zero]
  -- In `K(yOrbUnr)`, `germ t * dom π_k (germ r_0a) = germ s ^ N`.
  have hff_eq : ((yOrbUnr U 𝔫 o).germToFunctionField D.W).hom t *
      (dominantFunctionFieldMap π_k).hom ((C0.scheme.left.germToFunctionField V₀).hom r_0a) =
      ((yOrbUnr U 𝔫 o).germToFunctionField D.W).hom s ^ N := by
    have hres (u : Γ(yOrbUnr U 𝔫 o, D.W)) :
        ((yOrbUnr U 𝔫 o).germToFunctionField ((yOrbUnr U 𝔫 o).basicOpen s)).hom
          ((yOrbUnr U 𝔫 o).presheaf.map (homOfLE hs_W).op u) =
        ((yOrbUnr U 𝔫 o).germToFunctionField D.W).hom u :=
      ConcreteCategory.congr_hom ((yOrbUnr U 𝔫 o).presheaf.germ_res (homOfLE hs_W)
        (genericPoint (yOrbUnr U 𝔫 o)) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _)) u
    have hpull : ((yOrbUnr U 𝔫 o).germToFunctionField ((yOrbUnr U 𝔫 o).basicOpen s)).hom r_pull =
        (dominantFunctionFieldMap π_k).hom ((C0.scheme.left.germToFunctionField V_a).hom r_a0) := by
      have : Nonempty (π_k ⁻¹ᵁ V_a : (yOrbUnr U 𝔫 o).Opens) := ⟨⟨x_gen, ha_mem⟩⟩
      exact (ConcreteCategory.congr_hom ((yOrbUnr U 𝔫 o).presheaf.germ_res (homOfLE hs_Va)
        (genericPoint (yOrbUnr U 𝔫 o)) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _)) _).trans
        (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap π_k V_a).symm r_a0)
    have ht_ff : ((yOrbUnr U 𝔫 o).germToFunctionField D.W).hom t =
        ((yOrbUnr U 𝔫 o).germToFunctionField D.W).hom s ^ N *
          (dominantFunctionFieldMap π_k).hom ((C0.scheme.left.germToFunctionField V_a).hom r_a0) := by
      have h1 := congrArg ((yOrbUnr U 𝔫 o).germToFunctionField ((yOrbUnr U 𝔫 o).basicOpen s)).hom hmul_bo
      rw [map_mul, hres, hres, map_pow, hpull] at h1; exact h1
    rw [ht_ff, mul_assoc, ← map_mul, hprod_one, map_one, mul_one]
  -- Apply `q`-expansion and compare constant terms over `ℂ`.
  obtain ⟨φO, hφO⟩ := exists_complex_embedding_extending_ιO U
  have hφO_inj := oUnr_hom_injective U φO
  have hr0a_q : mapFracFormalQSeriesRing D.M_hi hφO_inj (formalQSeriesFracOfLe hM U.S.OUnr
      (yOrbUnrQExpO U 𝔫 o td ((dominantFunctionFieldMap π_k).hom
        ((C0.scheme.left.germToFunctionField V₀).hom r_0a)))) =
      algebraMap (FormalQSeries F D.M_hi ℂ) _ (formalQSeriesOfLe hM ℂ Q_r) := by
    have hdom_π : (dominantFunctionFieldMap π_k).hom
          ((C0.scheme.left.germToFunctionField V₀).hom r_0a) =
        (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom
          ((dominantFunctionFieldMap (yOrbμToMinCompact U.G 𝔫 c₀ k)).hom
            ((dominantFunctionFieldMap (rmMinCompactAugToNull (U.G.X c_k) (U.G.C_aug c_k))).hom
              ((C0.scheme.left.germToFunctionField V₀).hom r_0a))) := by
      have hfac_eq : yOrbFactorμ U.G 𝔫 c₀ k =
          yOrbμToMinCompact U.G 𝔫 c₀ k ≫ rmMinCompactAugToNull (U.G.X c_k) (U.G.C_aug c_k) :=
        (yOrbμToMinCompact_toNull U.G 𝔫 c₀ k).symm
      have h1 := ConcreteCategory.congr_hom
        (dominantFunctionFieldMap_comp (yOrbUnrToGlobal U 𝔫 o) (yOrbFactorμ U.G 𝔫 c₀ k))
        ((C0.scheme.left.germToFunctionField V₀).hom r_0a)
      dsimp only [π_k]; rw [h1, ConcreteCategory.comp_apply]
      congr 1
      have hcongr : ∀ {f₁ f₂ : yOrbμ U.G 𝔫 c₀ ⟶ C0.scheme.left} [IsDominant f₁] [IsDominant f₂],
          f₁ = f₂ → dominantFunctionFieldMap f₁ = dominantFunctionFieldMap f₂ := by
        rintro f _ _ _ rfl; rfl
      have hde := hcongr hfac_eq
      rw [dominantFunctionFieldMap_comp] at hde
      exact ConcreteCategory.congr_hom hde _
    rw [hdom_π, formalQSeriesFracOfLe_comm_mapFrac hM hφO_inj,
      yOrbUnrQExpO_toMinCompact_mapFrac td k φO hφO,
      ← ConcreteCategory.comp_apply, ψ_Y_to_C_aug_comp_toNull U.G c_k,
      hQr_eq, formalQSeriesFracOfLe_algebraMap]
  have hser_eq : TateCuspData.mapFormalQSeries φO (D.φ t).1.1 * formalQSeriesOfLe hM ℂ Q_r =
      TateCuspData.mapFormalQSeries φO (D.φ s).1.1 ^ N := by
    apply IsFractionRing.injective (FormalQSeries F D.M_hi ℂ) (FractionRing (FormalQSeries F D.M_hi ℂ))
    rw [map_mul, map_pow, ← mapFracFormalQSeriesRing_algebraMap D.M_hi hφO_inj,
      ← mapFracFormalQSeriesRing_algebraMap D.M_hi hφO_inj, hφ t, hφ s, ← hr0a_q]
    rw [← map_mul, ← map_mul, ← map_mul, hff_eq, map_pow, map_pow, map_pow]
  have hcc := congrArg FormalQSeries.constCoeffHom hser_eq
  rw [map_mul, map_pow] at hcc
  have hcc_s : FormalQSeries.constCoeffHom (TateCuspData.mapFormalQSeries φO (D.φ s).1.1) ≠ 0 :=
    (map_ne_zero_iff φO hφO_inj).mpr hes_ne
  have hcc_t : FormalQSeries.constCoeffHom (TateCuspData.mapFormalQSeries φO (D.φ t).1.1) ≠ 0 :=
    left_ne_zero_of_mul (hcc.symm ▸ pow_ne_zero N hcc_s)
  have het_ne : D.evalHom t ≠ 0 := fun h0 ↦ hcc_t (by change φO (D.evalHom t) = 0; rw [h0, map_zero])
  have hx_t : x_gen ∈ (yOrbUnr U 𝔫 o).basicOpen t :=
    (section_genericPoint_mem_basicOpen_iff D t).mpr het_ne
  have hx_rpull : x_gen ∈ (yOrbUnr U 𝔫 o).basicOpen r_pull := by
    have h1 : x_gen ∈ (yOrbUnr U 𝔫 o).basicOpen
        ((yOrbUnr U 𝔫 o).presheaf.map (homOfLE hs_W).op t) := by
      rw [Scheme.basicOpen_res]; exact ⟨hx_s, hx_t⟩
    rw [hmul_bo, Scheme.basicOpen_mul] at h1
    exact h1.2
  have hπx_ra0 : π_k x_gen ∈ C0.scheme.left.basicOpen r_a0 := by
    change x_gen ∈ (yOrbUnr U 𝔫 o).basicOpen (π_k.appLE V_a _ hs_Va r_a0) at hx_rpull
    rw [Scheme.Hom.appLE, ConcreteCategory.comp_apply, Scheme.basicOpen_res,
      ← Scheme.Hom.preimage_basicOpen] at hx_rpull
    exact hx_rpull.2
  let K := C0.scheme.left.residueField (π_k x_gen)
  let p_x : Spec K ⟶ C0.scheme.left := C0.scheme.left.fromSpecResidueField (π_k x_gen)
  have hp_a : LandsIn p_x V_a := fun s₀ _ ↦ by
    change p_x s₀ ∈ V_a; rwa [Scheme.fromSpecResidueField_apply]
  have hne_tr : B0.transition a (Sum.inl 0) K p_x ≠ 0 := by
    have hne := ofSection_fromSpecResidueField_ne_zero r_a0 hπx_ra0
    change ofSection (π_a (MvPolynomial.X (Sum.inl 0))) K p_x ≠ 0 at hne
    rwa [hπa_eval hp_a (MvPolynomial.X (Sum.inl 0)), MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X] at hne
  have hp_0 : LandsIn p_x V₀ :=
    ((hB0_ls.isHomogeneousCoords_transition hp_a).landsIn_iff_isUnit (Sum.inl 0)).mpr hne_tr.isUnit
  obtain ⟨s₀⟩ := (inferInstance : Nonempty (Spec K))
  have hmem0 : p_x s₀ ∈ V₀ := hp_0 (Set.mem_univ s₀)
  rwa [Scheme.fromSpecResidueField_apply] at hmem0

/-- Closed-point landing: combines `orbitChart_section_genericPoint_mem_inl0` with
`yOrbμ_forall_not_mem_cuspLocus_of_exists` and `augCuspCharLocus_mem_chart_inl0_of_specializes`. -/
theorem orbitChart_closedPoint_mem_inl0 (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {o : OrbitIndex 𝔫}
    [IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr]
    (D : FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    {g : GL (Fin 2) F} (hg_gl2 : g ∈ GL2Plus F)
    {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp)
    (hM : (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ D.M_hi)
    (hφ : ChartOrbQExpCompatProp U 𝔫 o D td hM)
    (hsec_cusp : ∃ j₁ : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫,
      (D.section_ ≫ yOrbUnrToGlobal U 𝔫 o ≫ yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 o) j₁)
        (genericPoint (Spec (.of U.S.OUnr))) ∈
        rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j₁.2)))
    (k : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hev : IsEvenCuspMat P (orbitClass 𝔫 (orbitBaseClass 𝔫 o) k.2)
      (orbitElem U.G 𝔫 (orbitBaseClass 𝔫 o) k.1 k.2 * g)) :
    (yOrbUnrToGlobal U 𝔫 o ≫ yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 o) k) D.c ∈
      (rmAugC0Bundle (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) k.2))).opens (Sum.inl 0) := by
  let c₀ := orbitBaseClass 𝔫 o
  let c_k := orbitClass 𝔫 c₀ k.2
  let η := genericPoint (Spec (.of U.S.OUnr))
  have h0_gen := orbitChart_section_genericPoint_mem_inl0 hg D hg_gl2 td hM hφ k hev
  obtain ⟨j₁, hj₁⟩ := hsec_cusp
  have hcusp_k : yOrbFactorμ U.G 𝔫 c₀ k (yOrbUnrToGlobal U 𝔫 o (D.section_ η)) ∈
      rmAugCuspLocus (U.G.C0_aug c_k) := by
    by_contra hnot
    exact yOrbμ_forall_not_mem_cuspLocus_of_exists U.G 𝔫 c₀ _ k hnot j₁ hj₁
  have hsp : ((U.G.C0_aug c_k).proj ()).left
        (yOrbFactorμ U.G 𝔫 c₀ k (yOrbUnrToGlobal U 𝔫 o (D.section_ η))) ⤳
      ((U.G.C0_aug c_k).proj ()).left
        (yOrbFactorμ U.G 𝔫 c₀ k (yOrbUnrToGlobal U 𝔫 o D.c)) := by
    let p0 : Spec (.of U.S.OUnr) := closedPoint U.S.OUnr
    have h1 : D.section_ η ⤳ D.section_ p0 := (genericPoint_specializes p0).map D.section_.continuous
    rw [show D.section_ p0 = D.c from D.section_closedPoint] at h1
    exact (((h1.map (yOrbUnrToGlobal U 𝔫 o).continuous).map
      (yOrbFactorμ U.G 𝔫 c₀ k).continuous).map ((U.G.C0_aug c_k).proj ()).left.continuous)
  exact augCuspCharLocus_mem_chart_inl0_of_specializes hcusp_k hsp h0_gen

end ChartLanding

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
