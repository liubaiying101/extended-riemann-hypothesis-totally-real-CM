module

public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TameOrbitMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameFunctionFieldIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitTwistedQExpDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.GluedMinorOverlap
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.ComplexEmbedding
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.CuspTubeFourier
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspGauss
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.QExpAnalyticMatch
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.Spec
import Lib.HilbertModularForms.Geometry.Engine.RMConcreteSheetCover
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.CuspTubeMatch
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even-Cusp Chart Landing in `D₊(Sum.inl 0)`

1. `preimage_rmAugC0Bundle_inl_eq_rmThetaOpen`: `rmAugNullMapToC0 ⁻¹ᵁ D₊(inl m₀) = rmThetaOpen X m₀`.
2. `ψ_Y_to_C_aug_comp_toNull`: compatibility of `ψ_Y_to_C_aug` with `rmMinCompactAugToNull` and
   `rmAugProjNull`.
3. `exists_augNull_section_qSeries_on_tube`: at any even cusp `γ = orbitElem k * g`, every section
   `b ∈ Γ(C0_aug, D₊(inl 0))` is bounded along `atImInfty` and expands into a convergent `q`-series
   on a cusp tube matching `td.qExpO (kAugToTwistedField k (dom rmAugProjNull (germ b)))`.
4. `orbitChart_section_genericPoint_mem_inl0` & `orbitChart_closedPoint_mem_inl0`: for any chart
   `D` satisfying `ChartOrbQExpCompatProp` and any even-cusp factor `k`, both `π_k (D.section_ η)`
   and (given cusp-locus membership on some factor) `π_k D.c` lie in `D₊(inl 0)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits
  NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn New.LineBundle
open scoped nonZeroDivisors NumberField Topology Asymptotics

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section AugNullChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `rmAugNullMapToC0 X C0 ⁻¹ᵁ (rmAugC0Bundle C0).opens (Sum.inl m₀) = rmThetaOpen X m₀`. -/
theorem preimage_rmAugC0Bundle_inl_eq_rmThetaOpen
    {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice (P.t cl) p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {i : ℕ} [Finite (RMLevelIndex (P.t cl) e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (C0 : RMAugNullClosure (P.t cl) he hn hr hr1 ιO)
    (m₀ : RMLevelIndex (P.t cl) e (r * r * n)) :
    rmAugNullMapToC0 X C0 ⁻¹ᵁ (rmAugC0Bundle C0).opens (Sum.inl m₀) = rmThetaOpen X m₀ := by
  let T := RMLevelIndex (P.t cl) e (r * r * n)
  let L₀ := (levelCoordBundle C 0).pull X.U_ab.ι
  apply SetLike.ext; intro z
  let K : Type := IsLocalRing.ResidueField (X.U_ab.toScheme.presheaf.stalk z)
  let p : Spec (.of K) ⟶ X.U_ab.toScheme := X.U_ab.toScheme.fromSpecResidueField z
  let x₀ : Spec (.of K) := IsLocalRing.closedPoint K
  have hpz : p x₀ = z := Scheme.fromSpecResidueField_apply z _
  have hL₀ : L₀.IsLinearSystem :=
    (isLinearSystem_rmLevelCoordBundle (P.t cl) he hn hr hr1 i ιO C 0).pull _
  obtain ⟨k, hpk⟩ := L₀.exists_landsIn p
  have h_coords := IsHomogeneousCoords.pull_iff.1 (rmAugNullMap_isHomogeneousCoords X k (.of K) p hpk)
  have hL₀_coords := hL₀.isHomogeneousCoords_transition hpk
  have h1 : z ∈ rmAugNullMapToC0 X C0 ⁻¹ᵁ (rmAugC0Bundle C0).opens (Sum.inl m₀) ↔
      LandsIn ((p ≫ rmAugNullMap X) ≫ prod.fst)
        ((ProjSpace.hyperplaneBundle (T ⊕ Unit)).opens (Sum.inl m₀)) := by
    rw [landsIn_iff_mem]
    change (prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ _)
        ((C0.proj ()).left (rmAugNullMapToC0 X C0 z)) ∈
        (ProjSpace.hyperplaneBundle (T ⊕ Unit)).opens (Sum.inl m₀) ↔
      (prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ _)
        ((p ≫ rmAugNullMap X) x₀) ∈
        (ProjSpace.hyperplaneBundle (T ⊕ Unit)).opens (Sum.inl m₀)
    rw [← Scheme.Hom.comp_apply (rmAugNullMapToC0 X C0) (C0.proj ()).left,
      rmAugNullMapToC0_comp_proj, Scheme.Hom.comp_apply, hpz]
  have h2 : z ∈ rmThetaOpen X m₀ ↔ LandsIn p (L₀.opens m₀) := by
    rw [landsIn_iff_mem, hpz]; rfl
  rw [h1, h2, h_coords.landsIn_iff_isUnit (Sum.inl m₀), hL₀_coords.landsIn_iff_isUnit m₀]
  dsimp only
  rw [isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  exact pow_ne_zero_iff (by positivity)

variable {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma ψ_Y_to_C_aug_comp_toNull (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.C0_aug c).scheme.left := isIntegral_C0_aug M c
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : AlgebraicGeometry.IsIntegral (M.C_aug c).scheme.left := isIntegral_C_aug_glob M c
    letI : IsDominant (rmMinCompactAugToNull (M.X c) (M.C_aug c)) :=
      (rmAugMinCompactData (M.X c) (M.C_aug c)).isDominant_toLo
    letI : IsDominant (rmAugProjNull (M.C_aug c)).left := isDominant_rmAugProjNull (M.C_aug c)
    dominantFunctionFieldMap (rmMinCompactAugToNull (M.X c) (M.C_aug c)) ≫ ψ_Y_to_C_aug M c =
      dominantFunctionFieldMap (rmAugProjNull (M.C_aug c)).left := by
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : AlgebraicGeometry.IsIntegral (M.C0_aug c).scheme.left := isIntegral_C0_aug M c
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : AlgebraicGeometry.IsIntegral (M.C_aug c).scheme.left := isIntegral_C_aug_glob M c
  have : IsDominant (rmMinCompactAugToNull (M.X c) (M.C_aug c)) :=
    (rmAugMinCompactData (M.X c) (M.C_aug c)).isDominant_toLo
  have : IsDominant (rmAugProjNull (M.C_aug c)).left := isDominant_rmAugProjNull (M.C_aug c)
  let Z := (M.C0_aug c).scheme.left
  let f₁ := dominantFunctionFieldMap (rmMinCompactAugToNull (M.X c) (M.C_aug c)) ≫ ψ_Y_to_C_aug M c
  let f₂ := dominantFunctionFieldMap (rmAugProjNull (M.C_aug c)).left
  have hsp : Spec.map f₁ ≫ Z.fromSpecStalk (genericPoint Z) =
      Spec.map f₂ ≫ Z.fromSpecStalk (genericPoint Z) := by
    dsimp only [f₁, f₂]
    rw [Spec.map_comp, Category.assoc,
      specMap_dominantFunctionFieldMap_comp_fromSpecStalk (rmMinCompactAugToNull (M.X c) (M.C_aug c)),
      ← Category.assoc, ψ_Y_to_C_aug_spec M c]
    exact ((rmAugMinCompactData (M.X c) (M.C_aug c)).genMap.toNormalization_fromNormalization).trans
      (specMap_dominantFunctionFieldMap_comp_fromSpecStalk (rmAugProjNull (M.C_aug c)).left).symm
  obtain ⟨W, hW, hηW, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : Z.Opens))
    (Set.mem_univ (genericPoint Z))
  let : Nonempty W := ⟨⟨genericPoint Z, hηW⟩⟩
  let : Algebra Γ(Z, W) Z.functionField := (Z.germToFunctionField W).hom.toAlgebra
  have : IsFractionRing Γ(Z, W) Z.functionField := functionField_isFractionRing_of_isAffineOpen Z W hW
  have hpre : Z.fromSpecStalk (genericPoint Z) ⁻¹ᵁ W = ⊤ := Scheme.fromSpecStalk_preimage_eq_top hηW
  apply CommRingCat.hom_ext
  refine IsFractionRing.ringHom_ext (A := Γ(Z, W)) fun s ↦ ?_
  have hcomp_app (f : Z.functionField ⟶ (M.C_aug c).scheme.left.functionField) :
      (Spec.map f ≫ Z.fromSpecStalk (genericPoint Z)).appLE W ⊤
        (by rw [Scheme.Hom.comp_preimage, hpre, Scheme.Hom.preimage_top]) ≫
        (Scheme.ΓSpecIso _).hom = Z.germToFunctionField W ≫ f := by
    rw [← Scheme.Hom.appLE_comp_appLE (Spec.map f) _ W ⊤ ⊤ hpre.ge le_top, Category.assoc]
    have h1 : (Z.fromSpecStalk (genericPoint Z)).appLE W ⊤ hpre.ge =
        Z.germToFunctionField W ≫ (Scheme.ΓSpecIso Z.functionField).inv := by
      change _ ≫ (Spec _).presheaf.map _ = _
      rw [Scheme.fromSpecStalk_app hηW, Category.assoc, Category.assoc, ← Functor.map_comp, ← op_comp]; rfl
    have h2 : (Spec.map f).appLE ⊤ ⊤ le_top ≫ (Scheme.ΓSpecIso _).hom =
        (Scheme.ΓSpecIso Z.functionField).hom ≫ f := by
      simp only [Scheme.Hom.appLE]; exact (Category.id_comp _).trans (Scheme.ΓSpecIso_naturality f)
    rw [h2, h1, Category.assoc, ← Category.assoc (Scheme.ΓSpecIso _).inv, Iso.inv_hom_id, Category.id_comp]
  have hmor : Z.germToFunctionField W ≫ f₁ = Z.germToFunctionField W ≫ f₂ := by
    rw [← hcomp_app f₁, ← hcomp_app f₂]; congr 2
  exact ConcreteCategory.congr_hom hmor s

lemma augNull_coord_isHolomorphic (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F)
    (a : RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1) ⊕ Unit) :
    IsHolomorphic (fun τ ↦ rmAugNullCoords (P.t c) (M.e c) 1 (M.r c) τ a) := by
  cases a with
  | inl s => exact (rmLevelThetaCoord_zero_isHolomorphic (P.t c) (M.he c) one_ne_zero s).pow _
  | inr _ =>
    exact fun z hz ↦
      (analyticAt_rmAugE0 (P.t c) (M.he c) odd_one (M.hr c) hz).differentiableAt.differentiableWithinAt

lemma augC0_point_isHomogeneousCoords (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F)
    (τ : HilbertHalfSpace F) :
    (rmAugC0Bundle (M.C0_aug c)).IsHomogeneousCoords ((M.C0_aug c).point τ).left
      (rmAugNullCoords (P.t c) (M.e c) 1 (M.r c) τ) := by
  have hr1 : 1 < M.r c := by have := M.hr3 c; omega
  dsimp only [rmAugC0Bundle]
  rw [IsHomogeneousCoords.pull_iff, ← Over.comp_left, (M.C0_aug c).point_comp_proj]
  exact rmAugNullCoordPoint_isHomogeneousCoords (P.t c) (M.he c) odd_one (M.hr c) hr1 M.ιO τ

lemma augNull_section_tendsto_of_evenCusp (hg : 2 ≤ Module.finrank ℚ F)
    (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P c γ)
    (b : Γ((M.C0_aug c).scheme.left, (rmAugC0Bundle (M.C0_aug c)).opens (Sum.inl 0))) :
    ∃ (L : ℂ) (Y₀ : ℝ), 0 ≤ Y₀ ∧
      (∀ τ : HilbertHalfSpace F, (∀ w, Y₀ < (τ w).im) →
        LandsIn ((M.C0_aug c).point (γ • τ)).left
          ((rmAugC0Bundle (M.C0_aug c)).opens (Sum.inl 0))) ∧
      DifferentiableOn ℂ
        (fun z : InfinitePlace F → ℂ ↦
          ofSection b (.of ℂ)
            ((M.C0_aug c).point (γ • fun w ↦ UpperHalfPlane.ofComplex (z w))).left)
        (cuspTubeSet F Y₀) ∧
      Tendsto (fun τ : HilbertHalfSpace F ↦ ofSection b (.of ℂ) ((M.C0_aug c).point (γ • τ)).left)
        (atImInfty (F := F)) (𝓝 L) := by
  classical
  have hr1 : 1 < M.r c := by have := M.hr3 c; omega
  have hγ_pos : γ ∈ GL2Plus F := hγ.1
  let w0 : ℤ := ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)
  obtain ⟨L0, hL0_ne, hlim0⟩ := exists_slash_augNull_inl0_tendsto_ne_zero (M.he c) (M.hr c) hγ
  obtain ⟨v, -, hlimv⟩ := exists_augNull_slash_limit hg P c (M.he c) odd_one (M.hr c) hr1 hγ_pos
  have : (atImInfty (F := F)).NeBot := ⟨fun h ↦ by
    obtain ⟨Y, hY, hP⟩ := exists_tube_of_eventually_atImInfty (P := fun _ ↦ False)
      (by rw [h]; exact Filter.eventually_bot)
    let τw : HilbertHalfSpace F := fun _ ↦ UpperHalfPlane.ofComplex (((Y + 1 : ℝ) : ℂ) * Complex.I)
    exact hP τw fun _ ↦ by
      change Y < (UpperHalfPlane.ofComplex (((Y + 1 : ℝ) : ℂ) * Complex.I) : ℂ).im
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp; linarith)]; simp⟩
  have hv0 : v (Sum.inl 0) = L0 := tendsto_nhds_unique (hlimv (Sum.inl 0)) hlim0
  have hv0_ne : v (Sum.inl 0) ≠ 0 := hv0.symm ▸ hL0_ne
  obtain ⟨Y₀, hY₀, hθ_ne⟩ :=
    exists_tube_of_eventually_atImInfty (eventually_theta0_ne_zero_of_evenCusp (M.he c) (M.hr c) hγ)
  have hc0_ne (τ : HilbertHalfSpace F) (hτ : ∀ w, Y₀ < (τ w).im) :
      rmAugNullCoords (P.t c) (M.e c) 1 (M.r c) (γ • τ) (Sum.inl 0) ≠ 0 :=
    pow_ne_zero _ (hθ_ne τ hτ)
  have hlands (τ : HilbertHalfSpace F) (hτ : ∀ w, Y₀ < (τ w).im) :
      LandsIn ((M.C0_aug c).point (γ • τ)).left
        ((rmAugC0Bundle (M.C0_aug c)).opens (Sum.inl 0)) :=
    ((augC0_point_isHomogeneousCoords M c (γ • τ)).landsIn_iff_isUnit (Sum.inl 0)).mpr
      (hc0_ne τ hτ).isUnit
  obtain ⟨-, π₀, hπ₀_surj, -, hπ₀_eval⟩ :=
    (isProjEmbedding_rmAugC0Bundle (M.C0_aug c)).exists_affine_chart (Sum.inl 0)
  obtain ⟨Q, rfl⟩ := hπ₀_surj b
  let ratio (a) (τ : HilbertHalfSpace F) : ℂ :=
    rmAugNullCoords (P.t c) (M.e c) 1 (M.r c) (γ • τ) a /
      rmAugNullCoords (P.t c) (M.e c) 1 (M.r c) (γ • τ) (Sum.inl 0)
  have heval (τ : HilbertHalfSpace F) (hτ : ∀ w, Y₀ < (τ w).im) :
      ofSection (π₀ Q) (.of ℂ) ((M.C0_aug c).point (γ • τ)).left =
        MvPolynomial.eval₂ M.ιO (fun a ↦ ratio a τ) Q := by
    have hbase : CommRingCat.Hom.hom
        (Spec.preimage (((M.C0_aug c).point (γ • τ)).left ≫ (M.C0_aug c).scheme.hom)) = M.ιO := by
      rw [Over.w ((M.C0_aug c).point (γ • τ))]
      change CommRingCat.Hom.hom (Spec.preimage (Spec.map (CommRingCat.ofHom M.ιO))) = M.ιO
      rw [Spec.preimage_map]; rfl
    rw [hπ₀_eval (hlands τ hτ) Q, hbase, MvPolynomial.coe_eval₂Hom]
    refine congrArg (fun f ↦ MvPolynomial.eval₂ M.ιO f Q) (funext fun a ↦ ?_)
    rw [(augC0_point_isHomogeneousCoords M c (γ • τ)).transition_eq_mul_inverse
        (hc0_ne τ hτ).isUnit a, Ring.inverse_eq_inv', ← div_eq_mul_inv]
  have hrat_lim (a) : Tendsto (ratio a) (atImInfty (F := F)) (𝓝 (v a / v (Sum.inl 0))) := by
    refine ((hlimv a).div (hlimv (Sum.inl 0)) hv0_ne).congr fun τ ↦ ?_
    dsimp only [slash, ratio]
    have haf : automorphyFactor w0 γ τ ≠ 0 :=
      mul_ne_zero (by
        rw [detNormFactor, Complex.ofReal_ne_zero]
        exact (Real.rpow_pos_of_pos (abs_pos.mpr (Rat.cast_ne_zero.mpr
          ((Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr γ.det.ne_zero))) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun w _ ↦ zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _))
    exact mul_div_mul_left _ _ haf
  refine ⟨MvPolynomial.eval₂ M.ιO (fun a ↦ v a / v (Sum.inl 0)) Q, Y₀, hY₀, hlands, ?_, ?_⟩
  · let toH (z : InfinitePlace F → ℂ) : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    let mob (z : InfinitePlace F → ℂ) (w : InfinitePlace F) : ℂ := ((γ • toH z) w : ℂ)
    have hmob_diff : DifferentiableOn ℂ mob (halfSpaceSet F) := fun z hz ↦
      (analyticAt_gl2Plus_mobius hγ_pos hz).differentiableAt.differentiableWithinAt
    have hcoord_diff (a) : DifferentiableOn ℂ
        (fun z ↦ rmAugNullCoords (P.t c) (M.e c) 1 (M.r c) (γ • toH z) a) (cuspTubeSet F Y₀) := by
      refine (((augNull_coord_isHolomorphic M c a).comp hmob_diff
        (fun z _ w ↦ ((γ • toH z) w).im_pos)).mono (cuspTubeSet_subset_halfSpaceSet hY₀)).congr ?_
      intro z _
      have hof : toH (mob z) = γ • toH z :=
        funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos ((γ • toH z) w).im_pos
      dsimp only [Function.comp_apply, toH] at hof ⊢; rw [hof]
    have hrat_diff (a) : DifferentiableOn ℂ (fun z ↦ ratio a (toH z)) (cuspTubeSet F Y₀) := by
      have hinv : DifferentiableOn ℂ
          (fun z ↦ (rmAugNullCoords (P.t c) (M.e c) 1 (M.r c) (γ • toH z) (Sum.inl 0))⁻¹)
          (cuspTubeSet F Y₀) :=
        (hcoord_diff (Sum.inl 0)).inv fun z hz ↦ hc0_ne (toH z) fun w ↦ by
          change Y₀ < (UpperHalfPlane.ofComplex (z w) : ℂ).im
          rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hY₀.trans_lt (hz w))]; exact hz w
      exact ((hcoord_diff a).mul hinv).congr fun z _ ↦ div_eq_mul_inv _ _
    have hpoly_diff : DifferentiableOn ℂ
        (fun z ↦ MvPolynomial.eval₂ M.ιO (fun a ↦ ratio a (toH z)) Q) (cuspTubeSet F Y₀) := by
      simp_rw [MvPolynomial.eval₂_eq]
      refine DifferentiableOn.fun_sum fun m _ ↦ ?_
      have hp (s : Finset _) : DifferentiableOn ℂ (fun z ↦ ∏ a ∈ s, ratio a (toH z) ^ m a) (cuspTubeSet F Y₀) :=
        Finset.induction_on s (by simp) fun a s ha ih ↦ by
          simp_rw [Finset.prod_insert ha]; exact ((hrat_diff a).pow (m a)).mul ih
      exact (hp m.support).const_mul _
    refine hpoly_diff.congr fun z hz ↦ heval (toH z) fun w ↦ ?_
    change Y₀ < (UpperHalfPlane.ofComplex (z w) : ℂ).im
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hY₀.trans_lt (hz w))]; exact hz w
  · have hpoly_lim : Tendsto (fun τ ↦ MvPolynomial.eval₂ M.ιO (fun a ↦ ratio a τ) Q)
        (atImInfty (F := F)) (𝓝 (MvPolynomial.eval₂ M.ιO (fun a ↦ v a / v (Sum.inl 0)) Q)) := by
      have htsum {α : Type} (s : Finset α) (f : α → HilbertHalfSpace F → ℂ) (l : α → ℂ)
          (hf : ∀ a ∈ s, Tendsto (f a) atImInfty (𝓝 (l a))) :
          Tendsto (fun τ ↦ ∑ a ∈ s, f a τ) atImInfty (𝓝 (∑ a ∈ s, l a)) := by
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hf a (Finset.mem_insert_self a s)).add (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
      have htprod {α : Type} (s : Finset α) (f : α → HilbertHalfSpace F → ℂ) (l : α → ℂ)
          (hf : ∀ a ∈ s, Tendsto (f a) atImInfty (𝓝 (l a))) :
          Tendsto (fun τ ↦ ∏ a ∈ s, f a τ) atImInfty (𝓝 (∏ a ∈ s, l a)) := by
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact (hf a (Finset.mem_insert_self a s)).mul (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
      simp_rw [MvPolynomial.eval₂_eq]
      exact htsum Q.support _ _ fun (m : _ →₀ ℕ) _ ↦
        (htprod m.support _ _ fun a _ ↦ (hrat_lim a).pow (m a)).const_mul _
    exact hpoly_lim.congr' ((eventually_atImInfty_of_tube heval).mono fun _ h ↦ h.symm)

theorem exists_augNull_section_qSeries_on_tube (hg : 2 ≤ Module.finrank ℚ F)
    {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F}
    {g : GL (Fin 2) F} (hg_gl2 : g ∈ GL2Plus F) {cp : OrbitCuspParams M 𝔫 c₀ g}
    (td : OrbitTwistedQExpData M 𝔫 c₀ cp) (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    (hev : IsEvenCuspMat P (orbitClass 𝔫 c₀ k.2) (orbitElem M 𝔫 c₀ k.1 k.2 * g))
    (b : Γ((M.C0_aug (orbitClass 𝔫 c₀ k.2)).scheme.left,
      (rmAugC0Bundle (M.C0_aug (orbitClass 𝔫 c₀ k.2))).opens (Sum.inl 0))) :
    let c_k := orbitClass 𝔫 c₀ k.2
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.C0_aug c_k).scheme.left := isIntegral_C0_aug M c_k
    letI : AlgebraicGeometry.IsIntegral (M.C_aug c_k).scheme.left := isIntegral_C_aug_glob M c_k
    letI : IsDominant (rmAugProjNull (M.C_aug c_k)).left := isDominant_rmAugProjNull (M.C_aug c_k)
    letI : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
    let V₀ := (rmAugC0Bundle (M.C0_aug c_k)).opens (Sum.inl 0)
    ∃ (_hV₀ : Nonempty V₀) (Q : FormalQSeries F cp.M_big ℂ) (Y₀ : ℝ),
      0 ≤ Y₀ ∧
      mapFracFormalQSeriesRing cp.M_big M.hιO
        (td.qExpO (kAugToTwistedField M 𝔫 c₀ k
          ((dominantFunctionFieldMap (rmAugProjNull (M.C_aug c_k)).left).hom
            (((M.C0_aug c_k).scheme.left.germToFunctionField V₀).hom b)))) =
        algebraMap (FormalQSeries F cp.M_big ℂ) _ Q ∧
      ∀ τ : HilbertHalfSpace F, (∀ w, Y₀ < (τ w).im) →
        QSeriesEvalP3 Q τ
          (ofSection b (.of ℂ) ((M.C0_aug c_k).point ((orbitElem M 𝔫 c₀ k.1 k.2 * g) • τ)).left) := by
  intro c_k
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : AlgebraicGeometry.IsIntegral (M.C0_aug c_k).scheme.left := isIntegral_C0_aug M c_k
  let : AlgebraicGeometry.IsIntegral (M.C_aug c_k).scheme.left := isIntegral_C_aug_glob M c_k
  have : IsDominant (rmAugProjNull (M.C_aug c_k)).left := isDominant_rmAugProjNull (M.C_aug c_k)
  let : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let γ := orbitElem M 𝔫 c₀ k.1 k.2 * g
  let V₀ := (rmAugC0Bundle (M.C0_aug c_k)).opens (Sum.inl 0)
  obtain ⟨L, Y₀, hY₀, hlands, hdiff, hlim⟩ := augNull_section_tendsto_of_evenCusp hg M c_k hev b
  let τ_wit : HilbertHalfSpace F := fun _ ↦ UpperHalfPlane.ofComplex (((Y₀ + 1 : ℝ) : ℂ) * Complex.I)
  have hτ_wit : ∀ w, Y₀ < (τ_wit w).im := fun w ↦ by
    change Y₀ < (UpperHalfPlane.ofComplex (((Y₀ + 1 : ℝ) : ℂ) * Complex.I) : ℂ).im
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp; linarith)]; simp
  have hV₀ : Nonempty V₀ := ⟨⟨_, hlands τ_wit hτ_wit (Set.mem_univ (closedPoint ℂ))⟩⟩
  let W_U := (rmAugProjNull (M.C_aug c_k)).left ⁻¹ᵁ V₀
  have hcomp_pt (τ : HilbertHalfSpace F) :
      ((M.C_aug c_k).point (γ • τ)).left ≫ (rmAugProjNull (M.C_aug c_k)).left =
        ((M.C0_aug c_k).point (γ • τ)).left :=
    congrArg Over.Hom.left (rmAugProjNull_comp_point (M.C_aug c_k) (γ • τ))
  have hWU_l (τ : HilbertHalfSpace F) (hτ : ∀ w, Y₀ < (τ w).im) :
      LandsIn ((M.C_aug c_k).point (γ • τ)).left W_U := fun pt _ ↦ by
    show (rmAugProjNull (M.C_aug c_k)).left (((M.C_aug c_k).point (γ • τ)).left pt) ∈ V₀
    rw [← Scheme.Hom.comp_apply, hcomp_pt τ]; exact hlands τ hτ trivial
  have : Nonempty W_U := ⟨⟨_, hWU_l τ_wit hτ_wit (Set.mem_univ (closedPoint ℂ))⟩⟩
  let x := (rmAugProjNull (M.C_aug c_k)).left.app V₀ b
  let f := (dominantFunctionFieldMap (rmAugProjNull (M.C_aug c_k)).left).hom
    (((M.C0_aug c_k).scheme.left.germToFunctionField V₀).hom b)
  have hxf : ((M.C_aug c_k).scheme.left.germToFunctionField W_U).hom x = f :=
    (ConcreteCategory.congr_hom
      (germToFunctionField_comp_dominantFunctionFieldMap (rmAugProjNull (M.C_aug c_k)).left V₀) b).symm
  obtain ⟨N, D, fN, fD, hD_ne, hN_c, hD_c, hq_eq, hev_pt⟩ :=
    exists_cleared_denom_qExp_of_augLevel td k f
  obtain ⟨H, z₀, hz₀, hHz₀, hH_an, hH_iff⟩ := exists_hol_detector_W_K1 td.qd.ch hg_gl2
  let toH (z : InfinitePlace F → ℂ) : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
  let Ffn (τ : HilbertHalfSpace F) : ℂ := ofSection b (.of ℂ) ((M.C0_aug c_k).point (γ • τ)).left
  have hG_diff : DifferentiableOn ℂ (fun z ↦ fD (toH z) * Ffn (toH z) - fN (toH z))
      (cuspTubeSet F Y₀) :=
    (((differentiableOn_of_isConvergentQSeries hD_c).mono (cuspTubeSet_subset_halfSpaceSet hY₀)).mul
      hdiff).sub
      ((differentiableOn_of_isConvergentQSeries hN_c).mono (cuspTubeSet_subset_halfSpaceSet hY₀))
  have heq_tube (τ : HilbertHalfSpace F) (hτ : ∀ w, Y₀ < (τ w).im) : fD τ * Ffn τ = fN τ := by
    have h0 := eqOn_tube_of_ne_zero_differentiableOn hY₀ hH_an.differentiableOn hz₀ hHz₀ hG_diff
      (fun z hz hHz ↦ by
        have hcoe : (fun w ↦ (toH z w : ℂ)) = z :=
          funext fun w ↦ congrArg UpperHalfPlane.coe
            (UpperHalfPlane.ofComplex_apply_of_im_pos (hY₀.trans_lt (hz w)))
        have hτz : ∀ w, Y₀ < (toH z w).im := fun w ↦ by
          change Y₀ < (toH z w : ℂ).im; rw [congrFun hcoe w]; exact hz w
        have hK1 := (hH_iff (toH z)).mp (by rwa [hcoe])
        have hpt := hev_pt W_U x hxf (toH z) hK1 (hWU_l (toH z) hτz)
        have hsec_ev : ofSection x (.of ℂ) ((M.C_aug c_k).point (γ • toH z)).left = Ffn (toH z) := by
          have hx' : (rmAugProjNull (M.C_aug c_k)).left.appLE V₀ W_U le_rfl b = x := by
            change ((rmAugProjNull (M.C_aug c_k)).left.app V₀ ≫
              (M.C_aug c_k).scheme.left.presheaf.map (𝟙 _)) b = x
            rw [CategoryTheory.Functor.map_id, Category.comp_id]
          exact (hx' ▸ ofSection_appLE _ le_rfl b (hWU_l (toH z) hτz)).trans
            (by dsimp only [Ffn]; rw [hcomp_pt])
        exact sub_eq_zero.mpr (by rwa [← hsec_ev]))
      (fun w ↦ (τ w : ℂ)) hτ
    have hof : toH (fun w ↦ (τ w : ℂ)) = τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    exact sub_eq_zero.mp (by simpa only [hof] using h0)
  have hbdd : Ffn =O[atImInfty] fun _ ↦ (1 : ℂ) :=
    Asymptotics.IsBigO.of_bound (‖L‖ + 1) <|
      (Metric.tendsto_nhds.mp hlim 1 zero_lt_one).mono fun τ hτ ↦ by
        rw [dist_eq_norm] at hτ
        rw [norm_one, mul_one]
        calc ‖Ffn τ‖ = ‖(Ffn τ - L) + L‖ := by ring_nf
          _ ≤ ‖Ffn τ - L‖ + ‖L‖ := norm_add_le _ _
          _ ≤ ‖L‖ + 1 := by linarith
  obtain ⟨Q, hDQ, hQ_ev⟩ := exists_qSeries_of_cleared_denom_on_tube hY₀ hD_ne hD_c hN_c hdiff hbdd heq_tube
  refine ⟨hV₀, Q, Y₀, hY₀, ?_, hQ_ev⟩
  rw [hq_eq, ← hDQ, map_mul, mul_div_cancel_left₀ _
    ((map_ne_zero_iff _ (IsFractionRing.injective (FormalQSeries F cp.M_big ℂ) _)).mpr hD_ne)]

end AugNullChart

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
