module

public import Lib.AlgebraicGeometry.Neron.Existence.InvariantDiffForm
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes
import TauCeti.AlgebraicGeometry.SpecialFiber.Components
import TauCeti.AlgebraicGeometry.SpecialFiber.Subscheme
import TauCeti.CategoryTheory.Comma.Over

/-! # Jacobian Matrix and Order Monotonicity Helpers (BLR §4.3 Lemma 1) -/
@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry IsLocalRing TopologicalSpace Order
open TauCeti.AlgebraicGeometry (isRegularLocalRing_stalk_of_smooth IsRegular)
open scoped Matrix

universe u
namespace Lib.AlgebraicGeometry.Neron.Existence
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {A : TauCeti.AlgebraicGeometry.AbelianVariety K}

lemma dvrOrder_congr {O F : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F] [IsFractionRing O F]
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : x = y) : dvrOrder O F hx = dvrOrder O F hy := by subst h; rfl

/-! ### 1. Uniformizer at special-fibre generic points and Hartogs extension -/
omit [IsDomain R] [IsDiscreteValuationRing R] in
private lemma specMap_stalk_closedPoint {W : Scheme.{u}} [W.Over (Spec (.of R))] (z : W) :
    Spec.map (CommRingCat.ofHom (algebraMap R (W.presheaf.stalk z))) (closedPoint (W.presheaf.stalk z)) = (W ↘ Spec (.of R)) z :=
  (congrArg (fun φ : Spec (W.presheaf.stalk z) ⟶ Spec (.of R) ↦ φ (closedPoint _)) (W.fromSpecStalk_comp_over (k := R) z)).symm.trans
    ((Scheme.Hom.comp_apply (W.fromSpecStalk z) (W ↘ Spec (.of R)) _).trans (congrArg _ Scheme.fromSpecStalk_closedPoint))

lemma isLocalHom_algebraMap_stalk_of_closedPoint {W : Scheme.{u}} [W.Over (Spec (.of R))] {z : W} (hz : (W ↘ Spec (.of R)) z = closedPoint R) :
    IsLocalHom (algebraMap R (W.presheaf.stalk z)) :=
  ⟨fun r hr ↦ by_contra fun hnu ↦ (mem_maximalIdeal _).mp (by
    change r ∈ ((Spec.map (CommRingCat.ofHom (algebraMap R (W.presheaf.stalk z)))) (closedPoint (W.presheaf.stalk z))).asIdeal
    rw [specMap_stalk_closedPoint, hz]; exact (mem_maximalIdeal r).mpr hnu) hr⟩

omit [IsDiscreteValuationRing R] in
lemma algebraMap_functionField_injective_of_flat {W : Scheme.{u}} [W.Over (Spec (.of R))] [Flat (W ↘ Spec (.of R))] [IsIntegral W] :
    Function.Injective (algebraMap R W.functionField) := (injective_iff_map_eq_zero _).mpr fun r hr ↦ by
  have hspec : Spec.map (CommRingCat.ofHom (algebraMap R W.functionField)) (closedPoint W.functionField) = genericPoint (Spec (.of R)) :=
    (congrArg (fun φ : Spec W.functionField ⟶ Spec (.of R) ↦ φ (closedPoint W.functionField)) (W.fromSpecStalk_genericPoint_comp_over (k := R))).symm.trans
      ((Scheme.Hom.comp_apply (W.fromSpecStalk (genericPoint W)) (W ↘ Spec (.of R)) _).trans ((congrArg _ Scheme.fromSpecStalk_closedPoint).trans (W ↘ Spec (.of R)).genericPoint_eq_of_flat))
  have hker : (maximalIdeal W.functionField).comap (algebraMap R W.functionField) = ⊥ := (congrArg PrimeSpectrum.asIdeal hspec).trans (congrArg PrimeSpectrum.asIdeal (genericPoint_eq_bot_of_affine (.of R)))
  exact Ideal.mem_bot.mp (hker ▸ show algebraMap R W.functionField r ∈ maximalIdeal W.functionField from hr.symm ▸ (maximalIdeal W.functionField).zero_mem)

lemma irreducible_algebraMap_stalk_of_isGenericPointOfSpecialFiber {W : Scheme.{u}} [W.Over (Spec (.of R))] [Smooth (W ↘ Spec (.of R))] [IsIntegral W]
    {y : W} (hy : IsGenericPointOfSpecialFiber (W ↘ Spec (.of R)) y) {π : R} (hπ : Irreducible π) :
    have : IsDiscreteValuationRing (W.presheaf.stalk y) := isDiscreteValuationRing_stalk_of_isGenericPointOfSpecialFiber _ hy
    Irreducible (algebraMap R (W.presheaf.stalk y) π) := by
  have : IsDiscreteValuationRing (W.presheaf.stalk y) := isDiscreteValuationRing_stalk_of_isGenericPointOfSpecialFiber _ hy
  have : IsLocalHom (algebraMap R (W.presheaf.stalk y)) := isLocalHom_algebraMap_stalk_of_closedPoint hy.1
  have : Smooth (TauCeti.specialFiber R (W ↘ Spec (.of R))).hom := by rw [TauCeti.specialFiber_hom]; infer_instance
  have : IsRegular (Spec (.of (ResidueField R))) := (TauCeti.AlgebraicGeometry.isRegular_Spec_iff _).mpr inferInstance
  have : IsRegular (TauCeti.specialFiber R (W ↘ Spec (.of R))).left := IsRegular.of_smooth (TauCeti.specialFiber R (W ↘ Spec (.of R))).hom
  have hred : IsReduced (Scheme.IdealSheafData.ofIdealTop (Ideal.span {(W ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv π)})).subscheme := by
    rw [← TauCeti.ker_specialFiberι_eq_ofIdealTop_span _ hπ.maximalIdeal_eq, TauCeti.ker_specialFiberι]
    exact (ObjectProperty.prop_iff_of_iso (IsReduced ·) (TauCeti.specialFiberIsoSubscheme R (W ↘ Spec (.of R)))).mp inferInstance
  have hrad : IsRadical (algebraMap R (W.presheaf.stalk y) π) := by
    simpa [Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply, Scheme.Modules.baseRingToGlobalSections_apply] using (Scheme.IdealSheafData.isReduced_subscheme_ofIdealTop_span_singleton_iff _).mp hred y
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (W.presheaf.stalk y)
  have hne : algebraMap R (W.presheaf.stalk y) π ≠ 0 := fun h0 ↦ hπ.ne_zero (algebraMap_functionField_injective_of_flat (W := W) <| by rw [IsScalarTower.algebraMap_apply R (W.presheaf.stalk y) W.functionField, h0, map_zero, map_zero])
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible (Ideal.span_singleton_eq_bot.not.mpr hne) hϖ
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ((isRadical_iff_span_singleton.mp hrad) (Ideal.mem_radical_iff.mpr ⟨n, hn.symm ▸ Ideal.subset_span rfl⟩))
  exact (hϖ.isUnit_or_isUnit hc).elim (fun h1 ↦ absurd h1 fun hu ↦ hπ.not_isUnit (isUnit_of_map_unit _ _ hu)) fun h2 ↦
    have hmul_c : c * ↑h2.unit⁻¹ = 1 := (congrArg (· * _) h2.unit_spec.symm).trans (Units.mul_inv _)
    Associated.irreducible ⟨h2.unit⁻¹, by rw [hc, mul_assoc, hmul_c, mul_one]⟩ hϖ

private lemma exists_det_eq_zpow_mul_algebraMap_of_specializes (M : SmoothGenericModel R K A) (ω : InvariantKaehlerBasis K A) (z : M.W)
    [Algebra.FormallyEtale (M.W.presheaf.stalk z) M.W.functionField] (b₂ : Module.Basis (Fin (Module.finrank K A.TangentSpace)) (M.W.presheaf.stalk z) Ω[M.W.presheaf.stalk z ⁄ R])
    (k : ℤ) (hk : ∀ (η : M.W) (hη : IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) η), η ⤳ z → k ≤ diffFormOrder M ω η hη) {π : R} (hπ : Irreducible π) :
    ∃ d₀ : M.W.presheaf.stalk z, ((TauCeti.kaehlerBasisOfFormallyEtale R (M.W.presheaf.stalk z) M.W.functionField b₂).toMatrix (M.transportInvariantBasis ω)).det =
      algebraMap R M.W.functionField π ^ k * algebraMap (M.W.presheaf.stalk z) M.W.functionField d₀ := by
  have : IsRegularLocalRing (M.W.presheaf.stalk z) := isRegularLocalRing_stalk_of_smooth (M.W ↘ Spec (.of R)) z
  let O₂ := M.W.presheaf.stalk z; let F₂ := M.W.functionField; let b₂F := TauCeti.kaehlerBasisOfFormallyEtale R O₂ F₂ b₂
  let c : F₂ := algebraMap R F₂ π ^ (-k) * (b₂F.toMatrix (M.transportInvariantBasis ω)).det; have hπ0 : algebraMap R F₂ π ≠ 0 := (map_ne_zero_iff _ algebraMap_functionField_injective_of_flat).mpr hπ.ne_zero
  have hc_mem : c ∈ (algebraMap O₂ F₂).range := mem_range_algebraMap_of_height_le_one fun p hp hp1 ↦ by
    obtain ⟨y, hy_co, hyz, hcomap⟩ := TauCeti.AlgebraicGeometry.Scheme.exists_specializes_and_comap_stalkSpecializes_maximalIdeal_eq p
    let Oy := M.W.presheaf.stalk y; let : Algebra O₂ Oy := (M.W.presheaf.stalkSpecializes hyz).hom.toAlgebra
    have : IsLocalization.AtPrime Oy p := hcomap ▸ TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes hyz
    have : IsScalarTower O₂ Oy F₂ := .of_algebraMap_eq fun a ↦ (TauCeti.AlgebraicGeometry.Scheme.algebraMap_stalkSpecializes hyz a).symm
    have : IsScalarTower R O₂ Oy := .of_algebraMap_eq fun r ↦ by
      change algebraMap R Oy r = (M.W.presheaf.stalkSpecializes hyz) (algebraMap R O₂ r)
      rw [Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply, Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply]
      exact congrArg (fun φ : M.W.presheaf.obj (Opposite.op ⊤) ⟶ Oy ↦ φ _) (M.W.presheaf.germ_stalkSpecializes (U := ⊤) (x := y) (y := z) trivial hyz).symm
    have : Algebra.FormallyEtale O₂ Oy := Algebra.FormallyEtale.of_isLocalization p.primeCompl; have : Algebra.FormallyEtale Oy F₂ := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (M.W.presheaf.stalk y))
    let byO := TauCeti.kaehlerBasisOfFormallyEtale R O₂ Oy b₂; let byF := TauCeti.kaehlerBasisOfFormallyEtale R Oy F₂ byO
    have hbyF : byF = b₂F := DFunLike.coe_injective (funext fun j ↦ by
      dsimp only [byF, byO, b₂F]; rw [TauCeti.kaehlerBasisOfFormallyEtale_apply, TauCeti.kaehlerBasisOfFormallyEtale_apply, TauCeti.kaehlerBasisOfFormallyEtale_apply, ← KaehlerDifferential.mapSemilinear_toAlgHom_apply, ← KaehlerDifferential.mapSemilinear_toAlgHom_apply, ← KaehlerDifferential.mapSemilinear_toAlgHom_apply, ← KaehlerDifferential.mapSemilinear_comp_apply]
      exact congrArg (fun φ : O₂ →ₐ[R] F₂ ↦ KaehlerDifferential.mapSemilinear φ (b₂ j)) (AlgHom.ext fun a ↦ (IsScalarTower.algebraMap_apply O₂ Oy F₂ a).symm))
    have hc_Oy : c ∈ (algebraMap Oy F₂).range := by
      by_cases hfy : (M.W ↘ Spec (.of R)) y = closedPoint R
      · have hy_gen : IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) y := ⟨hfy, fun w hwy hfw ↦ by_contra fun hne ↦ by
          obtain ⟨ξ, hξw, hfξ⟩ := Flat.generalizingMap (M.W ↘ Spec (.of R)) (hfw ▸ genericPoint_specializes (closedPoint R))
          have hlt {u v : M.W} (h : u ⤳ v) (hn : u ≠ v) : v < u := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr h) fun h' ↦ hn ((Scheme.le_iff_specializes.mp h').antisymm h).eq.symm
          have h1 := Order.coheight_add_one_le (hlt hξw fun h ↦ IsDiscreteValuationRing.not_a_field R <| ((congrArg PrimeSpectrum.asIdeal (genericPoint_eq_bot_of_affine (.of R))).symm.trans (congrArg PrimeSpectrum.asIdeal (hfξ.symm.trans (h ▸ hfw)))).symm)
          have h2 := Order.coheight_add_one_le (hlt hwy hne); have h01 : (2 : ℕ∞) ≤ Order.coheight ξ + 1 + 1 := le_trans (le_of_eq (by norm_num : (2 : ℕ∞) = 0 + 1 + 1)) (by gcongr; exact bot_le)
          exact absurd ((h01.trans (by gcongr)).trans h2 |>.trans (hy_co ▸ by exact_mod_cast hp1 : Order.coheight y ≤ 1)) (by decide)⟩
        have : IsDiscreteValuationRing Oy := isDiscreteValuationRing_stalk_of_isGenericPointOfSpecialFiber _ hy_gen
        have hdet0 := det_toMatrix_ne_zero b₂F (M.transportInvariantBasis ω); have hc0 := mul_ne_zero (zpow_ne_zero (-k) hπ0) hdet0
        rw [← dvrOrder_nonneg_iff Oy F₂ hc0, dvrOrder_mul Oy F₂ (zpow_ne_zero _ hπ0) hdet0, dvrOrder_smul_zpow_uniformizer Oy F₂ (irreducible_algebraMap_stalk_of_isGenericPointOfSpecialFiber hy_gen hπ) 1 (-k) _ (by rw [one_smul, IsScalarTower.algebraMap_apply R Oy F₂])]
        have hord : diffFormOrder M ω y hy_gen = dvrOrder Oy F₂ hdet0 := by rw [diffFormOrder_eq_diffFormOrderAt M ω y hy_gen byO]; dsimp only [diffFormOrderAt]; exact dvrOrder_congr _ _ (congrArg (fun b : Module.Basis _ F₂ Ω[F₂ ⁄ R] ↦ (b.toMatrix (M.transportInvariantBasis ω)).det) hbyF)
        have hle := hk y hy_gen hyz; omega
      · have hπ_unit : IsUnit (algebraMap R Oy π) := notMem_maximalIdeal.mp <| ((Spec.map (CommRingCat.ofHom (algebraMap R Oy)) (closedPoint Oy)).mem_asIdeal_iff_eq_closedPoint ((mem_maximalIdeal π).mpr hπ.not_isUnit) hπ.ne_zero).not.mpr (specMap_stalk_closedPoint (R := R) y ▸ hfy)
        have hreg' (i) : ∃ u : Ω[Oy ⁄ R], KaehlerDifferential.map R R Oy F₂ u = M.transportInvariantBasis ω i := by
          obtain ⟨s, hs⟩ := transportInvariantBasis_mem_range_rationalDifferentialStalk_of_ne_closedPoint M ω hfy i
          exact ⟨M.W.relativeDifferentialsStalkEquiv R y s, by rw [← TauCeti.AlgebraicGeometry.rationalDifferentialStalk_symm_apply R y, LinearEquiv.symm_apply_apply, hs]⟩
        choose u hu using hreg'; let Cy : Matrix _ _ Oy := fun i j ↦ byO.repr (u j) i
        have hdet : (b₂F.toMatrix (M.transportInvariantBasis ω)).det = algebraMap Oy F₂ Cy.det := by
          have hcon : b₂F.toMatrix (M.transportInvariantBasis ω) = Cy.map (algebraMap Oy F₂) := by ext i j; rw [← hbyF, Module.Basis.toMatrix_apply, ← hu j, TauCeti.kaehlerBasisOfFormallyEtale_repr_map]; rfl
          rw [hcon, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
        have hpow : algebraMap Oy F₂ ↑(hπ_unit.unit ^ (-k)) = algebraMap R F₂ π ^ (-k) := by
          trans ↑(Units.map (algebraMap Oy F₂).toMonoidHom (hπ_unit.unit ^ (-k)))
          · rfl
          · rw [map_zpow, Units.val_zpow_eq_zpow_val]; simp [← IsScalarTower.algebraMap_apply R Oy F₂]
        refine ⟨((hπ_unit.unit ^ (-k) : Oyˣ) : Oy) * Cy.det, ?_⟩
        rw [map_mul, hpow, ← hdet]
    obtain ⟨z₀, hz₀⟩ := hc_Oy; obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl z₀; refine ⟨b, s.1, s.2, ?_⟩
    have hm := congrArg (algebraMap Oy F₂) (IsLocalization.mk'_spec' Oy b s); rwa [map_mul, ← IsScalarTower.algebraMap_apply O₂ Oy F₂, ← IsScalarTower.algebraMap_apply O₂ Oy F₂, hz₀] at hm
  obtain ⟨d₀, hd₀⟩ := hc_mem; exact ⟨d₀, by rw [hd₀]; dsimp only [c]; rw [← mul_assoc, ← zpow_add₀ hπ0, add_neg_cancel, zpow_zero, one_mul]⟩

/-! ### 2. Jacobian matrix and order monotonicity (BLR §4.3 Lemma 1) -/

/-- The `d × d` Jacobian matrix of `f : M₁.W ⟶ M₂.W` at `η₁` in bases `b₁` and `b₂`. -/
def jacobianMatrix (M₁ M₂ : SmoothGenericModel R K A) (f : M₁.W ⟶ M₂.W) [f.IsOver (Spec (.of R))] (η₁ : M₁.W)
    (b₁ : Module.Basis (Fin (Module.finrank K A.TangentSpace)) (M₁.W.presheaf.stalk η₁) Ω[M₁.W.presheaf.stalk η₁ ⁄ R])
    (b₂ : Module.Basis (Fin (Module.finrank K A.TangentSpace)) (M₂.W.presheaf.stalk (f η₁)) Ω[M₂.W.presheaf.stalk (f η₁) ⁄ R]) :
    Matrix (Fin (Module.finrank K A.TangentSpace)) (Fin (Module.finrank K A.TangentSpace)) (M₁.W.presheaf.stalk η₁) :=
  fun i j ↦ b₁.repr (KaehlerDifferential.mapSemilinear { __ := (f.stalkMap η₁).hom, commutes' := f.stalkMap_algebraMap R η₁ } (b₂ j)) i

lemma functionFieldMap_congr {X Y : Scheme.{u}} [IrreducibleSpace X] [IrreducibleSpace Y] {u v : X ⟶ Y} [IsDominant u] [IsDominant v] (h : u = v) : u.functionFieldMap = v.functionFieldMap := by subst h; rfl

private lemma genericFiberMap_isDominant {M₁ M₂ : SmoothGenericModel R K A} (f : M₁.W ⟶ M₂.W) [hf_over : f.IsOver (Spec (.of R))] (a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver)
    (hf : ((Over.pullback (Spec.algebraMap R K)).map (Over.homMk f hf_over.comp_over : Over.mk (M₁.W ↘ Spec (.of R)) ⟶ Over.mk (M₂.W ↘ Spec (.of R)))).left ≫ M₂.genericIso.hom.left ≫ M₂.U.ι = M₁.genericIso.hom.left ≫ M₁.U.ι ≫ (TauCeti.leftTranslation a).hom.left) :
    IsDominant ((Over.pullback (Spec.algebraMap R K)).map (Over.homMk f hf_over.comp_over : Over.mk (M₁.W ↘ Spec (.of R)) ⟶ Over.mk (M₂.W ↘ Spec (.of R)))).left := by
  have : IsIntegral (Over.mk (M₁.U.ι ≫ A.toOver.hom)).left := M₁.isIntegral_U; have : IsIso M₁.genericIso.hom.left := inferInstanceAs (IsIso ((Over.forget _).map M₁.genericIso.hom))
  have : IsDominant M₁.U.ι := SmoothGenericModel.isDominant_of_isOpenImmersion_nonempty M₁.U.ι
  have hdom_lhs : IsDominant (((Over.pullback (Spec.algebraMap R K)).map (Over.homMk f hf_over.comp_over : Over.mk _ ⟶ Over.mk _)).left ≫ M₂.genericIso.hom.left ≫ M₂.U.ι) := hf ▸ (inferInstance : IsDominant (M₁.genericIso.hom.left ≫ M₁.U.ι ≫ (TauCeti.leftTranslation a).hom.left))
  refine ⟨by rw [DenseRange, dense_iff_inter_open]; intro O hO ⟨y₀, hy₀⟩; let j := M₂.genericIso.hom.left ≫ M₂.U.ι; obtain ⟨_, ⟨x, hxO, rfl⟩, z, hz⟩ := hdom_lhs.denseRange.inter_open_nonempty _ (j.isOpenEmbedding.isOpenMap _ hO) ⟨j y₀, y₀, hy₀, rfl⟩; exact ⟨x, hxO, z, j.isOpenEmbedding.injective ((Scheme.Hom.comp_apply _ j z).symm.trans hz)⟩⟩

/-- If `f`'s generic fibre agrees with `leftTranslation a`, then `f` is dominant. -/
theorem isDominant_of_genericFiber_eq_leftTranslation (M₁ M₂ : SmoothGenericModel R K A) (f : M₁.W ⟶ M₂.W) [hf_over : f.IsOver (Spec (.of R))] (a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver)
    (hf : ((Over.pullback (Spec.algebraMap R K)).map (Over.homMk f hf_over.comp_over : Over.mk (M₁.W ↘ Spec (.of R)) ⟶ Over.mk (M₂.W ↘ Spec (.of R)))).left ≫ M₂.genericIso.hom.left ≫ M₂.U.ι = M₁.genericIso.hom.left ≫ M₁.U.ι ≫ (TauCeti.leftTranslation a).hom.left) : IsDominant f := by
  have : IsOpenImmersion (TauCeti.genericFiberι R K (M₁.W ↘ Spec (.of R))) := TauCeti.isOpenImmersion_genericFiberι R K _; have : IsOpenImmersion (TauCeti.genericFiberι R K (M₂.W ↘ Spec (.of R))) := TauCeti.isOpenImmersion_genericFiberι R K _
  have : Nonempty (TauCeti.genericFiber R K (M₂.W ↘ Spec (.of R))).left := ⟨M₂.genericIso.inv.left M₂.nonempty_U.some⟩; have : IsDominant (TauCeti.genericFiberι R K (M₂.W ↘ Spec (.of R))) := SmoothGenericModel.isDominant_of_isOpenImmersion_nonempty _
  have : IsDominant _ := genericFiberMap_isDominant f a hf
  have hcomm : ((Over.pullback (Spec.algebraMap R K)).map (Over.homMk f hf_over.comp_over : Over.mk (M₁.W ↘ Spec (.of R)) ⟶ Over.mk (M₂.W ↘ Spec (.of R)))).left ≫ TauCeti.genericFiberι R K (M₂.W ↘ Spec (.of R)) = TauCeti.genericFiberι R K (M₁.W ↘ Spec (.of R)) ≫ f := pullback.lift_fst _ _ _
  have : IsDominant (TauCeti.genericFiberι R K (M₁.W ↘ Spec (.of R)) ≫ f) := hcomm ▸ inferInstance; exact IsDominant.of_comp (TauCeti.genericFiberι R K (M₁.W ↘ Spec (.of R))) f

private lemma functionFieldIso_hom_eq (M : SmoothGenericModel R K A) [IsOpenImmersion (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R)))] [IsIntegral (Over.mk (M.U.ι ≫ A.toOver.hom)).left] :
    have : IsDominant (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))) := SmoothGenericModel.isDominant_of_isOpenImmersion_nonempty _
    have : IsDominant (M.genericIso.hom.left ≫ M.U.ι) := SmoothGenericModel.isDominant_of_isOpenImmersion_nonempty _
    M.functionFieldIso.hom = (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))).functionFieldMap ≫ inv (M.genericIso.hom.left ≫ M.U.ι).functionFieldMap := by
  have : IsDominant (M.genericIso.hom.left ≫ M.U.ι) := SmoothGenericModel.isDominant_of_isOpenImmersion_nonempty _
  have hmid : M.genericIso.hom.left.functionFieldMap ≫ M.genericIso.inv.left.functionFieldMap = 𝟙 _ := by rw [← Scheme.Hom.functionFieldMap_comp]; convert Scheme.Hom.functionFieldMap_id; rw [← Over.comp_left, M.genericIso.inv_hom_id]; rfl
  exact congrArg ((TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))).functionFieldMap ≫ ·) (IsIso.eq_inv_of_hom_inv_id (by rw [Scheme.Hom.functionFieldMap_comp, Category.assoc, reassoc_of% hmid, IsIso.hom_inv_id]))

/-- If `f`'s generic fibre agrees with `leftTranslation a`, `f^*` pulls `M₂.transportInvariantBasis ω` back to `M₁.transportInvariantBasis ω`. -/
theorem mapSemilinear_transportInvariantBasis_of_genericFiber_eq (M₁ M₂ : SmoothGenericModel R K A) (ω : InvariantKaehlerBasis K A) (f : M₁.W ⟶ M₂.W) [hf_over : f.IsOver (Spec (.of R))] [IsDominant f] (a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver)
    (hf : ((Over.pullback (Spec.algebraMap R K)).map (Over.homMk f hf_over.comp_over : Over.mk (M₁.W ↘ Spec (.of R)) ⟶ Over.mk (M₂.W ↘ Spec (.of R)))).left ≫ M₂.genericIso.hom.left ≫ M₂.U.ι = M₁.genericIso.hom.left ≫ M₁.U.ι ≫ (TauCeti.leftTranslation a).hom.left) (i : Fin (Module.finrank K A.TangentSpace)) :
    KaehlerDifferential.mapSemilinear (f.functionFieldAlgHom R) (M₂.transportInvariantBasis ω i) = M₁.transportInvariantBasis ω i := by
  have : IsOpenImmersion (TauCeti.genericFiberι R K (M₁.W ↘ Spec (.of R))) := TauCeti.isOpenImmersion_genericFiberι R K _; have : IsOpenImmersion (TauCeti.genericFiberι R K (M₂.W ↘ Spec (.of R))) := TauCeti.isOpenImmersion_genericFiberι R K _
  have : IsIntegral (Over.mk (M₁.U.ι ≫ A.toOver.hom)).left := M₁.isIntegral_U; have : IsIntegral (Over.mk (M₂.U.ι ≫ A.toOver.hom)).left := M₂.isIntegral_U
  let fK := ((Over.pullback (Spec.algebraMap R K)).map (Over.homMk f hf_over.comp_over : Over.mk (M₁.W ↘ Spec (.of R)) ⟶ Over.mk (M₂.W ↘ Spec (.of R)))).left; let j₁ := M₁.genericIso.hom.left ≫ M₁.U.ι; let j₂ := M₂.genericIso.hom.left ≫ M₂.U.ι
  have : IsDominant j₁ := SmoothGenericModel.isDominant_of_isOpenImmersion_nonempty j₁; have : IsDominant j₂ := SmoothGenericModel.isDominant_of_isOpenImmersion_nonempty j₂; have : IsDominant fK := genericFiberMap_isDominant f a hf
  have h1 := functionFieldIso_hom_eq M₁; have h2 := functionFieldIso_hom_eq M₂; have h1_inv : M₁.functionFieldIso.inv = j₁.functionFieldMap ≫ inv (TauCeti.genericFiberι R K (M₁.W ↘ Spec (.of R))).functionFieldMap := Iso.inv_ext (by rw [h1, Category.assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id])
  have hff_ι : (TauCeti.genericFiberι R K (M₂.W ↘ Spec (.of R))).functionFieldMap ≫ fK.functionFieldMap = f.functionFieldMap ≫ (TauCeti.genericFiberι R K (M₁.W ↘ Spec (.of R))).functionFieldMap := by rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp]; exact functionFieldMap_congr (pullback.lift_fst _ _ _)
  have hff_hf : j₂.functionFieldMap ≫ fK.functionFieldMap = (TauCeti.leftTranslation a).hom.left.functionFieldMap ≫ j₁.functionFieldMap := by rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp]; exact functionFieldMap_congr hf
  have hff_eq : f.functionFieldMap = M₂.functionFieldIso.hom ≫ (TauCeti.leftTranslation a).hom.left.functionFieldMap ≫ M₁.functionFieldIso.inv := by
    rw [h2, h1_inv]; calc f.functionFieldMap
      _ = (f.functionFieldMap ≫ (TauCeti.genericFiberι R K (M₁.W ↘ Spec (.of R))).functionFieldMap) ≫ inv (TauCeti.genericFiberι R K (M₁.W ↘ Spec (.of R))).functionFieldMap := by rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      _ = ((TauCeti.genericFiberι R K (M₂.W ↘ Spec (.of R))).functionFieldMap ≫ fK.functionFieldMap) ≫ inv (TauCeti.genericFiberι R K (M₁.W ↘ Spec (.of R))).functionFieldMap := by rw [hff_ι]
      _ = (TauCeti.genericFiberι R K (M₂.W ↘ Spec (.of R))).functionFieldMap ≫ (inv j₂.functionFieldMap ≫ (j₂.functionFieldMap ≫ fK.functionFieldMap)) ≫ inv (TauCeti.genericFiberι R K (M₁.W ↘ Spec (.of R))).functionFieldMap := by simp only [IsIso.inv_hom_id_assoc, Category.assoc]
      _ = _ := by rw [hff_hf]; simp only [Category.assoc]; rfl
  let : Algebra R A.toScheme.functionField := Algebra.compHom _ (algebraMap R K); have : IsScalarTower R K A.toScheme.functionField := .of_algebraMap_eq' rfl
  have : (TauCeti.leftTranslation a).hom.left.IsOver (Spec (.of K)) := ⟨Over.w _⟩; let τ : A.toScheme.functionField →ₐ[R] A.toScheme.functionField := ((TauCeti.leftTranslation a).hom.left.functionFieldAlgHom K).restrictScalars R
  have hff_cmp : M₂.functionFieldIso.inv ≫ f.functionFieldMap = (TauCeti.leftTranslation a).hom.left.functionFieldMap ≫ M₁.functionFieldIso.inv := by rw [hff_eq, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have halg : (f.functionFieldAlgHom R).comp M₂.functionFieldAlgEquiv.symm.toAlgHom = M₁.functionFieldAlgEquiv.symm.toAlgHom.comp τ := by ext y; simp only [AlgHom.comp_apply, τ, AlgHom.restrictScalars_apply, Scheme.Hom.functionFieldAlgHom_apply]; exact ConcreteCategory.congr_hom hff_cmp y
  have hK_comm : KaehlerDifferential.mapSemilinear τ ((kaehlerBaseLocalizationEquiv R K A.toScheme.functionField).symm (ω.basis i)) = (kaehlerBaseLocalizationEquiv R K A.toScheme.functionField).symm (ω.basis i) := by
    apply (kaehlerBaseLocalizationEquiv R K A.toScheme.functionField).injective; change KaehlerDifferential.map R K _ _ _ = _
    have hmap : ∀ u : Ω[A.toScheme.functionField ⁄ R], KaehlerDifferential.map R K _ _ (KaehlerDifferential.mapSemilinear τ u) = KaehlerDifferential.mapSemilinear ((TauCeti.leftTranslation a).hom.left.functionFieldAlgHom K) (KaehlerDifferential.map R K _ _ u) := fun u ↦ by
      induction (KaehlerDifferential.span_range_derivation R A.toScheme.functionField ▸ Submodule.mem_top : u ∈ Submodule.span A.toScheme.functionField (Set.range (KaehlerDifferential.D R _))) using Submodule.span_induction with
      | mem _ h => obtain ⟨x, rfl⟩ := h; rw [KaehlerDifferential.mapSemilinear_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D, KaehlerDifferential.mapSemilinear_D]; rfl
      | zero => simp only [map_zero] | add _ _ _ _ ha hb => simp only [map_add, ha, hb] | smul c _ _ ha => rw [KaehlerDifferential.mapSemilinear_smul, LinearMap.map_smul, LinearMap.map_smul, KaehlerDifferential.mapSemilinear_smul, ha]; rfl
    rw [hmap, show KaehlerDifferential.map R K _ _ ((kaehlerBaseLocalizationEquiv R K _).symm (ω.basis i)) = kaehlerBaseLocalizationEquiv R K _ ((kaehlerBaseLocalizationEquiv R K _).symm (ω.basis i)) from rfl, LinearEquiv.apply_symm_apply]; exact ω.map_leftTranslation a i
  dsimp only [SmoothGenericModel.transportInvariantBasis]; rw [mapBasisKaehlerEquiv_apply, mapBasisKaehlerEquiv_apply]; simp only [Module.Basis.map_apply]; rw [← KaehlerDifferential.mapSemilinear_comp_apply, halg, KaehlerDifferential.mapSemilinear_comp_apply, hK_comm]

/-- **BLR §4.3 Lemma 1:** if `k ≤ diffFormOrder M₂ ω η₂ hη₂` for all `η₂ ⤳ f η₁`, then `det J ≠ 0`, `k ≤ diffFormOrder M₁ ω η₁ hη₁`, and `diffFormOrder M₁ ω η₁ hη₁ = k → IsUnit J.det`. -/
theorem diffFormOrder_jacobian_mono (M₁ M₂ : SmoothGenericModel R K A) (ω : InvariantKaehlerBasis K A) (f : M₁.W ⟶ M₂.W) [f.IsOver (Spec (.of R))] [IsDominant f]
    (hω : ∀ i, KaehlerDifferential.mapSemilinear (f.functionFieldAlgHom R) (M₂.transportInvariantBasis ω i) = M₁.transportInvariantBasis ω i)
    {η₁ : M₁.W} (hη₁ : IsGenericPointOfSpecialFiber (M₁.W ↘ Spec (.of R)) η₁)
    (b₁ : Module.Basis (Fin (Module.finrank K A.TangentSpace)) (M₁.W.presheaf.stalk η₁) Ω[M₁.W.presheaf.stalk η₁ ⁄ R])
    (b₂ : Module.Basis (Fin (Module.finrank K A.TangentSpace)) (M₂.W.presheaf.stalk (f η₁)) Ω[M₂.W.presheaf.stalk (f η₁) ⁄ R])
    (k : ℤ) (hk : ∀ (η₂ : M₂.W) (hη₂ : IsGenericPointOfSpecialFiber (M₂.W ↘ Spec (.of R)) η₂), η₂ ⤳ f η₁ → k ≤ diffFormOrder M₂ ω η₂ hη₂) :
    let J := jacobianMatrix M₁ M₂ f η₁ b₁ b₂; J.det ≠ 0 ∧ k ≤ diffFormOrder M₁ ω η₁ hη₁ ∧ (diffFormOrder M₁ ω η₁ hη₁ = k → IsUnit J.det) := by
  have : IsDiscreteValuationRing (M₁.W.presheaf.stalk η₁) := isDiscreteValuationRing_stalk_of_isGenericPointOfSpecialFiber _ hη₁
  have : Algebra.FormallyEtale (M₁.W.presheaf.stalk η₁) M₁.W.functionField := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _); have : Algebra.FormallyEtale (M₂.W.presheaf.stalk (f η₁)) M₂.W.functionField := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  let O₁ := M₁.W.presheaf.stalk η₁; let F₁ := M₁.W.functionField; let O₂ := M₂.W.presheaf.stalk (f η₁); let F₂ := M₂.W.functionField
  let b₁F := TauCeti.kaehlerBasisOfFormallyEtale R O₁ F₁ b₁; let b₂F := TauCeti.kaehlerBasisOfFormallyEtale R O₂ F₂ b₂
  let φ : O₂ →ₐ[R] O₁ := { __ := (f.stalkMap η₁).hom, commutes' := f.stalkMap_algebraMap R η₁ }; let ψ : F₂ →ₐ[R] F₁ := f.functionFieldAlgHom R
  let J := jacobianMatrix M₁ M₂ f η₁ b₁ b₂; obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R; obtain ⟨d₀, hd₀⟩ := exists_det_eq_zpow_mul_algebraMap_of_specializes M₂ ω (f η₁) b₂ k hk hπ
  have hcomm : (IsScalarTower.toAlgHom R O₁ F₁).comp φ = ψ.comp (IsScalarTower.toAlgHom R O₂ F₂) := by
    ext a; dsimp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, φ, ψ]; rw [AlgHom.coe_mk, Scheme.Hom.functionFieldAlgHom_apply]; exact (f.functionFieldMap_algebraMap_stalk η₁ a).symm
  have hJ_mat : b₁F.toMatrix (fun j ↦ KaehlerDifferential.mapSemilinear ψ (b₂F j)) = J.map (algebraMap O₁ F₁) := by
    ext i j; rw [Module.Basis.toMatrix_apply, TauCeti.kaehlerBasisOfFormallyEtale_apply, ← KaehlerDifferential.mapSemilinear_toAlgHom_apply, ← KaehlerDifferential.mapSemilinear_comp_apply, ← hcomm, KaehlerDifferential.mapSemilinear_comp_apply, KaehlerDifferential.mapSemilinear_toAlgHom_apply, ← b₁.sum_repr (KaehlerDifferential.mapSemilinear φ (b₂ j)), map_sum]
    have hsum : (∑ k, KaehlerDifferential.map R R O₁ F₁ (b₁.repr (KaehlerDifferential.mapSemilinear φ (b₂ j)) k • b₁ k)) =
        ∑ k, algebraMap O₁ F₁ (b₁.repr (KaehlerDifferential.mapSemilinear φ (b₂ j)) k) • b₁F k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [LinearMap.map_smul, TauCeti.kaehlerBasisOfFormallyEtale_apply]; rfl
    rw [hsum, ← Module.Basis.coord_apply, map_sum]
    exact (Finset.sum_eq_single i (fun k _ hk ↦ by rw [LinearMap.map_smul, Module.Basis.coord_apply, b₁F.repr_self, Finsupp.single_eq_of_ne hk.symm, smul_zero]) (fun h ↦ absurd (Finset.mem_univ i) h)).trans (by rw [LinearMap.map_smul, Module.Basis.coord_apply, b₁F.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]; rfl)
  have hmat_prod : b₁F.toMatrix (M₁.transportInvariantBasis ω) = (J.map (algebraMap O₁ F₁)) * ((b₂F.toMatrix (M₂.transportInvariantBasis ω)).map ψ) := by
    ext i j; rw [Module.Basis.toMatrix_apply, ← hω j, ← b₂F.sum_repr (M₂.transportInvariantBasis ω j), map_sum]
    have hsum : (∑ k, KaehlerDifferential.mapSemilinear ψ (b₂F.repr (M₂.transportInvariantBasis ω j) k • b₂F k)) =
        ∑ k, ψ (b₂F.repr (M₂.transportInvariantBasis ω j) k) • KaehlerDifferential.mapSemilinear ψ (b₂F k) :=
      Finset.sum_congr rfl fun k _ ↦ KaehlerDifferential.mapSemilinear_smul _ _ _
    rw [hsum, ← Module.Basis.coord_apply, map_sum, Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.map_smul, Module.Basis.coord_apply, smul_eq_mul, ← hJ_mat, Matrix.map_apply, Module.Basis.toMatrix_apply, Module.Basis.toMatrix_apply, mul_comm]
  have hdet_eq : (b₁F.toMatrix (M₁.transportInvariantBasis ω)).det = algebraMap O₁ F₁ J.det * (algebraMap R F₁ π ^ k * algebraMap O₁ F₁ (φ d₀)) := by
    have hψdet : ((b₂F.toMatrix (M₂.transportInvariantBasis ω)).map ψ).det = ψ ((b₂F.toMatrix (M₂.transportInvariantBasis ω)).det) := (RingHom.map_det ψ.toRingHom _).symm
    rw [congrArg Matrix.det hmat_prod, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hψdet, hd₀, map_mul, map_zpow₀, AlgHom.commutes ψ π, Scheme.Hom.functionFieldAlgHom_apply, f.functionFieldMap_algebraMap_stalk η₁ d₀]; rfl
  have hLHS0 := det_toMatrix_ne_zero b₁F (M₁.transportInvariantBasis ω); have hJ0_F : algebraMap O₁ F₁ J.det ≠ 0 := fun h0 ↦ hLHS0 (by rw [hdet_eq, h0, zero_mul])
  have hφd0_F : algebraMap O₁ F₁ (φ d₀) ≠ 0 := fun h0 ↦ hLHS0 (by rw [hdet_eq, h0, mul_zero, mul_zero]); have hπ1_ne : algebraMap R F₁ π ≠ 0 := (map_ne_zero_iff _ algebraMap_functionField_injective_of_flat).mpr hπ.ne_zero
  have hord_eq : diffFormOrder M₁ ω η₁ hη₁ = dvrOrder O₁ F₁ hJ0_F + (k + dvrOrder O₁ F₁ hφd0_F) := by
    have hk_ord : dvrOrder O₁ F₁ (zpow_ne_zero k hπ1_ne) = k := dvrOrder_smul_zpow_uniformizer O₁ F₁ (irreducible_algebraMap_stalk_of_isGenericPointOfSpecialFiber hη₁ hπ) 1 k _ (by rw [one_smul, ← IsScalarTower.algebraMap_apply R O₁ F₁])
    rw [diffFormOrder_eq_diffFormOrderAt M₁ ω η₁ hη₁ b₁]; dsimp only [diffFormOrderAt]
    exact (dvrOrder_congr _ (mul_ne_zero hJ0_F (mul_ne_zero (zpow_ne_zero k hπ1_ne) hφd0_F)) hdet_eq).trans ((dvrOrder_mul O₁ F₁ hJ0_F _).trans (congrArg (dvrOrder O₁ F₁ hJ0_F + ·) ((dvrOrder_mul O₁ F₁ (zpow_ne_zero k hπ1_ne) hφd0_F).trans (congrArg (· + dvrOrder O₁ F₁ hφd0_F) hk_ord))))
  have hJ_nn : 0 ≤ dvrOrder O₁ F₁ hJ0_F := (dvrOrder_nonneg_iff O₁ F₁ hJ0_F).mpr ⟨J.det, rfl⟩; have hd_nn : 0 ≤ dvrOrder O₁ F₁ hφd0_F := (dvrOrder_nonneg_iff O₁ F₁ hφd0_F).mpr ⟨φ d₀, rfl⟩
  refine ⟨fun h0 ↦ hJ0_F (by rw [h0, map_zero]), by omega, fun heq ↦ ?_⟩; obtain ⟨u, hu⟩ := (dvrOrder_eq_zero_iff O₁ F₁ hJ0_F).mp (by omega); exact IsFractionRing.injective O₁ F₁ hu ▸ u.isUnit

end Lib.AlgebraicGeometry.Neron.Existence
