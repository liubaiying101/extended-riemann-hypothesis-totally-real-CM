module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeTorsion
import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeDescent
import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeOp
import Lib.Shimura.ArcExtension
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

/-!
# Complex Dual Lattice Membership from Alternating Kernel

Constructs the complex lift `v₁_ℂ ∈ rmDualLattice P e (r * r * n) X.τ₀` for every
element `w₁` of the mod-`D` alternating kernel `K_W`, via `pullSections` base change and
the Weil pairing (`lift_commutator_iff_weil_pairing`).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField Pointwise Matrix FourierTransform
  CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

section PolRangeDual

private lemma commutator_complex_eq_one {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {F₂ : Type} [Field F₂] (ι_F₂ : F₂ →+* ℂ)
    {bF₂ : Spec (CommRingCat.of F₂) ⟶ X.U_ab.toScheme}
    (hspec : Spec.map (CommRingCat.ofHom ι_F₂) ≫ bF₂ = X.ηU X.τ₀)
    {M : ℕ} (hM_pos : 0 < M)
    (h_lin₀ : ((X.fiberBundle bF₂).pow M).IsLinearSystem)
    {z₁ z₂ : 𝟙_ (Over (Spec (CommRingCat.of F₂))) ⟶ X.fiber bF₂}
    {Φ₁ Φ₂ : Module.End F₂ ↥(((X.fiberBundle bF₂).pow M).H0 F₂)}
    (hΦ₁ : IsTranslationLift ((X.fiberBundle bF₂).pow M) z₁ Φ₁)
    (hΦ₂ : IsTranslationLift ((X.fiberBundle bF₂).pow M) z₂ Φ₂)
    (hcomm_F₂ : Φ₁ * Φ₂ = Φ₂ * Φ₁)
    {Φ₁_ℂ Φ₂_ℂ : Module.End ℂ ↥(((X.fiberBundle (X.ηU X.τ₀)).pow M).H0 ℂ)}
    (hΦ₁_ℂ : IsTranslationLift ((X.fiberBundle (X.ηU X.τ₀)).pow M)
      ((rmConcreteFamily_fiberMap_isGroupBaseChange X hspec).pullSection z₁) Φ₁_ℂ)
    (hΦ₂_ℂ : IsTranslationLift ((X.fiberBundle (X.ηU X.τ₀)).pow M)
      ((rmConcreteFamily_fiberMap_isGroupBaseChange X hspec).pullSection z₂) Φ₂_ℂ) :
    ∀ (l : ((X.fiberBundle (X.ηU X.τ₀)).pow M).IsLinearSystem)
      (j : Fin M → RMLevelIndex P e (r * r * n)),
      Φ₁_ℂ (Φ₂_ℂ (coordSection l j)) = (1 : ℂ) • Φ₂_ℂ (Φ₁_ℂ (coordSection l j)) := by
  let gbc := rmConcreteFamily_fiberMap_isGroupBaseChange X hspec
  let L_F₂ := X.fiberBundle bF₂
  let L_ℂ := X.fiberBundle (X.ηU X.τ₀)
  have hL_pull : L_ℂ.pow M = (L_F₂.pow M).pull (X.fiberMap hspec).left := by
    simp only [LineBundle.pow, LineBundle.pull_pi]
    congr 1; funext _; exact (fiberBundle_pull_eq X hspec).symm
  let P_sec : (L_F₂.pow M).H0 F₂ →ₛₗ[ι_F₂] (L_ℂ.pow M).H0 ℂ :=
    pullSections ι_F₂ (X.fiberMap hspec).w hL_pull
  have hP_sec : IsSectionLift (L_ℂ.pow M) (L_F₂.pow M) (X.fiberMap hspec).left P_sec :=
    isSectionLift_pullSections _ _ _
  have h_linℂ : (L_ℂ.pow M).IsLinearSystem :=
    ((X.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) (X.ηU X.τ₀)).isPullback).pow
      hM_pos.ne').isLinearSystem
  have h_cstℂ : HasConstFunctions (X.fiber (X.ηU X.τ₀)).hom :=
    hasConstFunctions_of_isPullback (Over.w (0 : 𝟙_ _ ⟶ X.fiber (X.ηU X.τ₀))) .of_id_fst
  have hprop {z : 𝟙_ _ ⟶ X.fiber bF₂} {Θ' : Module.End ℂ ((L_ℂ.pow M).H0 ℂ)}
      {Θ : Module.End F₂ ((L_F₂.pow M).H0 F₂)}
      (hΘ' : IsTranslationLift (L_ℂ.pow M) (gbc.pullSection z) Θ')
      (hΘ : IsTranslationLift (L_F₂.pow M) z Θ) : ∃ α : ℂ, ∀ σ, Θ' (P_sec σ) = α • P_sec (Θ σ) := by
    have h_comp := hΘ'.comp hP_sec
    rw [gbc.translation_comp z] at h_comp
    exact h_comp.exists_eq_smul h_cstℂ (hP_sec.comp hΘ)
  obtain ⟨α, hα⟩ := hprop hΦ₁_ℂ hΦ₁
  obtain ⟨β, hβ⟩ := hprop hΦ₂_ℂ hΦ₂
  have hcoord (j : Fin M → RMLevelIndex P e (r * r * n)) :
      P_sec (coordSection h_lin₀ j) = coordSection h_linℂ j := pullSections_coordSection ..
  intro l j
  rw [show l = h_linℂ from Subsingleton.elim _ _]
  calc Φ₁_ℂ (Φ₂_ℂ (coordSection h_linℂ j))
      = Φ₁_ℂ (β • P_sec (Φ₂ (coordSection h_lin₀ j))) := by rw [← hcoord, hβ]
    _ = (β * α) • P_sec (Φ₁ (Φ₂ (coordSection h_lin₀ j))) := by rw [Φ₁_ℂ.map_smul, hα, smul_smul]
    _ = (β * α) • P_sec (Φ₂ (Φ₁ (coordSection h_lin₀ j))) := by
        rw [show Φ₁ (Φ₂ (coordSection h_lin₀ j)) = (Φ₁ * Φ₂) (coordSection h_lin₀ j) from rfl, hcomm_F₂]; rfl
    _ = (1 : ℂ) • Φ₂_ℂ (Φ₁_ℂ (coordSection h_linℂ j)) := by
        rw [one_smul, ← hcoord, hα, Φ₂_ℂ.map_smul, hβ, smul_smul, mul_comm β α]

lemma dual_of_ker_mem {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    {X : RMConcreteFamily P he hn hr hr1 i ιO C} {w₀ : C.scheme.left} (arc : RMGenericArc X w₀)
    {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [IsAdicComplete (IsLocalRing.maximalIdeal V') V'] [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    [Algebra arc.E E'] {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜]
    (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver)
    [IsMonHom eA.hom] {M_tor : ℕ} {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁]
    [CompleteSpace F₁] [CharZero F₁] [NormedAlgebra (DVRFrac V' E') F₁] [Module.Finite (DVRFrac V' E') F₁]
    [Algebra E' F₁] [Algebra arc.E F₁] [IsScalarTower arc.E E' F₁]
    [IsCommMonObj ((Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜))]
    {w : UniformizationPointsWitness (g := Module.finrank ℚ F) V' E' 𝒜
      (X.N_U.pull (genericFibreToFamily arc eA)) M_tor F₁}
    (snf : PolRangeSNFData w) (rep : PolRangeRep w snf) (ι_F₂ : snf.F₂ →+* ℂ)
    (hspec : Spec.map (CommRingCat.ofHom ι_F₂) ≫ arcBaseMapF₁ arc E' snf.F₂ = X.ηU X.τ₀)
    (hz_tor_rep : ∀ u v, snf.D • (snf.u_F₂ (xRep rep u v) ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom :
      𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber (arcBaseMapF₁ arc E' snf.F₂)) = 0)
    (hfℂ_surj : ∀ q : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ X.fiber (X.ηU X.τ₀),
      snf.D • q = 0 → ∃ p, polRangeComplexMap arc eA snf rep ι_F₂ hspec p = q)
    (w₁ : {w₁ : Fin (Module.finrank ℚ F) ⊕ Fin (Module.finrank ℚ F) → ZMod snf.D //
      ∀ j, (Matrix.fromBlocks 0 (-rep.Aᵀ) rep.A rep.C *ᵥ (fun k ↦ (w₁ k).val)) j % (snf.D : ℤ) = 0}) :
    ∃ v₁_ℂ : RMComplexSpace F,
      (X.u X.τ₀).expMap v₁_ℂ = polRangeComplexMap arc eA snf rep ι_F₂ hspec (w₁.1 ∘ Sum.inl, w₁.1 ∘ Sum.inr) ∧
      v₁_ℂ ∈ rmDualLattice P e (r * r * n) X.τ₀ := by
  let bF₂ := arcBaseMapF₁ arc E' snf.F₂
  let gbc := rmConcreteFamily_fiberMap_isGroupBaseChange X hspec
  let zPt (x : Fin (Module.finrank ℚ F) → snf.F₂ˣ) :
      𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber bF₂ :=
    snf.u_F₂ x ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom
  let u₁ := w₁.1 ∘ Sum.inl
  let v₁ := w₁.1 ∘ Sum.inr
  let z₁ := zPt (xRep rep u₁ v₁)
  obtain ⟨v₁_ℂ, hv₁_ℂ⟩ := (X.u X.τ₀).surjective (gbc.pullSection z₁)
  refine ⟨v₁_ℂ, hv₁_ℂ, fun w₂ hw₂ ↦ ?_⟩
  let v₂_ℂ : RMComplexSpace F := (snf.D : ℝ)⁻¹ • w₂
  let q₂ : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ X.fiber (X.ηU X.τ₀) := (X.u X.τ₀).expMap v₂_ℂ
  have hq₂_tor : snf.D • q₂ = 0 := by
    dsimp only [q₂]; rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ snf.D v₂_ℂ]
    have hDw : (snf.D : ℝ) • v₂_ℂ = w₂ := by
      dsimp only [v₂_ℂ]; rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr snf.hD_pos.ne'), one_smul]
    rw [hDw]; exact ((X.u X.τ₀).eq_zero_iff w₂).1 ((X.u_lattice X.τ₀).symm ▸ hw₂)
  obtain ⟨⟨u₂, v₂⟩, hq₂_eq⟩ := hfℂ_surj q₂ hq₂_tor
  let z₂ := zPt (xRep rep u₂ v₂)
  obtain ⟨Φ₁, hΦ₁⟩ := exists_translationLift_of_torsion X bF₂ z₁ (snf.hM_eq ▸ hz_tor_rep u₁ v₁)
  obtain ⟨Φ₂, hΦ₂⟩ := exists_translationLift_of_torsion X bF₂ z₂ (snf.hM_eq ▸ hz_tor_rep u₂ v₂)
  have hchar (u v : Fin (Module.finrank ℚ F) → ZMod snf.D) :
      ∀ y : snf.u_F₂.ker, evalChar (w.a.φ (yRep v)) y.1 = evalChar ((a_M snf).φ y) (xRep rep u v) := fun y ↦ by
    let y₀ := (kerEquiv snf).symm y
    have hy₀ : y.1 = torusMap (algebraMap F₁ snf.F₂) (Module.finrank ℚ F) y₀.1 :=
      (congrArg Subtype.val ((kerEquiv snf).apply_symm_apply y)).symm
    rw [a_M_φ snf y, show (kerEquiv snf).symm y = y₀ from rfl, evalChar_zsmul, snf.hM_eq,
      zpow_natCast, ← evalChar_pow, xRep_pow, hy₀]
    have hmap : ∀ (χ : Fin (Module.finrank ℚ F) → ℤ) (a : Fin (Module.finrank ℚ F) → F₁ˣ),
        evalChar χ (torusMap (algebraMap F₁ snf.F₂) (Module.finrank ℚ F) a) =
          Units.map (algebraMap F₁ snf.F₂).toMonoidHom (evalChar χ a) := fun χ a ↦ by
      ext; unfold evalChar AlgebraicGeometry.Degeneration.torusMap
      rw [Units.coe_map, Units.coe_prod, Units.coe_prod, MonoidHom.coe_mk, OneHom.coe_mk, map_prod]
      exact Finset.prod_congr rfl fun k _ ↦ by
        rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.coe_map]
        exact (map_zpow₀ (algebraMap F₁ snf.F₂) (a k : F₁) (χ k)).symm
    rw [hmap, hmap, w.a.pairing_symm (yRep v) y₀]
  have hcomm_F₂ : Φ₁ * Φ₂ = Φ₂ * Φ₁ := by
    have hker₁ : ∀ j : Fin (Module.finrank ℚ F) ⊕ Fin (Module.finrank ℚ F),
        (Matrix.fromBlocks 0 (-rep.Aᵀ) rep.A rep.C *ᵥ (fun k ↦ (Sum.elim u₁ v₁ k).val)) j % (snf.D : ℤ) = 0 := by
      intro j; convert w₁.2 j using 3; ext k; rcases k with k | k <;> rfl
    rw [commutator_scalar_of_char_eq arc eA snf (xRep rep u₁ v₁) (xRep rep u₂ v₂)
        (w.a.φ (yRep v₁)) (w.a.φ (yRep v₂)) (hchar u₁ v₁) (hchar u₂ v₂) hΦ₁ hΦ₂,
      commutator_eq_one_of_ker rep u₁ v₁ u₂ v₂ hker₁, Units.val_one, one_smul]
  obtain ⟨Φ₁_ℂ, hΦ₁_ℂ⟩ := exists_translationLift_of_torsion X (X.ηU X.τ₀) (m := snf.M)
    (gbc.pullSection z₁) (by rw [← map_nsmul, snf.hM_eq, hz_tor_rep, map_zero])
  obtain ⟨Φ₂_ℂ, hΦ₂_ℂ⟩ := exists_translationLift_of_torsion X (X.ηU X.τ₀) (m := snf.M)
    (gbc.pullSection z₂) (by rw [← map_nsmul, snf.hM_eq, hz_tor_rep, map_zero])
  have hcomm_ℂ := commutator_complex_eq_one X ι_F₂ hspec snf.hM_pos (isLinearSystem_pow arc eA snf)
    hΦ₁ hΦ₂ hcomm_F₂ hΦ₁_ℂ hΦ₂_ℂ
  have hΦ₁' : IsTranslationLift ((X.fiberBundle (X.ηU X.τ₀)).pow snf.M) ((X.u X.τ₀).expMap v₁_ℂ) Φ₁_ℂ := by
    rw [hv₁_ℂ]; exact hΦ₁_ℂ
  have hΦ₂' : IsTranslationLift ((X.fiberBundle (X.ηU X.τ₀)).pow snf.M) ((X.u X.τ₀).expMap v₂_ℂ) Φ₂_ℂ := by
    change IsTranslationLift _ q₂ Φ₂_ℂ; rw [← hq₂_eq]; exact hΦ₂_ℂ
  have hweil := (lift_commutator_iff_weil_pairing (X.u X.τ₀) (X.u_theta X.τ₀) hΦ₁' hΦ₂').mp hcomm_ℂ
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hweil
  have hrf : (snf.M • rmAutomorphyForm e (r * r * n) X.τ₀).riemannForm v₁_ℂ v₂_ℂ =
      (rmAutomorphyForm e (r * r * n) X.τ₀).riemannForm v₁_ℂ w₂ := by
    rw [RealComplexForm.riemannForm.map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply, nsmul_eq_mul, snf.hM_eq]
    dsimp only [v₂_ℂ]
    rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr snf.hD_pos.ne'), one_mul]
  have hfour : (𝐞 ((rmAutomorphyForm e (r * r * n) X.τ₀).riemannForm v₁_ℂ w₂) : ℂ) = 1 := by
    rw [← hrf]; exact hweil.symm
  rw [coe_fourierChar_eq_exp, Complex.exp_eq_one_iff] at hfour
  obtain ⟨m, hm⟩ := hfour
  refine ⟨m, Complex.ofReal_injective ?_⟩
  exact mul_left_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero] : (2 * (Real.pi : ℂ) * I) ≠ 0)
    (by simpa [mul_assoc, mul_comm, mul_left_comm] using hm)

lemma exists_dualTorsion_inj {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    {X : RMConcreteFamily P he hn hr hr1 i ιO C} {w₀ : C.scheme.left} (arc : RMGenericArc X w₀)
    {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [IsAdicComplete (IsLocalRing.maximalIdeal V') V'] [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    [Algebra arc.E E'] {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜]
    (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver)
    [IsMonHom eA.hom] {M_tor : ℕ} {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁]
    [CompleteSpace F₁] [CharZero F₁] [NormedAlgebra (DVRFrac V' E') F₁] [Module.Finite (DVRFrac V' E') F₁]
    [Algebra E' F₁] [Algebra arc.E F₁] [IsScalarTower arc.E E' F₁]
    [IsCommMonObj ((Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜))]
    {w : UniformizationPointsWitness (g := Module.finrank ℚ F) V' E' 𝒜
      (X.N_U.pull (genericFibreToFamily arc eA)) M_tor F₁}
    (snf : PolRangeSNFData w) (rep : PolRangeRep w snf) (ι_F₂ : snf.F₂ →+* ℂ)
    (hspec : Spec.map (CommRingCat.ofHom ι_F₂) ≫ arcBaseMapF₁ arc E' snf.F₂ = X.ηU X.τ₀) :
    ∃ emb : {w₁ : Fin (Module.finrank ℚ F) ⊕ Fin (Module.finrank ℚ F) → ZMod snf.D //
        ∀ j, (Matrix.fromBlocks 0 (-rep.Aᵀ) rep.A rep.C *ᵥ (fun k ↦ (w₁ k).val)) j % (snf.D : ℤ) = 0} →
        rmDualTorsion P e (r * r * n) X.τ₀, Function.Injective emb := by
  obtain ⟨hz_tor_rep, hfℂ_inj, hfℂ_surj⟩ := zPt_torsion_bijective arc eA snf rep ι_F₂ hspec
  choose v_of hv_exp hv_dual using dual_of_ker_mem arc eA snf rep ι_F₂ hspec hz_tor_rep hfℂ_surj
  refine ⟨fun w₁ ↦ QuotientAddGroup.mk ⟨v_of w₁, hv_dual w₁⟩, fun w₁ w₂ hw ↦ ?_⟩
  have hq : -v_of w₁ + v_of w₂ ∈ rmLattice P X.τ₀ := QuotientAddGroup.eq.mp hw
  have hsub : v_of w₁ - v_of w₂ ∈ (X.u X.τ₀).lattice := by
    rw [X.u_lattice X.τ₀]
    have h := (rmLattice P X.τ₀).neg_mem hq
    rwa [neg_add, neg_neg, ← sub_eq_add_neg] at h
  have hexp_eq : (X.u X.τ₀).expMap (v_of w₁) = (X.u X.τ₀).expMap (v_of w₂) := by
    rw [← sub_eq_zero, ← map_sub]; exact ((X.u X.τ₀).eq_zero_iff _).1 hsub
  rw [hv_exp w₁, hv_exp w₂] at hexp_eq
  have hp := hfℂ_inj hexp_eq
  refine Subtype.ext (funext fun k ↦ ?_)
  rcases k with k | k
  · exact congrFun (congrArg Prod.fst hp) k
  · exact congrFun (congrArg Prod.snd hp) k

end PolRangeDual
end Lib.HilbertModularForms.Geometry.Engine
