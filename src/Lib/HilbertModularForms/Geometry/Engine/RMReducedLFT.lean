module

public import Lib.HilbertModularForms.Geometry.Engine.RMDualNumberEq
public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Def
public import Mathlib.Algebra.DualNumber
import Lib.General.Geometry.SerreTheorem
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Contraction

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open DualNumber Matrix Module New.ProjSpace New.Variety New.Variety.ThetaNull TauCeti.AlgebraicGeometry
open scoped Topology

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

lemma rmModuli2_isReduced_and_locallyOfFiniteType [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (toBase : rmModuli2 Xsh ⟶ Spec (.of O))
    (htoBase : rmModuli2π Xsh ≫ toBase = Xsh.U_sh.ι ≫ Csh.scheme.hom) :
    IsReduced (rmModuli2 Xsh) ∧ LocallyOfFiniteType toBase := by
  obtain ⟨hfin, hflat, hsurj, -, -, -, -⟩ := rmModuli2_quotient_props Xsh
  have h_red_U : IsReduced Xsh.U_sh.toScheme :=
    have : IsReduced Csh.scheme.left := Csh.isSeparatingFamily.1
    isReduced_of_isOpenImmersion Xsh.U_sh.ι
  have : LocallyOfFiniteType Csh.scheme.hom := by
    have := (rmShiftedLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO Csh).1
    infer_instance
  have h_lft_U : LocallyOfFiniteType (Xsh.U_sh.ι ≫ Csh.scheme.hom) := inferInstance
  have h_aff_props (W : (rmModuli2 Xsh).Opens) (hW : IsAffineOpen W) :
      let preW := rmModuli2π Xsh ⁻¹ᵁ W
      IsAffineOpen preW ∧
      ((rmModuli2π Xsh).app W).hom.FaithfullyFlat ∧
      ((rmModuli2π Xsh).app W).hom.Finite := by
    let preW := rmModuli2π Xsh ⁻¹ᵁ W
    have hpreW : IsAffineOpen preW := hW.preimage (rmModuli2π Xsh)
    have h_flat_app : ((rmModuli2π Xsh).app W).hom.Flat := by
      rw [Scheme.Hom.app_eq_appLE]
      exact HasRingHomProperty.appLE @Flat (rmModuli2π Xsh) hflat ⟨W, hW⟩ ⟨preW, hpreW⟩ le_rfl
    have h_fin_app : ((rmModuli2π Xsh).app W).hom.Finite := hfin.finite_app W hW
    have h_surj_app : Function.Surjective (PrimeSpectrum.comap ((rmModuli2π Xsh).app W).hom) := by
      intro p
      obtain ⟨z, hz⟩ := hsurj.1 (hW.fromSpec p)
      have hz_pre : z ∈ preW := by
        change rmModuli2π Xsh z ∈ W
        rw [hz]
        exact hW.range_fromSpec.le ⟨p, rfl⟩
      obtain ⟨r, hr⟩ := hpreW.range_fromSpec.ge hz_pre
      refine ⟨r, hW.isOpenImmersion_fromSpec.base_open.injective ?_⟩
      change (Spec.map ((rmModuli2π Xsh).app W) ≫ hW.fromSpec) r = hW.fromSpec p
      rw [Scheme.Hom.app_eq_appLE, hW.SpecMap_appLE_fromSpec (rmModuli2π Xsh) hpreW le_rfl]
      exact (congrArg (rmModuli2π Xsh) hr).trans hz
    exact ⟨hpreW, RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨h_flat_app, h_surj_app⟩,
      h_fin_app⟩
  refine ⟨?_, ?_⟩
  · have : ∀ x : rmModuli2 Xsh, _root_.IsReduced ((rmModuli2 Xsh).presheaf.stalk x) := fun x ↦ by
      obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : (rmModuli2 Xsh).Opens))
        (Set.mem_univ x)
      obtain ⟨hpreW, hff, -⟩ := h_aff_props W hW
      let preW := rmModuli2π Xsh ⁻¹ᵁ W
      have : IsReduced preW.toScheme := isReduced_of_isOpenImmersion preW.ι
      have : IsReduced (Spec Γ(Xsh.U_sh.toScheme, preW)) :=
        isReduced_of_isOpenImmersion hpreW.isoSpec.inv
      have : _root_.IsReduced Γ(Xsh.U_sh.toScheme, preW) :=
        (affine_isReduced_iff _).mp inferInstance
      have : _root_.IsReduced Γ(rmModuli2 Xsh, W) := isReduced_of_injective _ hff.injective
      have : IsReduced (Spec Γ(rmModuli2 Xsh, W)) := (affine_isReduced_iff _).mpr inferInstance
      obtain ⟨y, hy⟩ : x ∈ hW.fromSpec.opensRange := hW.opensRange_fromSpec.symm ▸ hxW
      exact hy ▸ isReduced_of_injective (hW.fromSpec.stalkMap y).hom
        (ConcreteCategory.bijective_of_isIso (hW.fromSpec.stalkMap y)).1
    exact isReduced_of_isReduced_stalk (rmModuli2 Xsh)
  · choose W_pt hW_aff hx_mem _ using fun x : rmModuli2 Xsh ↦
      exists_isAffineOpen_mem_and_subset (U := (⊤ : (rmModuli2 Xsh).Opens)) (Set.mem_univ x)
    have h_sup : (⨆ x : rmModuli2 Xsh, W_pt x) = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx_mem x⟩
    have : IsZariskiLocalAtSource @LocallyOfFiniteType :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType)
    refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top
      (P := @LocallyOfFiniteType) W_pt h_sup).mpr fun x ↦ ?_
    have hW := hW_aff x
    obtain ⟨hpreW, hff, hfin_app⟩ := h_aff_props (W_pt x) hW
    let preW := rmModuli2π Xsh ⁻¹ᵁ W_pt x
    obtain ⟨ρ, hρ⟩ : ∃ ρ : .of O ⟶ Γ(rmModuli2 Xsh, W_pt x),
        Spec.map ρ = hW.fromSpec ≫ toBase := Spec.map_surjective _
    have h_pre_comp : Spec.map (ρ ≫ (rmModuli2π Xsh).app (W_pt x)) =
        hpreW.fromSpec ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom := by
      rw [Spec.map_comp, hρ, ← Category.assoc, Scheme.Hom.app_eq_appLE,
        hW.SpecMap_appLE_fromSpec (rmModuli2π Xsh) hpreW le_rfl, Category.assoc, htoBase]
    have h_ft_C : (ρ ≫ (rmModuli2π Xsh).app (W_pt x)).hom.FiniteType := by
      rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), h_pre_comp]
      infer_instance
    let _ : Algebra O Γ(rmModuli2 Xsh, W_pt x) := ρ.hom.toAlgebra
    let _ : Algebra Γ(rmModuli2 Xsh, W_pt x) Γ(Xsh.U_sh.toScheme, preW) :=
      ((rmModuli2π Xsh).app (W_pt x)).hom.toAlgebra
    let _ : Algebra O Γ(Xsh.U_sh.toScheme, preW) :=
      (ρ ≫ (rmModuli2π Xsh).app (W_pt x)).hom.toAlgebra
    have : IsScalarTower O Γ(rmModuli2 Xsh, W_pt x) Γ(Xsh.U_sh.toScheme, preW) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hAC : (⊤ : Subalgebra O Γ(Xsh.U_sh.toScheme, preW)).FG :=
      (RingHom.finiteType_algebraMap.mp h_ft_C).1
    have hBC : (⊤ : Submodule Γ(rmModuli2 Xsh, W_pt x) Γ(Xsh.U_sh.toScheme, preW)).FG :=
      (RingHom.finite_algebraMap.mp hfin_app).1
    have hρ_ft : ρ.hom.FiniteType :=
      RingHom.finiteType_algebraMap.mpr
        ⟨fg_of_fg_of_fg O Γ(rmModuli2 Xsh, W_pt x) Γ(Xsh.U_sh.toScheme, preW)
          hAC hBC hff.injective⟩
    have h_lft_from : LocallyOfFiniteType (hW.fromSpec ≫ toBase) := by
      rw [← hρ, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact hρ_ft
    have h_fac : (W_pt x).ι ≫ toBase = hW.isoSpec.hom ≫ (hW.fromSpec ≫ toBase) := by
      rw [← Category.assoc, IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc]
    rw [h_fac]
    infer_instance

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma holomorphicAt_rmShiftedLevelClosure_point
    (Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO) (δ : RMTwoTorsionIndex P)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    HolomorphicAt (fun τ : InfinitePlace F → ℂ ↦
      (Csh.point (fun w ↦ UpperHalfPlane.ofComplex (τ w), δ)).left) τ₀ := by
  let _ : Fintype (RMLevelIndex P e (r ^ i * (r * r * n))) := Fintype.ofFinite _
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have h_prod_O : IsProper (∏ᶜ fun _ : RMLevelIndex P e (r ^ i * (r * r * n)) ↦
      Over.mk (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O))).hom :=
    @New.isProper_pi _ _ _ _ (fun _ ↦ isProjEmbedding_projSpace.isProper)
  have h_prop_Csh : IsProper Csh.scheme.hom := by
    rw [← Csh.incl.w]
    exact MorphismProperty.comp_mem @IsProper Csh.incl.left _ inferInstance h_prod_O
  have h_emb : (LineBundle.pi (levelCoordBundle Csh)).IsProjEmbedding Csh.scheme.hom :=
    isProjEmbedding_pi Csh.proj (fun _ ↦ isProjEmbedding_projSpace) Csh.hom_ext
  let M := r ^ i * (r * r * n)
  let xω (ω : RMLevelIndex P e M) : Fin 2 → F := open Classical in
    ![if ω.1 = 0 then 0 else rmThetaLift P e M ω.1,
      if ω.2 = 0 then 0 else rmDualLift1 P e M ω.2]
  let yδ : Fin 2 → F := open Classical in
    if δ = 0 then 0 else
      ![(Quotient.out δ.1 : rmHalfIdeal0 F).1, (Quotient.out δ.2 : rmHalfIdeal1 P).1]
  have hyδ (τ' : HilbertHalfSpace F) : rmTwoTorsionLift P τ' δ = rmPeriodMap τ' yδ := by
    dsimp only [rmTwoTorsionLift, yδ]
    split_ifs <;> simp
  let u (τ : InfinitePlace F → ℂ) (ω : RMLevelIndex P e M) : ℂ :=
    let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w)
    Complex.exp (rmAutomorphyForm e (r * r * n) hτ (rmTwoTorsionLift P hτ δ)
      (rmLevelLift P e M hτ ω)) *
      (rmGaussFactor e (r * r * n) hτ
        (rmLevelLift P e M hτ ω + rmTwoTorsionLift P hτ δ))⁻¹
  let coords (τ : InfinitePlace F → ℂ)
      (k : RMLevelIndex P e M → RMLevelIndex P e (r * r * n)) : ℂ :=
    ∏ ω, (u τ ω • fun s ↦ rmShiftedThetaCoord P e n r
      (fun w ↦ UpperHalfPlane.ofComplex (τ w)) δ s
      (rmLevelLift P e M (fun w ↦ UpperHalfPlane.ofComplex (τ w)) ω)) (k ω)
  have h_analytic (k : RMLevelIndex P e M → RMLevelIndex P e (r * r * n)) :
      AnalyticAt ℂ (fun τ ↦ coords τ k) τ₀ := by
    refine Finset.analyticAt_fun_prod _ fun ω _ ↦ ?_
    have heq : (fun τ : InfinitePlace F → ℂ ↦
        (u τ ω • fun s ↦ rmShiftedThetaCoord P e n r
          (fun w ↦ UpperHalfPlane.ofComplex (τ w)) δ s
          (rmLevelLift P e M (fun w ↦ UpperHalfPlane.ofComplex (τ w)) ω)) (k ω)) =
        fun τ : InfinitePlace F → ℂ ↦
          let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w)
          (rmGaussFactor e (r * r * n) hτ (rmPeriodMap hτ (xω ω + yδ)))⁻¹ *
            rmLevelThetaCoord P e n r hτ (k ω) (rmPeriodMap hτ (xω ω + yδ)) := by
      ext τ
      have hsum_pm : rmLevelLift P e M (fun w ↦ UpperHalfPlane.ofComplex (τ w)) ω +
          rmTwoTorsionLift P (fun w ↦ UpperHalfPlane.ofComplex (τ w)) δ =
          rmPeriodMap (fun w ↦ UpperHalfPlane.ofComplex (τ w)) (xω ω + yδ) := by
        rw [map_add, hyδ]; rfl
      simp only [u, Pi.smul_apply, smul_eq_mul, rmShiftedThetaCoord, Complex.exp_neg]
      rw [hsum_pm]
      have hnz : Complex.exp (rmAutomorphyForm e (r * r * n)
          (fun w ↦ UpperHalfPlane.ofComplex (τ w))
          (rmTwoTorsionLift P (fun w ↦ UpperHalfPlane.ofComplex (τ w)) δ)
          (rmLevelLift P e M (fun w ↦ UpperHalfPlane.ofComplex (τ w)) ω)) ≠ 0 :=
        Complex.exp_ne_zero _
      field_simp [hnz]
    rw [heq]
    exact rmLevelThetaCoord_scaled_analyticAt_tau P he hn.pos.ne' (k ω) (xω ω + yδ) hτ₀
  refine .of_isHomogeneousCoords h_emb h_analytic (Filter.Eventually.of_forall fun τ ↦ ?_)
    fun _ ↦ Over.w _
  refine .pi fun ω ↦ ?_
  have hc_pt : (levelCoordBundle Csh ω).IsHomogeneousCoords
      (Csh.point (fun w ↦ UpperHalfPlane.ofComplex (τ w), δ)).left
      (fun s ↦ rmShiftedThetaCoord P e n r (fun w ↦ UpperHalfPlane.ofComplex (τ w)) δ s
        (rmLevelLift P e M (fun w ↦ UpperHalfPlane.ofComplex (τ w)) ω)) := by
    rw [levelCoordBundle, LineBundle.IsHomogeneousCoords.pull_iff, ← Over.comp_left, Csh.point_comp_proj]
    exact (Classical.choose_spec (ProjSpace.exists_isHomogeneousCoords
      (v := fun s ↦ rmShiftedThetaCoord P e n r (fun w ↦ UpperHalfPlane.ofComplex (τ w)) δ s
        (rmLevelLift P e M (fun w ↦ UpperHalfPlane.ofComplex (τ w)) ω))
      (Spec.map (CommRingCat.ofHom ιO)) (Classical.choose_spec
        (exists_rmShiftedThetaCoord_ne_zero P he hn hr hr1
          (fun w ↦ UpperHalfPlane.ofComplex (τ w)) δ
          (rmLevelLift P e M (fun w ↦ UpperHalfPlane.ofComplex (τ w)) ω))).isUnit)).2
  exact hc_pt.smul ((mul_ne_zero (Complex.exp_ne_zero _)
    (inv_ne_zero (Complex.exp_ne_zero _))).isUnit)


end Lib.HilbertModularForms.Geometry.Engine
