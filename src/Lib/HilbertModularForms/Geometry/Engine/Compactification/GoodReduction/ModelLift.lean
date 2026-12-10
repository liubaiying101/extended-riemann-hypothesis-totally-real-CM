module

public import Lib.AlgebraicGeometry.AbelianScheme.SpecialFiberReduction
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.GoodReduction.Dictionary
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.GoodReduction.ModelBasis
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.GoodReduction.ModelDVRSetup
import Lib.AlgebraicGeometry.AbelianScheme.PicExtension
import Lib.General.Geometry.SerreTheorem
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext

/-!
# Unimodular Degree-`a` Basis from DVR Good-Reduction Model

Uses `RMModelBase` (`ModelDVRSetup`) and `exists_unimodular_basis_pow` (`ModelBasis`) to
construct, for all sufficiently large `a ≥ a₀`, an isomorphism `(M_ℂ^a).H0 ℂ ≃ (N_ℂ^a).H0 ℂ`
together with an integral basis `F' : Fin d → (ℒ.pow a).H0 V'` whose complex pullback spans
`(M_ℂ^a).H0 ℂ` and whose special fiber reduction is `ResidueField V'`-linearly independent.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits MonoidalCategory CartesianMonoidalCategory
  IsLocalRing NumberField Over TauCeti TauCeti.AlgebraicGeometry
open Lib.AlgebraicGeometry.AbelianScheme Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  New New.LineBundle New.Variety
open scoped CategoryTheory.MonObj Matrix nonZeroDivisors NumberField NNReal

namespace Lib.HilbertModularForms.Geometry.Engine

/-- For any point `Q : T ⟶ M.𝒜.toOver`, `Q ^ m` agrees on underlying morphisms with
postcomposition by `(m • 𝟙 M.𝒜.toOver)`. -/
theorem RMModelBase.point_pow_eq_comp_nsmul {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    {X : RMConcreteFamily P he hn hr hr1 i ιO C} {z₀ : C.scheme.left} {arc : RMGenericArc X z₀}
    (M : RMModelBase X arc) (T : Over (Spec (.of M.V'))) (Q : T ⟶ M.𝒜.toOver) :
    ∀ m : ℕ, (Q ^ m).left = Q.left ≫ (m • 𝟙 M.𝒜.toOver).left
  | 0 => by
    let : GrpObj M.𝒜.toOver := M.𝒜.grpObj
    rw [pow_zero, zero_nsmul,
      zero_eq_one_of_add_eq_mul M.𝒜.toOver M.h_am_𝒜 M.𝒜.toOver,
      ← Over.comp_left, MonObj.comp_one]
  | k + 1 => by
    let : GrpObj M.𝒜.toOver := M.𝒜.grpObj
    rw [pow_succ, succ_nsmul, M.h_am_𝒜]
    have hmul : (Q ^ k * Q).left = Limits.pullback.lift (Q ^ k).left Q.left
        (by rw [(Q ^ k).w, Q.w]) ≫ (μ[M.𝒜.toOver] : M.𝒜.toOver ⊗ M.𝒜.toOver ⟶ M.𝒜.toOver).left := rfl
    have hadd : ((k • 𝟙 M.𝒜.toOver) * 𝟙 M.𝒜.toOver).left =
        Limits.pullback.lift (k • 𝟙 M.𝒜.toOver).left (Over.Hom.left (𝟙 M.𝒜.toOver))
          (by rw [(k • 𝟙 M.𝒜.toOver).w, Over.w]) ≫
          (μ[M.𝒜.toOver] : M.𝒜.toOver ⊗ M.𝒜.toOver ⟶ M.𝒜.toOver).left := rfl
    rw [hmul, hadd, ← Category.assoc]
    congr 1
    apply Limits.pullback.hom_ext <;> simp [M.point_pow_eq_comp_nsmul T Q k]

private def isoPullSectionsEquiv {K : Type} [CommRing K] {A B : Over (Spec (.of K))} (e : A ≅ B)
    {κ : Type} (M : LineBundle B.left κ) :
    M.H0 K ≃ₗ[K] (M.pull e.hom.left).H0 K :=
  LinearEquiv.ofLinearMap
    (pullSections (RingHom.id K) (by simp : e.hom.left ≫ B.hom = A.hom ≫ _) rfl)
    (pullSections (RingHom.id K) (by simp : e.inv.left ≫ A.hom = B.hom ≫ _)
      (by rw [← LineBundle.pull_comp, ← Over.comp_left, e.inv_hom_id, Over.id_left, LineBundle.pull_id]))
    (LinearMap.ext fun s ↦ H0_ext fun {i} _ _ R t _ ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      erw [pullSections_apply_coe, pullSections_apply_coe]
      rw [Category.assoc, ← Over.comp_left, e.hom_inv_id]; simp)
    (LinearMap.ext fun s ↦ H0_ext fun {i} _ _ R t _ ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      erw [pullSections_apply_coe, pullSections_apply_coe]
      rw [Category.assoc, ← Over.comp_left, e.inv_hom_id]; simp)

/-- Unimodular degree-`a` basis and `H⁰` identification above threshold `a₀`. -/
theorem exists_unimodular_model_degreeData
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {z₀ : C.scheme.left} (arc : RMGenericArc X z₀)
    (M : RMModelBase X arc) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ a ≥ a₀,
      ∃ (d : ℕ) (F' : Fin d → (M.ℒ.pow a).H0 M.V')
        (e_ℂ : ((M.ℒ.pull (M.p_gen ≫ genericFiberι M.V' M.E' M.𝒜.toOver.hom)).pow a).H0 ℂ ≃ₗ[ℂ]
          ((X.fiberBundle (X.ηU X.τ₀)).pow a).H0 ℂ),
        IsSectionLift ((X.fiberBundle (X.ηU X.τ₀)).pow a)
          ((M.ℒ.pull (M.p_gen ≫ genericFiberι M.V' M.E' M.𝒜.toOver.hom)).pow a)
          (𝟙 (X.fiber (X.ηU X.τ₀)).left) e_ℂ ∧
        LinearIndependent (ResidueField M.V') (fun i ↦ pullSpecial M.𝒜.toOver (M.ℒ.pow a) (F' i)) ∧
        Submodule.span ℂ (Set.range (fun i ↦
          pullSections (arc.v.valuationSubring.subtype.comp M.ψ') M.h_pb_ℂ.w
            (lineBundle_pull_pow M.ℒ (M.p_gen ≫ genericFiberι M.V' M.E' M.𝒜.toOver.hom) a).symm (F' i))) = ⊤ := by
  classical
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have : Finite (RMLevelIndex P e (r * r * n)) := finite_rmLevelIndex P he hN0
  let : Fintype (RMLevelIndex P e (r * r * n)) := Fintype.ofFinite _
  let R_v := arc.v.valuationSubring
  let x_E' : Spec (.of M.E') ⟶ X.U_ab.toScheme := Spec.algebraMap arc.E M.E' ≫ arc.genPoint
  let A_ℂ := X.fiber (X.ηU X.τ₀)
  let A_E' := X.fiber x_E'
  let N_E' := X.fiberBundle x_E'
  let N_ℂ := X.fiberBundle (X.ηU X.τ₀)
  let ι_gen := genericFiberι M.V' M.E' M.𝒜.toOver.hom
  let p_ℂ := M.p_gen ≫ ι_gen
  have hEmb_E' : N_E'.IsProjEmbedding A_E'.hom :=
    X.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) x_E').isPullback
  have : AlgebraicGeometry.IsIntegral A_E'.left := by
    have := M.𝒜.smooth; have := M.𝒜.geometricallyConnected
    have h_pb_𝒜 : IsPullback (M.e_gen.hom.left ≫ ι_gen) A_E'.hom M.𝒜.toOver.hom
        (Spec.algebraMap M.V' M.E') := by
      have h_iso : IsPullback M.e_gen.hom.left A_E'.hom
          ((Over.pullback (Spec.algebraMap M.V' M.E')).obj M.𝒜.toOver).hom (𝟙 (Spec (.of M.E'))) :=
        IsPullback.of_horiz_isIso ⟨M.e_gen.hom.w.trans (Category.comp_id _).symm⟩
      simpa only [Category.id_comp] using h_iso.paste_horiz (isPullback_genericFiber M.V' M.E' M.𝒜.toOver.hom)
    exact (inferInstance : GeometricallyIntegral M.𝒜.toOver.hom).geometrically_isIntegral
      (Spec.algebraMap M.V' M.E') (M.e_gen.hom.left ≫ ι_gen) A_E'.hom h_pb_𝒜
  have h_ev_E' := eventually_span_coordSection A_E' hEmb_E'
    (IsPullback.of_id_fst (f := A_E'.hom) : IsPullback (𝟙 A_E'.left) A_E'.hom A_E'.hom (𝟙 (Spec (.of M.E'))))
  have h_ev_ℂ := eventually_span_coordSection A_ℂ hEmb_E'
    (rmConcreteFamily_fiberMap_isGroupBaseChange X M.h_base).isPullback
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and (h_ev_E'.and h_ev_ℂ))
  refine ⟨a₀, (ha₀ a₀ le_rfl).1, fun a ha ↦ ?_⟩
  obtain ⟨ha1, ha_span_E', ha_span_ℂ⟩ := ha₀ a ha
  have ha0 : a ≠ 0 := by omega
  have h_lin_E' : (N_E'.pow a).IsLinearSystem := (hEmb_E'.pow ha0).isLinearSystem
  have h_span_E' := ha_span_E' h_lin_E'
  have h_fin_E' : Module.Finite M.E' ((N_E'.pow a).H0 M.E') :=
    Module.finite_def.mpr (h_span_E' ▸ Submodule.fg_span (Set.finite_range _))
  let M_ℂ := M.ℒ.pull p_ℂ
  have h_N_pull : N_ℂ.pow a = (N_E'.pull (X.fiberMap M.h_base).left).pow a :=
    (rmFiberBundle_pow_pull X M.h_base a).trans (lineBundle_pull_pow N_E' (X.fiberMap M.h_base).left a)
  have h_lin_ℂ : (N_ℂ.pow a).IsLinearSystem :=
    (rmFiberBundle_pow_pull X M.h_base a).symm ▸ (h_lin_E'.pull (X.fiberMap M.h_base).left)
  have h_span_ℂ : Submodule.span ℂ (Set.range (coordSection h_lin_ℂ)) = ⊤ := by
    have h_eq := ha_span_ℂ (h_N_pull ▸ h_lin_ℂ)
    have h_subst : ∀ {L₁ L₂ : LineBundle A_ℂ.left (Fin a → RMLevelIndex P e (r * r * n))}
        (_ : L₁ = L₂) (h1 : L₁.IsLinearSystem) (h2 : L₂.IsLinearSystem),
        Submodule.span ℂ (Set.range (coordSection h1)) = ⊤ →
        Submodule.span ℂ (Set.range (coordSection h2)) = ⊤ := by
      rintro L _ rfl h1 h2 hs; convert hs
    exact h_subst h_N_pull.symm (h_N_pull ▸ h_lin_ℂ) h_lin_ℂ h_eq
  have h_fin_ℂ : Module.Finite ℂ ((N_ℂ.pow a).H0 ℂ) :=
    Module.finite_def.mpr (h_span_ℂ ▸ Submodule.fg_span (Set.finite_range _))
  have h_pic_eq : (M_ℂ.pow a).picClass = (N_ℂ.pow a).picClass := by
    have h_M : M_ℂ = (M.ℒ.pull ι_gen).pull M.p_gen := by simp [M_ℂ, p_ℂ, LineBundle.pull_comp]
    rw [h_N_pull, h_M, picClass_pow, picClass_pow]
    congr 1
    rw [← New.Pic.pull_picClass, M.hℒ_pic, New.Pic.pull_picClass, ← LineBundle.pull_comp,
      M.hp_gen_eq, show ((X.fiberMap M.h_base).left ≫ M.e_gen.hom.left) ≫ M.e_gen.inv.left =
        (X.fiberMap M.h_base).left by
        rw [Category.assoc, ← Over.comp_left, M.e_gen.hom_inv_id]; simp]
  obtain ⟨e_ℂ, he_ℂ⟩ := exists_linearEquiv_of_picClass_eq A_ℂ (M_ℂ.pow a) (N_ℂ.pow a) h_pic_eq
  let d := Module.finrank M.E' ((N_E'.pow a).H0 M.E')
  let b_E' := Module.finBasis M.E' ((N_E'.pow a).H0 M.E')
  have h_li_Nℂ : LinearIndependent ℂ (fun j ↦ rmPullSectionsPow X M.h_base a (b_E' j)) :=
    linearIndependent_pullSections M.ι' (rmConcreteFamily_fiberMap_isGroupBaseChange X M.h_base).isPullback
      (rmFiberBundle_pow_pull X M.h_base a) b_E'.linearIndependent
  have h_span_Nℂ : Submodule.span ℂ (Set.range (fun j ↦ rmPullSectionsPow X M.h_base a (b_E' j))) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← h_span_ℂ, Submodule.span_le]
    rintro _ ⟨idx, rfl⟩
    let c := b_E'.repr (coordSection h_lin_E' idx)
    have hc : ∑ j : Fin d, c j • b_E' j = coordSection h_lin_E' idx :=
      b_E'.sum_repr (coordSection h_lin_E' idx)
    have hc_pull : coordSection h_lin_ℂ idx =
        ∑ j : Fin d, M.ι' (c j) • rmPullSectionsPow X M.h_base a (b_E' j) := by
      have h1 := congrArg (rmPullSectionsPow X M.h_base a) hc
      rw [map_sum] at h1
      simp only [map_smulₛₗ] at h1
      dsimp only [rmPullSectionsPow] at h1 ⊢
      rw [h1, pullSections_coordSection]
    rw [hc_pull]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let b_Nℂ : Module.Basis (Fin d) ℂ ((N_ℂ.pow a).H0 ℂ) := Module.Basis.mk h_li_Nℂ h_span_Nℂ.ge
  have h_finrank_ℂ : Module.finrank ℂ ((N_ℂ.pow a).H0 ℂ) = d := by
    rw [Module.finrank_eq_card_basis b_Nℂ, Fintype.card_fin]
  let e_gen_pull := isoPullSectionsEquiv M.e_gen.symm (N_E'.pow a)
  have h_fin_N_pull : Module.Finite M.E' (((N_E'.pow a).pull M.e_gen.inv.left).H0 M.E') :=
    Module.Finite.equiv e_gen_pull
  have h_pic_E' : ((M.ℒ.pow a).pull ι_gen).picClass =
      ((N_E'.pow a).pull M.e_gen.inv.left).picClass := by
    rw [lineBundle_pull_pow, lineBundle_pull_pow, picClass_pow, picClass_pow, M.hℒ_pic]
  have : IsProper ((Over.pullback (Spec.algebraMap M.V' M.E')).obj M.𝒜.toOver).hom :=
    AbelianScheme.baseChange_toOver M.𝒜 (Spec.algebraMap M.V' M.E') ▸
      (M.𝒜.baseChange (Spec.algebraMap M.V' M.E')).isProper
  obtain ⟨e_E', -⟩ := exists_linearEquiv_of_picClass_eq
    ((Over.pullback (Spec.algebraMap M.V' M.E')).obj M.𝒜.toOver) ((M.ℒ.pow a).pull ι_gen)
    ((N_E'.pow a).pull M.e_gen.inv.left) h_pic_E'
  let b_M_E' (j : Fin d) : ((M.ℒ.pow a).pull ι_gen).H0 M.E' := e_E'.symm (e_gen_pull (b_E' j))
  have h_bM_li : LinearIndependent M.E' b_M_E' :=
    (b_E'.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr e_gen_pull.injective)).map' _
      (LinearMap.ker_eq_bot.mpr e_E'.symm.injective)
  have h_clear (j : Fin d) : ∃ (c : M.E') (sV : (M.ℒ.pow a).H0 M.V'), c ≠ 0 ∧
      pullSections (algebraMap M.V' M.E') (isPullback_genericFiber M.V' M.E' M.𝒜.toOver.hom).w
        rfl sV = c • (b_M_E' j) := by
    let s_pow : ((M.ℒ.pull ι_gen).pow a).H0 M.E' := (lineBundle_pull_pow M.ℒ ι_gen a) ▸ b_M_E' j
    have h_ne : s_pow ≠ 0 := by
      have h_nz : ∀ {L₁ L₂ : LineBundle ((Over.pullback (Spec.algebraMap M.V' M.E')).obj M.𝒜.toOver).left
          (Fin a → Fin M.m_cov)} (eL : L₁ = L₂) (y : L₁.H0 M.E'),
          y ≠ 0 → (eL ▸ y : L₂.H0 M.E') ≠ 0 := by
        rintro L _ rfl y hy; exact hy
      exact h_nz (lineBundle_pull_pow M.ℒ ι_gen a) (b_M_E' j) (h_bM_li.ne_zero j)
    obtain ⟨c, sV, hc, h_eq, -⟩ :=
      exists_clear_denominators_pow_ne_zero_specialFiber M.V' M.E' M.𝒜 M.ℒ h_ne
    refine ⟨c, sV, hc, ?_⟩
    have h_cast : ∀ {L₂ : LineBundle ((Over.pullback (Spec.algebraMap M.V' M.E')).obj M.𝒜.toOver).left
        (Fin a → Fin M.m_cov)} (eL : L₂ = (M.ℒ.pow a).pull ι_gen)
        (x : (M.ℒ.pow a).H0 M.V') (y : ((M.ℒ.pow a).pull ι_gen).H0 M.E'),
        pullSections (algebraMap M.V' M.E') (isPullback_genericFiber M.V' M.E' M.𝒜.toOver.hom).w eL x =
          c • (eL.symm ▸ y) →
        pullSections (algebraMap M.V' M.E') (isPullback_genericFiber M.V' M.E' M.𝒜.toOver.hom).w rfl x =
          c • y := by
      rintro L₂ rfl x y h; exact h
    exact h_cast (lineBundle_pull_pow M.ℒ ι_gen a).symm sV (b_M_E' j) h_eq
  choose c_E' F₀ hc_ne hF₀_eq using h_clear
  have h_c_li : LinearIndependent M.E' (fun j ↦ c_E' j • b_M_E' j) := by
    rw [linearIndependent_iff']
    intro t g hg j₀ hj₀
    have hg' : ∑ j ∈ t, (g j * c_E' j) • b_M_E' j = 0 := by
      simpa only [smul_smul] using hg
    exact mul_eq_zero.mp (linearIndependent_iff'.mp h_bM_li t _ hg' j₀ hj₀) |>.resolve_right (hc_ne j₀)
  have hF₀_li_E' : LinearIndependent M.E' (fun j ↦
      pullSections (algebraMap M.V' M.E') (isPullback_genericFiber M.V' M.E' M.𝒜.toOver.hom).w
        rfl (F₀ j)) := by
    have h_fun : (fun j ↦ pullSections (algebraMap M.V' M.E')
        (isPullback_genericFiber M.V' M.E' M.𝒜.toOver.hom).w rfl (F₀ j)) =
        (fun j ↦ c_E' j • b_M_E' j) := funext hF₀_eq
    rw [h_fun]
    exact h_c_li
  have : AlgebraicGeometry.IsIntegral ((Over.pullback (Spec.algebraMap M.V' M.E')).obj M.𝒜.toOver).left := by
    have := M.𝒜.smooth; have := M.𝒜.geometricallyConnected
    exact (inferInstance : GeometricallyIntegral M.𝒜.toOver.hom).geometrically_isIntegral
      (Spec.algebraMap M.V' M.E') ι_gen _ (isPullback_genericFiber M.V' M.E' M.𝒜.toOver.hom)
  have hF₀_li : LinearIndependent ℂ (fun j ↦
      pullSections (R_v.subtype.comp M.ψ') M.h_pb_ℂ.w rfl (F₀ j)) := by
    have h1 := linearIndependent_pullSections M.ι' M.h_pb_gen
      (show (M.ℒ.pow a).pull p_ℂ = ((M.ℒ.pow a).pull ι_gen).pull M.p_gen from by
        simp [p_ℂ, LineBundle.pull_comp]) hF₀_li_E'
    have h_fun : (fun j ↦ pullSections (R_v.subtype.comp M.ψ') M.h_pb_ℂ.w rfl (F₀ j)) =
        (fun j ↦ pullSections M.ι' M.h_pb_gen.w
          (show (M.ℒ.pow a).pull p_ℂ = ((M.ℒ.pow a).pull ι_gen).pull M.p_gen from by
            simp [p_ℂ, LineBundle.pull_comp])
          (pullSections (algebraMap M.V' M.E') (isPullback_genericFiber M.V' M.E' M.𝒜.toOver.hom).w
            rfl (F₀ j))) := by
      funext j
      refine H0_ext fun {i} _ _ R t _ ↦ ?_
      change (F₀ j).val i R (t ≫ p_ℂ) = (F₀ j).val i R ((t ≫ M.p_gen) ≫ ι_gen)
      rw [Category.assoc]
    rw [h_fun]
    exact h1
  let u_ℂ := X.u X.τ₀
  have h_sep : IsSeparatingFamily (atGeneric u_ℂ.expMap) :=
    New.Variety.isSeparatingFamily_atGeneric_of_surjective u_ℂ.surjective
  have h_pt_w (z : RMComplexSpace F) : atGeneric u_ℂ.expMap z ≫ A_ℂ.hom = 𝟙 (Spec (.of ℂ)) :=
    (u_ℂ.expMap z).w
  obtain ⟨F', j_pt, P_pt, hP_pt, hF'_det, hF'_li_sp⟩ :=
    exists_unimodular_basis_pow M.𝒜 M.ℒ arc.v M.ψ' M.ι' M.hψ'_eq M.h_pb_ℂ.w h_pt_w h_sep F₀ hF₀_li
  have hF'_li_ℂ : LinearIndependent ℂ (fun j ↦
      pullSections (R_v.subtype.comp M.ψ') M.h_pb_ℂ.w (lineBundle_pull_pow M.ℒ p_ℂ a).symm (F' j)) := by
    rw [linearIndependent_iff']
    intro t c_vec hc j₀ hj₀
    let Q_pt (l : Fin d) : Spec (.of ℂ) ⟶ A_ℂ.left :=
      M.h_pb_ℂ.lift (specMap R_v.subtype ≫ (P_pt l).left) (𝟙 (Spec (.of ℂ))) (by
        rw [Category.assoc, (P_pt l).w]
        change Spec.map (CommRingCat.ofHom R_v.subtype) ≫ Spec.map (CommRingCat.ofHom M.ψ') =
          Spec.map (CommRingCat.ofHom (arc.v.valuationSubring.subtype.comp M.ψ'))
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp])
    have h_mat_eq (l : Fin d) :
        ∑ j ∈ t, c_vec j * ((F' j).val (fun _ ↦ j_pt l) (.of R_v) (P_pt l).left : ℂ) = 0 := by
      let ev_l : ((M.ℒ.pull p_ℂ).pow a).H0 ℂ →+ ℂ :=
        { toFun := fun g ↦ g.val (fun _ ↦ j_pt l) (.of ℂ) (Q_pt l)
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      have h0 := congrArg ev_l hc
      rw [map_sum, map_zero] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change _ = (c_vec j • pullSections (R_v.subtype.comp M.ψ') M.h_pb_ℂ.w
        (lineBundle_pull_pow M.ℒ p_ℂ a).symm (F' j)).val (fun _ ↦ j_pt l) (.of ℂ) (Q_pt l)
      rw [H0_smul, show Q_pt l ≫ A_ℂ.hom = 𝟙 (Spec (.of ℂ)) from M.h_pb_ℂ.lift_snd _ _ _,
        Spec.preimage_id, pullSections_apply_coe]
      rw [CommRingCat.hom_id, RingHom.id_apply, M.h_pb_ℂ.lift_fst]
      congr 1
      exact ((H0.isSection_val (F' j)).1 (fun _ ↦ j_pt l) (CommRingCat.ofHom R_v.subtype)
        (P_pt l).left ((landsIn_iInf _).2 fun _ ↦ hP_pt l)).symm
    let M_ℂ_mat : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.map (Matrix.of fun j l ↦ (F' j).val (fun _ ↦ j_pt l) (.of R_v) (P_pt l).left)
        R_v.subtype
    have hdet_ne : M_ℂ_mat.det ≠ 0 := by
      dsimp only [M_ℂ_mat]
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact fun h ↦ hF'_det (Subtype.ext h)
    let c_all : Fin d → ℂ := fun j ↦ if j ∈ t then c_vec j else 0
    have h_mulVec : M_ℂ_matᵀ *ᵥ c_all = 0 := by
      ext l
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M_ℂ_mat, Matrix.map_apply,
        Matrix.of_apply, Pi.zero_apply, c_all]
      conv_rhs => rw [← h_mat_eq l]
      refine (Finset.sum_subset (Finset.subset_univ t) fun j _ hj ↦ by simp [hj]).symm.trans ?_
      exact Finset.sum_congr rfl fun j hj ↦ by simp [hj, mul_comm]
    have hc_all0 : c_all = 0 :=
      (Matrix.eq_zero_of_mulVec_eq_zero (by rw [Matrix.det_transpose]; exact hdet_ne)) h_mulVec
    simpa [c_all, hj₀] using congrFun hc_all0 j₀
  have h_finrank_Mℂ : Module.finrank ℂ ((M_ℂ.pow a).H0 ℂ) = d := by
    rw [e_ℂ.finrank_eq, h_finrank_ℂ]
  have hF'_span_ℂ : Submodule.span ℂ (Set.range (fun j ↦
      pullSections (R_v.subtype.comp M.ψ') M.h_pb_ℂ.w (lineBundle_pull_pow M.ℒ p_ℂ a).symm (F' j))) = ⊤ := by
    have : Module.Finite ℂ ((M_ℂ.pow a).H0 ℂ) := Module.Finite.equiv e_ℂ.symm
    let b_Mℂ := Module.Basis.mk hF'_li_ℂ (le_of_eq (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hF'_li_ℂ, Fintype.card_fin, ← h_finrank_Mℂ])).symm)
    simpa [b_Mℂ] using b_Mℂ.span_eq
  exact ⟨d, F', e_ℂ, he_ℂ, hF'_li_sp, hF'_span_ℂ⟩

end Lib.HilbertModularForms.Geometry.Engine
