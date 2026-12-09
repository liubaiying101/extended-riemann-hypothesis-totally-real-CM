module

public import Lib.HilbertModularForms.Geometry.Engine.GAGA.Interface
public import Lib.HilbertModularForms.Silliman.Rationality.AugThetaForms
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeAnalytic
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.LatticeOrbitDet
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.LatticeOrbitLevel
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SubgroupKoecher
import Lib.HilbertModularForms.Geometry.Engine.RMHalfSpaceImmersion
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Complex Hodge Frame `anHodge` & Injectivity (`ComplexHodgeFrame`)
Equivariance (`HodgeFrameEquivariance`), `anHodge`, `anHodge_injective`, and RM lift builders
`hodgePullbackFamily_of_lift`, `hodgeFrameEquivariance_of_lift`.
-/
@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite Over TauCeti
  TauCeti.AlgebraicGeometry Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli New New.PointFn New.Variety TauCeti.HilbertModular
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

section Equivariance

variable {F : Type} [Field F] [NumberField F]

private def fiberEvalRaw {S : Scheme.{0}} (A : AbelianScheme S) (g k : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (hg : Fintype.card (InfinitePlace F) = g)
    {U : Scheme.{0}} (p_U : U ⟶ S) {W_U : U.Opens}
    (t : Γ((Scheme.Modules.pullback p_U).obj (globalHodgeLinePow S A g k).obj, W_U))
    (η : Spec (.of ℂ) ⟶ U) (hW_U : New.LandsIn η W_U)
    (inst : New.AddObj (A.baseChange (η ≫ p_U)).toOver)
    (u : letI := inst; Uniformisation (A.baseChange (η ≫ p_U)).toOver (RMComplexSpace F))
    (h0 : (A.baseChange (η ≫ p_U)).zeroSection = (u.expMap 0).left) : ℂ :=
  let _ := inst
  let _ := smooth_baseChange A g (η ≫ p_U)
  let hle : ⊤ ≤ η ⁻¹ᵁ W_U := ((landsIn_iff_preimage_eq_top _ _).mp hW_U).ge
  let L_S := globalHodgeLinePow S A g k
  let s₁ := η.pullbackSectionsLE ((Scheme.Modules.pullback p_U).obj L_S.obj) W_U ⊤ hle t
  let s₂ := ((Scheme.Modules.pullbackComp η p_U).hom.app L_S.obj).app ⊤ s₁
  let e_fib := eqToIso (InvertibleSheaf.pullback_obj_obj (η ≫ p_U) L_S).symm ≪≫
    (SheafOfModules.isInvertible _).ι.mapIso
      (globalHodgeLinePowPullbackIso S A g k ℂ (η ≫ p_U))
  hodgeLinePowComplexEval u h0 g hg k (e_fib.hom.app ⊤ s₂)

private lemma hodgeEval_eq_fiberEvalRaw (H : HodgeSectionFamily F)
    [Module ℂ Γ(H.ℒ.obj, ⊤)]
    (hMod : letI : H.fam.Y.Over (Spec (.of ℂ)) := ⟨H.fam.sY⟩
      ∀ (c : ℂ) (s : Γ(H.ℒ.obj, ⊤)),
        c • s = ((H.fam.Y.baseRingToStructurePresheaf ℂ).app (op ⊤)).hom c • s)
    (s : Γ(H.ℒ.obj, ⊤)) (τ : HilbertHalfSpace F) :
    (hodgeEval H hMod s).1 τ =
      fiberEvalRaw H.fam.A H.fam.g H.k H.fam.hg H.fam.p_U
        (H.eU.hom.app (H.fam.U.ι ⁻¹ᵁ ⊤) (H.fam.U.ι.pullbackSections H.ℒ.obj ⊤ s))
        (H.fam.D.η τ) (fun _ _ ↦ trivial) (H.fam.h_add τ) (H.fam.u τ) (H.fam.h0 τ) := by
  let τ₁ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)
  have hτ : τ₁ = τ := funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
  let t := H.eU.hom.app (H.fam.U.ι ⁻¹ᵁ ⊤) (H.fam.U.ι.pullbackSections H.ℒ.obj ⊤ s)
  have hlhs : (hodgeEval H hMod s).1 τ =
      fiberEvalRaw H.fam.A H.fam.g H.k H.fam.hg H.fam.p_U t
        (H.fam.D.η τ₁) (fun _ _ ↦ trivial) (H.fam.h_add τ₁) (H.fam.u τ₁) (H.fam.h0 τ₁) := rfl
  rw [hlhs]
  exact congrArg (fun τ' : HilbertHalfSpace F ↦
    fiberEvalRaw H.fam.A H.fam.g H.k H.fam.hg H.fam.p_U t
      (H.fam.D.η τ') (fun _ _ ↦ trivial) (H.fam.h_add τ') (H.fam.u τ') (H.fam.h0 τ')) hτ

private lemma fiberEvalRaw_comp {S : Scheme.{0}} (A : AbelianScheme S) (g k : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (hg : Fintype.card (InfinitePlace F) = g)
    {U : Scheme.{0}} (p_U : U ⟶ S) {W_U : U.Opens}
    (t : Γ((Scheme.Modules.pullback p_U).obj (globalHodgeLinePow S A g k).obj, W_U))
    {p₁ p₂ : Spec (.of ℂ) ⟶ U} (hp : p₁ = p₂)
    (hW₁ : New.LandsIn p₁ W_U) (hW₂ : New.LandsIn p₂ W_U)
    (inst₁ : New.AddObj (A.baseChange (p₁ ≫ p_U)).toOver)
    (inst₂ : New.AddObj (A.baseChange (p₂ ≫ p_U)).toOver)
    (hinst : inst₁ ≍ inst₂)
    (u₁ : letI := inst₁; Uniformisation (A.baseChange (p₁ ≫ p_U)).toOver (RMComplexSpace F))
    (u₂ : letI := inst₂; Uniformisation (A.baseChange (p₂ ≫ p_U)).toOver (RMComplexSpace F))
    (h0₁ : (A.baseChange (p₁ ≫ p_U)).zeroSection = (u₁.expMap 0).left)
    (h0₂ : (A.baseChange (p₂ ≫ p_U)).zeroSection = (u₂.expMap 0).left)
    (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F)
    (hΦ : ∀ z, (hp ▸ (u₁.expMap z :
        𝟙_ (Over (Spec (.of ℂ))) ⟶ (A.baseChange (p₁ ≫ p_U)).toOver)) = u₂.expMap (Φ z)) :
    fiberEvalRaw A g k hg p_U t p₁ hW₁ inst₁ u₁ h0₁ =
      Φ.toLinearMap.det ^ k * fiberEvalRaw A g k hg p_U t p₂ hW₂ inst₂ u₂ h0₂ := by
  subst hp; cases hinst; have _ := smooth_baseChange A g (p₁ ≫ p_U)
  exact hodgeLinePowComplexEval_comp h0₁ h0₂ g hg Φ hΦ k _

/-- Comparison of `hodgeEval H hMod s` at two points `τ₁, τ₂ : ℍ^F` with `H.fam.D.η τ₁ = H.fam.D.η τ₂`
whose uniformisations differ by `Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F`. -/
theorem hodgeEval_comp_of_η_eq (H : HodgeSectionFamily F)
    [Module ℂ Γ(H.ℒ.obj, ⊤)]
    (hMod : letI : H.fam.Y.Over (Spec (.of ℂ)) := ⟨H.fam.sY⟩
      ∀ (c : ℂ) (s : Γ(H.ℒ.obj, ⊤)),
        c • s = ((H.fam.Y.baseRingToStructurePresheaf ℂ).app (op ⊤)).hom c • s)
    {τ₁ τ₂ : HilbertHalfSpace F} (hη : H.fam.D.η τ₁ = H.fam.D.η τ₂)
    (h_add_eq : H.fam.h_add τ₁ ≍ H.fam.h_add τ₂)
    (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F)
    (hΦ : ∀ z, (hη ▸ (letI := H.fam.h_add τ₁; ((H.fam.u τ₁).expMap z :
        𝟙_ (Over (Spec (.of ℂ))) ⟶ (H.fam.A.baseChange (H.fam.D.η τ₁ ≫ H.fam.p_U)).toOver))) =
      (letI := H.fam.h_add τ₂; (H.fam.u τ₂).expMap (Φ z)))
    (s : Γ(H.ℒ.obj, ⊤)) :
    (hodgeEval H hMod s).1 τ₁ = Φ.toLinearMap.det ^ H.k * (hodgeEval H hMod s).1 τ₂ := by
  rw [hodgeEval_eq_fiberEvalRaw H hMod s τ₁, hodgeEval_eq_fiberEvalRaw H hMod s τ₂]
  exact fiberEvalRaw_comp H.fam.A H.fam.g H.k H.fam.hg H.fam.p_U _ hη _ _
    (H.fam.h_add τ₁) (H.fam.h_add τ₂) h_add_eq (H.fam.u τ₁) (H.fam.u τ₂)
    (H.fam.h0 τ₁) (H.fam.h0 τ₂) Φ hΦ

/-- `hodgeEval` is injective by local trivialization of `H.ℒ`, nonvanishing of
`trivializationGenerator`, and injectivity of `evChartOpenRing`. -/
theorem hodgeEval_injective (H : HodgeSectionFamily F)
    [Module ℂ Γ(H.ℒ.obj, ⊤)]
    (hMod : letI : H.fam.Y.Over (Spec (.of ℂ)) := ⟨H.fam.sY⟩
      ∀ (c : ℂ) (s : Γ(H.ℒ.obj, ⊤)),
        c • s = ((H.fam.Y.baseRingToStructurePresheaf ℂ).app (op ⊤)).hom c • s) :
    Function.Injective (hodgeEval H hMod) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  have htop_eval : ∀ {z : InfinitePlace F → ℂ} (hz : z ∈ chartOpen H.fam.D ⊤),
      (hodgeEvalOpen H ⊤ s).eval hz = 0 := by
    intro z hz
    have hz_half : z ∈ halfSpaceSet F := (chartOpen_top H.fam.D).subset hz
    let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    have hτ := congrArg (fun f : HolomorphicHalfSpaceRing F ↦ f.1 τ) hs
    have hz_eq : (fun w ↦ (τ w : ℂ)) = z :=
      funext fun w ↦ congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz_half w))
    change (hodgeEvalOpen H ⊤ s).eval _ = 0 at hτ
    simpa only [hz_eq] using hτ
  refine TopCat.Presheaf.section_ext ⟨H.ℒ.obj.presheaf, H.ℒ.obj.isSheaf⟩ ⊤ s 0 fun x _ ↦ ?_
  obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization H.ℒ.obj x
  let a : Γ(H.fam.Y, V) :=
    Scheme.Modules.trivializationCoordinate H.ℒ.obj t (𝟙 V) (H.ℒ.obj.presheaf.map V.leTop.op s)
  let g_triv : Γ(H.ℒ.obj, V) := Scheme.Modules.trivializationGenerator H.ℒ.obj t
  have hs_V : H.ℒ.obj.presheaf.map V.leTop.op s = a • g_triv := by
    have h := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
      H.ℒ.obj t (𝟙 V) (H.ℒ.obj.presheaf.map V.leTop.op s)
    rwa [op_id, H.ℒ.obj.presheaf.map_id, ConcreteCategory.id_apply] at h
  have ha_ev : evChartOpenRing H.fam.D V a = 0 := by
    ext z hz
    have h_zero : (hodgeEvalOpen H V (H.ℒ.obj.presheaf.map V.leTop.op s)).eval hz = 0 := by
      rw [hodgeEvalOpen_map]
      exact htop_eval (chartOpen_mono H.fam.D le_top hz)
    rw [hs_V, hodgeEvalOpen_smul, HolomorphicOnOpen.eval_mul] at h_zero
    have h_g_ne : (hodgeEvalOpen H V g_triv).eval hz ≠ 0 :=
      hodgeEvalOpen_ne_zero_of_le_nonvanishingLocus H g_triv
        (Scheme.Modules.nonvanishingLocus_trivializationGenerator t).ge hz
    simpa using (mul_eq_zero.mp h_zero).resolve_right h_g_ne
  have ha0 : a = 0 := hevChartOpenRing_injective H.fam.D V (ha_ev.trans (map_zero _).symm)
  have hsV0 : H.ℒ.obj.presheaf.map V.leTop.op s = 0 := by
    rw [hs_V, ha0, zero_smul]
  rw [← H.ℒ.obj.presheaf.germ_res_apply V.leTop x hxV s, hsV0, map_zero, map_zero]

end Equivariance

section HodgeFrameMap

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Automorphy-factor equivariance data for `H : HodgeSectionFamily F` under `Γ`. -/
structure HodgeFrameEquivariance (H : HodgeSectionFamily F)
    (Γ : Subgroup (GL (Fin 2) F)) : Prop where
  η_fix : ∀ (γ : GL (Fin 2) F), γ ∈ Γ → ∀ τ : HilbertHalfSpace F,
    H.fam.D.η (γ • τ) = H.fam.D.η τ
  add_eq : ∀ {τ₁ τ₂ : HilbertHalfSpace F},
    H.fam.D.η τ₁ = H.fam.D.η τ₂ → H.fam.h_add τ₁ ≍ H.fam.h_add τ₂
  auto : ∀ (γ : GL (Fin 2) F) (hγ : γ ∈ Γ) (τ : HilbertHalfSpace F),
    ∃ Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F,
      (∀ z, ((η_fix γ hγ τ) ▸ (letI := H.fam.h_add (γ • τ); ((H.fam.u (γ • τ)).expMap z :
          𝟙_ (Over (Spec (.of ℂ))) ⟶
            (H.fam.A.baseChange (H.fam.D.η (γ • τ) ≫ H.fam.p_U)).toOver))) =
        (letI := H.fam.h_add τ; (H.fam.u τ).expMap (Φ z))) ∧
      automorphyFactor (H.k : ℤ) γ τ * Φ.toLinearMap.det ^ H.k = 1

/-- Complex Hodge-frame map `anHodge : Γ(H.ℒ.obj, ⊤) →ₗ[ℂ] ClassicalSubgroupForms Γ (H.k : ℤ)`
for `2 ≤ [F : ℚ]` and a finite-index subgroup `Γ ≤ GammaPrincipal P 1 cl`. -/
def anHodge (H : HodgeSectionFamily F) (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (cl : NarrowClassGroup F) {Γ : Subgroup (GL (Fin 2) F)}
    (hΓ_le : Γ ≤ GammaPrincipal P 1 cl)
    (hΓ_fin : (Γ.subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex)
    [Module ℂ Γ(H.ℒ.obj, ⊤)]
    (hMod : letI : H.fam.Y.Over (Spec (.of ℂ)) := ⟨H.fam.sY⟩
      ∀ (c : ℂ) (s : Γ(H.ℒ.obj, ⊤)),
        c • s = ((H.fam.Y.baseRingToStructurePresheaf ℂ).app (op ⊤)).hom c • s)
    (eqv : HodgeFrameEquivariance H Γ) :
    Γ(H.ℒ.obj, ⊤) →ₗ[ℂ] ClassicalSubgroupForms Γ (H.k : ℤ) where
  toFun s := ⟨(hodgeEval H hMod s).1,
    koecher_mem_classicalSubgroupForms_of_finiteIndex hF P cl hΓ_le hΓ_fin
      (hodgeEval H hMod s).2 fun γ hγ ↦ by
        ext τ
        obtain ⟨Φ, hΦ, hdet⟩ := eqv.auto γ hγ τ
        have hcomp := hodgeEval_comp_of_η_eq H hMod (eqv.η_fix γ hγ τ)
          (eqv.add_eq (eqv.η_fix γ hγ τ)) Φ hΦ s
        change automorphyFactor (H.k : ℤ) γ τ * (hodgeEval H hMod s).1 (γ • τ) =
          (hodgeEval H hMod s).1 τ
        rw [hcomp, ← mul_assoc, hdet, one_mul]⟩
  map_add' s₁ s₂ := by
    apply Subtype.ext; ext τ
    change (hodgeEval H hMod (s₁ + s₂)).1 τ =
      (hodgeEval H hMod s₁).1 τ + (hodgeEval H hMod s₂).1 τ
    rw [(hodgeEval H hMod).map_add]; rfl
  map_smul' c s := by
    apply Subtype.ext; ext τ
    change (hodgeEval H hMod (c • s)).1 τ = c * (hodgeEval H hMod s).1 τ
    rw [(hodgeEval H hMod).map_smul]; rfl

@[simp]
lemma anHodge_apply (H : HodgeSectionFamily F) (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (cl : NarrowClassGroup F) {Γ : Subgroup (GL (Fin 2) F)}
    (hΓ_le : Γ ≤ GammaPrincipal P 1 cl)
    (hΓ_fin : (Γ.subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex)
    [Module ℂ Γ(H.ℒ.obj, ⊤)]
    (hMod : letI : H.fam.Y.Over (Spec (.of ℂ)) := ⟨H.fam.sY⟩
      ∀ (c : ℂ) (s : Γ(H.ℒ.obj, ⊤)),
        c • s = ((H.fam.Y.baseRingToStructurePresheaf ℂ).app (op ⊤)).hom c • s)
    (eqv : HodgeFrameEquivariance H Γ) (s : Γ(H.ℒ.obj, ⊤)) :
    (anHodge H hF P cl hΓ_le hΓ_fin hMod eqv s).1 = (hodgeEval H hMod s).1 := rfl

/-- `anHodge` is injective. -/
theorem anHodge_injective (H : HodgeSectionFamily F) (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (cl : NarrowClassGroup F) {Γ : Subgroup (GL (Fin 2) F)}
    (hΓ_le : Γ ≤ GammaPrincipal P 1 cl)
    (hΓ_fin : (Γ.subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex)
    [Module ℂ Γ(H.ℒ.obj, ⊤)]
    (hMod : letI : H.fam.Y.Over (Spec (.of ℂ)) := ⟨H.fam.sY⟩
      ∀ (c : ℂ) (s : Γ(H.ℒ.obj, ⊤)),
        c • s = ((H.fam.Y.baseRingToStructurePresheaf ℂ).app (op ⊤)).hom c • s)
    (eqv : HodgeFrameEquivariance H Γ) :
    Function.Injective (anHodge H hF P cl hΓ_le hΓ_fin hMod eqv) :=
  fun _ _ h ↦ hodgeEval_injective H hMod
    (Subtype.ext (congrArg (fun f : ClassicalSubgroupForms Γ (H.k : ℤ) ↦ f.1) h))

end HodgeFrameMap

section ConcreteRMFamilyBuilder

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma rmAbelian_zeroSection_eq_expMap_zero {S : Scheme.{0}}
    (A : AbelianScheme S) [New.IsAbelianScheme A.toOver] [ModuleObj (𝓞 F) A.toOver]
    (h_zero : (0 : 𝟙_ (Over S) ⟶ A.toOver).left = A.zeroSection)
    (q : Spec (.of ℂ) ⟶ S)
    (u : Uniformisation ((Over.pullback q).obj A.toOver) (RMComplexSpace F)) :
    (A.baseChange q).zeroSection = (u.expMap 0).left := by
  rw [map_zero, AbelianScheme.zeroSection_baseChange]
  let gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := A.toOver) q
  have h1 := congrArg CommaMorphism.left (map_zero (gbc.pointEquiv (T := 𝟙_ (Over (Spec (.of ℂ))))))
  rw [gbc.pointEquiv_apply] at h1
  change (((0 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (Over.pullback q).obj A.toOver)).left ≫
      pullback.fst A.toOver.hom q) =
    ((0 : (Over.map q).obj (𝟙_ (Over (Spec (.of ℂ)))) ⟶ A.toOver)).left at h1
  have h0 : (0 : (Over.map q).obj (𝟙_ (Over (Spec (.of ℂ)))) ⟶ A.toOver) =
      SemiCartesianMonoidalCategory.toUnit ((Over.map q).obj (𝟙_ (Over (Spec (.of ℂ))))) ≫
        (0 : 𝟙_ (Over S) ⟶ A.toOver) := by simp
  rw [h0, Over.comp_left, h_zero] at h1
  apply pullback.hom_ext
  · rw [pullback.lift_fst]; exact h1.symm
  · rw [pullback.lift_snd]
    exact (Over.w (0 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (Over.pullback q).obj A.toOver)).symm

omit [IsTotallyReal F] in
lemma transportUniformisation_expMap_fst {S : Scheme.{0}} {A : Over S}
    [New.IsAbelianScheme A] {η₁ η₂ : Spec (CommRingCat.of ℂ) ⟶ S} (hη : η₁ = η₂)
    (u : Uniformisation ((Over.pullback η₁).obj A) (RMComplexSpace F)) (z : RMComplexSpace F) :
    ((transportUniformisation hη u).expMap z).left ≫ Limits.pullback.fst A.hom η₂ =
      (u.expMap z).left ≫ Limits.pullback.fst A.hom η₁ := by
  subst hη; rfl

@[instance_reducible]
def liftAddObjRM
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (q : Spec (.of ℂ) ⟶ X.U_ab.toScheme) :
    New.AddObj ((rmAbelianScheme X).baseChange q).toOver :=
  @pullbackAddObj _ _ q X.A_U X.isAbelian.toAddObj

/-- Build `HodgePullbackFamily F` on any normal integral `ℂ`-scheme `Y` with open locus `U ⊆ Y`
lifting `X.ηU` along `p_U : U ⟶ X.U_ab`. -/
def hodgePullbackFamily_of_lift (P : PolarizationData F) (cl : NarrowClassGroup F)
    {p0 : ℕ} {e : F} {he : IsOddPolChoice (P.t cl) p0 e} {n r : ℕ} {hn : Odd n}
    {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex (P.t cl) e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (Y : Scheme.{0}) [AlgebraicGeometry.IsIntegral Y] (U : Y.Opens) [Nonempty U]
    (sY : Y ⟶ Spec (.of ℂ)) (D : ComplexUniformisationData F Y U sY)
    (p_U : U.toScheme ⟶ X.U_ab.toScheme)
    (hp_η : ∀ τ : HilbertHalfSpace F, D.η τ ≫ p_U = X.ηU τ) :
    HodgePullbackFamily F where
  S := X.U_ab.toScheme
  A := rmAbelianScheme X
  g := Module.finrank ℚ F
  instSmoothA := X.relDim
  hg := (Fintype.card_eq.mpr ⟨(rmPlaceEquiv F).symm⟩).trans (Fintype.card_fin _)
  Y := Y
  U := U
  sY := sY
  D := D
  p_U := p_U
  h_add τ := liftAddObjRM X (D.η τ ≫ p_U)
  u τ := transportUniformisation (A := X.A_U) (hp_η τ).symm (X.u τ)
  h0 τ :=
    @rmAbelian_zeroSection_eq_expMap_zero F _ _ X.U_ab.toScheme (rmAbelianScheme X)
      X.isAbelian X.rmModule rfl (D.η τ ≫ p_U)
      (transportUniformisation (A := X.A_U) (hp_η τ).symm (X.u τ))
  h_u_hol z₀ hz₀ := by
    have hhol := rmUniformisation_holomorphicAt (P.t cl) he hn hr hr1 i ιO X hz₀ 0
    have heq : (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
          let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (q.1 w)
          ((transportUniformisation (A := X.A_U) (hp_η τ).symm (X.u τ)).expMap q.2).left ≫
            Limits.pullback.fst (rmAbelianScheme X).toOver.hom (D.η τ ≫ p_U)) =
        (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
          let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (q.1 w)
          New.atGeneric (X.u τ).expMap q.2 ≫
            ((Over.mapPullbackAdj (X.ηU τ)).counit.app X.A_U).left) := by
      ext1 q
      exact transportUniformisation_expMap_fst (A := X.A_U) (hp_η _).symm (X.u _) q.2
    exact heq.symm ▸ hhol

private lemma liftAddObjRM_heq
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {q₁ q₂ : Spec (.of ℂ) ⟶ X.U_ab.toScheme} (hq : q₁ = q₂) :
    liftAddObjRM X q₁ ≍ liftAddObjRM X q₂ := by
  subst hq; rfl

omit [IsTotallyReal F] in
private lemma expMap_transport_eq {S U : Scheme.{0}} {A : Over S}
    [New.IsAbelianScheme A] (p_U : U ⟶ S)
    {η₁ η₂ : Spec (.of ℂ) ⟶ U} {ξ₁ ξ₂ : Spec (.of ℂ) ⟶ S}
    (h1 : η₁ = η₂) (h2 : η₁ ≫ p_U = ξ₁) (h3 : ξ₁ = ξ₂) (h4 : ξ₂ = η₂ ≫ p_U)
    (u : Uniformisation ((Over.pullback ξ₁).obj A) (RMComplexSpace F))
    (z : RMComplexSpace F) :
    (h1 ▸ ((transportUniformisation h2.symm u).expMap z :
        𝟙_ (Over (Spec (.of ℂ))) ⟶ (Over.pullback (η₁ ≫ p_U)).obj A)) =
      (transportUniformisation h4 (transportUniformisation h3 u)).expMap z := by
  subst h1; subst h3
  have hsub : h2 = h4.symm := Subsingleton.elim _ _
  subst hsub; subst h4; rfl

omit [IsTotallyReal F] in
private lemma expMap_transport_right {S : Scheme.{0}} {A : Over S}
    [New.IsAbelianScheme A] {ξ₁ ξ₂ η : Spec (.of ℂ) ⟶ S}
    (hX : ξ₁ = ξ₂) (hη : ξ₂ = η)
    (u₁ : Uniformisation ((Over.pullback ξ₁).obj A) (RMComplexSpace F))
    (u₂ : Uniformisation ((Over.pullback ξ₂).obj A) (RMComplexSpace F))
    {Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F}
    (hΦ : ∀ z, (transportUniformisation hX u₁).expMap z = u₂.expMap (Φ z))
    (z : RMComplexSpace F) :
    (transportUniformisation hη (transportUniformisation hX u₁)).expMap z =
      (transportUniformisation hη u₂).expMap (Φ z) := by
  subst hη; exact hΦ z

/-- Build `HodgeFrameEquivariance` for `H` over `hodgePullbackFamily_of_lift` when
`Γ ≤ augThetaLevelGroup P cl e n r hM` fixes `D.η`. -/
lemma hodgeFrameEquivariance_of_lift (P : PolarizationData F) (cl : NarrowClassGroup F)
    {p0 : ℕ} {e : F} {he : IsOddPolChoice (P.t cl) p0 e} {n r : ℕ} {hn : Odd n}
    {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex (P.t cl) e (r ^ i * (r * r * n)))]
    (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0)
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (Y : Scheme.{0}) [AlgebraicGeometry.IsIntegral Y] (U : Y.Opens) [Nonempty U]
    (sY : Y ⟶ Spec (.of ℂ)) (D : ComplexUniformisationData F Y U sY)
    (p_U : U.toScheme ⟶ X.U_ab.toScheme)
    (hp_η : ∀ τ : HilbertHalfSpace F, D.η τ ≫ p_U = X.ηU τ)
    {Γ : Subgroup (GL (Fin 2) F)} (hΓ_sub : Γ ≤ augThetaLevelGroup P cl e n r hM)
    (hη_fix : ∀ (γ : GL (Fin 2) F), γ ∈ Γ → ∀ τ : HilbertHalfSpace F, D.η (γ • τ) = D.η τ)
    (H : HodgeSectionFamily F)
    (hH_fam : H.fam = hodgePullbackFamily_of_lift P cl X Y U sY D p_U hp_η) :
    HodgeFrameEquivariance H Γ := by
  cases H with | mk fam k ℒ eU =>
  dsimp only at hH_fam; subst hH_fam
  refine ⟨hη_fix, fun hη ↦ liftAddObjRM_heq X (congrArg (· ≫ p_U) hη), fun γ hγ τ ↦ ?_⟩
  have hXη : X.ηU (γ • τ) = X.ηU τ := by rw [← hp_η (γ • τ), ← hp_η τ, hη_fix γ hγ τ]
  obtain ⟨Φ, hΦ_exp, -⟩ := exists_equiv_of_transported_uniformisation P cl X hXη
  refine ⟨Φ, fun z ↦ ?_,
    automorphyFactor_mul_det_eq_one_of_ηU_eq P cl he hn hr hr1 i hM X (hΓ_sub hγ) hXη Φ hΦ_exp k⟩
  exact (expMap_transport_eq (A := X.A_U) p_U (hη_fix γ hγ τ) (hp_η (γ • τ)) hXη
      (hp_η τ).symm (X.u (γ • τ)) z).trans
    (expMap_transport_right (A := X.A_U) hXη (hp_η τ).symm (X.u (γ • τ)) (X.u τ) hΦ_exp z)

end ConcreteRMFamilyBuilder

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
