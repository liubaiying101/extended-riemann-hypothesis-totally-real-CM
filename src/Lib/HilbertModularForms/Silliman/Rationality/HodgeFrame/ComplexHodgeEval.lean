module

public import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaLattice
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SpecCTools
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Complex Hodge Frame Evaluation at a Fibre Uniformisation (`ComplexHodgeEval`)

For an abelian scheme `A → Spec ℂ` of relative dimension `g = [F : ℚ]` equipped with a
uniformisation `u : Uniformisation A.toOver (RMComplexSpace F)`:

1. `uniformisationCotangentDual u`: `ℂ`-linear equivalence
   `RMComplexSpace F ≃ₗ[ℂ] Module.Dual ℂ Γ(cotangentAtZero A, ⊤)`, injective via
   `New.isFirstOrderConst_iff` and `(u.immersive 0).2`, surjective by `finrank` equality.
2. `uniformisationCotangentDual_comp`: chain rule under `u₁.expMap z = u₂.expMap (Φ z)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms
   Lib.HilbertModularForms.Geometry.RMModuli New
  New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

variable {F : Type} [Field F] [NumberField F]

/-- The `Spec ℂ`-over-scheme instance on an abelian scheme `A → Spec ℂ`. -/
abbrev abelianOverSpecC (A : AbelianScheme (Spec (.of ℂ))) : A.toScheme.Over (Spec (.of ℂ)) :=
  ⟨A.toOver.hom⟩

/-- The pulled-back cotangent sheaf `e^* Ω¹_{A/ℂ}` at the zero section of `A → Spec ℂ`. -/
abbrev cotangentAtZero (A : AbelianScheme (Spec (.of ℂ))) : (Spec (.of ℂ)).Modules :=
  letI := abelianOverSpecC A
  (Scheme.Modules.pullback A.zeroSection).obj (A.toScheme.relativeDifferentials ℂ)

/-- Pullback of the universal differential `ds` along `A.zeroSection`. -/
abbrev cotangentPullbackD (A : AbelianScheme (Spec (.of ℂ))) (W : A.toScheme.Opens)
    (s : Γ(A.toScheme, W)) : Γ(cotangentAtZero A, A.zeroSection ⁻¹ᵁ W) :=
  letI := abelianOverSpecC A
  A.zeroSection.pullbackSections (A.toScheme.relativeDifferentials ℂ) W
    ((A.toScheme.universalDerivation ℂ).d (X := op W) s)

private lemma eIso_app_smul {A : AbelianScheme (Spec (.of ℂ))} {E : (Spec (.of ℂ)).Modules}
    (eIso : cotangentAtZero A ≅ E) (c : ℂ) (s : Γ(cotangentAtZero A, ⊤)) :
    eIso.hom.app ⊤ (Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ)) c • s) =
      Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ)) c • eIso.hom.app ⊤ s := by
  rw [← Scheme.Modules.base_smul_globalSections, ← Scheme.Modules.base_smul_globalSections]
  exact eIso.hom.app_smul _ s

lemma cotangentAtZero_properties (A : AbelianScheme (Spec (.of ℂ))) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] :
    Module.Finite ℂ Γ(cotangentAtZero A, ⊤) ∧ Module.finrank ℂ Γ(cotangentAtZero A, ⊤) = g := by
  let _ := abelianOverSpecC A
  have _ : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of ℂ)) := ‹_›
  let E := (FiniteLocallyFreeSheaf.FixedRank.pullback A.zeroSection).obj
    (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials ℂ A.toScheme g)
  have hE : E.obj.obj = cotangentAtZero A := by
    dsimp only [E, cotangentAtZero]
    rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
      FiniteLocallyFreeSheaf.pullback_obj_obj,
      FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj]
  have eqv := Scheme.Modules.globalSectionsModuleSpecΓLinearEquiv E.obj.obj
  have hfin : Module.Finite ℂ (moduleSpecΓFunctor.obj E.obj.obj) :=
    (FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ E.obj).1
  have hfree : Module.Free ℂ (moduleSpecΓFunctor.obj E.obj.obj) :=
    FiniteLocallyFreeSheaf.free_moduleSpecΓ E.obj
  have hfin_E : Module.Finite ℂ Γ(E.obj.obj, ⊤) := Module.Finite.equiv eqv.symm
  have hrk_E : Module.finrank ℂ Γ(E.obj.obj, ⊤) = g := by
    rw [eqv.finrank_eq,
      FiniteLocallyFreeSheaf.finrank_moduleSpecΓ E.obj (Classical.arbitrary (Spec (.of ℂ))),
      E.rank_apply]
  have eIso : cotangentAtZero A ≅ E.obj.obj := eqToIso hE.symm
  let eLin : Γ(cotangentAtZero A, ⊤) ≃ₗ[ℂ] Γ(E.obj.obj, ⊤) :=
    { toFun s := eIso.hom.app ⊤ s, invFun s := eIso.inv.app ⊤ s
      map_add' s₁ s₂ := map_add (eIso.hom.app ⊤).hom s₁ s₂
      map_smul' c s := by rw [RingHom.id_apply]; exact eIso_app_smul eIso c s
      left_inv s := by
        dsimp only; rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
          eIso.hom_inv_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
      right_inv s := by
        dsimp only; rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
          eIso.inv_hom_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] }
  exact ⟨Module.Finite.equiv eLin.symm, eLin.finrank_eq.trans hrk_E⟩

private lemma near_expMap_zero {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left)
    {W : A.toScheme.Opens} (hW : New.LandsIn A.zeroSection W) (s : Γ(A.toScheme, W)) :
    (∀ᶠ z in 𝓝 (0 : RMComplexSpace F), New.LandsIn (u.expMap z).left W) ∧
      DifferentiableAt ℂ (fun z : RMComplexSpace F ↦ ofSection s (.of ℂ) (u.expMap z).left) 0 := by
  have hW0 : New.LandsIn (New.atGeneric u.expMap 0) W := by
    simpa only [New.atGeneric_eq, ← h0] using hW
  have hreg := (u.immersive 0).1 (PointFn.isRegularOn_ofSection s) hW0
  exact ⟨hreg.1, hreg.2.differentiableAt⟩

/-- Derivative of `u.expMap` at `0` in direction `v : RMComplexSpace F`, as a `ℂ`-derivation of
`𝒪_A` with values in `e_* 𝒪_{Spec ℂ}`. -/
def uniformisationPushforwardDeriv {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left)
    (v : RMComplexSpace F) :
    ((Scheme.Modules.pushforward A.zeroSection).obj (𝟙_ (Spec (.of ℂ)).Modules)).Derivation ℂ where
  d {U} :=
    { toFun s := toSpecℂ (A.zeroSection ⁻¹ᵁ U.unop)
        (fderiv ℂ (fun z : RMComplexSpace F ↦ ofSection s (.of ℂ) (u.expMap z).left) 0 v)
      map_zero' := by
        have hzero : (fun z : RMComplexSpace F ↦
            ofSection (0 : Γ(A.toScheme, U.unop)) (.of ℂ) (u.expMap z).left) = 0 := by
          ext z; by_cases hz : New.LandsIn (u.expMap z).left U.unop
          · rw [ofSection_eq hz, map_zero, Pi.zero_apply]
          · rw [ofSection_eq_zero hz, Pi.zero_apply]
        change toSpecℂ (A.zeroSection ⁻¹ᵁ U.unop)
          (fderiv ℂ (fun z ↦ ofSection (0 : Γ(A.toScheme, U.unop)) (.of ℂ) (u.expMap z).left) 0 v) = 0
        rw [hzero, fderiv_zero]; simp
      map_add' a b := by
        by_cases hU : New.LandsIn A.zeroSection U.unop
        · obtain ⟨hnear, ha⟩ := near_expMap_zero u h0 hU a
          have hb := (near_expMap_zero u h0 hU b).2
          have hcongr : (fun z ↦ ofSection (a + b) (.of ℂ) (u.expMap z).left) =ᶠ[𝓝 0]
              (fun z ↦ ofSection a (.of ℂ) (u.expMap z).left +
                ofSection b (.of ℂ) (u.expMap z).left) :=
            hnear.mono fun z hz ↦ by
              dsimp only; rw [ofSection_eq hz, ofSection_eq hz, ofSection_eq hz, map_add]
          rw [hcongr.fderiv_eq, fderiv_fun_add ha hb, add_apply, map_add]
          rfl
        · have : Subsingleton Γ(Spec (.of ℂ), A.zeroSection ⁻¹ᵁ U.unop) :=
            toSpecℂ_bot_subsingleton (preimage_isEmpty_of_not_landsIn A.zeroSection U.unop hU)
          change toSpecℂ _ _ = toSpecℂ _ _ + toSpecℂ _ _
          exact Subsingleton.elim _ _ }
  d_mul {U} a b := by
    by_cases hU : New.LandsIn A.zeroSection U.unop
    · obtain ⟨hnear, ha⟩ := near_expMap_zero u h0 hU a
      have hb := (near_expMap_zero u h0 hU b).2
      have hcongr : (fun z ↦ ofSection (a * b) (.of ℂ) (u.expMap z).left) =ᶠ[𝓝 0]
          (fun z ↦ ofSection a (.of ℂ) (u.expMap z).left *
            ofSection b (.of ℂ) (u.expMap z).left) :=
        hnear.mono fun z hz ↦ by
          dsimp only; rw [ofSection_eq hz, ofSection_eq hz, ofSection_eq hz, map_mul]
      have ha_ev : ofSection a (.of ℂ) (u.expMap 0).left = ofSection a (.of ℂ) A.zeroSection := by
        rw [← h0]
      have hb_ev : ofSection b (.of ℂ) (u.expMap 0).left = ofSection b (.of ℂ) A.zeroSection := by
        rw [← h0]
      change toSpecℂ (A.zeroSection ⁻¹ᵁ U.unop) _ =
        (A.zeroSection.app U.unop).hom a * toSpecℂ (A.zeroSection ⁻¹ᵁ U.unop) _ +
          (A.zeroSection.app U.unop).hom b * toSpecℂ (A.zeroSection ⁻¹ᵁ U.unop) _
      rw [hcongr.fderiv_eq, fderiv_fun_mul ha hb, add_apply, _root_.smul_apply, _root_.smul_apply,
        smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, ha_ev, hb_ev,
        toSpecℂ_ofSection A.zeroSection hU a, toSpecℂ_ofSection A.zeroSection hU b]
    · have : Subsingleton Γ(Spec (.of ℂ), A.zeroSection ⁻¹ᵁ U.unop) :=
        toSpecℂ_bot_subsingleton (preimage_isEmpty_of_not_landsIn A.zeroSection U.unop hU)
      change toSpecℂ _ _ = _; exact Subsingleton.elim _ _
  d_map {U V} i a := by
    by_cases hV : New.LandsIn A.zeroSection V.unop
    · have hnear := (near_expMap_zero u h0 hV 0).1
      have hcongr : (fun z ↦ ofSection (A.toScheme.presheaf.map i a) (.of ℂ) (u.expMap z).left) =ᶠ[𝓝 0]
          (fun z ↦ ofSection a (.of ℂ) (u.expMap z).left) :=
        hnear.mono fun z hz ↦ ofSection_map a i hz
      change (((Scheme.ΓSpecIso (.of ℂ)).inv ≫
          (Spec (.of ℂ)).presheaf.map (homOfLE le_top).op).hom _) =
        (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (Spec (.of ℂ)).presheaf.map (homOfLE le_top).op ≫
          (Spec (.of ℂ)).presheaf.map ((TopologicalSpace.Opens.map A.zeroSection.base).map i.unop).op).hom _)
      rw [hcongr.fderiv_eq, ← Functor.map_comp, ← op_comp]; rfl
    · have : Subsingleton Γ(Spec (.of ℂ), A.zeroSection ⁻¹ᵁ V.unop) :=
        toSpecℂ_bot_subsingleton (preimage_isEmpty_of_not_landsIn A.zeroSection V.unop hV)
      change toSpecℂ _ _ = _; exact Subsingleton.elim _ _
  d_app {U} c := by
    dsimp only [Functor.op_obj, Functor.id_obj, unop_op]
    let _ := abelianOverSpecC A
    by_cases hU : New.LandsIn A.zeroSection U.unop
    · have hnear := (near_expMap_zero u h0 hU 0).1
      have hcongr : (fun z ↦ ofSection ((A.toScheme.baseRingToStructurePresheaf ℂ).app U c)
            (.of ℂ) (u.expMap z).left) =ᶠ[𝓝 0] fun _ ↦ c :=
        hnear.mono fun z hz ↦ by
          dsimp only
          have h_app : (A.toScheme.baseRingToStructurePresheaf ℂ).app U c =
              A.toOver.hom.appLE ⊤ U.unop (le_top : U.unop ≤ A.toOver.hom ⁻¹ᵁ ⊤)
                ((Scheme.ΓSpecIso (.of ℂ)).inv c) := by
            rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]; rfl
          have hover : (u.expMap z).left ≫ A.toOver.hom = Spec.map (𝟙 (CommRingCat.of ℂ)) := by
            rw [Spec.map_id]; exact (u.expMap z).w
          rw [h_app, ofSection_appLE A.toOver.hom (le_top : U.unop ≤ A.toOver.hom ⁻¹ᵁ ⊤) _ hz,
            hover, ofSection_ΓSpecIso_inv]; rfl
      change toSpecℂ (A.zeroSection ⁻¹ᵁ U.unop) _ = 0
      rw [hcongr.fderiv_eq]; simp
    · have : Subsingleton Γ(Spec (.of ℂ), A.zeroSection ⁻¹ᵁ U.unop) :=
        toSpecℂ_bot_subsingleton (preimage_isEmpty_of_not_landsIn A.zeroSection U.unop hU)
      change toSpecℂ _ _ = 0; exact Subsingleton.elim _ _

/-- Pullback-adjunction transpose `cotangentAtZero A ⟶ 𝟙_ (Spec (.of ℂ)).Modules` for
`v : RMComplexSpace F`. -/
def uniformisationCotangentHom {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left)
    (v : RMComplexSpace F) :
    cotangentAtZero A ⟶ 𝟙_ (Spec (.of ℂ)).Modules :=
  letI := abelianOverSpecC A
  ((Scheme.Modules.pullbackPushforwardAdjunction A.zeroSection).homEquiv _ _).symm
    ((A.toScheme.relativeDifferentialsHomEquiv ℂ _).symm
      (uniformisationPushforwardDeriv u h0 v))

lemma uniformisationCotangentHom_app_pullbackSections_d_raw
    {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left)
    (v : RMComplexSpace F) (W : A.toScheme.Opens) (s : Γ(A.toScheme, W)) :
    (uniformisationCotangentHom u h0 v).app (A.zeroSection ⁻¹ᵁ W) (cotangentPullbackD A W s) =
      toUnitSpecℂ (A.zeroSection ⁻¹ᵁ W)
        (fderiv ℂ (fun z : RMComplexSpace F ↦ ofSection s (.of ℂ) (u.expMap z).left) 0 v) := by
  let _ := abelianOverSpecC A
  refine ((Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply A.zeroSection
    (uniformisationCotangentHom u h0 v) W _).symm).trans ?_
  have htr : (Scheme.Modules.pullbackPushforwardAdjunction A.zeroSection).homEquiv _ _
        (uniformisationCotangentHom u h0 v) =
      (A.toScheme.relativeDifferentialsHomEquiv ℂ _).symm
        (uniformisationPushforwardDeriv u h0 v) :=
    Equiv.apply_symm_apply _ _
  rw [htr]
  exact congrArg (fun D : ((Scheme.Modules.pushforward A.zeroSection).obj
      (𝟙_ (Spec (.of ℂ)).Modules)).Derivation ℂ ↦ D.d (X := op W) s)
    (A.toScheme.relativeDifferentialsHomEquiv_symm_fac ℂ (uniformisationPushforwardDeriv u h0 v))

lemma uniformisationCotangentHom_add {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left)
    (v₁ v₂ : RMComplexSpace F) :
    uniformisationCotangentHom u h0 (v₁ + v₂) =
      uniformisationCotangentHom u h0 v₁ + uniformisationCotangentHom u h0 v₂ := by
  let _ := abelianOverSpecC A
  refine pullback_relativeDifferentials_hom_ext fun W s ↦ ?_
  rw [Scheme.Modules.Hom.add_app]
  change (uniformisationCotangentHom u h0 (v₁ + v₂)).app (A.zeroSection ⁻¹ᵁ W)
      (cotangentPullbackD A W s) =
    (uniformisationCotangentHom u h0 v₁).app (A.zeroSection ⁻¹ᵁ W) (cotangentPullbackD A W s) +
      (uniformisationCotangentHom u h0 v₂).app (A.zeroSection ⁻¹ᵁ W) (cotangentPullbackD A W s)
  rw [uniformisationCotangentHom_app_pullbackSections_d_raw,
    uniformisationCotangentHom_app_pullbackSections_d_raw,
    uniformisationCotangentHom_app_pullbackSections_d_raw, map_add, toUnitSpecℂ_add]

lemma uniformisationCotangentHom_smul {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left)
    (c : ℂ) (v : RMComplexSpace F) :
    uniformisationCotangentHom u h0 (c • v) =
      uniformisationCotangentHom u h0 v ≫
        Scheme.Modules.globalSectionsSmul (𝟙_ (Spec (.of ℂ)).Modules) (toSpecℂ ⊤ c) := by
  let _ := abelianOverSpecC A
  refine pullback_relativeDifferentials_hom_ext fun W s ↦ ?_
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.globalSectionsSmul_app,
    uniformisationCotangentHom_app_pullbackSections_d_raw,
    uniformisationCotangentHom_app_pullbackSections_d_raw]
  change toUnitSpecℂ (A.zeroSection ⁻¹ᵁ W) _ =
    ((Spec (.of ℂ)).presheaf.map (A.zeroSection ⁻¹ᵁ W).leTop.op).hom (toSpecℂ ⊤ c) •
      toUnitSpecℂ (A.zeroSection ⁻¹ᵁ W) _
  rw [(fderiv ℂ (fun z : RMComplexSpace F ↦ ofSection s (.of ℂ) (u.expMap z).left) 0).map_smul c v,
    smul_eq_mul, toUnitSpecℂ_smul_top]

lemma uniformisationCotangentHom_app_pullbackSections_d
    {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left)
    (v : RMComplexSpace F) {W : A.toScheme.Opens} (hW : New.LandsIn A.zeroSection W)
    (s : Γ(A.toScheme, W)) :
    fromUnitSpecℂ (((𝟙_ (Spec (.of ℂ)).Modules).presheaf.map
        (eqToHom ((landsIn_iff_preimage_eq_top A.zeroSection W).mp hW).symm).op)
      ((uniformisationCotangentHom u h0 v).app (A.zeroSection ⁻¹ᵁ W)
        (cotangentPullbackD A W s))) =
      fderiv ℂ (fun z : RMComplexSpace F ↦ ofSection s (.of ℂ) (u.expMap z).left) 0 v := by
  rw [fromUnitSpecℂ_apply, Scheme.Modules.structureSheafSectionsBaseLinearEquiv_apply]
  change fromSpecℂTop (((Spec (.of ℂ)).presheaf.map _).hom
    ((uniformisationCotangentHom u h0 v).app (A.zeroSection ⁻¹ᵁ W)
      (cotangentPullbackD A W s) : Γ(Spec (.of ℂ), A.zeroSection ⁻¹ᵁ W))) = _
  rw [uniformisationCotangentHom_app_pullbackSections_d_raw]
  have hmap : ((Spec (.of ℂ)).presheaf.map
        (eqToHom ((landsIn_iff_preimage_eq_top A.zeroSection W).mp hW).symm).op).hom
      (toSpecℂ (A.zeroSection ⁻¹ᵁ W)
        (fderiv ℂ (fun z ↦ ofSection s (.of ℂ) (u.expMap z).left) 0 v)) =
      toSpecℂ ⊤ (fderiv ℂ (fun z ↦ ofSection s (.of ℂ) (u.expMap z).left) 0 v) := by
    rw [toSpecℂ, toSpecℂ, RingHom.comp_apply, RingHom.comp_apply, ← CommRingCat.comp_apply,
      ← Functor.map_comp, ← op_comp]; rfl
  rw [hmap, fromSpecℂTop_toSpecℂ]

/-- `ℂ`-linear map `RMComplexSpace F →ₗ[ℂ] Module.Dual ℂ Γ(cotangentAtZero A, ⊤)` induced by `u`. -/
def uniformisationCotangentDualMap {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left) :
    RMComplexSpace F →ₗ[ℂ] Module.Dual ℂ Γ(cotangentAtZero A, ⊤) where
  toFun v :=
    { toFun ω := fromUnitSpecℂ ((uniformisationCotangentHom u h0 v).app ⊤ ω)
      map_add' ω₁ ω₂ := by
        rw [map_add ((uniformisationCotangentHom u h0 v).app ⊤).hom, map_add]
      map_smul' c ω := by
        rw [RingHom.id_apply, Scheme.Modules.base_smul_globalSections]
        erw [(uniformisationCotangentHom u h0 v).app_smul]
        rw [← Scheme.Modules.base_smul_globalSections]
        exact fromUnitSpecℂ.map_smul c _ }
  map_add' v₁ v₂ := LinearMap.ext fun ω ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [uniformisationCotangentHom_add u h0 v₁ v₂, Scheme.Modules.Hom.add_app]
    change fromUnitSpecℂ ((uniformisationCotangentHom u h0 v₁).app ⊤ ω +
      (uniformisationCotangentHom u h0 v₂).app ⊤ ω) = _
    rw [map_add]
  map_smul' c v := LinearMap.ext fun ω ↦ by
    simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    rw [uniformisationCotangentHom_smul, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply, Scheme.Modules.globalSectionsSmul_app]
    have hmap : ((Spec (.of ℂ)).presheaf.map (homOfLE (le_refl ⊤)).op).hom (toSpecℂ ⊤ c) =
        toSpecℂ ⊤ c := by
      rw [Subsingleton.elim (homOfLE (le_refl ⊤)) (𝟙 ⊤), op_id,
        (Spec (.of ℂ)).presheaf.map_id, CommRingCat.id_apply]
    change fromUnitSpecℂ
      ((((Spec (.of ℂ)).presheaf.map (homOfLE (le_refl ⊤)).op).hom (toSpecℂ ⊤ c)) •
        ((uniformisationCotangentHom u h0 v).app ⊤ ω)) = _
    rw [hmap]; exact fromUnitSpecℂ_toSpecℂ_smul c _

theorem uniformisationCotangentDualMap_injective
    {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left) :
    Function.Injective (uniformisationCotangentDualMap u h0) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  refine (u.immersive 0).2 v (New.isFirstOrderConst_iff.mpr fun W s hW ↦ ?_)
  have hW_e : New.LandsIn A.zeroSection W := by simpa only [New.atGeneric_eq, ← h0] using hW
  have heq : A.zeroSection ⁻¹ᵁ W = ⊤ := (landsIn_iff_preimage_eq_top A.zeroSection W).mp hW_e
  let ω : Γ(cotangentAtZero A, ⊤) :=
    (cotangentAtZero A).presheaf.map (eqToHom heq.symm).op (cotangentPullbackD A W s)
  have hω : fromUnitSpecℂ ((uniformisationCotangentHom u h0 v).app ⊤ ω) = 0 := by
    have hω0 := LinearMap.congr_fun hv ω
    simp only [LinearMap.zero_apply] at hω0
    exact hω0
  rw [(uniformisationCotangentHom u h0 v).naturality_apply (eqToHom heq.symm)] at hω
  exact (uniformisationCotangentHom_app_pullbackSections_d u h0 v hW_e s).symm.trans hω

/-- `ℂ`-linear equivalence `RMComplexSpace F ≃ₗ[ℂ] Module.Dual ℂ Γ(cotangentAtZero A, ⊤)`
from a uniformisation `u`. -/
def uniformisationCotangentDual {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left)
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g) :
    RMComplexSpace F ≃ₗ[ℂ] Module.Dual ℂ Γ(cotangentAtZero A, ⊤) :=
  haveI : FiniteDimensional ℂ Γ(cotangentAtZero A, ⊤) :=
    (cotangentAtZero_properties A g).1
  have hfin : Module.finrank ℂ (RMComplexSpace F) =
      Module.finrank ℂ (Module.Dual ℂ Γ(cotangentAtZero A, ⊤)) := by
    rw [Module.finrank_fintype_fun_eq_card, hg, Subspace.dual_finrank_eq,
      (cotangentAtZero_properties A g).2]
  LinearEquiv.ofBijective (uniformisationCotangentDualMap u h0)
    ⟨uniformisationCotangentDualMap_injective u h0,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp
        (uniformisationCotangentDualMap_injective u h0)⟩

theorem uniformisationCotangentDual_comp
    {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    {u₁ u₂ : Uniformisation A.toOver (RMComplexSpace F)}
    (h0₁ : A.zeroSection = (u₁.expMap 0).left) (h0₂ : A.zeroSection = (u₂.expMap 0).left)
    (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F)
    (hΦ : ∀ z, u₁.expMap z = u₂.expMap (Φ z)) (v : RMComplexSpace F) :
    uniformisationCotangentDualMap u₁ h0₁ v = uniformisationCotangentDualMap u₂ h0₂ (Φ v) := by
  refine LinearMap.ext fun ω ↦ ?_
  dsimp only [uniformisationCotangentDualMap, LinearMap.coe_mk, AddHom.coe_mk]
  suffices h : uniformisationCotangentHom u₁ h0₁ v = uniformisationCotangentHom u₂ h0₂ (Φ v) by
    rw [h]
  let _ := abelianOverSpecC A
  refine pullback_relativeDifferentials_hom_ext fun W s ↦ ?_
  change (uniformisationCotangentHom u₁ h0₁ v).app (A.zeroSection ⁻¹ᵁ W)
      (cotangentPullbackD A W s) =
    (uniformisationCotangentHom u₂ h0₂ (Φ v)).app (A.zeroSection ⁻¹ᵁ W)
      (cotangentPullbackD A W s)
  rw [uniformisationCotangentHom_app_pullbackSections_d_raw,
    uniformisationCotangentHom_app_pullbackSections_d_raw]
  by_cases hU : New.LandsIn A.zeroSection W
  · have hdiff : DifferentiableAt ℂ (fun z ↦ ofSection s (.of ℂ) (u₂.expMap z).left) (Φ 0) := by
      rw [map_zero]; exact (near_expMap_zero u₂ h0₂ hU s).2
    have hcomp : (fun z ↦ ofSection s (.of ℂ) (u₁.expMap z).left) =
        (fun z ↦ ofSection s (.of ℂ) (u₂.expMap z).left) ∘ Φ := by
      ext z; simp [hΦ z]
    congr 1
    rw [hcomp, fderiv_comp 0 hdiff Φ.hasFDerivAt.differentiableAt, ContinuousLinearMap.comp_apply,
      Φ.fderiv, map_zero]
    rfl
  · change (toSpecℂ (A.zeroSection ⁻¹ᵁ W) _ : Γ(Spec (.of ℂ), A.zeroSection ⁻¹ᵁ W)) =
      (toSpecℂ (A.zeroSection ⁻¹ᵁ W) _ : Γ(Spec (.of ℂ), A.zeroSection ⁻¹ᵁ W))
    have : Subsingleton Γ(Spec (.of ℂ), A.zeroSection ⁻¹ᵁ W) :=
      toSpecℂ_bot_subsingleton (preimage_isEmpty_of_not_landsIn A.zeroSection W hU)
    exact Subsingleton.elim _ _

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
