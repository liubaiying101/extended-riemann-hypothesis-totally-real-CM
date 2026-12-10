module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartHodgeEval
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartHodgeSection
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgePowEval
public import TauCeti.RingTheory.Kaehler.BaseChange
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Lemma

/-!
# Chart Differential Spanning & Nonvanishing (`ComplexHodgeSpan`)

1. `uniformisationCotangentHom_chart_pullback_eq_fderiv`: evaluates `uniformisationCotangentHom`
   on pulled-back differentials via `fderiv`.
2. `cotangentPullbackD_span`: sections `{cotangentPullbackD B (p_φ ⁻¹ᵁ U) (p_φ.app U b)}`
   span `Γ(cotangentAtZero B, ⊤)` over `ℂ`.
3. `exists_chart_wedge_ne_zero`: existence of `f : Fin g → Γ(A.toScheme, U)` with nonvanishing
   Hodge wedge at a complex point `φ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.PointFn
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

variable {F : Type} [Field F] [NumberField F]

/-- Evaluation of `uniformisationCotangentHom` on a pulled-back section differential equals
`fderiv ℂ` of `ofSection` along `u.expMap`. -/
lemma uniformisationCotangentHom_chart_pullback_eq_fderiv
    {B : AbelianScheme (Spec (.of ℂ))} [New.AddObj B.toOver]
    (u : Uniformisation B.toOver (RMComplexSpace F)) (h0 : B.zeroSection = (u.expMap 0).left)
    (v : RMComplexSpace F) (W : B.toScheme.Opens) (hW : New.LandsIn B.zeroSection W)
    (hB_top : B.zeroSection ⁻¹ᵁ W = ⊤) (s : Γ(B.toScheme, W)) :
    fromUnitSpecℂ ((uniformisationCotangentHom u h0 v).app ⊤
      ((cotangentAtZero B).presheaf.map (eqToHom hB_top.symm).op (cotangentPullbackD B W s))) =
      fderiv ℂ (fun z : RMComplexSpace F ↦ ofSection s (.of ℂ) (u.expMap z).left) 0 v := by
  rw [(uniformisationCotangentHom u h0 v).naturality_apply (eqToHom hB_top.symm)]
  exact uniformisationCotangentHom_app_pullbackSections_d u h0 v hW s

/-- For an affine open `U` of `A → Spec R` containing the origin at `φ : Spec ℂ ⟶ Spec R`,
the pulled-back differentials `{d(p_φ^* b) | b ∈ Γ(A, U)}` span `Γ(cotangentAtZero B, ⊤)`. -/
theorem cotangentPullbackD_span {R : Type} [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (U : A.toScheme.affineOpens) (φ : Spec (.of ℂ) ⟶ Spec (.of R))
    (hV : New.LandsIn φ (A.zeroSection ⁻¹ᵁ U.val))
    (B : AbelianScheme (Spec (.of ℂ))) (p_φ : B.toScheme ⟶ A.toScheme)
    (H : IsPullback p_φ B.toOver.hom A.toOver.hom φ)
    (hz : B.zeroSection ≫ p_φ = φ ≫ A.zeroSection) :
    let hB_top : B.zeroSection ⁻¹ᵁ (p_φ ⁻¹ᵁ U.val) = ⊤ :=
      (landsIn_iff_preimage_eq_top B.zeroSection (p_φ ⁻¹ᵁ U.val)).mp
        (by rwa [New.landsIn_preimage, hz, ← New.landsIn_preimage])
    let _ : Module ℂ Γ(cotangentAtZero B, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) (cotangentAtZero B)
    Submodule.span ℂ (Set.range fun b : Γ(A.toScheme, U.val) ↦
      (cotangentAtZero B).presheaf.map (eqToHom hB_top.symm).op
        (cotangentPullbackD B (p_φ ⁻¹ᵁ U.val) (p_φ.app U.val b))) = ⊤ := by
  intro hB_top _
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let _ : B.toScheme.Over (Spec (.of ℂ)) := ⟨B.toOver.hom⟩
  let _ : Algebra R ℂ := (Spec.preimage φ).hom.toAlgebra
  have _ : IsAffineHom φ := inferInstance
  have _ : IsAffineHom p_φ := MorphismProperty.of_isPullback H.flip inferInstance
  let U_B : B.toScheme.affineOpens := ⟨p_φ ⁻¹ᵁ U.val, U.property.preimage p_φ⟩
  let T : (Spec (.of ℂ)).affineOpens := ⟨⊤, isAffineOpen_top (Spec (.of ℂ))⟩
  let _ : Algebra R Γ(A.toScheme, U.val) :=
    ((A.toScheme.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  let _ : Algebra ℂ Γ(B.toScheme, U_B.val) :=
    ((B.toScheme.baseRingToStructurePresheaf ℂ).app (op U_B.val)).hom.toAlgebra
  let _ : Algebra Γ(A.toScheme, U.val) Γ(B.toScheme, U_B.val) := (p_φ.app U.val).hom.toAlgebra
  let _ : Algebra R Γ(B.toScheme, U_B.val) :=
    ((p_φ.app U.val).hom.comp (algebraMap R Γ(A.toScheme, U.val))).toAlgebra
  have _ : IsScalarTower R Γ(A.toScheme, U.val) Γ(B.toScheme, U_B.val) := .of_algebraMap_eq' rfl
  have _ : IsScalarTower R ℂ Γ(B.toScheme, U_B.val) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app p_φ U.val
      (isPullback_of_specℂ H).toCommSq
  have _ : Algebra.IsPushout R ℂ Γ(A.toScheme, U.val) Γ(B.toScheme, U_B.val) :=
    Scheme.algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen (isPullback_of_specℂ H)
      U.property
  let S_K := Submodule.span Γ(B.toScheme, U_B.val) (Set.range fun b : Γ(A.toScheme, U.val) ↦
    KaehlerDifferential.D ℂ Γ(B.toScheme, U_B.val) (p_φ.app U.val b))
  have hS_K : S_K = ⊤ := by
    rw [eq_top_iff]
    intro ω _
    let e_K := KaehlerDifferential.tensorKaehlerEquiv R ℂ Γ(A.toScheme, U.val) Γ(B.toScheme, U_B.val)
    rw [← e_K.apply_symm_apply ω]
    refine TensorProduct.inductionOn (motive := fun x ↦ e_K x ∈ S_K) (e_K.symm ω)
      (fun r y ↦ ?_) fun x₁ x₂ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    have hy : y ∈ Submodule.span Γ(A.toScheme, U.val)
        (Set.range (KaehlerDifferential.D R Γ(A.toScheme, U.val))) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    revert r
    refine Submodule.span_induction (p := fun y _ ↦ ∀ r : Γ(B.toScheme, U_B.val),
        e_K (r ⊗ₜ[Γ(A.toScheme, U.val)] y) ∈ S_K) ?_ (fun _ ↦ by simp)
      (fun y₁ y₂ _ _ h₁ h₂ r ↦ by rw [TensorProduct.tmul_add, map_add]; exact add_mem (h₁ r) (h₂ r))
      (fun a y _ hy r ↦ by rw [TensorProduct.tmul_smul]; exact hy _) hy
    rintro _ ⟨b, rfl⟩ r
    rw [KaehlerDifferential.tensorKaehlerEquiv_tmul_D]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨b, rfl⟩)
  let _ : Algebra Γ(B.toScheme, U_B.val) Γ(Spec (.of ℂ), T.val) :=
    (B.zeroSection.appLE U_B.val T.val hB_top.ge).hom.toAlgebra
  let e_B := pullbackRelativeDifferentialsSectionsEquiv ℂ B.zeroSection U_B T hB_top.ge
  let S_top := Submodule.span ℂ (Set.range fun b : Γ(A.toScheme, U.val) ↦
    (cotangentAtZero B).presheaf.map (eqToHom hB_top.symm).op
      (cotangentPullbackD B (p_φ ⁻¹ᵁ U.val) (p_φ.app U.val b)))
  rw [eq_top_iff]
  intro ω _
  rw [← e_B.apply_symm_apply ω]
  refine TensorProduct.inductionOn (motive := fun x ↦ e_B x ∈ S_top) (e_B.symm ω)
    (fun c y ↦ ?_) fun x₁ x₂ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  have hy : y ∈ S_K := by rw [hS_K]; trivial
  revert c
  refine Submodule.span_induction (p := fun y _ ↦ ∀ c : Γ(Spec (.of ℂ), T.val),
      e_B (c ⊗ₜ[Γ(B.toScheme, U_B.val)] y) ∈ S_top) ?_ (fun _ ↦ by simp)
    (fun y₁ y₂ _ _ h₁ h₂ c ↦ by rw [TensorProduct.tmul_add, map_add]; exact add_mem (h₁ c) (h₂ c))
    (fun r y _ hy c ↦ by rw [TensorProduct.tmul_smul]; exact hy _) hy
  rintro _ ⟨b, rfl⟩ c
  have hc : c = Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ)) (fromSpecℂTop c) •
      (1 : Γ(Spec (.of ℂ), T.val)) := by
    rw [smul_eq_mul, mul_one, baseRingToGlobalSections_specC, toSpecℂ, RingHom.comp_apply,
      Subsingleton.elim (homOfLE (le_refl ⊤)) (𝟙 ⊤), op_id, (Spec (.of ℂ)).presheaf.map_id,
      CommRingCat.id_apply]
    exact (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of ℂ)) c).symm
  rw [hc, ← TensorProduct.smul_tmul', e_B.map_smul, ← Scheme.Modules.base_smul_globalSections]
  refine Submodule.smul_mem _ (fromSpecℂTop c) ?_
  have het := pullbackRelativeDifferentialsSectionsEquiv_tmul_D ℂ B.zeroSection U_B T hB_top.ge 1
    (p_φ.app U.val b)
  change e_B (1 ⊗ₜ[Γ(B.toScheme, U_B.val)]
      KaehlerDifferential.D ℂ Γ(B.toScheme, U_B.val) (p_φ.app U.val b)) = _ at het
  rw [het, one_smul]
  have heq : B.zeroSection.pullbackSectionsLE (B.toScheme.relativeDifferentials ℂ) U_B.val T.val
        hB_top.ge ((B.toScheme.universalDerivation ℂ).d (X := op U_B.val) (p_φ.app U.val b)) =
      (cotangentAtZero B).presheaf.map (eqToHom hB_top.symm).op
        (cotangentPullbackD B (p_φ ⁻¹ᵁ U.val) (p_φ.app U.val b)) := by
    erw [Scheme.Hom.pullbackSectionsLE_apply]
    rfl
  rw [heq]
  exact Submodule.subset_span ⟨b, rfl⟩

/-- Given a spanning family `v` and an affine open `U` around `φ`, there exist `g` functions
`f : Fin g → Γ(A.toScheme, U)` whose Hodge wedge evaluates nonzero at `u`. -/
theorem exists_chart_wedge_ne_zero {R : Type} [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] (U : A.toScheme.affineOpens)
    (φ : Spec (.of ℂ) ⟶ Spec (.of R)) (hV : New.LandsIn φ (A.zeroSection ⁻¹ᵁ U.val))
    (B : AbelianScheme (Spec (.of ℂ))) [New.AddObj B.toOver]
    [SmoothOfRelativeDimension g B.toOver.hom] (p_φ : B.toScheme ⟶ A.toScheme)
    (H : IsPullback p_φ B.toOver.hom A.toOver.hom φ)
    (hz : B.zeroSection ≫ p_φ = φ ≫ A.zeroSection)
    (hg : Fintype.card (InfinitePlace F) = g)
    (u : Uniformisation B.toOver (RMComplexSpace F)) (h0 : B.zeroSection = (u.expMap 0).left) :
    let hB_top : B.zeroSection ⁻¹ᵁ (p_φ ⁻¹ᵁ U.val) = ⊤ :=
      (landsIn_iff_preimage_eq_top B.zeroSection (p_φ ⁻¹ᵁ U.val)).mp
        (by rwa [New.landsIn_preimage, hz, ← New.landsIn_preimage])
    ∃ f : Fin g → Γ(A.toScheme, U.val),
      hodgeLinePowComplexEval u h0 g hg 1
        (((ρ_ (hodgeLine ℂ B g)).inv.hom.app ⊤) (hodgeAlternatingWedge B g fun j ↦
          (cotangentAtZero B).presheaf.map (eqToHom hB_top.symm).op
            (cotangentPullbackD B (p_φ ⁻¹ᵁ U.val) (p_φ.app U.val (f j))))) ≠ 0 := by
  intro hB_top
  by_contra h_all
  push Not at h_all
  let _ : Module ℂ Γ(cotangentAtZero B, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) (cotangentAtZero B)
  let _ : Module ℂ Γ((hodgeLinePow ℂ B g 1).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) (hodgeLinePow ℂ B g 1).obj
  let _ : Module ℂ Γ((hodgeLine ℂ B g).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) (hodgeLine ℂ B g).obj
  let evLin : Γ((hodgeLine ℂ B g).obj, ⊤) →ₗ[ℂ] ℂ :=
    { toFun s := hodgeLinePowComplexEval u h0 g hg 1 (((ρ_ (hodgeLine ℂ B g)).inv.hom.app ⊤) s)
      map_add' s₁ s₂ := by rw [map_add ((ρ_ (hodgeLine ℂ B g)).inv.hom.app ⊤).hom, map_add]
      map_smul' c s := by
        rw [RingHom.id_apply, Scheme.Modules.base_smul_globalSections,
          ((ρ_ (hodgeLine ℂ B g)).inv.hom).app_smul, ← Scheme.Modules.base_smul_globalSections,
          LinearEquiv.map_smul] }
  let Φ := evLin.compMultilinearMap (hodgeAlternatingWedge B g).toMultilinearMap
  let S : Set Γ(cotangentAtZero B, ⊤) := Set.range fun b : Γ(A.toScheme, U.val) ↦
    (cotangentAtZero B).presheaf.map (eqToHom hB_top.symm).op
      (cotangentPullbackD B (p_φ ⁻¹ᵁ U.val) (p_φ.app U.val b))
  have hS : Submodule.span ℂ S = ⊤ := cotangentPullbackD_span A U φ hV B p_φ H hz
  have hΦ_ind : ∀ m ≤ g, ∀ ω : Fin g → Γ(cotangentAtZero B, ⊤),
      (∀ i : Fin g, i.1 < m → ω i ∈ S) → Φ ω = 0 := by
    intro m hm
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
    revert m hm
    induction d with
    | zero =>
      intro m _ hd ω hω
      have hm_eq : m = g := by omega
      subst m
      have hf : ∀ i : Fin g, ∃ b, (cotangentAtZero B).presheaf.map (eqToHom hB_top.symm).op
          (cotangentPullbackD B (p_φ ⁻¹ᵁ U.val) (p_φ.app U.val b)) = ω i :=
        fun i ↦ hω i i.isLt
      choose f hf using hf
      have hω' : ω = fun i ↦ (cotangentAtZero B).presheaf.map (eqToHom hB_top.symm).op
          (cotangentPullbackD B (p_φ ⁻¹ᵁ U.val) (p_φ.app U.val (f i))) :=
        funext fun i ↦ (hf i).symm
      rw [hω']
      exact h_all f
    | succ d ih =>
      intro m hm hd ω hω
      have hm_lt : m < g := by omega
      let idx : Fin g := ⟨m, hm_lt⟩
      have h_mem : ω idx ∈ Submodule.span ℂ S := by rw [hS]; trivial
      have hupd : Φ (Function.update ω idx (ω idx)) = 0 := by
        refine Submodule.span_induction (p := fun x _ ↦ Φ (Function.update ω idx x) = 0)
          ?_ ?_ ?_ ?_ h_mem
        · intro y hy
          refine ih (m + 1) hm_lt (by omega) (Function.update ω idx y) fun i hi ↦ ?_
          by_cases h_eq : i = idx
          · subst h_eq; simp [hy]
          · rw [Function.update_of_ne h_eq]
            exact hω i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h ↦ h_eq (Fin.ext h)))
        · exact Φ.map_update_zero ω idx
        · intro x y _ _ hx hy
          rw [Φ.map_update_add, hx, hy, add_zero]
        · intro c x _ hx
          rw [Φ.map_update_smul, hx, smul_zero]
      simpa using hupd
  have h0_all := hΦ_ind 0 (Nat.zero_le g) (cotangentBasis u h0 g hg) (fun i hi ↦ absurd hi (by omega))
  have h1 : Φ (cotangentBasis u h0 g hg) = 1 := by
    dsimp only [Φ, evLin, LinearMap.compMultilinearMap_apply]
    erw [hodgeAlternatingWedge_basis u h0 g hg]
    exact hodgeLinePowComplexEval_dzWedge g hg u h0
  rw [h0_all] at h1
  exact zero_ne_one h1

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
