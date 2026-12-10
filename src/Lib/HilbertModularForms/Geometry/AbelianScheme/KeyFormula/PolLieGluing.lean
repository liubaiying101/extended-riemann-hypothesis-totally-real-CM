module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolChernExposed
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieDualNumber
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieFrameGluing
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Deformation.InfinitesimalAut.Local

/-!
# Line-Bundle Invariance from Vanishing `exposedPolChern`

1. `nonempty_pullback_iso_of_exposedPolChern_eq_zero`: if `exposedPolChern K B M (polDer e) = 0`,
   then `e^* M_ε ≅ M_ε` on `B[ε]`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace DualNumber TrivSqZeroExt
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Crystalline
open scoped DualNumber

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section LineBundleInvariance

private lemma infinitesimalAut_base_eq_id {K : Type} [Field K] (X : Scheme.{0})
    [X.Over (Spec (.of K))] (e : infinitesimalAut (X ↘ Spec (.of K))) (z : dualNumberDeformationScheme K X) :
    e.val.asIso.hom.left.base z = z := by
  rw [← dualNumberIncl_base_dualNumberDeformationProj (K := K) (X := X) (e.val.asIso.hom.left.base z),
    infinitesimalAut_base_apply (X ↘ Spec (.of K)) e z,
    dualNumberIncl_base_dualNumberDeformationProj]

private lemma cechFace_zero_one_alg {R : Type} [CommRing R] {X : Scheme.{0}}
    [X.Over (Spec (.of R))] {ι : Type} (U : ι → X.Opens)
    (b : (cechAlgebraComplex U (structureAlgPresheaf R X)).X 0)
    (b₀ : ∀ i, Γ(X, U i))
    (hb₀ : ∀ i, b₀ i = X.presheaf.map (homOfLE (show U i ≤ cechInter U (fun _ : Fin 1 ↦ i) from
      (Limits.Pi.lift fun _ : Fin 1 ↦ 𝟙 (U i)).le)).op (cechComponent (fun _ : Fin 1 ↦ i) b))
    (i j : ι) :
    cechComponent (U := U) (F := structureAlgPresheaf R X) ![i, j]
        (((cechAlgebraComplex U (structureAlgPresheaf R X)).d 0 1).hom b) =
      X.presheaf.map (homOfLE (cechInter_le U ![i, j] 1)).op (b₀ j) -
        X.presheaf.map (homOfLE (cechInter_le U ![i, j] 0)).op (b₀ i) := by
  let k : Fin 2 → ι := ![i, j]
  rw [cechComponent_d, Fin.sum_univ_two]
  have hterm (m : Fin 2) (idx : ι) (hidx : k (m.succAbove 0) = idx) :
      cechFace (U := U) (F := structureAlgPresheaf R X) k m.succAbove b =
        X.presheaf.map (homOfLE (by rw [← hidx]; exact cechInter_le U k (m.succAbove 0))).op
          (b₀ idx) := by
    subst hidx
    rw [cechFace_apply, hb₀ (k (m.succAbove 0))]
    have heq : k ∘ m.succAbove = fun _ : Fin 1 ↦ k (m.succAbove 0) :=
      funext fun z ↦ by fin_cases z; rfl
    have hpi : ∀ {a₁ a₂ : Fin 1 → ι} (ha : a₁ = a₂)
        {p₁ : cechInter U k ⟶ cechInter U a₁} {p₂ : cechInter U k ⟶ cechInter U a₂},
        ((structureAlgPresheaf R X).map p₁.op).hom (cechComponent a₁ b) =
          ((structureAlgPresheaf R X).map p₂.op).hom (cechComponent a₂ b) := by
      rintro a₁ _ rfl p₁ p₂; rw [Subsingleton.elim p₁ p₂]
    let q : cechInter U k ⟶ cechInter U (fun _ : Fin 1 ↦ k (m.succAbove 0)) :=
      Limits.Pi.π (fun l ↦ U (k l)) (m.succAbove 0) ≫
        homOfLE (Limits.Pi.lift fun _ : Fin 1 ↦ 𝟙 (U (k (m.succAbove 0)))).le
    have hrhs : X.presheaf.map (homOfLE (cechInter_le U k (m.succAbove 0))).op
        (X.presheaf.map (homOfLE (show U (k (m.succAbove 0)) ≤ cechInter U (fun _ : Fin 1 ↦ k (m.succAbove 0)) from
          (Limits.Pi.lift fun _ : Fin 1 ↦ 𝟙 (U (k (m.succAbove 0)))).le)).op
          (cechComponent (fun _ : Fin 1 ↦ k (m.succAbove 0)) b)) =
        ((structureAlgPresheaf R X).map q.op).hom
          (cechComponent (fun _ : Fin 1 ↦ k (m.succAbove 0)) b) := by
      erw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
      rfl
    rw [hrhs]
    exact hpi heq
  rw [hterm 0 j rfl, hterm 1 i rfl]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, sub_eq_add_neg]
  erw [one_zsmul, neg_one_zsmul]
  rfl

/-- If `exposedPolChern K B M (polDerOfInfinitesimalAut K B e) = 0`, then `e^* M_ε ≅ M_ε`. -/
theorem nonempty_pullback_iso_of_exposedPolChern_eq_zero {K : Type} [Field K]
    (B : AbelianScheme (Spec (.of K))) (M : InvertibleSheaf B.toScheme)
    (e : letI : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
      infinitesimalAut (B.toScheme ↘ Spec (.of K)))
    (h0 : letI : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
      haveI : CompactSpace B.toScheme := QuasiCompact.compactSpace_of_compactSpace B.toOver.hom
      haveI : IsSeparated (B.toScheme ↘ Spec (.of K)) := inferInstanceAs (IsSeparated B.toOver.hom)
      exposedPolChern K B.toScheme M.obj (polDerOfInfinitesimalAut K B.toScheme e) = 0) :
    letI : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
    Nonempty ((Scheme.Modules.pullback e.val.asIso.hom.left).obj
        ((Scheme.Modules.pullback (dualNumberDeformationProj K B.toScheme)).obj M.obj) ≅
      (Scheme.Modules.pullback (dualNumberDeformationProj K B.toScheme)).obj M.obj) := by
  let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
  have : CompactSpace B.toScheme := QuasiCompact.compactSpace_of_compactSpace B.toOver.hom
  have : IsSeparated (B.toScheme ↘ Spec (.of K)) := inferInstanceAs (IsSeparated B.toOver.hom)
  let π := dualNumberDeformationProj K B.toScheme
  let Xε := dualNumberDeformationScheme K B.toScheme
  let eHom := e.val.asIso.hom.left
  let Mε := (Scheme.Modules.pullback π).obj M.obj
  let N₂ := (Scheme.Modules.pullback eHom).obj Mε
  let D := polDerOfInfinitesimalAut K B.toScheme e
  let 𝔗 := Classical.choice (nonempty_polTrivAtlas K B.toScheme M.obj)
  let 𝔄 := 𝔗.toAtlas
  obtain ⟨b, hb⟩ := (exposedPolChern_eq_zero_iff K 𝔄 D).mp h0
  let W : 𝔄.ι → Xε.Opens := fun i ↦ π ⁻¹ᵁ 𝔄.U i
  have hcovW : ⨆ i, W i = ⊤ := by
    change ⨆ i, π ⁻¹ᵁ 𝔄.U i = ⊤
    rw [← Scheme.Hom.preimage_iSup, 𝔄.hcov, Scheme.Hom.preimage_top]
  have heHom_pre (V : Xε.Opens) : eHom ⁻¹ᵁ V = V := by
    ext z; change eHom.base z ∈ V ↔ z ∈ V; rw [infinitesimalAut_base_eq_id B.toScheme e z]
  have : IsAffineHom π := MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip
    inferInstance
  let 𝔗ε := 𝔗.pullback π
  let F₁ : PolFrames Mε W := 𝔗ε.toAtlas.F
  let t₂ : ∀ k, SheafOfModules.unit (π ⁻¹ᵁ 𝔗.W k).toScheme.ringCatSheaf ≅
      N₂.restrict (π ⁻¹ᵁ 𝔗.W k).ι := fun k ↦
    pullbackUnitIso eHom Mε (heHom_pre (π ⁻¹ᵁ 𝔗.W k)).ge (𝔗ε.t k)
  let F_pull : PolFrames N₂ W := (PolFrames.ofTriv t₂).comap 𝔗.τ (fun i ↦ π.preimage_mono (𝔗.hle i))
  let b₀ (i : 𝔄.ι) : Γ(B.toScheme, 𝔄.U i) :=
    B.toScheme.presheaf.map (homOfLE (Limits.Pi.lift fun _ : Fin 1 ↦ 𝟙 (𝔄.U i)).le).op
      (cechComponent (fun _ : Fin 1 ↦ i) b)
  let u (i : 𝔄.ι) : Γ(Xε, W i)ˣ :=
    Units.map (dualNumberSectionsEquiv K B.toScheme (𝔄.U i)).toRingHom.toMonoidHom
      (dualNumberUnit (- b₀ i))
  let F₂ : PolFrames N₂ W := F_pull.twist u
  have hF_pull_sec (i : 𝔄.ι) (V : Xε.Opens) (hV : V ≤ W i) :
      F_pull.sec i V hV = eHom.pullbackSectionsLE Mε V V (heHom_pre V).ge (F₁.sec i V hV) := by
    have h1 : (PolFrames.ofTriv t₂).s (𝔗.τ i) = eHom.pullbackSectionsLE Mε (π ⁻¹ᵁ 𝔗.W (𝔗.τ i))
          (π ⁻¹ᵁ 𝔗.W (𝔗.τ i)) (heHom_pre _).ge ((PolFrames.ofTriv 𝔗ε.t).s (𝔗.τ i)) :=
      (pullbackSectionsLE_frameSection eHom Mε (heHom_pre _).ge (𝔗ε.t (𝔗.τ i))).symm
    have hsub : V ≤ π ⁻¹ᵁ 𝔗.W (𝔗.τ i) := hV.trans (π.preimage_mono (𝔗.hle i))
    have hL : N₂.presheaf.map (homOfLE hsub).op ((PolFrames.ofTriv t₂).s (𝔗.τ i)) =
        eHom.pullbackSectionsLE Mε V V (heHom_pre V).ge
          (Mε.presheaf.map (homOfLE hsub).op ((PolFrames.ofTriv 𝔗ε.t).s (𝔗.τ i))) := by
      dsimp only [N₂]
      rw [h1]
      erw [Scheme.Hom.presheaf_map_pullbackSectionsLE]
      exact (Scheme.Hom.pullbackSectionsLE_map eHom Mε (π ⁻¹ᵁ 𝔗.W (𝔗.τ i)) V
        (hsub.trans (heHom_pre _).ge) (homOfLE hsub) (heHom_pre V).ge _).symm
    have hLHS : F_pull.sec i V hV = N₂.presheaf.map (homOfLE hsub).op ((PolFrames.ofTriv t₂).s (𝔗.τ i)) := by
      change N₂.presheaf.map (homOfLE hV).op
          (N₂.presheaf.map (homOfLE (π.preimage_mono (𝔗.hle i))).op ((PolFrames.ofTriv t₂).s (𝔗.τ i))) = _
      erw [← ConcreteCategory.comp_apply, ← N₂.presheaf.map_comp]
      rfl
    have hRHS : F₁.sec i V hV = Mε.presheaf.map (homOfLE hsub).op ((PolFrames.ofTriv 𝔗ε.t).s (𝔗.τ i)) := by
      change Mε.presheaf.map (homOfLE hV).op
          (Mε.presheaf.map (homOfLE (π.preimage_mono (𝔗.hle i))).op ((PolFrames.ofTriv 𝔗ε.t).s (𝔗.τ i))) = _
      erw [← ConcreteCategory.comp_apply, ← Mε.presheaf.map_comp]
      rfl
    rw [hLHS, hRHS, hL]
  have hF_pull_coc : ∀ (i j : 𝔄.ι),
      F_pull.cocycle.g (W i ⊓ W j) i j inf_le_left inf_le_right =
        Units.map (eHom.appLE (W i ⊓ W j) (W i ⊓ W j) (heHom_pre _).ge).hom.toMonoidHom
          (F₁.cocycle.g (W i ⊓ W j) i j inf_le_left inf_le_right) := by
    intro i j
    refine (F_pull.unit_unique (W i ⊓ W j) i j inf_le_left inf_le_right _ ?_).symm
    rw [hF_pull_sec i (W i ⊓ W j) inf_le_left, hF_pull_sec j (W i ⊓ W j) inf_le_right,
      ← F₁.unit_smul (W i ⊓ W j) i j inf_le_left inf_le_right, map_smulₛₗ]
    rfl
  have hcoc : F₂.cocycle = F₁.cocycle := by
    refine UnitCocycle.ext' fun V i j hi hj ↦ ?_
    have hV : V ≤ W i ⊓ W j := le_inf hi hj
    rw [← F₂.cocycle.map_g (homOfLE hV) i j inf_le_left inf_le_right,
      ← F₁.cocycle.map_g (homOfLE hV) i j inf_le_left inf_le_right]
    congr 1
    rw [PolFrames.cocycle_twist, UnitCocycle.twist]
    dsimp only
    rw [hF_pull_coc i j]
    let V₀ : B.toScheme.Opens := 𝔄.U i ⊓ 𝔄.U j
    have hW_eq : W i ⊓ W j = π ⁻¹ᵁ V₀ := rfl
    have hcoc_eq : F₁.cocycle.g (W i ⊓ W j) i j inf_le_left inf_le_right =
        Units.map (π.app V₀).hom.toMonoidHom (𝔄.F.cocycle.g V₀ i j inf_le_left inf_le_right) := by
      have hc := congrArg (fun G : UnitCocycle W ↦ G.g (W i ⊓ W j) i j inf_le_left inf_le_right)
        (𝔗.cocycle_pullback π)
      change F₁.cocycle.g (W i ⊓ W j) i j inf_le_left inf_le_right =
        (𝔄.F.cocycle.pullback π).g (π ⁻¹ᵁ V₀) i j _ _ at hc
      rw [hc, UnitCocycle.pullback_g _ π V₀ i j inf_le_left inf_le_right (π ⁻¹ᵁ V₀) le_rfl]
      refine Units.ext ?_
      change (π.appLE V₀ (π ⁻¹ᵁ V₀) le_rfl).hom _ = (π.app V₀).hom _
      rw [Scheme.Hom.appLE_eq_app]
    let g_B : Γ(B.toScheme, V₀)ˣ := 𝔄.F.cocycle.g V₀ i j inf_le_left inf_le_right
    have heHom_gB : (eHom.appLE (W i ⊓ W j) (W i ⊓ W j) (heHom_pre _).ge).hom
          ((π.app V₀).hom (g_B : Γ(B.toScheme, V₀))) =
        dualNumberSectionsEquiv K B.toScheme V₀ (inl (g_B : Γ(B.toScheme, V₀)) + inr (D.d V₀ g_B)) :=
      polDerOfInfinitesimalAut_d_eq K B.toScheme e V₀ g_B
    have hdlog : D.dlog V₀ g_B =
        B.toScheme.presheaf.map (homOfLE (inf_le_right : V₀ ≤ 𝔄.U j)).op (b₀ j) -
          B.toScheme.presheaf.map (homOfLE (inf_le_left : V₀ ≤ 𝔄.U i)).op (b₀ i) := by
      have hV₀_le : V₀ ≤ cechInter 𝔄.U ![i, j] :=
        (Limits.Pi.lift fun m : Fin 2 ↦ match m with
          | ⟨0, _⟩ => (homOfLE (inf_le_left : V₀ ≤ 𝔄.U i) : V₀ ⟶ 𝔄.U (![i, j] 0))
          | ⟨1, _⟩ => (homOfLE (inf_le_right : V₀ ≤ 𝔄.U j) : V₀ ⟶ 𝔄.U (![i, j] 1))).le
      have hcomp : B.toScheme.presheaf.map (homOfLE hV₀_le).op
            (cechComponent (U := 𝔄.U) (F := structureAlgPresheaf K B.toScheme) ![i, j]
              (((cechAlgebraComplex 𝔄.U (structureAlgPresheaf K B.toScheme)).d 0 1).hom b)) =
          B.toScheme.presheaf.map (homOfLE hV₀_le).op
            (cechComponent (U := 𝔄.U) (F := structureAlgPresheaf K B.toScheme) ![i, j]
              (dlogCochain D 𝔄.F.cocycle)) :=
        congrArg (fun x ↦ B.toScheme.presheaf.map (homOfLE hV₀_le).op
          (cechComponent (U := 𝔄.U) (F := structureAlgPresheaf K B.toScheme) ![i, j] x)) hb
      rw [cechFace_zero_one_alg 𝔄.U b b₀ (fun _ ↦ rfl) i j, cechComponent_dlogCochain,
        map_sub] at hcomp
      change B.toScheme.presheaf.map (homOfLE hV₀_le).op _ -
          B.toScheme.presheaf.map (homOfLE hV₀_le).op _ =
        (B.toScheme.presheaf.map (homOfLE hV₀_le).op)
          (D.dlog (cechInter 𝔄.U ![i, j]) (𝔄.F.cocycle.g (cechInter 𝔄.U ![i, j]) i j
            (cechInter_le 𝔄.U ![i, j] 0) (cechInter_le 𝔄.U ![i, j] 1))) at hcomp
      have hLHS1 : B.toScheme.presheaf.map (homOfLE hV₀_le).op
            (B.toScheme.presheaf.map (homOfLE (cechInter_le 𝔄.U ![i, j] 1)).op (b₀ j)) =
          B.toScheme.presheaf.map (homOfLE (inf_le_right : V₀ ≤ 𝔄.U j)).op (b₀ j) := by
        erw [← ConcreteCategory.comp_apply, ← B.toScheme.presheaf.map_comp]; rfl
      have hLHS0 : B.toScheme.presheaf.map (homOfLE hV₀_le).op
            (B.toScheme.presheaf.map (homOfLE (cechInter_le 𝔄.U ![i, j] 0)).op (b₀ i)) =
          B.toScheme.presheaf.map (homOfLE (inf_le_left : V₀ ≤ 𝔄.U i)).op (b₀ i) := by
        erw [← ConcreteCategory.comp_apply, ← B.toScheme.presheaf.map_comp]; rfl
      rw [hLHS1, hLHS0, ← D.dlog_map (homOfLE hV₀_le),
        𝔄.F.cocycle.map_g (homOfLE hV₀_le) i j
          (cechInter_le 𝔄.U ![i, j] 0) (cechInter_le 𝔄.U ![i, j] 1)] at hcomp
      exact hcomp.symm
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul]
    have hmul_ε : (inl (g_B : Γ(B.toScheme, V₀)) + inr (D.d V₀ g_B) : (Γ(B.toScheme, V₀))[ε]) =
        inl (g_B : Γ(B.toScheme, V₀)) * (dualNumberUnit (D.dlog V₀ g_B) : (Γ(B.toScheme, V₀))[ε]) := by
      have hdlog_def : (g_B : Γ(B.toScheme, V₀)) * D.dlog V₀ g_B = D.d V₀ g_B := by
        rw [PolDer.dlog, mul_left_comm, Units.mul_inv, mul_one]
      ext <;> simp [hdlog_def]
    have h_resUnit (k : 𝔄.ι) (hk : V₀ ≤ 𝔄.U k) (hk' : W i ⊓ W j ≤ W k) :
        ((resUnit hk' (u k) : Γ(Xε, W i ⊓ W j)ˣ) : Γ(Xε, W i ⊓ W j)) =
          dualNumberSectionsEquiv K B.toScheme V₀
            (dualNumberUnit (- B.toScheme.presheaf.map (homOfLE hk).op (b₀ k)) : (Γ(B.toScheme, V₀))[ε]) := by
      apply (dualNumberSectionsEquiv K B.toScheme V₀).symm.injective
      rw [RingEquiv.symm_apply_apply]
      change (dualNumberSectionsEquiv K B.toScheme V₀).symm
          ((Xε.presheaf.map ((Opens.map π.base).map (homOfLE hk)).op).hom
            (dualNumberSectionsEquiv K B.toScheme (𝔄.U k) (dualNumberUnit (- b₀ k) : (Γ(B.toScheme, 𝔄.U k))[ε]))) = _
      rw [dualNumberSectionsEquiv_symm_natural, RingEquiv.symm_apply_apply]
      ext <;> simp
    have h_inl : dualNumberSectionsEquiv K B.toScheme V₀ (inl (g_B : Γ(B.toScheme, V₀))) =
        (F₁.cocycle.g (W i ⊓ W j) i j inf_le_left inf_le_right : Γ(Xε, W i ⊓ W j)) := by
      rw [hcoc_eq, dualNumberSectionsEquiv_apply]
      change (dualNumberToSections K B.toScheme V₀) (inl (g_B : Γ(B.toScheme, V₀))) =
        ((dualNumberDeformationProj K B.toScheme).app V₀).hom (g_B : Γ(B.toScheme, V₀))
      exact dualNumberToSections_inl K B.toScheme V₀ (g_B : Γ(B.toScheme, V₀))
    have hL1 : (Units.map (eHom.appLE (W i ⊓ W j) (W i ⊓ W j) (heHom_pre _).ge).hom.toMonoidHom
          (F₁.cocycle.g (W i ⊓ W j) i j inf_le_left inf_le_right) : Γ(Xε, W i ⊓ W j)) =
        dualNumberSectionsEquiv K B.toScheme V₀
          (inl (g_B : Γ(B.toScheme, V₀)) * (dualNumberUnit (D.dlog V₀ g_B) : (Γ(B.toScheme, V₀))[ε])) := by
      rw [← hmul_ε, ← heHom_gB, hcoc_eq]
      rfl
    have hL2 : ((resUnit (inf_le_right : W i ⊓ W j ≤ W j) (u j) : Γ(Xε, W i ⊓ W j)ˣ) : Γ(Xε, W i ⊓ W j)) =
        dualNumberSectionsEquiv K B.toScheme V₀
          (dualNumberUnit (- B.toScheme.presheaf.map (homOfLE (inf_le_right : V₀ ≤ 𝔄.U j)).op (b₀ j)) : (Γ(B.toScheme, V₀))[ε]) :=
      h_resUnit j inf_le_right inf_le_right
    have hL3 : (((resUnit (inf_le_left : W i ⊓ W j ≤ W i) (u i))⁻¹ : Γ(Xε, W i ⊓ W j)ˣ) : Γ(Xε, W i ⊓ W j)) =
        dualNumberSectionsEquiv K B.toScheme V₀
          (dualNumberUnit (B.toScheme.presheaf.map (homOfLE (inf_le_left : V₀ ≤ 𝔄.U i)).op (b₀ i)) : (Γ(B.toScheme, V₀))[ε]) := by
      let u_inv : Γ(Xε, W i ⊓ W j)ˣ :=
        Units.map (dualNumberSectionsEquiv K B.toScheme V₀).toRingHom.toMonoidHom
          (dualNumberUnit (B.toScheme.presheaf.map (homOfLE (inf_le_left : V₀ ≤ 𝔄.U i)).op (b₀ i)))
      have hm : resUnit (inf_le_left : W i ⊓ W j ≤ W i) (u i) * u_inv = 1 := by
        apply Units.ext
        rw [Units.val_mul, Units.val_one, h_resUnit i inf_le_left inf_le_left]
        change _ * dualNumberSectionsEquiv K B.toScheme V₀ _ = 1
        rw [← map_mul, ← Units.val_mul, dualNumberUnit_mul, neg_add_cancel, dualNumberUnit_zero,
          Units.val_one, map_one]
      exact congrArg Units.val (inv_eq_of_mul_eq_one_right hm)
    rw [hL1, hL2, hL3, ← h_inl]
    let eV₀ := dualNumberSectionsEquiv K B.toScheme V₀
    change eV₀ _ * eV₀ _ * eV₀ _ = eV₀ _
    rw [← map_mul, ← map_mul, mul_assoc (inl _), ← Units.val_mul,
      mul_assoc (inl _), ← Units.val_mul, dualNumberUnit_mul, dualNumberUnit_mul, hdlog]
    have hzero : B.toScheme.presheaf.map (homOfLE (inf_le_right : V₀ ≤ 𝔄.U j)).op (b₀ j) -
          B.toScheme.presheaf.map (homOfLE (inf_le_left : V₀ ≤ 𝔄.U i)).op (b₀ i) +
        - B.toScheme.presheaf.map (homOfLE (inf_le_right : V₀ ≤ 𝔄.U j)).op (b₀ j) +
          B.toScheme.presheaf.map (homOfLE (inf_le_left : V₀ ≤ 𝔄.U i)).op (b₀ i) = 0 := by ring
    rw [hzero, dualNumberUnit_zero, Units.val_one, mul_one]
  exact ⟨(iso_of_polFrames_cocycle_eq hcovW F₁ F₂ hcoc.symm).symm⟩

end LineBundleInvariance

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
