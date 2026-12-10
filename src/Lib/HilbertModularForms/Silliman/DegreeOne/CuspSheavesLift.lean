module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesLiftBase
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Lift
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Identity and Composition Laws for `chartGlueDataOfRel_lift_end` (`g = 1`)

Proves `chartGlueDataOfRel_lift_end_one` and `chartGlueDataOfRel_lift_end_comp`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry TopologicalSpace
open Lib.HilbertModularForms.Geometry.Engine
namespace Lib.HilbertModularForms.Silliman.DegreeOne
section AbstractChartLiftLaws

variable {A_fin A_inf A_ov K : Type} [CommRing A_fin] [IsDomain A_fin] [IsIntegrallyClosed A_fin]
  [CommRing A_inf] [IsDomain A_inf] [IsIntegrallyClosed A_inf] [CommRing A_ov] [IsDomain A_ov]
  [IsIntegrallyClosed A_ov] [Field K] [Algebra A_fin K] [IsFractionRing A_fin K] [Algebra A_inf K]
  [IsFractionRing A_inf K] [Algebra A_ov K] [IsFractionRing A_ov K]

/-- Lift `ChartSemilinearData` to an endomorphism `(pushforward S.σ)_* D.glued ⟶ D.glued`. -/
def chartGlueDataOfRel_lift_end (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
    (aFin : A_fin) (aInf : A_inf) (j_ov j_ovInv : A_ov) (w : ℕ)
    (hj_mul : algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv = 1)
    (hrel : algebraMap A_ov K (rFin aFin) = algebraMap A_ov K (rInf aInf) * algebraMap A_ov K j_ov ^ w)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))]
    (S : ChartSemilinearData (K := K) rFin rInf aFin aInf) :
    (Scheme.Modules.pushforward S.σ).obj
        (chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel).glued ⟶
      (chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel).glued :=
  chartGlueData_lift_end
    (chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel)
    S.σ S.σ_j S.hw (S.α_j hFin hInf j_ov j_ovInv w hj_mul hrel)
    (chartGlueDataOfRel_lift_compat rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel S)

lemma chartGlueDataOfRel_lift_end_global (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
    (aFin : A_fin) (aInf : A_inf) (j_ov j_ovInv : A_ov) (w : ℕ)
    (hj_mul : algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv = 1)
    (hrel : algebraMap A_ov K (rFin aFin) = algebraMap A_ov K (rInf aInf) * algebraMap A_ov K j_ov ^ w)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))]
    (S : ChartSemilinearData (K := K) rFin rInf aFin aInf)
    (s : Γ((chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel).glued, ⊤)) :
    (chartGlueDataOfRel_globalAddEquiv rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel
      ((chartGlueDataOfRel_lift_end rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel S).app ⊤
        s) : K) =
      S.φK (chartGlueDataOfRel_globalAddEquiv rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel
        s : K) := by
  let D := chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel
  let eL := chartTopEquiv A_fin (K := K) aFin
  let pL := chartProjLeft rFin rInf hFin hInf aFin aInf
    (root12OverlapEquivAux (rFin aFin) (rInf aInf) j_ov j_ovInv w hj_mul hrel)
  change ((pL ((chartGlueDataOfRel_lift_end rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel
    S).app ⊤ s) : root12Submodule A_fin K aFin) : K) =
    S.φK ((pL s : root12Submodule A_fin K aFin) : K)
  have hpi := chartGlueData_lift_end_π_app_top D S.σ S.σ_j S.hw
    (S.α_j hFin hInf j_ov j_ovInv w hj_mul hrel)
    (chartGlueDataOfRel_lift_compat rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel S)
    .left s
  have harg : (D.obj .left).presheaf.map (eqToHom (lift_preimage_w S.σ S.σ_j S.hw .left ⊤)).op
      (((Scheme.Modules.pushforward S.σ).map (D.π .left)).app ⊤ s) = (D.π .left).app ⊤ s := by
    change (D.obj .left).presheaf.map (eqToHom (rfl : (⊤ : (Spec (.of A_fin)).Opens) = ⊤)).op
      ((D.π .left).app ⊤ s) = _
    simp
  have hpi' : (D.π .left).app ⊤
      ((chartGlueDataOfRel_lift_end rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel S).app ⊤ s) =
      eL ⟨S.φK (pL s).1, S.hφ_fin (pL s).2⟩ := by
    rw [chartGlueDataOfRel_lift_end, hpi, harg]
    change (S.α_j hFin hInf j_ov j_ovInv w hj_mul hrel .left).app ⊤ ((D.π .left).app ⊤ s) = _
    rw [show (D.π .left).app ⊤ s = eL (pL s) from (eL.apply_symm_apply _).symm]
    exact chartSemilinearLift_app_top A_fin (K := K) aFin S.τFin S.φK S.hφ_fin S.hsmul_fin (pL s)
  change (eL.symm ((D.π .left).app ⊤ _) : root12Submodule A_fin K aFin).1 = _
  rw [hpi', eL.symm_apply_apply]

private lemma chartSemilinearLift_one {A K : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Algebra A K] [IsFractionRing A K] (a : A) (τ : A →+* A) (hτ : τ = RingHom.id A)
    (φK : K →+ K) (hφK : φK = AddMonoidHom.id K)
    (hφ : ∀ {x : K}, x ∈ root12Submodule A K a → φK x ∈ root12Submodule A K a)
    (hsmul : ∀ (r : A) (x : K), φK (algebraMap A K (τ r) * x) = algebraMap A K r * φK x) :
    chartSemilinearLift A (K := K) a τ φK hφ hsmul =
      (Scheme.Modules.pushforwardCongr (by rw [hτ, CommRingCat.ofHom_id, Spec.map_id])).hom.app _ ≫
        (Scheme.Modules.pushforwardId (Spec (CommRingCat.of A))).hom.app _ := by
  subst hτ hφK
  let M := ModuleCat.of A (root12Submodule A K a)
  rw [← cancel_epi (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom (RingHom.id A)) M).hom]
  refine tilde_hom_ext fun m ↦ ?_
  have hiso := tildeRestrictScalarsIsoPushforward_hom_toOpen (CommRingCat.ofHom (RingHom.id A)) M m
  let m₀ : root12Submodule A K a := m
  change (chartSemilinearLift A (K := K) a (RingHom.id A) (AddMonoidHom.id K) hφ hsmul).app ⊤
      ((tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom (RingHom.id A)) M).hom.val.app (.op ⊤)
        (tilde.toOpen (R := CommRingCat.of A)
          ((ModuleCat.restrictScalars (CommRingCat.ofHom (RingHom.id A)).hom).obj M) ⊤ m)) =
    ((Scheme.Modules.pushforwardId (Spec (CommRingCat.of A))).hom.app
        (tilde (R := CommRingCat.of A) M)).app ⊤
      (((Scheme.Modules.pushforwardCongr (by rw [CommRingCat.ofHom_id, Spec.map_id])).hom.app
          (tilde (R := CommRingCat.of A) M)).app ⊤
        ((tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom (RingHom.id A)) M).hom.val.app (.op ⊤)
          (tilde.toOpen (R := CommRingCat.of A)
            ((ModuleCat.restrictScalars (CommRingCat.ofHom (RingHom.id A)).hom).obj M) ⊤ m)))
  rw [hiso, Scheme.Modules.pushforwardCongr_hom_app_app,
    Scheme.Modules.pushforwardId_hom_app_app]
  erw [ConcreteCategory.id_apply]
  change (chartSemilinearLift A (K := K) a (RingHom.id A) (AddMonoidHom.id K) hφ hsmul).app ⊤
      (chartTopEquiv A (K := K) a m₀) =
    (tilde (R := CommRingCat.of A) M).presheaf.map (eqToHom _).op (chartTopEquiv A (K := K) a m₀)
  rw [chartSemilinearLift_app_top]
  rfl

private lemma chartSemilinearLift_comp {A K : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Algebra A K] [IsFractionRing A K] (a : A) (τ₁ τ₂ τ₁₂ : A →+* A)
    (hτ : τ₁₂ = τ₁.comp τ₂) (φ₁ φ₂ φ₁₂ : K →+ K) (hφ : φ₁₂ = φ₂.comp φ₁)
    hφ₁ hφ₂ hφ₁₂ hs₁ hs₂ hs₁₂ :
    chartSemilinearLift A (K := K) a τ₁₂ φ₁₂ hφ₁₂ hs₁₂ =
      (Scheme.Modules.pushforwardCongr (by rw [hτ]; simp [CommRingCat.ofHom_comp, Spec.map_comp])).hom.app _ ≫
        (Scheme.Modules.pushforwardComp (Spec.map (CommRingCat.ofHom τ₁))
          (Spec.map (CommRingCat.ofHom τ₂))).inv.app _ ≫
        (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom τ₂))).map
          (chartSemilinearLift A (K := K) a τ₁ φ₁ hφ₁ hs₁) ≫
        chartSemilinearLift A (K := K) a τ₂ φ₂ hφ₂ hs₂ := by
  subst hτ hφ
  let M := ModuleCat.of A (root12Submodule A K a)
  rw [← cancel_epi (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom (τ₁.comp τ₂)) M).hom]
  refine tilde_hom_ext fun m ↦ ?_
  have hiso := tildeRestrictScalarsIsoPushforward_hom_toOpen (CommRingCat.ofHom (τ₁.comp τ₂)) M m
  let m₀ : root12Submodule A K a := m
  change (chartSemilinearLift A (K := K) a (τ₁.comp τ₂) (φ₂.comp φ₁) hφ₁₂ hs₁₂).app ⊤
      ((tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom (τ₁.comp τ₂)) M).hom.val.app (.op ⊤)
        (tilde.toOpen (R := CommRingCat.of A)
          ((ModuleCat.restrictScalars (CommRingCat.ofHom (τ₁.comp τ₂)).hom).obj M) ⊤ m)) =
    (chartSemilinearLift A (K := K) a τ₂ φ₂ hφ₂ hs₂).app ⊤
      ((chartSemilinearLift A (K := K) a τ₁ φ₁ hφ₁ hs₁).app ⊤
        ((tilde (R := CommRingCat.of A) M).presheaf.map (eqToHom (rfl : ⊤ = ⊤)).op
          ((tilde (R := CommRingCat.of A) M).presheaf.map (eqToHom (rfl : ⊤ = ⊤)).op
            ((tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom (τ₁.comp τ₂)) M).hom.val.app
                (.op ⊤)
              (tilde.toOpen (R := CommRingCat.of A)
                ((ModuleCat.restrictScalars (CommRingCat.ofHom (τ₁.comp τ₂)).hom).obj M) ⊤ m)))))
  rw [hiso]
  simp only [eqToHom_refl, op_id]
  change (chartSemilinearLift A (K := K) a (τ₁.comp τ₂) (φ₂.comp φ₁) hφ₁₂ hs₁₂).app ⊤
      (chartTopEquiv A (K := K) a m₀) =
    (chartSemilinearLift A (K := K) a τ₂ φ₂ hφ₂ hs₂).app ⊤
      ((chartSemilinearLift A (K := K) a τ₁ φ₁ hφ₁ hs₁).app ⊤ (chartTopEquiv A (K := K) a m₀))
  rw [chartSemilinearLift_app_top, chartSemilinearLift_app_top, chartSemilinearLift_app_top]
  rfl

private lemma pushforwardCongr_comp_pushforwardId_app {X : Scheme.{0}} {f : X ⟶ X} (h : f = 𝟙 X)
    (M : X.Modules) (U : X.Opens) (x : Γ((Scheme.Modules.pushforward f).obj M, U)) :
    (((Scheme.Modules.pushforwardCongr h).hom.app M ≫
      (Scheme.Modules.pushforwardId X).hom.app M).app U x) =
      M.presheaf.map (eqToHom (show U = f ⁻¹ᵁ U by rw [h, Scheme.Hom.id_preimage])).op x := by
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.pushforwardCongr_hom_app_app, Scheme.Modules.pushforwardId_hom_app_app]; rfl

private lemma pushforwardLiftChain_app {X Y : Scheme.{0}} {ι : X ⟶ Y} {σ : Y ⟶ Y} {σ_j : X ⟶ X}
    (hw : σ_j ≫ ι = ι ≫ σ) (M : X.Modules) (α : (Scheme.Modules.pushforward σ_j).obj M ⟶ M)
    (U : Y.Opens)
    (y : Γ((Scheme.Modules.pushforward σ).obj ((Scheme.Modules.pushforward ι).obj M), U)) :
    (((Scheme.Modules.pushforwardComp ι σ).hom.app M ≫
      (Scheme.Modules.pushforwardCongr hw.symm).hom.app M ≫
      (Scheme.Modules.pushforwardComp σ_j ι).inv.app M ≫
      (Scheme.Modules.pushforward ι).map α).app U y) =
      α.app (ι ⁻¹ᵁ U) (M.presheaf.map (eqToHom (show σ_j ⁻¹ᵁ ι ⁻¹ᵁ U = ι ⁻¹ᵁ σ ⁻¹ᵁ U by
        rw [← Scheme.Hom.comp_preimage, hw, Scheme.Hom.comp_preimage])).op y) := by
  simp only [Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardCongr_hom_app_app,
    Scheme.Modules.pushforwardComp_inv_app_app]; rfl

private lemma pushforwardCongr_comp_pushforwardComp_inv_app {Y : Scheme.{0}}
    {σ₁ σ₂ σ₁₂ : Y ⟶ Y} (hσ : σ₁ ≫ σ₂ = σ₁₂) (M : Y.Modules) (U : Y.Opens)
    (s : Γ((Scheme.Modules.pushforward σ₁₂).obj M, U)) :
    (((Scheme.Modules.pushforwardCongr hσ.symm).hom.app M ≫
      (Scheme.Modules.pushforwardComp σ₁ σ₂).inv.app M).app U s) =
      M.presheaf.map (eqToHom (show σ₁ ⁻¹ᵁ σ₂ ⁻¹ᵁ U = σ₁₂ ⁻¹ᵁ U by
        rw [← Scheme.Hom.comp_preimage, hσ])).op s := by
  simp only [Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforwardCongr_hom_app_app, Scheme.Modules.pushforwardComp_inv_app_app]; rfl

private lemma chartLiftFamily_app {J : Type} [SmallCategory J] {F : J ⥤ Scheme.{0}} [HasColimit F]
    [∀ {i j} (f : i ⟶ j), IsOpenImmersion (F.map f)]
    [(F ⋙ Scheme.forget).IsLocallyDirected] [Quiver.IsThin J]
    (D : TauCeti.ModulesGlueData F) (σ : colimit F ⟶ colimit F) (σ_j : ∀ j, F.obj j ⟶ F.obj j)
    (hw : ∀ j, σ_j j ≫ colimit.ι F j = colimit.ι F j ≫ σ)
    (α_j : ∀ j, (Scheme.Modules.pushforward (σ_j j)).obj (D.obj j) ⟶ D.obj j)
    (j : J) (U : (colimit F).Opens) (y : Γ((Scheme.Modules.pushforward σ).obj D.glued, U)) :
    (chartLiftFamily D σ σ_j hw α_j j).app U y =
      (α_j j).app (colimit.ι F j ⁻¹ᵁ U) ((D.obj j).presheaf.map (eqToHom
        (show σ_j j ⁻¹ᵁ colimit.ι F j ⁻¹ᵁ U = colimit.ι F j ⁻¹ᵁ σ ⁻¹ᵁ U by
          rw [← Scheme.Hom.comp_preimage, hw j, Scheme.Hom.comp_preimage])).op
          ((D.π j).app (σ ⁻¹ᵁ U) y)) := by
  rw [chartLiftFamily, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  exact pushforwardLiftChain_app (hw j) (D.obj j) (α_j j) U _

private lemma pi_one_cancel {X Y : Scheme.{0}} {ι : X ⟶ Y} {M : Y.Modules} {N : X.Modules}
    (π : M ⟶ (Scheme.Modules.pushforward ι).obj N) {U V : Y.Opens} (hUV : U = V)
    {W₂ : X.Opens} (h₁₂ : ι ⁻¹ᵁ U = W₂) (h₂V : W₂ = ι ⁻¹ᵁ V) (y : Γ(M, V)) :
    N.presheaf.map (eqToHom h₁₂).op (N.presheaf.map (eqToHom h₂V).op (π.app V y)) =
      π.app U (M.presheaf.map (eqToHom hUV).op y) := by
  subst hUV h₁₂; obtain rfl : h₂V = rfl := rfl; simp

lemma chartGlueDataOfRel_lift_end_one (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
    (aFin : A_fin) (aInf : A_inf) (j_ov j_ovInv : A_ov) (w : ℕ)
    (hj_mul : algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv = 1)
    (hrel : algebraMap A_ov K (rFin aFin) = algebraMap A_ov K (rInf aInf) * algebraMap A_ov K j_ov ^ w)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))]
    (S : ChartSemilinearData (K := K) rFin rInf aFin aInf)
    (hFin1 : S.τFin = RingHom.id _) (hInf1 : S.τInf = RingHom.id _) (hOv1 : S.τOv = RingHom.id _)
    (hσ1 : S.σ = 𝟙 _) (hφ1 : S.φK = AddMonoidHom.id K) :
    chartGlueDataOfRel_lift_end rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel S =
      (Scheme.Modules.pushforwardCongr hσ1).hom.app _ ≫
        (Scheme.Modules.pushforwardId _).hom.app _ := by
  let D := chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel
  let F := span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))
  refine D.hom_ext fun j ↦ ?_
  dsimp only [chartGlueDataOfRel_lift_end, chartGlueData_lift_end]
  rw [D.lift_π _ (chartLiftFamily_compat D S.σ S.σ_j S.hw
    (S.α_j hFin hInf j_ov j_ovInv w hj_mul hrel)
    (chartGlueDataOfRel_lift_compat rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel S)) j]
  have hlift_id : ∀ {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
      [Algebra A K] [IsFractionRing A K] (a : A) (τ : A →+* A) (hτ : τ = RingHom.id A)
      (φK : K →+ K) (hφK : φK = AddMonoidHom.id K) hφ hsmul (U : (Spec (CommRingCat.of A)).Opens)
      (x : Γ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom τ))).obj
        (tilde (R := CommRingCat.of A) (ModuleCat.of A (root12Submodule A K a))), U)),
      (chartSemilinearLift A (K := K) a τ φK hφ hsmul).app U x =
        (tilde (R := CommRingCat.of A) (ModuleCat.of A (root12Submodule A K a))).presheaf.map
          (eqToHom (show U = Spec.map (CommRingCat.ofHom τ) ⁻¹ᵁ U by
            rw [hτ, CommRingCat.ofHom_id, Spec.map_id, Scheme.Hom.id_preimage])).op x := by
    intro A _ _ _ _ _ a τ hτ φK hφK hφ hsmul U x
    rw [chartSemilinearLift_one a (K := K) τ hτ φK hφK hφ hsmul]
    exact pushforwardCongr_comp_pushforwardId_app _ _ U x
  have hα : ∀ U (s : Γ(D.obj j, S.σ_j j ⁻¹ᵁ U)),
      (S.α_j hFin hInf j_ov j_ovInv w hj_mul hrel j).app U s =
      (D.obj j).presheaf.map (eqToHom (show U = S.σ_j j ⁻¹ᵁ U by
        rcases j with _ | left | right <;>
          simp only [ChartSemilinearData.σ_j, hOv1, hFin1, hInf1, CommRingCat.ofHom_id,
            Spec.map_id, Scheme.Hom.id_preimage])).op s := by
    intro U s; rcases j with _ | left | right
    · exact hlift_id (rFin aFin) S.τOv hOv1 S.φK hφ1 S.hφ_ov S.hsmul_ov U s
    · exact hlift_id aFin S.τFin hFin1 S.φK hφ1 S.hφ_fin S.hsmul_fin U s
    · exact hlift_id aInf S.τInf hInf1 S.φK hφ1 S.hφ_inf S.hsmul_inf U s
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  change (chartLiftFamily D S.σ S.σ_j S.hw (S.α_j hFin hInf j_ov j_ovInv w hj_mul hrel) j).app U s =
    ((D.π j).app U) (((Scheme.Modules.pushforwardCongr hσ1).hom.app D.glued ≫
      (Scheme.Modules.pushforwardId _).hom.app D.glued).app U s)
  rw [chartLiftFamily_app, pushforwardCongr_comp_pushforwardId_app hσ1 D.glued U s, hα]
  exact pi_one_cancel (D.π j) (show U = S.σ ⁻¹ᵁ U by rw [hσ1]; rfl) _ _ s

lemma chartGlueDataOfRel_lift_end_comp (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
    (aFin : A_fin) (aInf : A_inf) (j_ov j_ovInv : A_ov) (w : ℕ)
    (hj_mul : algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv = 1)
    (hrel : algebraMap A_ov K (rFin aFin) = algebraMap A_ov K (rInf aInf) * algebraMap A_ov K j_ov ^ w)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))]
    (S₁ S₂ S₁₂ : ChartSemilinearData (K := K) rFin rInf aFin aInf)
    (hFinC : S₁₂.τFin = S₁.τFin.comp S₂.τFin) (hInfC : S₁₂.τInf = S₁.τInf.comp S₂.τInf)
    (hOvC : S₁₂.τOv = S₁.τOv.comp S₂.τOv)
    (hσC : S₁.σ ≫ S₂.σ = S₁₂.σ) (hφC : S₁₂.φK = S₂.φK.comp S₁.φK) :
    let lift := chartGlueDataOfRel_lift_end rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel
    lift S₁₂ = (Scheme.Modules.pushforwardCongr hσC.symm).hom.app _ ≫
      (Scheme.Modules.pushforwardComp S₁.σ S₂.σ).inv.app _ ≫
      (Scheme.Modules.pushforward S₂.σ).map (lift S₁) ≫ lift S₂ := by
  let D := chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel
  let F := span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))
  refine D.hom_ext fun j ↦ ?_
  have hL₁ : chartGlueDataOfRel_lift_end rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel S₁₂ ≫
      D.π j = chartLiftFamily D S₁₂.σ S₁₂.σ_j S₁₂.hw
        (S₁₂.α_j hFin hInf j_ov j_ovInv w hj_mul hrel) j := by
    dsimp only [chartGlueDataOfRel_lift_end, chartGlueData_lift_end]
    exact D.lift_π _ (chartLiftFamily_compat D S₁₂.σ S₁₂.σ_j S₁₂.hw _
      (chartGlueDataOfRel_lift_compat rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel S₁₂)) j
  have hL₂ : ((Scheme.Modules.pushforward S₂.σ).map (chartGlueDataOfRel_lift_end rFin rInf hFin hInf
        aFin aInf j_ov j_ovInv w hj_mul hrel S₁) ≫
      chartGlueDataOfRel_lift_end rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel S₂) ≫
      D.π j = (Scheme.Modules.pushforward S₂.σ).map (chartLiftFamily D S₁.σ S₁.σ_j S₁.hw
          (S₁.α_j hFin hInf j_ov j_ovInv w hj_mul hrel) j) ≫
        (Scheme.Modules.pushforwardComp (colimit.ι F j) S₂.σ).hom.app _ ≫
        (Scheme.Modules.pushforwardCongr (S₂.hw j).symm).hom.app _ ≫
        (Scheme.Modules.pushforwardComp (S₂.σ_j j) (colimit.ι F j)).inv.app _ ≫
        (Scheme.Modules.pushforward (colimit.ι F j)).map (S₂.α_j hFin hInf j_ov j_ovInv w hj_mul hrel j) := by
    have hπ₁ := D.lift_π _ (chartLiftFamily_compat D S₁.σ S₁.σ_j S₁.hw _
      (chartGlueDataOfRel_lift_compat rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel S₁)) j
    have hπ₂ := D.lift_π _ (chartLiftFamily_compat D S₂.σ S₂.σ_j S₂.hw _
      (chartGlueDataOfRel_lift_compat rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel S₂)) j
    dsimp only [chartGlueDataOfRel_lift_end, chartGlueData_lift_end]
    rw [Category.assoc, hπ₂, chartLiftFamily,
      ← Category.assoc ((Scheme.Modules.pushforward S₂.σ).map _), ← Functor.map_comp, hπ₁]
  refine Scheme.Modules.hom_ext _ _ fun U ↦
    ConcreteCategory.hom_ext _ _ fun (s : Γ((Scheme.Modules.pushforward S₁₂.σ).obj D.glued, U)) ↦ ?_
  have happL := ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · U) hL₁) s
  have happR := ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · U) hL₂)
    (((Scheme.Modules.pushforwardCongr hσC.symm).hom.app D.glued ≫
      (Scheme.Modules.pushforwardComp S₁.σ S₂.σ).inv.app D.glued).app U s)
  change ((chartGlueDataOfRel_lift_end rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel S₁₂ ≫
      D.π j).app U s) =
    ((((Scheme.Modules.pushforwardCongr hσC.symm).hom.app D.glued ≫
      (Scheme.Modules.pushforwardComp S₁.σ S₂.σ).inv.app D.glued) ≫
      ((Scheme.Modules.pushforward S₂.σ).map (chartGlueDataOfRel_lift_end rFin rInf hFin hInf
        aFin aInf j_ov j_ovInv w hj_mul hrel S₁) ≫
      chartGlueDataOfRel_lift_end rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel S₂) ≫
      D.π j).app U s)
  conv_rhs => rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [happL, happR, pushforwardCongr_comp_pushforwardComp_inv_app hσC D.glued U s]
  erw [chartLiftFamily_app D S₁₂.σ S₁₂.σ_j S₁₂.hw _ j U s]
  rw [Scheme.Modules.Hom.comp_app]
  erw [ConcreteCategory.comp_apply]
  rw [pushforwardLiftChain_app (S₂.hw j) (D.obj j) _ U]
  erw [chartLiftFamily_app D S₁.σ S₁.σ_j S₁.hw _ j (S₂.σ ⁻¹ᵁ U)]
  have hcomp_one : ∀ {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
      [Algebra A K] [IsFractionRing A K] (a : A) (τ₁ τ₂ τ₁₂ : A →+* A) (hτ : τ₁₂ = τ₁.comp τ₂)
      (φ₁ φ₂ φ₁₂ : K →+ K) (hφ : φ₁₂ = φ₂.comp φ₁) hφ₁ hφ₂ hφ₁₂ hs₁ hs₂ hs₁₂
      (V : (Spec (CommRingCat.of A)).Opens)
      (t : Γ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom τ₁₂))).obj
        (tilde (R := CommRingCat.of A) (ModuleCat.of A (root12Submodule A K a))), V)),
      (chartSemilinearLift A (K := K) a τ₁₂ φ₁₂ hφ₁₂ hs₁₂).app V t =
        (chartSemilinearLift A (K := K) a τ₂ φ₂ hφ₂ hs₂).app V
          ((chartSemilinearLift A (K := K) a τ₁ φ₁ hφ₁ hs₁).app
            (Spec.map (CommRingCat.ofHom τ₂) ⁻¹ᵁ V)
            ((tilde (R := CommRingCat.of A) (ModuleCat.of A (root12Submodule A K a))).presheaf.map
              (eqToHom (show Spec.map (CommRingCat.ofHom τ₁) ⁻¹ᵁ Spec.map (CommRingCat.ofHom τ₂) ⁻¹ᵁ V =
                Spec.map (CommRingCat.ofHom τ₁₂) ⁻¹ᵁ V by
                rw [hτ, ← Scheme.Hom.comp_preimage]; simp [CommRingCat.ofHom_comp, Spec.map_comp])).op t)) := by
    intro A _ _ _ _ _ a τ₁ τ₂ τ₁₂ hτ φ₁ φ₂ φ₁₂ hφ hφ₁ hφ₂ hφ₁₂ hs₁ hs₂ hs₁₂ V t
    rw [chartSemilinearLift_comp a (K := K) τ₁ τ₂ τ₁₂ hτ φ₁ φ₂ φ₁₂ hφ hφ₁ hφ₂ hφ₁₂ hs₁ hs₂ hs₁₂]
    simp only [Scheme.Modules.Hom.comp_app]
    erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  have hσjC : S₁.σ_j j ≫ S₂.σ_j j = S₁₂.σ_j j := by
    rcases j with _ | left | right <;>
      simp only [ChartSemilinearData.σ_j, hOvC, hFinC, hInfC, CommRingCat.ofHom_comp, Spec.map_comp]
  have hα : ∀ V (t : Γ((Scheme.Modules.pushforward (S₁₂.σ_j j)).obj (D.obj j), V)),
      (S₁₂.α_j hFin hInf j_ov j_ovInv w hj_mul hrel j).app V t =
      (S₂.α_j hFin hInf j_ov j_ovInv w hj_mul hrel j).app V
        ((S₁.α_j hFin hInf j_ov j_ovInv w hj_mul hrel j).app (S₂.σ_j j ⁻¹ᵁ V)
          ((D.obj j).presheaf.map (eqToHom (show S₁.σ_j j ⁻¹ᵁ S₂.σ_j j ⁻¹ᵁ V = S₁₂.σ_j j ⁻¹ᵁ V by
            rw [← Scheme.Hom.comp_preimage, hσjC])).op t)) := by
    intro V t; rcases j with _ | left | right
    · exact hcomp_one (rFin aFin) S₁.τOv S₂.τOv S₁₂.τOv hOvC S₁.φK S₂.φK S₁₂.φK hφC
        S₁.hφ_ov S₂.hφ_ov S₁₂.hφ_ov S₁.hsmul_ov S₂.hsmul_ov S₁₂.hsmul_ov V t
    · exact hcomp_one aFin S₁.τFin S₂.τFin S₁₂.τFin hFinC S₁.φK S₂.φK S₁₂.φK hφC
        S₁.hφ_fin S₂.hφ_fin S₁₂.hφ_fin S₁.hsmul_fin S₂.hsmul_fin S₁₂.hsmul_fin V t
    · exact hcomp_one aInf S₁.τInf S₂.τInf S₁₂.τInf hInfC S₁.φK S₂.φK S₁₂.φK hφC
        S₁.hφ_inf S₂.hφ_inf S₁₂.hφ_inf S₁.hsmul_inf S₂.hsmul_inf S₁₂.hsmul_inf V t
  have hnat_α (W₁ W₂ W₀ : (F.obj j).Opens) (h : W₁ = W₂) (h₀ : S₁.σ_j j ⁻¹ᵁ W₂ = W₀)
      (h₁ : S₁.σ_j j ⁻¹ᵁ W₁ = W₀) (t : Γ(D.obj j, W₀)) :
      (D.obj j).presheaf.map (eqToHom h).op ((S₁.α_j hFin hInf j_ov j_ovInv w hj_mul hrel j).app W₂
        ((D.obj j).presheaf.map (eqToHom h₀).op t)) =
        (S₁.α_j hFin hInf j_ov j_ovInv w hj_mul hrel j).app W₁ ((D.obj j).presheaf.map (eqToHom h₁).op t) := by
    subst h; obtain rfl : h₁ = h₀ := rfl; simp
  have hpi_eq (W₁ W₂ : (colimit F).Opens) (h₂ : W₂ = W₁) (V₀ : (F.obj j).Opens)
      (e₁ : V₀ = colimit.ι F j ⁻¹ᵁ W₁) (e₂ : V₀ = colimit.ι F j ⁻¹ᵁ W₂) (y : Γ(D.glued, W₁)) :
      (D.obj j).presheaf.map (eqToHom e₁).op ((D.π j).app W₁ y) =
        (D.obj j).presheaf.map (eqToHom e₂).op ((D.π j).app W₂ (D.glued.presheaf.map (eqToHom h₂).op y)) := by
    subst h₂; obtain rfl : e₁ = e₂ := rfl; simp
  have hW₁₂ : S₁.σ ⁻¹ᵁ S₂.σ ⁻¹ᵁ U = S₁₂.σ ⁻¹ᵁ U := by rw [← Scheme.Hom.comp_preimage, hσC]
  have hV_L : S₁.σ_j j ⁻¹ᵁ S₂.σ_j j ⁻¹ᵁ colimit.ι F j ⁻¹ᵁ U = colimit.ι F j ⁻¹ᵁ S₁₂.σ ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, hσjC, ← Scheme.Hom.comp_preimage, S₁₂.hw j, Scheme.Hom.comp_preimage]
  have hV_R : S₁.σ_j j ⁻¹ᵁ S₂.σ_j j ⁻¹ᵁ colimit.ι F j ⁻¹ᵁ U = colimit.ι F j ⁻¹ᵁ S₁.σ ⁻¹ᵁ S₂.σ ⁻¹ᵁ U := by
    rw [hV_L, hW₁₂]
  erw [hα]; congr 1
  have step_final (z₁ : Γ(D.obj j, colimit.ι F j ⁻¹ᵁ S₁₂.σ ⁻¹ᵁ U))
      (z₂ : Γ(D.obj j, colimit.ι F j ⁻¹ᵁ S₁.σ ⁻¹ᵁ S₂.σ ⁻¹ᵁ U))
      (hz : (D.obj j).presheaf.map (eqToHom hV_L).op z₁ =
        (D.obj j).presheaf.map (eqToHom hV_R).op z₂)
      (e₁ : S₁.σ_j j ⁻¹ᵁ S₂.σ_j j ⁻¹ᵁ colimit.ι F j ⁻¹ᵁ U = S₁₂.σ_j j ⁻¹ᵁ colimit.ι F j ⁻¹ᵁ U)
      (e₂ : S₁₂.σ_j j ⁻¹ᵁ colimit.ι F j ⁻¹ᵁ U = colimit.ι F j ⁻¹ᵁ S₁₂.σ ⁻¹ᵁ U)
      (e_mid : S₂.σ_j j ⁻¹ᵁ colimit.ι F j ⁻¹ᵁ U = colimit.ι F j ⁻¹ᵁ S₂.σ ⁻¹ᵁ U)
      (e₃ : S₁.σ_j j ⁻¹ᵁ colimit.ι F j ⁻¹ᵁ S₂.σ ⁻¹ᵁ U = colimit.ι F j ⁻¹ᵁ S₁.σ ⁻¹ᵁ S₂.σ ⁻¹ᵁ U) :
      (S₁.α_j hFin hInf j_ov j_ovInv w hj_mul hrel j).app (S₂.σ_j j ⁻¹ᵁ colimit.ι F j ⁻¹ᵁ U)
          ((D.obj j).presheaf.map (eqToHom e₁).op ((D.obj j).presheaf.map (eqToHom e₂).op z₁)) =
        (D.obj j).presheaf.map (eqToHom e_mid).op
          ((S₁.α_j hFin hInf j_ov j_ovInv w hj_mul hrel j).app (colimit.ι F j ⁻¹ᵁ S₂.σ ⁻¹ᵁ U)
            ((D.obj j).presheaf.map (eqToHom e₃).op z₂)) := by
    rw [← Functor.map_comp_apply, ← op_comp, eqToHom_trans, hnat_α _ _ _ e_mid _ hV_R]
    exact congrArg _ hz
  exact step_final ((D.π j).app _ s) ((D.π j).app _ _)
    (hpi_eq _ _ hW₁₂ _ hV_L hV_R s) _ _ _ _

end AbstractChartLiftLaws

end Lib.HilbertModularForms.Silliman.DegreeOne
