module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesModuleGlue
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Global Sections and Equivariant Lifts on `chartGlueData` (`g = 1`)

Constructs:
1. `root12InterAddSubgroup` and `chartGlueData_globalAddEquiv`: identifies global sections
   of `chartGlueData` with `{x ∈ K | x ∈ root12_fin ∧ x ∈ root12_inf}`.
2. `chartGlueData_globalAddEquiv_smul`: compatibility with global ring multiplication.
3. `chartGlueData_lift_end` and `chartGlueData_lift_end_π_app_top`: lifts compatible chart maps
   `α_j : (σ_j)_* (D.obj j) ⟶ D.obj j` to `α : σ_* D.glued ⟶ D.glued`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits CongruenceSubgroup IsLocalRing Opposite
  TauCeti TauCeti.AlgebraicGeometry TopologicalSpace
open Lib.HilbertModularForms.Geometry.Engine
open scoped MatrixGroups nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section ChartGlobal

/-- Elements of `K` lying in both `root12Submodule A_fin K aFin` and `root12Submodule A_inf K aInf`. -/
def root12InterAddSubgroup (A_fin A_inf K : Type)
    [CommRing A_fin] [IsDomain A_fin] [IsIntegrallyClosed A_fin]
    [CommRing A_inf] [IsDomain A_inf] [IsIntegrallyClosed A_inf]
    [Field K] [Algebra A_fin K] [IsFractionRing A_fin K]
    [Algebra A_inf K] [IsFractionRing A_inf K] (aFin : A_fin) (aInf : A_inf) :
    AddSubgroup K where
  carrier := {x : K | x ∈ root12Submodule A_fin K aFin ∧ x ∈ root12Submodule A_inf K aInf}
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  neg_mem' hx := ⟨neg_mem hx.1, neg_mem hx.2⟩

lemma transition_app_top_eq {J : Type} [SmallCategory J] {F : J ⥤ Scheme.{0}}
    (D : TauCeti.ModulesGlueData F) [∀ {i j} (f : i ⟶ j), IsOpenImmersion (F.map f)]
    [(F ⋙ Scheme.forget).IsLocallyDirected] [Quiver.IsThin J] {i j : J} (f : i ⟶ j)
    (t : Γ((Scheme.Modules.pushforward (colimit.ι F j)).obj (D.obj j), ⊤)) :
    (D.transition f).app ⊤ t = (D.map f).app ⊤ t := by
  rw [D.transition_app_apply]
  change (D.obj i).presheaf.map (eqToHom rfl).op ((D.map f).app ⊤ t) = (D.map f).app ⊤ t
  rw [eqToHom_refl, op_id]
  exact ConcreteCategory.congr_hom ((D.obj i).presheaf.map_id (.op ⊤)) _

variable {A_fin A_inf A_ov K : Type}
  [CommRing A_fin] [IsDomain A_fin] [IsIntegrallyClosed A_fin]
  [CommRing A_inf] [IsDomain A_inf] [IsIntegrallyClosed A_inf]
  [CommRing A_ov] [IsDomain A_ov] [IsIntegrallyClosed A_ov]
  [Field K] [Algebra A_fin K] [IsFractionRing A_fin K]
  [Algebra A_inf K] [IsFractionRing A_inf K]
  [Algebra A_ov K] [IsFractionRing A_ov K]

def chartTopEquiv (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra A K] [IsFractionRing A K] (a : A) :
    root12Submodule A K a ≃+
      Γ(tilde (R := CommRingCat.of A) (ModuleCat.of A (root12Submodule A K a)), ⊤) :=
  let M := ModuleCat.of A (root12Submodule A K a)
  have _ : IsIso (tilde.toOpen (R := CommRingCat.of A) M ⊤) :=
    tilde.isIso_toOpen_top (R := CommRingCat.of A) (M := M)
  AddEquiv.ofBijective (AlgebraicGeometry.tildeToTop (R := CommRingCat.of A) M).toAddMonoidHom
    (ConcreteCategory.bijective_of_isIso (tilde.toOpen (R := CommRingCat.of A) M ⊤))

lemma chartGlueData_map_fst_top (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
    (aFin : A_fin) (aInf : A_inf)
    (eOv : root12Submodule A_ov K (rInf aInf) ≃ₗ[A_ov] root12Submodule A_ov K (rFin aFin))
    (x : root12Submodule A_fin K aFin) :
    ((chartGlueData rFin rInf hFin hInf aFin aInf eOv).map WalkingSpan.Hom.fst).app ⊤
        (chartTopEquiv A_fin (K := K) aFin x) =
      chartTopEquiv A_ov (K := K) (rFin aFin) (root12RestrictHom rFin hFin aFin x) := by
  let M_fin := ModuleCat.of A_fin (root12Submodule A_fin K aFin)
  let M_ov := ModuleCat.of A_ov (root12Submodule A_ov K (rFin aFin))
  have h1 := tilde_map_val_app_toOpen (R := CommRingCat.of A_fin)
    (root12RestrictHom rFin hFin aFin) ⊤ x
  have h2 := tildeRestrictScalarsIsoPushforward_hom_toOpen (CommRingCat.ofHom rFin) M_ov
    (root12RestrictHom rFin hFin aFin x)
  exact ((congrArg ((tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom rFin)
    M_ov).hom.val.app (.op ⊤)) h1).trans h2 : _)

lemma chartGlueData_map_snd_top (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
    (aFin : A_fin) (aInf : A_inf)
    (eOv : root12Submodule A_ov K (rInf aInf) ≃ₗ[A_ov] root12Submodule A_ov K (rFin aFin))
    (x : root12Submodule A_inf K aInf) :
    ((chartGlueData rFin rInf hFin hInf aFin aInf eOv).map WalkingSpan.Hom.snd).app ⊤
        (chartTopEquiv A_inf (K := K) aInf x) =
      chartTopEquiv A_ov (K := K) (rFin aFin) (eOv (root12RestrictHom rInf hInf aInf x)) := by
  let M_inf := ModuleCat.of A_inf (root12Submodule A_inf K aInf)
  let M_ov := ModuleCat.of A_ov (root12Submodule A_ov K (rFin aFin))
  let fInf := root12RestrictHom rInf hInf aInf ≫
    (ModuleCat.restrictScalars rInf).map eOv.toModuleIso.hom
  have h1 := tilde_map_val_app_toOpen (R := CommRingCat.of A_inf) fInf ⊤ x
  have h2 := tildeRestrictScalarsIsoPushforward_hom_toOpen (CommRingCat.ofHom rInf) M_ov (fInf x)
  exact ((congrArg ((tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom rInf)
    M_ov).hom.val.app (.op ⊤)) h1).trans h2 : _)

def chartGlobalFamily (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))]
    (aFin : A_fin) (aInf : A_inf)
    (eOv : root12Submodule A_ov K (rInf aInf) ≃ₗ[A_ov] root12Submodule A_ov K (rFin aFin))
    (x : K) (hxL : x ∈ root12Submodule A_fin K aFin) (hxR : x ∈ root12Submodule A_inf K aInf)
    (j : WalkingSpan) :
    Γ((Scheme.Modules.pushforward (colimit.ι (span (Spec.map (CommRingCat.ofHom rFin))
      (Spec.map (CommRingCat.ofHom rInf))) j)).obj
        ((chartGlueData rFin rInf hFin hInf aFin aInf eOv).obj j), ⊤) :=
  match j with
  | .zero => chartTopEquiv A_ov (K := K) (rFin aFin) (root12RestrictHom rFin hFin aFin ⟨x, hxL⟩)
  | .left => chartTopEquiv A_fin (K := K) aFin ⟨x, hxL⟩
  | .right => chartTopEquiv A_inf (K := K) aInf ⟨x, hxR⟩

lemma chartGlueData_global_compat (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
    (aFin : A_fin) (aInf : A_inf)
    (eOv : root12Submodule A_ov K (rInf aInf) ≃ₗ[A_ov] root12Submodule A_ov K (rFin aFin))
    (heOv : ∀ x : root12Submodule A_ov K (rInf aInf), (eOv x).1 = x.1)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))]
    (x : K) (hxL : x ∈ root12Submodule A_fin K aFin) (hxR : x ∈ root12Submodule A_inf K aInf)
    {i j : WalkingSpan} (f : i ⟶ j) :
    ((chartGlueData rFin rInf hFin hInf aFin aInf eOv).transition f).app ⊤
        (chartGlobalFamily rFin rInf hFin hInf aFin aInf eOv x hxL hxR j) =
      chartGlobalFamily rFin rInf hFin hInf aFin aInf eOv x hxL hxR i := by
  rcases (f : WidePushoutShape.Hom i j) with i | p
  · rw [show (WidePushoutShape.Hom.id i : i ⟶ i) = 𝟙 i from rfl, transition_app_top_eq]
    let s₀ : Γ(chartGlueObj (K := K) rFin rInf aFin aInf i, ⊤) :=
      chartGlobalFamily rFin rInf hFin hInf aFin aInf eOv x hxL hxR i
    change ((chartGlueMap rFin rInf hFin hInf aFin aInf eOv (.id i)).app ⊤) s₀ = s₀
    dsimp only [chartGlueMap]
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.pushforwardId_inv_app_app, Scheme.Modules.pushforwardCongr_hom_app_app]
    change (chartGlueObj (K := K) rFin rInf aFin aInf i).presheaf.map (eqToHom rfl).op s₀ = s₀
    rw [eqToHom_refl, op_id]
    exact ConcreteCategory.congr_hom
      ((chartGlueObj (K := K) rFin rInf aFin aInf i).presheaf.map_id (.op ⊤)) s₀
  · rcases p with left | right
    · rw [transition_app_top_eq]
      exact chartGlueData_map_fst_top rFin rInf hFin hInf aFin aInf eOv ⟨x, hxL⟩
    · rw [transition_app_top_eq]
      rw [show chartGlobalFamily rFin rInf hFin hInf aFin aInf eOv x hxL hxR .right =
          chartTopEquiv A_inf (K := K) aInf ⟨x, hxR⟩ from rfl, chartGlueData_map_snd_top]
      exact congrArg (chartTopEquiv A_ov (K := K) (rFin aFin)) (Subtype.ext (heOv _))

def chartProjLeft (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K) (aFin : A_fin) (aInf : A_inf)
    (eOv : root12Submodule A_ov K (rInf aInf) ≃ₗ[A_ov] root12Submodule A_ov K (rFin aFin))
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))]
    (s : Γ((chartGlueData rFin rInf hFin hInf aFin aInf eOv).glued, ⊤)) :
    root12Submodule A_fin K aFin :=
  (chartTopEquiv A_fin (K := K) aFin).symm
    (((chartGlueData rFin rInf hFin hInf aFin aInf eOv).π .left).app ⊤ s)

def chartProjRight (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K) (aFin : A_fin) (aInf : A_inf)
    (eOv : root12Submodule A_ov K (rInf aInf) ≃ₗ[A_ov] root12Submodule A_ov K (rFin aFin))
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))]
    (s : Γ((chartGlueData rFin rInf hFin hInf aFin aInf eOv).glued, ⊤)) :
    root12Submodule A_inf K aInf :=
  (chartTopEquiv A_inf (K := K) aInf).symm
    (((chartGlueData rFin rInf hFin hInf aFin aInf eOv).π .right).app ⊤ s)

def chartGlueData_globalAddEquiv (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
    (aFin : A_fin) (aInf : A_inf)
    (eOv : root12Submodule A_ov K (rInf aInf) ≃ₗ[A_ov] root12Submodule A_ov K (rFin aFin))
    (heOv : ∀ x : root12Submodule A_ov K (rInf aInf), (eOv x).1 = x.1)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))] :
    Γ((chartGlueData rFin rInf hFin hInf aFin aInf eOv).glued, ⊤) ≃+
      root12InterAddSubgroup A_fin A_inf K aFin aInf := by
  let D := chartGlueData rFin rInf hFin hInf aFin aInf eOv
  let eL := chartTopEquiv A_fin (K := K) aFin
  let eR := chartTopEquiv A_inf (K := K) aInf
  let eZ := chartTopEquiv A_ov (K := K) (rFin aFin)
  let pL := chartProjLeft rFin rInf hFin hInf aFin aInf eOv
  let pR := chartProjRight rFin rInf hFin hInf aFin aInf eOv
  have hval : ∀ s : Γ(D.glued, ⊤), ((pL s : root12Submodule A_fin K aFin) : K) =
      ((pR s : root12Submodule A_inf K aInf) : K) := by
    intro s
    have h1 := D.transition_app_π_app WalkingSpan.Hom.fst ⊤ s
    have h2 := D.transition_app_π_app WalkingSpan.Hom.snd ⊤ s
    rw [transition_app_top_eq] at h1 h2
    have h1' : eZ (root12RestrictHom rFin hFin aFin (pL s)) = (D.π .zero).app ⊤ s := by
      have hm := (chartGlueData_map_fst_top rFin rInf hFin hInf aFin aInf eOv (pL s)).symm
      have hL : eL (pL s) = (D.π .left).app ⊤ s := eL.apply_symm_apply _
      exact hm.trans ((congrArg ((D.map WalkingSpan.Hom.fst).app ⊤) hL).trans h1)
    have h2' : eZ (eOv (root12RestrictHom rInf hInf aInf (pR s))) = (D.π .zero).app ⊤ s := by
      have hm := (chartGlueData_map_snd_top rFin rInf hFin hInf aFin aInf eOv (pR s)).symm
      have hR : eR (pR s) = (D.π .right).app ⊤ s := eR.apply_symm_apply _
      exact hm.trans ((congrArg ((D.map WalkingSpan.Hom.snd).app ⊤) hR).trans h2)
    have h3 := congrArg Subtype.val (eZ.injective (h1'.trans h2'.symm))
    exact h3.trans (heOv (root12RestrictHom rInf hInf aInf (pR s)))
  refine
    { toFun := fun s ↦ ⟨(pL s : K), (pL s).2, by rw [hval s]; exact (pR s).2⟩
      invFun := fun x ↦ Classical.choose (D.exists_π_app (U := ⊤)
        (chartGlobalFamily rFin rInf hFin hInf aFin aInf eOv x.1 x.2.1 x.2.2)
        (chartGlueData_global_compat rFin rInf hFin hInf aFin aInf eOv heOv x.1 x.2.1 x.2.2))
      left_inv := fun s ↦ by
        have hs' := Classical.choose_spec (D.exists_π_app (U := ⊤)
          (chartGlobalFamily rFin rInf hFin hInf aFin aInf eOv (pL s : K) (pL s).2
            (by rw [hval s]; exact (pR s).2))
          (chartGlueData_global_compat rFin rInf hFin hInf aFin aInf eOv heOv _ _ _))
        apply D.π_ext; intro j; rcases j with _ | left | right
        · rw [hs' .zero]
          have h1 := D.transition_app_π_app WalkingSpan.Hom.fst ⊤ s
          rw [transition_app_top_eq] at h1
          have hL : eL (pL s) = (D.π .left).app ⊤ s := eL.apply_symm_apply _
          exact (chartGlueData_map_fst_top rFin rInf hFin hInf aFin aInf eOv (pL s)).symm.trans
            ((congrArg ((D.map WalkingSpan.Hom.fst).app ⊤) hL).trans h1)
        · rw [hs' .left]; exact eL.apply_symm_apply _
        · rw [hs' .right]
          have heq : (⟨(pL s : K), by rw [hval s]; exact (pR s).2⟩ :
              root12Submodule A_inf K aInf) = pR s := Subtype.ext (hval s)
          change eR ⟨(pL s : K), _⟩ = (D.π .right).app ⊤ s
          rw [heq]; exact eR.apply_symm_apply _
      right_inv := fun x ↦ by
        have hx := Classical.choose_spec (D.exists_π_app (U := ⊤)
          (chartGlobalFamily rFin rInf hFin hInf aFin aInf eOv x.1 x.2.1 x.2.2)
          (chartGlueData_global_compat rFin rInf hFin hInf aFin aInf eOv heOv x.1 x.2.1 x.2.2))
        ext; change (pL (Classical.choose _) : K) = x.1
        dsimp only [pL, chartProjLeft]; rw [hx .left]
        exact congrArg Subtype.val (eL.symm_apply_apply ⟨x.1, x.2.1⟩)
      map_add' := fun s₁ s₂ ↦ by
        ext; change ((pL (s₁ + s₂) : root12Submodule A_fin K aFin) : K) = _
        have hp : pL (s₁ + s₂) = pL s₁ + pL s₂ := by
          dsimp only [pL, chartProjLeft]
          rw [map_add]
          exact eL.symm.map_add _ _
        rw [hp]; rfl }

lemma chartGlueData_globalAddEquiv_smul (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K) (aFin : A_fin) (aInf : A_inf)
    (eOv : root12Submodule A_ov K (rInf aInf) ≃ₗ[A_ov] root12Submodule A_ov K (rFin aFin))
    (heOv : ∀ x : root12Submodule A_ov K (rInf aInf), (eOv x).1 = x.1)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))]
    (s : Γ((chartGlueData rFin rInf hFin hInf aFin aInf eOv).glued, ⊤))
    (r : Γ(colimit (span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))), ⊤))
    (c : A_fin) (hc : (colimit.ι (span (Spec.map (CommRingCat.ofHom rFin))
      (Spec.map (CommRingCat.ofHom rInf))) .left).appTop r = (Scheme.ΓSpecIso (.of A_fin)).inv c) :
    ((chartGlueData_globalAddEquiv rFin rInf hFin hInf aFin aInf eOv heOv (r • s) : K)) =
      algebraMap A_fin K c *
        (chartGlueData_globalAddEquiv rFin rInf hFin hInf aFin aInf eOv heOv s : K) := by
  let D := chartGlueData rFin rInf hFin hInf aFin aInf eOv
  let pL := chartProjLeft rFin rInf hFin hInf aFin aInf eOv
  let M_fin := ModuleCat.of A_fin (root12Submodule A_fin K aFin)
  let t₀ : Γ(tilde (R := CommRingCat.of A_fin) M_fin, ⊤) := (D.π .left).app ⊤ s
  let t₁ : Γ(tilde (R := CommRingCat.of A_fin) M_fin, ⊤) := (D.π .left).app ⊤ (r • s)
  have hpi : t₁ = ((Scheme.ΓSpecIso (.of A_fin)).inv c : Γ(Spec (.of A_fin), ⊤)) • t₀ := by
    have hsm := Scheme.Modules.Hom.app_smul (D.π .left) (U := ⊤) r s
    change t₁ = ((colimit.ι (span (Spec.map (CommRingCat.ofHom rFin))
      (Spec.map (CommRingCat.ofHom rInf))) .left).appTop r) • t₀ at hsm
    rw [hc] at hsm; exact hsm
  have hm : pL (r • s) = (c : CommRingCat.of A_fin) • pL s := by
    apply (chartTopEquiv A_fin (K := K) aFin).injective
    have h1 : chartTopEquiv A_fin (K := K) aFin (pL (r • s)) = t₁ :=
      (chartTopEquiv A_fin (K := K) aFin).apply_symm_apply _
    have h2 : (tilde.toOpen (R := CommRingCat.of A_fin) M_fin ⊤).hom (pL s) = t₀ :=
      (chartTopEquiv A_fin (K := K) aFin).apply_symm_apply _
    have hsm := (tilde.toOpen (R := CommRingCat.of A_fin) M_fin ⊤).hom.map_smul c (pL s)
    let y : Γ(tilde (R := CommRingCat.of A_fin) M_fin, ⊤) :=
      (tilde.toOpen (R := CommRingCat.of A_fin) M_fin ⊤).hom (pL s)
    have hsm2 : ((c : CommRingCat.of A_fin) •
          (tilde.toOpen (R := CommRingCat.of A_fin) M_fin ⊤).hom (pL s)) =
        ((Scheme.ΓSpecIso (.of A_fin)).inv c : Γ(Spec (.of A_fin), ⊤)) • y :=
      ModuleCat.restrictScalars.smul_def (Scheme.ΓSpecIso (.of A_fin)).inv.hom c y
    have h3 : (tilde.toOpen (R := CommRingCat.of A_fin) M_fin ⊤).hom
          ((c : CommRingCat.of A_fin) • pL s) =
        ((Scheme.ΓSpecIso (.of A_fin)).inv c : Γ(Spec (.of A_fin), ⊤)) • t₀ :=
      hsm.trans (hsm2.trans
        (congrArg (((Scheme.ΓSpecIso (.of A_fin)).inv c : Γ(Spec (.of A_fin), ⊤)) • ·) h2))
    exact h1.trans (hpi.trans h3.symm)
  change ((pL (r • s) : root12Submodule A_fin K aFin) : K) = _
  rw [hm, Submodule.coe_smul, Algebra.smul_def]; rfl

end ChartGlobal

section LiftEnd

variable {J : Type} [SmallCategory J] {F : J ⥤ Scheme.{0}} [HasColimit F]

lemma lift_preimage_w (σ : colimit F ⟶ colimit F) (σ_j : ∀ j, F.obj j ⟶ F.obj j)
    (hw : ∀ j, σ_j j ≫ colimit.ι F j = colimit.ι F j ≫ σ) (j : J) (U : (colimit F).Opens) :
    σ_j j ⁻¹ᵁ colimit.ι F j ⁻¹ᵁ U = colimit.ι F j ⁻¹ᵁ σ ⁻¹ᵁ U := by
  change (σ_j j ≫ colimit.ι F j) ⁻¹ᵁ U = (colimit.ι F j ≫ σ) ⁻¹ᵁ U; rw [hw j]

lemma lift_preimage_compat (σ : colimit F ⟶ colimit F) (σ_j : ∀ j, F.obj j ⟶ F.obj j)
    (hw : ∀ j, σ_j j ≫ colimit.ι F j = colimit.ι F j ≫ σ) {i j : J} (f : i ⟶ j)
    (U : (colimit F).Opens) :
    σ_j i ⁻¹ᵁ colimit.ι F i ⁻¹ᵁ U = F.map f ⁻¹ᵁ σ_j j ⁻¹ᵁ colimit.ι F j ⁻¹ᵁ U := by
  change (σ_j i ≫ colimit.ι F i) ⁻¹ᵁ U = (F.map f ≫ σ_j j ≫ colimit.ι F j) ⁻¹ᵁ U
  rw [hw i, hw j, ← Category.assoc, colimit.w F f]

section WithLiftArgs

variable (D : TauCeti.ModulesGlueData F)
  [∀ {i j} (f : i ⟶ j), IsOpenImmersion (F.map f)]
  [(F ⋙ Scheme.forget).IsLocallyDirected] [Quiver.IsThin J]
  (σ : colimit F ⟶ colimit F) (σ_j : ∀ j, F.obj j ⟶ F.obj j)
  (hw : ∀ j, σ_j j ≫ colimit.ι F j = colimit.ι F j ≫ σ)
  (α_j : ∀ j, (Scheme.Modules.pushforward (σ_j j)).obj (D.obj j) ⟶ D.obj j)

abbrev ChartLiftCompat : Prop :=
  ∀ {i j : J} (f : i ⟶ j) (U : (colimit F).Opens)
    (s : Γ((Scheme.Modules.pushforward (σ_j j)).obj (D.obj j), colimit.ι F j ⁻¹ᵁ U)),
    (D.obj i).presheaf.map (eqToHom (by rw [← colimit.w F f]; rfl)).op
        ((D.map f).app (colimit.ι F j ⁻¹ᵁ U) ((α_j j).app (colimit.ι F j ⁻¹ᵁ U) s)) =
      (α_j i).app (colimit.ι F i ⁻¹ᵁ U)
        ((D.obj i).presheaf.map (eqToHom (lift_preimage_compat σ σ_j hw f U)).op
          ((D.map f).app (σ_j j ⁻¹ᵁ colimit.ι F j ⁻¹ᵁ U) s))

def chartLiftFamily (j : J) :
    (Scheme.Modules.pushforward σ).obj D.glued ⟶
      (Scheme.Modules.pushforward (colimit.ι F j)).obj (D.obj j) :=
  (Scheme.Modules.pushforward σ).map (D.π j) ≫
    (Scheme.Modules.pushforwardComp (colimit.ι F j) σ).hom.app _ ≫
    (Scheme.Modules.pushforwardCongr (hw j).symm).hom.app _ ≫
    (Scheme.Modules.pushforwardComp (σ_j j) (colimit.ι F j)).inv.app _ ≫
    (Scheme.Modules.pushforward (colimit.ι F j)).map (α_j j)

lemma chartLiftFamily_compat (hcompat : ChartLiftCompat D σ σ_j hw α_j) {i j : J} (f : i ⟶ j) :
    chartLiftFamily D σ σ_j hw α_j j ≫ D.transition f =
      chartLiftFamily D σ σ_j hw α_j i := by
  ext U s
  let s' : Γ(D.glued, σ ⁻¹ᵁ U) := s
  let pj : Γ(D.obj j, colimit.ι F j ⁻¹ᵁ σ ⁻¹ᵁ U) := (D.π j).app (σ ⁻¹ᵁ U) s'
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, D.transition_app_apply]
  change (D.obj i).presheaf.map (eqToHom (by rw [← colimit.w F f]; rfl)).op
      ((D.map f).app (colimit.ι F j ⁻¹ᵁ U) ((α_j j).app (colimit.ι F j ⁻¹ᵁ U)
        ((D.obj j).presheaf.map (eqToHom (lift_preimage_w σ σ_j hw j U)).op pj))) =
    (α_j i).app (colimit.ι F i ⁻¹ᵁ U)
      ((D.obj i).presheaf.map (eqToHom (lift_preimage_w σ σ_j hw i U)).op
        ((D.π i).app (σ ⁻¹ᵁ U) s'))
  have hcomp := hcompat f U ((D.obj j).presheaf.map
    (eqToHom (lift_preimage_w σ σ_j hw j U)).op pj)
  have hπ_raw := D.transition_app_π_app f (σ ⁻¹ᵁ U) s'
  rw [D.transition_app_apply] at hπ_raw
  have hπ : (D.obj i).presheaf.map (eqToHom (by rw [← colimit.w F f]; rfl)).op
      ((D.map f).app (colimit.ι F j ⁻¹ᵁ σ ⁻¹ᵁ U) pj) = (D.π i).app (σ ⁻¹ᵁ U) s' := hπ_raw
  rw [hcomp]; congr 1
  have hnat := ConcreteCategory.congr_hom ((D.map f).mapPresheaf.naturality
    (eqToHom (lift_preimage_w σ σ_j hw j U)).op) pj
  change (D.map f).app (σ_j j ⁻¹ᵁ colimit.ι F j ⁻¹ᵁ U)
      ((D.obj j).presheaf.map (eqToHom (lift_preimage_w σ σ_j hw j U)).op pj) =
    (D.obj i).presheaf.map (eqToHom (congrArg (F.map f ⁻¹ᵁ ·)
        (lift_preimage_w σ σ_j hw j U))).op
      ((D.map f).app (colimit.ι F j ⁻¹ᵁ σ ⁻¹ᵁ U) pj) at hnat
  have key : ∀ {U₁ U₂ U₃ : (F.obj i).Opens} (h₁₂ : U₁ = U₂) (h₂₃ : U₂ = U₃)
      (h₁₃ : U₁ = U₃) (y : Γ(D.obj i, U₃)),
      (D.obj i).presheaf.map (eqToHom h₁₂).op ((D.obj i).presheaf.map (eqToHom h₂₃).op y) =
        (D.obj i).presheaf.map (eqToHom h₁₃).op y := by
    rintro U₁ _ _ rfl rfl _; simp
  rw [hnat]
  have hw_col : σ_j i ⁻¹ᵁ colimit.ι F i ⁻¹ᵁ U = F.map f ⁻¹ᵁ colimit.ι F j ⁻¹ᵁ σ ⁻¹ᵁ U :=
    (lift_preimage_w σ σ_j hw i U).trans (by rw [← colimit.w F f]; rfl)
  exact (key _ _ hw_col _).trans ((key (lift_preimage_w σ σ_j hw i U)
    (by rw [← colimit.w F f]; rfl) hw_col _).symm.trans (congrArg _ hπ))

/-- Lift chart morphisms `α_j : (σ_j)_* (D.obj j) ⟶ D.obj j` compatible with `D.transition`
to a global glued morphism `σ_* D.glued ⟶ D.glued`. -/
def chartGlueData_lift_end (hcompat : ChartLiftCompat D σ σ_j hw α_j) :
    (Scheme.Modules.pushforward σ).obj D.glued ⟶ D.glued :=
  D.lift (chartLiftFamily D σ σ_j hw α_j) (chartLiftFamily_compat D σ σ_j hw α_j hcompat)

lemma chartGlueData_lift_end_π_app_top (hcompat : ChartLiftCompat D σ σ_j hw α_j) (j : J)
    (s : Γ((Scheme.Modules.pushforward σ).obj D.glued, ⊤)) :
    (D.π j).app ⊤ ((chartGlueData_lift_end D σ σ_j hw α_j hcompat).app ⊤ s) =
      (α_j j).app ⊤ ((D.obj j).presheaf.map (eqToHom (lift_preimage_w σ σ_j hw j ⊤)).op
        (((Scheme.Modules.pushforward σ).map (D.π j)).app ⊤ s)) := by
  have h1 := ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · ⊤)
    (D.lift_π (chartLiftFamily D σ σ_j hw α_j)
      (chartLiftFamily_compat D σ σ_j hw α_j hcompat) j)) s
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h1; exact h1
end WithLiftArgs
end LiftEnd
end Lib.HilbertModularForms.Silliman.DegreeOne
