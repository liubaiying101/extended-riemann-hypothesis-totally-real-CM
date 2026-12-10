module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesModule
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Chartwise Semilinear Lifts on `chartGlueDataOfRel` (`g = 1`)

Constructs `chartSemilinearLift`, `ChartSemilinearData`, `chartGlueDataOfRel_lift_end`,
and `chartGlueDataOfRel_lift_end_global` via `tilde_hom_ext`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
  TopologicalSpace
open Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section AbstractChartLiftEnd

variable {A_fin A_inf A_ov K : Type}
  [CommRing A_fin] [IsDomain A_fin] [IsIntegrallyClosed A_fin]
  [CommRing A_inf] [IsDomain A_inf] [IsIntegrallyClosed A_inf]
  [CommRing A_ov] [IsDomain A_ov] [IsIntegrallyClosed A_ov]
  [Field K] [Algebra A_fin K] [IsFractionRing A_fin K]
  [Algebra A_inf K] [IsFractionRing A_inf K]
  [Algebra A_ov K] [IsFractionRing A_ov K]

/-- Underlying linear map for `chartSemilinearLift`. -/
def chartSemilinearLinearMap (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra A K] [IsFractionRing A K] (a : A) (τ : A →+* A) (φK : K →+ K)
    (hφ : ∀ {x : K}, x ∈ root12Submodule A K a → φK x ∈ root12Submodule A K a)
    (hsmul : ∀ (r : A) (x : K), φK (algebraMap A K (τ r) * x) = algebraMap A K r * φK x) :
    (ModuleCat.restrictScalars (CommRingCat.ofHom τ).hom).obj
        (ModuleCat.of A (root12Submodule A K a)) ⟶
      ModuleCat.of A (root12Submodule A K a) :=
  let M := ModuleCat.of A (root12Submodule A K a)
  ModuleCat.ofHom (X := (ModuleCat.restrictScalars (CommRingCat.ofHom τ).hom).obj M) (Y := M)
    { toFun := fun x ↦ ⟨φK (x : root12Submodule A K a).1, hφ (x : root12Submodule A K a).2⟩
      map_add' := fun x y ↦ Subtype.ext (φK.map_add _ _)
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply]
        let x₀ : root12Submodule A K a := x
        have hsm : (r • x : root12Submodule A K a) = τ r • x₀ :=
          ModuleCat.restrictScalars.smul_def (CommRingCat.ofHom τ).hom r x
        refine Subtype.ext ?_
        change φK ((r • x : root12Submodule A K a).1) =
          (r • (⟨φK x₀.1, hφ x₀.2⟩ : root12Submodule A K a)).1
        rw [hsm, Submodule.coe_smul, Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def]
        exact hsmul r x₀.1 }

/-- Single-chart semilinear lift `(Spec τ)_* (root12Submodule A K a)~ ⟶ (root12Submodule A K a)~`. -/
def chartSemilinearLift (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra A K] [IsFractionRing A K] (a : A) (τ : A →+* A) (φK : K →+ K)
    (hφ : ∀ {x : K}, x ∈ root12Submodule A K a → φK x ∈ root12Submodule A K a)
    (hsmul : ∀ (r : A) (x : K), φK (algebraMap A K (τ r) * x) = algebraMap A K r * φK x) :
    (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom τ))).obj
        (tilde (R := CommRingCat.of A) (ModuleCat.of A (root12Submodule A K a))) ⟶
      tilde (R := CommRingCat.of A) (ModuleCat.of A (root12Submodule A K a)) :=
  (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom τ)
    (ModuleCat.of A (root12Submodule A K a))).inv ≫
    tilde.map (chartSemilinearLinearMap A (K := K) a τ φK hφ hsmul)

lemma chartSemilinearLift_app_top (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra A K] [IsFractionRing A K] (a : A) (τ : A →+* A) (φK : K →+ K)
    (hφ : ∀ {x : K}, x ∈ root12Submodule A K a → φK x ∈ root12Submodule A K a)
    (hsmul : ∀ (r : A) (x : K), φK (algebraMap A K (τ r) * x) = algebraMap A K r * φK x)
    (x : root12Submodule A K a) :
    (chartSemilinearLift A (K := K) a τ φK hφ hsmul).app ⊤ (chartTopEquiv A (K := K) a x) =
      chartTopEquiv A (K := K) a ⟨φK x.1, hφ x.2⟩ := by
  let M := ModuleCat.of A (root12Submodule A K a)
  have hiso_inv : (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom τ) M).inv.val.app (.op ⊤)
      (tilde.toOpen (R := CommRingCat.of A) M ⊤ x) =
      tilde.toOpen (R := CommRingCat.of A)
        ((ModuleCat.restrictScalars (CommRingCat.ofHom τ).hom).obj M) ⊤ x := by
    have h1 := tildeRestrictScalarsIsoPushforward_hom_toOpen (CommRingCat.ofHom τ) M x
    have h2 := congrArg (fun g : tilde ((ModuleCat.restrictScalars (CommRingCat.ofHom τ).hom).obj M) ⟶
        tilde ((ModuleCat.restrictScalars (CommRingCat.ofHom τ).hom).obj M) ↦
        g.val.app (.op ⊤) (tilde.toOpen (R := CommRingCat.of A)
          ((ModuleCat.restrictScalars (CommRingCat.ofHom τ).hom).obj M) ⊤ x))
      (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom τ) M).hom_inv_id
    change ((tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom τ) M).inv.val.app (.op ⊤))
        (((tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom τ) M).hom.val.app (.op ⊤)) _) = _ at h2
    rw [h1] at h2
    exact h2
  dsimp only [chartSemilinearLift]
  erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  change (tilde.map (chartSemilinearLinearMap A (K := K) a τ φK hφ hsmul)).val.app (.op ⊤)
    ((tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom τ) M).inv.val.app (.op ⊤)
      (tilde.toOpen (R := CommRingCat.of A) M ⊤ x)) = _
  rw [hiso_inv]
  exact tilde_map_val_app_toOpen (R := CommRingCat.of A)
    (chartSemilinearLinearMap A (K := K) a τ φK hφ hsmul) ⊤ x

lemma lift_compat_mor_eq {A B : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra A K] [IsFractionRing A K] [Algebra B K] [IsFractionRing B K]
    (r : A →+* B) (a : A) (b : B) (τA : A →+* A) (τB : B →+* B) (hOv : r.comp τA = τB.comp r)
    (φK : K →+ K)
    (hφA : ∀ {x : K}, x ∈ root12Submodule A K a → φK x ∈ root12Submodule A K a)
    (hφB : ∀ {x : K}, x ∈ root12Submodule B K b → φK x ∈ root12Submodule B K b)
    (hsmulA : ∀ (c : A) (x : K), φK (algebraMap A K (τA c) * x) = algebraMap A K c * φK x)
    (hsmulB : ∀ (c : B) (x : K), φK (algebraMap B K (τB c) * x) = algebraMap B K c * φK x)
    (dMap : tilde (R := CommRingCat.of A) (ModuleCat.of A (root12Submodule A K a)) ⟶
      (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom r))).obj
        (tilde (R := CommRingCat.of B) (ModuleCat.of B (root12Submodule B K b))))
    (hdMap : ∀ m : root12Submodule A K a,
      ∃ (y : root12Submodule B K b), dMap.app ⊤ (chartTopEquiv A (K := K) a m) =
        chartTopEquiv B (K := K) b y ∧ y.1 = m.1) :
    let σA := Spec.map (CommRingCat.ofHom τA)
    let σB := Spec.map (CommRingCat.ofHom τB)
    let rSpec := Spec.map (CommRingCat.ofHom r)
    have hsq : σB ≫ rSpec = rSpec ≫ σA := by
      dsimp only [σB, rSpec, σA]
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hOv]
    chartSemilinearLift A (K := K) a τA φK hφA hsmulA ≫ dMap =
      (Scheme.Modules.pushforward σA).map dMap ≫
        (Scheme.Modules.pushforwardComp rSpec σA).hom.app _ ≫
        (Scheme.Modules.pushforwardCongr hsq.symm).hom.app _ ≫
        (Scheme.Modules.pushforwardComp σB rSpec).inv.app _ ≫
        (Scheme.Modules.pushforward rSpec).map (chartSemilinearLift B (K := K) b τB φK hφB hsmulB) := by
  intro σA σB rSpec hsq
  let M := ModuleCat.of A (root12Submodule A K a)
  rw [← cancel_epi (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom τA) M).hom]
  refine tilde_hom_ext fun m ↦ ?_
  have hiso := tildeRestrictScalarsIsoPushforward_hom_toOpen (CommRingCat.ofHom τA) M m
  let m₀ : root12Submodule A K a := m
  obtain ⟨y₁, hy₁, hy₁_val⟩ := hdMap ⟨φK m₀.1, hφA m₀.2⟩
  obtain ⟨y₂, hy₂, hy₂_val⟩ := hdMap m₀
  have hLHS : (((tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom τA) M).hom ≫
      chartSemilinearLift A (K := K) a τA φK hφA hsmulA ≫ dMap).val.app (.op ⊤))
      (tilde.toOpen (R := CommRingCat.of A)
        ((ModuleCat.restrictScalars (CommRingCat.ofHom τA).hom).obj M) ⊤ m) =
      chartTopEquiv B (K := K) b y₁ := by
    change dMap.app ⊤ ((chartSemilinearLift A (K := K) a τA φK hφA hsmulA).app ⊤
      ((tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom τA) M).hom.val.app (.op ⊤)
        (tilde.toOpen (R := CommRingCat.of A)
          ((ModuleCat.restrictScalars (CommRingCat.ofHom τA).hom).obj M) ⊤ m))) = _
    rw [hiso]
    change dMap.app ⊤ ((chartSemilinearLift A (K := K) a τA φK hφA hsmulA).app ⊤
      (chartTopEquiv A (K := K) a m₀)) = _
    rw [chartSemilinearLift_app_top, hy₁]
  have hRHS : (((tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom τA) M).hom ≫
      (Scheme.Modules.pushforward σA).map dMap ≫
      (Scheme.Modules.pushforwardComp rSpec σA).hom.app _ ≫
      (Scheme.Modules.pushforwardCongr hsq.symm).hom.app _ ≫
      (Scheme.Modules.pushforwardComp σB rSpec).inv.app _ ≫
      (Scheme.Modules.pushforward rSpec).map
        (chartSemilinearLift B (K := K) b τB φK hφB hsmulB)).val.app (.op ⊤))
      (tilde.toOpen (R := CommRingCat.of A)
        ((ModuleCat.restrictScalars (CommRingCat.ofHom τA).hom).obj M) ⊤ m) =
      chartTopEquiv B (K := K) b ⟨φK y₂.1, hφB y₂.2⟩ := by
    change (chartSemilinearLift B (K := K) b τB φK hφB hsmulB).app ⊤
      (((tilde (R := CommRingCat.of B) _).presheaf.map (eqToHom (rfl : ⊤ = ⊤)).op)
        (dMap.app ⊤ (((tilde (R := CommRingCat.of A) M).presheaf.map (eqToHom (rfl : ⊤ = ⊤)).op)
          ((tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom τA) M).hom.val.app (.op ⊤)
            (tilde.toOpen (R := CommRingCat.of A)
              ((ModuleCat.restrictScalars (CommRingCat.ofHom τA).hom).obj M) ⊤ m))))) = _
    rw [hiso]
    simp only [eqToHom_refl, op_id]
    change (chartSemilinearLift B (K := K) b τB φK hφB hsmulB).app ⊤
      (dMap.app ⊤ (chartTopEquiv A (K := K) a m₀)) = _
    rw [hy₂, chartSemilinearLift_app_top]
  refine hLHS.trans (Eq.trans ?_ hRHS.symm)
  congr 1; exact Subtype.ext (hy₁_val.trans (congrArg φK hy₂_val.symm))

private lemma eqToHom_naturality_pushforward {X : Scheme.{0}} {σ : X ⟶ X} {M : X.Modules}
    (α : (Scheme.Modules.pushforward σ).obj M ⟶ M) {U₁ U₂ W₀ : X.Opens} (h : U₁ = U₂)
    (h₀ : σ ⁻¹ᵁ U₂ = W₀) (h₁ : σ ⁻¹ᵁ U₁ = W₀) (t : Γ(M, W₀)) :
    M.presheaf.map (eqToHom h).op (α.app U₂ (M.presheaf.map (eqToHom h₀).op t)) =
      α.app U₁ (M.presheaf.map (eqToHom h₁).op t) := by
  subst h
  obtain rfl : h₁ = h₀ := rfl
  simp

lemma lift_compat_app_of_mor_eq {J : Type} [SmallCategory J] {F : J ⥤ Scheme.{0}}
    (D : TauCeti.ModulesGlueData F) [∀ {i j} (f : i ⟶ j), IsOpenImmersion (F.map f)]
    [(F ⋙ Scheme.forget).IsLocallyDirected] [Quiver.IsThin J]
    (σ : colimit F ⟶ colimit F) (σ_j : ∀ j, F.obj j ⟶ F.obj j)
    (hw : ∀ j, σ_j j ≫ colimit.ι F j = colimit.ι F j ≫ σ)
    (α_j : ∀ j, (Scheme.Modules.pushforward (σ_j j)).obj (D.obj j) ⟶ D.obj j)
    {i j : J} (f : i ⟶ j) (h_sq : σ_j i ≫ F.map f = F.map f ≫ σ_j j)
    (hmor : α_j j ≫ D.map f = (Scheme.Modules.pushforward (σ_j j)).map (D.map f) ≫
      (Scheme.Modules.pushforwardComp (F.map f) (σ_j j)).hom.app _ ≫
      (Scheme.Modules.pushforwardCongr h_sq.symm).hom.app _ ≫
      (Scheme.Modules.pushforwardComp (σ_j i) (F.map f)).inv.app _ ≫
      (Scheme.Modules.pushforward (F.map f)).map (α_j i))
    (U : (colimit F).Opens) (s : Γ((Scheme.Modules.pushforward (σ_j j)).obj (D.obj j),
      colimit.ι F j ⁻¹ᵁ U)) :
    (D.obj i).presheaf.map (eqToHom (by rw [← colimit.w F f]; rfl)).op
        ((D.map f).app (colimit.ι F j ⁻¹ᵁ U) ((α_j j).app (colimit.ι F j ⁻¹ᵁ U) s)) =
      (α_j i).app (colimit.ι F i ⁻¹ᵁ U)
        ((D.obj i).presheaf.map (eqToHom (lift_preimage_compat σ σ_j hw f U)).op
          ((D.map f).app (σ_j j ⁻¹ᵁ colimit.ι F j ⁻¹ᵁ U) s)) := by
  let V := colimit.ι F j ⁻¹ᵁ U
  have happ := ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · V) hmor) s
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at happ
  rw [happ]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardCongr_hom_app_app,
    Scheme.Modules.pushforwardComp_inv_app_app]
  have h1 : σ_j i ⁻¹ᵁ F.map f ⁻¹ᵁ V = F.map f ⁻¹ᵁ σ_j j ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, h_sq, Scheme.Hom.comp_preimage]
  change (D.obj i).presheaf.map (eqToHom _).op
      ((α_j i).app (F.map f ⁻¹ᵁ V) ((D.obj i).presheaf.map (eqToHom h1).op
        ((D.map f).app (σ_j j ⁻¹ᵁ V) s))) = _
  exact eqToHom_naturality_pushforward (α_j i) _ h1 (lift_preimage_compat σ σ_j hw f U)
    ((D.map f).app (σ_j j ⁻¹ᵁ V) s)

/-- Chartwise semilinear action data lifting to an endomorphism of `chartGlueDataOfRel`. -/
structure ChartSemilinearData (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))] (aFin : A_fin) (aInf : A_inf) where
  τFin : A_fin →+* A_fin
  τInf : A_inf →+* A_inf
  τOv : A_ov →+* A_ov
  hOvFin : rFin.comp τFin = τOv.comp rFin
  hOvInf : rInf.comp τInf = τOv.comp rInf
  σ : colimit (span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))) ⟶
    colimit (span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf)))
  hwFin : Spec.map (CommRingCat.ofHom τFin) ≫
    colimit.ι (span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))) .left =
    colimit.ι (span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))) .left ≫ σ
  hwInf : Spec.map (CommRingCat.ofHom τInf) ≫
    colimit.ι (span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))) .right =
    colimit.ι (span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))) .right ≫ σ
  φK : K →+ K
  hφ_fin : ∀ {x : K}, x ∈ root12Submodule A_fin K aFin → φK x ∈ root12Submodule A_fin K aFin
  hφ_inf : ∀ {x : K}, x ∈ root12Submodule A_inf K aInf → φK x ∈ root12Submodule A_inf K aInf
  hφ_ov : ∀ {x : K}, x ∈ root12Submodule A_ov K (rFin aFin) → φK x ∈ root12Submodule A_ov K (rFin aFin)
  hsmul_fin : ∀ (r : A_fin) (x : K), φK (algebraMap A_fin K (τFin r) * x) = algebraMap A_fin K r * φK x
  hsmul_inf : ∀ (r : A_inf) (x : K), φK (algebraMap A_inf K (τInf r) * x) = algebraMap A_inf K r * φK x
  hsmul_ov : ∀ (r : A_ov) (x : K), φK (algebraMap A_ov K (τOv r) * x) = algebraMap A_ov K r * φK x

def ChartSemilinearData.σ_j {rFin : A_fin →+* A_ov} {rInf : A_inf →+* A_ov}
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))] {aFin : A_fin} {aInf : A_inf}
    (S : ChartSemilinearData (K := K) rFin rInf aFin aInf) :
    ∀ j : WalkingSpan,
      (span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))).obj j ⟶
        (span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))).obj j
  | .zero => Spec.map (CommRingCat.ofHom S.τOv)
  | .left => Spec.map (CommRingCat.ofHom S.τFin)
  | .right => Spec.map (CommRingCat.ofHom S.τInf)

lemma ChartSemilinearData.hw {rFin : A_fin →+* A_ov} {rInf : A_inf →+* A_ov}
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))] {aFin : A_fin} {aInf : A_inf}
    (S : ChartSemilinearData (K := K) rFin rInf aFin aInf) :
    ∀ j : WalkingSpan,
      S.σ_j j ≫ colimit.ι (span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))) j =
        colimit.ι (span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))) j ≫ S.σ := by
  let F := span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))
  intro j; rcases j with _ | left | right
  · calc Spec.map (CommRingCat.ofHom S.τOv) ≫ colimit.ι F .zero
        = Spec.map (CommRingCat.ofHom S.τOv) ≫ (F.map (.init .left) ≫ colimit.ι F .left) := by
          rw [colimit.w F (.init .left)]
      _ = (Spec.map (CommRingCat.ofHom S.τOv) ≫ Spec.map (CommRingCat.ofHom rFin)) ≫
            colimit.ι F .left := by rw [Category.assoc]; rfl
      _ = (Spec.map (CommRingCat.ofHom rFin) ≫ Spec.map (CommRingCat.ofHom S.τFin)) ≫
            colimit.ι F .left := by
          rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
            ← CommRingCat.ofHom_comp, S.hOvFin]
      _ = F.map (.init .left) ≫ (Spec.map (CommRingCat.ofHom S.τFin) ≫ colimit.ι F .left) := by
          rw [Category.assoc]; rfl
      _ = colimit.ι F .zero ≫ S.σ := by rw [S.hwFin, ← Category.assoc, colimit.w F (.init .left)]
  · exact S.hwFin
  · exact S.hwInf

def ChartSemilinearData.α_j {rFin : A_fin →+* A_ov} {rInf : A_inf →+* A_ov}
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))]
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
    {aFin : A_fin} {aInf : A_inf} (j_ov j_ovInv : A_ov) (w : ℕ)
    (hj_mul : algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv = 1)
    (hrel : algebraMap A_ov K (rFin aFin) = algebraMap A_ov K (rInf aInf) * algebraMap A_ov K j_ov ^ w)
    (S : ChartSemilinearData (K := K) rFin rInf aFin aInf) :
    ∀ j : WalkingSpan,
      (Scheme.Modules.pushforward (S.σ_j j)).obj
          ((chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel).obj j) ⟶
        (chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel).obj j
  | .zero => chartSemilinearLift A_ov (K := K) (rFin aFin) S.τOv S.φK S.hφ_ov S.hsmul_ov
  | .left => chartSemilinearLift A_fin (K := K) aFin S.τFin S.φK S.hφ_fin S.hsmul_fin
  | .right => chartSemilinearLift A_inf (K := K) aInf S.τInf S.φK S.hφ_inf S.hsmul_inf

theorem chartGlueDataOfRel_lift_compat (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
    (aFin : A_fin) (aInf : A_inf) (j_ov j_ovInv : A_ov) (w : ℕ)
    (hj_mul : algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv = 1)
    (hrel : algebraMap A_ov K (rFin aFin) = algebraMap A_ov K (rInf aInf) * algebraMap A_ov K j_ov ^ w)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))]
    (S : ChartSemilinearData (K := K) rFin rInf aFin aInf) :
    ChartLiftCompat
      (chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel)
      S.σ S.σ_j S.hw (S.α_j hFin hInf j_ov j_ovInv w hj_mul hrel) := by
  let F := span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))
  let D := chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel
  let α_j := S.α_j hFin hInf j_ov j_ovInv w hj_mul hrel
  intro i j f U s
  have hid_eq (k : WalkingSpan) (W : (F.obj k).Opens) (hW : W = F.map (𝟙 k) ⁻¹ᵁ W)
      (t : Γ(D.obj k, W)) :
      (D.obj k).presheaf.map (eqToHom hW).op ((D.map (𝟙 k)).app W t) = t := by
    change (D.obj k).presheaf.map (eqToHom hW).op
        ((chartGlueMap rFin rInf hFin hInf aFin aInf
          (root12OverlapEquivAux (rFin aFin) (rInf aInf) j_ov j_ovInv w hj_mul hrel)
          (WidePushoutShape.Hom.id k)).app W t) = t
    dsimp only [chartGlueMap]
    erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.pushforwardId_inv_app_app, Scheme.Modules.pushforwardCongr_hom_app_app,
      ConcreteCategory.id_apply, ← Functor.map_comp_apply, ← op_comp,
      Subsingleton.elim (_ ≫ _) (eqToHom (rfl : W = (𝟙 (F.obj k)) ⁻¹ᵁ W)), eqToHom_refl, op_id]
    exact ConcreteCategory.congr_hom ((D.obj k).presheaf.map_id (op W)) t
  have hid_case (k : WalkingSpan)
      (s₀ : Γ((Scheme.Modules.pushforward (S.σ_j k)).obj (D.obj k), colimit.ι F k ⁻¹ᵁ U)) :
      (D.obj k).presheaf.map (eqToHom (by rw [← colimit.w F (𝟙 k)])).op
          ((D.map (𝟙 k)).app (colimit.ι F k ⁻¹ᵁ U) ((α_j k).app (colimit.ι F k ⁻¹ᵁ U) s₀)) =
        (α_j k).app (colimit.ι F k ⁻¹ᵁ U)
          ((D.obj k).presheaf.map (eqToHom (lift_preimage_compat S.σ S.σ_j S.hw (𝟙 k) U)).op
            ((D.map (𝟙 k)).app (S.σ_j k ⁻¹ᵁ colimit.ι F k ⁻¹ᵁ U) s₀)) := by
    let t₀ : Γ(D.obj k, S.σ_j k ⁻¹ᵁ colimit.ι F k ⁻¹ᵁ U) := s₀
    erw [hid_eq k (colimit.ι F k ⁻¹ᵁ U) _ ((α_j k).app (colimit.ι F k ⁻¹ᵁ U) s₀),
      hid_eq k (S.σ_j k ⁻¹ᵁ colimit.ι F k ⁻¹ᵁ U) _ t₀]
  rcases i with _ | left | right <;> rcases j with _ | left | right
  · obtain rfl : f = 𝟙 WalkingSpan.zero := Subsingleton.elim _ _; exact hid_case WalkingSpan.zero s
  · obtain rfl : f = WidePushoutShape.Hom.init WalkingPair.left := Subsingleton.elim _ _
    have hmor := lift_compat_mor_eq (K := K) rFin aFin (rFin aFin) S.τFin S.τOv S.hOvFin S.φK
      S.hφ_fin S.hφ_ov S.hsmul_fin S.hsmul_ov (D.map (WidePushoutShape.Hom.init WalkingPair.left))
      fun m ↦ ⟨root12RestrictHom rFin hFin aFin m,
        chartGlueData_map_fst_top rFin rInf hFin hInf aFin aInf _ m, rfl⟩
    exact lift_compat_app_of_mor_eq D S.σ S.σ_j S.hw α_j
      (WidePushoutShape.Hom.init WalkingPair.left)
      (by
        change Spec.map (CommRingCat.ofHom S.τOv) ≫ Spec.map (CommRingCat.ofHom rFin) =
          Spec.map (CommRingCat.ofHom rFin) ≫ Spec.map (CommRingCat.ofHom S.τFin)
        rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← CommRingCat.ofHom_comp, S.hOvFin]) hmor U s
  · obtain rfl : f = WidePushoutShape.Hom.init WalkingPair.right := Subsingleton.elim _ _
    have hmor := lift_compat_mor_eq (K := K) rInf aInf (rFin aFin) S.τInf S.τOv S.hOvInf S.φK
      S.hφ_inf S.hφ_ov S.hsmul_inf S.hsmul_ov (D.map (WidePushoutShape.Hom.init WalkingPair.right))
      fun m ↦ ⟨root12OverlapEquivAux (rFin aFin) (rInf aInf) j_ov j_ovInv w hj_mul hrel
          (root12RestrictHom rInf hInf aInf m),
        chartGlueData_map_snd_top rFin rInf hFin hInf aFin aInf _ m, rfl⟩
    exact lift_compat_app_of_mor_eq D S.σ S.σ_j S.hw α_j
      (WidePushoutShape.Hom.init WalkingPair.right)
      (by
        change Spec.map (CommRingCat.ofHom S.τOv) ≫ Spec.map (CommRingCat.ofHom rInf) =
          Spec.map (CommRingCat.ofHom rInf) ≫ Spec.map (CommRingCat.ofHom S.τInf)
        rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← CommRingCat.ofHom_comp, S.hOvInf]) hmor U s
  · let f' : WidePushoutShape.Hom (some WalkingPair.left) none := f; exact nomatch f'
  · obtain rfl : f = 𝟙 WalkingSpan.left := Subsingleton.elim _ _; exact hid_case WalkingSpan.left s
  · let f' : WidePushoutShape.Hom (some WalkingPair.left) (some WalkingPair.right) := f; exact nomatch f'
  · let f' : WidePushoutShape.Hom (some WalkingPair.right) none := f; exact nomatch f'
  · let f' : WidePushoutShape.Hom (some WalkingPair.right) (some WalkingPair.left) := f; exact nomatch f'
  · obtain rfl : f = 𝟙 WalkingSpan.right := Subsingleton.elim _ _; exact hid_case WalkingSpan.right s

end AbstractChartLiftEnd

end Lib.HilbertModularForms.Silliman.DegreeOne
