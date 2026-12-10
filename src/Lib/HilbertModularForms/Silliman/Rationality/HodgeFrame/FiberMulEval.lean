module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.FiberEval
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SpecCHodgeMul
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.TensorMulEval
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Fiberwise Hodge-Frame Evaluation of Tensor Addition and Multiplication (`FiberMulEval`)

1. `pullbackGlobalHodgeAddIso` and `pullbackGlobalHodgeMulIso`: canonical pullback
   isomorphisms on `U` between tensor products / powers of `globalHodgeLinePow` and combined
   weights.
2. `hodgePullbackFiberEval_tensorPowAddIso_mulSections` and
   `hodgePullbackFiberEval_tensorPowMulIso_sectionTensorPow`: fiberwise Hodge evaluation over `U`
   converts `mulSections` and `sectionTensorPow` into multiplication and exponentiation in `ℂ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.PointFn
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

section FiberMul

variable {F : Type} [Field F] [NumberField F]

private lemma eqToHom_app_cast {X : Scheme.{0}} {M₁ M₂ : X.Modules} (h : M₁ = M₂) (U : X.Opens)
    (x : Γ(M₁, U)) (y : Γ(M₂, U)) (hxy : HEq x y) : (eqToHom h).app U x = y := by
  subst h; simp only [eqToHom_refl, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  exact eq_of_heq hxy

private lemma eqToHom_tensor_eqToHom {C : Type*} [Category C] [MonoidalCategory C]
    {X₁ X₂ Y₁ Y₂ : C} (h₁ : X₁ = X₂) (h₂ : Y₁ = Y₂) :
    eqToHom h₁ ⊗ₘ eqToHom h₂ = eqToHom (congrArg₂ (· ⊗ ·) h₁ h₂) := by
  subst h₁; subst h₂; simp

private lemma inv_comp_app_apply {X : Scheme.{0}} {M₁ M₂ M₃ : InvertibleSheaf X}
    (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) (U : X.Opens) (x : Γ(M₁.obj, U)) :
    ((f ≫ g).hom.app U) x = (g.hom.app U) ((f.hom.app U) x) := rfl

private lemma mod_eqToHom_comp_eqToHom_app {X : Scheme.{0}} {M₁ M₂ M₃ M₄ : X.Modules}
    (h₁ : M₁ = M₂) (f : M₂ ⟶ M₃) (h₂ : M₃ = M₄) (U : X.Opens)
    (x : Γ(M₁, U)) (y : Γ(M₂, U)) (z : Γ(M₄, U))
    (hxy : HEq x y) (hf : HEq (f.app U y) z) :
    ((eqToHom h₁ ≫ f ≫ eqToHom h₂).app U) x = z := by
  subst h₁; subst h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [eq_of_heq hxy]; exact eq_of_heq hf

private lemma pullback_comp_eval_eq {X Y Z : Scheme.{0}} (p : X ⟶ Y) (q : Y ⟶ Z)
    (L : InvertibleSheaf Z) {M : InvertibleSheaf X}
    (e : (InvertibleSheaf.pullback (p ≫ q)).obj L ≅ M)
    {K : InvertibleSheaf Y} (ψ : K ⟶ (InvertibleSheaf.pullback q).obj L) (U : X.Opens)
    (sec : Γ((Scheme.Modules.pullback p).obj K.obj, U)) :
    ((eqToIso (InvertibleSheaf.pullback_obj_obj (p ≫ q) L).symm ≪≫
      (SheafOfModules.isInvertible X).ι.mapIso e).hom.app U)
      (((Scheme.Modules.pullbackComp p q).hom.app L.obj).app U
        (((Scheme.Modules.pullback p).map ψ.hom).app U sec)) =
      ((InvertibleSheaf.pullback p).map ψ ≫
        (InvertibleSheaf.pullbackComp p q).hom.app L ≫ e.hom).hom.app U
        (sec : Γ(((InvertibleSheaf.pullback p).obj K).obj, U)) := by
  have hL : ∀ z : Γ((Scheme.Modules.pullback (p ≫ q)).obj L.obj, U),
      ((eqToIso (InvertibleSheaf.pullback_obj_obj (p ≫ q) L).symm ≪≫
        (SheafOfModules.isInvertible X).ι.mapIso e).hom.app U) z =
        e.hom.hom.app U (z : Γ(((InvertibleSheaf.pullback (p ≫ q)).obj L).obj, U)) := by
    intro z
    dsimp only [Iso.trans_hom, Functor.mapIso_hom, ObjectProperty.ι_map, eqToIso.hom]
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    exact congrArg (e.hom.hom.app U)
      (eqToHom_app_cast (InvertibleSheaf.pullback_obj_obj (p ≫ q) L).symm U z z HEq.rfl)
  erw [hL, inv_comp_app_apply, inv_comp_app_apply, InvertibleSheaf.pullback_map,
    InvertibleSheaf.pullbackComp_hom_app_hom]
  have h1 := mod_eqToHom_comp_eqToHom_app (InvertibleSheaf.pullback_obj_obj p K).symm
    ((Scheme.Modules.pullback p).map ψ.hom)
    (InvertibleSheaf.pullback_obj_obj p ((InvertibleSheaf.pullback q).obj L)) U
    (sec : Γ(((InvertibleSheaf.pullback p).obj K).obj, U)) sec
    (((Scheme.Modules.pullback p).map ψ.hom).app U sec :
      Γ(((InvertibleSheaf.pullback p).obj ((InvertibleSheaf.pullback q).obj L)).obj, U))
    HEq.rfl HEq.rfl
  have h2 := mod_eqToHom_comp_eqToHom_app
    (congrArg (Scheme.Modules.pullback p).obj (InvertibleSheaf.pullback_obj_obj q L))
    ((Scheme.Modules.pullbackComp p q).hom.app L.obj)
    (InvertibleSheaf.pullback_obj_obj (p ≫ q) L).symm U
    (((Scheme.Modules.pullback p).map ψ.hom).app U sec :
      Γ(((InvertibleSheaf.pullback p).obj ((InvertibleSheaf.pullback q).obj L)).obj, U))
    (((Scheme.Modules.pullback p).map ψ.hom).app U sec :
      Γ((Scheme.Modules.pullback q ⋙ Scheme.Modules.pullback p).obj L.obj, U))
    ((((Scheme.Modules.pullbackComp p q).hom.app L.obj).app U
        (((Scheme.Modules.pullback p).map ψ.hom).app U sec) :
      Γ((Scheme.Modules.pullback (p ≫ q)).obj L.obj, U)) :
      Γ(((InvertibleSheaf.pullback (p ≫ q)).obj L).obj, U))
    HEq.rfl HEq.rfl
  erw [h1, h2]

/-- Pullback compatibility isomorphism `(p_U^* ω^{⊗(a+b)}) ≅ (p_U^* ω^{⊗a}) ⊗ (p_U^* ω^{⊗b})`. -/
def pullbackGlobalHodgeAddIso (F_fam : HodgePullbackFamily F) (a b : ℕ) :
    (InvertibleSheaf.pullback F_fam.p_U).obj (globalHodgeLinePow F_fam.S F_fam.A F_fam.g (a + b)) ≅
      (InvertibleSheaf.pullback F_fam.p_U).obj (globalHodgeLinePow F_fam.S F_fam.A F_fam.g a) ⊗
      (InvertibleSheaf.pullback F_fam.p_U).obj (globalHodgeLinePow F_fam.S F_fam.A F_fam.g b) :=
  (InvertibleSheaf.pullback F_fam.p_U).mapIso (tensorPowAddIso (globalHodgeLine F_fam.S F_fam.A F_fam.g) a b) ≪≫
    (Functor.Monoidal.μIso (InvertibleSheaf.pullback F_fam.p_U)
      (globalHodgeLinePow F_fam.S F_fam.A F_fam.g a) (globalHodgeLinePow F_fam.S F_fam.A F_fam.g b)).symm

/-- Pullback compatibility isomorphism `(p_U^* ω^{⊗(m*r)}) ≅ (p_U^* ω^{⊗m})^{⊗ r}`. -/
def pullbackGlobalHodgeMulIso (F_fam : HodgePullbackFamily F) (m r : ℕ) :
    (InvertibleSheaf.pullback F_fam.p_U).obj (globalHodgeLinePow F_fam.S F_fam.A F_fam.g (m * r)) ≅
      TauCeti.tensorPow ((InvertibleSheaf.pullback F_fam.p_U).obj
        (globalHodgeLinePow F_fam.S F_fam.A F_fam.g m)) r :=
  (InvertibleSheaf.pullback F_fam.p_U).mapIso (tensorPowMulIso (globalHodgeLine F_fam.S F_fam.A F_fam.g) m r) ≪≫
    monoidalTensorPowIso (InvertibleSheaf.pullback F_fam.p_U) (globalHodgeLinePow F_fam.S F_fam.A F_fam.g m) r

lemma hodgePullbackFiberEval_tensorPowAddIso_mulSections (F_fam : HodgePullbackFamily F)
    (a b : ℕ) {W_U : F_fam.U.toScheme.Opens} {z : InfinitePlace F → ℂ}
    (hW_U : New.LandsIn (F_fam.D.η (fun w ↦ UpperHalfPlane.ofComplex (z w))) W_U)
    (t₁ : Γ((Scheme.Modules.pullback F_fam.p_U).obj
      (globalHodgeLinePow F_fam.S F_fam.A F_fam.g a).obj, W_U))
    (t₂ : Γ((Scheme.Modules.pullback F_fam.p_U).obj
      (globalHodgeLinePow F_fam.S F_fam.A F_fam.g b).obj, W_U)) :
    hodgePullbackFiberEval F_fam (a + b) hW_U
        ((pullbackGlobalHodgeAddIso F_fam a b).inv.hom.app W_U (mulSections _ _ W_U t₁ t₂)) =
      hodgePullbackFiberEval F_fam a hW_U t₁ * hodgePullbackFiberEval F_fam b hW_U t₂ := by
  let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
  let _ := F_fam.h_add τ
  let p_τ := F_fam.D.η τ ≫ F_fam.p_U
  let _ := smooth_baseChange F_fam.A F_fam.g p_τ
  let L_S := globalHodgeLine F_fam.S F_fam.A F_fam.g
  let α := InvertibleSheaf.pullbackComp (F_fam.D.η τ) F_fam.p_U
  let G := InvertibleSheaf.pullback (F_fam.D.η τ)
  let Fp := InvertibleSheaf.pullback p_τ
  let φ_n : ∀ n : ℕ, G.obj ((InvertibleSheaf.pullback F_fam.p_U).obj
      (globalHodgeLinePow F_fam.S F_fam.A F_fam.g n)) ≅
      hodgeLinePow ℂ (F_fam.A.baseChange p_τ) F_fam.g n :=
    fun n ↦ α.app (globalHodgeLinePow F_fam.S F_fam.A F_fam.g n) ≪≫
      globalHodgeLinePowPullbackIso F_fam.S F_fam.A F_fam.g n ℂ p_τ
  have hcomp_hom :
      (G.map (pullbackGlobalHodgeAddIso F_fam a b).hom ≫
        (Functor.Monoidal.μIso G _ _).inv) ≫ ((φ_n a).hom ⊗ₘ (φ_n b).hom) =
      (φ_n (a + b)).hom ≫
        (tensorPowAddIso (hodgeLine ℂ (F_fam.A.baseChange p_τ) F_fam.g) a b).hom := by
    let Hc := InvertibleSheaf.pullback F_fam.p_U ⋙ G
    have hcomp_δ : G.map (Functor.OplaxMonoidal.δ (InvertibleSheaf.pullback F_fam.p_U)
          (TauCeti.tensorPow L_S a) (TauCeti.tensorPow L_S b)) ≫ Functor.OplaxMonoidal.δ G _ _ =
        Functor.OplaxMonoidal.δ Hc (TauCeti.tensorPow L_S a) (TauCeti.tensorPow L_S b) :=
      (Functor.OplaxMonoidal.comp_δ (InvertibleSheaf.pullback F_fam.p_U) G _ _).symm
    have hα_δ : Functor.OplaxMonoidal.δ Hc (TauCeti.tensorPow L_S a) (TauCeti.tensorPow L_S b) ≫
        (α.hom.app (TauCeti.tensorPow L_S a) ⊗ₘ α.hom.app (TauCeti.tensorPow L_S b)) =
        α.hom.app (TauCeti.tensorPow L_S a ⊗ TauCeti.tensorPow L_S b) ≫
          Functor.OplaxMonoidal.δ Fp (TauCeti.tensorPow L_S a) (TauCeti.tensorPow L_S b) := by
      rw [← cancel_mono (Functor.LaxMonoidal.μ Fp _ _)]; simp only [Category.assoc]
      rw [Functor.Monoidal.δ_μ, Category.comp_id, ← cancel_epi (Functor.LaxMonoidal.μ Hc _ _),
        ← Category.assoc, ← Category.assoc, Functor.Monoidal.μ_δ, Category.id_comp]
      exact (NatTrans.IsMonoidal.tensor (τ := α.hom) _ _).symm
    have hm1 := monoidal_tensorPowAddIso Fp L_S a b
    have hm2 := tensorPowAddIso_natural (globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ) a b
    have hnat_α := α.hom.naturality (tensorPowAddIso L_S a b).hom
    change (G.map ((InvertibleSheaf.pullback F_fam.p_U).map (tensorPowAddIso L_S a b).hom ≫
          Functor.OplaxMonoidal.δ (InvertibleSheaf.pullback F_fam.p_U) _ _) ≫
        Functor.OplaxMonoidal.δ G _ _) ≫
        ((α.hom.app (TauCeti.tensorPow L_S a) ≫ (monoidalTensorPowIso Fp L_S a).hom ≫
            (TauCeti.tensorPowMapIso (globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ) a).hom) ⊗ₘ
          (α.hom.app (TauCeti.tensorPow L_S b) ≫ (monoidalTensorPowIso Fp L_S b).hom ≫
            (TauCeti.tensorPowMapIso (globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ) b).hom)) =
      (α.hom.app (TauCeti.tensorPow L_S (a + b)) ≫ (monoidalTensorPowIso Fp L_S (a + b)).hom ≫
          (TauCeti.tensorPowMapIso (globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ) (a + b)).hom) ≫
        (tensorPowAddIso (hodgeLine ℂ (F_fam.A.baseChange p_τ) F_fam.g) a b).hom
    rw [CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, reassoc_of% hcomp_δ]
    have hsplit : ((α.hom.app (TauCeti.tensorPow L_S a) ≫ (monoidalTensorPowIso Fp L_S a).hom ≫
          (TauCeti.tensorPowMapIso (globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ) a).hom) ⊗ₘ
          (α.hom.app (TauCeti.tensorPow L_S b) ≫ (monoidalTensorPowIso Fp L_S b).hom ≫
          (TauCeti.tensorPowMapIso (globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ) b).hom)) =
        (α.hom.app (TauCeti.tensorPow L_S a) ⊗ₘ α.hom.app (TauCeti.tensorPow L_S b)) ≫
          ((monoidalTensorPowIso Fp L_S a).hom ⊗ₘ (monoidalTensorPowIso Fp L_S b).hom) ≫
          ((TauCeti.tensorPowMapIso (globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ) a).hom ⊗ₘ
          (TauCeti.tensorPowMapIso (globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ) b).hom) := by
      rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
    rw [hsplit, reassoc_of% hα_δ]
    have hnat' : G.map ((InvertibleSheaf.pullback F_fam.p_U).map (tensorPowAddIso L_S a b).hom) ≫
        α.hom.app (TauCeti.tensorPow L_S a ⊗ TauCeti.tensorPow L_S b) =
        α.hom.app (TauCeti.tensorPow L_S (a + b)) ≫ Fp.map (tensorPowAddIso L_S a b).hom := hnat_α
    rw [← Category.assoc (G.map ((InvertibleSheaf.pullback F_fam.p_U).map _)), hnat', Category.assoc]
    have htail : Fp.map (tensorPowAddIso L_S a b).hom ≫ Functor.OplaxMonoidal.δ Fp _ _ ≫
        ((monoidalTensorPowIso Fp L_S a).hom ⊗ₘ (monoidalTensorPowIso Fp L_S b).hom) ≫
        ((TauCeti.tensorPowMapIso (globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ) a).hom ⊗ₘ
          (TauCeti.tensorPowMapIso (globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ) b).hom) =
        ((monoidalTensorPowIso Fp L_S (a + b)).hom ≫
          (TauCeti.tensorPowMapIso (globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ) (a + b)).hom) ≫
          (tensorPowAddIso (hodgeLine ℂ (F_fam.A.baseChange p_τ) F_fam.g) a b).hom := by
      simp only [Functor.Monoidal.μIso_inv] at hm1; simp only [Category.assoc]; rw [reassoc_of% hm1]; erw [← hm2]
    rw [htail]; simp only [Category.assoc]
  have hcomp_inv : G.map (pullbackGlobalHodgeAddIso F_fam a b).inv ≫ (φ_n (a + b)).hom =
      (Functor.Monoidal.μIso G _ _).inv ≫ ((φ_n a).hom ⊗ₘ (φ_n b).hom) ≫
        (tensorPowAddIso (hodgeLine ℂ (F_fam.A.baseChange p_τ) F_fam.g) a b).inv := by
    have h1 := inv_comp_of_iso_eq (G.mapIso (pullbackGlobalHodgeAddIso F_fam a b))
      (tensorPowAddIso _ a b) (φ_n (a + b)) ((Functor.Monoidal.μIso G _ _).symm ≪≫ (φ_n a ⊗ᵢ φ_n b)) ?_
    · simpa only [Functor.mapIso_inv, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
        tensorIso_hom, Category.assoc] using h1
    · simpa only [Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
        tensorIso_hom, Category.assoc] using hcomp_hom.symm
  let hle : ⊤ ≤ (F_fam.D.η τ) ⁻¹ᵁ W_U := ((landsIn_iff_preimage_eq_top _ _).mp hW_U).ge
  dsimp only [hodgePullbackFiberEval]
  erw [← Scheme.Hom.pullbackSectionsLE_naturality (F_fam.D.η τ) _ W_U ⊤ hle
    (pullbackGlobalHodgeAddIso F_fam a b).inv.hom]
  let sec₀ := (F_fam.D.η τ).pullbackSectionsLE
    (((InvertibleSheaf.pullback F_fam.p_U).obj (globalHodgeLinePow F_fam.S F_fam.A F_fam.g a)).obj ⊗
      ((InvertibleSheaf.pullback F_fam.p_U).obj (globalHodgeLinePow F_fam.S F_fam.A F_fam.g b)).obj)
    W_U ⊤ hle (mulSections _ _ W_U t₁ t₂)
  have happ := congrArg (fun f : G.obj (_ ⊗ _) ⟶ hodgeLinePow ℂ (F_fam.A.baseChange p_τ) F_fam.g (a + b) ↦
    f.hom.app ⊤ sec₀) hcomp_inv
  have hlhs_eq := pullback_comp_eval_eq (F_fam.D.η τ) F_fam.p_U (globalHodgeLinePow F_fam.S F_fam.A F_fam.g (a + b))
    (globalHodgeLinePowPullbackIso F_fam.S F_fam.A F_fam.g (a + b) ℂ p_τ) (pullbackGlobalHodgeAddIso F_fam a b).inv ⊤ sec₀
  change hodgeLinePowComplexEval (F_fam.u τ) (F_fam.h0 τ) F_fam.g F_fam.hg (a + b) _ = _
  erw [hlhs_eq]
  change hodgeLinePowComplexEval (F_fam.u τ) (F_fam.h0 τ) F_fam.g F_fam.hg (a + b)
      ((G.map (pullbackGlobalHodgeAddIso F_fam a b).inv ≫ (φ_n (a + b)).hom).hom.app ⊤ sec₀) = _
  erw [happ]
  have hδ : (((Functor.Monoidal.μIso G _ _).inv.hom.app ⊤) (sec₀ : Γ((G.obj (_ ⊗ _)).obj, ⊤))) =
      mulSections _ _ ⊤ ((F_fam.D.η τ).pullbackSectionsLE _ W_U ⊤ hle t₁)
        ((F_fam.D.η τ).pullbackSectionsLE _ W_U ⊤ hle t₂) := by
    dsimp only [Functor.Monoidal.μIso_inv]; rw [InvertibleSheaf.pullback_δ_hom, eqToHom_tensor_eqToHom]
    exact mod_eqToHom_comp_eqToHom_app _ (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (F_fam.D.η τ)) _ _) _
      ⊤ (sec₀ : Γ((G.obj (_ ⊗ _)).obj, ⊤)) sec₀ _ HEq.rfl
      (heq_of_eq (δ_app_pullbackSectionsLE_mulSections (F_fam.D.η τ) _ _ hle t₁ t₂))
  erw [inv_comp_app_apply, inv_comp_app_apply, hδ, mulSections_natural]; dsimp only [p_τ]
  rw [hodgeLinePowComplexEval_tensorPowAddIso_mulSections F_fam.g F_fam.hg (F_fam.u τ) (F_fam.h0 τ) a b]
  have h_pt (n : ℕ) (tn : Γ((Scheme.Modules.pullback F_fam.p_U).obj
      (globalHodgeLinePow F_fam.S F_fam.A F_fam.g n).obj, W_U)) :
      (hodgeLinePowComplexEval (F_fam.u τ) (F_fam.h0 τ) F_fam.g F_fam.hg n)
        ((φ_n n).hom.hom.app ⊤ ((F_fam.D.η τ).pullbackSectionsLE _ W_U ⊤ hle tn)) =
        hodgeLinePowComplexEval (F_fam.u τ) (F_fam.h0 τ) F_fam.g F_fam.hg n
          (((eqToIso (InvertibleSheaf.pullback_obj_obj (F_fam.D.η τ ≫ F_fam.p_U)
            (globalHodgeLinePow F_fam.S F_fam.A F_fam.g n)).symm ≪≫ (SheafOfModules.isInvertible _).ι.mapIso
              (globalHodgeLinePowPullbackIso F_fam.S F_fam.A F_fam.g n ℂ (F_fam.D.η τ ≫ F_fam.p_U))).hom.app ⊤)
            (((Scheme.Modules.pullbackComp (F_fam.D.η τ) F_fam.p_U).hom.app
              (globalHodgeLinePow F_fam.S F_fam.A F_fam.g n).obj).app ⊤
              ((F_fam.D.η τ).pullbackSectionsLE _ W_U ⊤ hle tn))) := by
    congr 1
    have hpb := (pullback_comp_eval_eq (F_fam.D.η τ) F_fam.p_U
      (globalHodgeLinePow F_fam.S F_fam.A F_fam.g n)
      (globalHodgeLinePowPullbackIso F_fam.S F_fam.A F_fam.g n ℂ p_τ)
      (𝟙 ((InvertibleSheaf.pullback F_fam.p_U).obj (globalHodgeLinePow F_fam.S F_fam.A F_fam.g n)))
      ⊤ ((F_fam.D.η τ).pullbackSectionsLE _ W_U ⊤ hle tn)).symm
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at hpb
    erw [ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hpb
    exact hpb
  erw [h_pt a t₁, h_pt b t₂]

lemma hodgePullbackFiberEval_tensorPowMulIso_sectionTensorPow (F_fam : HodgePullbackFamily F)
    (m r : ℕ) {W_U : F_fam.U.toScheme.Opens} {z : InfinitePlace F → ℂ}
    (hW_U : New.LandsIn (F_fam.D.η (fun w ↦ UpperHalfPlane.ofComplex (z w))) W_U)
    (t : Γ((Scheme.Modules.pullback F_fam.p_U).obj
      (globalHodgeLinePow F_fam.S F_fam.A F_fam.g m).obj, W_U)) :
    hodgePullbackFiberEval F_fam (m * r) hW_U
        ((pullbackGlobalHodgeMulIso F_fam m r).inv.hom.app W_U (sectionTensorPow _ r t)) =
      (hodgePullbackFiberEval F_fam m hW_U t) ^ r := by
  let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
  let _ := F_fam.h_add τ
  let p_τ := F_fam.D.η τ ≫ F_fam.p_U
  let _ := smooth_baseChange F_fam.A F_fam.g p_τ
  let L_S := globalHodgeLine F_fam.S F_fam.A F_fam.g
  let α := InvertibleSheaf.pullbackComp (F_fam.D.η τ) F_fam.p_U
  let G := InvertibleSheaf.pullback (F_fam.D.η τ)
  let Fp := InvertibleSheaf.pullback p_τ
  let hle : ⊤ ≤ (F_fam.D.η τ) ⁻¹ᵁ W_U := ((landsIn_iff_preimage_eq_top _ _).mp hW_U).ge
  induction r with
  | zero =>
    rw [pow_zero]
    let oneU : Γ(𝟙_ F_fam.U.toScheme.Modules, W_U) := (1 : Γ(F_fam.U.toScheme, W_U))
    have h0_inv : (pullbackGlobalHodgeMulIso F_fam m 0).inv =
        (Functor.Monoidal.εIso (InvertibleSheaf.pullback F_fam.p_U)).hom := by
      simp [pullbackGlobalHodgeMulIso, tensorPowMulIso, monoidalTensorPowIso]
      erw [Functor.mapIso_inv, Iso.refl_inv, CategoryTheory.Functor.map_id, Category.comp_id]
    have hunit' : G.map (Functor.Monoidal.εIso (InvertibleSheaf.pullback F_fam.p_U)).hom ≫
        α.hom.app (𝟙_ (InvertibleSheaf F_fam.S)) ≫
        (globalHodgeLinePowPullbackIso F_fam.S F_fam.A F_fam.g 0 ℂ p_τ).hom =
        (Functor.Monoidal.εIso G).inv := by
      have hc : (Functor.Monoidal.εIso (InvertibleSheaf.pullback F_fam.p_U ⋙ G)).inv =
          G.map (Functor.Monoidal.εIso (InvertibleSheaf.pullback F_fam.p_U)).inv ≫
            (Functor.Monoidal.εIso G).inv := by
        simp only [Functor.Monoidal.εIso_inv, Functor.OplaxMonoidal.comp_η]
      have hα_u : (Functor.Monoidal.εIso (InvertibleSheaf.pullback F_fam.p_U ⋙ G)).hom ≫
          α.hom.app (𝟙_ (InvertibleSheaf F_fam.S)) = (Functor.Monoidal.εIso Fp).hom :=
        NatTrans.IsMonoidal.unit (τ := α.hom)
      have hα_inv : α.hom.app (𝟙_ (InvertibleSheaf F_fam.S)) ≫ (Functor.Monoidal.εIso Fp).inv =
          (Functor.Monoidal.εIso (InvertibleSheaf.pullback F_fam.p_U ⋙ G)).inv := by
        rw [← Iso.inv_hom_id_assoc (Functor.Monoidal.εIso (InvertibleSheaf.pullback F_fam.p_U ⋙ G))
          (α.hom.app _ ≫ _), reassoc_of% hα_u, Iso.hom_inv_id, Category.comp_id]
      dsimp only [globalHodgeLinePowPullbackIso, globalHodgeLinePow, monoidalTensorPowIso,
        Iso.trans_hom, Iso.symm_hom]
      rw [TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_zero, Category.comp_id, hα_inv, hc,
        ← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    dsimp only [hodgePullbackFiberEval]
    erw [sectionTensorPow_zero, h0_inv, ← Scheme.Hom.pullbackSectionsLE_naturality (F_fam.D.η τ)
      _ W_U ⊤ hle (Functor.Monoidal.εIso (InvertibleSheaf.pullback F_fam.p_U)).hom.hom oneU]
    let sec₀ := (F_fam.D.η τ).pullbackSectionsLE (𝟙_ F_fam.U.toScheme.Modules) W_U ⊤ hle oneU
    have happ := congrArg (fun f : G.obj (𝟙_ (InvertibleSheaf F_fam.U.toScheme)) ⟶
        hodgeLinePow ℂ (F_fam.A.baseChange p_τ) F_fam.g 0 ↦ f.hom.app ⊤ sec₀) hunit'
    have hlhs := pullback_comp_eval_eq (F_fam.D.η τ) F_fam.p_U (𝟙_ (InvertibleSheaf F_fam.S))
      (globalHodgeLinePowPullbackIso F_fam.S F_fam.A F_fam.g 0 ℂ p_τ)
      (Functor.Monoidal.εIso (InvertibleSheaf.pullback F_fam.p_U)).hom ⊤ sec₀
    have hε_eq : ((Functor.Monoidal.εIso G).inv.hom.app ⊤) sec₀ = (1 : Γ(Spec (.of ℂ), ⊤)) := by
      have hε : (Functor.Monoidal.εIso G).inv.hom =
          (Scheme.Modules.pullbackObjUnitIso (F_fam.D.η τ)).hom := by
        dsimp only [G]; simp only [Functor.Monoidal.εIso_inv, InvertibleSheaf.pullback_η_hom]
        change eqToHom (rfl : (Scheme.Modules.pullback (F_fam.D.η τ)).obj (𝟙_ _) = _) ≫ _ = _
        rw [eqToHom_refl, Category.id_comp]
      have hunit_sec := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε
        (F_fam.D.η τ) W_U (1 : Γ(F_fam.U.toScheme, W_U))
      simp only [Scheme.Modules.sectionsFunctor_ε] at hunit_sec
      have hn := (Scheme.Modules.pullbackObjUnitIso (F_fam.D.η τ)).hom.naturality_apply
        (homOfLE hle) ((F_fam.D.η τ).pullbackSections (𝟙_ _) W_U oneU)
      rw [hε]; dsimp only [sec₀]; rw [Scheme.Hom.pullbackSectionsLE_apply]
      change (Scheme.Modules.pullbackObjUnitIso (F_fam.D.η τ)).hom.app ⊤
          (((Scheme.Modules.pullback (F_fam.D.η τ)).obj (𝟙_ _)).presheaf.map (homOfLE hle).op
            ((F_fam.D.η τ).pullbackSections (𝟙_ _) W_U oneU)) = (1 : Γ(Spec (.of ℂ), ⊤))
      rw [hn]; erw [hunit_sec]
      change (Spec (.of ℂ)).presheaf.map (homOfLE hle).op (((F_fam.D.η τ).app W_U).hom 1) = _; rw [map_one, map_one]
    change hodgeLinePowComplexEval (F_fam.u τ) (F_fam.h0 τ) F_fam.g F_fam.hg 0
      (((eqToIso (InvertibleSheaf.pullback_obj_obj p_τ (𝟙_ (InvertibleSheaf F_fam.S))).symm ≪≫
        (SheafOfModules.isInvertible _).ι.mapIso (globalHodgeLinePowPullbackIso F_fam.S F_fam.A F_fam.g 0 ℂ p_τ)).hom.app ⊤)
        (((Scheme.Modules.pullbackComp (F_fam.D.η τ) F_fam.p_U).hom.app (𝟙_ (InvertibleSheaf F_fam.S)).obj).app ⊤
          (((Scheme.Modules.pullback (F_fam.D.η τ)).map
            (Functor.Monoidal.εIso (InvertibleSheaf.pullback F_fam.p_U)).hom.hom).app ⊤ sec₀))) = 1
    erw [hlhs, happ, hε_eq]; exact hodgeLinePowComplexEval_zero_one F_fam.g F_fam.hg (F_fam.u τ) (F_fam.h0 τ)
  | succ r ih =>
    let L_U := (InvertibleSheaf.pullback F_fam.p_U).obj (globalHodgeLinePow F_fam.S F_fam.A F_fam.g m)
    have hpow := (Nat.mul_succ m r).trans (Nat.add_comm (m * r) m)
    have hmul_eq : (pullbackGlobalHodgeMulIso F_fam m (r + 1)).inv =
        (𝟙 L_U ⊗ₘ (pullbackGlobalHodgeMulIso F_fam m r).inv) ≫ (pullbackGlobalHodgeAddIso F_fam m (m * r)).inv ≫
          (InvertibleSheaf.pullback F_fam.p_U).map
            (eqToIso (congrArg (fun n ↦ globalHodgeLinePow F_fam.S F_fam.A F_fam.g n) hpow)).inv := by
      have hhom : (InvertibleSheaf.pullback F_fam.p_U).map
            (eqToIso (congrArg (fun n ↦ globalHodgeLinePow F_fam.S F_fam.A F_fam.g n) hpow)).hom ≫
          (pullbackGlobalHodgeAddIso F_fam m (m * r)).hom ≫ (𝟙 L_U ⊗ₘ (pullbackGlobalHodgeMulIso F_fam m r).hom) =
          (pullbackGlobalHodgeMulIso F_fam m (r + 1)).hom := by
        have hnatδ : (InvertibleSheaf.pullback F_fam.p_U).map (𝟙 _ ⊗ₘ (tensorPowMulIso L_S m r).hom) ≫
            Functor.OplaxMonoidal.δ (InvertibleSheaf.pullback F_fam.p_U) _ _ =
            Functor.OplaxMonoidal.δ (InvertibleSheaf.pullback F_fam.p_U)
              (TauCeti.tensorPow L_S m) (TauCeti.tensorPow L_S (m * r)) ≫
              (𝟙 _ ⊗ₘ (InvertibleSheaf.pullback F_fam.p_U).map (tensorPowMulIso L_S m r).hom) := by
          have h := (Functor.OplaxMonoidal.δ_natural (InvertibleSheaf.pullback F_fam.p_U)
            (𝟙 (TauCeti.tensorPow L_S m)) (tensorPowMulIso L_S m r).hom).symm
          rwa [CategoryTheory.Functor.map_id] at h
        change (InvertibleSheaf.pullback F_fam.p_U).map (eqToIso (congrArg (TauCeti.tensorPow L_S) hpow)).hom ≫
            ((InvertibleSheaf.pullback F_fam.p_U).map (tensorPowAddIso L_S m (m * r)).hom ≫
              Functor.OplaxMonoidal.δ (InvertibleSheaf.pullback F_fam.p_U) _ _) ≫
            (𝟙 _ ⊗ₘ ((InvertibleSheaf.pullback F_fam.p_U).map (tensorPowMulIso L_S m r).hom ≫
                (monoidalTensorPowIso (InvertibleSheaf.pullback F_fam.p_U) _ r).hom)) =
          (InvertibleSheaf.pullback F_fam.p_U).map ((eqToIso (congrArg (TauCeti.tensorPow L_S) hpow)).hom ≫
                (tensorPowAddIso L_S m (m * r)).hom ≫ (𝟙 _ ⊗ₘ (tensorPowMulIso L_S m r).hom)) ≫
            Functor.OplaxMonoidal.δ (InvertibleSheaf.pullback F_fam.p_U) _ _ ≫
            (𝟙 _ ⊗ₘ (monoidalTensorPowIso (InvertibleSheaf.pullback F_fam.p_U) _ r).hom)
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc,
          ← Category.id_comp (𝟙 _), ← tensorHom_comp_tensorHom, ← reassoc_of% hnatδ, Category.assoc, Category.id_comp]
      rw [← cancel_epi (pullbackGlobalHodgeMulIso F_fam m (r + 1)).hom, Iso.hom_inv_id, ← hhom, Category.assoc,
        Category.assoc, ← Category.assoc (𝟙 L_U ⊗ₘ _), tensorHom_comp_tensorHom, Category.id_comp, Iso.hom_inv_id,
        id_tensorHom, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    have hsec : sectionTensorPow L_U (r + 1) t =
        mulSections L_U.obj (TauCeti.tensorPow L_U r).obj W_U t (sectionTensorPow L_U r t) := by
      erw [sectionTensorPow_succ]; exact Scheme.Modules.tmulRight_apply L_U.obj _ t
    have heq_pb : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (ξ : Γ((Scheme.Modules.pullback F_fam.p_U).obj
          (globalHodgeLinePow F_fam.S F_fam.A F_fam.g n₂).obj, W_U)),
        hodgePullbackFiberEval F_fam n₁ hW_U (((InvertibleSheaf.pullback F_fam.p_U).map
            (eqToIso (congrArg (fun n ↦ globalHodgeLinePow F_fam.S F_fam.A F_fam.g n) h)).inv).hom.app W_U ξ) =
          hodgePullbackFiberEval F_fam n₂ hW_U ξ := by
      intro n₁ n₂ h ξ; subst h; rw [eqToIso_refl, Iso.refl_inv, CategoryTheory.Functor.map_id]
      erw [Scheme.Modules.Hom.id_app]; rfl
    rw [congrArg (fun f : L_U ⊗ TauCeti.tensorPow L_U r ⟶ (InvertibleSheaf.pullback F_fam.p_U).obj
        (globalHodgeLinePow F_fam.S F_fam.A F_fam.g (m * (r + 1))) ↦
        f.hom.app W_U (sectionTensorPow L_U (r + 1) t)) hmul_eq]
    change hodgePullbackFiberEval F_fam (m * (r + 1)) hW_U (((InvertibleSheaf.pullback F_fam.p_U).map
        (eqToIso (congrArg (fun n ↦ globalHodgeLinePow F_fam.S F_fam.A F_fam.g n) hpow)).inv).hom.app W_U
        ((pullbackGlobalHodgeAddIso F_fam m (m * r)).inv.hom.app W_U
          (((𝟙 L_U.obj ⊗ₘ (pullbackGlobalHodgeMulIso F_fam m r).inv.hom).app W_U)
            (sectionTensorPow L_U (r + 1) t)))) = _
    erw [heq_pb hpow, hsec]
    have hnat_sec : ((𝟙 L_U.obj ⊗ₘ (pullbackGlobalHodgeMulIso F_fam m r).inv.hom).app W_U)
        (mulSections L_U.obj (TauCeti.tensorPow L_U r).obj W_U t (sectionTensorPow L_U r t)) =
        mulSections L_U.obj _ W_U t ((pullbackGlobalHodgeMulIso F_fam m r).inv.hom.app W_U (sectionTensorPow L_U r t)) := by
      erw [mulSections_natural, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    erw [hnat_sec, hodgePullbackFiberEval_tensorPowAddIso_mulSections, ih, pow_succ']

end FiberMul

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
