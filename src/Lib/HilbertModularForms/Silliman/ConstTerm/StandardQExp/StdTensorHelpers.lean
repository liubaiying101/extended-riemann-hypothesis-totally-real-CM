module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.ThetaNullTriv
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.FiberTrivPow
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherLocalCoordHelpers
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SpecCHodgeMul
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.CanPowSections
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.LineBundle.TwistedSections

/-!
# Abstract Tensor-Power and Fiber-Evaluation Helpers (`StdTensorHelpers`)

Pure abstract lemmas on `InvertibleSheaf X` and `evalViaTriv₁` (zero concrete moduli schemes):
1. `smul_sectionTensorPow_injective`: uniqueness of the coefficient `a` in `a • σ^{⊗ k}` on
   `W ≤ L.obj.nonvanishingLocus σ`.
2. `tensorPowUnitIso_hom_app_sectionTensorPow`: sends `r^{⊗ k}` to `r ^ k` in `Γ(X, U)`.
3. `exists_global_pow_coord_of_triv`: given `e : L^{⊗ N} ≅ 𝟙` with `e(σ^{⊗ N}) = g` and
   `s|_W = f • σ|_W^{⊗ k}`, produces `a ∈ Γ(X, ⊤)` with `a|_W = f ^ N * g|_W ^ k`.
4. `evalViaTriv₁_congr`, `evalViaTriv₁_of_pullback_smul`, and `fromUnitSpecℂ_hodgeTriv_eq_eval1`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.PointFn
open scoped TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp

section AbstractTensorPow

lemma smul_sectionTensorPow_injective {X : Scheme.{0}} (L : InvertibleSheaf X) {W : X.Opens}
    (σ : Γ(L.obj, W)) (hW : W ≤ L.obj.nonvanishingLocus σ) (k : ℕ)
    {a₁ a₂ : Γ(X, W)}
    (h : a₁ • sectionTensorPow L k σ = a₂ • sectionTensorPow L k σ) : a₁ = a₂ := by
  have hbij := Scheme.Modules.bijective_tmulRight_tensorPowSection_of_le_nonvanishingLocus
    (𝟙_ X.Modules) σ hW k
  apply hbij.1
  apply (ConcreteCategory.bijective_of_isIso
    ((λ_ (TauCeti.tensorPow L.obj k)).hom.app W)).1
  have h1 := congrArg ((eqToIso (InvertibleSheaf.tensorPow_obj L k)).hom.app W) h
  rw [((eqToIso (InvertibleSheaf.tensorPow_obj L k)).hom).app_smul,
    ((eqToIso (InvertibleSheaf.tensorPow_obj L k)).hom).app_smul,
    sectionTensorPow_eq_tensorPowSection] at h1
  have hL : (eqToIso (InvertibleSheaf.tensorPow_obj L k)).hom.app W
      ((eqToIso (InvertibleSheaf.tensorPow_obj L k)).inv.app W
        (Scheme.Modules.tensorPowSection σ k)) = Scheme.Modules.tensorPowSection σ k := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  rw [hL] at h1
  erw [Scheme.Modules.leftUnitor_hom_app_tmulRight, Scheme.Modules.leftUnitor_hom_app_tmulRight]
  exact h1

lemma tensorPowUnitIso_hom_app_sectionTensorPow {X : Scheme.{0}} (k : ℕ) {U : X.Opens}
    (r : Γ(X, U)) :
    (show Γ(X, U) from
      ((TauCeti.tensorPowUnitIso (C := InvertibleSheaf X) k).hom.hom.app U)
        (sectionTensorPow (𝟙_ (InvertibleSheaf X)) k (show Γ((𝟙_ (InvertibleSheaf X)).obj, U) from r))) =
      r ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, TauCeti.tensorPowUnitIso_zero, sectionTensorPow_zero]; rfl
  | succ k ih =>
    rw [TauCeti.tensorPowUnitIso_succ_hom, ObjectProperty.FullSubcategory.comp_hom,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, sectionTensorPow_succ]
    change ((TauCeti.tensorPowUnitIso (C := InvertibleSheaf X) k).hom.hom.app U)
        (((λ_ (TauCeti.tensorPow (𝟙_ (InvertibleSheaf X)) k).obj).hom.app U)
          (Scheme.Modules.tmulRight (𝟙_ X.Modules)
            (sectionTensorPow (𝟙_ (InvertibleSheaf X)) k r) r)) = r ^ (k + 1)
    erw [Scheme.Modules.leftUnitor_hom_app_tmulRight,
      (TauCeti.tensorPowUnitIso (C := InvertibleSheaf X) k).hom.hom.app_smul]
    exact (congrArg (r * ·) ih).trans (pow_succ' r k).symm

private lemma eqToIso_tensorPow_sectionTensorPow {X : Scheme.{0}} (L : InvertibleSheaf X)
    {n m : ℕ} (h : n = m) {U : X.Opens} (σ : Γ(L.obj, U)) :
    (eqToIso (congrArg (TauCeti.tensorPow L) h)).hom.hom.app U (sectionTensorPow L n σ) =
      sectionTensorPow L m σ := by
  subst h; rfl

private lemma tensorPowAddIso_hom_app_sectionTensorPow {X : Scheme.{0}} (L : InvertibleSheaf X)
    {U : X.Opens} (σ : Γ(L.obj, U)) :
    ∀ a b : ℕ,
      (Rationality.HodgeFrame.tensorPowAddIso L a b).hom.hom.app U (sectionTensorPow L (a + b) σ) =
        Scheme.Modules.tmulRight (TauCeti.tensorPow L a).obj
          (sectionTensorPow L b σ) (sectionTensorPow L a σ)
  | 0, b => by
    dsimp only [Rationality.HodgeFrame.tensorPowAddIso, Iso.trans_hom, Iso.symm_hom,
      ObjectProperty.FullSubcategory.comp_hom]
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      eqToIso_tensorPow_sectionTensorPow L (Nat.zero_add b) σ]
    apply (ConcreteCategory.bijective_of_isIso ((λ_ (TauCeti.tensorPow L b)).hom.hom.app U)).1
    have hL : (λ_ (TauCeti.tensorPow L b)).hom.hom.app U
        ((λ_ (TauCeti.tensorPow L b)).inv.hom.app U (sectionTensorPow L b σ)) =
        sectionTensorPow L b σ := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
        ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id]; rfl
    rw [hL, sectionTensorPow_zero]
    change sectionTensorPow L b σ =
      ((λ_ (TauCeti.tensorPow L b).obj).hom.app U)
        (Scheme.Modules.tmulRight (𝟙_ X.Modules) (sectionTensorPow L b σ) (1 : Γ(X, U)))
    erw [Scheme.Modules.leftUnitor_hom_app_tmulRight, one_smul]
  | a + 1, b => by
    dsimp only [Rationality.HodgeFrame.tensorPowAddIso, Iso.trans_hom, Iso.symm_hom,
      ObjectProperty.FullSubcategory.comp_hom]
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      eqToIso_tensorPow_sectionTensorPow L (Nat.succ_add a b) σ, sectionTensorPow_succ, sectionTensorPow_succ]
    have hmid : (Iso.refl L ⊗ᵢ Rationality.HodgeFrame.tensorPowAddIso L a b).hom.hom.app U
          (Scheme.Modules.tmulRight L.obj (sectionTensorPow L (a + b) σ) σ) =
        Scheme.Modules.tmulRight L.obj
          (Scheme.Modules.tmulRight (TauCeti.tensorPow L a).obj
            (sectionTensorPow L b σ) (sectionTensorPow L a σ)) σ := by
      rw [tensorIso_hom, Iso.refl_hom, id_tensorHom]
      exact (Scheme.Modules.whiskerLeft_app_tmulRight L.obj _ _ σ).trans
        (congrArg (fun z ↦ Scheme.Modules.tmulRight L.obj z σ)
          (tensorPowAddIso_hom_app_sectionTensorPow L σ a b))
    rw [hmid]
    apply (ConcreteCategory.bijective_of_isIso
      ((α_ L (TauCeti.tensorPow L a) (TauCeti.tensorPow L b)).hom.hom.app U)).1
    have hL (z) : (α_ L (TauCeti.tensorPow L a) (TauCeti.tensorPow L b)).hom.hom.app U
        ((α_ L (TauCeti.tensorPow L a) (TauCeti.tensorPow L b)).inv.hom.app U z) = z := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
        ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id]; rfl
    rw [hL]
    have hassoc := congrArg (fun φ : _ ↦ φ.hom ((σ ⊗ₜ[Γ(X, U)] sectionTensorPow L a σ) ⊗ₜ[Γ(X, U)] sectionTensorPow L b σ))
      (Functor.LaxMonoidal.associativity (Scheme.Modules.sectionsFunctor U) L.obj (TauCeti.tensorPow L a).obj (TauCeti.tensorPow L b).obj)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hassoc
    erw [Scheme.Modules.tmulRight_apply L.obj, Scheme.Modules.tmulRight_apply (TauCeti.tensorPow L a).obj,
      Scheme.Modules.tmulRight_apply (TauCeti.tensorPow L (a + 1)).obj, Scheme.Modules.tmulRight_apply L.obj]
    exact hassoc.symm

private lemma tensorPowMulIso_hom_app_sectionTensorPow {X : Scheme.{0}} (L : InvertibleSheaf X)
    {U : X.Opens} (σ : Γ(L.obj, U)) (m : ℕ) :
    ∀ r : ℕ,
      (Rationality.HodgeFrame.tensorPowMulIso L m r).hom.hom.app U (sectionTensorPow L (m * r) σ) =
        sectionTensorPow (TauCeti.tensorPow L m) r (sectionTensorPow L m σ)
  | 0 => by
    dsimp only [Rationality.HodgeFrame.tensorPowMulIso, Iso.refl_hom, Nat.mul_zero]
    rw [sectionTensorPow_zero, sectionTensorPow_zero]; rfl
  | r + 1 => by
    dsimp only [Rationality.HodgeFrame.tensorPowMulIso, Iso.trans_hom,
      ObjectProperty.FullSubcategory.comp_hom]
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      eqToIso_tensorPow_sectionTensorPow L ((Nat.mul_succ m r).trans (Nat.add_comm _ _)) σ,
      tensorPowAddIso_hom_app_sectionTensorPow, sectionTensorPow_succ]
    rw [tensorIso_hom, Iso.refl_hom, id_tensorHom]
    exact (Scheme.Modules.whiskerLeft_app_tmulRight (TauCeti.tensorPow L m).obj _ _ _).trans
      (congrArg (fun z ↦ Scheme.Modules.tmulRight (TauCeti.tensorPow L m).obj z _)
        (tensorPowMulIso_hom_app_sectionTensorPow L σ m r))

/-- Given `e : L^{⊗ N} ≅ 𝟙` sending `σ^{⊗ N}` to `g ∈ Γ(X, ⊤)`, and a section `s ∈ Γ(L^{⊗ k}, ⊤)`
satisfying `s|_W = f • σ|_W^{⊗ k}`, constructs `a ∈ Γ(X, ⊤)` with `a|_W = f ^ N * g|_W ^ k`. -/
lemma exists_global_pow_coord_of_triv {X : Scheme.{0}} (L : InvertibleSheaf X) (N k : ℕ)
    (e : TauCeti.tensorPow L.obj N ≅ (𝟙_ X.Modules : X.Modules))
    (σ : Γ(L.obj, ⊤)) (g : Γ(X, ⊤))
    (hg : e.hom.app ⊤ (Scheme.Modules.tensorPowSection σ N) = g)
    (s : Γ((TauCeti.tensorPow L k).obj, ⊤))
    (W : X.Opens) (f : Γ(X, W))
    (hf : (TauCeti.tensorPow L k).obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s =
      f • sectionTensorPow L k (L.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op σ)) :
    ∃ a : Γ(X, ⊤), X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op a =
      f ^ N * (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op g) ^ k := by
  let e_inv : TauCeti.tensorPow L N ≅ 𝟙_ (InvertibleSheaf X) :=
    ObjectProperty.isoMk _ (eqToIso (InvertibleSheaf.tensorPow_obj L N) ≪≫ e)
  have he_σ : (show Γ(X, ⊤) from e_inv.hom.hom.app ⊤ (sectionTensorPow L N σ)) = g := by
    change e.hom.app ⊤ ((eqToIso (InvertibleSheaf.tensorPow_obj L N)).hom.app ⊤
      (sectionTensorPow L N σ)) = g
    rw [sectionTensorPow_eq_tensorPowSection]
    have hL : (eqToIso (InvertibleSheaf.tensorPow_obj L N)).hom.app ⊤
        ((eqToIso (InvertibleSheaf.tensorPow_obj L N)).inv.app ⊤
          (Scheme.Modules.tensorPowSection σ N)) = Scheme.Modules.tensorPowSection σ N := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    rw [hL]; exact hg
  let e_k : TauCeti.tensorPow (TauCeti.tensorPow L k) N ≅ 𝟙_ (InvertibleSheaf X) :=
    (Rationality.HodgeFrame.tensorPowMulIso L k N).symm ≪≫
      eqToIso (congrArg (TauCeti.tensorPow L) (Nat.mul_comm k N)) ≪≫
      Rationality.HodgeFrame.tensorPowMulIso L N k ≪≫ TauCeti.tensorPowMapIso e_inv k ≪≫ TauCeti.tensorPowUnitIso k
  have he_k_σ : (show Γ(X, ⊤) from
      e_k.hom.hom.app ⊤ (sectionTensorPow (TauCeti.tensorPow L k) N (sectionTensorPow L k σ))) =
      g ^ k := by
    dsimp only [e_k, Iso.trans_hom, Iso.symm_hom, ObjectProperty.FullSubcategory.comp_hom]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    have hinv : (Rationality.HodgeFrame.tensorPowMulIso L k N).inv.hom.app ⊤
        (sectionTensorPow (TauCeti.tensorPow L k) N (sectionTensorPow L k σ)) =
        sectionTensorPow L (k * N) σ := by
      rw [← tensorPowMulIso_hom_app_sectionTensorPow L σ k N,
        ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
        ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id]; rfl
    dsimp only at he_σ
    rw [hinv, eqToIso_tensorPow_sectionTensorPow L (Nat.mul_comm k N) σ,
      tensorPowMulIso_hom_app_sectionTensorPow, tensorPowMapIso_hom_app_sectionTensorPow, he_σ]
    exact tensorPowUnitIso_hom_app_sectionTensorPow k g
  refine ⟨e_k.hom.hom.app ⊤ (sectionTensorPow (TauCeti.tensorPow L k) N s), ?_⟩
  let i : W ⟶ ⊤ := homOfLE le_top
  have hnat (z) : (𝟙_ (InvertibleSheaf X)).obj.presheaf.map i.op (e_k.hom.hom.app ⊤ z) =
      e_k.hom.hom.app W ((TauCeti.tensorPow (TauCeti.tensorPow L k) N).obj.presheaf.map i.op z) :=
    (ConcreteCategory.congr_hom (e_k.hom.hom.val.naturality i.op) z).symm
  change (𝟙_ (InvertibleSheaf X)).obj.presheaf.map i.op
      (e_k.hom.hom.app ⊤ (sectionTensorPow (TauCeti.tensorPow L k) N s)) =
    f ^ N * (X.presheaf.map i.op g) ^ k
  rw [hnat, map_sectionTensorPow, hf, sectionTensorPow_smul_ring, e_k.hom.hom.app_smul,
    ← map_sectionTensorPow L k i σ, ← map_sectionTensorPow (TauCeti.tensorPow L k) N i, ← hnat]
  change f ^ N * X.presheaf.map i.op
      (e_k.hom.hom.app ⊤ (sectionTensorPow (TauCeti.tensorPow L k) N (sectionTensorPow L k σ))) =
    f ^ N * (X.presheaf.map i.op g) ^ k
  dsimp only at he_k_σ; rw [he_k_σ, map_pow]

end AbstractTensorPow

section AbstractEvalViaTriv

lemma evalViaTriv₁_congr {U' : Scheme.{0}} {ω : InvertibleSheaf U'}
    {η₁ η₂ : Spec (.of ℂ) ⟶ U'} (hη : η₁ = η₂)
    (triv₁ : (InvertibleSheaf.pullback η₁).obj ω ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (triv₂ : (InvertibleSheaf.pullback η₂).obj ω ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (htriv : triv₁.hom = eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) hη) ≫ triv₂.hom)
    (k : ℕ) (s : Γ((TauCeti.tensorPow ω k).obj, ⊤)) :
    evalViaTriv₁ η₁ triv₁ k s = evalViaTriv₁ η₂ triv₂ k s := by
  subst hη
  have h : triv₁ = triv₂ := Iso.ext (by simpa using htriv)
  subst h; rfl

/-- Evaluates `evalViaTriv₁ (η ≫ p_ω) triv_ω k s` directly as `ofSection f η * (eval₁ σ) ^ k`
whenever `e^{⊗ k}(p_ω^* s)` restricts to `f • (p_L^* σ)^{⊗ k}` on an open `W_nv` containing `η`. -/
lemma evalViaTriv₁_of_pullback_smul {U' W S : Scheme.{0}}
    (ω : InvertibleSheaf U') (L : InvertibleSheaf S)
    (p_ω : W ⟶ U') (p_L : W ⟶ S)
    (e : (InvertibleSheaf.pullback p_ω).obj ω ≅ (InvertibleSheaf.pullback p_L).obj L)
    (η : Spec (.of ℂ) ⟶ W)
    (triv_L : (InvertibleSheaf.pullback (η ≫ p_L)).obj L ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (k : ℕ) (s : Γ((TauCeti.tensorPow ω k).obj, ⊤))
    (V : S.Opens) (hV : ⊤ ≤ p_L ⁻¹ᵁ V) (σ : Γ(L.obj, V))
    (W_nv : W.Opens) (hη_nv : ⊤ ≤ η ⁻¹ᵁ W_nv) (f : Γ(W, W_nv))
    (hfs : (TauCeti.tensorPow ((InvertibleSheaf.pullback p_L).obj L) k).obj.presheaf.map
          (homOfLE (le_top : W_nv ≤ ⊤)).op
          ((TauCeti.tensorPowMapIso e k).hom.hom.app ⊤
            ((monoidalTensorPowIso (InvertibleSheaf.pullback p_ω) ω k).hom.hom.app ⊤
              (p_ω.pullbackSections (TauCeti.tensorPow ω k).obj ⊤ s))) =
        f • sectionTensorPow ((InvertibleSheaf.pullback p_L).obj L) k
          (((InvertibleSheaf.pullback p_L).obj L).obj.presheaf.map (homOfLE (le_top : W_nv ≤ ⊤)).op
            (p_L.pullbackSectionsLE L.obj V ⊤ hV σ))) :
    let triv_ω := (InvertibleSheaf.pullbackComp η p_ω).symm.app ω ≪≫ (InvertibleSheaf.pullback η).mapIso e ≪≫
      (InvertibleSheaf.pullbackComp η p_L).app L ≪≫ triv_L
    let hVη : ⊤ ≤ (η ≫ p_L) ⁻¹ᵁ V := by
      rw [Scheme.Hom.comp_preimage]; exact (η.preimage_top).ge.trans (η.preimage_mono hV)
    evalViaTriv₁ (η ≫ p_ω) triv_ω k s =
      PointFn.ofSection f (.of ℂ) η *
        (fromUnitSpecℂ (triv_L.hom.hom.app ⊤ ((η ≫ p_L).pullbackSectionsLE L.obj V ⊤ hVη σ))) ^ k := by
  intro triv_ω hVη
  let L_W := (InvertibleSheaf.pullback p_L).obj L
  let ω_W := (InvertibleSheaf.pullback p_ω).obj ω
  let σ_W : Γ(L_W.obj, ⊤) := p_L.pullbackSectionsLE L.obj V ⊤ hV σ
  let s_W : Γ((TauCeti.tensorPow L_W k).obj, ⊤) :=
    (TauCeti.tensorPowMapIso e k).hom.hom.app ⊤
      ((monoidalTensorPowIso (InvertibleSheaf.pullback p_ω) ω k).hom.hom.app ⊤
        (p_ω.pullbackSections (TauCeti.tensorPow ω k).obj ⊤ s))
  let ψ_L : (InvertibleSheaf.pullback η).obj L_W ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
    (InvertibleSheaf.pullbackComp η p_L).app L ≪≫ triv_L
  let φ_k : (InvertibleSheaf.pullback η).obj (TauCeti.tensorPow L_W k) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
    (monoidalTensorPowIso (InvertibleSheaf.pullback η) L_W k).hom ≫ (TauCeti.tensorPowMapIso ψ_L k).hom ≫ (TauCeti.tensorPowUnitIso k).hom
  -- Step 1: rewrite the morphism inside `evalViaTriv₁` through `s_W` and `φ_k`.
  have hmor : (monoidalTensorPowIso (InvertibleSheaf.pullback (η ≫ p_ω)) ω k ≪≫
        TauCeti.tensorPowMapIso triv_ω k ≪≫ TauCeti.tensorPowUnitIso k).hom =
      (InvertibleSheaf.pullbackComp η p_ω).inv.app (TauCeti.tensorPow ω k) ≫
        (InvertibleSheaf.pullback η).map
          ((monoidalTensorPowIso (InvertibleSheaf.pullback p_ω) ω k).hom ≫
            (TauCeti.tensorPowMapIso e k).hom) ≫ φ_k := by
    have h1 := (monoidalTensorPowIso_natIso_inv (InvertibleSheaf.pullbackComp η p_ω) ω k).symm
    have h2 := monoidalTensorPowIso_comp (InvertibleSheaf.pullback p_ω) (InvertibleSheaf.pullback η) ω k
    have h3 := monoidalTensorPowIso_natural (InvertibleSheaf.pullback η) e k
    dsimp only [triv_ω, ψ_L, φ_k, Iso.trans_hom, Iso.symm_hom]
    simp only [TauCeti.tensorPowMapIso_hom, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
      Functor.mapIso_hom, TauCeti.tensorPowMap_comp, Functor.map_comp, Category.assoc] at h1 h2 h3 ⊢
    rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3]
  have hpull_s : ((InvertibleSheaf.pullback η).map
        ((monoidalTensorPowIso (InvertibleSheaf.pullback p_ω) ω k).hom ≫
          (TauCeti.tensorPowMapIso e k).hom)).hom.app ⊤
        (((InvertibleSheaf.pullbackComp η p_ω).inv.app (TauCeti.tensorPow ω k)).hom.app ⊤
          ((η ≫ p_ω).pullbackSections (TauCeti.tensorPow ω k).obj ⊤ s)) =
      η.pullbackSectionsLE (TauCeti.tensorPow L_W k).obj ⊤ ⊤ (η.preimage_top).ge s_W := by
    let M := (TauCeti.tensorPow ω k).obj
    have htop1 : (η ≫ p_ω).pullbackSections M ⊤ s =
        (η ≫ p_ω).pullbackSectionsLE M ⊤ ⊤ (η ≫ p_ω).preimage_top.ge s := by
      have h := (η ≫ p_ω).pullbackSectionsLE_apply M ⊤ ⊤ (η ≫ p_ω).preimage_top.ge s
      rw [h]; change _ = ((Scheme.Modules.pullback (η ≫ p_ω)).obj M).presheaf.map (𝟙 _) _
      rw [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
    have htop2 : p_ω.pullbackSectionsLE M ⊤ ⊤ p_ω.preimage_top.ge s = p_ω.pullbackSections M ⊤ s := by
      have h := p_ω.pullbackSectionsLE_apply M ⊤ ⊤ p_ω.preimage_top.ge s
      rw [h]; change ((Scheme.Modules.pullback p_ω).obj M).presheaf.map (𝟙 _) _ = _
      rw [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
    have hcomp := Scheme.Hom.pullbackSectionsLE_comp p_ω M ⊤ η ⊤ p_ω.preimage_top.ge (η.preimage_top).ge s
    have hnat := Scheme.Hom.pullbackSectionsLE_naturality η
      ((InvertibleSheaf.pullback p_ω).obj (TauCeti.tensorPow ω k)).obj ⊤ ⊤ (η.preimage_top).ge
      ((monoidalTensorPowIso (InvertibleSheaf.pullback p_ω) ω k).hom ≫
        (TauCeti.tensorPowMapIso e k).hom).hom (p_ω.pullbackSections M ⊤ s)
    simp only [InvertibleSheaf.pullbackComp_inv_app_hom, InvertibleSheaf.pullback_map,
      Scheme.Modules.Hom.comp_app]
    erw [htop1, hcomp, htop2, hnat]; rfl
  have hev_step : evalViaTriv₁ (η ≫ p_ω) triv_ω k s =
      fromUnitSpecℂ (φ_k.hom.app ⊤
        (η.pullbackSectionsLE (TauCeti.tensorPow L_W k).obj ⊤ ⊤ (η.preimage_top).ge s_W)) := by
    dsimp only [evalViaTriv₁]
    rw [hmor]
    exact congrArg (fun z ↦ fromUnitSpecℂ (φ_k.hom.app ⊤ z)) hpull_s
  -- Step 2: restrict `s_W` to `W_nv`, substitute `hfs`, and pull out `ofSection f η`.
  rw [hev_step, ← Scheme.Hom.pullbackSectionsLE_map η (TauCeti.tensorPow L_W k).obj ⊤ ⊤
    (η.preimage_top).ge (homOfLE (le_top : W_nv ≤ ⊤)) hη_nv s_W, hfs,
    ← map_sectionTensorPow L_W k (homOfLE le_top) σ_W]
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback η).obj (TauCeti.tensorPow L_W k)).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  let _ : Module ℂ Γ((𝟙_ (InvertibleSheaf (Spec (.of ℂ)))).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  rw [pullbackSectionsLE_smul_ofSection (TauCeti.tensorPow L_W k).obj η hη_nv f _,
    Scheme.Hom.pullbackSectionsLE_map η (TauCeti.tensorPow L_W k).obj ⊤ ⊤
      (η.preimage_top).ge (homOfLE le_top) hη_nv (sectionTensorPow L_W k σ_W)]
  erw [hom_app_smul_specC φ_k.hom (PointFn.ofSection f (.of ℂ) η) _]
  -- Step 3: evaluate `φ_k` on `η^* (sectionTensorPow L_W k σ_W)`.
  have hσ_eq : ψ_L.hom.hom.app ⊤ (η.pullbackSectionsLE L_W.obj ⊤ ⊤ (η.preimage_top).ge σ_W) =
      triv_L.hom.hom.app ⊤ ((η ≫ p_L).pullbackSectionsLE L.obj V ⊤ hVη σ) := by
    change triv_L.hom.hom.app ⊤ (((InvertibleSheaf.pullbackComp η p_L).hom.app L).hom.app ⊤ _) = _
    congr 1
    simp only [InvertibleSheaf.pullbackComp_hom_app_hom, Scheme.Modules.Hom.comp_app]
    exact Scheme.Hom.pullbackSectionsLE_comp_hom p_L L.obj V η ⊤ hV (η.preimage_top).ge σ
  have hφ_σ : (show Γ(Spec (.of ℂ), ⊤) from
      φ_k.hom.app ⊤ (η.pullbackSectionsLE (TauCeti.tensorPow L_W k).obj ⊤ ⊤ (η.preimage_top).ge
        (sectionTensorPow L_W k σ_W))) =
      (show Γ(Spec (.of ℂ), ⊤) from
        triv_L.hom.hom.app ⊤ ((η ≫ p_L).pullbackSectionsLE L.obj V ⊤ hVη σ)) ^ k := by
    change (TauCeti.tensorPowUnitIso (C := InvertibleSheaf (Spec (.of ℂ))) k).hom.hom.app ⊤
        ((TauCeti.tensorPowMapIso ψ_L k).hom.hom.app ⊤
          ((monoidalTensorPowIso (InvertibleSheaf.pullback η) L_W k).hom.hom.app ⊤
            (η.pullbackSectionsLE (TauCeti.tensorPow L_W k).obj ⊤ ⊤ (η.preimage_top).ge
              (sectionTensorPow L_W k σ_W)))) = _
    erw [monoidalTensorPowIso_pullback_sectionTensorPow η L_W k (η.preimage_top).ge σ_W,
      tensorPowMapIso_hom_app_sectionTensorPow, hσ_eq]
    exact tensorPowUnitIso_hom_app_sectionTensorPow k _
  have hfrom_pow : ∀ (z : Γ(Spec (.of ℂ), ⊤)) (n : ℕ),
      fromUnitSpecℂ ((z ^ n : Γ(Spec (.of ℂ), ⊤)) : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤)) =
        (fromUnitSpecℂ (z : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤))) ^ n := by
    intro z n; induction n with
    | zero => rw [pow_zero, pow_zero]; exact fromUnitSpecℂ_one
    | succ n ih => rw [pow_succ, pow_succ, fromUnitSpecℂ_mul, ih]
  have hfrom_smul : ∀ (c : ℂ) (z : Γ((𝟙_ (InvertibleSheaf (Spec (.of ℂ)))).obj, ⊤)),
      fromUnitSpecℂ (c • z) = c * fromUnitSpecℂ z := fun c z ↦ fromUnitSpecℂ.map_smul c z
  rw [hfrom_smul]
  exact congrArg _ ((congrArg fromUnitSpecℂ hφ_σ).trans (hfrom_pow _ k))

lemma fromUnitSpecℂ_hodgeTriv_eq_eval1 {F : Type} [Field F] [NumberField F]
    (S : Scheme.{0}) (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (hg : Fintype.card (NumberField.InfinitePlace F) = g)
    (q : Spec (.of ℂ) ⟶ S) [New.AddObj (A.baseChange q).toOver]
    [SmoothOfRelativeDimension g (A.baseChange q).toOver.hom]
    (u : Uniformisation (A.baseChange q).toOver (RMComplexSpace F))
    (h0 : (A.baseChange q).zeroSection = (u.expMap 0).left)
    (x : Γ(((InvertibleSheaf.pullback q).obj (globalHodgeLine S A g)).obj, ⊤)) :
    fromUnitSpecℂ ((globalHodgeLinePullbackIso S A g ℂ q ≪≫
        (hodgeLineComplexIso u h0 g hg).symm).hom.hom.app ⊤ x) =
      hodgeLinePowComplexEval u h0 g hg 1
        (((ρ_ (hodgeLine ℂ (A.baseChange q) g)).inv.hom.app ⊤)
          ((globalHodgeLinePullbackModIso S A g ℂ q).hom.app ⊤ x)) := by
  let L := hodgeLine ℂ (A.baseChange q) g
  let ψ := (hodgeLineComplexIso u h0 g hg).symm
  have hcomp : (ρ_ L).inv ≫ (TauCeti.tensorPowMapIso ψ 1 ≪≫ TauCeti.tensorPowUnitIso 1).hom = ψ.hom := by
    simp only [Iso.trans_hom, TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_succ,
      TauCeti.tensorPowMap_zero, TauCeti.tensorPowUnitIso_succ_hom, TauCeti.tensorPowUnitIso_zero,
      Iso.refl_hom, Category.comp_id]
    rw [unitors_equal, tensorHom_id, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  change fromUnitSpecℂ (ψ.hom.hom.app ⊤ ((globalHodgeLinePullbackIso S A g ℂ q).hom.hom.app ⊤ x)) =
    fromUnitSpecℂ (((TauCeti.tensorPowMapIso ψ 1 ≪≫ TauCeti.tensorPowUnitIso 1).hom.hom.app ⊤)
      (((ρ_ L).inv.hom.app ⊤) ((globalHodgeLinePullbackModIso S A g ℂ q).hom.app ⊤ x)))
  congr 1
  conv_rhs =>
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      ← ObjectProperty.FullSubcategory.comp_hom, hcomp]
  rfl

end AbstractEvalViaTriv

end Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
