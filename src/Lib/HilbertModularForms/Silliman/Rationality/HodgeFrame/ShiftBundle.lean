module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeAnalytic
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.FiberMulEval
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NthRewrite

/-!
# Shifting Bundles from Ample Line Bundles (`ShiftBundle`)

1. `exists_shift_section_of_isAmple`: for any invertible sheaves `ℒ, L_w` on a nonempty integral
   scheme `Y` with `L_w` ample, there exists `r_shift > 0` (`k ≤ r_shift * w`) and a nonzero global
   section `s_h` of `ℒ⁻¹ ⊗ L_w^{⊗ r_shift}`.
2. `hodgeSectionFamily_tensorPow`: the `r`-th tensor power of a `HodgeSectionFamily F`, with
   `hodgePointEval` sending `sectionTensorPow` to `r`-th powers.
3. `exists_hodgeSectionFamily_dualTensorPow`: equips `ℒ⁻¹ ⊗ L_w^{⊗ r_shift}` with a
   `HodgeSectionFamily` structure whose `hodgePointEval` multiplies with `ℒ` to `H_wr`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.PointFn
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

section GlobalSmulTensor

lemma mulSections_globalSectionsSmul_left_id {X : Scheme.{0}} (M N : X.Modules) (r : Γ(X, ⊤)) :
    𝟙 M ⊗ₘ N.globalSectionsSmul r = (M ⊗ N).globalSectionsSmul r := by
  apply TauCeti.SheafOfModules.tensor_hom_ext
  ext U : 1
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  let _ : CommRing (X.ringCatSheaf.obj.obj U) := inferInstanceAs (CommRing (X.presheaf.obj U))
  let Ff := _root_.SheafOfModules.forget X.ringCatSheaf
  have hnat := congrArg (fun α : Ff.obj M ⊗ Ff.obj N ⟶ Ff.obj (M ⊗ N) ↦
      (α.app U).hom (m ⊗ₜ[X.ringCatSheaf.obj.obj U] n))
    (Functor.LaxMonoidal.μ_natural Ff (𝟙 M) (N.globalSectionsSmul r))
  simp only [PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.coe_comp] at hnat
  change (ModuleCat.Hom.hom ((Functor.LaxMonoidal.μ Ff M N).app U ≫
      (Ff.map (𝟙 M ⊗ₘ N.globalSectionsSmul r)).app U)) (m ⊗ₜ[X.ringCatSheaf.obj.obj U] n) = _
  rw [ModuleCat.hom_comp, LinearMap.coe_comp]; dsimp only [Function.comp] at hnat ⊢; rw [← hnat]
  change ((Functor.LaxMonoidal.μ Ff M N).app U).hom
      (m ⊗ₜ[Γ(X, U.unop)] (N.globalSectionsSmul r).app U.unop n) =
    (((M ⊗ N).globalSectionsSmul r).app U.unop)
      (((Functor.LaxMonoidal.μ Ff M N).app U).hom (m ⊗ₜ[Γ(X, U.unop)] n))
  rw [globalSectionsSmul_app, globalSectionsSmul_app]
  change ((Functor.LaxMonoidal.μ Ff M N).app U).hom
      (m ⊗ₜ[Γ(X, U.unop)] ((X.presheaf.map U.unop.leTop.op r) • n)) =
    (X.presheaf.map U.unop.leTop.op r) •
      ((Functor.LaxMonoidal.μ Ff M N).app U).hom (m ⊗ₜ[Γ(X, U.unop)] n)
  erw [TensorProduct.tmul_smul, LinearMap.map_smul]

end GlobalSmulTensor

section ShiftSection

/-- Given invertible sheaves `ℒ, L_w` on a nonempty integral scheme `Y` with `L_w` ample and
`0 < w`, there exist `r_shift > 0` (`k ≤ r_shift * w`) and a nonzero global section of
`ℒ⁻¹ ⊗ L_w^{⊗ r_shift}`. -/
theorem exists_shift_section_of_isAmple {Y : Scheme.{0}} [Nonempty Y]
    (ℒ L_w : InvertibleSheaf Y) (hL_w : (LineBundleClass.mk L_w).IsAmple)
    (k w : ℕ) (hw : 0 < w) :
    ∃ (r_shift : ℕ), 0 < r_shift ∧ k ≤ r_shift * w ∧
      ∃ s_h : Γ(((InvertibleSheaf.dual ℒ).tensorProduct (TauCeti.tensorPow L_w r_shift)).obj, ⊤),
        s_h ≠ 0 := by
  obtain ⟨n₀, hn₀⟩ := InvertibleSheaf.exists_isGloballyGenerated_tensorProduct_tensorPow
    L_w hL_w (InvertibleSheaf.dual ℒ)
  let r_shift : ℕ := max 1 (max n₀ k)
  have hr_pos : 0 < r_shift := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hr_n₀ : n₀ ≤ r_shift := (le_max_left n₀ k).trans (le_max_right 1 _)
  have hr_k : k ≤ r_shift * w :=
    (le_max_right n₀ k).trans ((le_max_right 1 _).trans (Nat.le_mul_of_pos_right r_shift hw))
  have hgg := hn₀ r_shift hr_n₀
  rw [InvertibleSheaf.isGloballyGenerated_iff] at hgg
  obtain ⟨s_h, hy⟩ := hgg (Classical.arbitrary Y)
  refine ⟨r_shift, hr_pos, hr_k, s_h, fun h0 ↦ ?_⟩
  rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hy
  exact hy

end ShiftSection

section HodgeShiftBundles

variable {F : Type} [Field F] [NumberField F]

abbrev pullbackGlobalHodgeObj (fam : HodgePullbackFamily F) (n : ℕ) :
    InvertibleSheaf fam.U.toScheme :=
  (InvertibleSheaf.pullback fam.p_U).obj (globalHodgeLinePow fam.S fam.A fam.g n)

def pullbackBundleIso {Y : Scheme.{0}} {U : Y.Opens} (L : InvertibleSheaf Y)
    {M : InvertibleSheaf U.toScheme}
    (e : (Scheme.Modules.pullback U.ι).obj L.obj ≅ M.obj) :
    (InvertibleSheaf.pullback U.ι).obj L ≅ M :=
  ObjectProperty.isoMk _ (eqToIso (InvertibleSheaf.pullback_obj_obj U.ι L) ≪≫ e)

def modIsoFromInvertibleIso {Y : Scheme.{0}} {U : Y.Opens} (L : InvertibleSheaf Y)
    {M : InvertibleSheaf U.toScheme} (e : (InvertibleSheaf.pullback U.ι).obj L ≅ M) :
    (Scheme.Modules.pullback U.ι).obj L.obj ≅ M.obj :=
  (eqToIso (InvertibleSheaf.pullback_obj_obj U.ι L)).symm ≪≫
    (SheafOfModules.isInvertible U.toScheme).ι.mapIso e

private lemma eqToHom_cancel_inv_app {C : Scheme.{0}} {M₁ M₂ : C.Modules} (h : M₁ = M₂) (W : C.Opens) (x : Γ(M₂, W)) :
    (eqToHom h).app W ((eqToIso h).inv.app W x) = x := by subst h; simp
private lemma eqToHom_symm_eq_inv {C : Scheme.{0}} {M₁ M₂ : C.Modules} (h : M₁ = M₂) (W : C.Opens) (x : Γ(M₂, W)) :
    (eqToHom h.symm).app W x = (eqToIso h).inv.app W x := by subst h; simp
private lemma eqToHom_symm_tensor_mulSections {C : Scheme.{0}} {A₁ A₂ B₁ B₂ : C.Modules}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (W : C.Opens) (a : Γ(A₂, W)) (b : Γ(B₂, W)) :
    (eqToHom hA.symm ⊗ₘ eqToHom hB.symm).app W (mulSections A₂ B₂ W a b) =
      mulSections A₁ B₁ W ((eqToIso hA).inv.app W a) ((eqToIso hB).inv.app W b) := by
  subst hA hB; simp
private lemma mod_app_comp_apply {C : Scheme.{0}} {M₁ M₂ M₃ : C.Modules} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃)
    (W : C.Opens) (x : Γ(M₁, W)) : (f ≫ g).app W x = g.app W (f.app W x) := rfl
private lemma inv_tensorHom_hom {C : Scheme.{0}} {M₁ M₂ N₁ N₂ : InvertibleSheaf C} (f : M₁ ⟶ N₁)
    (g : M₂ ⟶ N₂) : (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom := rfl
private lemma mulSections_heq {C : Scheme.{0}} {A₁ A₂ B₁ B₂ : C.Modules} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (W : C.Opens) {a₁ : Γ(A₁, W)} {a₂ : Γ(A₂, W)} {b₁ : Γ(B₁, W)} {b₂ : Γ(B₂, W)}
    (ha : HEq a₁ a₂) (hb : HEq b₁ b₂) (M : C.Modules) (h1 : A₁ ⊗ B₁ = A₂ ⊗ B₂) (f : A₁ ⊗ B₁ ⟶ M)
    (g : A₂ ⊗ B₂ ⟶ M) (hfg : HEq f g) :
    HEq (f.app W (mulSections A₁ B₁ W a₁ b₁)) (g.app W (mulSections A₂ B₂ W a₂ b₂)) := by
  subst hA hB; rw [eq_of_heq ha, eq_of_heq hb, eq_of_heq hfg]
private lemma eqToIso_inv_heq {C : Scheme.{0}} {M₁ M₂ : C.Modules} (h : M₁ = M₂) (W : C.Opens) (x : Γ(M₂, W)) :
    HEq ((eqToIso h).inv.app W x) x := by subst h; simp
private lemma eqToIso_hom_heq {C : Scheme.{0}} {M₁ M₂ : C.Modules} (h : M₁ = M₂) (W : C.Opens) (x : Γ(M₁, W)) :
    HEq ((eqToIso h).hom.app W x) x := by subst h; simp

private lemma pullbackBundleIso_app_heq {Y : Scheme.{0}} {U : Y.Opens} (L : InvertibleSheaf Y)
    {M : InvertibleSheaf U.toScheme} {M' : U.toScheme.Modules} (hM : M.obj = M')
    (e : (Scheme.Modules.pullback U.ι).obj L.obj ≅ M') (W_U : U.toScheme.Opens)
    (x : Γ((Scheme.Modules.pullback U.ι).obj L.obj, W_U)) :
    HEq ((pullbackBundleIso L (e ≪≫ (eqToIso hM).symm)).hom.hom.app W_U
      ((eqToIso (InvertibleSheaf.pullback_obj_obj U.ι L)).inv.app W_U x)) (e.hom.app W_U x) := by
  have helper : ∀ {A B D E : U.toScheme.Modules} (h1 : A = B) (h2 : D = E) (f : B ⟶ D)
      (y : Γ(B, W_U)),
      HEq (((eqToIso h1).hom ≫ f ≫ (eqToIso h2).hom).app W_U ((eqToIso h1).inv.app W_U y))
        (f.app W_U y) := by
    intro A B D E h1 h2 f y; subst h1 h2; simp
  exact helper (InvertibleSheaf.pullback_obj_obj U.ι L) hM.symm e.hom x

private lemma modIsoFromInvertibleIso_app_heq {Y : Scheme.{0}} {U : Y.Opens} (L : InvertibleSheaf Y)
    {M : InvertibleSheaf U.toScheme} {M' : U.toScheme.Modules} (hM : M.obj = M')
    (e : (InvertibleSheaf.pullback U.ι).obj L ≅ M) (W_U : U.toScheme.Opens)
    (x : Γ((Scheme.Modules.pullback U.ι).obj L.obj, W_U)) :
    HEq (e.hom.hom.app W_U ((eqToIso (InvertibleSheaf.pullback_obj_obj U.ι L)).inv.app W_U x))
      ((modIsoFromInvertibleIso L e ≪≫ eqToIso hM).hom.app W_U x) := by
  subst hM
  dsimp only [modIsoFromInvertibleIso, Iso.trans_hom, Functor.mapIso_hom, ObjectProperty.ι_map]
  simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply]
  exact HEq.rfl

private lemma fiberEval_cast {fam : HodgePullbackFamily F} {W_U : fam.U.toScheme.Opens}
    {z : InfinitePlace F → ℂ} (hW_U : New.LandsIn (fam.D.η (fun w ↦ UpperHalfPlane.ofComplex (z w))) W_U)
    {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (a₁ : Γ((Scheme.Modules.pullback fam.p_U).obj (globalHodgeLinePow fam.S fam.A fam.g n₁).obj, W_U))
    (a₂ : Γ((Scheme.Modules.pullback fam.p_U).obj (globalHodgeLinePow fam.S fam.A fam.g n₂).obj, W_U))
    (ha : HEq a₁ a₂) :
    hodgePullbackFiberEval fam n₁ hW_U a₁ = hodgePullbackFiberEval fam n₂ hW_U a₂ := by
  subst h; rw [eq_of_heq ha]

/-- Underlying pullback isomorphism for `L_w^{⊗ r}` as a `HodgeSectionFamily` transition. -/
def tensorPowHodgeIso (fam : HodgePullbackFamily F) (w r : ℕ) (L_w : InvertibleSheaf fam.Y)
    (eU_w : (Scheme.Modules.pullback fam.U.ι).obj L_w.obj ≅
      (Scheme.Modules.pullback fam.p_U).obj (globalHodgeLinePow fam.S fam.A fam.g w).obj) :
    (Scheme.Modules.pullback fam.U.ι).obj (TauCeti.tensorPow L_w r).obj ≅
      (Scheme.Modules.pullback fam.p_U).obj (globalHodgeLinePow fam.S fam.A fam.g (w * r)).obj :=
  let e₁ : (InvertibleSheaf.pullback fam.U.ι).obj L_w ≅ pullbackGlobalHodgeObj fam w :=
    pullbackBundleIso L_w (eU_w ≪≫ (eqToIso (InvertibleSheaf.pullback_obj_obj fam.p_U _)).symm)
  modIsoFromInvertibleIso (TauCeti.tensorPow L_w r)
    (monoidalTensorPowIso (InvertibleSheaf.pullback fam.U.ι) L_w r ≪≫
      TauCeti.tensorPowMapIso e₁ r ≪≫ (pullbackGlobalHodgeMulIso fam w r).symm) ≪≫
    eqToIso (InvertibleSheaf.pullback_obj_obj fam.p_U _)

/-- Tensor power `L_w^{⊗ r}` as a `HodgeSectionFamily F` of weight `w * r`. -/
def hodgeSectionFamily_tensorPow (fam : HodgePullbackFamily F) (w r : ℕ)
    (L_w : InvertibleSheaf fam.Y)
    (eU_w : (Scheme.Modules.pullback fam.U.ι).obj L_w.obj ≅
      (Scheme.Modules.pullback fam.p_U).obj (globalHodgeLinePow fam.S fam.A fam.g w).obj) :
    HodgeSectionFamily F :=
  ⟨fam, w * r, TauCeti.tensorPow L_w r, tensorPowHodgeIso fam w r L_w eU_w⟩

lemma hodgePointEval_tensorPow_sectionTensorPow (fam : HodgePullbackFamily F) (w r : ℕ)
    (L_w : InvertibleSheaf fam.Y)
    (eU_w : (Scheme.Modules.pullback fam.U.ι).obj L_w.obj ≅
      (Scheme.Modules.pullback fam.p_U).obj (globalHodgeLinePow fam.S fam.A fam.g w).obj)
    {W : fam.Y.Opens} (t : Γ(L_w.obj, W)) {z : InfinitePlace F → ℂ} (hz : z ∈ chartOpen fam.D W) :
    let H_w : HodgeSectionFamily F := ⟨fam, w, L_w, eU_w⟩
    let H_wr := hodgeSectionFamily_tensorPow fam w r L_w eU_w
    hodgePointEval H_wr (sectionTensorPow L_w r t) hz = (hodgePointEval H_w t hz) ^ r := by
  intro H_w H_wr
  let L_U := InvertibleSheaf.pullback fam.U.ι
  let e₁ : L_U.obj L_w ≅ pullbackGlobalHodgeObj fam w :=
    pullbackBundleIso L_w (eU_w ≪≫ (eqToIso (InvertibleSheaf.pullback_obj_obj fam.p_U _)).symm)
  let W_U := fam.U.ι ⁻¹ᵁ W
  let sec_pb := fam.U.ι.pullbackSections L_w.obj W t
  let sec_t := fam.U.ι.pullbackSections (TauCeti.tensorPow L_w r).obj W (sectionTensorPow L_w r t)
  have hm := monoidalTensorPowIso_pullback_sectionTensorPow fam.U.ι L_w r (le_refl W_U) t
  rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self] at hm
  have h1 : (tensorPowHodgeIso fam w r L_w eU_w).hom.app W_U sec_t =
      (eqToIso (InvertibleSheaf.pullback_obj_obj fam.p_U _)).hom.app W_U
        ((pullbackGlobalHodgeMulIso fam w r).inv.hom.app W_U
          (sectionTensorPow (pullbackGlobalHodgeObj fam w) r
            (e₁.hom.hom.app W_U ((eqToIso (InvertibleSheaf.pullback_obj_obj fam.U.ι L_w)).inv.app W_U sec_pb)))) := by
    have heq_pb : (eqToIso (InvertibleSheaf.pullback_obj_obj fam.U.ι (TauCeti.tensorPow L_w r))).inv.app W_U sec_t =
        sec_t := eq_of_heq (eqToIso_inv_heq (InvertibleSheaf.pullback_obj_obj fam.U.ι _) W_U sec_t)
    have hpb_in : ((eqToIso (InvertibleSheaf.pullback_obj_obj fam.U.ι L_w)).inv.app W_U sec_pb) =
        sec_pb := eq_of_heq (eqToIso_inv_heq (InvertibleSheaf.pullback_obj_obj fam.U.ι L_w) W_U sec_pb)
    dsimp only [tensorPowHodgeIso, modIsoFromInvertibleIso]
    simp only [Iso.trans_hom, Functor.mapIso_hom, ObjectProperty.ι_map, Iso.symm_hom,
      ObjectProperty.FullSubcategory.comp_hom]
    rw [mod_app_comp_apply, mod_app_comp_apply, mod_app_comp_apply, mod_app_comp_apply,
      heq_pb, hm]
    erw [tensorPowMapIso_hom_app_sectionTensorPow, hpb_in]
  have he1_heq : HEq (e₁.hom.hom.app W_U
        ((eqToIso (InvertibleSheaf.pullback_obj_obj fam.U.ι L_w)).inv.app W_U sec_pb))
      (eU_w.hom.app W_U sec_pb) :=
    pullbackBundleIso_app_heq L_w (InvertibleSheaf.pullback_obj_obj fam.p_U _) eU_w W_U sec_pb
  change hodgePullbackFiberEval fam (w * r) (chartOpen_landsIn fam.D hz) ((tensorPowHodgeIso fam w r L_w eU_w).hom.app W_U sec_t) = _
  rw [h1, eq_of_heq (eqToIso_hom_heq (InvertibleSheaf.pullback_obj_obj fam.p_U _) W_U _)]
  erw [hodgePullbackFiberEval_tensorPowMulIso_sectionTensorPow]
  exact congrArg (· ^ r) (fiberEval_cast (chartOpen_landsIn fam.D hz) rfl _ _ he1_heq)

/-- Constructs `H_sh` on `ℒ_sh = ℒ⁻¹ ⊗ L_w^{⊗ r_shift}` and `iso_mul : ℒ ⊗ ℒ_sh ≅ L_w^{⊗ r_shift}`
such that `hodgePointEval` is strictly multiplicative on `mulSections`. -/
theorem exists_hodgeSectionFamily_dualTensorPow (fam : HodgePullbackFamily F) (k w r_shift : ℕ)
    (hk_le : k ≤ r_shift * w) (ℒ L_w : InvertibleSheaf fam.Y)
    (eU_L : (Scheme.Modules.pullback fam.U.ι).obj ℒ.obj ≅ (Scheme.Modules.pullback fam.p_U).obj (globalHodgeLinePow fam.S fam.A fam.g k).obj)
    (eU_w : (Scheme.Modules.pullback fam.U.ι).obj L_w.obj ≅ (Scheme.Modules.pullback fam.p_U).obj (globalHodgeLinePow fam.S fam.A fam.g w).obj) :
    let d := r_shift * w - k
    let ℒ_sh := (InvertibleSheaf.dual ℒ).tensorProduct (TauCeti.tensorPow L_w r_shift)
    ∃ (eU_sh : (Scheme.Modules.pullback fam.U.ι).obj ℒ_sh.obj ≅ (Scheme.Modules.pullback fam.p_U).obj (globalHodgeLinePow fam.S fam.A fam.g d).obj)
      (iso_mul : ℒ.obj ⊗ ℒ_sh.obj ≅ (TauCeti.tensorPow L_w r_shift).obj),
      ∀ (W : fam.Y.Opens) (t₁ : Γ(ℒ.obj, W)) (t₂ : Γ(ℒ_sh.obj, W)) {z : InfinitePlace F → ℂ} (hz : z ∈ chartOpen fam.D W),
        let H_L : HodgeSectionFamily F := ⟨fam, k, ℒ, eU_L⟩; let H_sh : HodgeSectionFamily F := ⟨fam, d, ℒ_sh, eU_sh⟩
        let H_wr := hodgeSectionFamily_tensorPow fam w r_shift L_w eU_w
        hodgePointEval H_wr (iso_mul.hom.app W (mulSections ℒ.obj ℒ_sh.obj W t₁ t₂)) hz =
          hodgePointEval H_L t₁ hz * hodgePointEval H_sh t₂ hz := by
  intro d ℒ_sh
  let eU_wr := tensorPowHodgeIso fam w r_shift L_w eU_w
  let L_U := InvertibleSheaf.pullback fam.U.ι
  let M_k := pullbackGlobalHodgeObj fam k; let M_d := pullbackGlobalHodgeObj fam d
  let M_kd := pullbackGlobalHodgeObj fam (k + d); let M_wr := pullbackGlobalHodgeObj fam (w * r_shift)
  have hd_eq : k + d = w * r_shift := by dsimp only [d]; rw [mul_comm w r_shift]; exact Nat.add_sub_of_le hk_le
  let e_L : L_U.obj ℒ ≅ M_k := pullbackBundleIso ℒ (eU_L ≪≫ (eqToIso (InvertibleSheaf.pullback_obj_obj fam.p_U _)).symm)
  let e_wr : L_U.obj (TauCeti.tensorPow L_w r_shift) ≅ M_wr :=
    pullbackBundleIso (TauCeti.tensorPow L_w r_shift) (eU_wr ≪≫ (eqToIso (InvertibleSheaf.pullback_obj_obj fam.p_U _)).symm)
  let e_eq : M_kd ≅ M_wr := eqToIso (congrArg (pullbackGlobalHodgeObj fam) hd_eq)
  have hcl : LineBundleClass.mk (L_U.obj ℒ_sh) = LineBundleClass.mk M_d := by
    have hL : LineBundleClass.mk (L_U.obj ℒ) = LineBundleClass.mk M_k :=
      LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible _).ι.mapIso e_L⟩
    have hwr : LineBundleClass.mk (L_U.obj (TauCeti.tensorPow L_w r_shift)) = LineBundleClass.mk M_wr :=
      LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible _).ι.mapIso e_wr⟩
    have hadd : LineBundleClass.mk M_kd = LineBundleClass.mk M_k * LineBundleClass.mk M_d := by
      rw [← LineBundleClass.mk_tensorProduct, LineBundleClass.mk_eq_mk_iff]
      exact ⟨(SheafOfModules.isInvertible _).ι.mapIso
        ((pullbackGlobalHodgeAddIso fam k d) ≪≫ (InvertibleSheaf.tensorProductIsoTensor M_k M_d).symm)⟩
    have heq : LineBundleClass.mk M_kd = LineBundleClass.mk M_wr :=
      LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible _).ι.mapIso e_eq⟩
    dsimp only [ℒ_sh, L_U]
    rw [← LineBundleClass.pullback_mk fam.U.ι, LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mul,
      ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv, LineBundleClass.pullback_mk fam.U.ι ℒ,
      LineBundleClass.pullback_mk fam.U.ι (TauCeti.tensorPow L_w r_shift), hL, hwr, ← heq, hadd]; group
  obtain ⟨e_sh₀_raw⟩ := LineBundleClass.mk_eq_mk_iff.mp hcl
  let e_sh₀ : L_U.obj ℒ_sh ≅ M_d := ObjectProperty.isoMk _ e_sh₀_raw
  let iso_mul : ℒ.obj ⊗ ℒ_sh.obj ≅ (TauCeti.tensorPow L_w r_shift).obj :=
    whiskerLeftIso ℒ.obj (InvertibleSheaf.tensorProductObjIso (InvertibleSheaf.dual ℒ) (TauCeti.tensorPow L_w r_shift)) ≪≫
      (α_ ℒ.obj (InvertibleSheaf.dual ℒ).obj (TauCeti.tensorPow L_w r_shift).obj).symm ≪≫
      whiskerRightIso (InvertibleSheaf.evaluationDualIso ℒ) (TauCeti.tensorPow L_w r_shift).obj ≪≫
      (λ_ (TauCeti.tensorPow L_w r_shift).obj)
  let φ₂ : L_U.obj ℒ ⊗ L_U.obj ℒ_sh ≅ M_wr :=
    Functor.Monoidal.μIso L_U ℒ ℒ_sh ≪≫ L_U.mapIso (ObjectProperty.isoMk _ iso_mul) ≪≫ e_wr
  let ψ : M_k ⊗ M_d ≅ M_k ⊗ M_d := (e_L.symm ⊗ᵢ e_sh₀.symm) ≪≫ φ₂ ≪≫ e_eq.symm ≪≫ pullbackGlobalHodgeAddIso fam k d
  let ψ_mod : M_k.obj ⊗ M_d.obj ≅ M_k.obj ⊗ M_d.obj := (SheafOfModules.isInvertible fam.U.toScheme).ι.mapIso ψ
  let u : Γ(fam.U.toScheme, ⊤)ˣ :=
    (Scheme.Modules.unitsGlobalSectionsMulEquivAut (M_k.obj ⊗ M_d.obj)).symm (Aut.of ψ_mod)
  have hu_hom : (M_k.obj ⊗ M_d.obj).globalSectionsSmul u = ψ.hom.hom := by simp [u, ψ_mod]
  let e_sh : L_U.obj ℒ_sh ≅ M_d :=
    e_sh₀ ≪≫ ObjectProperty.isoMk _ (asIso (M_d.obj.globalSectionsSmul (u : Γ(fam.U.toScheme, ⊤))))
  have hdiag : (e_L ⊗ᵢ e_sh) ≪≫ (pullbackGlobalHodgeAddIso fam k d).symm ≪≫ e_eq = φ₂ := by
    apply Iso.ext; ext1
    have hsplit : (e_L.hom.hom ⊗ₘ (e_sh₀.hom.hom ≫ M_d.obj.globalSectionsSmul u)) =
        (e_L.hom.hom ⊗ₘ e_sh₀.hom.hom) ≫ (𝟙 M_k.obj ⊗ₘ M_d.obj.globalSectionsSmul u) := by
      nth_rw 1 [← Category.comp_id e_L.hom.hom]; rw [tensorHom_comp_tensorHom, Category.comp_id]
    change (e_L.hom.hom ⊗ₘ (e_sh₀.hom.hom ≫ M_d.obj.globalSectionsSmul u)) ≫
        (pullbackGlobalHodgeAddIso fam k d).inv.hom ≫ e_eq.hom.hom = φ₂.hom.hom
    rw [hsplit, mulSections_globalSectionsSmul_left_id, hu_hom]
    dsimp only [ψ]; simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom,
      ObjectProperty.FullSubcategory.comp_hom, inv_tensorHom_hom, Category.assoc]
    have hL : e_L.hom.hom ≫ e_L.inv.hom = 𝟙 _ := congrArg (·.hom) e_L.hom_inv_id
    have hsh : e_sh₀.hom.hom ≫ e_sh₀.inv.hom = 𝟙 _ := congrArg (·.hom) e_sh₀.hom_inv_id
    have hadd_id : (pullbackGlobalHodgeAddIso fam k d).hom.hom ≫ (pullbackGlobalHodgeAddIso fam k d).inv.hom = 𝟙 _ :=
      congrArg (·.hom) (pullbackGlobalHodgeAddIso fam k d).hom_inv_id
    have heq_id : e_eq.inv.hom ≫ e_eq.hom.hom = 𝟙 _ := congrArg (·.hom) e_eq.inv_hom_id
    have h3 : (e_L.hom.hom ⊗ₘ e_sh₀.hom.hom) ≫ (e_L.inv.hom ⊗ₘ e_sh₀.inv.hom) = 𝟙 _ := by
      rw [tensorHom_comp_tensorHom, hL, hsh, tensorHom_id, id_whiskerRight]
    rw [reassoc_of% hadd_id, heq_id, Category.comp_id, ← Category.assoc (e_L.hom.hom ⊗ₘ e_sh₀.hom.hom), h3, Category.id_comp]
  let eU_sh : (Scheme.Modules.pullback fam.U.ι).obj ℒ_sh.obj ≅
      (Scheme.Modules.pullback fam.p_U).obj (globalHodgeLinePow fam.S fam.A fam.g d).obj :=
    modIsoFromInvertibleIso ℒ_sh e_sh ≪≫ eqToIso (InvertibleSheaf.pullback_obj_obj fam.p_U _)
  refine ⟨eU_sh, iso_mul, fun W t₁ t₂ z hz ↦ ?_⟩
  let W_U := fam.U.ι ⁻¹ᵁ W
  let p1 := fam.U.ι.pullbackSections ℒ.obj W t₁
  let p2 := fam.U.ι.pullbackSections ℒ_sh.obj W t₂
  have hδ := δ_app_pullbackSectionsLE_mulSections fam.U.ι ℒ.obj ℒ_sh.obj (le_refl W_U) t₁ t₂
  rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self] at hδ
  have hmul_lhs : eU_wr.hom.app W_U (fam.U.ι.pullbackSections (TauCeti.tensorPow L_w r_shift).obj W
      (iso_mul.hom.app W (mulSections ℒ.obj ℒ_sh.obj W t₁ t₂))) =
      ((eqToIso (InvertibleSheaf.pullback_obj_obj fam.p_U _)).hom.app W_U) ((φ₂.hom.hom.app W_U) (mulSections _ _ W_U
        ((eqToIso (InvertibleSheaf.pullback_obj_obj fam.U.ι ℒ)).inv.app W_U p1)
        ((eqToIso (InvertibleSheaf.pullback_obj_obj fam.U.ι ℒ_sh)).inv.app W_U p2))) := by
    rw [← fam.U.ι.pullbackSections_naturality (ℒ.obj ⊗ ℒ_sh.obj) W iso_mul.hom (mulSections ℒ.obj ℒ_sh.obj W t₁ t₂)]
    have hcomp_iso : eU_wr.hom =
        (eqToIso (InvertibleSheaf.pullback_obj_obj fam.U.ι (TauCeti.tensorPow L_w r_shift))).inv ≫
        e_wr.hom.hom ≫ (eqToIso (InvertibleSheaf.pullback_obj_obj fam.p_U _)).hom := by
      dsimp only [e_wr, pullbackBundleIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, Iso.trans_hom, Iso.symm_hom]
      exact (fun {A B C D : fam.U.toScheme.Modules} (h1 : B = A) (h2 : D = C) (f : A ⟶ C) ↦ by subst h1 h2; simp)
        (InvertibleSheaf.pullback_obj_obj fam.U.ι _) (InvertibleSheaf.pullback_obj_obj fam.p_U _) eU_wr.hom
    rw [hcomp_iso, mod_app_comp_apply, mod_app_comp_apply]; congr 1
    dsimp only [φ₂]
    simp only [Iso.trans_hom, Functor.mapIso_hom, ObjectProperty.FullSubcategory.comp_hom, mod_app_comp_apply]
    congr 1
    have h_lmap : (L_U.map (ObjectProperty.isoMk (SheafOfModules.isInvertible fam.Y) iso_mul).hom).hom =
        eqToHom (InvertibleSheaf.pullback_obj_obj fam.U.ι (ℒ ⊗ ℒ_sh)) ≫
        (Scheme.Modules.pullback fam.U.ι).map iso_mul.hom ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj fam.U.ι (TauCeti.tensorPow L_w r_shift)).symm := by
      rw [InvertibleSheaf.pullback_map]; rfl
    have h_mul_inv : ((Functor.Monoidal.μIso L_U ℒ ℒ_sh).inv.hom.app W_U)
        ((eqToIso (InvertibleSheaf.pullback_obj_obj fam.U.ι (ℒ ⊗ ℒ_sh))).inv.app W_U
          (fam.U.ι.pullbackSections (ℒ.obj ⊗ ℒ_sh.obj) W (mulSections ℒ.obj ℒ_sh.obj W t₁ t₂))) =
        mulSections (L_U.obj ℒ).obj (L_U.obj ℒ_sh).obj W_U
          ((eqToIso (InvertibleSheaf.pullback_obj_obj fam.U.ι ℒ)).inv.app W_U p1)
          ((eqToIso (InvertibleSheaf.pullback_obj_obj fam.U.ι ℒ_sh)).inv.app W_U p2) := by
      change (Functor.OplaxMonoidal.δ L_U ℒ ℒ_sh).hom.app W_U _ = _
      rw [InvertibleSheaf.pullback_δ_hom, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
        ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        eqToHom_cancel_inv_app (InvertibleSheaf.pullback_obj_obj fam.U.ι (ℒ ⊗ ℒ_sh)) W_U, hδ]
      exact eqToHom_symm_tensor_mulSections (InvertibleSheaf.pullback_obj_obj fam.U.ι ℒ)
        (InvertibleSheaf.pullback_obj_obj fam.U.ι ℒ_sh) W_U p1 p2
    have h_mul_sec : ((eqToIso (InvertibleSheaf.pullback_obj_obj fam.U.ι (ℒ ⊗ ℒ_sh))).inv.app W_U
          (fam.U.ι.pullbackSections (ℒ.obj ⊗ ℒ_sh.obj) W (mulSections ℒ.obj ℒ_sh.obj W t₁ t₂))) =
        ((Functor.Monoidal.μIso L_U ℒ ℒ_sh).hom.hom.app W_U)
          (mulSections (L_U.obj ℒ).obj (L_U.obj ℒ_sh).obj W_U
            ((eqToIso (InvertibleSheaf.pullback_obj_obj fam.U.ι ℒ)).inv.app W_U p1)
            ((eqToIso (InvertibleSheaf.pullback_obj_obj fam.U.ι ℒ_sh)).inv.app W_U p2)) := by
      have hμ_id : (Functor.Monoidal.μIso L_U ℒ ℒ_sh).inv.hom ≫ (Functor.Monoidal.μIso L_U ℒ ℒ_sh).hom.hom = 𝟙 _ :=
        congrArg (·.hom) (Functor.Monoidal.μIso L_U ℒ ℒ_sh).inv_hom_id
      rw [← h_mul_inv, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, hμ_id,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    have h_lmap_app := congrArg (fun α : (L_U.obj (ℒ ⊗ ℒ_sh)).obj ⟶ (L_U.obj (TauCeti.tensorPow L_w r_shift)).obj ↦
        α.app W_U ((eqToIso (InvertibleSheaf.pullback_obj_obj fam.U.ι (ℒ ⊗ ℒ_sh))).inv.app W_U
          (fam.U.ι.pullbackSections (ℒ.obj ⊗ ℒ_sh.obj) W (mulSections ℒ.obj ℒ_sh.obj W t₁ t₂)))) h_lmap
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      eqToHom_cancel_inv_app (InvertibleSheaf.pullback_obj_obj fam.U.ι (ℒ ⊗ ℒ_sh)) W_U,
      eqToHom_symm_eq_inv (InvertibleSheaf.pullback_obj_obj fam.U.ι (TauCeti.tensorPow L_w r_shift)) W_U]
      at h_lmap_app
    rw [← h_mul_sec, ← h_lmap_app]
  rw [← hdiag] at hmul_lhs
  change hodgePullbackFiberEval fam (w * r_shift) (chartOpen_landsIn fam.D hz)
      (eU_wr.hom.app W_U (fam.U.ι.pullbackSections (TauCeti.tensorPow L_w r_shift).obj W
        (iso_mul.hom.app W (mulSections ℒ.obj ℒ_sh.obj W t₁ t₂)))) =
    hodgePullbackFiberEval fam k (chartOpen_landsIn fam.D hz) (eU_L.hom.app W_U p1) *
      hodgePullbackFiberEval fam d (chartOpen_landsIn fam.D hz) (eU_sh.hom.app W_U p2)
  rw [hmul_lhs]
  simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom, ObjectProperty.FullSubcategory.comp_hom,
    mod_app_comp_apply]
  rw [inv_tensorHom_hom, mulSections_natural]
  have hL_cast := pullbackBundleIso_app_heq ℒ (InvertibleSheaf.pullback_obj_obj fam.p_U _) eU_L W_U p1
  have hsh_cast := modIsoFromInvertibleIso_app_heq ℒ_sh (InvertibleSheaf.pullback_obj_obj fam.p_U _) e_sh W_U p2
  have ht := mulSections_heq
    (InvertibleSheaf.pullback_obj_obj fam.p_U (globalHodgeLinePow fam.S fam.A fam.g k))
    (InvertibleSheaf.pullback_obj_obj fam.p_U (globalHodgeLinePow fam.S fam.A fam.g d))
    W_U hL_cast hsh_cast _ rfl ((pullbackGlobalHodgeAddIso fam k d).inv.hom)
    ((pullbackGlobalHodgeAddIso fam k d).inv.hom)
    (by generalize InvertibleSheaf.pullback_obj_obj fam.p_U (globalHodgeLinePow fam.S fam.A fam.g k) = h1
        generalize InvertibleSheaf.pullback_obj_obj fam.p_U (globalHodgeLinePow fam.S fam.A fam.g d) = h2
        cases h1; cases h2; exact HEq.rfl)
  have h_eq_heq := ((eqToIso_hom_heq (InvertibleSheaf.pullback_obj_obj fam.p_U
      (globalHodgeLinePow fam.S fam.A fam.g (w * r_shift))) W_U _).trans
    ((fun {n₁ n₂ : ℕ} (h : n₁ = n₂) (x : Γ((pullbackGlobalHodgeObj fam n₁).obj, W_U)) ↦
      show HEq ((eqToIso (congrArg (pullbackGlobalHodgeObj fam) h)).hom.hom.app W_U x) x by subst h; simp)
      hd_eq _)).trans ht
  rw [fiberEval_cast (chartOpen_landsIn fam.D hz) hd_eq.symm _ _ h_eq_heq]
  exact hodgePullbackFiberEval_tensorPowAddIso_mulSections fam k d (chartOpen_landsIn fam.D hz) _ _
end HodgeShiftBundles
end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
