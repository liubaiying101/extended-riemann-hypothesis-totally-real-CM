module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartDetAnalytic
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.TensorPowEval
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

/-!
# Fiberwise Complex Hodge-Frame Evaluation & Tensor-Power Compatibility (`FiberEval`)

1. `HolomorphicOnOpen.inv`: reciprocal of a nowhere-vanishing section in `HolomorphicOnOpen F V`.
2. `HodgeSectionFamily`: `HodgePullbackFamily F` paired with `ℒ : InvertibleSheaf Y` extending
   `globalHodgeLinePow S A g k` on `U`.
3. `hodgePullbackFiberEval`: pointwise complex Hodge-frame evaluation of pulled-back sections on `U`,
   together with additivity, `ofSection`-linearity, restriction invariance, nonvanishing over
   `nonvanishingLocus`, and compatibility with `sectionTensorPow`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

section OpenHolomorphicInv

variable {F : Type} [Field F] [NumberField F]

/-- Reciprocal of a nowhere-vanishing function in `HolomorphicOnOpen F V` on an open `V`. -/
def HolomorphicOnOpen.inv {V : Set (InfinitePlace F → ℂ)} (hV : IsOpen V)
    (f : HolomorphicOnOpen F V) (hf : ∀ (z : InfinitePlace F → ℂ) (hz : z ∈ V), f.eval hz ≠ 0) :
    HolomorphicOnOpen F V :=
  ⟨fun z ↦ (f.1 z)⁻¹, fun z hz ↦ by
    have hdiff_at : DifferentiableAt ℂ f.toFun z :=
      (f.2 z hz).differentiableAt (hV.mem_nhds hz)
    have hne : f.toFun z ≠ 0 := by rw [HolomorphicOnOpen.toFun_of_mem hz]; exact hf z hz
    have hinv_at : DifferentiableAt ℂ (fun w ↦ (f.toFun w)⁻¹) z :=
      (differentiableAt_inv hne).comp z hdiff_at
    refine hinv_at.differentiableWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hz)] with w hw
      change extendZero F V (fun u ↦ (f.1 u)⁻¹) w = (f.toFun w)⁻¹
      rw [extendZero_apply_of_mem V hw, HolomorphicOnOpen.toFun_of_mem hw]; rfl
    · change extendZero F V (fun u ↦ (f.1 u)⁻¹) z = (f.toFun z)⁻¹
      rw [extendZero_apply_of_mem V hz, HolomorphicOnOpen.toFun_of_mem hz]; rfl⟩

@[simp]
lemma HolomorphicOnOpen.inv_eval {V : Set (InfinitePlace F → ℂ)} (hV : IsOpen V)
    (f : HolomorphicOnOpen F V) (hf : ∀ (z : InfinitePlace F → ℂ) (hz : z ∈ V), f.eval hz ≠ 0)
    {z : InfinitePlace F → ℂ} (hz : z ∈ V) :
    (f.inv hV hf).eval hz = (f.eval hz)⁻¹ := rfl

lemma HolomorphicOnOpen.mul_inv {V : Set (InfinitePlace F → ℂ)} (hV : IsOpen V)
    (f : HolomorphicOnOpen F V) (hf : ∀ (z : InfinitePlace F → ℂ) (hz : z ∈ V), f.eval hz ≠ 0) :
    f * f.inv hV hf = 1 := by
  ext z hz
  simp [mul_inv_cancel₀ (hf z hz)]

end OpenHolomorphicInv

section HodgeSectionFamilyDef

/-- A `HodgePullbackFamily F` paired with an invertible sheaf `ℒ` on `Y` extending the `k`-th
power of the Hodge line bundle on `U` along `p_U : U ⟶ S`. -/
structure HodgeSectionFamily (F : Type) [Field F] [NumberField F] : Type 2 where
  fam : HodgePullbackFamily F
  k : ℕ
  ℒ : InvertibleSheaf fam.Y
  eU : (Scheme.Modules.pullback fam.U.ι).obj ℒ.obj ≅
    (Scheme.Modules.pullback fam.p_U).obj (globalHodgeLinePow fam.S fam.A fam.g k).obj

end HodgeSectionFamilyDef

section FiberEval

variable {F : Type} [Field F] [NumberField F]

/-- Fiberwise complex Hodge evaluation of a section over an open `W_U ⊆ F_fam.U` at `z`. -/
def hodgePullbackFiberEval (F_fam : HodgePullbackFamily F) (k : ℕ) {W_U : F_fam.U.toScheme.Opens}
    {z : InfinitePlace F → ℂ}
    (hW_U : New.LandsIn (F_fam.D.η (fun w ↦ UpperHalfPlane.ofComplex (z w))) W_U)
    (t : Γ((Scheme.Modules.pullback F_fam.p_U).obj
      (globalHodgeLinePow F_fam.S F_fam.A F_fam.g k).obj, W_U)) : ℂ :=
  let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
  let _ := F_fam.h_add τ
  let _ := smooth_baseChange F_fam.A F_fam.g (F_fam.D.η τ ≫ F_fam.p_U)
  let hle : ⊤ ≤ (F_fam.D.η τ) ⁻¹ᵁ W_U := ((landsIn_iff_preimage_eq_top _ _).mp hW_U).ge
  let L_S := globalHodgeLinePow F_fam.S F_fam.A F_fam.g k
  let s₁ := (F_fam.D.η τ).pullbackSectionsLE ((Scheme.Modules.pullback F_fam.p_U).obj L_S.obj)
    W_U ⊤ hle t
  let s₂ := ((Scheme.Modules.pullbackComp (F_fam.D.η τ) F_fam.p_U).hom.app L_S.obj).app ⊤ s₁
  let e_fib := eqToIso (InvertibleSheaf.pullback_obj_obj (F_fam.D.η τ ≫ F_fam.p_U) L_S).symm ≪≫
    (SheafOfModules.isInvertible _).ι.mapIso
      (globalHodgeLinePowPullbackIso F_fam.S F_fam.A F_fam.g k ℂ (F_fam.D.η τ ≫ F_fam.p_U))
  hodgeLinePowComplexEval (F_fam.u τ) (F_fam.h0 τ) F_fam.g F_fam.hg k (e_fib.hom.app ⊤ s₂)

lemma hodgePullbackFiberEval_add (F_fam : HodgePullbackFamily F) (k : ℕ)
    {W_U : F_fam.U.toScheme.Opens} {z : InfinitePlace F → ℂ}
    (hW_U : New.LandsIn (F_fam.D.η (fun w ↦ UpperHalfPlane.ofComplex (z w))) W_U)
    (t₁ t₂ : Γ((Scheme.Modules.pullback F_fam.p_U).obj
      (globalHodgeLinePow F_fam.S F_fam.A F_fam.g k).obj, W_U)) :
    hodgePullbackFiberEval F_fam k hW_U (t₁ + t₂) =
      hodgePullbackFiberEval F_fam k hW_U t₁ + hodgePullbackFiberEval F_fam k hW_U t₂ := by
  dsimp only [hodgePullbackFiberEval]
  rw [map_add, map_add, map_add, map_add]

lemma hodgePullbackFiberEval_smul (F_fam : HodgePullbackFamily F) (k : ℕ)
    {W_U : F_fam.U.toScheme.Opens} {z : InfinitePlace F → ℂ}
    (hW_U : New.LandsIn (F_fam.D.η (fun w ↦ UpperHalfPlane.ofComplex (z w))) W_U)
    (a : Γ(F_fam.U.toScheme, W_U))
    (t : Γ((Scheme.Modules.pullback F_fam.p_U).obj
      (globalHodgeLinePow F_fam.S F_fam.A F_fam.g k).obj, W_U)) :
    hodgePullbackFiberEval F_fam k hW_U (a • t) =
      ofSection a (.of ℂ) (F_fam.D.η (fun w ↦ UpperHalfPlane.ofComplex (z w))) *
        hodgePullbackFiberEval F_fam k hW_U t := by
  dsimp only [hodgePullbackFiberEval]
  let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
  let _ := F_fam.h_add τ
  let _ := smooth_baseChange F_fam.A F_fam.g (F_fam.D.η τ ≫ F_fam.p_U)
  let hle : ⊤ ≤ (F_fam.D.η τ) ⁻¹ᵁ W_U := ((landsIn_iff_preimage_eq_top _ _).mp hW_U).ge
  let c : ℂ := ofSection a (.of ℂ) (F_fam.D.η τ)
  have happ : (((F_fam.D.η τ).appLE W_U ⊤ hle).hom a : Γ(Spec (.of ℂ), ⊤)) = toSpecℂ ⊤ c := by
    have h1 := toSpecℂ_ofSection (F_fam.D.η τ) hW_U a
    have h1' : toSpecℂ ⊤ c =
        ((Spec (.of ℂ)).presheaf.map (homOfLE hle).op).hom (((F_fam.D.η τ).app W_U).hom a) := by
      have hn := congrArg (fun x ↦ ((Spec (.of ℂ)).presheaf.map (homOfLE hle).op).hom x) h1
      change ((Spec (.of ℂ)).presheaf.map (homOfLE hle).op).hom
          (((Spec (.of ℂ)).presheaf.map (homOfLE le_top).op).hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom c)) = _ at hn
      rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp,
        Subsingleton.elim (homOfLE (le_trans hle le_top)) (homOfLE le_top)] at hn
      exact hn
    exact h1'.symm
  rw [map_smulₛₗ, show ((F_fam.D.η τ).appLE W_U ⊤ hle).hom a = toSpecℂ ⊤ c from happ,
    Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul,
    ← baseRingToGlobalSections_specC c, ← Scheme.Modules.base_smul_globalSections,
    LinearEquiv.map_smul, smul_eq_mul]

lemma hodgePullbackFiberEval_map (F_fam : HodgePullbackFamily F) (k : ℕ)
    {W₁ W₂ : F_fam.U.toScheme.Opens} (i : W₁ ⟶ W₂) {z : InfinitePlace F → ℂ}
    (hW₁ : New.LandsIn (F_fam.D.η (fun w ↦ UpperHalfPlane.ofComplex (z w))) W₁)
    (hW₂ : New.LandsIn (F_fam.D.η (fun w ↦ UpperHalfPlane.ofComplex (z w))) W₂)
    (t : Γ((Scheme.Modules.pullback F_fam.p_U).obj
      (globalHodgeLinePow F_fam.S F_fam.A F_fam.g k).obj, W₂)) :
    hodgePullbackFiberEval F_fam k hW₁
        (((Scheme.Modules.pullback F_fam.p_U).obj
          (globalHodgeLinePow F_fam.S F_fam.A F_fam.g k).obj).presheaf.map i.op t) =
      hodgePullbackFiberEval F_fam k hW₂ t := by
  dsimp only [hodgePullbackFiberEval]
  rw [Scheme.Hom.pullbackSectionsLE_map]

lemma hodgePullbackFiberEval_ne_zero_of_le_nonvanishingLocus (F_fam : HodgePullbackFamily F) (k : ℕ)
    {W_U : F_fam.U.toScheme.Opens}
    (t : Γ((Scheme.Modules.pullback F_fam.p_U).obj
      (globalHodgeLinePow F_fam.S F_fam.A F_fam.g k).obj, W_U))
    (h_nv : W_U ≤ ((Scheme.Modules.pullback F_fam.p_U).obj
      (globalHodgeLinePow F_fam.S F_fam.A F_fam.g k).obj).nonvanishingLocus t)
    {z : InfinitePlace F → ℂ}
    (hW_U : New.LandsIn (F_fam.D.η (fun w ↦ UpperHalfPlane.ofComplex (z w))) W_U) :
    hodgePullbackFiberEval F_fam k hW_U t ≠ 0 := by
  dsimp only [hodgePullbackFiberEval]
  let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
  let _ := F_fam.h_add τ
  let _ := smooth_baseChange F_fam.A F_fam.g (F_fam.D.η τ ≫ F_fam.p_U)
  let L_S := globalHodgeLinePow F_fam.S F_fam.A F_fam.g k
  let hle : ⊤ ≤ (F_fam.D.η τ) ⁻¹ᵁ W_U := ((landsIn_iff_preimage_eq_top _ _).mp hW_U).ge
  intro h0
  have hs_zero := (hodgeLinePowComplexEval (F_fam.u τ) (F_fam.h0 τ) F_fam.g F_fam.hg k).map_eq_zero_iff.mp h0
  let e_fib := eqToIso (InvertibleSheaf.pullback_obj_obj (F_fam.D.η τ ≫ F_fam.p_U) L_S).symm ≪≫
    (SheafOfModules.isInvertible _).ι.mapIso
      (globalHodgeLinePowPullbackIso F_fam.S F_fam.A F_fam.g k ℂ (F_fam.D.η τ ≫ F_fam.p_U))
  have hs2_zero : ((Scheme.Modules.pullbackComp (F_fam.D.η τ) F_fam.p_U).hom.app L_S.obj).app ⊤
      ((F_fam.D.η τ).pullbackSectionsLE ((Scheme.Modules.pullback F_fam.p_U).obj L_S.obj) W_U ⊤ hle t) = 0 := by
    have hinv := congrArg (e_fib.inv.app ⊤) hs_zero
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e_fib.hom_inv_id,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply, map_zero] at hinv
    exact hinv
  have hs1_zero : (F_fam.D.η τ).pullbackSectionsLE ((Scheme.Modules.pullback F_fam.p_U).obj L_S.obj)
      W_U ⊤ hle t = 0 := by
    let α := ((Scheme.Modules.pullbackComp (F_fam.D.η τ) F_fam.p_U).app L_S.obj)
    have hinv := congrArg (α.inv.app ⊤) hs2_zero
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app] at hinv
    change (α.hom ≫ α.inv).app ⊤ _ = α.inv.app ⊤ 0 at hinv
    rw [α.hom_inv_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply, map_zero] at hinv
    exact hinv
  have hnv1 : ((Scheme.Modules.pullback (F_fam.D.η τ)).obj
      ((Scheme.Modules.pullback F_fam.p_U).obj L_S.obj)).nonvanishingLocus
      ((F_fam.D.η τ).pullbackSections ((Scheme.Modules.pullback F_fam.p_U).obj L_S.obj) W_U t) = ⊤ := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSections]
    exact (landsIn_iff_preimage_eq_top _ _).mp fun x hx ↦ h_nv (hW_U hx)
  have hnv_top : ((Scheme.Modules.pullback (F_fam.D.η τ)).obj
      ((Scheme.Modules.pullback F_fam.p_U).obj L_S.obj)).nonvanishingLocus
      ((F_fam.D.η τ).pullbackSectionsLE ((Scheme.Modules.pullback F_fam.p_U).obj L_S.obj) W_U ⊤ hle t) = ⊤ := by
    rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Modules.nonvanishingLocus_map, hnv1, top_inf_eq]
  rw [hs1_zero, Scheme.Modules.nonvanishingLocus_zero] at hnv_top
  have hmem : (IsLocalRing.closedPoint ℂ : Spec (.of ℂ)) ∈ (⊥ : (Spec (.of ℂ)).Opens) := by
    rw [hnv_top]; trivial
  exact hmem

lemma hle_comp_of_landsIn {Y Z : Scheme.{0}} (f : Spec (.of ℂ) ⟶ Y) (g : Y ⟶ Z)
    {W : Y.Opens} {V : Z.Opens} (hWV : W ≤ g ⁻¹ᵁ V) (hf : New.LandsIn f W) :
    ⊤ ≤ (f ≫ g) ⁻¹ᵁ V :=
  ((landsIn_iff_preimage_eq_top _ _).mp hf).ge.trans fun _ hx ↦ hWV hx

private lemma pullback_eqToIso_ι_mapIso_app {X Y : Scheme.{0}} (p : X ⟶ Y)
    (L : InvertibleSheaf Y) {M₂ : InvertibleSheaf X} (e : (InvertibleSheaf.pullback p).obj L ≅ M₂)
    (U : X.Opens) (s : Γ((Scheme.Modules.pullback p).obj L.obj, U)) :
    ((eqToIso (InvertibleSheaf.pullback_obj_obj p L).symm ≪≫
      (SheafOfModules.isInvertible _).ι.mapIso e).hom.app U) s = e.hom.hom.app U s :=
  rfl

private lemma invertible_pullbackComp_pullbackSectionsLE {X Y Z : Scheme.{0}}
    (g : X ⟶ Y) (f : Y ⟶ Z) (L : InvertibleSheaf Z) {V' : Z.Opens} {W_U : Y.Opens}
    (hW_U : W_U ≤ f ⁻¹ᵁ V') {U : X.Opens} (hle : U ≤ g ⁻¹ᵁ W_U) (hle_S : U ≤ (g ≫ f) ⁻¹ᵁ V')
    (σ_S : Γ(L.obj, V')) :
    (((InvertibleSheaf.pullbackComp g f).hom.app L).hom.app U)
        (g.pullbackSectionsLE ((InvertibleSheaf.pullback f).obj L).obj W_U U hle
          (f.pullbackSectionsLE L.obj V' W_U hW_U σ_S)) =
      (g ≫ f).pullbackSectionsLE L.obj V' U hle_S σ_S := by
  rw [InvertibleSheaf.pullbackComp_hom_app_hom]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Scheme.Hom.pullbackSectionsLE_comp_hom f L.obj V' g W_U hW_U hle σ_S

lemma monoidal_pullbackComp_sectionTensorPow (F_fam : HodgePullbackFamily F) (k : ℕ)
    {V' : F_fam.S.Opens} {W_U : F_fam.U.toScheme.Opens} (hW_U : W_U ≤ F_fam.p_U ⁻¹ᵁ V')
    (σ_S : Γ((globalHodgeLine F_fam.S F_fam.A F_fam.g).obj, V'))
    {z : InfinitePlace F → ℂ}
    (hz_U : New.LandsIn (F_fam.D.η (fun w ↦ UpperHalfPlane.ofComplex (z w))) W_U) :
    let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    let _ := F_fam.h_add τ
    let _ := smooth_baseChange F_fam.A F_fam.g (F_fam.D.η τ ≫ F_fam.p_U)
    let L_S := globalHodgeLine F_fam.S F_fam.A F_fam.g
    hodgePullbackFiberEval F_fam k hz_U
        ((monoidalTensorPowIso (InvertibleSheaf.pullback F_fam.p_U) L_S k).inv.hom.app W_U
          (sectionTensorPow ((InvertibleSheaf.pullback F_fam.p_U).obj L_S) k
            (F_fam.p_U.pullbackSectionsLE L_S.obj V' W_U hW_U σ_S))) =
      (hodgeLinePowComplexEval (F_fam.u τ) (F_fam.h0 τ) F_fam.g F_fam.hg 1
        (((ρ_ (hodgeLine ℂ (F_fam.A.baseChange (F_fam.D.η τ ≫ F_fam.p_U)) F_fam.g)).inv.hom.app ⊤)
          ((globalHodgeLinePullbackModIso F_fam.S F_fam.A F_fam.g ℂ (F_fam.D.η τ ≫ F_fam.p_U)).hom.app ⊤
            ((F_fam.D.η τ ≫ F_fam.p_U).pullbackSectionsLE L_S.obj V' ⊤
              (hle_comp_of_landsIn (F_fam.D.η τ) F_fam.p_U hW_U hz_U) σ_S)))) ^ k := by
  intro τ _ _ L_S
  dsimp only [hodgePullbackFiberEval]
  let p_τ := F_fam.D.η τ ≫ F_fam.p_U
  let hle : ⊤ ≤ (F_fam.D.η τ) ⁻¹ᵁ W_U := ((landsIn_iff_preimage_eq_top _ _).mp hz_U).ge
  let hle_S : ⊤ ≤ p_τ ⁻¹ᵁ V' := hle_comp_of_landsIn (F_fam.D.η τ) F_fam.p_U hW_U hz_U
  let mU := monoidalTensorPowIso (InvertibleSheaf.pullback F_fam.p_U) L_S k
  let σ_U : Γ(((InvertibleSheaf.pullback F_fam.p_U).obj L_S).obj, W_U) :=
    F_fam.p_U.pullbackSectionsLE L_S.obj V' W_U hW_U σ_S
  have hnat_mU : (F_fam.D.η τ).pullbackSectionsLE ((Scheme.Modules.pullback F_fam.p_U).obj
        (globalHodgeLinePow F_fam.S F_fam.A F_fam.g k).obj) W_U ⊤ hle
      (mU.inv.hom.app W_U (sectionTensorPow ((InvertibleSheaf.pullback F_fam.p_U).obj L_S) k σ_U)) =
    ((Scheme.Modules.pullback (F_fam.D.η τ)).map mU.inv.hom).app ⊤
      ((F_fam.D.η τ).pullbackSectionsLE
        (TauCeti.tensorPow ((InvertibleSheaf.pullback F_fam.p_U).obj L_S) k).obj W_U ⊤ hle
        (sectionTensorPow ((InvertibleSheaf.pullback F_fam.p_U).obj L_S) k σ_U)) :=
    (Scheme.Hom.pullbackSectionsLE_naturality (F_fam.D.η τ) _ W_U ⊤ hle mU.inv.hom _).symm
  dsimp only [mU] at hnat_mU ⊢
  rw [hnat_mU]
  let α := InvertibleSheaf.pullbackComp (F_fam.D.η τ) F_fam.p_U
  let G_comp := InvertibleSheaf.pullback F_fam.p_U ⋙ InvertibleSheaf.pullback (F_fam.D.η τ)
  let G_dir := InvertibleSheaf.pullback p_τ
  let mC := monoidalTensorPowIso G_comp L_S k
  let mD := monoidalTensorPowIso G_dir L_S k
  let mτ := monoidalTensorPowIso (InvertibleSheaf.pullback (F_fam.D.η τ))
    ((InvertibleSheaf.pullback F_fam.p_U).obj L_S) k
  have hleft : (InvertibleSheaf.pullback (F_fam.D.η τ)).map mU.inv ≫
      α.hom.app (TauCeti.tensorPow L_S k) ≫ mD.hom =
      mτ.hom ≫ (TauCeti.tensorPowMapIso (α.app L_S) k).hom := by
    have hnat := monoidalTensorPowIso_natIso α L_S k
    have hmc : mC.hom = (InvertibleSheaf.pullback (F_fam.D.η τ)).map mU.hom ≫ mτ.hom :=
      monoidalTensorPowIso_comp (InvertibleSheaf.pullback F_fam.p_U)
        (InvertibleSheaf.pullback (F_fam.D.η τ)) L_S k
    dsimp only [mD, mC, G_dir, G_comp] at *
    change (InvertibleSheaf.pullback (F_fam.D.η τ)).map mU.inv ≫
        (α.hom.app (TauCeti.tensorPow L_S k) ≫
          (monoidalTensorPowIso (InvertibleSheaf.pullback (F_fam.D.η τ ≫ F_fam.p_U)) L_S k).hom) = _
    rw [hnat, ← Category.assoc]
    have hmc' : (monoidalTensorPowIso
          (InvertibleSheaf.pullback F_fam.p_U ⋙ InvertibleSheaf.pullback (F_fam.D.η τ)) L_S k).hom =
        (InvertibleSheaf.pullback (F_fam.D.η τ)).map mU.hom ≫ mτ.hom := hmc
    rw [hmc']
    have hid : (InvertibleSheaf.pullback (F_fam.D.η τ)).map mU.inv ≫
        (InvertibleSheaf.pullback (F_fam.D.η τ)).map mU.hom = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, mU.inv_hom_id, CategoryTheory.Functor.map_id]
    simp only [Category.assoc]
    rw [reassoc_of% hid]
  have hfull : (InvertibleSheaf.pullback (F_fam.D.η τ)).map mU.inv ≫
      α.hom.app (TauCeti.tensorPow L_S k) ≫
      (globalHodgeLinePowPullbackIso F_fam.S F_fam.A F_fam.g k ℂ p_τ).hom =
      mτ.hom ≫ (TauCeti.tensorPowMapIso (α.app L_S ≪≫
        globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ) k).hom := by
    dsimp only [globalHodgeLinePowPullbackIso, globalHodgeLinePow, Iso.trans_hom]
    change ((InvertibleSheaf.pullback (F_fam.D.η τ)).map mU.inv ≫
        α.hom.app (TauCeti.tensorPow L_S k) ≫ mD.hom) ≫
        (TauCeti.tensorPowMapIso (globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ) k).hom = _
    rw [hleft, Category.assoc]
    simp only [TauCeti.tensorPowMapIso_hom, ← TauCeti.tensorPowMap_comp, Iso.trans_hom, Iso.app_hom]
  let sec₀ : Γ(((InvertibleSheaf.pullback (F_fam.D.η τ)).obj
      (TauCeti.tensorPow ((InvertibleSheaf.pullback F_fam.p_U).obj L_S) k)).obj, ⊤) :=
    (F_fam.D.η τ).pullbackSectionsLE
      (TauCeti.tensorPow ((InvertibleSheaf.pullback F_fam.p_U).obj L_S) k).obj W_U ⊤ hle
      (sectionTensorPow ((InvertibleSheaf.pullback F_fam.p_U).obj L_S) k σ_U)
  have hsec := congrArg (fun f : (InvertibleSheaf.pullback (F_fam.D.η τ)).obj
      (TauCeti.tensorPow ((InvertibleSheaf.pullback F_fam.p_U).obj L_S) k) ⟶
      hodgeLinePow ℂ (F_fam.A.baseChange p_τ) F_fam.g k ↦ f.hom.app ⊤ sec₀) hfull
  have heq_sec : (((eqToIso (InvertibleSheaf.pullback_obj_obj p_τ
        (globalHodgeLinePow F_fam.S F_fam.A F_fam.g k)).symm ≪≫
        (SheafOfModules.isInvertible _).ι.mapIso
          (globalHodgeLinePowPullbackIso F_fam.S F_fam.A F_fam.g k ℂ p_τ)).hom.app ⊤)
      (((Scheme.Modules.pullbackComp (F_fam.D.η τ) F_fam.p_U).hom.app
        (globalHodgeLinePow F_fam.S F_fam.A F_fam.g k).obj).app ⊤
        (((Scheme.Modules.pullback (F_fam.D.η τ)).map mU.inv.hom).app ⊤ sec₀))) =
      ((TauCeti.tensorPowMapIso (α.app L_S ≪≫
        globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ) k).hom.hom.app ⊤)
        (mτ.hom.hom.app ⊤ sec₀) := by
    dsimp only [Iso.trans_hom, Functor.mapIso_hom, ObjectProperty.ι_map, eqToIso.hom]
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    erw [eqToHom_refl, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    have hsec' := hsec
    dsimp only [α, globalHodgeLinePow] at hsec' ⊢
    simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullback_map,
      InvertibleSheaf.pullbackComp_hom_app_hom, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply] at hsec'
    exact hsec'
  rw [show ((ConcreteCategory.hom ((eqToIso (InvertibleSheaf.pullback_obj_obj p_τ
        (globalHodgeLinePow F_fam.S F_fam.A F_fam.g k)).symm ≪≫
        (SheafOfModules.isInvertible _).ι.mapIso
          (globalHodgeLinePowPullbackIso F_fam.S F_fam.A F_fam.g k ℂ p_τ)).hom.app ⊤))
      (((Scheme.Modules.pullbackComp (F_fam.D.η τ) F_fam.p_U).hom.app
        (globalHodgeLinePow F_fam.S F_fam.A F_fam.g k).obj).app ⊤
        (((Scheme.Modules.pullback (F_fam.D.η τ)).map mU.inv.hom).app ⊤ sec₀))) =
      ((TauCeti.tensorPowMapIso (α.app L_S ≪≫
        globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ) k).hom.hom.app ⊤)
        (mτ.hom.hom.app ⊤ sec₀) from heq_sec]
  dsimp only [sec₀]
  rw [monoidalTensorPowIso_pullback_sectionTensorPow]
  let σ_τ : Γ(((InvertibleSheaf.pullback (F_fam.D.η τ)).obj
      ((InvertibleSheaf.pullback F_fam.p_U).obj L_S)).obj, ⊤) :=
    (F_fam.D.η τ).pullbackSectionsLE ((InvertibleSheaf.pullback F_fam.p_U).obj L_S).obj W_U ⊤ hle σ_U
  change hodgeLinePowComplexEval (F_fam.u τ) (F_fam.h0 τ) F_fam.g F_fam.hg k
      (((TauCeti.tensorPowMapIso (α.app L_S ≪≫
        globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ) k).hom.hom.app ⊤)
        (sectionTensorPow (G_comp.obj L_S) k σ_τ)) = _
  rw [tensorPowMapIso_hom_app_sectionTensorPow
    (α.app L_S ≪≫ globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ) k σ_τ]
  have hcomp_s : ((α.app L_S ≪≫ globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ).hom.hom.app ⊤) σ_τ =
      (globalHodgeLinePullbackModIso F_fam.S F_fam.A F_fam.g ℂ p_τ).hom.app ⊤
        (p_τ.pullbackSectionsLE L_S.obj V' ⊤ hle_S σ_S) := by
    have h1 : ((α.app L_S ≪≫ globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ).hom.hom.app ⊤)
          σ_τ =
        ((globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ).hom.hom.app ⊤)
          (((α.hom.app L_S).hom.app ⊤) σ_τ) := by
      simp only [Iso.trans_hom, Iso.app_hom, ObjectProperty.FullSubcategory.comp_hom,
        Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    have h3 : ((α.hom.app L_S).hom.app ⊤) σ_τ = p_τ.pullbackSectionsLE L_S.obj V' ⊤ hle_S σ_S :=
      invertible_pullbackComp_pullbackSectionsLE (F_fam.D.η τ) F_fam.p_U L_S hW_U hle hle_S σ_S
    have h2 : (globalHodgeLinePullbackModIso F_fam.S F_fam.A F_fam.g ℂ p_τ).hom.app ⊤
          (p_τ.pullbackSectionsLE L_S.obj V' ⊤ hle_S σ_S) =
        ((globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ).hom.hom.app ⊤)
          (p_τ.pullbackSectionsLE L_S.obj V' ⊤ hle_S σ_S) := by
      dsimp only [globalHodgeLinePullbackModIso]
      exact pullback_eqToIso_ι_mapIso_app p_τ L_S
        (globalHodgeLinePullbackIso F_fam.S F_fam.A F_fam.g ℂ p_τ) ⊤ _
    rw [h1, h3, ← h2]
  rw [hcomp_s]
  dsimp only [p_τ]
  exact hodgeLinePowComplexEval_sectionTensorPow F_fam.g F_fam.hg (F_fam.u τ) (F_fam.h0 τ) k
    ((globalHodgeLinePullbackModIso F_fam.S F_fam.A F_fam.g ℂ (F_fam.D.η τ ≫ F_fam.p_U)).hom.app ⊤
      ((F_fam.D.η τ ≫ F_fam.p_U).pullbackSectionsLE L_S.obj V' ⊤ hle_S σ_S))

end FiberEval

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
