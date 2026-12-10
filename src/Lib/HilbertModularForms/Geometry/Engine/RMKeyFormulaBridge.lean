module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugMinCompact
public import Lib.HilbertModularForms.Geometry.Engine.ProjSectionGlue
public import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactProps
public import Lib.HilbertModularForms.Geometry.Engine.RMModularSheafExtend
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.SpecialFiber.Components
import Lib.HilbertModularForms.Geometry.Engine.HyperplaneBundleBridge
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleMonoidal
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundlePullback
import Lib.HilbertModularForms.Geometry.Engine.ProjSpaceSymBridge
import Lib.HilbertModularForms.Geometry.Engine.UniversallyJapanesePID
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.CartierDivisor.Picard
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.SpecialFiber.Subscheme
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Cartier.Inverse
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Length

/-! # A5 Integral Key Formula, `p`-Torsion-Free Sections, and Modular Sheaf Package on `rmMinCompactAug` -/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Limits
  MonoidalCategory NumberField Order TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

/-! ### 1. `p`-torsion-freeness of global sections on integral schemes -/
section TorsionFreeSections

/-- On an integral scheme `Y`, multiplication by nonzero `r : Γ(Y, ⊤)` is injective on sections of any invertible sheaf `ℒ`. -/
theorem injective_app_globalSectionsSmul_of_isIntegral {Y : Scheme.{0}} [IsIntegral Y]
    (ℒ : InvertibleSheaf Y) {r : Γ(Y, ⊤)} (hr : r ≠ 0) (U : Y.Opens) :
    Function.Injective ((ℒ.obj.globalSectionsSmul r).app U) := by
  intro s₁ s₂ hs
  rw [Scheme.Modules.globalSectionsSmul_app, Scheme.Modules.smul_apply, Scheme.Modules.smul_apply] at hs
  choose V t hV using fun x : U ↦ ℒ.obj.exists_mem_trivialization (x : Y)
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨ℒ.obj.presheaf, ℒ.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat Y)
    (fun x : U ↦ U ⊓ V x) U (fun _ ↦ homOfLE inf_le_left)
    (fun y hy ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hy, hV ⟨y, hy⟩⟩) s₁ s₂ fun x ↦ ?_
  let W : Y.Opens := U ⊓ V x; have : Nonempty W := ⟨⟨x.1, x.2, hV x⟩⟩; have : IsDomain Γ(Y, W) := IsIntegral.component_integral W
  have hrW : Y.presheaf.map W.leTop.op r ≠ 0 := fun h0 ↦ hr (AlgebraicGeometry.map_injective_of_isIntegral Y W.leTop (h0.trans (map_zero _).symm))
  have hsW := congrArg (ℒ.obj.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op) hs
  rw [ℒ.obj.map_smul, ℒ.obj.map_smul, show Y.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op (Y.presheaf.map U.leTop.op r) =
      Y.presheaf.map W.leTop.op r by rw [← ConcreteCategory.comp_apply, ← Y.presheaf.map_comp]; rfl] at hsW
  let coord := trivializationCoordinate ℒ.obj (t x) (homOfLE (inf_le_right : W ≤ V x))
  apply coord.injective; have hc := congrArg coord hsW
  rw [LinearEquiv.map_smul, LinearEquiv.map_smul] at hc; exact mul_left_cancel₀ hrW hc

/-- On an integral scheme `Y`, multiplication by any nonzero `r : Γ(Y, ⊤)` is a monomorphism on `(TauCeti.tensorPow ℒ k).obj`. -/
theorem mono_globalSectionsSmul_of_isIntegral {Y : Scheme.{0}} [IsIntegral Y]
    (ℒ : InvertibleSheaf Y) (k : ℕ) {r : Γ(Y, ⊤)} (hr : r ≠ 0) :
    Mono ((TauCeti.tensorPow ℒ k).obj.globalSectionsSmul r) :=
  mono_globalSectionsSmul_of_app_injective (TauCeti.tensorPow ℒ k).obj r (injective_app_globalSectionsSmul_of_isIntegral (TauCeti.tensorPow ℒ k) hr)

/-- If `toBase : Y ⟶ Spec (.of O)` sends `genericPoint Y` to `genericPoint (Spec (.of O))`, then nonzero `a : O` pull back to nonzero `Γ(Y, ⊤)`. -/
theorem appTop_ΓSpecIso_inv_ne_zero_of_genericPoint_eq {O : Type} [CommRing O] [IsDomain O]
    {Y : Scheme.{0}} [IrreducibleSpace Y] (toBase : Y ⟶ Spec (.of O))
    (hη : toBase (genericPoint Y) = genericPoint (Spec (.of O))) {a : O} (ha : a ≠ 0) :
    toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv a) ≠ 0 := fun h0 ↦ by
  have hmem : genericPoint Y ∈ Y.basicOpen (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv a)) := by
    rw [← Scheme.preimage_basicOpen_top, Scheme.Hom.mem_preimage, AlgebraicGeometry.basicOpen_eq_of_affine,
      hη, genericPoint_eq_bot_of_affine]; exact fun h ↦ ha (Ideal.mem_bot.mp h)
  rw [h0, Scheme.basicOpen_zero] at hmem; exact hmem

/-- Over a domain `O` with `(p : O) ≠ 0`, any integral `Y` with `toBase (genericPoint Y) = η_O` has `p`-torsion-free sections. -/
theorem mono_globalSectionsSmul_natCast_of_genericPoint_eq {O : Type} [CommRing O] [IsDomain O]
    {Y : Scheme.{0}} [IsIntegral Y] (toBase : Y ⟶ Spec (.of O)) (hη : toBase (genericPoint Y) = genericPoint (Spec (.of O)))
    {p : ℕ} (hp : (p : O) ≠ 0) (ℒ : InvertibleSheaf Y) (k : ℕ) :
    Mono ((TauCeti.tensorPow ℒ k).obj.globalSectionsSmul (p : Γ(Y, ⊤))) :=
  mono_globalSectionsSmul_of_isIntegral ℒ k <| by
    rw [show (p : Γ(Y, ⊤)) = toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv (p : O)) by rw [map_natCast, map_natCast]]
    exact appTop_ΓSpecIso_inv_ne_zero_of_genericPoint_eq toBase hη hp

end TorsionFreeSections

/-! ### 2. Integral Key Formula over a DVR with irreducible/integral special fiber -/
section IntegralKeyFormula

/-- Irreducibility of `specialFiber O toBase` yields irreducibility of `toBase ⁻¹' {closedPoint O}`. -/
theorem isIrreducible_preimage_closedPoint_of_irreducibleSpace_specialFiber {O : Type} [CommRing O] [IsLocalRing O]
    {Y : Scheme.{0}} (toBase : Y ⟶ Spec (.of O)) [IrreducibleSpace (TauCeti.specialFiber O toBase).left] :
    IsIrreducible (toBase ⁻¹' {IsLocalRing.closedPoint O}) :=
  isIrreducible_iff_irreducibleSpace.mpr ((TauCeti.specialFiberHomeomorph O toBase).irreducibleSpace_iff.mp inferInstance)

/-- **Veronese reduction to exact `twistingSheaf 1`**: for closed `j : Y ⟶ ProjSpace T' ⨯ Spec O` and `a > 0`,
gives `j_Ver : Y ⟶ ProjSpace (Fin a → T') ⨯ Spec O` over `Spec O` with `j_Ver^* 𝒪(1) ≅ (j^* 𝒪(1))^{⊗ a}`. -/
theorem exists_veronese_closedImmersion_projSpace {O T' : Type} [CommRing O] [Finite T']
    {Y : Scheme.{0}} (j : Y ⟶ New.ProjSpace T' ⨯ Spec (.of O)) [IsClosedImmersion j] {a : ℕ} (ha : 0 < a) :
    ∃ j_Ver : Y ⟶ New.ProjSpace (Fin a → T') ⨯ Spec (.of O),
      IsClosedImmersion j_Ver ∧ j_Ver ≫ Limits.prod.snd = j ≫ Limits.prod.snd ∧
      Nonempty ((TauCeti.tensorPow ((InvertibleSheaf.pullback (j ≫ Limits.prod.fst)).obj (projSpaceTwistingSheafOne T')) a).obj ≅
        ((InvertibleSheaf.pullback (j_Ver ≫ Limits.prod.fst)).obj (projSpaceTwistingSheafOne (Fin a → T'))).obj) ∧
      Nonempty ((TauCeti.tensorPow ((InvertibleSheaf.pullback (j ≫ Limits.prod.fst)).obj (projSpaceTwistingSheafOne T')) a).obj ≅
        (Scheme.Modules.pullback (projSymImmersionExplicit O (Fin a → T') j_Ver)).obj
          (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule O ((Fin a → T') →₀ O)) 1)) := by
  obtain ⟨j_Ver, hj_cl, hj_snd, hj_pull⟩ :=
    (((New.isProjEmbedding_projSpace (κ := T') (S := Spec (.of O))).comp j).pow (Nat.ne_of_gt ha)).exists_isClosedImmersion
  have hcls : LineBundleClass.mk (TauCeti.tensorPow ((InvertibleSheaf.pullback (j ≫ Limits.prod.fst)).obj (projSpaceTwistingSheafOne T')) a) =
      LineBundleClass.mk ((InvertibleSheaf.pullback (j_Ver ≫ Limits.prod.fst)).obj (projSpaceTwistingSheafOne (Fin a → T'))) := by
    have hp := (congrArg lineBundleToClass hj_pull).symm
    rw [← newPicToLineBundleClass_picClass, New.LineBundle.picClass_pow, newPicToLineBundleClass_nsmul, newPicToLineBundleClass_picClass,
      lineBundleToClass_pull, lineBundleToClass_pull, lineBundleToClass_pull, lineBundleToClass_pull, lineBundleToClass_hyperplaneBundle,
      lineBundleToClass_hyperplaneBundle, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp] at hp
    simpa only [LineBundleClass.mk_tensorPow, LineBundleClass.pullback_mk] using hp
  obtain ⟨hiso⟩ := LineBundleClass.mk_eq_mk_iff.mp hcls
  exact ⟨j_Ver, hj_cl, hj_snd, ⟨hiso⟩, ⟨hiso ≪≫ (pullback_projSymImmersionExplicit_twistingSheaf_iso O (Fin a → T') j_Ver).some.symm⟩⟩

private lemma eqToIso_hom_ι {Y : Scheme.{0}} {A B : Y.Opens} (h : A = B) :
    (eqToIso (congrArg (fun W : Y.Opens ↦ (W : Scheme.{0})) h)).hom ≫ B.ι = A.ι := by subst h; simp

section DVR
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y] [IsIntegral Y]

omit [IsNormalScheme Y] in
private lemma exists_codimOne_specialFiber (toBase : Y ⟶ Spec (.of O))
    (hη : toBase (genericPoint Y) ≠ IsLocalRing.closedPoint O) [IrreducibleSpace (TauCeti.specialFiber O toBase).left] :
    ∃ ξ : CodimensionOnePoint Y, toBase ξ = IsLocalRing.closedPoint O := by
  obtain ⟨y₀, hy₀⟩ := (isIrreducible_preimage_closedPoint_of_irreducibleSpace_specialFiber toBase).nonempty
  obtain ⟨ξ₀, hξ₀, -⟩ := toBase.exists_maximal_base_eq_closedPoint_specializes (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hy₀
  obtain ⟨hm, hc⟩ := (toBase.maximal_base_eq_closedPoint_iff (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).mp hξ₀
  exact ⟨⟨ξ₀, hc⟩, hm⟩

/-- On a normal integral locally Noetherian scheme over a DVR `O` with uniformizer `ϖ`, reducedness of `specialFiber O toBase` gives `ord_ξ(ϖ) = 1`. -/
theorem ord_uniformizer_eq_one_of_isReduced_specialFiber {ϖ : O} (hϖ : IsLocalRing.maximalIdeal O = Ideal.span {ϖ})
    (toBase : Y ⟶ Spec (.of O)) (hη : toBase (genericPoint Y) ≠ IsLocalRing.closedPoint O)
    [IsReduced (TauCeti.specialFiber O toBase).left] (ξ : CodimensionOnePoint Y) (hξ : toBase ξ = IsLocalRing.closedPoint O) :
    Y.ord (Y.germToFunctionField ⊤ (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ))) ξ = 1 := by
  have hϖ0 := toBase.ne_zero_of_base_ne_closedPoint hη hϖ; have hϖm : ϖ ∈ IsLocalRing.maximalIdeal O := hϖ ▸ Ideal.mem_span_singleton_self ϖ
  set f : Γ(Y, ⊤) := toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ); have hf := toBase.appTop_ΓSpecIso_inv_ne_zero hη hϖm hϖ0
  have hiso := ObjectProperty.prop_iff_of_iso (IsReduced ·) (TauCeti.specialFiberIsoSubscheme O toBase)
  rw [hϖ, Ideal.map_span, Set.image_singleton, RingHom.comp_apply] at hiso
  have hrad := ((Scheme.IdealSheafData.isReduced_subscheme_ofIdealTop_span_singleton_iff f).mp (hiso.mp inferInstance)) (ξ : Y)
  have : IsDiscreteValuationRing (Y.presheaf.stalk (ξ : Y)) := IsNormalScheme.isDiscreteValuationRing_stalk (ξ : Y) ξ.property
  have : Ring.KrullDimLE 1 (Y.presheaf.stalk (ξ : Y)) := krullDimLE_of_coheight_le ξ.property.le
  have hb : Y.presheaf.germ ⊤ (ξ : Y) trivial f ≠ 0 := fun h0 ↦ hf (germ_injective_of_isIntegral Y ξ trivial (h0.trans (map_zero _).symm))
  have hle := TauCeti.Ring.squarefree_iff_ord_le_one.mp (hrad.squarefree hb)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hb))
  have hord_le : Y.ord (Y.germToFunctionField ⊤ f) ξ ≤ 1 := by
    rw [← Y.algebraMap_germ_eq_germToFunctionField (x := (ξ : Y)) trivial f, TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk ξ.property,
      ← hn, ENat.toNat_natCast]; rw [← hn] at hle; exact_mod_cast hle
  have hord_pos : 0 < Y.ord (Y.germToFunctionField ⊤ f) ξ := (toBase.ord_germToFunctionField_appTop_pos_iff hη hϖm hϖ0 ξ.property).mpr hξ; omega

/-- **Killing vertical divisors over an irreducible special fiber**: any invertible sheaf `N` trivial on `D = Y.basicOpen ϖ`
satisfies `N^{⊗ e} ≅ 𝒪_Y` for `e = ord_ξ(ϖ) > 0` (so `N ≅ 𝒪_Y` directly whenever `ord_ξ(ϖ) = 1`). -/
theorem nonempty_iso_unit_tensorPow_of_genericFiber_iso {ϖ : O} (hϖ_mem : ϖ ∈ IsLocalRing.maximalIdeal O) (hϖ_ne : ϖ ≠ 0)
    [CompactSpace Y] (toBase : Y ⟶ Spec (.of O)) (hη : toBase (genericPoint Y) ≠ IsLocalRing.closedPoint O)
    (hirr : IsIrreducible (toBase ⁻¹' {IsLocalRing.closedPoint O})) (ξ : CodimensionOnePoint Y) (hξ : toBase ξ = IsLocalRing.closedPoint O)
    (N : InvertibleSheaf Y) (hD : Nonempty (N.obj.restrict (Y.basicOpen (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ))).ι ≅
      𝟙_ (Y.basicOpen (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ))).toScheme.Modules)) :
    let e := (Y.ord (Y.germToFunctionField ⊤ (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ))) ξ).toNat
    0 < e ∧ Nonempty ((TauCeti.tensorPow N e).obj ≅ 𝟙_ Y.Modules) := by
  have : IsNoetherian Y := { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }
  set f : Γ(Y, ⊤) := toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ); let D : Y.Opens := Y.basicOpen f
  have hf_ne := toBase.appTop_ΓSpecIso_inv_ne_zero hη hϖ_mem hϖ_ne
  have he_int : 0 < Y.ord (Y.germToFunctionField ⊤ f) ξ := (toBase.ord_germToFunctionField_appTop_pos_iff hη hϖ_mem hϖ_ne ξ.property).mpr hξ
  set e : ℕ := (Y.ord (Y.germToFunctionField ⊤ f) ξ).toNat; have he_coe : (e : ℤ) = Y.ord (Y.germToFunctionField ⊤ f) ξ := Int.toNat_of_nonneg he_int.le
  refine ⟨by omega, ?_⟩; obtain ⟨eD⟩ := hD; have hηD : genericPoint Y ∈ D := Scheme.genericPoint_mem_basicOpen hf_ne
  have : Nonempty D := ⟨⟨genericPoint Y, hηD⟩⟩; have hD_dense : Dense (D : Set Y) := D.isOpen.dense ⟨genericPoint Y, hηD⟩
  let e_over : SheafOfModules.free (R := Y.ringCatSheaf.over D) PUnit ≅ N.obj.over D := TauCeti.SheafOfModules.freePUnitIsoUnit (Y.ringCatSheaf.over D) ≪≫
    (Scheme.Modules.overEquiv D).fullyFaithfulFunctor.preimageIso (eD.symm ≪≫ ((Scheme.Modules.overFunctorEquiv D).app N.obj).symm)
  obtain ⟨E, hE⟩ := N.obj.exists_cartierDivisor_restrict_eq e_over hD_dense
  let u := Scheme.Modules.trivializationGeneratorRationalUnit N.obj e_over hD_dense e_over
  let E' : Scheme.CartierDivisor Y := E + Scheme.principalCartierDivisor Y u
  have hEN : E'.toLineBundleClass = LineBundleClass.mk N := by
    rw [Scheme.CartierDivisor.toLineBundleClass_add, Scheme.CartierDivisor.toLineBundleClass_principalCartierDivisor, mul_one]
    exact Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff.mpr ⟨(Scheme.CartierDivisor.isoSheafOfRestrictEq hE).symm⟩
  have hED : E' |_ D = 0 :=
    (map_add ((Scheme.cartierDivisorSheaf Y).obj.map (homOfLE (le_top : D ≤ ⊤)).op).hom E _).trans <| by
      change (E |_ D) + ((Scheme.principalCartierDivisor Y u) |_ D) = 0
      rw [hE D e_over, Scheme.principalCartierDivisor_restrict, ← map_add, neg_add_cancel, map_zero]
  have hmemD : ∀ y : CodimensionOnePoint Y, y ≠ ξ → (y : Y) ∈ D := fun y hy ↦ by
    by_contra hyD; have hR := toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη
    obtain ⟨g, hg⟩ := QuasiSober.sober hirr ((isClosed_singleton_closedPoint O).preimage toBase.continuous)
    have hy1 := (toBase.base_eq_closedPoint_iff_mem_zeroLocus hϖ_mem hϖ_ne y).2 (by simpa [D, Scheme.zeroLocus_singleton] using hyD)
    have hmξ := (toBase.maximal_base_eq_closedPoint_iff hR hη).2 ⟨hξ, ξ.property⟩; have hmy := (toBase.maximal_base_eq_closedPoint_iff hR hη).2 ⟨hy1, y.property⟩
    exact hy <| Subtype.ext <| (Inseparable.eq (inseparable_iff_specializes_and.mpr ⟨hmy.2 hg.mem (hg.specializes hy1), hg.specializes hy1⟩)).trans
      (Inseparable.eq (inseparable_iff_specializes_and.mpr ⟨hmξ.2 hg.mem (hg.specializes hξ), hg.specializes hξ⟩)).symm
  let f_u : Y.functionFieldˣ := Units.mk0 (Y.germToFunctionField ⊤ f) ((map_ne_zero_iff _ (Y.germToFunctionField_injective ⊤)).mpr hf_ne); let c : ℤ := E'.orderAt ξ
  have hdiv : (e • E').toWeilDivisor = (Scheme.principalCartierDivisor Y (c • Additive.ofMul f_u).toMul).toWeilDivisor := by
    rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_nsmul, Scheme.CartierDivisor.toWeilDivisorHom_apply,
      Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor]
    refine WeilDivisor.ext fun y ↦ ?_
    change e • WeilDivisor.coeff E'.toWeilDivisor y = WeilDivisor.coeff ((WeilDivisor.OrderSystem.ofScheme Y).principalDivisor (c • Additive.ofMul f_u)) y
    rw [nsmul_eq_mul, Scheme.CartierDivisor.coeff_toWeilDivisor, WeilDivisor.OrderSystem.coeff_principalDivisor,
      WeilDivisor.OrderSystem.ofScheme_ord, map_zsmul, zsmul_eq_mul, SchemeWeilDivisor.orderAt_apply, toMul_ofMul]
    by_cases hy : y = ξ
    · subst hy; exact (mul_comm c (e : ℤ)).symm.trans (by simp [c, he_coe, f_u])
    · have hyD := hmemD y hy
      have hfD : Y.ord (Y.germToFunctionField ⊤ f) y = 0 := by
        rw [← TopCat.Presheaf.germ_res_apply Y.presheaf D.leTop (genericPoint Y) (Scheme.genericPoint_mem D) f]; exact Y.ord_of_isUnit (show IsUnit (Y.presheaf.map D.leTop.op f) from Y.toRingedSpace.isUnit_res_basicOpen f) hyD
      rw [Scheme.CartierDivisor.orderAt_eq_zero_of_restrict_eq_zero E' y D hyD hED, mul_zero, show (f_u : Y.functionField) = Y.germToFunctionField ⊤ f from rfl, hfD, mul_zero]
  have hcls : LineBundleClass.mk (TauCeti.tensorPow N e) = 1 := by
    have h0 := congrArg Scheme.CartierDivisor.toLineBundleClassHom (Scheme.CartierDivisor.toWeilDivisor_injective hdiv)
    rw [map_nsmul, Scheme.CartierDivisor.toLineBundleClassHom_apply, Scheme.CartierDivisor.toLineBundleClassHom_apply,
      hEN, Scheme.CartierDivisor.toLineBundleClass_principalCartierDivisor, ← ofMul_pow, ofMul_one] at h0
    rw [LineBundleClass.mk_tensorPow]; exact Additive.ofMul.injective h0
  exact LineBundleClass.mk_eq_one_iff.mp hcls

/-- Extending a global morphism of invertible sheaves across an irreducible special fiber via `extend_iso_across_irreducible_specialFiber`. -/
theorem isIso_of_genericFiber_and_irreducible_specialFiber {ϖ : O} (hϖ : IsLocalRing.maximalIdeal O = Ideal.span {ϖ})
    (toBase : Y ⟶ Spec (.of O)) (hη : toBase (genericPoint Y) ≠ IsLocalRing.closedPoint O)
    [IrreducibleSpace (TauCeti.specialFiber O toBase).left] (ℒ₁ ℒ₂ : InvertibleSheaf Y) (φ : ℒ₁.obj ⟶ ℒ₂.obj)
    (hgen : IsIso ((Scheme.Modules.restrictFunctor (Y.basicOpen (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ))).ι).map φ))
    (hξ : ∀ ξ : CodimensionOnePoint Y, toBase ξ = IsLocalRing.closedPoint O →
      IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (ξ : Y)).map φ.mapPresheaf)) : IsIso φ := by
  obtain ⟨ξ, hξm⟩ := exists_codimOne_specialFiber toBase hη
  exact extend_iso_across_irreducible_specialFiber (hϖ ▸ Ideal.mem_span_singleton_self ϖ) (toBase.ne_zero_of_base_ne_closedPoint hη hϖ)
    toBase hη (isIrreducible_preimage_closedPoint_of_irreducibleSpace_specialFiber toBase) ξ hξm ξ.property ℒ₁ ℒ₂ φ hgen (hξ ξ hξm)

/-- Extending an isomorphism of invertible sheaves from `U_K = U.ι ⁻¹ᵁ D` across a codim-`≥ 2` complement `Y \ U` and an integral special fiber `Y_k`. -/
theorem nonempty_iso_of_genericFiber_open_iso_of_codimTwo {ϖ : O} (hϖ : IsLocalRing.maximalIdeal O = Ideal.span {ϖ})
    [CompactSpace Y] (toBase : Y ⟶ Spec (.of O)) (hη : toBase (genericPoint Y) ≠ IsLocalRing.closedPoint O)
    [IsIntegral (TauCeti.specialFiber O toBase).left] (U : Y.Opens) (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) (ℒ₁ ℒ₂ : InvertibleSheaf Y)
    (hUK : Nonempty (((InvertibleSheaf.pullback U.ι).obj ℒ₁).obj.restrict (U.ι ⁻¹ᵁ Y.basicOpen (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ))).ι ≅
      ((InvertibleSheaf.pullback U.ι).obj ℒ₂).obj.restrict (U.ι ⁻¹ᵁ Y.basicOpen (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ))).ι)) :
    Nonempty (ℒ₁.obj ≅ ℒ₂.obj) := by
  let D : Y.Opens := Y.basicOpen (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ)); obtain ⟨ξ, hξ_mem⟩ := exists_codimOne_specialFiber toBase hη
  let N : InvertibleSheaf Y := InvertibleSheaf.tensorProduct ℒ₁ (InvertibleSheaf.dual ℒ₂)
  let U_K : U.toScheme.Opens := U.ι ⁻¹ᵁ D; let U_D : D.toScheme.Opens := D.ι ⁻¹ᵁ U
  have himg : D.ι ''ᵁ U_D = U.ι ''ᵁ U_K := by rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, inf_comm]
  let eK : U_D.toScheme ≅ U_K.toScheme := (D.ι.isoImage U_D) ≪≫ eqToIso (congrArg (fun W : Y.Opens ↦ (W : Scheme.{0})) himg) ≪≫ (U.ι.isoImage U_K).symm
  have heK_comp : eK.hom ≫ U_K.ι ≫ U.ι = U_D.ι ≫ D.ι := by
    rw [show eK.hom ≫ U_K.ι ≫ U.ι = (D.ι.isoImage U_D).hom ≫ (eqToIso (congrArg (fun W : Y.Opens ↦ (W : Scheme.{0})) himg)).hom ≫
      ((U.ι.isoImage U_K).inv ≫ U_K.ι ≫ U.ι) by simp [eK], U.ι.isoImage_inv_ι U_K, eqToIso_hom_ι himg, ← D.ι.isoImage_inv_ι U_D, Iso.hom_inv_id_assoc]
  have hcodimD : ∀ x ∉ U_D.ι.opensRange, 2 ≤ Order.coheight x := fun x hx ↦ by
    rw [← coheight_eq_of_isOpenImmersion D.ι]; exact hcodim (D.ι x) fun hmem ↦ hx (by rw [Scheme.Opens.opensRange_ι]; exact hmem)
  have : IsLocallyNoetherian D.toScheme := isLocallyNoetherian_of_isOpenImmersion D.ι; have : IsNormalScheme D.toScheme := IsNormalScheme.opens D; obtain ⟨eUK⟩ := hUK
  have hIsoD : Nonempty (((InvertibleSheaf.pullback D.ι).obj ℒ₁).obj ≅ ((InvertibleSheaf.pullback D.ι).obj ℒ₂).obj) := by
    refine hartogs_extend_iso_invertible ((InvertibleSheaf.pullback D.ι).obj ℒ₁) ((InvertibleSheaf.pullback D.ι).obj ℒ₂) U_D.ι hcodimD ?_
    let φ (L : InvertibleSheaf Y) : ((InvertibleSheaf.pullback D.ι).obj L).obj.restrict U_D.ι ≅ (((InvertibleSheaf.pullback U.ι).obj L).obj.restrict U_K.ι).restrict eK.hom :=
      (Scheme.Modules.restrictFunctor U_D.ι).mapIso ((Scheme.Modules.restrictFunctorIsoPullback D.ι).symm.app L.obj) ≪≫
        (Scheme.Modules.restrictFunctorComp U_D.ι D.ι).symm.app L.obj ≪≫ (Scheme.Modules.restrictFunctorCongr heK_comp.symm).app L.obj ≪≫
        (Scheme.Modules.restrictFunctorComp eK.hom (U_K.ι ≫ U.ι)).app L.obj ≪≫ (Scheme.Modules.restrictFunctor eK.hom).mapIso
          ((Scheme.Modules.restrictFunctorComp U_K.ι U.ι).app L.obj ≪≫ (Scheme.Modules.restrictFunctor U_K.ι).mapIso ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app L.obj))
    exact φ ℒ₁ ≪≫ (Scheme.Modules.restrictFunctor eK.hom).mapIso eUK ≪≫ (φ ℒ₂).symm
  have hND : Nonempty (N.obj.restrict D.ι ≅ 𝟙_ D.toScheme.Modules) := by
    have h1 : LineBundleClass.mk ((InvertibleSheaf.pullback D.ι).obj N) = 1 := by
      rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, LineBundleClass.pullback_mul,
        LineBundleClass.pullback_inv, LineBundleClass.pullback_mk, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff.mpr hIsoD, mul_inv_cancel]
    exact ⟨(Scheme.Modules.restrictFunctorIsoPullback D.ι).app N.obj ≪≫ (LineBundleClass.mk_eq_one_iff.mp h1).some⟩
  obtain ⟨_, ⟨eN1⟩⟩ := nonempty_iso_unit_tensorPow_of_genericFiber_iso (hϖ ▸ Ideal.mem_span_singleton_self ϖ) (toBase.ne_zero_of_base_ne_closedPoint hη hϖ)
    toBase hη (isIrreducible_preimage_closedPoint_of_irreducibleSpace_specialFiber toBase) ξ hξ_mem N hND
  have hN1 : LineBundleClass.mk N = 1 := by
    have hpow := LineBundleClass.mk_eq_one_iff.mpr ⟨eN1⟩; rw [LineBundleClass.mk_tensorPow, ord_uniformizer_eq_one_of_isReduced_specialFiber hϖ toBase hη ξ hξ_mem] at hpow; simpa using hpow
  rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, mul_inv_eq_one] at hN1; exact LineBundleClass.mk_eq_mk_iff.mp hN1

/-- **Integral Key Formula & Ampleness Package** on a normal proper minimal compactification over a DVR with integral special fiber. -/
theorem exists_integral_keyFormula_and_ample_on_minCompact {ϖ : O} (hϖ : IsLocalRing.maximalIdeal O = Ideal.span {ϖ})
    (toBase : Y ⟶ Spec (.of O)) [IsProper toBase] (hη : toBase (genericPoint Y) ≠ IsLocalRing.closedPoint O)
    [IsIntegral (TauCeti.specialFiber O toBase).left] (U : Y.Opens) (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) (ω_U : InvertibleSheaf U.toScheme)
    (htriv : ∀ c ∉ U, ∃ W : Y.Opens, c ∈ W ∧ Nonempty (((InvertibleSheaf.pullback (U.ι ⁻¹ᵁ W).ι).obj ω_U).obj ≅ 𝟙_ (U.ι ⁻¹ᵁ W).toScheme.Modules))
    (L_Y : InvertibleSheaf Y) (hL_ample : (LineBundleClass.mk L_Y).IsAmple) {m a : ℕ} (hm : 0 < m) (ha : 0 < a)
    (hgen : Nonempty ((TauCeti.tensorPow ω_U m).obj.restrict (U.ι ⁻¹ᵁ Y.basicOpen (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ))).ι ≅
      ((InvertibleSheaf.pullback U.ι).obj (TauCeti.tensorPow L_Y a)).obj.restrict (U.ι ⁻¹ᵁ Y.basicOpen (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ))).ι))
    {T' : Type} [Finite T'] {d : ℕ} (_hd : 0 < d) (j : Y ⟶ New.ProjSpace T' ⨯ Spec (.of O)) [IsClosedImmersion j] (hj_snd : j ≫ Limits.prod.snd = toBase)
    (hLd : Nonempty ((TauCeti.tensorPow L_Y d).obj ≅ ((InvertibleSheaf.pullback (j ≫ Limits.prod.fst)).obj (projSpaceTwistingSheafOne T')).obj)) :
    let ω_Y := invertibleExtensionOfLocallyTrivial U hcodim ω_U htriv
    Nonempty (((InvertibleSheaf.pullback U.ι).obj ω_Y).obj ≅ ω_U.obj) ∧
    (∀ k : ℕ, letI : Module Γ(Y, ⊤) Γ((TauCeti.tensorPow ω_U k).obj, ⊤) := Module.compHom _ U.ι.appTop.hom
      Nonempty (Γ((TauCeti.tensorPow ω_Y k).obj, ⊤) ≃ₗ[Γ(Y, ⊤)] Γ((TauCeti.tensorPow ω_U k).obj, ⊤))) ∧
    Nonempty ((TauCeti.tensorPow ω_Y m).obj ≅ (TauCeti.tensorPow L_Y a).obj) ∧ (LineBundleClass.mk ω_Y).IsAmple ∧
    (a = 1 → Nonempty ((TauCeti.tensorPow (TauCeti.tensorPow ω_Y m) d).obj ≅
      (Scheme.Modules.pullback (projSymImmersionExplicit O T' j)).obj (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule O (T' →₀ O)) 1))) ∧
    (∃ j_Ver : Y ⟶ New.ProjSpace (Fin a → T') ⨯ Spec (.of O), IsClosedImmersion j_Ver ∧ j_Ver ≫ Limits.prod.snd = toBase ∧
      Nonempty ((TauCeti.tensorPow (TauCeti.tensorPow ω_Y m) d).obj ≅
        (Scheme.Modules.pullback (projSymImmersionExplicit O (Fin a → T') j_Ver)).obj (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule O ((Fin a → T') →₀ O)) 1))) ∧
    (∀ {Z_O Z_R : Scheme.{0}} (iBdry : Z_O ⟶ Y), IsFinite (iBdry ≫ toBase) → ∀ (g : Z_R ⟶ Z_O),
      Nonempty ((InvertibleSheaf.pullback (g ≫ iBdry)).obj (TauCeti.tensorPow ω_Y m) ≅ InvertibleSheaf.trivial Z_R)) := by
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace toBase; let ω_Y := invertibleExtensionOfLocallyTrivial U hcodim ω_U htriv
  obtain ⟨ePull⟩ := tensorPow_invertibleExtension_iso U hcodim ω_U htriv m; obtain ⟨eGen⟩ := hgen
  let UK := U.ι ⁻¹ᵁ Y.basicOpen (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ))
  have hkey := nonempty_iso_of_genericFiber_open_iso_of_codimTwo hϖ toBase hη U hcodim (TauCeti.tensorPow ω_Y m) (TauCeti.tensorPow L_Y a) ⟨(Scheme.Modules.restrictFunctor UK.ι).mapIso ePull ≪≫ eGen⟩
  have hmk : LineBundleClass.mk ω_Y ^ m = LineBundleClass.mk L_Y ^ a := by rw [← LineBundleClass.mk_tensorPow, ← LineBundleClass.mk_tensorPow]; exact LineBundleClass.mk_eq_mk_iff.mpr hkey
  have hLd_cls : LineBundleClass.mk L_Y ^ d = LineBundleClass.mk ((InvertibleSheaf.pullback (j ≫ Limits.prod.fst)).obj (projSpaceTwistingSheafOne T')) := by
    rw [← LineBundleClass.mk_tensorPow]; exact LineBundleClass.mk_eq_mk_iff.mpr hLd
  obtain ⟨j_Ver, hjV_cl, hjV_snd, _, ⟨hjV_sym⟩⟩ := exists_veronese_closedImmersion_projSpace j ha
  refine ⟨pullback_invertibleExtension_iso U hcodim ω_U htriv, fun k ↦ ⟨globalSections_invertibleExtension_equiv U hcodim ω_U htriv k⟩, hkey,
    (isAmple_and_extend_pow_iso_of_codimTwo U hcodim ω_Y L_Y hm ha ⟨(Scheme.Modules.pullback U.ι).mapIso hkey.some⟩ hL_ample).2.1,
    fun ha1 ↦ ?_, ⟨j_Ver, hjV_cl, hjV_snd.trans hj_snd, ?_⟩, fun iBdry _ g ↦ ?_⟩
  · subst ha1; have hcls : LineBundleClass.mk (TauCeti.tensorPow (TauCeti.tensorPow ω_Y m) d) = LineBundleClass.mk ((InvertibleSheaf.pullback (j ≫ Limits.prod.fst)).obj (projSpaceTwistingSheafOne T')) := by
      rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow, hmk, pow_one, hLd_cls]
    exact ⟨(LineBundleClass.mk_eq_mk_iff.mp hcls).some ≪≫ (pullback_projSymImmersionExplicit_twistingSheaf_iso O T' j).some.symm⟩
  · have hcls : LineBundleClass.mk (TauCeti.tensorPow (TauCeti.tensorPow ω_Y m) d) = LineBundleClass.mk (TauCeti.tensorPow ((InvertibleSheaf.pullback (j ≫ Limits.prod.fst)).obj (projSpaceTwistingSheafOne T')) a) := by
      rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow, hmk, ← pow_mul, mul_comm a d, pow_mul, hLd_cls, LineBundleClass.mk_tensorPow]
    exact ⟨(LineBundleClass.mk_eq_mk_iff.mp hcls).some ≪≫ hjV_sym⟩
  · have hpb : LineBundleClass.mk ((InvertibleSheaf.pullback (g ≫ iBdry)).obj (TauCeti.tensorPow ω_Y m)) = LineBundleClass.mk ((InvertibleSheaf.pullback g).obj ((InvertibleSheaf.pullback iBdry).obj (TauCeti.tensorPow ω_Y m))) := by
      rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_comp, LineBundleClass.pullback_mk, LineBundleClass.pullback_mk]
    exact ⟨ObjectProperty.isoMk _ (LineBundleClass.mk_eq_mk_iff.mp hpb).some ≪≫ (nonempty_pullback_invertibleSheaf_iso_trivial_of_baseChange (iBdry ≫ toBase) ((InvertibleSheaf.pullback iBdry).obj (TauCeti.tensorPow ω_Y m)) g).some⟩

end DVR
end IntegralKeyFormula

/-! ### 3. Instantiation on `rmMinCompactAug X C_aug` (`RMAugA5Package`) -/
section AugMinCompactKeyFormula

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}

/-- Canonical abelian open `ν_aug⁻¹(C0 \ cusps)` inside `rmMinCompactAug X C_aug`. -/
abbrev rmMinCompactAugOpen (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    (rmMinCompactAug X C_aug).Opens := rmMinCompactAugToNull X C_aug ⁻¹ᵁ rmAugCuspLocusCompl C0

/-- Structure morphism `rmMinCompactAug X C_aug ⟶ Spec O`. -/
abbrev rmMinCompactAugBase (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    rmMinCompactAug X C_aug ⟶ Spec (.of O) := rmMinCompactAugToNull X C_aug ≫ C0.scheme.hom

/-- Ample theta-null line bundle `ν_aug^* (C0.proj^* 𝒪(1))` on `rmMinCompactAug X C_aug`. -/
abbrev rmMinCompactAugThetaLine (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    InvertibleSheaf (rmMinCompactAug X C_aug) :=
  (InvertibleSheaf.pullback (rmMinCompactAugToNull X C_aug ≫ (C0.proj ()).left ≫ Limits.prod.fst)).obj (projSpaceTwistingSheafOne _)

/-- Complete A5 modular-sheaf & integral key-formula package on `Y = rmMinCompactAug X C_aug`. -/
structure RMAugA5Package (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (ω_U : InvertibleSheaf (rmMinCompactAugOpen X C_aug).toScheme) (m a : ℕ) : Type 1 where
  ω_Y : InvertibleSheaf (rmMinCompactAug X C_aug)
  j_ab : X.U_ab.toScheme ⟶ rmMinCompactAug X C_aug
  [instOpenJAb : IsOpenImmersion j_ab]
  hj_ab_comp : j_ab ≫ rmMinCompactAugToNull X C_aug = rmAugNullMapToC0 X C0
  hj_ab_range : Set.range j_ab = (rmMinCompactAugOpen X C_aug : Set (rmMinCompactAug X C_aug))
  T_ver : Type
  [instFiniteTVer : Finite T_ver]
  d : ℕ
  hd : 0 < d
  j_ver : rmMinCompactAug X C_aug ⟶ New.ProjSpace T_ver ⨯ Spec (.of O)
  [instClosedJVer : IsClosedImmersion j_ver]
  hj_ver_snd : j_ver ≫ Limits.prod.snd = rmMinCompactAugBase X C_aug
  hω_pull : Nonempty (((InvertibleSheaf.pullback (rmMinCompactAugOpen X C_aug).ι).obj ω_Y).obj ≅ ω_U.obj)
  hω_sections : ∀ k : ℕ,
    letI : Module Γ(rmMinCompactAug X C_aug, ⊤) Γ((TauCeti.tensorPow ω_U k).obj, ⊤) :=
      Module.compHom _ (rmMinCompactAugOpen X C_aug).ι.appTop.hom
    Nonempty (Γ((TauCeti.tensorPow ω_Y k).obj, ⊤) ≃ₗ[Γ(rmMinCompactAug X C_aug, ⊤)] Γ((TauCeti.tensorPow ω_U k).obj, ⊤))
  hω_key : Nonempty ((TauCeti.tensorPow ω_Y m).obj ≅ (TauCeti.tensorPow (rmMinCompactAugThetaLine X C_aug) a).obj)
  hω_ample : (LineBundleClass.mk ω_Y).IsAmple
  hω_projSym : Nonempty ((TauCeti.tensorPow (TauCeti.tensorPow ω_Y m) d).obj ≅
    (Scheme.Modules.pullback (projSymImmersionExplicit O T_ver j_ver)).obj (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule O (T_ver →₀ O)) 1))
  hMonoP : ∀ (p : ℕ), p ≠ 0 → ∀ k : ℕ, Mono ((TauCeti.tensorPow ω_Y k).obj.globalSectionsSmul (p : Γ(rmMinCompactAug X C_aug, ⊤)))
  hBdryTriv : ∀ {Z_O Z_R : Scheme.{0}} (iBdry : Z_O ⟶ rmMinCompactAug X C_aug), IsFinite (iBdry ≫ rmMinCompactAugBase X C_aug) →
    ∀ (g : Z_R ⟶ Z_O), Nonempty ((InvertibleSheaf.pullback (g ≫ iBdry)).obj (TauCeti.tensorPow ω_Y m) ≅ InvertibleSheaf.trivial Z_R)

attribute [instance] RMAugA5Package.instOpenJAb RMAugA5Package.instFiniteTVer RMAugA5Package.instClosedJVer

/-- Constructs `RMAugA5Package` on `rmMinCompactAug X C_aug`. -/
theorem exists_rmAugA5Package [IsDiscreteValuationRing O] (hιO : Function.Injective ιO) (hg : 2 ≤ Module.finrank ℚ F)
    {ϖ : O} (hϖ : IsLocalRing.maximalIdeal O = Ideal.span {ϖ}) (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) [IsNormalScheme X.U_ab.toScheme] (hA3 : RMBadReductionCuspAug X C_aug)
    [IsIntegral (TauCeti.specialFiber O (rmMinCompactAugBase X C_aug)).left]
    (ω_U : InvertibleSheaf (rmMinCompactAugOpen X C_aug).toScheme)
    (htriv : ∀ c ∉ rmMinCompactAugOpen X C_aug, ∃ W : (rmMinCompactAug X C_aug).Opens, c ∈ W ∧
      Nonempty (((InvertibleSheaf.pullback ((rmMinCompactAugOpen X C_aug).ι ⁻¹ᵁ W).ι).obj ω_U).obj ≅ 𝟙_ ((rmMinCompactAugOpen X C_aug).ι ⁻¹ᵁ W).toScheme.Modules))
    {m a : ℕ} (hm : 0 < m) (ha : 0 < a)
    (hgen : Nonempty ((TauCeti.tensorPow ω_U m).obj.restrict
      ((rmMinCompactAugOpen X C_aug).ι ⁻¹ᵁ (rmMinCompactAug X C_aug).basicOpen ((rmMinCompactAugBase X C_aug).appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ))).ι ≅
      ((InvertibleSheaf.pullback (rmMinCompactAugOpen X C_aug).ι).obj (TauCeti.tensorPow (rmMinCompactAugThetaLine X C_aug) a)).obj.restrict
      ((rmMinCompactAugOpen X C_aug).ι ⁻¹ᵁ (rmMinCompactAug X C_aug).basicOpen ((rmMinCompactAugBase X C_aug).appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ))).ι)) :
    Nonempty (RMAugA5Package X C_aug ω_U m a) := by
  have : CharZero O := ⟨fun k l h ↦ Nat.cast_injective (R := ℂ) (by simpa [map_natCast] using congrArg ιO h)⟩; have : TauCeti.Ring.IsUniversallyJapanese O := isUniversallyJapanese_of_pid_charZero O
  let Y := rmMinCompactAug X C_aug; let toBase := rmMinCompactAugBase X C_aug; let U := rmMinCompactAugOpen X C_aug; let L_Y := rmMinCompactAugThetaLine X C_aug
  have : IsNormalScheme Y := isNormalScheme_rmMinCompactAug X C_aug; have : AlgebraicGeometry.IsIntegral Y := isIntegral_rmMinCompactAug X C_aug
  have hfp := isFinite_and_isProper_rmMinCompactAug X C_aug hA3; have : IsFinite (rmMinCompactAugToNull X C_aug) := hfp.1; have : IsProper toBase := hfp.2
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian toBase
  have : IsDominant toBase := by
    have : IsDominant (rmMinCompactAugToNull X C_aug) := (rmAugMinCompactData X C_aug).isDominant_toLo
    have h_inj : IsDominant (Spec.map (CommRingCat.ofHom ιO)) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr (by simp [(RingHom.injective_iff_ker_eq_bot _).mp hιO])⟩
    let g0 := rmAugEtaU X C_aug X.τ₀ ≫ (rmAugOpenAbelianLocus X C_aug).ι ≫ (rmAugProjNull C_aug).left
    have h_comp : g0 ≫ C0.scheme.hom = Spec.map (CommRingCat.ofHom ιO) := by dsimp only [g0]; rw [Category.assoc, Category.assoc, Over.w (rmAugProjNull C_aug), ← Category.assoc, rmAugEtaU_comp_ι, (C_aug.point X.τ₀).w]; rfl
    have : IsDominant (g0 ≫ C0.scheme.hom) := by rw [h_comp]; exact h_inj
    have : IsDominant C0.scheme.hom := IsDominant.of_comp g0 C0.scheme.hom
    exact ⟨(IsDominant.denseRange (f := C0.scheme.hom)).comp (IsDominant.denseRange (f := rmMinCompactAugToNull X C_aug)) C0.scheme.hom.continuous⟩
  have hη_eq : toBase (genericPoint Y) = genericPoint (Spec (.of O)) := toBase.genericPoint_eq_of_isDominant
  have hη : toBase (genericPoint Y) ≠ IsLocalRing.closedPoint O := by rw [hη_eq, genericPoint_eq_bot_of_affine]; intro h; exact IsDiscreteValuationRing.not_a_field O (congrArg PrimeSpectrum.asIdeal h).symm
  have hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x := fun _ hx ↦ two_le_coheight_rmMinCompactAug_boundary hιO hg X C_aug hA3 (not_not.mp hx)
  obtain ⟨T', _, d, hd, j, hj_cl, hj_snd, hLd, hLd_sym⟩ := exists_projSpace_closedImmersion_rmMinCompactAug X C_aug hA3
  have hL_ample : (LineBundleClass.mk L_Y).IsAmple := by
    have heq : LineBundleClass.mk (TauCeti.tensorPow L_Y d) = LineBundleClass.mk ((InvertibleSheaf.pullback (projSymImmersionExplicit O T' j)).obj
        ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule O (T' →₀ O)) 1, inferInstance⟩) := LineBundleClass.mk_eq_mk_iff.mpr hLd_sym
    exact LineBundleClass.IsAmple.of_pow hd (by rw [← LineBundleClass.mk_tensorPow, heq]; exact isAmple_pullback_twistingSheaf_of_closedImmersion O (T' →₀ O) (projSymImmersionExplicit O T' j))
  obtain ⟨hω_pull, hω_sec, hω_key, hω_amp, _, ⟨j_Ver, hjV_cl, hjV_snd, hω_sym⟩, hBdry⟩ :=
    exists_integral_keyFormula_and_ample_on_minCompact hϖ toBase hη U hcodim ω_U htriv L_Y hL_ample hm ha hgen hd j hj_snd hLd
  obtain ⟨j_ab, hj_ab_op, hj_ab_comp, hj_ab_rng⟩ := exists_openImmersion_rmMinCompactAug_of_isNormalScheme X C_aug hA3; have := hj_ab_op; have := hjV_cl
  exact ⟨{ ω_Y := invertibleExtensionOfLocallyTrivial U hcodim ω_U htriv, j_ab := j_ab, hj_ab_comp := hj_ab_comp, hj_ab_range := hj_ab_rng,
           T_ver := Fin a → T', d := d, hd := hd, j_ver := j_Ver, hj_ver_snd := hjV_snd, hω_pull := hω_pull, hω_sections := hω_sec,
           hω_key := hω_key, hω_ample := hω_amp, hω_projSym := hω_sym,
           hMonoP := fun p hp k ↦ mono_globalSectionsSmul_natCast_of_genericPoint_eq toBase hη_eq (Nat.cast_ne_zero.mpr hp) _ k, hBdryTriv := hBdry }⟩

end AugMinCompactKeyFormula
end Lib.HilbertModularForms.Geometry.Engine
