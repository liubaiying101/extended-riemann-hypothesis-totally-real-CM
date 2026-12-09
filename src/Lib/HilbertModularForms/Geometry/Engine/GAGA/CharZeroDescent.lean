module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugMinCompact
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.Interface
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import Lib.HilbertModularForms.Geometry.Engine.HyperplaneBundleBridge
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleMonoidal
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundlePullback
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Integral `L₀^{⊗ (4·2^g)} ≅ L_Y|_U` and Char-0 Field-Extension Descent (`ℂ → K`)

Proves:
1. `isoUnit_of_nonvanishingLocus_eq_top`: any invertible sheaf with a nowhere-vanishing global
   section is isomorphic to `𝟙_ Z.Modules`.
2. `nonempty_iso_trivial_of_fieldBaseChange` & `nonempty_iso_of_fieldBaseChange`: flat base-change
   descent for invertible sheaves along any field extension `K →+* L` on a qcqs `K`-scheme `X`
   with `H⁰(X_L, 𝒪) = L`: `g^* ℒ₁ ≅ g^* ℒ₂ ⟹ ℒ₁ ≅ ℒ₂`.
3. `halfTheta_pow_iso_thetaLine`: unconditional integral identification
   `L₀^{⊗ (4·2^g)} ≅ L_Y|_U` on `augMinCompactOpen X C_aug` over any Noetherian universally
   Japanese domain `O` (no `IsDiscreteValuationRing O` or `IsNormalScheme X.U_ab`).
4. `charZeroKeyFormulaPkg_of_hodgeKey`: assembles `CharZeroKeyFormulaPkg X C_aug hA3` from any
   positive-exponent generic-fiber Hodge-theta comparison.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine.GAGA

section FieldBaseChangeDescent

/-- Any invertible sheaf `N` admitting a global section with `nonvanishingLocus s = ⊤` is
isomorphic to the structure sheaf `𝟙_ Z.Modules`. -/
theorem isoUnit_of_nonvanishingLocus_eq_top {Z : Scheme.{0}} (N : InvertibleSheaf Z)
    {s : Γ(N.obj, ⊤)} (hs : N.obj.nonvanishingLocus s = ⊤) :
    Nonempty (N.obj ≅ 𝟙_ Z.Modules) := by
  let f (V : Z.Opens) : Γ(Z, V) →+ Γ(N.obj, V) :=
    { toFun := fun r ↦ r • N.obj.presheaf.map V.leTop.op s
      map_zero' := zero_smul _ _
      map_add' := fun a b ↦ add_smul a b _ }
  let φ : SheafOfModules.unit Z.ringCatSheaf ⟶ N.obj := ⟨PresheafOfModules.homMk
    { app := fun V ↦ AddCommGrpCat.ofHom (f V.unop)
      naturality := fun {U V} i ↦ by
        cases U with | op U => cases V with | op V =>
        ext r
        have h1 := N.obj.map_smul i.unop (show Γ(Z, U) from r) (N.obj.presheaf.map U.leTop.op s)
        have h2 : N.obj.presheaf.map i.unop.op (N.obj.presheaf.map U.leTop.op s) =
            N.obj.presheaf.map V.leTop.op s := by
          rw [← ConcreteCategory.comp_apply, ← N.obj.presheaf.map_comp, ← op_comp,
            Subsingleton.elim (i.unop ≫ U.leTop) V.leTop]
        rw [h2] at h1; exact h1.symm }
    (fun V r x ↦ by
      cases V with | op V =>
      change ((show Γ(Z, V) from r) * (show Γ(Z, V) from x)) • N.obj.presheaf.map V.leTop.op s =
        (show Γ(Z, V) from r) • ((show Γ(Z, V) from x) • N.obj.presheaf.map V.leTop.op s)
      exact mul_smul _ _ _)⟩
  have : IsIso φ := Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun V ↦
    (ConcreteCategory.isIso_iff_bijective _).2 <|
      (Scheme.Modules.le_nonvanishingLocus_iff s (𝟙 ⊤)).mp (le_of_eq hs.symm) V V.leTop
  exact ⟨(asIso φ).symm⟩

private lemma one_tmul_ne_zero_of_field {K L M : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup M] [Module K M] {s : M} (hs : s ≠ 0) : (1 : L) ⊗ₜ[K] s ≠ 0 := by
  have hinj : Function.Injective (Algebra.linearMap K L) := (algebraMap K L).injective
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K L)
    (LinearMap.ker_eq_bot.mpr hinj)
  have hφ1 : φ 1 = 1 := by
    have := LinearMap.congr_fun hφ 1
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, Algebra.linearMap_apply, map_one] using this
  intro h0
  have hval := congrArg (fun z : L ⊗[K] M ↦ (TensorProduct.lid K M) (φ.rTensor M z)) h0
  simp only [map_zero, LinearMap.rTensor_tmul, hφ1, TensorProduct.lid_tmul, one_smul] at hval
  exact hs hval

/-- **Field-extension flat base-change descent for triviality of invertible sheaves:**
for a field extension `K → L`, a qcqs `K`-scheme `X`, and `Y = X ×_{Spec K} Spec L` with
`algebraMap L Γ(Y, ⊤)` surjective (`H⁰(Y, 𝒪_Y) = L`), any invertible sheaf `M` on `X` whose
pullback to `Y` is trivial is already trivial on `X`. -/
theorem nonempty_iso_trivial_of_fieldBaseChange {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]
    [X.Over (Spec (.of K))] [Y.Over (Spec (.of L))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (hH0 : letI : Algebra L Γ(Y, ⊤) :=
        ((Y.baseRingToStructurePresheaf L).app (op ⊤)).hom.toAlgebra
      Function.Surjective (algebraMap L Γ(Y, ⊤)))
    (M : InvertibleSheaf X)
    (he : Nonempty (((InvertibleSheaf.pullback g).obj M).obj ≅ 𝟙_ Y.Modules)) :
    Nonempty (M.obj ≅ 𝟙_ X.Modules) := by
  by_cases hX : IsEmpty X
  · refine isoUnit_of_nonvanishingLocus_eq_top M (s := 0) ?_
    ext x; exact (hX.false x).elim
  rw [not_isEmpty_iff] at hX
  have hg_surj : Function.Surjective g := by
    have hSpec : Surjective (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
      constructor; intro p
      have _ : p.asIdeal.IsPrime := p.isPrime
      refine ⟨IsLocalRing.closedPoint L, PrimeSpectrum.ext ?_⟩
      change Ideal.comap (algebraMap K L) (IsLocalRing.maximalIdeal L) = p.asIdeal
      rw [Ideal.eq_bot_of_prime p.asIdeal, IsLocalRing.maximalIdeal_eq_bot]
      exact le_bot_iff.mp fun x hx ↦ Ideal.mem_bot.mpr ((algebraMap K L).injective (by simpa using hx))
    have _ : Surjective g := MorphismProperty.of_isPullback H.flip hSpec
    exact AlgebraicGeometry.Surjective.surj (f := g)
  have hY : Nonempty Y := let ⟨x⟩ := hX; let ⟨y, _⟩ := hg_surj x; ⟨y⟩
  let _ : Algebra K Γ(X, ⊤) := ((X.baseRingToStructurePresheaf K).app (op ⊤)).hom.toAlgebra
  let _ : Algebra L Γ(Y, ⊤) := ((Y.baseRingToStructurePresheaf L).app (op ⊤)).hom.toAlgebra
  let _ : Algebra L Γ(Y, g ⁻¹ᵁ ⊤) :=
    ((Y.baseRingToStructurePresheaf L).app (op (g ⁻¹ᵁ ⊤))).hom.toAlgebra
  let _ : Module K Γ(M.obj, ⊤) := Module.compHom Γ(M.obj, ⊤) (algebraMap K Γ(X, ⊤))
  let _ : Module L Γ((Scheme.Modules.pullback g).obj M.obj, g ⁻¹ᵁ ⊤) :=
    Module.compHom _ (algebraMap L Γ(Y, g ⁻¹ᵁ ⊤))
  let _ : Module K Γ((Scheme.Modules.pullback g).obj M.obj, g ⁻¹ᵁ ⊤) :=
    Module.compHom _ (algebraMap K L)
  have _ : IsScalarTower K Γ(X, ⊤) Γ(M.obj, ⊤) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : IsScalarTower L Γ(Y, g ⁻¹ᵁ ⊤) Γ((Scheme.Modules.pullback g).obj M.obj, g ⁻¹ᵁ ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : IsScalarTower K L Γ((Scheme.Modules.pullback g).obj M.obj, g ⁻¹ᵁ ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hBC := g.isBaseChange_pullbackSections_of_isQuasiSeparated (R := K) (S := L)
    (M := M.obj) (U := ⊤) H isCompact_univ isQuasiSeparated_univ
  obtain ⟨e⟩ := he
  let e' : (Scheme.Modules.pullback g).obj M.obj ≅ 𝟙_ Y.Modules :=
    eqToIso (InvertibleSheaf.pullback_obj_obj g M).symm ≪≫ e
  have heTop : g ⁻¹ᵁ ⊤ = ⊤ := Scheme.Hom.preimage_top g
  have hNontrivY : Nontrivial Γ(Y, ⊤) := by
    obtain ⟨y⟩ := hY
    exact nontrivial_of_ne (1 : Γ(Y, ⊤)) 0 fun h10 ↦ by
      have hst : (1 : Y.presheaf.stalk y) = 0 := by
        simpa only [map_one, map_zero] using congrArg (Y.presheaf.germ ⊤ y trivial) h10
      exact one_ne_zero hst
  have hNonzero : ∃ s : Γ(M.obj, ⊤), s ≠ 0 := by
    by_contra hall; push Not at hall
    have hsub : Subsingleton Γ(M.obj, ⊤) := ⟨fun a b ↦ by rw [hall a, hall b]⟩
    have hsubBC : Subsingleton Γ((Scheme.Modules.pullback g).obj M.obj, g ⁻¹ᵁ ⊤) :=
      hBC.equiv.symm.subsingleton
    have hsubTop : Subsingleton Γ((Scheme.Modules.pullback g).obj M.obj, ⊤) := by
      have h := hsubBC; rwa [heTop] at h
    have h10 : (1 : Γ(Y, ⊤)) = 0 := by
      have hmap : (e'.inv.app ⊤).hom (1 : Γ(Y, ⊤)) = (e'.inv.app ⊤).hom 0 :=
        Subsingleton.elim _ _
      exact (ConcreteCategory.bijective_of_isIso (e'.inv.app ⊤)).1 hmap
    exact one_ne_zero h10
  obtain ⟨s, hs_ne⟩ := hNonzero
  let sL : Γ((Scheme.Modules.pullback g).obj M.obj, ⊤) :=
    ((Scheme.Modules.pullback g).obj M.obj).presheaf.map (eqToHom heTop.symm).op
      (g.pullbackSections M.obj ⊤ s)
  have hsL_ne : sL ≠ 0 := by
    intro h0
    have hpb0 : g.pullbackSections M.obj ⊤ s = 0 := by
      have hres := congrArg (((Scheme.Modules.pullback g).obj M.obj).presheaf.map
        (eqToHom heTop).op) h0
      dsimp only [sL] at hres
      rw [map_zero, ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
        eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id,
        ConcreteCategory.id_apply] at hres
      exact hres
    have h1s : (1 : L) ⊗ₜ[K] s = 0 := by
      apply hBC.equiv.injective
      change hBC.equiv ((1 : L) ⊗ₜ[K] s) = hBC.equiv 0
      rw [map_zero, IsBaseChange.equiv_tmul, one_smul, Scheme.Hom.pullbackSectionsBaseLinear_apply]
      exact hpb0
    exact one_tmul_ne_zero_of_field hs_ne h1s
  let r : Γ(Y, ⊤) := (e'.hom.app ⊤).hom sL
  have hr_ne : r ≠ 0 := fun h0 ↦ hsL_ne ((ConcreteCategory.bijective_of_isIso (e'.hom.app ⊤)).1
    (h0.trans (map_zero _).symm))
  obtain ⟨c, hc⟩ := hH0 r
  have hc_ne : c ≠ 0 := fun h0 ↦ hr_ne (by rw [← hc, h0, map_zero])
  have hr_unit : IsUnit r := hc ▸ (isUnit_iff_ne_zero.mpr hc_ne).map (algebraMap L Γ(Y, ⊤))
  have hnv_r : (𝟙_ Y.Modules).nonvanishingLocus r = ⊤ :=
    (Scheme.Modules.nonvanishingLocus_unit (X := Y) r).trans
      (eq_top_iff.mpr fun y _ ↦ (Y.mem_basicOpen_top r y).mpr (hr_unit.map (Y.presheaf.germ ⊤ y trivial).hom))
  have hnv_sL : ((Scheme.Modules.pullback g).obj M.obj).nonvanishingLocus sL = ⊤ := by
    rw [← Scheme.Modules.nonvanishingLocus_hom_app e' sL]; exact hnv_r
  have hnv_pb : g ⁻¹ᵁ M.obj.nonvanishingLocus s = ⊤ := by
    rw [← g.nonvanishingLocus_pullbackSections s]
    have hmap : ((Scheme.Modules.pullback g).obj M.obj).nonvanishingLocus sL =
        ((Scheme.Modules.pullback g).obj M.obj).nonvanishingLocus
          (g.pullbackSections M.obj ⊤ s) := by
      dsimp only [sL]
      rw [Scheme.Modules.nonvanishingLocus_map]
      ext y; simp
    rw [← hmap, hnv_sL]
  have hnv_s : M.obj.nonvanishingLocus s = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨y, rfl⟩ := hg_surj x
    have hy : y ∈ g ⁻¹ᵁ M.obj.nonvanishingLocus s := hnv_pb ▸ trivial
    exact hy
  exact isoUnit_of_nonvanishingLocus_eq_top M hnv_s

/-- **Field-extension descent for isomorphisms of invertible sheaves:**
under the hypotheses of `nonempty_iso_trivial_of_fieldBaseChange`, `g^* ℒ₁ ≅ g^* ℒ₂ ⟹ ℒ₁ ≅ ℒ₂`. -/
theorem nonempty_iso_of_fieldBaseChange {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]
    [X.Over (Spec (.of K))] [Y.Over (Spec (.of L))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (hH0 : letI : Algebra L Γ(Y, ⊤) :=
        ((Y.baseRingToStructurePresheaf L).app (op ⊤)).hom.toAlgebra
      Function.Surjective (algebraMap L Γ(Y, ⊤)))
    (ℒ₁ ℒ₂ : InvertibleSheaf X)
    (he : Nonempty (((InvertibleSheaf.pullback g).obj ℒ₁).obj ≅
      ((InvertibleSheaf.pullback g).obj ℒ₂).obj)) :
    Nonempty (ℒ₁.obj ≅ ℒ₂.obj) := by
  obtain ⟨M, hM_cls⟩ := LineBundleClass.mk_surjective (LineBundleClass.mk ℒ₁ * (LineBundleClass.mk ℒ₂)⁻¹)
  have hM_triv : Nonempty (((InvertibleSheaf.pullback g).obj M).obj ≅ 𝟙_ Y.Modules) := by
    have hcls : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj M) = 1 := by
      have heq : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj ℒ₁) =
          LineBundleClass.mk ((InvertibleSheaf.pullback g).obj ℒ₂) :=
        LineBundleClass.mk_eq_mk_iff.mpr he
      rw [← LineBundleClass.pullback_mk, hM_cls, LineBundleClass.pullback_mul,
        LineBundleClass.pullback_inv, LineBundleClass.pullback_mk, LineBundleClass.pullback_mk,
        heq, mul_inv_cancel]
    exact LineBundleClass.mk_eq_one_iff.mp hcls
  obtain ⟨hM0⟩ := nonempty_iso_trivial_of_fieldBaseChange H hH0 M hM_triv
  have hclsX : LineBundleClass.mk ℒ₁ = LineBundleClass.mk ℒ₂ :=
    mul_inv_eq_one.mp (hM_cls ▸ LineBundleClass.mk_eq_one_iff.mpr ⟨hM0⟩)
  exact LineBundleClass.mk_eq_mk_iff.mp hclsX

end FieldBaseChangeDescent

section IntegralAugRelation

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] [TauCeti.Ring.IsUniversallyJapanese O]
  {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  {C0 : RMAugNullClosure P he hn hr hr1 ιO}

omit [IsDomain O] in
/-- **Unconditional integral `L₀^{⊗ (4·2^g)} ≅ L_Y|_U`** on `augMinCompactOpen X C_aug` over ANY
Noetherian universally Japanese domain `O` (derived directly from `AugNullMap.rmAugNullMap_picClass`
and the finite morphism `p : U ⟶ X.U_ab`). -/
theorem halfTheta_pow_iso_thetaLine (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug) :
    Nonempty ((TauCeti.tensorPow (augMinCompactHalfThetaOpen X C_aug hA3)
        (4 * 2 ^ Module.finrank ℚ F)).obj ≅
      ((InvertibleSheaf.pullback (augMinCompactOpen X C_aug).ι).obj
        (augMinCompactThetaLine X C_aug)).obj) := by
  let p := finiteToAbelianOfRmMinCompactAug X C_aug hA3
  have hp_comm : p ≫ rmAugNullMapToC0 X C0 =
      (augMinCompactOpen X C_aug).ι ≫ rmMinCompactAugToNull X C_aug :=
    finiteToAbelianOfRmMinCompactAug_comp X C_aug hA3
  have hpic := congrArg (newPicToLineBundleClass X.U_ab.toScheme ∘ Multiplicative.ofAdd)
    (rmAugNullMap_picClass X)
  have hL0 : LineBundleClass.mk
        (TauCeti.tensorPow ((InvertibleSheaf.pullback (X.U_ab.ι ≫ (C.proj 0).left ≫ Limits.prod.fst)).obj
          (projSpaceTwistingSheafOne _)) (4 * 2 ^ Module.finrank ℚ F)) =
      LineBundleClass.mk
        ((InvertibleSheaf.pullback (rmAugNullMap X ≫ Limits.prod.fst)).obj
          (projSpaceTwistingSheafOne _)) := by
    simp only [Function.comp_apply, lineBundlePow_picClass, newPicToLineBundleClass_nsmul,
      newPicToLineBundleClass_picClass, lineBundleToClass_pull, lineBundleToClass_hyperplaneBundle,
      levelCoordBundle, LineBundleClass.pullback_comp] at hpic
    simpa only [LineBundleClass.mk_tensorPow, LineBundleClass.pullback_mk,
      LineBundleClass.pullback_comp, Category.assoc] using hpic
  have hpb := congrArg (LineBundleClass.pullback p) hL0
  have hLHS : LineBundleClass.pullback p
      (LineBundleClass.mk
        (TauCeti.tensorPow ((InvertibleSheaf.pullback (X.U_ab.ι ≫ (C.proj 0).left ≫ Limits.prod.fst)).obj
          (projSpaceTwistingSheafOne _)) (4 * 2 ^ Module.finrank ℚ F))) =
      LineBundleClass.mk (TauCeti.tensorPow (augMinCompactHalfThetaOpen X C_aug hA3)
        (4 * 2 ^ Module.finrank ℚ F)) := by
    rw [LineBundleClass.mk_tensorPow, LineBundleClass.pullback_pow,
      LineBundleClass.mk_tensorPow, augMinCompactHalfThetaOpen,
      ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      LineBundleClass.pullback_comp]
  have hRHS : LineBundleClass.pullback p
      (LineBundleClass.mk
        ((InvertibleSheaf.pullback (rmAugNullMap X ≫ Limits.prod.fst)).obj
          (projSpaceTwistingSheafOne _))) =
      LineBundleClass.mk ((InvertibleSheaf.pullback (augMinCompactOpen X C_aug).ι).obj
        (augMinCompactThetaLine X C_aug)) := by
    have hm : p ≫ rmAugNullMap X ≫ Limits.prod.fst =
        (augMinCompactOpen X C_aug).ι ≫
          rmMinCompactAugToNull X C_aug ≫ (C0.proj ()).left ≫ Limits.prod.fst := by
      rw [← rmAugNullMapToC0_comp_proj X C0, ← Category.assoc, ← Category.assoc, hp_comm,
        Category.assoc, Category.assoc]
    rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp,
      augMinCompactThetaLine, ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      LineBundleClass.pullback_comp, hm]
  exact LineBundleClass.mk_eq_mk_iff.mp (hLHS.symm.trans (hpb.trans hRHS))

/-- Builds the complete `CharZeroKeyFormulaPkg X C_aug hA3` from any positive-exponent
generic-fiber Hodge-theta comparison `(ω_U^{⊗ expM})|_K ≅ (L₀^{⊗ (2 * expM)})|_K`. -/
def charZeroKeyFormulaPkg_of_hodgeKey (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug)
    (expM : ℕ) (hexpM : 0 < expM)
    (hkey :
      let pK : augMinCompactOpenGenFiber X C_aug ⟶ (augMinCompactOpen X C_aug).toScheme :=
        Limits.pullback.fst _ _
      Nonempty (((InvertibleSheaf.pullback pK).obj
          (TauCeti.tensorPow (augMinCompactHodgeOpen X C_aug hA3) expM)).obj ≅
        ((InvertibleSheaf.pullback pK).obj
          (TauCeti.tensorPow (augMinCompactHalfThetaOpen X C_aug hA3) (2 * expM))).obj)) :
    CharZeroKeyFormulaPkg X C_aug hA3 where
  halfTheta_pow_iso_thetaLine := halfTheta_pow_iso_thetaLine X C_aug hA3
  expM := expM
  hexpM := hexpM
  hodge_key_genFiber := hkey
  hodge_thetaLine_genFiber := by
    dsimp only
    let pK : augMinCompactOpenGenFiber X C_aug ⟶ (augMinCompactOpen X C_aug).toScheme :=
      Limits.pullback.fst _ _
    have h1 : LineBundleClass.mk ((InvertibleSheaf.pullback pK).obj
          (TauCeti.tensorPow (augMinCompactHodgeOpen X C_aug hA3) expM)) =
        LineBundleClass.mk ((InvertibleSheaf.pullback pK).obj
          (TauCeti.tensorPow (augMinCompactHalfThetaOpen X C_aug hA3) (2 * expM))) :=
      LineBundleClass.mk_eq_mk_iff.mpr hkey
    have h2 : LineBundleClass.mk (TauCeti.tensorPow (augMinCompactHalfThetaOpen X C_aug hA3)
          (4 * 2 ^ Module.finrank ℚ F)) =
        LineBundleClass.mk ((InvertibleSheaf.pullback (augMinCompactOpen X C_aug).ι).obj
          (augMinCompactThetaLine X C_aug)) :=
      LineBundleClass.mk_eq_mk_iff.mpr (halfTheta_pow_iso_thetaLine X C_aug hA3)
    have h2p := congrArg (LineBundleClass.pullback pK) h2
    simp only [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorPow,
      LineBundleClass.pullback_pow] at h1 h2p
    refine LineBundleClass.mk_eq_mk_iff.mp ?_
    rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorPow, LineBundleClass.pullback_pow,
      ← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorPow, LineBundleClass.pullback_pow,
      ← LineBundleClass.pullback_comp pK (augMinCompactOpen X C_aug).ι]
    have hmul : 2 * 2 ^ Module.finrank ℚ F * expM = expM * (2 * 2 ^ Module.finrank ℚ F) := by ring
    have hmul2 : (2 * expM) * (2 * 2 ^ Module.finrank ℚ F) = (4 * 2 ^ Module.finrank ℚ F) * expM := by ring
    change (LineBundleClass.pullback pK (LineBundleClass.mk (augMinCompactHodgeOpen X C_aug hA3))) ^
        (2 * 2 ^ Module.finrank ℚ F * expM) =
      (LineBundleClass.pullback pK (LineBundleClass.pullback (augMinCompactOpen X C_aug).ι
        (LineBundleClass.mk (augMinCompactThetaLine X C_aug)))) ^ expM
    rw [hmul, pow_mul, h1, ← pow_mul, hmul2, pow_mul, h2p, augMinCompactThetaLine,
      ← LineBundleClass.pullback_mk]

end IntegralAugRelation

end Lib.HilbertModularForms.Geometry.Engine.GAGA
