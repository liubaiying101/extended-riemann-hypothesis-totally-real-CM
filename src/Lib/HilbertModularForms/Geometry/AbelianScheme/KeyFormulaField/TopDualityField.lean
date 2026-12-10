module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingTrivial
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.ProjNegativeVanishing
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.TopDualityBaseChange
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Link 5 Field Theorems: Negative Vanishing, `dim H^g(𝒪_A) = 1`, and `dim H^g(M⁻¹) = dim H⁰(M)`

Proves the first three Link 5 theorems over any field `K` unconditionally (`g = 0` and `g ≥ 1`),
plus base-change and dimension-zero helper lemmas for `TopDualityAssembly`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.AlgebraicGeometry.AbelianVariety
open scoped MonObj TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

attribute [local instance] baseHomModule

def unitEndoEquivBase (L : Type) [Field L]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety L) :
    (𝟙_ B.toScheme.Modules ⟶ 𝟙_ B.toScheme.Modules) ≃ₗ[L] L :=
  have : GeometricallyIntegral (B.toScheme ↘ Spec (.of L)) := B.geometricallyIntegral
  have : IsProper (B.toScheme ↘ Spec (.of L)) := B.isProper
  let : Algebra L Γ(B.toScheme, ⊤) := B.toScheme.algebraOfOver L ⊤
  let e1 : (𝟙_ B.toScheme.Modules ⟶ 𝟙_ B.toScheme.Modules) ≃ₗ[L] Γ(B.toScheme, ⊤) :=
    (unitHomEquivTopBaseLinear L B.toScheme (𝟙_ B.toScheme.Modules)).trans
      (structureSheafSectionsBaseLinearEquiv L B.toScheme)
  let bLin : L →ₗ[L] Γ(B.toScheme, ⊤) :=
    { toFun := baseRingToGlobalSections L B.toScheme
      map_add' := map_add _
      map_smul' r x := by
        rw [RingHom.id_apply, smul_eq_mul, map_mul, Algebra.smul_def,
          Scheme.algebraMap_eq_baseRingToStructurePresheaf_app]
        congr 1
        exact (ConcreteCategory.congr_hom
          (Scheme.baseRingToStructurePresheaf_app_top L B.toScheme) r).symm }
  let e2 : Γ(B.toScheme, ⊤) ≃ₗ[L] L :=
    (LinearEquiv.ofBijective bLin
      (B.toScheme.baseRingToGlobalSections_bijective_of_geometricallyIntegral L)).symm
  e1.trans e2

lemma unitEndoEquivBase_id (L : Type) [Field L]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety L) :
    unitEndoEquivBase L B (𝟙 (𝟙_ B.toScheme.Modules)) = 1 := by
  have : GeometricallyIntegral (B.toScheme ↘ Spec (.of L)) := B.geometricallyIntegral
  have : IsProper (B.toScheme ↘ Spec (.of L)) := B.isProper
  dsimp only [unitEndoEquivBase, LinearEquiv.trans_apply]
  rw [LinearEquiv.symm_apply_eq]
  change (structureSheafSectionsBaseLinearEquiv L B.toScheme)
      ((𝟙_ B.toScheme.Modules).unitHomEquivTop (𝟙 (𝟙_ B.toScheme.Modules))) =
    baseRingToGlobalSections L B.toScheme 1
  rw [map_one]
  erw [unitHomEquivTop_apply, structureSheafSectionsBaseLinearEquiv_apply]
  rfl

lemma unitEndoEquivBase_symm_apply (L : Type) [Field L]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety L) (r : L) :
    (unitEndoEquivBase L B).symm r = r • (𝟙 (𝟙_ B.toScheme.Modules)) := by
  apply (unitEndoEquivBase L B).injective
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.map_smul, unitEndoEquivBase_id, smul_eq_mul,
    mul_one]

lemma isIso_of_ne_zero_unitEndo (L : Type) [Field L]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety L)
    (ψ : 𝟙_ B.toScheme.Modules ⟶ 𝟙_ B.toScheme.Modules) (hψ : ψ ≠ 0) : IsIso ψ := by
  let r : L := unitEndoEquivBase L B ψ
  have hr : r ≠ 0 := fun hr0 ↦ hψ ((unitEndoEquivBase L B).map_eq_zero_iff.mp hr0)
  have hψ_eq : ψ = r • (𝟙 (𝟙_ B.toScheme.Modules)) := by
    rw [← unitEndoEquivBase_symm_apply, LinearEquiv.symm_apply_apply]
  refine ⟨⟨r⁻¹ • (𝟙 (𝟙_ B.toScheme.Modules)), ?_, ?_⟩⟩
  · rw [hψ_eq, baseHom_comp_left_smul, baseHom_comp_right_smul, Category.comp_id, smul_smul,
      inv_mul_cancel₀ hr, one_smul]
  · rw [hψ_eq, baseHom_comp_left_smul, baseHom_comp_right_smul, Category.comp_id, smul_smul,
      mul_inv_cancel₀ hr, one_smul]

lemma smooth_baseChange_field {K L : Type} [Field K] [Field L]
    (φ : Spec (.of L) ⟶ Spec (.of K)) (A : AbelianScheme (Spec (.of K))) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] :
    SmoothOfRelativeDimension g (A.baseChange φ).toAbelianVariety.toOver.hom := by
  change SmoothOfRelativeDimension g (A.baseChange φ).toOver.hom
  rw [AbelianScheme.smoothOfRelativeDimension_iff]
  intro t
  rw [AbelianScheme.relativeDimension_baseChange]
  exact ((A.smoothOfRelativeDimension_iff g).mp inferInstance) (φ t)

lemma dim_zero_of_smooth_zero {L : Type} [Field L]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety L)
    [hsm : SmoothOfRelativeDimension 0 B.toOver.hom] : B.dim = 0 := by
  have hkd := @TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    L _ B.toScheme B.toOver.hom inferInstance 0 hsm
  rw [← B.dim_def] at hkd
  exact_mod_cast hkd

lemma trivial_iso_of_dim_zero {L : Type} [Field L]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety L) (hdim : B.dim = 0)
    (M : InvertibleSheaf B.toScheme) : Nonempty (M.obj ≅ 𝟙_ B.toScheme.Modules) := by
  have hiso : IsIso B.toOver.hom := (AbelianVariety.isIso_toOver_hom_iff B).mpr hdim
  let eB : B.toScheme ≅ Spec (.of L) := asIso B.toOver.hom
  have : Subsingleton (LineBundleClass (Spec (.of L))) := inferInstance
  have : Subsingleton (LineBundleClass B.toScheme) :=
    (LineBundleClass.pullbackEquiv eB.symm).toEquiv.subsingleton
  have hcls : LineBundleClass.mk M = LineBundleClass.mk (InvertibleSheaf.trivial B.toScheme) :=
    Subsingleton.elim _ _
  obtain ⟨eM⟩ := LineBundleClass.mk_eq_mk_iff.mp hcls
  exact ⟨eM ≪≫ InvertibleSheaf.trivialObjIsoUnit B.toScheme⟩

lemma biproduct_unit_isIso_pi_of_d_eq_one {X : Scheme.{0}} {d : ℕ} (hd : d = 1)
    (i₀ : Fin d) : IsIso (biproduct.π (fun _ : Fin d ↦ 𝟙_ X.Modules) i₀) := by
  have : Unique (Fin d) := ⟨⟨i₀⟩, fun i ↦ by omega⟩
  refine ⟨⟨biproduct.ι (fun _ : Fin d ↦ 𝟙_ X.Modules) i₀, ?_, biproduct.ι_π_self _ i₀⟩⟩
  calc biproduct.π (fun _ : Fin d ↦ 𝟙_ X.Modules) i₀ ≫
        biproduct.ι (fun _ : Fin d ↦ 𝟙_ X.Modules) i₀
      = ∑ i : Fin d, biproduct.π (fun _ : Fin d ↦ 𝟙_ X.Modules) i ≫
          biproduct.ι (fun _ : Fin d ↦ 𝟙_ X.Modules) i := by
        rw [Finset.sum_eq_single i₀]
        · intro j _ hj; exact False.elim (hj (Subsingleton.elim j i₀))
        · intro h; exact False.elim (h (Finset.mem_univ i₀))
    _ = 𝟙 _ := biproduct.total

lemma bijective_cohomologyMapBaseLinear_iff {R : Type} [CommRing R] {X : Scheme.{0}}
    [X.Over (Spec (.of R))] {M N : X.Modules} (f : M ⟶ N) (i : ℕ) :
    Function.Bijective (cohomologyMap f i) ↔
      Function.Bijective (cohomologyMapBaseLinear R X f i) := by
  have h : (⇑(cohomologyMapBaseLinear R X f i)) = ⇑(cohomologyMap f i) := by
    ext x
    rw [cohomologyMapBaseLinear_apply, cohomologyFunctor_map]
    rfl
  rw [h]

lemma bijective_zero_eval_baseChange {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y : Scheme.{0}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of L))]
    [CompactSpace X] [QuasiSeparatedSpace X]
    {p : Y ⟶ X} (H : IsPullback p (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    {d : ℕ} (M : InvertibleSheaf X) (s : Fin d → Γ(M.obj, ⊤))
    (hs : Function.Bijective (fun c : Fin d → K ↦
      ∑ i, c i • (cohomologyZeroBaseLinearEquiv K X M.obj).symm (s i))) :
    let M' := (InvertibleSheaf.pullback p).obj M
    let s' := fieldPullbackSectionTuple p M s
    Function.Bijective (fun c : Fin d → L ↦
      ∑ i, c i • (cohomologyZeroBaseLinearEquiv L Y M'.obj).symm (s' i)) := by
  intro M' s'
  have : M.obj.IsQuasicoherent := inferInstance
  let eM : (Scheme.Modules.pullback p).obj M.obj ≅ M'.obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj p M).symm
  let eZero : TensorProduct K L (Cohomology M.obj 0) ≃ₗ[L] Cohomology M'.obj 0 :=
    (cohomologyBaseChangeLinearEquiv H M.obj 0).trans (cohomologyBaseLinearEquivOfIso L eM 0)
  have heZero_tmul : ∀ i : Fin d,
      eZero (1 ⊗ₜ[K] (cohomologyZeroBaseLinearEquiv K X M.obj).symm (s i)) =
        (cohomologyZeroBaseLinearEquiv L Y M'.obj).symm (s' i) := by
    intro i
    apply (cohomologyZeroBaseLinearEquiv L Y M'.obj).injective
    rw [LinearEquiv.apply_symm_apply]
    dsimp only [eZero, LinearEquiv.trans_apply]
    rw [cohomologyBaseChangeLinearEquiv_tmul, one_smul, cohomologyBaseLinearEquivOfIso_apply,
      cohomologyZeroBaseLinearEquiv_naturality]
    erw [cohomologyZeroBaseLinearEquiv_apply, p.cohomologyZeroEquiv_cohomologyPullback]
    have hsi : (cohomologyZeroBaseLinearEquiv K X M.obj)
        ((cohomologyZeroBaseLinearEquiv K X M.obj).symm (s i)) = s i :=
      LinearEquiv.apply_symm_apply _ _
    rw [cohomologyZeroBaseLinearEquiv_apply] at hsi
    rw [hsi]
    rfl
  let evalK : (Fin d → K) →ₗ[K] Cohomology M.obj 0 :=
    { toFun c := ∑ i, c i • (cohomologyZeroBaseLinearEquiv K X M.obj).symm (s i)
      map_add' c₁ c₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' r c := by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  let evalL : (Fin d → L) →ₗ[L] Cohomology M'.obj 0 :=
    { toFun c := ∑ i, c i • (cohomologyZeroBaseLinearEquiv L Y M'.obj).symm (s' i)
      map_add' c₁ c₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' r c := by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  let piTo : TensorProduct K L (Fin d → K) →ₗ[L] (Fin d → L) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun r :=
          { toFun c i := r * algebraMap K L (c i)
            map_add' c₁ c₂ := funext fun i ↦ by simp [mul_add]
            map_smul' k c := funext fun i ↦ by
              simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Algebra.smul_def, map_mul]
              ring }
        map_add' r₁ r₂ := by ext c i; simp [add_mul]
        map_smul' r₁ r₂ := by ext c i; simp [smul_eq_mul, mul_assoc] }
  let piInv : (Fin d → L) →ₗ[L] TensorProduct K L (Fin d → K) :=
    { toFun c := ∑ i : Fin d, c i ⊗ₜ[K] Pi.single i (1 : K)
      map_add' c₁ c₂ := by
        simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' r c := by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum,
          TensorProduct.smul_tmul'] }
  let piEquiv : TensorProduct K L (Fin d → K) ≃ₗ[L] (Fin d → L) :=
    LinearEquiv.ofLinearMap piTo piInv
      (LinearMap.ext fun c ↦ funext fun j ↦ by
        rw [LinearMap.comp_apply, LinearMap.id_apply]
        dsimp only [piTo, piInv, LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
        · simp [Pi.single_eq_same]
        · intro k _ hk; simp [Pi.single_eq_of_ne hk.symm]
        · intro h; exact False.elim (h (Finset.mem_univ j)))
      (LinearMap.restrictScalars_injective K <| TensorProduct.ext' fun r c ↦ by
        simp only [LinearMap.restrictScalars_apply, LinearMap.comp_apply, LinearMap.id_apply]
        change (∑ i : Fin d, (r * algebraMap K L (c i)) ⊗ₜ[K] Pi.single i (1 : K)) = r ⊗ₜ[K] c
        conv_rhs =>
          rw [show c = ∑ i : Fin d, c i • Pi.single i (1 : K) by
            ext j
            rw [Finset.sum_apply, Finset.sum_eq_single j]
            · simp [Pi.single_eq_same]
            · intro k _ hk; simp [Pi.single_eq_of_ne hk.symm]
            · intro h; exact False.elim (h (Finset.mem_univ j))]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_comm r, ← Algebra.smul_def, TensorProduct.smul_tmul])
  have hcomm : eZero.toLinearMap.comp (evalK.baseChange L) = evalL.comp piEquiv.toLinearMap := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul r c =>
      simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]
      change eZero (r ⊗ₜ[K] ∑ i : Fin d, c i • (cohomologyZeroBaseLinearEquiv K X M.obj).symm (s i)) =
        ∑ i : Fin d, (r * algebraMap K L (c i)) •
          (cohomologyZeroBaseLinearEquiv L Y M'.obj).symm (s' i)
      rw [TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsm : (c i • r) = (r * algebraMap K L (c i)) • (1 : L) := by
        rw [Algebra.smul_def, mul_comm, smul_eq_mul, mul_one]
      rw [← TensorProduct.smul_tmul, hsm, ← TensorProduct.smul_tmul',
        LinearEquiv.map_smul, heZero_tmul]
  have hbc : Function.Bijective (evalK.baseChange L) :=
    ((LinearEquiv.ofBijective evalK hs).baseChange K L).bijective
  have hlhs : Function.Bijective (eZero.toLinearMap.comp (evalK.baseChange L)) :=
    eZero.bijective.comp hbc
  rw [hcomm] at hlhs
  exact (Equiv.bijective_comp piEquiv.toEquiv evalL).mp hlhs

/-- **Link 5 (1): Negative ample vanishing over any field.** -/
theorem subsingleton_cohomology_dual_ne_abelianScheme_field {K : Type} [Field K]
    (A : AbelianScheme (Spec (.of K))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme) (hM : (LineBundleClass.mk M).IsAmple)
    (hsym : LineBundleClass.pullback ι[A.toOver].left (LineBundleClass.mk M) =
      LineBundleClass.mk M)
    (i : ℕ) (hi : i ≠ g) : Subsingleton (Cohomology M.dual.obj i) :=
  subsingleton_cohomology_dual_abelianScheme_field_of_isAmple_of_symm A g M hM hsym i hi

/-- **Link 5 (2): Top cohomology of `𝒪_A` has dimension `1` over any field.** -/
theorem finrank_cohomology_unit_top_abelianScheme_field (K : Type) [Field K]
    (A : AbelianScheme (Spec (.of K))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    letI : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    Module.finrank K (Cohomology (𝟙_ A.toScheme.Modules) g) = 1 := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  let L := AlgebraicClosure K
  let φ : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let B := (A.baseChange φ).toAbelianVariety
  let p₁ : B.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom φ
  let _ : (pullback A.toOver.hom φ).Over (Spec (.of L)) := ⟨pullback.snd A.toOver.hom φ⟩
  have hpb : IsPullback p₁ ((pullback A.toOver.hom φ) ↘ Spec (.of L))
      (A.toScheme ↘ Spec (.of K)) φ := IsPullback.of_hasPullback A.toOver.hom φ
  have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have : CompactSpace A.toScheme :=
    QuasiCompact.compactSpace_of_compactSpace (A.toScheme ↘ Spec (.of K))
  have : QuasiSeparatedSpace A.toScheme :=
    quasiSeparatedSpace_of_quasiSeparated (A.toScheme ↘ Spec (.of K))
  have hsmB : SmoothOfRelativeDimension g B.toOver.hom := smooth_baseChange_field φ A g
  have hfeq : Module.finrank K (Cohomology (𝟙_ A.toScheme.Modules) g) =
      Module.finrank L (Cohomology (𝟙_ B.toScheme.Modules) g) := by
    have htr := finrank_cohomology_trivial_eq_of_isPullback hpb g
    have eA : (InvertibleSheaf.trivial A.toScheme).obj ≅ 𝟙_ A.toScheme.Modules :=
      InvertibleSheaf.trivialObjIsoUnit A.toScheme
    have eB : (InvertibleSheaf.trivial B.toScheme).obj ≅ 𝟙_ B.toScheme.Modules :=
      InvertibleSheaf.trivialObjIsoUnit B.toScheme
    exact (finrank_cohomology_congr K eA g).symm.trans
      (htr.symm.trans (finrank_cohomology_congr L eB g))
  rw [hfeq]
  cases g with
  | zero =>
    have : GeometricallyIntegral (B.toScheme ↘ Spec (.of L)) := B.geometricallyIntegral
    let e0 : Cohomology (𝟙_ B.toScheme.Modules) 0 ≃ₗ[L]
        (𝟙_ B.toScheme.Modules ⟶ 𝟙_ B.toScheme.Modules) :=
      (cohomologyZeroBaseLinearEquiv L B.toScheme _).trans
        (unitHomEquivTopBaseLinear L B.toScheme _).symm
    rw [(e0.trans (unitEndoEquivBase L B)).finrank_eq, Module.finrank_self]
  | succ n =>
    obtain ⟨iso, _⟩ := exists_unitTopDualEquiv_of_abelianVariety n B
    have : Module.Finite L (Cohomology (𝟙_ B.toScheme.Modules) (n + 1)) :=
      finite_cohomology_top_of_abelianVariety n B _
    have hdual : Module.finrank L (Cohomology (𝟙_ B.toScheme.Modules) (n + 1)) =
        Module.finrank L (𝟙_ B.toScheme.Modules ⟶ 𝟙_ B.toScheme.Modules) := by
      rw [← Subspace.dual_finrank_eq (K := L) (V := Cohomology (𝟙_ B.toScheme.Modules) (n + 1)),
        (iso (𝟙_ B.toScheme.Modules)).symm.finrank_eq]
    rw [hdual, (unitEndoEquivBase L B).finrank_eq, Module.finrank_self]

/-- **Link 5 (3): `dim_K H^g(A, M⁻¹) = dim_K H⁰(A, M)` over any field.** -/
theorem finrank_cohomology_dual_top_eq_finrank_zero_abelianScheme_field (K : Type) [Field K]
    (A : AbelianScheme (Spec (.of K))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme) :
    letI : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    Module.finrank K (Cohomology M.dual.obj g) = Module.finrank K (Cohomology M.obj 0) := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  let L := AlgebraicClosure K
  let φ : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let B := (A.baseChange φ).toAbelianVariety
  let p₁ : B.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom φ
  let _ : (pullback A.toOver.hom φ).Over (Spec (.of L)) := ⟨pullback.snd A.toOver.hom φ⟩
  have hpb : IsPullback p₁ ((pullback A.toOver.hom φ) ↘ Spec (.of L))
      (A.toScheme ↘ Spec (.of K)) φ := IsPullback.of_hasPullback A.toOver.hom φ
  have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have : CompactSpace A.toScheme :=
    QuasiCompact.compactSpace_of_compactSpace (A.toScheme ↘ Spec (.of K))
  have : QuasiSeparatedSpace A.toScheme :=
    quasiSeparatedSpace_of_quasiSeparated (A.toScheme ↘ Spec (.of K))
  have hsmB : SmoothOfRelativeDimension g B.toOver.hom := smooth_baseChange_field φ A g
  let ML : InvertibleSheaf B.toScheme := (InvertibleSheaf.pullback p₁).obj M
  have hdualCls : LineBundleClass.mk ((InvertibleSheaf.pullback p₁).obj M.dual) =
      LineBundleClass.mk ML.dual := by
    rw [← LineBundleClass.pullback_mk p₁ M.dual, ← LineBundleClass.inv_mk,
      LineBundleClass.pullback_inv, LineBundleClass.pullback_mk, LineBundleClass.inv_mk]
  obtain ⟨eDual⟩ := LineBundleClass.mk_eq_mk_iff.mp hdualCls
  let eDual' : (Scheme.Modules.pullback p₁).obj M.dual.obj ≅ ML.dual.obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj p₁ M.dual).symm ≪≫ eDual
  let eM : (Scheme.Modules.pullback p₁).obj M.obj ≅ ML.obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj p₁ M).symm
  have htop_bc : Module.finrank K (Cohomology M.dual.obj g) =
      Module.finrank L (Cohomology ML.dual.obj g) :=
    (finrank_cohomology_pullback_eq_of_isPullback hpb M.dual.obj g).symm.trans
      (finrank_cohomology_congr L eDual' g)
  have hzero_bc : Module.finrank K (Cohomology M.obj 0) =
      Module.finrank L (Cohomology ML.obj 0) :=
    (finrank_cohomology_pullback_eq_of_isPullback hpb M.obj 0).symm.trans
      (finrank_cohomology_congr L eM 0)
  rw [htop_bc, hzero_bc]
  cases g with
  | zero =>
    have hdim : B.dim = 0 := dim_zero_of_smooth_zero B
    obtain ⟨e1⟩ := trivial_iso_of_dim_zero B hdim ML.dual
    obtain ⟨e2⟩ := trivial_iso_of_dim_zero B hdim ML
    exact finrank_cohomology_congr L (e1 ≪≫ e2.symm) 0
  | succ n =>
    obtain ⟨iso, _⟩ := exists_unitTopDualEquiv_of_abelianVariety n B
    have : Module.Finite L (Cohomology ML.dual.obj (n + 1)) :=
      finite_cohomology_top_of_abelianVariety n B ML.dual.obj
    have h1 : Module.finrank L (Cohomology ML.dual.obj (n + 1)) =
        Module.finrank L (ML.dual.obj ⟶ 𝟙_ B.toScheme.Modules) := by
      rw [← Subspace.dual_finrank_eq (K := L) (V := Cohomology ML.dual.obj (n + 1)),
        (iso ML.dual.obj).symm.finrank_eq]
    have h2 : (ML.dual.obj ⟶ 𝟙_ B.toScheme.Modules) ≃ₗ[L] Cohomology ML.obj 0 :=
      (dualHomUnitEquivBaseLinear L B.toScheme ML).trans
        (cohomologyZeroBaseLinearEquiv L B.toScheme ML.obj).symm
    rw [h1, h2.finrank_eq]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
