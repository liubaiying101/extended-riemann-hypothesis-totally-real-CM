module

public import Lib.AlgebraicGeometry.Neron.Existence.InvariantKaehlerBasis
public import Lib.AlgebraicGeometry.Neron.Existence.SmoothGenericModel
public import Lib.AlgebraicGeometry.Neron.Existence.WeilExtensionCodim1
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.RingTheory.Valuation.ToAdditive
import Lib.AlgebraicGeometry.Neron.Existence.Setup
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.RingTheory.RegularLocalRing.Normal

/-! # Order of Invariant Differential Forms and Hartogs Regularity (BLR §4.3) -/
@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry IsLocalRing TopologicalSpace Order
open TauCeti.AlgebraicGeometry (rationalDifferential rationalDifferentialStalk relativeDifferentialsSectionsEquiv
  isRegularRing_iff_isRegularLocalRing_stalk isRegularLocalRing_stalk_of_smooth exists_isStandardSmoothOfRelativeDimension AbelianVariety)
open scoped Matrix TensorProduct

universe u
namespace Lib.AlgebraicGeometry.Neron.Existence

/-! ### 1. DVR valuation and Kähler helpers -/
section DVRValuation
variable (O F : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F] [IsFractionRing O F]

/-- The `WithTop ℤ`-valued additive valuation on `Frac O`. -/
def dvrAddVal : AddValuation F (WithTop ℤ) := ((IsDiscreteValuationRing.maximalIdeal O).valuation F).addVal

/-- The `ℤ`-valued order of a nonzero element `x` in `Frac O`. -/
def dvrOrder {x : F} (hx : x ≠ 0) : ℤ := (dvrAddVal O F x).untop (by simp [dvrAddVal, Valuation.addVal_apply, hx])

@[simp] lemma dvrOrder_coe {x : F} (hx : x ≠ 0) : (dvrOrder O F hx : WithTop ℤ) = dvrAddVal O F x := WithTop.coe_untop _ _

lemma dvrOrder_nonneg_iff {x : F} (hx : x ≠ 0) : 0 ≤ dvrOrder O F hx ↔ x ∈ (algebraMap O F).range := by
  rw [← WithTop.coe_le_coe, WithTop.coe_zero, dvrOrder_coe, dvrAddVal, Valuation.addVal_apply, ← WithZero.negLog_one, WithZero.negLog_le_negLog]
  exact ⟨IsDiscreteValuationRing.exists_lift_of_le_one, fun ⟨a, ha⟩ ↦ ha ▸ IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ a⟩

lemma dvrOrder_eq_zero_iff {x : F} (hx : x ≠ 0) : dvrOrder O F hx = 0 ↔ ∃ u : Oˣ, algebraMap O F u = x := by
  rw [← WithTop.coe_eq_coe, WithTop.coe_zero, dvrOrder_coe, dvrAddVal, Valuation.addVal_apply, ← WithZero.negLog_one]; refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hm : x ∈ MonoidHom.mker ((IsDiscreteValuationRing.maximalIdeal O).valuation F) := le_antisymm (WithZero.negLog_le_negLog.mp h.ge) (WithZero.negLog_le_negLog.mp h.le)
    rw [IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid] at hm; obtain ⟨u, hu, rfl⟩ := hm; exact ⟨hu.unit, rfl⟩
  · subst hu; have hm : algebraMap O F u ∈ (IsUnit.submonoid O).map (algebraMap O F) := ⟨u, u.isUnit, rfl⟩; rw [← IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid] at hm; change ((IsDiscreteValuationRing.maximalIdeal O).valuation F) (algebraMap O F u) = 1 at hm; rw [hm]

lemma dvrOrder_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : dvrOrder O F (mul_ne_zero hx hy) = dvrOrder O F hx + dvrOrder O F hy :=
  WithTop.coe_injective <| by push_cast; simp only [dvrOrder_coe]; exact (dvrAddVal O F).map_mul x y

lemma dvrOrder_smul_zpow_uniformizer {ϖ : O} (hϖ : Irreducible ϖ) (u : Oˣ) (n : ℤ) {x : F} (hx : x ≠ 0) (hxeq : x = u • algebraMap O F ϖ ^ n) : dvrOrder O F hx = n := by
  have hu0 : algebraMap O F (u : O) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr u.ne_zero; have hp0 : algebraMap O F ϖ ^ n ≠ 0 := zpow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hϖ.ne_zero)
  have hm := dvrOrder_mul O F hu0 hp0; rw [show dvrOrder O F (mul_ne_zero hu0 hp0) = dvrOrder O F hx by congr 1; simpa [Units.smul_def, Algebra.smul_def] using hxeq.symm, (dvrOrder_eq_zero_iff O F hu0).mpr ⟨u, rfl⟩, zero_add] at hm
  rw [hm, ← WithTop.coe_eq_coe, dvrOrder_coe, dvrAddVal, Valuation.addVal_apply, map_zpow₀, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDiscreteValuationRing.intValuation_maximalIdeal, IsDiscreteValuationRing.addVal_uniformizer hϖ]
  change (((WithZero.exp (1 : ℤ))⁻¹ ^ n).negLog : WithTop ℤ) = (n : WithTop ℤ); rw [← WithZero.exp_neg, ← WithZero.exp_zsmul, zsmul_neg, zsmul_one, WithZero.negLog_exp, neg_neg]; rfl
end DVRValuation

private lemma dvrOrder_map_algEquiv {O₁ F₁ O₂ F₂ : Type*} [CommRing O₁] [IsDomain O₁] [IsDiscreteValuationRing O₁] [Field F₁] [Algebra O₁ F₁] [IsFractionRing O₁ F₁]
    [CommRing O₂] [IsDomain O₂] [IsDiscreteValuationRing O₂] [Field F₂] [Algebra O₂ F₂] [IsFractionRing O₂ F₂] (eO : O₂ ≃+* O₁) (eF : F₂ ≃+* F₁) (hcomm : ∀ a, eF (algebraMap O₂ F₂ a) = algebraMap O₁ F₁ (eO a)) {x₂ : F₂} (hx₂ : x₂ ≠ 0) :
    dvrOrder O₁ F₁ (eF.map_ne_zero_iff.mpr hx₂) = dvrOrder O₂ F₂ hx₂ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O₂; obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ hx₂
  have hx₁ : eF x₂ = (u.map eO.toMonoidHom) • algebraMap O₁ F₁ (eO ϖ) ^ n := by rw [hu, Units.smul_def, Algebra.smul_def, map_mul, map_zpow₀, hcomm, hcomm, Units.smul_def, Algebra.smul_def]; rfl
  exact (dvrOrder_smul_zpow_uniformizer O₁ F₁ ((MulEquiv.irreducible_iff eO.toMulEquiv).mpr hϖ) _ n _ hx₁).trans (dvrOrder_smul_zpow_uniformizer O₂ F₂ hϖ u n hx₂ hu).symm

/-- When `K` is a fraction field of `R`, `Ω[F⁄R] ≃ₗ[F] Ω[F⁄K]`. -/
def kaehlerBaseLocalizationEquiv (R K F : Type*) [CommRing R] [Field K] [Field F] [Algebra R K] [IsFractionRing R K] [Algebra R F] [Algebra K F] [IsScalarTower R K F] : Ω[F ⁄ R] ≃ₗ[F] Ω[F ⁄ K] :=
  have : Algebra.FormallyEtale R K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R); LinearEquiv.ofBijective (KaehlerDifferential.map R K F F)
    ⟨by rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro x hx; obtain ⟨y, hy⟩ := (KaehlerDifferential.exact_mapBaseChange_map R K F x).mp hx; rw [Subsingleton.elim y 0, map_zero] at hy; exact hy.symm, KaehlerDifferential.map_surjective R K F⟩

/-- Transport a `Basis ι R₁ Ω[R₁ ⁄ R]` along `e : R₁ ≃ₐ[R] R₂`. -/
def mapBasisKaehlerEquiv {R R₁ R₂ ι : Type*} [CommRing R] [CommRing R₁] [CommRing R₂] [Algebra R R₁] [Algebra R R₂] (e : R₁ ≃ₐ[R] R₂) (b : Module.Basis ι R₁ Ω[R₁ ⁄ R]) : Module.Basis ι R₂ Ω[R₂ ⁄ R] :=
  Module.Basis.mk (v := fun i ↦ KaehlerDifferential.mapSemilinear e.toAlgHom (b i))
    (linearIndependent_iff.mpr fun l hl ↦ by
      have h0 := congrArg (KaehlerDifferential.mapSemilinear e.symm.toAlgHom) hl; rw [map_zero, Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at h0; simp only [map_smulₛₗ, KaehlerDifferential.mapSemilinear_symm_apply_apply] at h0
      have hli := linearIndependent_iff.mp b.linearIndependent (l.mapRange e.symm (map_zero _)) (by rw [Finsupp.linearCombination_apply, Finsupp.sum]; exact (Finset.sum_subset Finsupp.support_mapRange fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]).trans h0); ext i; exact e.symm.injective (by simpa using DFunLike.congr_fun hli i))
    (fun v _ ↦ by rw [← KaehlerDifferential.mapSemilinear_apply_symm_apply e v, ← b.linearCombination_repr (KaehlerDifferential.mapSemilinear e.symm.toAlgHom v), Finsupp.linearCombination_apply, Finsupp.sum, map_sum]; exact Submodule.sum_mem _ fun i _ ↦ by rw [KaehlerDifferential.mapSemilinear_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

@[simp] lemma mapBasisKaehlerEquiv_apply {R R₁ R₂ ι : Type*} [CommRing R] [CommRing R₁] [CommRing R₂] [Algebra R R₁] [Algebra R R₂] (e : R₁ ≃ₐ[R] R₂) (b : Module.Basis ι R₁ Ω[R₁ ⁄ R]) (i : ι) : mapBasisKaehlerEquiv e b i = KaehlerDifferential.mapSemilinear e.toAlgHom (b i) := congrFun (Module.Basis.coe_mk _ _) i

lemma det_toMatrix_ne_zero {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι] [DecidableEq ι] (b₁ b₂ : Module.Basis ι F V) : (b₁.toMatrix b₂).det ≠ 0 := fun h0 ↦ by
  have h1 : (b₁.toMatrix b₂ * b₂.toMatrix b₁).det = 1 := by rw [Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one];
  rw [Matrix.det_mul, h0, zero_mul] at h1; exact zero_ne_one h1

/-! ### 2. `SmoothGenericModel` function-field identification and basis transport -/
namespace SmoothGenericModel
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {A : AbelianVariety K}

instance smooth (M : SmoothGenericModel R K A) : Smooth (M.W ↘ Spec (.of R)) := SmoothOfRelativeDimension.smooth (Module.finrank K A.TangentSpace) _
instance isIntegral_U (M : SmoothGenericModel R K A) : IsIntegral M.U.toScheme := isIntegral_of_isOpenImmersion M.U.ι
instance nonempty_genericFiber (M : SmoothGenericModel R K A) : Nonempty (TauCeti.genericFiber R K (M.W ↘ Spec (.of R))).left := M.nonempty_U.map M.genericIso.inv.left
instance isIntegral_genericFiber (M : SmoothGenericModel R K A) : IsIntegral (TauCeti.genericFiber R K (M.W ↘ Spec (.of R))).left :=
  have : IsOpenImmersion (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))) := TauCeti.isOpenImmersion_genericFiberι R K _; have : IrreducibleSpace (Over.mk (M.U.ι ≫ A.toOver.hom)).left := inferInstanceAs (IrreducibleSpace M.U.toScheme)
  have : IrreducibleSpace (TauCeti.genericFiber R K (M.W ↘ Spec (.of R))).left := M.genericIso.inv.left.homeomorph.irreducibleSpace_iff.mp inferInstance; isIntegral_of_isOpenImmersion (TauCeti.genericFiberι R K _)
instance isDominant_genericFiberι (M : SmoothGenericModel R K A) : IsDominant (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))) := isDominant_genericFiberι_of_flat (M.W ↘ Spec (.of R))

lemma isDominant_of_isOpenImmersion_nonempty {X Y : Scheme.{u}} [Nonempty X] [IrreducibleSpace Y] (j : X ⟶ Y) [IsOpenImmersion j] : IsDominant j :=
  ⟨by rw [DenseRange, dense_iff_inter_open]; intro U hU hne; exact (PreirreducibleSpace.isPreirreducible_univ (X := Y) (Set.range j) U j.isOpenEmbedding.isOpen_range hU (by simpa using Set.Nonempty.image j Set.univ_nonempty) (by simpa using hne)).imp fun _ h ↦ h.2.symm⟩

/-- The canonical isomorphism `M.W.functionField ≅ A.toScheme.functionField` from `M.genericIso`. -/
def functionFieldIso (M : SmoothGenericModel R K A) : M.W.functionField ≅ A.toScheme.functionField :=
  have : IsOpenImmersion (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))) := TauCeti.isOpenImmersion_genericFiberι R K _; have : IsIntegral (Over.mk (M.U.ι ≫ A.toOver.hom)).left := M.isIntegral_U
  asIso ((TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))).functionFieldMap ≫ M.genericIso.inv.left.functionFieldMap ≫ inv M.U.ι.functionFieldMap)

lemma functionFieldIso_comm_algebraMap (M : SmoothGenericModel R K A) (r : R) : M.functionFieldIso.hom (algebraMap R M.W.functionField r) = algebraMap K A.toScheme.functionField (algebraMap R K r) := by
  have : IsOpenImmersion (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))) := TauCeti.isOpenImmersion_genericFiberι R K _; have : IsIntegral (Over.mk (M.U.ι ≫ A.toOver.hom)).left := M.isIntegral_U
  have h1 : Spec.map (inv M.U.ι.functionFieldMap) ≫ M.U.toScheme.fromSpecStalk (genericPoint M.U.toScheme) ≫ M.U.ι = A.toScheme.fromSpecStalk (genericPoint A.toScheme) := by rw [← Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk M.U.ι, ← Spec.map_comp_assoc, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  have hspec : Spec.map (CommRingCat.ofHom (algebraMap R M.W.functionField) ≫ M.functionFieldIso.hom) = Spec.map (CommRingCat.ofHom ((algebraMap K A.toScheme.functionField).comp (algebraMap R K))) := by
    dsimp only [functionFieldIso, asIso]; simp only [Spec.map_comp]
    rw [← Scheme.fromSpecStalk_genericPoint_comp_over (X := M.W) (k := R), Category.assoc, Category.assoc, Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk_assoc (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))), TauCeti.genericFiberι_toBase, Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk_assoc M.genericIso.inv.left, reassoc_of% (Over.w M.genericIso.inv : M.genericIso.inv.left ≫ _ = M.U.ι ≫ A.toOver.hom)]
    dsimp only [Over.mk_left, Over.mk_hom]; simp only [Category.assoc]; rw [reassoc_of% h1, show A.toOver.hom = A.toScheme ↘ Spec (.of K) from rfl, ← Category.assoc, Scheme.fromSpecStalk_genericPoint_comp_over, ← Spec.map_comp, Spec.map_inj]; rfl
  exact congr($(Spec.map_injective hspec) r)

/-- The `R`-algebra isomorphism `M.W.functionField ≃ₐ[R] A.toScheme.functionField`. -/
def functionFieldAlgEquiv (M : SmoothGenericModel R K A) : letI : Algebra R A.toScheme.functionField := Algebra.compHom _ (algebraMap R K); M.W.functionField ≃ₐ[R] A.toScheme.functionField :=
  letI : Algebra R A.toScheme.functionField := Algebra.compHom _ (algebraMap R K); AlgEquiv.ofRingEquiv (f := M.functionFieldIso.commRingCatIsoToRingEquiv) M.functionFieldIso_comm_algebraMap

/-- Transport `ω : InvariantKaehlerBasis K A` along `M.genericIso` to `Ω[M.W.functionField ⁄ R]`. -/
def transportInvariantBasis (M : SmoothGenericModel R K A) (ω : InvariantKaehlerBasis K A) : Module.Basis (Fin (Module.finrank K A.TangentSpace)) M.W.functionField Ω[M.W.functionField ⁄ R] :=
  letI : Algebra R A.toScheme.functionField := Algebra.compHom _ (algebraMap R K); have : IsScalarTower R K A.toScheme.functionField := .of_algebraMap_eq' rfl
  mapBasisKaehlerEquiv M.functionFieldAlgEquiv.symm (ω.basis.map (kaehlerBaseLocalizationEquiv R K A.toScheme.functionField).symm)

/-- Canonical free `𝒪_{M.W, x}`-basis of `Ω[𝒪_{M.W, x} ⁄ R]`. -/
def stalkKaehlerBasis (M : SmoothGenericModel R K A) (x : M.W) : Module.Basis (Fin (Module.finrank K A.TangentSpace)) (M.W.presheaf.stalk x) Ω[M.W.presheaf.stalk x ⁄ R] :=
  haveI : Module.Free (M.W.presheaf.stalk x) Ω[M.W.presheaf.stalk x ⁄ R] := TauCeti.AlgebraicGeometry.free_kaehlerDifferential_stalk R M.W x
  Module.finBasisOfFinrankEq (M.W.presheaf.stalk x) Ω[M.W.presheaf.stalk x ⁄ R] (TauCeti.AlgebraicGeometry.finrank_kaehlerDifferential_stalk R M.W (Module.finrank K A.TangentSpace) x)
end SmoothGenericModel

/-! ### 3. Definition of `diffFormOrder` and basis independence (BLR §4.3) -/
section DiffFormOrder
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {A : AbelianVariety K}

/-- Order of `ω` at `η` of `M.W_s`, computed using a free `𝒪_{M.W, η}`-basis `b`. -/
def diffFormOrderAt (M : SmoothGenericModel R K A) (ω : InvariantKaehlerBasis K A) (η : M.W) (hη : IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) η) (b : Module.Basis (Fin (Module.finrank K A.TangentSpace)) (M.W.presheaf.stalk η) Ω[M.W.presheaf.stalk η ⁄ R]) : ℤ :=
  have : IsDiscreteValuationRing (M.W.presheaf.stalk η) := isDiscreteValuationRing_stalk_of_isGenericPointOfSpecialFiber _ hη; have : Algebra.FormallyEtale (M.W.presheaf.stalk η) M.W.functionField := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _); dvrOrder (M.W.presheaf.stalk η) M.W.functionField (det_toMatrix_ne_zero (TauCeti.kaehlerBasisOfFormallyEtale R (M.W.presheaf.stalk η) M.W.functionField b) (M.transportInvariantBasis ω))

/-- **Basis independence (BLR §4.3):** `diffFormOrderAt` is independent of `b`. -/
theorem diffFormOrderAt_eq_of_basis (M : SmoothGenericModel R K A) (ω : InvariantKaehlerBasis K A) (η : M.W) (hη : IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) η) (b₁ b₂ : Module.Basis (Fin (Module.finrank K A.TangentSpace)) (M.W.presheaf.stalk η) Ω[M.W.presheaf.stalk η ⁄ R]) : diffFormOrderAt M ω η hη b₁ = diffFormOrderAt M ω η hη b₂ := by
  have : IsDiscreteValuationRing (M.W.presheaf.stalk η) := isDiscreteValuationRing_stalk_of_isGenericPointOfSpecialFiber _ hη; have : Algebra.FormallyEtale (M.W.presheaf.stalk η) M.W.functionField := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  let O := M.W.presheaf.stalk η; let FW := M.W.functionField; let b₁W := TauCeti.kaehlerBasisOfFormallyEtale R O FW b₁; let b₂W := TauCeti.kaehlerBasisOfFormallyEtale R O FW b₂
  let u : Oˣ := (isUnit_iff_exists_inv.mpr ⟨(b₁.toMatrix b₂).det, by rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]⟩).unit
  have hmul : (b₂W.toMatrix (M.transportInvariantBasis ω)).det = algebraMap O FW (u : O) * (b₁W.toMatrix (M.transportInvariantBasis ω)).det := by
    have hdet : algebraMap O FW (u : O) = (b₂W.toMatrix b₁W).det := by change algebraMap O FW (b₂.toMatrix b₁).det = _; rw [← Module.Basis.det_apply b₂, ← TauCeti.kaehlerBasisOfFormallyEtale_det_map R O FW b₂ b₁]; simp_rw [← TauCeti.kaehlerBasisOfFormallyEtale_apply R O FW b₁]; rw [← Module.Basis.det_apply b₂W]
    rw [hdet, ← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix]
  have hu0 : algebraMap O FW (u : O) ≠ 0 := (map_ne_zero_iff (algebraMap O FW) (IsFractionRing.injective O FW)).mpr u.ne_zero
  dsimp only [diffFormOrderAt]; rw [← zero_add (dvrOrder O FW _), ← (dvrOrder_eq_zero_iff O FW hu0).mpr ⟨u, rfl⟩, ← dvrOrder_mul O FW]; congr 1; exact hmul.symm

/-- The order of `ω` along `M.W` at a generic point `η` of `M.W_s`. -/
def diffFormOrder (M : SmoothGenericModel R K A) (ω : InvariantKaehlerBasis K A) (η : M.W) (hη : IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) η) : ℤ := diffFormOrderAt M ω η hη (M.stalkKaehlerBasis η)

@[simp] theorem diffFormOrder_eq_diffFormOrderAt (M : SmoothGenericModel R K A) (ω : InvariantKaehlerBasis K A) (η : M.W) (hη : IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) η) (b : Module.Basis (Fin (Module.finrank K A.TangentSpace)) (M.W.presheaf.stalk η) Ω[M.W.presheaf.stalk η ⁄ R]) : diffFormOrder M ω η hη = diffFormOrderAt M ω η hη b := diffFormOrderAt_eq_of_basis M ω η hη _ b
end DiffFormOrder

/-! ### 4. Translation, open-immersion, and `S`-birational invariance -/
section Invariance
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {A : AbelianVariety K}

private lemma mapSemilinear_leftTranslation_inv (ω : InvariantKaehlerBasis K A) (a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) (i : Fin (Module.finrank K A.TangentSpace)) :
    have : IsDominant (TauCeti.leftTranslation a).inv.left := inferInstance; have : (TauCeti.leftTranslation a).inv.left.IsOver (Spec (.of K)) := ⟨Over.w _⟩; KaehlerDifferential.mapSemilinear ((TauCeti.leftTranslation a).inv.left.functionFieldAlgHom K) (ω.basis i) = ω.basis i := by
  have : IsDominant (TauCeti.leftTranslation a).hom.left := inferInstance; have : (TauCeti.leftTranslation a).hom.left.IsOver (Spec (.of K)) := ⟨Over.w _⟩; have : IsDominant (TauCeti.leftTranslation a).inv.left := inferInstance; have : (TauCeti.leftTranslation a).inv.left.IsOver (Spec (.of K)) := ⟨Over.w _⟩
  have hcomp : ((TauCeti.leftTranslation a).inv.left.functionFieldAlgHom K).comp ((TauCeti.leftTranslation a).hom.left.functionFieldAlgHom K) = AlgHom.id K _ := by rw [← Scheme.Hom.functionFieldAlgHom_comp]; convert Scheme.Hom.functionFieldAlgHom_id (k := K) (X := A.toScheme); rw [← Over.comp_left, Iso.inv_hom_id]; rfl
  have h1 : KaehlerDifferential.mapSemilinear ((TauCeti.leftTranslation a).hom.left.functionFieldAlgHom K) (ω.basis i) = ω.basis i := by convert ω.map_leftTranslation a i
  calc KaehlerDifferential.mapSemilinear ((TauCeti.leftTranslation a).inv.left.functionFieldAlgHom K) (ω.basis i) = KaehlerDifferential.mapSemilinear _ (KaehlerDifferential.mapSemilinear ((TauCeti.leftTranslation a).hom.left.functionFieldAlgHom K) (ω.basis i)) := by rw [h1]
    _ = ω.basis i := by rw [← KaehlerDifferential.mapSemilinear_comp_apply, hcomp, KaehlerDifferential.mapSemilinear_id_apply]

/-- **Translation invariance of `diffFormOrder`:** translating `M` by `a ∈ A(K)` preserves `diffFormOrder`. -/
theorem diffFormOrder_translate (M : SmoothGenericModel R K A) (ω : InvariantKaehlerBasis K A) (a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) (η : M.W) (hη : IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) η) : diffFormOrder (M.translate a) ω η hη = diffFormOrder M ω η hη := by
  have : IsDominant (TauCeti.leftTranslation a).inv.left := inferInstance; have : (TauCeti.leftTranslation a).inv.left.IsOver (Spec (.of K)) := ⟨Over.w _⟩; let τ := (TauCeti.leftTranslation a).inv.left.functionFieldAlgHom K
  have hτ_eq (x) : (M.translate a).functionFieldIso.hom x = τ (M.functionFieldIso.hom x) := by
    let g : A.toScheme ⟶ A.toScheme := (TauCeti.leftTranslation a).inv.left; let U' := g ⁻¹ᵁ M.U; have : IsIntegral (Over.mk (M.U.ι ≫ A.toOver.hom)).left := M.isIntegral_U; have : Nonempty U'.toScheme := (M.translate a).nonempty_U; have : IsIntegral U'.toScheme := isIntegral_of_isOpenImmersion U'.ι
    have : IsIso g := ⟨⟨(TauCeti.leftTranslation a).hom.left, by rw [← Over.comp_left, (TauCeti.leftTranslation a).inv_hom_id, Over.id_left], by rw [← Over.comp_left, (TauCeti.leftTranslation a).hom_inv_id, Over.id_left]⟩⟩
    have : IsOpenImmersion g := IsOpenImmersion.of_isIso _; have : IsDominant U'.ι := SmoothGenericModel.isDominant_of_isOpenImmersion_nonempty U'.ι; have : IsIso U'.ι.functionFieldMap := inferInstance
    let L := IsOpenImmersion.lift M.U.ι (U'.ι ≫ g) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2); have hfac : L ≫ M.U.ι = U'.ι ≫ g := IsOpenImmersion.lift_fac _ _ _
    have : IsOpenImmersion (L ≫ M.U.ι) := by rw [hfac]; infer_instance
    have : IsOpenImmersion L := IsOpenImmersion.of_comp L M.U.ι; have : IsDominant L := SmoothGenericModel.isDominant_of_isOpenImmersion_nonempty L
    have hff : M.U.ι.functionFieldMap ≫ L.functionFieldMap = g.functionFieldMap ≫ U'.ι.functionFieldMap := by rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp]; congr 1
    have hinv : inv M.U.ι.functionFieldMap ≫ g.functionFieldMap = L.functionFieldMap ≫ inv U'.ι.functionFieldMap := by rw [IsIso.inv_comp_eq, ← Category.assoc, hff, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    have hcomp'' : (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))).functionFieldMap ≫ (L ≫ M.genericIso.inv.left).functionFieldMap ≫ inv U'.ι.functionFieldMap =
        (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))).functionFieldMap ≫ M.genericIso.inv.left.functionFieldMap ≫ inv M.U.ι.functionFieldMap ≫ g.functionFieldMap := by rw [Scheme.Hom.functionFieldMap_comp, Category.assoc, ← hinv]
    have hgoal := ConcreteCategory.congr_hom hcomp'' x; dsimp only [L, U', g] at hgoal
    dsimp only [SmoothGenericModel.functionFieldIso, SmoothGenericModel.translate, asIso, Iso.trans_inv, Over.comp_left, τ]
    simp only [CommRingCat.hom_comp, Scheme.Hom.functionFieldAlgHom_apply] at hgoal ⊢; convert hgoal; rfl
  have hbasis_eq : (M.translate a).transportInvariantBasis ω = M.transportInvariantBasis ω := by
    let : Algebra R A.toScheme.functionField := Algebra.compHom _ (algebraMap R K); have : IsScalarTower R K A.toScheme.functionField := .of_algebraMap_eq' rfl
    have halg : M.functionFieldAlgEquiv.symm.toAlgHom = ((M.translate a).functionFieldAlgEquiv.symm.toAlgHom).comp (τ.restrictScalars R) := by ext y; exact (AlgEquiv.symm_apply_apply (M.translate a).functionFieldAlgEquiv _).symm.trans (congrArg (M.translate a).functionFieldAlgEquiv.symm ((hτ_eq (M.functionFieldAlgEquiv.symm y)).trans (congrArg τ (M.functionFieldAlgEquiv.apply_symm_apply y))))
    ext i; dsimp only [SmoothGenericModel.transportInvariantBasis]; erw [mapBasisKaehlerEquiv_apply, mapBasisKaehlerEquiv_apply, Module.Basis.map_apply]
    have hK_comm : (kaehlerBaseLocalizationEquiv R K A.toScheme.functionField).symm (ω.basis i) = KaehlerDifferential.mapSemilinear (τ.restrictScalars R) ((kaehlerBaseLocalizationEquiv R K A.toScheme.functionField).symm (ω.basis i)) := by
      apply (kaehlerBaseLocalizationEquiv R K A.toScheme.functionField).injective; change KaehlerDifferential.map R K _ _ _ = KaehlerDifferential.map R K _ _ _
      have hmap : ∀ u : Ω[A.toScheme.functionField ⁄ R], KaehlerDifferential.map R K _ _ (KaehlerDifferential.mapSemilinear (τ.restrictScalars R) u) = KaehlerDifferential.mapSemilinear τ (KaehlerDifferential.map R K _ _ u) := fun u ↦ by
        induction (KaehlerDifferential.span_range_derivation R A.toScheme.functionField ▸ Submodule.mem_top : u ∈ Submodule.span A.toScheme.functionField (Set.range (KaehlerDifferential.D R _))) using Submodule.span_induction with
        | mem _ h => obtain ⟨x, rfl⟩ := h; rw [KaehlerDifferential.mapSemilinear_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D, KaehlerDifferential.mapSemilinear_D]; rfl
        | zero => simp only [map_zero] | add _ _ _ _ ha hb => simp only [map_add, ha, hb] | smul c _ _ ha => rw [KaehlerDifferential.mapSemilinear_smul, LinearMap.map_smul, LinearMap.map_smul, KaehlerDifferential.mapSemilinear_smul, ha]; rfl
      rw [hmap, show KaehlerDifferential.map R K _ _ ((kaehlerBaseLocalizationEquiv R K _).symm (ω.basis i)) = kaehlerBaseLocalizationEquiv R K _ ((kaehlerBaseLocalizationEquiv R K _).symm (ω.basis i)) from rfl, LinearEquiv.apply_symm_apply]; exact (mapSemilinear_leftTranslation_inv ω a i).symm
    (conv_lhs => rw [hK_comm]; rw [← KaehlerDifferential.mapSemilinear_comp_apply, ← halg]); rfl
  rw [diffFormOrder_eq_diffFormOrderAt (M.translate a) ω η hη (M.stalkKaehlerBasis η)]; dsimp only [diffFormOrder, diffFormOrderAt]; simp_rw [hbasis_eq]; rfl

private lemma diffFormOrder_eq_of_stalkAlgEquiv (M₁ M₂ : SmoothGenericModel R K A) (ω : InvariantKaehlerBasis K A) {η₁ : M₁.W} (hη₁ : IsGenericPointOfSpecialFiber (M₁.W ↘ Spec (.of R)) η₁) {η₂ : M₂.W} (hη₂ : IsGenericPointOfSpecialFiber (M₂.W ↘ Spec (.of R)) η₂)
    (eO : M₂.W.presheaf.stalk η₂ ≃ₐ[R] M₁.W.presheaf.stalk η₁) (eF : M₂.W.functionField ≃ₐ[R] M₁.W.functionField) (hcomm : ∀ a : M₂.W.presheaf.stalk η₂, eF (algebraMap _ M₂.W.functionField a) = algebraMap _ M₁.W.functionField (eO a)) (hmark : ∀ x : M₂.W.functionField, M₁.functionFieldAlgEquiv (eF x) = M₂.functionFieldAlgEquiv x) :
    diffFormOrder M₁ ω η₁ hη₁ = diffFormOrder M₂ ω η₂ hη₂ := by
  have : IsDiscreteValuationRing (M₁.W.presheaf.stalk η₁) := isDiscreteValuationRing_stalk_of_isGenericPointOfSpecialFiber _ hη₁; have : IsDiscreteValuationRing (M₂.W.presheaf.stalk η₂) := isDiscreteValuationRing_stalk_of_isGenericPointOfSpecialFiber _ hη₂
  have : Algebra.FormallyEtale (M₁.W.presheaf.stalk η₁) M₁.W.functionField := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _); have : Algebra.FormallyEtale (M₂.W.presheaf.stalk η₂) M₂.W.functionField := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  let b₂ := M₂.stalkKaehlerBasis η₂; let b₁ := mapBasisKaehlerEquiv eO b₂; rw [diffFormOrder_eq_diffFormOrderAt M₁ ω η₁ hη₁ b₁]; let b₁W := TauCeti.kaehlerBasisOfFormallyEtale R (M₁.W.presheaf.stalk η₁) M₁.W.functionField b₁; let b₂W := TauCeti.kaehlerBasisOfFormallyEtale R (M₂.W.presheaf.stalk η₂) M₂.W.functionField b₂
  have hcomp1 : (IsScalarTower.toAlgHom R (M₁.W.presheaf.stalk η₁) M₁.W.functionField).comp eO.toAlgHom = eF.toAlgHom.comp (IsScalarTower.toAlgHom R (M₂.W.presheaf.stalk η₂) M₂.W.functionField) := AlgHom.ext fun a ↦ (hcomm a).symm
  have heF_b (i) : KaehlerDifferential.mapSemilinear eF.toAlgHom (b₂W i) = b₁W i := by simp only [b₁W, b₂W, b₁, TauCeti.kaehlerBasisOfFormallyEtale_apply, mapBasisKaehlerEquiv_apply, ← KaehlerDifferential.mapSemilinear_toAlgHom_apply, ← KaehlerDifferential.mapSemilinear_comp_apply]; rw [hcomp1]
  let : Algebra R A.toScheme.functionField := Algebra.compHom _ (algebraMap R K); have hcomp2 : M₁.functionFieldAlgEquiv.symm.toAlgHom = eF.toAlgHom.comp M₂.functionFieldAlgEquiv.symm.toAlgHom := by ext y; apply M₁.functionFieldAlgEquiv.injective; change M₁.functionFieldAlgEquiv (M₁.functionFieldAlgEquiv.symm y) = M₁.functionFieldAlgEquiv (eF (M₂.functionFieldAlgEquiv.symm y)); rw [hmark, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  have heF_ω (i) : KaehlerDifferential.mapSemilinear eF.toAlgHom (M₂.transportInvariantBasis ω i) = M₁.transportInvariantBasis ω i := by simp only [SmoothGenericModel.transportInvariantBasis, mapBasisKaehlerEquiv_apply, Module.Basis.map_apply, ← KaehlerDifferential.mapSemilinear_comp_apply]; rw [← hcomp2]
  have hmat : b₁W.toMatrix (M₁.transportInvariantBasis ω) = (b₂W.toMatrix (M₂.transportInvariantBasis ω)).map eF.toRingHom := by ext i j; rw [Module.Basis.toMatrix_apply, ← heF_ω, ← b₂W.sum_repr (M₂.transportInvariantBasis ω j), map_sum]; simp_rw [KaehlerDifferential.mapSemilinear_smul, heF_b]; simp [Module.Basis.toMatrix_apply, Finsupp.single_apply]
  have hdet : (b₁W.toMatrix (M₁.transportInvariantBasis ω)).det = eF ((b₂W.toMatrix (M₂.transportInvariantBasis ω)).det) := by rw [hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  dsimp only [diffFormOrder, diffFormOrderAt]; convert dvrOrder_map_algEquiv eO.toRingEquiv eF.toRingEquiv hcomm (det_toMatrix_ne_zero b₂W (M₂.transportInvariantBasis ω))

private lemma openImmersion_stalk_comm {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (j : X ⟶ Y) [IsOpenImmersion j] (x : X) (a : Y.presheaf.stalk (j x)) : j.functionFieldMap (algebraMap (Y.presheaf.stalk (j x)) Y.functionField a) = algebraMap (X.presheaf.stalk x) X.functionField (j.stalkMap x a) := by
  have : Nonempty X := ⟨x⟩; have : IsDominant j := SmoothGenericModel.isDominant_of_isOpenImmersion_nonempty j
  have hcat : Y.presheaf.stalkSpecializes (genericPoint_specializes (j x)) ≫ j.functionFieldMap = j.stalkMap x ≫ X.presheaf.stalkSpecializes (genericPoint_specializes x) := by
    refine Y.presheaf.stalk_hom_ext fun U hU ↦ ?_; have : Nonempty U := ⟨⟨j x, hU⟩⟩; have : Nonempty (j ⁻¹ᵁ U) := ⟨⟨x, hU⟩⟩
    have hgY := TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_top (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U); have hgX := TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_top (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem (j ⁻¹ᵁ U))
    have h2 : Y.presheaf.germ U (genericPoint Y) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U) ≫ j.functionFieldMap = j.app U ≫ X.presheaf.germ (j ⁻¹ᵁ U) (genericPoint X) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _) := by
      have happ_gen {f g : Spec X.functionField ⟶ Y} (h : f = g) (hf : f ⁻¹ᵁ U = ⊤) (hg : g ⁻¹ᵁ U = ⊤) : f.app U ≫ (Spec X.functionField).presheaf.map (eqToHom hf.symm).op = g.app U ≫ (Spec X.functionField).presheaf.map (eqToHom hg.symm).op := by subst h; rfl
      have htop_id (α : (⊤ : (Spec X.functionField).Opens) ⟶ ⊤) : (Spec X.functionField).presheaf.map α.op = 𝟙 _ := by rw [Subsingleton.elim α (𝟙 ⊤), op_id, CategoryTheory.Functor.map_id]
      have htopL : (Spec.map j.functionFieldMap ≫ Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ U = ⊤ := by rw [Scheme.Hom.comp_preimage, hgY, Scheme.Hom.preimage_top]
      have htopL' : Spec.map j.functionFieldMap ⁻¹ᵁ Y.fromSpecStalk (genericPoint Y) ⁻¹ᵁ U = ⊤ := by rw [hgY, Scheme.Hom.preimage_top]
      have htopR : (X.fromSpecStalk (genericPoint X) ≫ j) ⁻¹ᵁ U = ⊤ := by rw [Scheme.Hom.comp_preimage, hgX]
      have happ := happ_gen (Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk j) htopL htopR
      have hL0 : (Spec.map j.functionFieldMap ≫ Y.fromSpecStalk (genericPoint Y)).app U ≫ (Spec X.functionField).presheaf.map (eqToHom htopL.symm).op = (Y.fromSpecStalk (genericPoint Y)).app U ≫ (Spec.map j.functionFieldMap).app _ ≫ (Spec X.functionField).presheaf.map (eqToHom htopL'.symm).op := by rw [Scheme.Hom.comp_app]; erw [Category.assoc]
      have hL1 : (Y.fromSpecStalk (genericPoint Y)).app U ≫ (Spec.map j.functionFieldMap).app _ ≫ (Spec X.functionField).presheaf.map (eqToHom htopL'.symm).op = Y.germToFunctionField U ≫ j.functionFieldMap ≫ (Scheme.ΓSpecIso X.functionField).inv := by
        have hsub : eqToHom htopL'.symm ≫ (Opens.map (Spec.map j.functionFieldMap).base).map (homOfLE (le_top : Y.fromSpecStalk (genericPoint Y) ⁻¹ᵁ U ≤ ⊤)) = eqToHom (Scheme.Hom.preimage_top (Spec.map j.functionFieldMap)).symm := Subsingleton.elim _ _
        rw [Scheme.fromSpecStalk_app (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U), Category.assoc, Category.assoc, (Spec.map j.functionFieldMap).naturality_assoc, ← CategoryTheory.Functor.map_comp, ← op_comp]; erw [hsub, Scheme.ΓSpecIso_inv_naturality]; rfl
      have hR0 : (X.fromSpecStalk (genericPoint X) ≫ j).app U ≫ (Spec X.functionField).presheaf.map (eqToHom htopR.symm).op = j.app U ≫ (X.fromSpecStalk (genericPoint X)).app (j ⁻¹ᵁ U) ≫ (Spec X.functionField).presheaf.map (eqToHom hgX.symm).op := by rw [Scheme.Hom.comp_app]; erw [Category.assoc]
      have hR1 : j.app U ≫ (X.fromSpecStalk (genericPoint X)).app (j ⁻¹ᵁ U) ≫ (Spec X.functionField).presheaf.map (eqToHom hgX.symm).op = j.app U ≫ X.germToFunctionField (j ⁻¹ᵁ U) ≫ (Scheme.ΓSpecIso X.functionField).inv := by rw [Scheme.fromSpecStalk_app (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem (j ⁻¹ᵁ U)), Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp, ← op_comp]; erw [htop_id, Category.comp_id]
      rw [hL0, hL1, hR0, hR1] at happ; exact (cancel_mono (Scheme.ΓSpecIso X.functionField).inv).mp (by simpa only [Category.assoc] using happ)
    rw [Y.presheaf.germ_stalkSpecializes_assoc hU _, h2, j.germ_stalkMap_assoc, X.presheaf.germ_stalkSpecializes (show x ∈ j ⁻¹ᵁ U from hU) _]
  exact ConcreteCategory.congr_hom hcat a

/-- **Open-immersion invariance of `diffFormOrder`.** -/
theorem diffFormOrder_of_isOpenImmersion (M₁ M₂ : SmoothGenericModel R K A) (ω : InvariantKaehlerBasis K A) (j : M₁.W ⟶ M₂.W) [IsOpenImmersion j] [j.IsOver (Spec (.of R))]
    (hj : ∀ x : M₂.W.functionField, M₁.functionFieldAlgEquiv (j.functionFieldMap x) = M₂.functionFieldAlgEquiv x) {η₁ : M₁.W} (hη₁ : IsGenericPointOfSpecialFiber (M₁.W ↘ Spec (.of R)) η₁) (hη₂ : IsGenericPointOfSpecialFiber (M₂.W ↘ Spec (.of R)) (j η₁)) : diffFormOrder M₁ ω η₁ hη₁ = diffFormOrder M₂ ω (j η₁) hη₂ :=
  have : IsDominant j := SmoothGenericModel.isDominant_of_isOpenImmersion_nonempty j; let eF : M₂.W.functionField ≃ₐ[R] M₁.W.functionField := AlgEquiv.ofRingEquiv (f := (asIso j.functionFieldMap).commRingCatIsoToRingEquiv) (j.functionFieldMap_algebraMap R)
  diffFormOrder_eq_of_stalkAlgEquiv M₁ M₂ ω hη₁ hη₂ (j.stalkAlgEquivOfIsOpenImmersion R η₁) eF (fun a ↦ by simp only [Scheme.Hom.stalkAlgEquivOfIsOpenImmersion_apply]; exact openImmersion_stalk_comm j η₁ a) (fun x ↦ hj x)

/-- **`S`-birational translation invariance (BLR §4.3).** -/
theorem diffFormOrder_of_sBirationalIso_translate (M₁ M₂ : SmoothGenericModel R K A) (ω : InvariantKaehlerBasis K A) (e : SBirationalIso (Over.mk (M₁.W ↘ Spec (.of R))) (Over.mk (M₂.W ↘ Spec (.of R)))) (a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) {η₁ : M₁.W} (hη₁_mem : η₁ ∈ e.source)
    (hη₁ : IsGenericPointOfSpecialFiber (M₁.W ↘ Spec (.of R)) η₁) (hη₂ : IsGenericPointOfSpecialFiber (M₂.W ↘ Spec (.of R)) (e.toPartialMap.hom ⟨η₁, hη₁_mem⟩))
    (he_mark : ∀ x : M₂.W.functionField, have : IsIntegral (Over.mk (M₁.W ↘ Spec (.of R))).left := M₁.isIntegral; have : IsIntegral (Over.mk (M₂.W ↘ Spec (.of R))).left := M₂.isIntegral; have : Nonempty e.source.toScheme := ⟨⟨η₁, hη₁_mem⟩⟩; have : IsIntegral e.source.toScheme := isIntegral_of_isOpenImmersion e.source.ι
      have : Nonempty e.toPartialMap.domain.toScheme := ⟨⟨η₁, hη₁_mem⟩⟩; have : IsIntegral e.toPartialMap.domain.toScheme := isIntegral_of_isOpenImmersion e.toPartialMap.domain.ι; have : IsOpenImmersion e.toPartialMap.hom := by dsimp [SBirationalIso.toPartialMap]; infer_instance
      have : IsSchemeTheoreticallyDominant e.source.ι := e.sDense_source.isSchemeTheoreticallyDominant; have : IsDominant e.source.ι := inferInstance; have : IsDominant e.toPartialMap.hom := SmoothGenericModel.isDominant_of_isOpenImmersion_nonempty _
      M₁.functionFieldAlgEquiv (inv e.source.ι.functionFieldMap (e.toPartialMap.hom.functionFieldMap x)) = (M₂.translate a).functionFieldAlgEquiv x) : diffFormOrder M₁ ω η₁ hη₁ = diffFormOrder M₂ ω (e.toPartialMap.hom ⟨η₁, hη₁_mem⟩) hη₂ := by
  have : IsIntegral (Over.mk (M₁.W ↘ Spec (.of R))).left := M₁.isIntegral; have : IsIntegral (Over.mk (M₂.W ↘ Spec (.of R))).left := M₂.isIntegral; have : Nonempty e.toPartialMap.domain.toScheme := ⟨⟨η₁, hη₁_mem⟩⟩; have : IsIntegral e.toPartialMap.domain.toScheme := isIntegral_of_isOpenImmersion e.toPartialMap.domain.ι; have : IsOpenImmersion e.toPartialMap.hom := by dsimp [SBirationalIso.toPartialMap]; infer_instance
  have : e.toPartialMap.domain.ι.IsOver (Spec (.of R)) := ⟨rfl⟩; have : e.toPartialMap.hom.IsOver (Spec (.of R)) := ⟨e.toPartialMap.over⟩; have : IsSchemeTheoreticallyDominant e.toPartialMap.domain.ι := e.sDense_source.isSchemeTheoreticallyDominant; have : IsDominant e.toPartialMap.domain.ι := inferInstance; have : IsDominant e.toPartialMap.hom := SmoothGenericModel.isDominant_of_isOpenImmersion_nonempty _
  let η₀ : e.toPartialMap.domain.toScheme := ⟨η₁, hη₁_mem⟩; let eO : M₂.W.presheaf.stalk (e.toPartialMap.hom η₀) ≃ₐ[R] M₁.W.presheaf.stalk (e.toPartialMap.domain.ι η₀) := (e.toPartialMap.hom.stalkAlgEquivOfIsOpenImmersion R η₀).trans (e.toPartialMap.domain.ι.stalkAlgEquivOfIsOpenImmersion R η₀).symm
  let eF1 : M₂.W.functionField ≃ₐ[R] e.toPartialMap.domain.toScheme.functionField := AlgEquiv.ofRingEquiv (f := (asIso e.toPartialMap.hom.functionFieldMap).commRingCatIsoToRingEquiv) (e.toPartialMap.hom.functionFieldMap_algebraMap R)
  let eF2 : M₁.W.functionField ≃ₐ[R] e.toPartialMap.domain.toScheme.functionField := AlgEquiv.ofRingEquiv (f := (asIso e.toPartialMap.domain.ι.functionFieldMap).commRingCatIsoToRingEquiv) (e.toPartialMap.domain.ι.functionFieldMap_algebraMap R)
  have hcomm (z) : (eF1.trans eF2.symm) (algebraMap _ M₂.W.functionField z) = algebraMap _ M₁.W.functionField (eO z) := by
    apply eF2.injective; simp only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]; erw [openImmersion_stalk_comm e.toPartialMap.hom η₀ z, openImmersion_stalk_comm e.toPartialMap.domain.ι η₀ (eO z)]; congr 1
    exact (Scheme.Hom.stalkAlgEquivOfIsOpenImmersion_apply (k := R) e.toPartialMap.hom η₀ z).symm.trans ((AlgEquiv.apply_symm_apply (e.toPartialMap.domain.ι.stalkAlgEquivOfIsOpenImmersion R η₀) _).symm.trans (Scheme.Hom.stalkAlgEquivOfIsOpenImmersion_apply (k := R) e.toPartialMap.domain.ι η₀ (eO z)))
  rw [← diffFormOrder_translate M₂ ω a (e.toPartialMap.hom η₀) hη₂]; exact diffFormOrder_eq_of_stalkAlgEquiv M₁ (M₂.translate a) ω hη₁ hη₂ eO (eF1.trans eF2.symm) hcomm he_mark
end Invariance

/-! ### 5. Regularity criterion at `η` and Hartogs extension across codimension `≥ 2` (BLR §4.3) -/
section RegularityAndHartogs
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] {A : AbelianVariety K}

/-- At `η` of `M.W_s`, regularity implies `0 ≤ diffFormOrder`, and `= 0` iff `ω` gives an `𝒪_{W,η}`-basis. -/
theorem diffFormOrder_nonneg_and_eq_zero_iff_basis (M : SmoothGenericModel R K A) (ω : InvariantKaehlerBasis K A) (η : M.W) (hη : IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) η) (hreg : ∀ i, M.transportInvariantBasis ω i ∈ Set.range (rationalDifferentialStalk R η)) :
    0 ≤ diffFormOrder M ω η hη ∧ (diffFormOrder M ω η hη = 0 ↔ ∃ v : Module.Basis (Fin (Module.finrank K A.TangentSpace)) (M.W.presheaf.stalk η) Ω[M.W.presheaf.stalk η ⁄ R], ∀ i, rationalDifferentialStalk R η ((M.W.relativeDifferentialsStalkEquiv R η).symm (v i)) = M.transportInvariantBasis ω i) := by
  have : IsDiscreteValuationRing (M.W.presheaf.stalk η) := isDiscreteValuationRing_stalk_of_isGenericPointOfSpecialFiber _ hη; have : Algebra.FormallyEtale (M.W.presheaf.stalk η) M.W.functionField := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _); let O := M.W.presheaf.stalk η; let FW := M.W.functionField; let b := M.stalkKaehlerBasis η; let bW := TauCeti.kaehlerBasisOfFormallyEtale R O FW b
  have hreg' (i) : ∃ u : Ω[O ⁄ R], KaehlerDifferential.map R R O FW u = M.transportInvariantBasis ω i := by obtain ⟨s, hs⟩ := hreg i; exact ⟨M.W.relativeDifferentialsStalkEquiv R η s, by rw [← TauCeti.AlgebraicGeometry.rationalDifferentialStalk_symm_apply R η, LinearEquiv.symm_apply_apply, hs]⟩
  choose u hu using hreg'; let C : Matrix _ _ O := fun i j ↦ b.repr (u j) i
  have hdet : (bW.toMatrix (M.transportInvariantBasis ω)).det = algebraMap O FW C.det := by have hcon : bW.toMatrix (M.transportInvariantBasis ω) = C.map (algebraMap O FW) := (by ext i j; rw [Module.Basis.toMatrix_apply, ← hu j, TauCeti.kaehlerBasisOfFormallyEtale_repr_map]; rfl); rw [hcon, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  refine ⟨by rw [diffFormOrder, diffFormOrderAt, dvrOrder_nonneg_iff, hdet]; exact ⟨C.det, rfl⟩, ⟨fun h0 ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩⟩
  · rw [diffFormOrder, diffFormOrderAt, dvrOrder_eq_zero_iff, hdet] at h0; obtain ⟨u₀, hu₀⟩ := h0; have hdetU : IsUnit C.det := IsFractionRing.injective O FW hu₀ ▸ u₀.isUnit; have hCl : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hdetU; have hCr : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hdetU
    refine ⟨Module.Basis.mk (v := u) (Fintype.linearIndependent_iff.mpr fun g hg ↦ by
      have h1 : ∑ j, g j • (∑ i, C i j • b i) = 0 := (Finset.sum_congr rfl fun j _ ↦ by dsimp only [C]; rw [b.sum_repr]).trans hg; simp_rw [Finset.smul_sum, smul_smul, mul_comm (g _)] at h1; rw [Finset.sum_comm] at h1
      have hmul : C *ᵥ g = 0 := funext fun i ↦ Fintype.linearIndependent_iff.mp b.linearIndependent (C *ᵥ g) (by simp_rw [Matrix.mulVec, dotProduct, Finset.sum_smul]; exact h1) i; exact congrFun (show g = 0 by rw [← Matrix.one_mulVec g, ← hCl, ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]))
      (fun m _ ↦ by
        let x : Fin _ → O := C⁻¹ *ᵥ (fun i ↦ b.repr m i); have hm : ∑ j, x j • u j = m := by
          have h1 : ∑ j, x j • u j = ∑ j, ∑ i, (C i j * x j) • b i := Finset.sum_congr rfl fun j _ ↦ (by rw [← b.sum_repr (u j), Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm])
          rw [h1, Finset.sum_comm]; have h2 : ∀ i, (∑ j, C i j * x j) = b.repr m i := congrFun (by change C *ᵥ x = _; dsimp [x]; rw [Matrix.mulVec_mulVec, hCr, Matrix.one_mulVec]); simp_rw [← Finset.sum_smul, h2, b.sum_repr]
        exact hm ▸ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)), fun i ↦ by rw [TauCeti.AlgebraicGeometry.rationalDifferentialStalk_symm_apply, Module.Basis.coe_mk]; exact hu i⟩
  · rw [diffFormOrder_eq_diffFormOrderAt M ω η hη v, diffFormOrderAt]; have hmat1 : (TauCeti.kaehlerBasisOfFormallyEtale R O FW v).toMatrix (M.transportInvariantBasis ω) = 1 := by ext i j; rw [Module.Basis.toMatrix_apply, show M.transportInvariantBasis ω j = TauCeti.kaehlerBasisOfFormallyEtale R O FW v j by rw [TauCeti.kaehlerBasisOfFormallyEtale_apply, ← TauCeti.AlgebraicGeometry.rationalDifferentialStalk_symm_apply, hv j], Module.Basis.repr_self, Finsupp.single_apply]; simp [Matrix.one_apply, eq_comm]
    rw [dvrOrder_eq_zero_iff]; exact ⟨1, by rw [hmat1, Matrix.det_one]; simp⟩

/-- On the generic fibre `M.W_K`, `M.transportInvariantBasis ω` is regular at every point `x`. -/
theorem transportInvariantBasis_mem_range_rationalDifferentialStalk_of_ne_closedPoint (M : SmoothGenericModel R K A) (ω : InvariantKaehlerBasis K A) {x : M.W} (hx : (M.W ↘ Spec (.of R)) x ≠ closedPoint R) (i : Fin (Module.finrank K A.TangentSpace)) :
    M.transportInvariantBasis ω i ∈ Set.range (rationalDifferentialStalk R x) := by
  have : IsOpenImmersion (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))) := TauCeti.isOpenImmersion_genericFiberι R K _; have : IsIntegral (Over.mk (M.U.ι ≫ A.toOver.hom)).left := M.isIntegral_U; let ιK := TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))
  obtain ⟨xK, rfl⟩ : x ∈ Set.range ιK := by dsimp only [ιK, TauCeti.genericFiberι]; rw [Scheme.Pullback.range_fst]; exact (mem_opensRange_specAlgebraMap_iff R K _).mpr hx
  let fWA : (TauCeti.genericFiber R K (M.W ↘ Spec (.of R))).left ⟶ A.toScheme := M.genericIso.hom.left ≫ M.U.ι; have : IsDominant fWA := SmoothGenericModel.isDominant_of_isOpenImmersion_nonempty fWA; let y := fWA xK
  obtain ⟨sA, hsA⟩ : ω.basis i ∈ LinearMap.range (rationalDifferentialStalk K y) := (ω.span_eq_range_rationalDifferentialStalk y) ▸ Submodule.subset_span ⟨i, rfl⟩
  let : Algebra R (A.toScheme.presheaf.stalk y) := Algebra.compHom _ (algebraMap R K); have : IsScalarTower R K (A.toScheme.presheaf.stalk y) := .of_algebraMap_eq' rfl; let : Algebra R A.toScheme.functionField := Algebra.compHom _ (algebraMap R K); have : IsScalarTower R K A.toScheme.functionField := .of_algebraMap_eq' rfl
  have : IsScalarTower R (A.toScheme.presheaf.stalk y) A.toScheme.functionField := .of_algebraMap_eq fun r ↦ by change algebraMap K A.toScheme.functionField (algebraMap R K r) = _; rw [IsScalarTower.algebraMap_apply K (A.toScheme.presheaf.stalk y) A.toScheme.functionField]; rfl
  obtain ⟨uK, huK⟩ := KaehlerDifferential.map_surjective R K (A.toScheme.presheaf.stalk y) (A.toScheme.relativeDifferentialsStalkEquiv K y sA); let eCat : A.toScheme.presheaf.stalk y ≅ M.W.presheaf.stalk (ιK xK) := asIso (fWA.stalkMap xK) ≪≫ (asIso (ιK.stalkMap xK)).symm
  have hff_eq : M.functionFieldIso.hom = ιK.functionFieldMap ≫ inv fWA.functionFieldMap := by
    have hmid : M.genericIso.hom.left.functionFieldMap ≫ M.genericIso.inv.left.functionFieldMap = 𝟙 _ := by rw [← Scheme.Hom.functionFieldMap_comp]; convert Scheme.Hom.functionFieldMap_id; rw [← Over.comp_left, M.genericIso.inv_hom_id]; rfl
    have hinv : M.genericIso.inv.left.functionFieldMap ≫ inv M.U.ι.functionFieldMap = inv fWA.functionFieldMap := IsIso.eq_inv_of_hom_inv_id (by dsimp only [fWA]; rw [Scheme.Hom.functionFieldMap_comp, Category.assoc, reassoc_of% hmid, IsIso.hom_inv_id]); dsimp only [SmoothGenericModel.functionFieldIso, asIso]; rw [hinv]
  have hcomm_cat : A.toScheme.presheaf.stalkSpecializes (genericPoint_specializes y) ≫ M.functionFieldIso.inv = eCat.hom ≫ M.W.presheaf.stalkSpecializes (genericPoint_specializes (ιK xK)) := by
    have hinv : M.functionFieldIso.inv = fWA.functionFieldMap ≫ inv ιK.functionFieldMap := Iso.inv_ext (by dsimp only [SmoothGenericModel.functionFieldIso, asIso] at hff_eq ⊢; rw [hff_eq, Category.assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id])
    have h1 : A.toScheme.presheaf.stalkSpecializes (genericPoint_specializes y) ≫ fWA.functionFieldMap = fWA.stalkMap xK ≫ _ := ConcreteCategory.hom_ext_iff.mpr fun a ↦ openImmersion_stalk_comm fWA xK a; have h2 : M.W.presheaf.stalkSpecializes (genericPoint_specializes (ιK xK)) ≫ ιK.functionFieldMap = ιK.stalkMap xK ≫ _ := ConcreteCategory.hom_ext_iff.mpr fun a ↦ openImmersion_stalk_comm ιK xK a
    rw [hinv, reassoc_of% h1]; dsimp only [eCat]; simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc]; congr 1; rw [IsIso.comp_inv_eq, Category.assoc, h2, IsIso.inv_hom_id_assoc]
  let eO : A.toScheme.presheaf.stalk y ≃ₐ[R] M.W.presheaf.stalk (ιK xK) := AlgEquiv.ofRingEquiv (f := eCat.commRingCatIsoToRingEquiv) fun r ↦ by
    apply IsFractionRing.injective (M.W.presheaf.stalk (ιK xK)) M.W.functionField; have h1 := ConcreteCategory.congr_hom hcomm_cat (algebraMap R (A.toScheme.presheaf.stalk y) r)
    change M.functionFieldIso.inv (algebraMap _ A.toScheme.functionField (algebraMap R _ r)) = algebraMap (M.W.presheaf.stalk (ιK xK)) M.W.functionField (eCat.hom (algebraMap R _ r)) at h1; change algebraMap (M.W.presheaf.stalk (ιK xK)) M.W.functionField (eCat.hom (algebraMap R _ r)) = _
    rw [← h1, ← IsScalarTower.algebraMap_apply R (A.toScheme.presheaf.stalk y) A.toScheme.functionField, IsScalarTower.algebraMap_apply R K A.toScheme.functionField, ← M.functionFieldIso_comm_algebraMap r, M.functionFieldIso.hom_inv_id_apply, IsScalarTower.algebraMap_apply R (M.W.presheaf.stalk (ιK xK)) M.W.functionField r]
  refine ⟨(M.W.relativeDifferentialsStalkEquiv R (ιK xK)).symm (KaehlerDifferential.mapSemilinear eO.toAlgHom uK), ?_⟩; rw [TauCeti.AlgebraicGeometry.rationalDifferentialStalk_symm_apply]
  have hcomp : ((IsScalarTower.toAlgHom R (M.W.presheaf.stalk (ιK xK)) M.W.functionField).comp eO.toAlgHom) = (M.functionFieldAlgEquiv.symm.toAlgHom).comp (IsScalarTower.toAlgHom R (A.toScheme.presheaf.stalk y) A.toScheme.functionField) := AlgHom.ext fun a ↦ (ConcreteCategory.congr_hom hcomm_cat a).symm
  rw [← KaehlerDifferential.mapSemilinear_toAlgHom_apply, ← KaehlerDifferential.mapSemilinear_comp_apply, hcomp, KaehlerDifferential.mapSemilinear_comp_apply, KaehlerDifferential.mapSemilinear_toAlgHom_apply]
  have huA : KaehlerDifferential.map R R (A.toScheme.presheaf.stalk y) A.toScheme.functionField uK = (kaehlerBaseLocalizationEquiv R K A.toScheme.functionField).symm (ω.basis i) := by
    apply (kaehlerBaseLocalizationEquiv R K A.toScheme.functionField).injective; change KaehlerDifferential.map R K _ _ _ = _
    have hnat : ∀ v : Ω[A.toScheme.presheaf.stalk y ⁄ R], KaehlerDifferential.map R K A.toScheme.functionField A.toScheme.functionField (KaehlerDifferential.map R R (A.toScheme.presheaf.stalk y) A.toScheme.functionField v) = KaehlerDifferential.map K K (A.toScheme.presheaf.stalk y) A.toScheme.functionField (KaehlerDifferential.map R K (A.toScheme.presheaf.stalk y) (A.toScheme.presheaf.stalk y) v) := fun v ↦ by
      induction (KaehlerDifferential.span_range_derivation R (A.toScheme.presheaf.stalk y) ▸ Submodule.mem_top : v ∈ Submodule.span (A.toScheme.presheaf.stalk y) (Set.range (KaehlerDifferential.D R (A.toScheme.presheaf.stalk y)))) using Submodule.span_induction with
      | mem _ h => obtain ⟨z, rfl⟩ := h; simp | zero => simp | add _ _ _ _ ha hb => simp [ha, hb] | smul c _ _ ha => rw [LinearMap.map_smul, ← IsScalarTower.algebraMap_smul A.toScheme.functionField c _, LinearMap.map_smul, ha, IsScalarTower.algebraMap_smul, LinearMap.map_smul, LinearMap.map_smul]
    rw [hnat, huK, ← TauCeti.AlgebraicGeometry.rationalDifferentialStalk_symm_apply, LinearEquiv.symm_apply_apply, hsA, LinearEquiv.apply_symm_apply]
  rw [huA]; simp [SmoothGenericModel.transportInvariantBasis]

/-- **Algebraic Hartogs for regular Noetherian domains.** -/
theorem mem_range_algebraMap_of_height_le_one {B F : Type u} [CommRing B] [IsDomain B] [IsRegularRing B] [Field F] [Algebra B F] [IsFractionRing B F] {c : F} (hc : ∀ (p : Ideal B) [p.IsPrime], p.height ≤ 1 → ∃ b s : B, s ∉ p ∧ algebraMap B F s * c = algebraMap B F b) : c ∈ (algebraMap B F).range := by
  have hloc : ∀ n : ℕ, ∀ (q : Ideal B) [q.IsPrime], q.height = n → ∃ b s : B, s ∉ q ∧ algebraMap B F s * c = algebraMap B F b := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro q hq hqn; by_cases hn1 : n ≤ 1; · exact hc q (hqn ▸ by exact_mod_cast hn1)
      let Aq := Localization.AtPrime q; let φq : Aq →+* F := IsLocalization.lift (g := algebraMap B F) fun s ↦ IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr fun hs0 ↦ Ideal.mem_primeCompl_iff.mp s.2 (hs0 ▸ q.zero_mem)))
      let : Algebra Aq F := φq.toAlgebra; have : IsScalarTower B Aq F := .of_algebraMap_eq' (RingHom.ext fun b ↦ (IsLocalization.lift_eq _ b).symm); have : IsFractionRing Aq F := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl Aq F
      have hdim : 2 ≤ ringKrullDim Aq := by rw [IsLocalization.AtPrime.ringKrullDim_eq_height q Aq, hqn]; exact (by exact_mod_cast (by omega : 2 ≤ n) : (2 : WithBot ℕ∞) ≤ (n : WithBot ℕ∞))
      have hmemAq : c ∈ (algebraMap Aq F).range := by
        refine IsLocalRing.mem_range_algebraMap_of_two_le_depth F (IsLocalRing.two_le_depth_of_isIntegrallyClosed (R := Aq) hdim) fun p' hp' hne ↦ ?_
        let p := p'.comap (algebraMap B Aq); have hpq_le : p ≤ q := fun r hr ↦ by_contra fun hrq ↦ hp'.ne_top (Ideal.eq_top_of_isUnit_mem p' hr (IsLocalization.map_units Aq (⟨r, hrq⟩ : q.primeCompl)))
        have hpq_ne : p ≠ q := fun heq ↦ hne <| Ideal.ext fun z ↦ by obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl z; have hmem (I : Ideal Aq) : IsLocalization.mk' Aq b s ∈ I ↔ algebraMap B Aq b ∈ I := ⟨fun h ↦ by simpa [IsLocalization.mk'_spec' Aq b s] using I.mul_mem_left (algebraMap B Aq s.1) h, fun h ↦ by rw [IsLocalization.mk'_eq_mul_mk'_one]; exact I.mul_mem_right _ h⟩; rw [hmem p', hmem (maximalIdeal Aq), IsLocalization.AtPrime.to_map_mem_maximal_iff Aq q b]; change b ∈ p ↔ b ∈ q; rw [heq]
        have hlt : p.height < q.height := Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hpq_le hpq_ne); have hltN : p.height.toNat < n := by rw [hqn] at hlt; exact ENat.natCast_lt_natCast.mp (by rwa [ENat.natCast_toNat Ideal.height_ne_top_of_isPrime])
        obtain ⟨b, s, hsp, hsc⟩ := ih p.height.toNat hltN p (ENat.natCast_toNat Ideal.height_ne_top_of_isPrime).symm; exact ⟨algebraMap B Aq s, hsp, algebraMap B Aq b, by rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hsc]⟩
      obtain ⟨z, hz⟩ := hmemAq; obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl z; refine ⟨b, s, s.2, ?_⟩
      have hmk : (algebraMap Aq F) (IsLocalization.mk' Aq b s) = algebraMap B F b * (algebraMap B F s)⁻¹ := by change φq (IsLocalization.mk' Aq b s) = _; rw [IsLocalization.lift_mk', Units.val_inv_eq_inv_val]; simp [IsUnit.coe_liftRight]
      rw [← hz, hmk, ← div_eq_mul_inv, mul_div_cancel₀ _ fun h0 ↦ Ideal.mem_primeCompl_iff.mp s.2 ((IsFractionRing.injective B F (h0.trans (map_zero _).symm) : (s : B) = 0) ▸ q.zero_mem)]
  let I : Ideal B := { carrier := { r : B | algebraMap B F r * c ∈ (algebraMap B F).range }, add_mem' := fun {x y} ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by simpa [map_add, add_mul] using congrArg₂ (· + ·) ha hb⟩, zero_mem' := ⟨0, by simp⟩, smul_mem' := fun s {x} ⟨a, ha⟩ ↦ ⟨s * a, by simpa [smul_eq_mul, map_mul, mul_assoc] using congrArg (algebraMap B F s * ·) ha⟩ }
  by_cases hI : I = ⊤; · obtain ⟨y, hy⟩ := (show (1 : B) ∈ I by rw [hI]; trivial); exact ⟨y, by simpa using hy⟩
  · exfalso; obtain ⟨q, _, hIq⟩ := Ideal.exists_le_maximal I hI; obtain ⟨b, s, hsq, hsc⟩ := hloc q.height.toNat q (ENat.natCast_toNat Ideal.height_ne_top_of_isPrime).symm; exact hsq (hIq ⟨b, hsc.symm⟩)

private lemma exists_affineOpen_rationalDifferential_injective {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {W : Scheme.{u}} [W.Over (Spec (.of R))] [Smooth (W ↘ Spec (.of R))] [IsIntegral W] (O : W.Opens) (x : W) (hxO : x ∈ O) :
    ∃ (V : W.Opens) (_ : V ≤ O) (_ : x ∈ V) (_ : Nonempty V), Function.Injective (rationalDifferential R V) ∧ ∀ α : Ω[W.functionField ⁄ R], (∀ z : W, Order.coheight z ≤ 1 → α ∈ Set.range (rationalDifferentialStalk R z)) → ∃ s : Γ(W.relativeDifferentials R, V), rationalDifferential R V s = α := by
  obtain ⟨V₀, k, hxV₀, hsm⟩ := Scheme.Hom.exists_smoothOfRelativeDimension_ι_comp_of_smooth (W ↘ Spec (.of R)) x; let U₀ : W.Opens := V₀ ⊓ O
  have hsmU₀ : SmoothOfRelativeDimension (0 + k) (W.homOfLE (inf_le_left : U₀ ≤ V₀) ≫ V₀.ι ≫ W ↘ Spec (.of R)) := inferInstance
  have : SmoothOfRelativeDimension k (U₀.toScheme ↘ Spec (.of R)) := by change SmoothOfRelativeDimension k (U₀.ι ≫ W ↘ Spec (.of R)); rwa [← Category.assoc, Scheme.homOfLE_ι, Nat.zero_add] at hsmU₀
  obtain ⟨V₁, hxV₁, hss₁⟩ := exists_isStandardSmoothOfRelativeDimension R k (X := U₀.toScheme) ⟨x, hxV₀, hxO⟩; let V : W.Opens := U₀.ι ''ᵁ V₁.val; have hV : IsAffineOpen V := V₁.property.image_of_isOpenImmersion U₀.ι; have hVO : V ≤ O := (U₀.ι.image_le_opensRange V₁.val).trans (U₀.opensRange_ι.le.trans inf_le_right)
  have hxV : x ∈ V := ⟨⟨x, hxV₀, hxO⟩, hxV₁, rfl⟩; let : Nonempty V := ⟨⟨x, hxV⟩⟩; let : Algebra R Γ(W, V) := ((W.baseRingToStructurePresheaf R).app (Opposite.op V)).hom.toAlgebra
  have hssV : ((W.baseRingToStructurePresheaf R).app (Opposite.op V)).hom.IsStandardSmoothOfRelativeDimension k := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp] at hss₁ ⊢; have heq : (U₀.toScheme ↘ Spec (.of R)).appLE ⊤ V₁.val le_top = (W ↘ Spec (.of R)).appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top _).ge) ≫ (U₀.ι.appIso V₁.val).hom := by rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]; rfl
    rw [heq, CommRingCat.hom_comp, RingHom.comp_assoc] at hss₁; exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := k)).cancel_right_isIso _ _ |>.mp hss₁
  have : Algebra.IsStandardSmoothOfRelativeDimension k R Γ(W, V) := hssV.toAlgebra; have : Algebra.IsStandardSmooth R Γ(W, V) := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth k; have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of R)); have : IsNoetherianRing Γ(W, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : IsRegularRing Γ(W, V) := (isRegularRing_iff_isRegularLocalRing_stalk hV).mpr fun y _ ↦ isRegularLocalRing_stalk_of_smooth (W ↘ Spec (.of R)) y; have : IsFractionRing Γ(W, V) W.functionField := functionField_isFractionRing_of_isAffineOpen W V hV; have : IsDomain Γ(W, V) := (IsFractionRing.injective Γ(W, V) W.functionField).isDomain
  have : IsScalarTower R Γ(W, V) W.functionField := .of_algebraMap_eq' <| by ext r; have h := RingHom.congr_fun (W.baseRingToFunctionField_eq_comp_appLE R V) r; change _ = (W.germToFunctionField V).hom (((W.baseRingToStructurePresheaf R).app (Opposite.op V)).hom r); rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]; exact h
  have : Algebra.FormallyEtale Γ(W, V) W.functionField := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _); let b := Module.Free.chooseBasis Γ(W, V) Ω[Γ(W, V) ⁄ R]; let bW := TauCeti.kaehlerBasisOfFormallyEtale R Γ(W, V) W.functionField b; let eSec := relativeDifferentialsSectionsEquiv R W ⟨V, hV⟩
  have hcomp_rat (ξ : Ω[Γ(W, V) ⁄ R]) : rationalDifferential R V (eSec ξ) = KaehlerDifferential.map R R Γ(W, V) W.functionField ξ := LinearMap.congr_fun (LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation R Γ(W, V)) fun a ↦ by dsimp only [eSec, LinearMap.comp_apply, LinearEquiv.coe_coe]; erw [TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv_D R W ⟨V, hV⟩ a, TauCeti.AlgebraicGeometry.rationalDifferential_d, KaehlerDifferential.map_D]; rfl : (rationalDifferential R V).comp eSec.toLinearMap = KaehlerDifferential.map R R Γ(W, V) W.functionField) ξ
  refine ⟨V, hVO, hxV, ‹_›, fun s₁ s₂ hs ↦ ?_, fun α hα ↦ ?_⟩
  · apply eSec.symm.injective; apply b.repr.injective; ext i; apply IsFractionRing.injective Γ(W, V) W.functionField; rw [← TauCeti.kaehlerBasisOfFormallyEtale_repr_map R Γ(W, V) W.functionField b, ← TauCeti.kaehlerBasisOfFormallyEtale_repr_map R Γ(W, V) W.functionField b, ← hcomp_rat, ← hcomp_rat, eSec.apply_symm_apply, eSec.apply_symm_apply, hs]
  · have hcoord (i) : bW.repr α i ∈ (algebraMap Γ(W, V) W.functionField).range := by
      refine mem_range_algebraMap_of_height_le_one fun p hp hp1 ↦ ?_; let pz : Spec Γ(W, V) := ⟨p, hp⟩; let z := hV.fromSpec pz; have hzV : z ∈ V := hV.range_fromSpec.le ⟨pz, rfl⟩
      have hco : Order.coheight z ≤ 1 := by dsimp only [z]; rw [coheight_eq_of_isOpenImmersion hV.fromSpec]; refine le_trans (le_of_eq ?_) hp1; exact WithBot.coe_injective <| by rw [← ringKrullDim_stalk_eq_coheight (X := Spec Γ(W, V)) pz]; erw [ringKrullDim_eq_of_ringEquiv (Spec.stalkIso Γ(W, V) pz).commRingCatIsoToRingEquiv, IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)]
      obtain ⟨sz, hsz⟩ := hα z hco; let O := W.presheaf.stalk z; let u : Ω[O ⁄ R] := W.relativeDifferentialsStalkEquiv R z sz; have hu : KaehlerDifferential.map R R O W.functionField u = α := by rw [← TauCeti.AlgebraicGeometry.rationalDifferentialStalk_symm_apply R z, LinearEquiv.symm_apply_apply, hsz]
      let : Algebra Γ(W, V) O := TopCat.Presheaf.algebra_section_stalk W.presheaf ⟨z, hzV⟩; have hpeq : hV.primeIdealOf ⟨z, hzV⟩ = pz := hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf ⟨z, hzV⟩); have : IsLocalization.AtPrime O p := by have := hV.isLocalization_stalk ⟨z, hzV⟩; rwa [hpeq] at this
      have : IsScalarTower R Γ(W, V) O := Scheme.isScalarTower_base_section_stalk R W ⟨z, hzV⟩; have : IsScalarTower Γ(W, V) O W.functionField := .of_algebraMap_eq' <| by ext a; exact (ConcreteCategory.congr_hom (W.presheaf.germ_stalkSpecializes hzV (genericPoint_specializes z)) a).symm
      have : Algebra.FormallyEtale Γ(W, V) O := Algebra.FormallyEtale.of_isLocalization p.primeCompl; have : Algebra.FormallyEtale O W.functionField := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors O); let bO := TauCeti.kaehlerBasisOfFormallyEtale R Γ(W, V) O b
      have hbW_eq : TauCeti.kaehlerBasisOfFormallyEtale R O W.functionField bO = bW := by ext j; simp only [bO, bW, TauCeti.kaehlerBasisOfFormallyEtale_apply]; exact LinearMap.congr_fun (LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation R Γ(W, V)) fun a ↦ by simp [IsScalarTower.algebraMap_apply Γ(W, V) O W.functionField] : ((KaehlerDifferential.map R R O W.functionField).restrictScalars Γ(W, V)).comp (KaehlerDifferential.map R R Γ(W, V) O) = KaehlerDifferential.map R R Γ(W, V) W.functionField) (b j)
      have hrep : bW.repr α i = algebraMap O W.functionField (bO.repr u i) := by rw [← hbW_eq, ← hu, TauCeti.kaehlerBasisOfFormallyEtale_repr_map]
      obtain ⟨b₀, s₀, hs₀⟩ := IsLocalization.exists_mk'_eq p.primeCompl (bO.repr u i); refine ⟨b₀, s₀.1, s₀.2, ?_⟩; have hmul := congrArg (algebraMap O W.functionField) (hs₀ ▸ IsLocalization.mk'_spec' O b₀ s₀); rwa [map_mul, ← IsScalarTower.algebraMap_apply Γ(W, V) O W.functionField, ← IsScalarTower.algebraMap_apply Γ(W, V) O W.functionField, ← hrep] at hmul
    choose r hr using hcoord; refine ⟨eSec (∑ i ∈ (bW.repr α).support, r i • b i), ?_⟩; rw [hcomp_rat, map_sum]; simp_rw [LinearMap.map_smul, ← IsScalarTower.algebraMap_smul W.functionField (r _) _, ← TauCeti.kaehlerBasisOfFormallyEtale_apply R Γ(W, V) W.functionField b, hr]; exact bW.linearCombination_repr α

/-- **Hartogs extension for relative differentials (BLR §4.3).** -/
theorem exists_global_relativeDifferential_of_codim_le_one {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {W : Scheme.{u}} [W.Over (Spec (.of R))] [Smooth (W ↘ Spec (.of R))] [IsIntegral W]
    (α : Ω[W.functionField ⁄ R]) (hα : ∀ x : W, Order.coheight x ≤ 1 → α ∈ Set.range (rationalDifferentialStalk R x)) : ∃! s : Γ(W.relativeDifferentials R, ⊤), rationalDifferential R ⊤ s = α := by
  let F : TopCat.Sheaf AddCommGrpCat W := ⟨(W.relativeDifferentials R).presheaf, (W.relativeDifferentials R).isSheaf⟩
  choose V _ hxV hne hinj hex using fun x : W ↦ exists_affineOpen_rationalDifferential_injective (R := R) (W := W) ⊤ x trivial; choose s hs using fun x : W ↦ hex x α hα
  have hcompat : TopCat.Presheaf.IsCompatible (W.relativeDifferentials R).presheaf V s := fun x y ↦ by
    refine TopCat.Sheaf.eq_of_locally_eq' F (fun z : ↥(V x ⊓ V y) ↦ (exists_affineOpen_rationalDifferential_injective (R := R) (W := W) (V x ⊓ V y) z.1 z.2).choose) (V x ⊓ V y) (fun z ↦ homOfLE (exists_affineOpen_rationalDifferential_injective (R := R) (W := W) _ z.1 z.2).choose_spec.1) (fun w hw ↦ Opens.mem_iSup.mpr ⟨⟨w, hw⟩, (exists_affineOpen_rationalDifferential_injective (R := R) (W := W) _ w hw).choose_spec.2.1⟩) _ _ fun z ↦ ?_
    obtain ⟨_, -, hneZ, hinjZ, -⟩ := (exists_affineOpen_rationalDifferential_injective (R := R) (W := W) (V x ⊓ V y) z.1 z.2).choose_spec; have : Nonempty (V x ⊓ V y : W.Opens) := ⟨z⟩; have := hneZ; apply hinjZ; simp only [← ConcreteCategory.comp_apply]; erw [TauCeti.AlgebraicGeometry.rationalDifferential_map, TauCeti.AlgebraicGeometry.rationalDifferential_map, TauCeti.AlgebraicGeometry.rationalDifferential_map, TauCeti.AlgebraicGeometry.rationalDifferential_map, hs x, hs y]
  obtain ⟨sTop, hsTop, -⟩ := F.existsUnique_gluing' V ⊤ (fun _ ↦ homOfLE le_top) (fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxV x⟩) s hcompat; let x₀ : W := Classical.arbitrary W
  refine ⟨sTop, ?_, fun t ht ↦ TopCat.Sheaf.eq_of_locally_eq' F V ⊤ (fun _ ↦ homOfLE le_top) (fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxV x⟩) t sTop fun x ↦ ?_⟩
  · dsimp only; rw [← TauCeti.AlgebraicGeometry.rationalDifferential_map (R := R) (i := homOfLE (le_top : V x₀ ≤ ⊤)), hsTop x₀, hs x₀]
  · apply hinj x; erw [TauCeti.AlgebraicGeometry.rationalDifferential_map, ht, hsTop x, hs x]

/-- **BLR §4.3 Global Regularity Criterion:** regularity at generic points of `M.W_s` yields global sections of `Ω_{M.W/R}`, `0 ≤ diffFormOrder`, and `diffFormOrder = 0` iff `ω` is a local basis. -/
theorem exists_global_invariantDifferentials_of_isSDense (M : SmoothGenericModel R K A) (ω : InvariantKaehlerBasis K A) (hη_reg : ∀ (η : M.W), IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) η → ∀ i, M.transportInvariantBasis ω i ∈ Set.range (rationalDifferentialStalk R η)) :
    (∀ i, ∃! s : Γ(M.W.relativeDifferentials R, ⊤), rationalDifferential R ⊤ s = M.transportInvariantBasis ω i) ∧ (∀ (η : M.W) (hη : IsGenericPointOfSpecialFiber (M.W ↘ Spec (.of R)) η), 0 ≤ diffFormOrder M ω η hη ∧ (diffFormOrder M ω η hη = 0 ↔ ∃ v : Module.Basis (Fin (Module.finrank K A.TangentSpace)) (M.W.presheaf.stalk η) Ω[M.W.presheaf.stalk η ⁄ R], ∀ i, rationalDifferentialStalk R η ((M.W.relativeDifferentialsStalkEquiv R η).symm (v i)) = M.transportInvariantBasis ω i)) := by
  refine ⟨fun i ↦ exists_global_relativeDifferential_of_codim_le_one (M.transportInvariantBasis ω i) fun x hx ↦ ?_, fun η hη ↦ diffFormOrder_nonneg_and_eq_zero_iff_basis M ω η hη (hη_reg η hη)⟩
  by_cases hfx : (M.W ↘ Spec (.of R)) x = closedPoint R
  · refine hη_reg x ⟨hfx, fun z hzx hfz ↦ by_contra fun hne ↦ ?_⟩ i
    obtain ⟨ξ, hξz, hfξ⟩ := Flat.generalizingMap (M.W ↘ Spec (.of R)) (hfz ▸ genericPoint_specializes (closedPoint R))
    have hlt {u v : M.W} (h : u ⤳ v) (hn : u ≠ v) : v < u := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr h) fun h' ↦ hn ((Scheme.le_iff_specializes.mp h').antisymm h).eq.symm
    have h1 := Order.coheight_add_one_le (hlt hξz fun h ↦ IsDiscreteValuationRing.not_a_field R <| by have hbot := congrArg PrimeSpectrum.asIdeal (genericPoint_eq_bot_of_affine (.of R)); exact (hbot.symm.trans (congrArg PrimeSpectrum.asIdeal (hfξ.symm.trans (h ▸ hfz)))).symm)
    have h2 := Order.coheight_add_one_le (hlt hzx hne); have h01 : (2 : ℕ∞) ≤ Order.coheight ξ + 1 + 1 := le_trans (le_of_eq (by norm_num : (2 : ℕ∞) = 0 + 1 + 1)) (by gcongr; exact bot_le)
    exact absurd ((h01.trans (by gcongr)).trans h2 |>.trans hx) (by decide)
  · exact transportInvariantBasis_mem_range_rationalDifferentialStalk_of_ne_closedPoint M ω hfx i
end RegularityAndHartogs
end Lib.AlgebraicGeometry.Neron.Existence
