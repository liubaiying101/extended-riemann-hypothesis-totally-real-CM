module

public import Lib.NumberTheory.SemistableReduction.LocalFieldDVR
public import Lib.NumberTheory.SemistableReduction.NeronHensel
public import Lib.NumberTheory.SemistableReduction.RMDichotomyMonodromy
public import Lib.NumberTheory.SemistableReduction.TateModuleRM
public import TauCeti.AlgebraicGeometry.FiniteEtale.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
public import TauCeti.RingTheory.Henselian.Etale
public import TauCeti.RingTheory.StrictHenselization.Lift
import Mathlib.Tactic.Choose
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.GroupScheme.Etale

/-!
# Unramified Descent and Strict-Henselization Compatibility for RM Generic Arcs
Embeds `Esh := FractionRing (strictHenselizationDVR γ.V)` into `AlgebraicClosure γ.E` as the
inertia-fixed subfield, identifies `(rmTateModule γ ℓ)^{I_K}` with `T_ℓ(A(Esh))` compatibly with
Galois, and embeds finite étale local DVR extensions `V₁ / γ.V` into `strictHenselizationDVR γ.V`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField ValuativeRel TauCeti TauCeti.MaxUnramifiedCompletion
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField TauCeti.AlgebraicGeometry.AbelianVariety.Hom

attribute [local instance] CategoryTheory.Hom.monoid CategoryTheory.Hom.group CategoryTheory.Hom.commGroup

namespace Lib.NumberTheory.SemistableReduction

/-! ### 0. Strict-henselization helper instances and universal property -/

instance isLocalHom_algebraMap_strictHenselizationDVR (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] :
    IsLocalHom (algebraMap V (strictHenselizationDVR V)) := by
  let : Algebra V (AlgebraicClosure (ResidueField V)) := Algebra.compHom _ (algebraMap V (ResidueField V))
  have : IsLocalHom (algebraMap V (AlgebraicClosure (ResidueField V))) := isLocalHom_toAlgClosureRes V
  exact TauCeti.StrictHenselization.isLocalHom_algebraMap V _
instance henselianLocalRing_strictHenselizationDVR (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] :
    HenselianLocalRing (strictHenselizationDVR V) := by
  let : Algebra V (AlgebraicClosure (ResidueField V)) := Algebra.compHom _ (algebraMap V (ResidueField V))
  exact TauCeti.StrictHenselization.henselianLocalRing V _
private lemma strictHenselizationResidueEquiv_algebraMap (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)] (r : R) :
    strictHenselizationResidueEquiv R (residue (strictHenselizationDVR R) (algebraMap R (strictHenselizationDVR R) r)) =
      algebraMap (ResidueField R) (AlgebraicClosure (ResidueField R)) (residue R r) := by
  let instAlg : Algebra R (AlgebraicClosure (ResidueField R)) := Algebra.compHom _ (algebraMap R (ResidueField R))
  let instTower : IsScalarTower R (ResidueField R) (AlgebraicClosure (ResidueField R)) := ⟨fun a x y ↦ smul_assoc (algebraMap R (ResidueField R) a) x y⟩
  change (@TauCeti.StrictHenselization.residueFieldEquiv R (AlgebraicClosure (ResidueField R)) _ _ _ instAlg _ instTower _) (residue _ (algebraMap R _ r)) = _
  rw [@TauCeti.StrictHenselization.residueFieldEquiv_residue R (AlgebraicClosure (ResidueField R)) _ _ _ instAlg _ instTower _, AlgHom.commutes]; rfl
private lemma strictHenselizationDVR_existsUnique_lift (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    {S : Type} [CommRing S] [HenselianLocalRing S] [Algebra R S] (φ : AlgebraicClosure (ResidueField R) →+* ResidueField S)
    (hφ : ∀ r : R, φ (algebraMap (ResidueField R) _ (residue R r)) = residue S (algebraMap R S r)) :
    ∃! f : strictHenselizationDVR R →ₐ[R] S, ∀ x, residue S (f x) = φ (strictHenselizationResidueEquiv R (residue (strictHenselizationDVR R) x)) := by
  let instAlg : Algebra R (AlgebraicClosure (ResidueField R)) := Algebra.compHom _ (algebraMap R (ResidueField R))
  let instTower : IsScalarTower R (ResidueField R) (AlgebraicClosure (ResidueField R)) := ⟨fun a x y ↦ smul_assoc (algebraMap R (ResidueField R) a) x y⟩
  have hres (x : strictHenselizationDVR R) : strictHenselizationResidueEquiv R (residue (strictHenselizationDVR R) x) =
      @TauCeti.StrictHenselization.toTarget R (AlgebraicClosure (ResidueField R)) _ _ instAlg x :=
    @TauCeti.StrictHenselization.residueFieldEquiv_residue R (AlgebraicClosure (ResidueField R)) _ _ _ instAlg _ instTower _ x
  obtain ⟨f, hf, huniq⟩ := @TauCeti.StrictHenselization.existsUnique_lift R (AlgebraicClosure (ResidueField R)) S _ _ instAlg _ _ _ φ hφ
  exact ⟨f, fun x ↦ by rw [hres x]; exact hf x, fun g hg ↦ huniq g fun x ↦ by rw [← hres x]; exact hg x⟩
private lemma strictHenselizationDVR_eq_id (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    (f : strictHenselizationDVR R →ₐ[R] strictHenselizationDVR R)
    (hf : ∀ x, residue (strictHenselizationDVR R) (f x) = residue (strictHenselizationDVR R) x) : f = AlgHom.id R (strictHenselizationDVR R) := by
  obtain ⟨_, _, huniq⟩ := strictHenselizationDVR_existsUnique_lift R (S := strictHenselizationDVR R) (strictHenselizationResidueEquiv R).symm.toRingHom
    fun a ↦ by rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ← strictHenselizationResidueEquiv_algebraMap R a, RingEquiv.symm_apply_apply]
  exact (huniq f fun x ↦ by rw [hf x]; exact (RingEquiv.symm_apply_apply _ _).symm).trans (huniq (AlgHom.id R _) fun x ↦ (RingEquiv.symm_apply_apply _ _).symm).symm

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ} [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  {X : RMConcreteFamily P he hn hr hr1 i ιO C} {z₀ : C.scheme.left} (γ : RMGenericArc X z₀)

/-! ### 1. Embedding `Esh := FractionRing (strictHenselizationDVR γ.V)` into `AlgebraicClosure γ.E` -/

lemma algebraMap_V_Esh_injective : Function.Injective (algebraMap γ.V (FractionRing (strictHenselizationDVR γ.V))) := fun a b h ↦ by
  have h1 := congrArg (strictHenselizationEmbMaximalUnramified γ.V γ.E) h
  simp_rw [IsScalarTower.algebraMap_apply γ.V (strictHenselizationDVR γ.V) (FractionRing (strictHenselizationDVR γ.V)),
    strictHenselizationEmbMaximalUnramified_compat γ.V γ.E] at h1
  exact IsFractionRing.injective γ.V γ.E ((localFieldEquiv γ.V γ.E).eK.injective
    (FaithfulSMul.algebraMap_injective (adicField γ.V γ.E) (AlgebraicClosure (adicField γ.V γ.E)) h1))

/-- Canonical `γ.E`-algebra structure on `FractionRing (strictHenselizationDVR γ.V)`. -/
instance rmEshAlgebra : Algebra γ.E (FractionRing (strictHenselizationDVR γ.V)) :=
  (IsFractionRing.lift (K := γ.E) (algebraMap_V_Esh_injective γ)).toAlgebra
instance rmEshScalarTower_V_E : IsScalarTower γ.V γ.E (FractionRing (strictHenselizationDVR γ.V)) :=
  IsScalarTower.of_algebraMap_eq fun a ↦ (IsFractionRing.lift_algebraMap (K := γ.E) (algebraMap_V_Esh_injective γ) a).symm
/-- Embedding `FractionRing (strictHenselizationDVR γ.V) →+* AlgebraicClosure γ.E`. -/
def rmEshToAlgClosure : FractionRing (strictHenselizationDVR γ.V) →+* AlgebraicClosure γ.E :=
  (rmAlgClosureEquiv γ).symm.toRingHom.comp (strictHenselizationEmbMaximalUnramified γ.V γ.E)
theorem rmEshToAlgClosure_injective : Function.Injective (rmEshToAlgClosure γ) := (rmEshToAlgClosure γ).injective

theorem rmEshToAlgClosure_algebraMap (x : γ.E) :
    rmEshToAlgClosure γ (algebraMap γ.E (FractionRing (strictHenselizationDVR γ.V)) x) = algebraMap γ.E (AlgebraicClosure γ.E) x := by
  refine RingHom.congr_fun (IsFractionRing.ringHom_ext (A := γ.V)
    (f1 := (rmEshToAlgClosure γ).comp (algebraMap γ.E (FractionRing (strictHenselizationDVR γ.V))))
    (f2 := algebraMap γ.E (AlgebraicClosure γ.E)) fun a ↦ ?_) x
  simp only [RingHom.comp_apply, rmEshToAlgClosure, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← IsScalarTower.algebraMap_apply γ.V γ.E (FractionRing (strictHenselizationDVR γ.V)),
    IsScalarTower.algebraMap_apply γ.V (strictHenselizationDVR γ.V) (FractionRing (strictHenselizationDVR γ.V)),
    strictHenselizationEmbMaximalUnramified_compat γ.V γ.E a, ← rmAlgClosureEquiv_algebraMap γ, RingEquiv.symm_apply_apply]

theorem mem_range_rmEshToAlgClosure_iff (x : AlgebraicClosure γ.E) :
    x ∈ Set.range (rmEshToAlgClosure γ) ↔
      ∀ g ∈ TauCeti.inertiaSubgroup (adicField γ.V γ.E), DFunLike.coe (F := Gal(AlgebraicClosure γ.E/γ.E)) (rmLocalGalEquiv γ g) x = x := by
  set K := adicField γ.V γ.E
  have : CharZero K := ((localFieldEquiv γ.V γ.E).eK.toRingHom.charZero_iff (localFieldEquiv γ.V γ.E).eK.injective).mp γ.char0
  have hmem : x ∈ Set.range (rmEshToAlgClosure γ) ↔ rmAlgClosureEquiv γ x ∈ maximalUnramifiedExtension K (AlgebraicClosure K) := by
    rw [← SetLike.mem_coe, ← strictHenselizationEmbMaximalUnramified_range γ.V γ.E]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, by rw [← hy, rmEshToAlgClosure, RingHom.comp_apply]; simp⟩,
      fun ⟨y, hy⟩ ↦ ⟨y, by rw [rmEshToAlgClosure, RingHom.comp_apply, hy]; simp⟩⟩
  rw [hmem, TauCeti.maximalUnramifiedExtension_eq_fixedField_inf_separableClosure K, IntermediateField.mem_inf, _root_.mem_separableClosure_iff]
  have hsep : IsSeparable K (rmAlgClosureEquiv γ x) := Algebra.IsSeparable.isSeparable K _
  have hfix : rmAlgClosureEquiv γ x ∈ IntermediateField.fixedField (TauCeti.inertiaSubgroup K) ↔
      ∀ g ∈ TauCeti.inertiaSubgroup K, DFunLike.coe (F := Gal(AlgebraicClosure K/K)) g (rmAlgClosureEquiv γ x) = rmAlgClosureEquiv γ x :=
    IntermediateField.mem_fixedField_iff (H := (TauCeti.inertiaSubgroup K : Subgroup Gal(AlgebraicClosure K/K))) (rmAlgClosureEquiv γ x)
  simp only [hsep, and_true, hfix]
  exact forall₂_congr fun g _ ↦ by rw [rmLocalGalEquiv_apply γ g x, (rmAlgClosureEquiv γ).symm_apply_eq]

theorem rmLocalGalEquiv_rmEshToAlgClosure (σ : Field.absoluteGaloisGroup (adicField γ.V γ.E))
    (x : FractionRing (strictHenselizationDVR γ.V)) :
    DFunLike.coe (F := Gal(AlgebraicClosure γ.E/γ.E)) (rmLocalGalEquiv γ σ) (rmEshToAlgClosure γ x) =
      rmEshToAlgClosure γ (IsFractionRing.ringEquivOfRingEquiv (galActionStrictHenselizationDVR γ.V γ.E σ) x) := by
  let gE : Gal(AlgebraicClosure γ.E/γ.E) := rmLocalGalEquiv γ σ
  let f₁ : FractionRing (strictHenselizationDVR γ.V) →+* AlgebraicClosure γ.E := gE.toAlgHom.toRingHom.comp (rmEshToAlgClosure γ)
  let f₂ : FractionRing (strictHenselizationDVR γ.V) →+* AlgebraicClosure γ.E :=
    (rmEshToAlgClosure γ).comp (IsFractionRing.ringEquivOfRingEquiv (galActionStrictHenselizationDVR γ.V γ.E σ)).toRingHom
  have hEq : f₁ = f₂ := IsFractionRing.ringHom_ext (A := strictHenselizationDVR γ.V) fun z ↦ by
    change DFunLike.coe (F := Gal(AlgebraicClosure γ.E/γ.E)) (rmLocalGalEquiv γ σ) (rmEshToAlgClosure γ (algebraMap (strictHenselizationDVR γ.V) _ z)) =
      rmEshToAlgClosure γ (IsFractionRing.ringEquivOfRingEquiv (galActionStrictHenselizationDVR γ.V γ.E σ) (algebraMap _ _ z))
    rw [rmLocalGalEquiv_apply γ σ, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    simp only [rmEshToAlgClosure, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply]
    apply congrArg (rmAlgClosureEquiv γ).symm; set eV := strictHenselizationDVREquivIntegerMaximalUnramified γ.V γ.E
    have heval (w : strictHenselizationDVR γ.V) : strictHenselizationEmbMaximalUnramified γ.V γ.E (algebraMap _ _ w) =
        (((eV w : 𝒪[Unramified (adicField γ.V γ.E)]) : Unramified (adicField γ.V γ.E)) : AlgebraicClosure (adicField γ.V γ.E)) := by
      unfold strictHenselizationEmbMaximalUnramified; rw [IsFractionRing.lift_algebraMap]; rfl
    rw [heval z, heval (galActionStrictHenselizationDVR γ.V γ.E σ z), show eV (galActionStrictHenselizationDVR γ.V γ.E σ z) =
        (TauCeti.restrictMaximalUnramifiedHom (adicField γ.V γ.E) σ).integerAlgEquivOfMemInteger
          (fun u ↦ by simp [Valuation.mem_integer_iff, (TauCeti.restrictMaximalUnramifiedHom (adicField γ.V γ.E) σ).valuation_eq]) (eV z) by
        simp [galActionStrictHenselizationDVR, eV],
      AlgEquiv.coe_integerAlgEquivOfMemInteger_apply, TauCeti.restrictMaximalUnramifiedHom_coe_apply]
  exact RingHom.congr_fun hEq x

/-! ### 2. Galois descent of the inertia-invariant Tate module to `Esh`-points -/

/-- The group of `Esh`-points of `γ.abelianVariety`, written additively. -/
abbrev rmAbVarPointsEsh : Type := Additive (Over.mk (Spec.algebraMap γ.E (FractionRing (strictHenselizationDVR γ.V))) ⟶ γ.abelianVariety.toOver)
/-- The canonical morphism `Spec (AlgebraicClosure γ.E) ⟶ Spec Esh` over `Spec γ.E`. -/
def rmEshToBarSpec : Over.mk (Spec.algebraMap γ.E (AlgebraicClosure γ.E)) ⟶ Over.mk (Spec.algebraMap γ.E (FractionRing (strictHenselizationDVR γ.V))) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (rmEshToAlgClosure γ))) (by
    dsimp [Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (RingHom.ext (rmEshToAlgClosure_algebraMap γ)))
/-- Precomposition with `Spec (rmEshToAlgClosure γ)` maps `Esh`-points into `Ē`-points. -/
def rmPointsEshToBar : rmAbVarPointsEsh γ →+ rmAbVarPoints γ :=
  MonoidHom.toAdditive { toFun := fun x ↦ rmEshToBarSpec γ ≫ x, map_one' := MonObj.comp_one _, map_mul' := fun x y ↦ MonObj.comp_mul _ x y }
theorem rmPointsEshToBar_injective : Function.Injective (rmPointsEshToBar γ) := fun x y h ↦ by
  have hflat : Flat (Spec.map (CommRingCat.ofHom (rmEshToAlgClosure γ))) := Flat.SpecMap_iff.mpr
    (by let := (rmEshToAlgClosure γ).toAlgebra; exact (inferInstance : Module.Flat (FractionRing (strictHenselizationDVR γ.V)) (AlgebraicClosure γ.E)))
  have hsurj : Surjective (Spec.map (CommRingCat.ofHom (rmEshToAlgClosure γ))) := ⟨fun _ ↦ ⟨closedPoint (AlgebraicClosure γ.E), Subsingleton.elim _ _⟩⟩
  have hepi : Epi (rmEshToBarSpec γ) := (Over.forget _).epi_of_epi_map (Flat.epi_of_flat_of_surjective (Spec.map (CommRingCat.ofHom (rmEshToAlgClosure γ))))
  exact Additive.toMul.injective ((cancel_epi (rmEshToBarSpec γ)).1 (congrArg Additive.toMul h))
/-- The induced `ℤ_[ℓ]`-linear map `T_ℓ(A(Esh)) →ₗ[ℤ_[ℓ]] T_ℓ(A(Ē))`. -/
def rmTateEshToTate (ℓ : ℕ) [Fact ℓ.Prime] : TauCeti.TateModule ℓ (rmAbVarPointsEsh γ) →ₗ[ℤ_[ℓ]] rmTateModule γ ℓ :=
  TauCeti.TateModule.mapLinearMap (rmPointsEshToBar γ)
theorem rmTateEshToTate_injective (ℓ : ℕ) [Fact ℓ.Prime] : Function.Injective (rmTateEshToTate γ ℓ) :=
  TauCeti.TateModule.mapLinearMap_injective (rmPointsEshToBar_injective γ)
private lemma coe_proj_rmTateEshToTate (ℓ : ℕ) [Fact ℓ.Prime] (s : TauCeti.TateModule ℓ (rmAbVarPointsEsh γ)) (k : ℕ) :
    (TauCeti.TateModule.proj k (rmTateEshToTate γ ℓ s) : rmAbVarPoints γ) = rmPointsEshToBar γ (TauCeti.TateModule.proj k s : rmAbVarPointsEsh γ) := by
  rw [rmTateEshToTate, TauCeti.TateModule.mapLinearMap_apply, TauCeti.TateModule.proj_map, TauCeti.TateModule.levelMap_apply]
private lemma coe_proj_rmLocalGaloisRep (ℓ : ℕ) [Fact ℓ.Prime] (g : Field.absoluteGaloisGroup (adicField γ.V γ.E)) (t : rmTateModule γ ℓ) (k : ℕ) :
    (TauCeti.TateModule.proj k (rmLocalGaloisRep γ ℓ g t) : rmAbVarPoints γ) =
      rmPointsGaloisAction γ (rmLocalGalEquiv γ g) (TauCeti.TateModule.proj k t : rmAbVarPoints γ) :=
  coe_proj_rmGaloisRep γ ℓ (rmLocalGalEquiv γ g) t k

private lemma mem_range_rmPointsEshToBar_of_torsion_inertia_fixed (hMulE : MulByDegree γ.E γ.abelianVariety) {m : ℕ} (hm : m ≠ 0)
    (x : rmAbVarPoints γ) (hx_tor : m • x = 0)
    (hx_fix : ∀ g ∈ TauCeti.inertiaSubgroup (adicField γ.V γ.E), rmPointsGaloisAction γ (rmLocalGalEquiv γ g) x = x) :
    x ∈ Set.range (rmPointsEshToBar γ) := by
  let f : Grp.mk γ.abelianVariety.toOver ⟶ Grp.mk γ.abelianVariety.toOver := (γ.abelianVariety.mulBy (m : ℤ)).hom.hom
  obtain ⟨hfin, het, -⟩ := hMulE m (Nat.cast_ne_zero.mpr hm); have : IsFinite f.hom.hom.left := hfin; have : Etale f.hom.hom.left := het
  let K : Grp (Over (Spec (.of γ.E))) := Limits.kernel f; have : IsFinite K.X.hom := TauCeti.GroupScheme.isFinite_kernel_hom f
  have : Etale K.X.hom := Grp.etale_kernel_hom f het; obtain ⟨B, ⟨eB⟩⟩ := K.X.hom.exists_finiteEtale_algebra
  have hφ : f.hom.hom = 𝟙 γ.abelianVariety.toOver ^ (m : ℤ) := by
    have h1 := congrArg (TauCeti.AlgebraicGeometry.AbelianVariety.Hom.homMulEquiv _ _) (TauCeti.AlgebraicGeometry.AbelianVariety.mulBy_eq_zpow γ.abelianVariety (m : ℤ))
    rw [map_zpow, TauCeti.AlgebraicGeometry.AbelianVariety.Hom.homMulEquiv_apply, TauCeti.AlgebraicGeometry.AbelianVariety.Hom.homMulEquiv_apply] at h1
    have h2 := congrArg (fun g ↦ g.hom.hom) h1; simp only [Grp.Hom.hom_hom_zpow] at h2; exact h2
  have hx_kill : x.toMul ≫ f.hom.hom = 1 := by rw [hφ, GrpObj.comp_zpow, Category.comp_id, zpow_natCast]; exact congrArg Additive.toMul hx_tor
  let xK := TauCeti.GroupScheme.kernelLift (f := f) x.toMul hx_kill
  have hxK_fix (g : Field.absoluteGaloisGroup (adicField γ.V γ.E)) (hg : g ∈ TauCeti.inertiaSubgroup (adicField γ.V γ.E)) :
      rmGalSpec γ (rmLocalGalEquiv γ g) ≫ xK = xK :=
    TauCeti.GroupScheme.kernel_hom_ext (by rw [Category.assoc, TauCeti.GroupScheme.kernelLift_ι]; exact congrArg Additive.toMul (hx_fix g hg))
  let u : Over.mk (Spec.algebraMap γ.E (AlgebraicClosure γ.E)) ⟶ Over.mk (Spec.algebraMap γ.E B.obj) := xK ≫ eB.inv
  let ψ : B.obj →+* AlgebraicClosure γ.E := (Spec.preimage u.left).hom; have hψ : Spec.map (CommRingCat.ofHom ψ) = u.left := Spec.map_preimage u.left
  have hψ_alg : ψ.comp (algebraMap γ.E B.obj) = algebraMap γ.E (AlgebraicClosure γ.E) :=
    congrArg CommRingCat.Hom.hom <| Spec.map_injective (by rw [CommRingCat.ofHom_comp, Spec.map_comp, hψ]; exact Over.w u :
      Spec.map (CommRingCat.ofHom (ψ.comp (algebraMap γ.E B.obj))) = Spec.map (CommRingCat.ofHom (algebraMap γ.E (AlgebraicClosure γ.E))))
  have hψ_fix (b : B.obj) (g : Field.absoluteGaloisGroup (adicField γ.V γ.E)) (hg : g ∈ TauCeti.inertiaSubgroup (adicField γ.V γ.E)) :
      DFunLike.coe (F := Gal(AlgebraicClosure γ.E/γ.E)) (rmLocalGalEquiv γ g) (ψ b) = ψ b := by
    have hu : rmGalSpec γ (rmLocalGalEquiv γ g) ≫ u = u := by dsimp only [u]; rw [← Category.assoc, hxK_fix g hg]
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom <| Spec.map_injective (by rw [CommRingCat.ofHom_comp, Spec.map_comp, hψ]; exact congrArg Over.Hom.left hu :
      Spec.map (CommRingCat.ofHom ((rmLocalGalEquiv γ g : AlgebraicClosure γ.E ≃ₐ[γ.E] AlgebraicClosure γ.E).toAlgHom.toRingHom.comp ψ)) = Spec.map (CommRingCat.ofHom ψ))) b
  choose ψ₀ hψ₀ using fun b ↦ (mem_range_rmEshToAlgClosure_iff γ (ψ b)).mpr (hψ_fix b)
  let ψ₀Hom : B.obj →+* FractionRing (strictHenselizationDVR γ.V) :=
    { toFun := ψ₀, map_one' := rmEshToAlgClosure_injective γ (by rw [hψ₀, map_one, map_one]),
      map_mul' := fun a b ↦ rmEshToAlgClosure_injective γ (by rw [hψ₀, map_mul, map_mul, hψ₀, hψ₀]),
      map_zero' := rmEshToAlgClosure_injective γ (by rw [hψ₀, map_zero, map_zero]),
      map_add' := fun a b ↦ rmEshToAlgClosure_injective γ (by rw [hψ₀, map_add, map_add, hψ₀, hψ₀]) }
  have hψ₀_alg : ψ₀Hom.comp (algebraMap γ.E B.obj) = algebraMap γ.E (FractionRing (strictHenselizationDVR γ.V)) := RingHom.ext fun a ↦
    rmEshToAlgClosure_injective γ (by change rmEshToAlgClosure γ (ψ₀ (algebraMap γ.E B.obj a)) = _; rw [hψ₀, rmEshToAlgClosure_algebraMap]; exact RingHom.congr_fun hψ_alg a)
  let u₀ : Over.mk (Spec.algebraMap γ.E (FractionRing (strictHenselizationDVR γ.V))) ⟶ Over.mk (Spec.algebraMap γ.E B.obj) :=
    Over.homMk (Spec.map (CommRingCat.ofHom ψ₀Hom)) (by dsimp [Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ₀_alg])
  have hu₀ : rmEshToBarSpec γ ≫ u₀ = u := Over.OverMorphism.ext (by
    change Spec.map _ ≫ Spec.map _ = u.left; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show (rmEshToAlgClosure γ).comp ψ₀Hom = ψ from RingHom.ext hψ₀, hψ])
  refine ⟨Additive.ofMul (u₀ ≫ eB.hom ≫ (Limits.kernel.ι f).hom.hom), Additive.toMul.injective ?_⟩
  change rmEshToBarSpec γ ≫ u₀ ≫ eB.hom ≫ (Limits.kernel.ι f).hom.hom = x.toMul
  rw [← Category.assoc, hu₀]; dsimp only [u]; rw [Category.assoc, Iso.inv_hom_id_assoc, TauCeti.GroupScheme.kernelLift_ι]

theorem mem_range_rmTateEshToTate_iff (ℓ : ℕ) [Fact ℓ.Prime] (hMulE : MulByDegree γ.E γ.abelianVariety) (t : rmTateModule γ ℓ) :
    t ∈ Set.range (rmTateEshToTate γ ℓ) ↔ ∀ g ∈ TauCeti.inertiaSubgroup (adicField γ.V γ.E), rmLocalGaloisRep γ ℓ g t = t := by
  have hlevel_inj (k : ℕ) : Function.Injective (TauCeti.TateModule.levelMap (p := ℓ) (rmPointsEshToBar γ) k) :=
    fun a b h ↦ Subtype.ext (rmPointsEshToBar_injective γ (by simpa only [TauCeti.TateModule.levelMap_apply] using congrArg Subtype.val h))
  constructor
  · rintro ⟨s, rfl⟩ g hg; refine TauCeti.TateModule.ext fun k ↦ Subtype.ext ?_
    rw [coe_proj_rmLocalGaloisRep, coe_proj_rmTateEshToTate]; refine Additive.toMul.injective ?_
    change rmGalSpec γ (rmLocalGalEquiv γ g) ≫ rmEshToBarSpec γ ≫ _ = rmEshToBarSpec γ ≫ _
    rw [← Category.assoc]; congr 1; refine Over.OverMorphism.ext ?_
    change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) <| RingHom.ext fun z ↦
      (mem_range_rmEshToAlgClosure_iff γ (rmEshToAlgClosure γ z)).mp ⟨z, rfl⟩ g hg
  · intro hfix
    have hmem : t ∈ (TauCeti.TateModule.map (p := ℓ) (rmPointsEshToBar γ)).range := by
      rw [TauCeti.TateModule.mem_range_map_iff _ hlevel_inj]; intro k
      have hx_tor : ℓ ^ k • (TauCeti.TateModule.proj k t : rmAbVarPoints γ) = 0 := AddSubgroup.torsionBy.nsmul_iff.mp (TauCeti.TateModule.proj k t).property
      obtain ⟨y, hy⟩ := mem_range_rmPointsEshToBar_of_torsion_inertia_fixed γ hMulE (pow_ne_zero k (Fact.out : ℓ.Prime).ne_zero) _ hx_tor fun g hg ↦ by
        rw [← coe_proj_rmLocalGaloisRep]; exact congrArg (fun u ↦ (TauCeti.TateModule.proj k u : rmAbVarPoints γ)) (hfix g hg)
      exact ⟨⟨y, AddSubgroup.torsionBy.nsmul_iff.mpr (rmPointsEshToBar_injective γ (by rw [map_nsmul, hy, hx_tor, map_zero]))⟩,
        Subtype.ext (by simpa only [TauCeti.TateModule.levelMap_apply] using hy)⟩
    obtain ⟨s, hs⟩ := hmem; exact ⟨s, by simpa only [rmTateEshToTate, TauCeti.TateModule.mapLinearMap_apply] using hs⟩

/-- The induced Galois automorphism on `Spec Esh` over `Spec γ.E`. -/
def rmGalSpecEsh (σ : Field.absoluteGaloisGroup (adicField γ.V γ.E)) :
    Over.mk (Spec.algebraMap γ.E (FractionRing (strictHenselizationDVR γ.V))) ⟶ Over.mk (Spec.algebraMap γ.E (FractionRing (strictHenselizationDVR γ.V))) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (IsFractionRing.ringEquivOfRingEquiv (galActionStrictHenselizationDVR γ.V γ.E σ)).toRingHom)) (by
    dsimp [Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) <| RingHom.ext fun a ↦ rmEshToAlgClosure_injective γ ?_
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom]; rw [← rmLocalGalEquiv_rmEshToAlgClosure γ σ, rmEshToAlgClosure_algebraMap γ]
    exact (rmLocalGalEquiv γ σ : AlgebraicClosure γ.E ≃ₐ[γ.E] AlgebraicClosure γ.E).commutes a)
/-- Action of `σ ∈ G_K` on `rmAbVarPointsEsh γ` by precomposition with `rmGalSpecEsh γ σ`. -/
def rmPointsEshGaloisAction (σ : Field.absoluteGaloisGroup (adicField γ.V γ.E)) : rmAbVarPointsEsh γ →+ rmAbVarPointsEsh γ :=
  MonoidHom.toAdditive { toFun := fun x ↦ rmGalSpecEsh γ σ ≫ x, map_one' := MonObj.comp_one _, map_mul' := fun x y ↦ MonObj.comp_mul _ x y }
theorem rmTateEshToTate_galois (ℓ : ℕ) [Fact ℓ.Prime] (σ : Field.absoluteGaloisGroup (adicField γ.V γ.E)) (x : TauCeti.TateModule ℓ (rmAbVarPointsEsh γ)) :
    rmTateEshToTate γ ℓ (TauCeti.TateModule.mapLinearMap (rmPointsEshGaloisAction γ σ) x) = rmLocalGaloisRep γ ℓ σ (rmTateEshToTate γ ℓ x) := by
  refine TauCeti.TateModule.ext fun k ↦ Subtype.ext ?_
  rw [coe_proj_rmTateEshToTate, coe_proj_rmLocalGaloisRep, coe_proj_rmTateEshToTate,
    TauCeti.TateModule.mapLinearMap_apply, TauCeti.TateModule.proj_map, TauCeti.TateModule.levelMap_apply]
  refine Additive.toMul.injective ?_
  change rmEshToBarSpec γ ≫ rmGalSpecEsh γ σ ≫ _ = rmGalSpec γ (rmLocalGalEquiv γ σ) ≫ rmEshToBarSpec γ ≫ _
  rw [← Category.assoc, ← Category.assoc]; congr 1; refine Over.OverMorphism.ext ?_
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) <| RingHom.ext fun z ↦ (rmLocalGalEquiv_rmEshToAlgClosure γ σ z).symm

/-! ### 3. Finite étale local DVR extensions inside `strictHenselizationDVR γ.V` -/

private lemma galActionStrictHenselizationDVR_algebraMap (σ : Field.absoluteGaloisGroup (adicField γ.V γ.E)) (a : γ.V) :
    galActionStrictHenselizationDVR γ.V γ.E σ (algebraMap γ.V (strictHenselizationDVR γ.V) a) = algebraMap γ.V (strictHenselizationDVR γ.V) a := by
  set eV := strictHenselizationDVREquivIntegerMaximalUnramified γ.V γ.E; apply eV.injective
  rw [show eV (galActionStrictHenselizationDVR γ.V γ.E σ (algebraMap γ.V _ a)) =
      (TauCeti.restrictMaximalUnramifiedHom (adicField γ.V γ.E) σ).integerAlgEquivOfMemInteger
        (fun u ↦ by simp [Valuation.mem_integer_iff, (TauCeti.restrictMaximalUnramifiedHom (adicField γ.V γ.E) σ).valuation_eq])
        (eV (algebraMap γ.V _ a)) by simp [galActionStrictHenselizationDVR, eV]]
  apply Subtype.ext; rw [AlgEquiv.coe_integerAlgEquivOfMemInteger_apply]
  have he : ((eV (algebraMap γ.V (strictHenselizationDVR γ.V) a) : 𝒪[Unramified (adicField γ.V γ.E)]) : Unramified (adicField γ.V γ.E)) =
      algebraMap (adicField γ.V γ.E) (Unramified (adicField γ.V γ.E)) ((localFieldEquiv γ.V γ.E).eK (algebraMap γ.V γ.E a)) := by
    have h2 : eV (algebraMap γ.V (strictHenselizationDVR γ.V) a) =
        algebraMap 𝒪[adicField γ.V γ.E] 𝒪[Unramified (adicField γ.V γ.E)] ((localFieldEquiv γ.V γ.E).eO a) := (strictHenselizationToIntegerUnramified γ.V γ.E).2.2.2 a
    rw [h2, ← (localFieldEquiv γ.V γ.E).coe_eO a]; rfl
  rw [he, AlgEquiv.commutes]

private lemma ringHom_surjective_of_isAlgClosed_isAlgebraic {A B : Type*} [Field A] [IsAlgClosed A] [Field B] (f : A →+* B)
    (halg : letI : Algebra A B := f.toAlgebra; Algebra.IsAlgebraic A B) : Function.Surjective f := by
  let : Algebra A B := f.toAlgebra; have : Algebra.IsAlgebraic A B := halg; intro b; have hint : IsIntegral A b := Algebra.IsIntegral.isIntegral b
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (minpoly A b) (minpoly.degree_pos hint).ne'; obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have hu : IsUnit q := ((minpoly.irreducible hint).isUnit_or_isUnit hq).resolve_left fun h ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit h; simp at this
  have heq : minpoly A b = Polynomial.X - Polynomial.C a := Polynomial.eq_of_monic_of_associated (minpoly.monic hint) (Polynomial.monic_X_sub_C a) (Associated.symm ⟨hu.unit, hq.symm⟩)
  have h0 := minpoly.aeval A b; rw [heq] at h0; have h1 : b - algebraMap A B a = 0 := by simpa using h0
  exact ⟨a, (sub_eq_zero.mp h1).symm⟩

/-- Finite étale local DVR extension `V₁ / γ.V` embeds locally into `strictHenselizationDVR γ.V`,
is fixed by `τ ^ f` (`f = [k₁ : k]`), and has isomorphic strict henselization over `V₁`. -/
theorem exists_strictHenselization_compat_of_finite_etale (V₁ : Type) [CommRing V₁] [IsDomain V₁]
    [IsDiscreteValuationRing V₁] [Finite (ResidueField V₁)] [Algebra γ.V V₁] [Module.Finite γ.V V₁]
    [Algebra.Etale γ.V V₁] [IsLocalHom (algebraMap γ.V V₁)] :
    ∃ (ι₁ : V₁ →ₐ[γ.V] strictHenselizationDVR γ.V) (_ : IsLocalHom ι₁.toRingHom),
      letI : Algebra V₁ (strictHenselizationDVR γ.V) := ι₁.toRingHom.toAlgebra
      ∃ (_ : strictHenselizationDVR V₁ ≃ₐ[V₁] strictHenselizationDVR γ.V) (f : ℕ),
        1 ≤ f ∧ Nat.card (ResidueField V₁) = Nat.card (ResidueField γ.V) ^ f ∧
        let σ := TauCeti.arithFrobLift (adicField γ.V γ.E)
        let τ₁ := (galActionStrictHenselizationDVR γ.V γ.E σ) ^ f
        (∀ v : V₁, τ₁ (ι₁ v) = ι₁ v) ∧ (∀ w : ResidueField (strictHenselizationDVR γ.V), ResidueField.mapEquiv τ₁ w = w ^ Nat.card (ResidueField V₁)) := by
  let f : ℕ := Module.finrank (ResidueField γ.V) (ResidueField V₁); have hf_pos : 1 ≤ f := Module.finrank_pos
  have hcard : Nat.card (ResidueField V₁) = Nat.card (ResidueField γ.V) ^ f := Module.natCard_eq_pow_finrank
  have : IsAlgClosed (ResidueField (strictHenselizationDVR γ.V)) := IsAlgClosed.of_ringEquiv _ _ (strictHenselizationResidueEquiv γ.V).symm
  have : Algebra.IsAlgebraic (ResidueField γ.V) (ResidueField V₁) := Algebra.IsIntegral.isAlgebraic
  let jRes : ResidueField V₁ →ₐ[ResidueField γ.V] ResidueField (strictHenselizationDVR γ.V) := IsAlgClosed.lift
  let ψ : V₁ →ₐ[γ.V] ResidueField (strictHenselizationDVR γ.V) :=
    { (jRes.toRingHom.comp (residue V₁)) with
      commutes' := fun a ↦ by change jRes (residue V₁ (algebraMap γ.V V₁ a)) = residue _ (algebraMap γ.V _ a); rw [← ResidueField.algebraMap_residue a, jRes.commutes, ResidueField.algebraMap_residue] }
  obtain ⟨ι₁, hι₁, hι₁_uniq⟩ := (TauCeti.HenselianLocalRing.comp_bijective_of_algebra (R := γ.V) (S := strictHenselizationDVR γ.V) (A := V₁)).existsUnique ψ
  have hι₁_res (v : V₁) : residue (strictHenselizationDVR γ.V) (ι₁ v) = jRes (residue V₁ v) := AlgHom.congr_fun hι₁ v
  have hι₁_loc : IsLocalHom ι₁.toRingHom := ⟨fun v hv ↦ (residue_ne_zero_iff_isUnit v).mp fun h0 ↦ (residue_ne_zero_iff_isUnit (ι₁ v)).mpr hv (by rw [hι₁_res, h0, map_zero])⟩
  let : Algebra V₁ (strictHenselizationDVR γ.V) := ι₁.toRingHom.toAlgebra
  have : IsScalarTower γ.V V₁ (strictHenselizationDVR γ.V) := IsScalarTower.of_algebraMap_eq fun a ↦ (ι₁.commutes a).symm
  have : IsLocalHom (algebraMap V₁ (strictHenselizationDVR γ.V)) := hι₁_loc
  let σ := TauCeti.arithFrobLift (adicField γ.V γ.E); let τ := galActionStrictHenselizationDVR γ.V γ.E σ; let τ₁ := τ ^ f
  have hτ_frob (w : ResidueField (strictHenselizationDVR γ.V)) : ResidueField.mapEquiv τ w = w ^ Nat.card (ResidueField γ.V) :=
    residueField_galActionStrictHenselizationDVR_of_isArithFrobeniusLift γ.V γ.E (TauCeti.isArithFrobeniusLift_arithFrobLift _) w
  have hτ_pow_frob (m : ℕ) (w : ResidueField (strictHenselizationDVR γ.V)) : ResidueField.mapEquiv (τ ^ m) w = w ^ (Nat.card (ResidueField γ.V) ^ m) := by
    induction m generalizing w with | zero => simp [RingAut.one_eq_refl] | succ m ih =>
      rw [show ResidueField.mapEquiv (τ ^ (m + 1)) w = ResidueField.mapEquiv (τ ^ m) (ResidueField.mapEquiv τ w) by
          rw [pow_succ]; exact congrArg (fun e : RingAut _ ↦ e w) (ResidueField.mapAut.map_mul (τ ^ m) τ), hτ_frob, ih, ← pow_mul, ← pow_succ']
  have hτ₁_frob (w : ResidueField (strictHenselizationDVR γ.V)) : ResidueField.mapEquiv τ₁ w = w ^ Nat.card (ResidueField V₁) := by rw [hcard]; exact hτ_pow_frob f w
  have hτ₁_comm (a : γ.V) : τ₁ (algebraMap γ.V _ a) = algebraMap γ.V _ a := by
    change (τ ^ f) (algebraMap γ.V _ a) = algebraMap γ.V _ a
    induction f with | zero => rfl | succ m ih => rw [pow_succ, RingAut.mul_apply, galActionStrictHenselizationDVR_algebraMap γ σ a, ih]
  let τ₁Alg : strictHenselizationDVR γ.V →ₐ[γ.V] strictHenselizationDVR γ.V := { τ₁.toRingHom with commutes' := hτ₁_comm }
  have hτ₁_fix (v : V₁) : τ₁ (ι₁ v) = ι₁ v := AlgHom.congr_fun (hι₁_uniq (τ₁Alg.comp ι₁) (AlgHom.ext fun w ↦ by
    change ResidueField.mapEquiv τ₁ (residue _ (ι₁ w)) = ψ w
    rw [hτ₁_frob, hι₁_res, ← map_pow]; let _ := Fintype.ofFinite (ResidueField V₁); rw [Nat.card_eq_fintype_card, FiniteField.pow_card]; rfl)) v
  have hksh_alg_k : Algebra.IsAlgebraic (ResidueField γ.V) (ResidueField (strictHenselizationDVR γ.V)) := ⟨fun w ↦ by
    let eResV := strictHenselizationResidueEquiv γ.V; obtain ⟨p, hp0, hpw⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ResidueField γ.V) (eResV w)
    refine ⟨p, hp0, eResV.injective ?_⟩; rw [map_zero, ← hpw, Polynomial.aeval_def, Polynomial.aeval_def, ← RingEquiv.coe_toRingHom, Polynomial.hom_eval₂]
    congr 1; exact RingHom.ext fun z ↦ by obtain ⟨a, rfl⟩ := residue_surjective z; exact strictHenselizationResidueEquiv_algebraMap γ.V a⟩
  have : Algebra.IsAlgebraic (ResidueField V₁) (ResidueField (strictHenselizationDVR γ.V)) := Algebra.IsAlgebraic.tower_top (K := ResidueField γ.V) (L := ResidueField V₁)
  let eLift : AlgebraicClosure (ResidueField V₁) →ₐ[ResidueField V₁] ResidueField (strictHenselizationDVR γ.V) := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure (ResidueField V₁)) (ResidueField (strictHenselizationDVR γ.V)) := eLift.toRingHom.toAlgebra
  have : IsScalarTower (ResidueField V₁) (AlgebraicClosure (ResidueField V₁)) (ResidueField (strictHenselizationDVR γ.V)) := IsScalarTower.of_algebraMap_eq fun z ↦ (eLift.commutes z).symm
  have : Algebra.IsAlgebraic (AlgebraicClosure (ResidueField V₁)) (ResidueField (strictHenselizationDVR γ.V)) :=
    Algebra.IsAlgebraic.tower_top (K := ResidueField V₁) (L := AlgebraicClosure (ResidueField V₁))
  let eRes₁ : AlgebraicClosure (ResidueField V₁) ≃+* ResidueField (strictHenselizationDVR γ.V) :=
    RingEquiv.ofBijective eLift.toRingHom ⟨RingHom.injective _, ringHom_surjective_of_isAlgClosed_isAlgebraic _ inferInstance⟩
  have heRes₁_res (w : V₁) : eRes₁ (algebraMap (ResidueField V₁) _ (residue V₁ w)) = residue (strictHenselizationDVR γ.V) (ι₁ w) :=
    (eLift.commutes (residue V₁ w)).trans (ResidueField.algebraMap_residue w)
  obtain ⟨fwd, hfwd_res, _⟩ := strictHenselizationDVR_existsUnique_lift V₁ (S := strictHenselizationDVR γ.V) eRes₁.toRingHom heRes₁_res
  let : Algebra γ.V (strictHenselizationDVR V₁) := ((algebraMap V₁ (strictHenselizationDVR V₁)).comp (algebraMap γ.V V₁)).toAlgebra
  have : IsScalarTower γ.V V₁ (strictHenselizationDVR V₁) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let φ₀ : AlgebraicClosure (ResidueField γ.V) ≃+* ResidueField (strictHenselizationDVR V₁) :=
    (strictHenselizationResidueEquiv γ.V).symm.trans (eRes₁.symm.trans (strictHenselizationResidueEquiv V₁).symm)
  obtain ⟨bwd, hbwd_res, _⟩ := strictHenselizationDVR_existsUnique_lift γ.V (S := strictHenselizationDVR V₁) φ₀.toRingHom fun a ↦ by
    change (strictHenselizationResidueEquiv V₁).symm (eRes₁.symm ((strictHenselizationResidueEquiv γ.V).symm _)) = _
    rw [← strictHenselizationResidueEquiv_algebraMap γ.V a, RingEquiv.symm_apply_apply, ← ι₁.commutes a,
      ← heRes₁_res (algebraMap γ.V V₁ a), RingEquiv.symm_apply_apply, ← strictHenselizationResidueEquiv_algebraMap V₁, RingEquiv.symm_apply_apply]; rfl
  have hbwd_comm (v : V₁) : bwd (ι₁ v) = algebraMap V₁ (strictHenselizationDVR V₁) v := AlgHom.congr_fun
    ((TauCeti.HenselianLocalRing.comp_bijective_of_algebra (R := γ.V) (S := strictHenselizationDVR V₁) (A := V₁)).1 (a₁ := bwd.comp ι₁)
      (a₂ := IsScalarTower.toAlgHom γ.V V₁ (strictHenselizationDVR V₁)) (AlgHom.ext fun w ↦ by
        change residue _ (bwd (ι₁ w)) = residue _ (algebraMap V₁ _ w); rw [hbwd_res]
        simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, φ₀, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
        rw [← heRes₁_res w, RingEquiv.symm_apply_apply, ← strictHenselizationResidueEquiv_algebraMap V₁ w, RingEquiv.symm_apply_apply])) v
  let bwd₁ : strictHenselizationDVR γ.V →ₐ[V₁] strictHenselizationDVR V₁ := { bwd.toRingHom with commutes' := hbwd_comm }
  have hfb : (fwd.restrictScalars γ.V).comp bwd = AlgHom.id γ.V (strictHenselizationDVR γ.V) := strictHenselizationDVR_eq_id γ.V _ fun x ↦ by
    change residue _ (fwd (bwd x)) = _; rw [hfwd_res, hbwd_res]
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, φ₀, RingEquiv.trans_apply, RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply]
  have hbf : bwd₁.comp fwd = AlgHom.id V₁ (strictHenselizationDVR V₁) := strictHenselizationDVR_eq_id V₁ _ fun y ↦ by
    change residue _ (bwd (fwd y)) = _; rw [hbwd_res, hfwd_res]
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, φ₀, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  exact ⟨ι₁, hι₁_loc, AlgEquiv.ofAlgHom fwd bwd₁ (AlgHom.ext fun x ↦ AlgHom.congr_fun hfb x) hbf, f, hf_pos, hcard, hτ₁_fix, hτ₁_frob⟩

end Lib.NumberTheory.SemistableReduction
