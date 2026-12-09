module

public import Lib.HilbertModularForms.Geometry.Engine.NormalizationCompact
public import Lib.HilbertModularForms.Geometry.Engine.QuotientOverVeroneseProj
public import Lib.HilbertModularForms.Silliman.DegreeOne.AmpleCommRing
public import Lib.HilbertModularForms.Silliman.DegreeOne.NormCurveAct
public import Lib.HilbertModularForms.Silliman.DegreeOne.NormCurveGlob
public import Lib.HilbertModularForms.Silliman.DegreeOne.ProjLineIso
import Lib.HilbertModularForms.Silliman.DegreeOne.NormCurveGlobAux
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Quotient Modular Curve `Y_mid := Y₀ / (ZMod N)ˣ` (`g = 1`)

Constructs:
1. `yMid B hmN := quotient (yZeroAut B hmN)` over `Spec (.of B.RLoc)` via `QuotientOverVeroneseProj`,
   with `IsProper`, `IsReduced`, `IrreducibleSpace`, `IsIntegral`, `IsNormalScheme`, and
   `yMidGlobalSectionsEquiv : Γ(yMid B (dvd_mul_left m pe), ⊤) ≃+* B.RLoc`.
2. Ample invertible sheaf `ℒ_mid B hmN` and projective closed immersion `exists_closedImmersion_proj_yMid`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits CongruenceSubgroup IsLocalRing
  TauCeti TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient TauCeti.SymmetricAlgebra
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section YMidCurve

variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

attribute [local instance] MvPolynomial.gradedAlgebra

@[instance_reducible]
def trivMulActionFinTwo (N : ℕ) : MulAction (ZMod N)ˣ (Fin 2) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] trivMulActionFinTwo

def vgMid (B : RLocCyclotomicBridge p hm hcop E) (N : ℕ) [NeZero N] :
    GradedVeroneseData B.RLoc (Fin 2) (ZMod N)ˣ :=
  Classical.choice (exists_gradedVeroneseData B.RLoc (Fin 2) (ZMod N)ˣ)

def yZeroToMvProj (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    yZero B hmN ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) B.RLoc) :=
  yZeroProj B hmN ≫ (projectiveLineIsoProjMvPolyGOne B.RLoc).hom

instance isFinite_yZeroToMvProj (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) : IsFinite (yZeroToMvProj B hmN) := by
  dsimp only [yZeroToMvProj]
  exact MorphismProperty.comp_mem @IsFinite _ _ inferInstance inferInstance

lemma yZeroAut_comp_yZeroToMvProj (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ}
    [NeZero N] (hmN : m ∣ N) (g : (ZMod N)ˣ) :
    (yZeroAut B hmN g).asIso.hom ≫ yZeroToMvProj B hmN =
      yZeroToMvProj B hmN ≫ (projPermAction B.RLoc (Fin 2) (ZMod N)ˣ g).asIso.hom := by
  have htriv : (projPermAction B.RLoc (Fin 2) (ZMod N)ˣ g).asIso.hom = 𝟙 _ := by
    change projRename B.RLoc (Fin 2) (MulAction.toPermHom (ZMod N)ˣ (Fin 2) g⁻¹) = 𝟙 _
    have hperm : MulAction.toPermHom (ZMod N)ˣ (Fin 2) g⁻¹ = 1 := by ext x; rfl
    rw [hperm, projRename_one]
  rw [htriv, Category.comp_id, yZeroToMvProj, ← Category.assoc, yZeroAut_comp_yZeroProj]

/-- Invariant affine cover on `yZero B hmN` for the `(ZMod N)ˣ`-action. -/
theorem hasInvariantAffineCover_yZero (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) : HasInvariantAffineCover (yZeroAut B hmN) :=
  hasInvariantAffineCover_of_veronese B.RLoc (Fin 2) (ZMod N)ˣ (yZeroAut B hmN)
    (vgMid B N) (yZeroToMvProj B hmN) (yZeroAut_comp_yZeroToMvProj B hmN)

/-- Quotient curve `Y_mid := Y₀ / (ZMod N)ˣ`. -/
def yMid (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) : Scheme.{0} :=
  quotient (yZeroAut B hmN)

/-- Quotient projection `yZero B hmN ⟶ yMid B hmN`. -/
def yMidProj (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    yZero B hmN ⟶ yMid B hmN :=
  projection (yZeroAut B hmN) (hasInvariantAffineCover_yZero B hmN)

/-- Descended finite morphism from `yMid B hmN` to the Veronese projective space. -/
def yMidVeroneseProj (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    yMid B hmN ⟶ Proj (MvPolynomial.homogeneousSubmodule (vgMid B N).T B.RLoc) :=
  quotProjDesc B.RLoc (Fin 2) (ZMod N)ˣ (yZeroAut B hmN) (vgMid B N)
    (yZeroToMvProj B hmN) (yZeroAut_comp_yZeroToMvProj B hmN)

instance isFinite_yMidVeroneseProj (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) : IsFinite (yMidVeroneseProj B hmN) :=
  isFinite_quotProjDesc B.RLoc (Fin 2) (ZMod N)ˣ (yZeroAut B hmN) (vgMid B N)
    (yZeroToMvProj B hmN) (yZeroAut_comp_yZeroToMvProj B hmN)

instance instOverYMid (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    (yMid B hmN).Over (Spec (.of B.RLoc)) where
  hom := yMidVeroneseProj B hmN ≫
    Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (vgMid B N).T B.RLoc)

theorem yMidProj_over (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    yMidProj B hmN ≫ (yMid B hmN ↘ Spec (.of B.RLoc)) = (yZero B hmN ↘ Spec (.of B.RLoc)) := by
  change yMidProj B hmN ≫ (yMidVeroneseProj B hmN ≫ Proj.toSpecCoeff _) = _
  rw [← Category.assoc]
  have h1 : yMidProj B hmN ≫ yMidVeroneseProj B hmN =
      yZeroToMvProj B hmN ≫ projToVeronese B.RLoc (Fin 2) (ZMod N)ˣ (vgMid B N) :=
    projection_quotProjDesc _ _ _ _ _ _ _
  rw [h1, Category.assoc, projToVeronese_toSpecCoeff, yZeroToMvProj, Category.assoc,
    projectiveLineIsoProjMvPolyGOne_hom_toSpecCoeff, yZeroProj_over]

instance isProper_yMid (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    IsProper (yMid B hmN ↘ Spec (.of B.RLoc)) := by
  change IsProper (yMidVeroneseProj B hmN ≫
    Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (vgMid B N).T B.RLoc))
  exact isProper_quotProjDesc_toSpecCoeff B.RLoc (Fin 2) (ZMod N)ˣ (yZeroAut B hmN) (vgMid B N)
    (yZeroToMvProj B hmN) (yZeroAut_comp_yZeroToMvProj B hmN)

instance isReduced_yMid (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    IsReduced (yMid B hmN) := by
  have _ : IsNormalScheme (yZero B hmN) := isNormalScheme_yZero B hmN
  exact isReduced_quotient (σM := yZeroAut B hmN) (hσM := hasInvariantAffineCover_yZero B hmN)

instance irreducibleSpace_yMid (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) : IrreducibleSpace (yMid B hmN) := by
  have hsurj : Function.Surjective (yMidProj B hmN) :=
    (projection (yZeroAut B hmN) (hasInvariantAffineCover_yZero B hmN)).surjective
  have hrange : Set.range (fun x : yZero B hmN ↦ yMidProj B hmN x) = Set.univ :=
    Set.range_eq_univ.mpr hsurj
  have h_irr : IsIrreducible (Set.range (fun x : yZero B hmN ↦ yMidProj B hmN x)) := by
    rw [← Set.image_univ]
    exact IsIrreducible.image (IrreducibleSpace.isIrreducible_univ (X := yZero B hmN))
      (fun x : yZero B hmN ↦ yMidProj B hmN x) (yMidProj B hmN).continuous.continuousOn
  rw [hrange] at h_irr
  exact { isPreirreducible_univ := h_irr.isPreirreducible,
          toNonempty := ⟨h_irr.nonempty.some⟩ }

instance isIntegral_yMid (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    AlgebraicGeometry.IsIntegral (yMid B hmN) :=
  isIntegral_of_irreducibleSpace_of_isReduced (yMid B hmN)

instance isNormalScheme_yMid (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) : IsNormalScheme (yMid B hmN) := by
  have _ : IsNormalScheme (yZero B hmN) := isNormalScheme_yZero B hmN
  refine IsNormalScheme.of_forall_exists_isOpenImmersion fun y ↦ ?_
  let hσ := hasInvariantAffineCover_yZero B hmN
  obtain ⟨x, rfl⟩ := (projection (yZeroAut B hmN) hσ).surjective y
  let U : InvariantAffineOpens (yZeroAut B hmN) := (invariantAffineCover (yZeroAut B hmN) hσ).idx x
  obtain ⟨q, hq⟩ := (invariantAffineCover (yZeroAut B hmN) hσ).covers x
  let := Scheme.sectionsMulSemiringAction (yZeroAut B hmN) U.property.2
  have _ : Nonempty U.val := ⟨⟨x, U.property.1.range_fromSpec.le ⟨q, hq⟩⟩⟩
  have _ : IsDomain Γ(yZero B hmN, U.val) := AlgebraicGeometry.IsIntegral.component_integral U.val
  have _ : IsIntegrallyClosed Γ(yZero B hmN, U.val) :=
    IsNormalScheme.isIntegrallyClosed_of_isAffineOpen U.property.1
  have _ : IsDomain ↥(FixedPoints.subring Γ(yZero B hmN, U.val) (ZMod N)ˣ) :=
    Function.Injective.isDomain (FixedPoints.subring Γ(yZero B hmN, U.val) (ZMod N)ˣ).subtype
      Subtype.val_injective
  have _ : IsIntegrallyClosed ↥(FixedPoints.subring Γ(yZero B hmN, U.val) (ZMod N)ˣ) :=
    isIntegrallyClosed_fixedPoints Γ(yZero B hmN, U.val) (ZMod N)ˣ
  have hnorm : IsNormalScheme ((chartDiagram (yZeroAut B hmN)).obj U) :=
    isNormalScheme_Spec (CommRingCat.of ↥(FixedPoints.subring Γ(yZero B hmN, U.val) (ZMod N)ˣ))
  have hop : IsOpenImmersion (chartι (yZeroAut B hmN) U) :=
    TauCeti.InvariantQuotient.instIsOpenImmersionChartι U
  refine ⟨_, chartι (yZeroAut B hmN) U, hop, hnorm, ?_⟩
  let q' : Spec Γ(yZero B hmN, U.val) := q
  refine ⟨AffineInvariantQuotient.projection Γ(yZero B hmN, U.val) (ZMod N)ˣ q', ?_⟩
  have h1 : (AffineInvariantQuotient.projection Γ(yZero B hmN, U.val) (ZMod N)ˣ ≫
      chartι (yZeroAut B hmN) U) q' =
      projection (yZeroAut B hmN) hσ (U.property.1.fromSpec q') := by
    rw [← fromSpec_projection hσ U, Scheme.Hom.comp_apply]
  have hq' : U.property.1.fromSpec q' = x := hq
  exact h1.trans (congrArg (projection (yZeroAut B hmN) hσ) hq')

/-- Global sections of `yMid B (dvd_mul_left m pe)` identify with `B.RLoc`. -/
def yMidGlobalSectionsEquiv (B : RLocCyclotomicBridge p hm hcop E) {pe : ℕ} [NeZero pe]
    (hcop_pe : Nat.Coprime m pe) :
    Γ(yMid B (dvd_mul_left m pe), ⊤) ≃+* B.RLoc := by
  let hmN := dvd_mul_left m pe
  let φ : B.RLoc →+* Γ(yMid B hmN, ⊤) :=
    (yMid B hmN ↘ Spec (.of B.RLoc)).appTop.hom.comp (Scheme.ΓSpecIso (.of B.RLoc)).inv.hom
  have hinj_proj : Function.Injective (yMidProj B hmN).appTop.hom := by
    have hsurj : Function.Surjective (yMidProj B hmN) :=
      (projection (yZeroAut B hmN) (hasInvariantAffineCover_yZero B hmN)).surjective
    have _ : IsDominant (yMidProj B hmN) := ⟨hsurj.denseRange⟩
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact (yMidProj B hmN).appLE_injective_of_isDominant ⊤ ((yMidProj B hmN) ⁻¹ᵁ ⊤) le_rfl
  have hcomp_φ : (yMidProj B hmN).appTop.hom.comp φ =
      (yZeroGlobalSectionsEquiv B hcop_pe).symm.toRingHom := by
    ext r
    have h1 := Scheme.Hom.comp_appTop (yMidProj B hmN) (yMid B hmN ↘ Spec (.of B.RLoc))
    change (yMidProj B hmN).appTop ((yMid B hmN ↘ Spec (.of B.RLoc)).appTop
      ((Scheme.ΓSpecIso (.of B.RLoc)).inv r)) = _
    rw [← ConcreteCategory.comp_apply, ← h1, yMidProj_over]
    exact (yZeroGlobalSectionsEquiv_symm_apply B hcop_pe r).symm
  have hinj : Function.Injective φ := fun r₁ r₂ h ↦
    (yZeroGlobalSectionsEquiv B hcop_pe).symm.injective (by
      have hc := congrArg (yMidProj B hmN).appTop.hom h
      change ((yMidProj B hmN).appTop.hom.comp φ) r₁ =
        ((yMidProj B hmN).appTop.hom.comp φ) r₂ at hc
      rw [hcomp_φ] at hc
      exact hc)
  have hsurj : Function.Surjective φ := fun s ↦ by
    obtain ⟨r, hr⟩ := (yZeroGlobalSectionsEquiv B hcop_pe).symm.surjective ((yMidProj B hmN).appTop s)
    refine ⟨r, hinj_proj ?_⟩
    have hr1 : (yMidProj B hmN).appTop (φ r) = (yZeroGlobalSectionsEquiv B hcop_pe).symm r :=
      RingHom.congr_fun hcomp_φ r
    exact hr1.trans hr
  exact (RingEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm

/-- Canonical ample invertible sheaf `ℒ_mid := (yMidVeroneseProj)^* 𝒪(1)` on `yMid B hmN`. -/
def ℒ_mid (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    InvertibleSheaf (yMid B hmN) :=
  let _ := (vgMid B N).fintypeT
  (InvertibleSheaf.pullback (yMidVeroneseProj B hmN)).obj
    ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (vgMid B N).T B.RLoc) 1,
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top (fun t : (vgMid B N).T ↦ MvPolynomial.X t)
        (fun t ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
          (MvPolynomial.isHomogeneous_X _ t))
        (Proj.iSup_basicOpen_eq_top _ _ (MvPolynomial.irrelevant_eq_span_X _ _).le) 1⟩

omit [NeZero m] in
private lemma isProper_projVeronese (B : RLocCyclotomicBridge p hm hcop E) (N : ℕ) [NeZero N] :
    let _ := (vgMid B N).fintypeT
    IsProper (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (vgMid B N).T B.RLoc)) := by
  let _ := (vgMid B N).fintypeT
  have hsurj : Function.Surjective (algebraMap B.RLoc
      (MvPolynomial.homogeneousSubmodule (vgMid B N).T B.RLoc 0)) := fun f ↦ by
    refine ⟨f.1.coeff 0, Subtype.ext ?_⟩
    rw [SetLike.GradeZero.coe_algebraMap]
    change MvPolynomial.C (f.1.coeff 0) = f.1
    rw [f.1.as_sum, Finset.sum_eq_single 0]
    · simp [MvPolynomial.monomial_zero']
    · intro d hd hd0
      exfalso
      have hdeg := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2)
        (Finsupp.mem_support_iff.mp hd)
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hdeg
      apply hd0; ext i; by_contra hi
      have hi' : d i ≠ 0 := by simpa using hi
      have hpos := Finset.single_le_sum (f := fun k ↦ d k) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hi')
      omega
    · intro h0; simp [Finsupp.notMem_support_iff.mp h0]
  have : Algebra.IsIntegral B.RLoc
      (MvPolynomial.homogeneousSubmodule (vgMid B N).T B.RLoc 0) :=
    ⟨fun x ↦ RingHom.isIntegral_of_surjective _ hsurj x⟩
  infer_instance

theorem isAmple_ℒ_mid (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    (LineBundleClass.mk (ℒ_mid B hmN)).IsAmple := by
  let _ := (vgMid B N).fintypeT
  have : IsProper (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (vgMid B N).T B.RLoc)) :=
    isProper_projVeronese B N
  have : CompactSpace (Proj (MvPolynomial.homogeneousSubmodule (vgMid B N).T B.RLoc)) :=
    QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecCoeff _)
  have hamp := Proj.isAmple_twistingSheaf (fun t : (vgMid B N).T ↦ MvPolynomial.X t)
    (fun t ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ t))
    (Proj.iSup_basicOpen_eq_top _ _
      (MvPolynomial.irrelevant_eq_span_X (vgMid B N).T B.RLoc).le) Nat.one_pos
  exact isAmple_pullback_of_isFinite (yMidVeroneseProj B hmN) _ hamp

theorem exists_closedImmersion_proj_yMid (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ}
    [NeZero N] (hmN : m ∣ N) :
    ∃ (d₀ : ℕ) (_ : 0 < d₀) (M_dim : ℕ)
      (jMid : yMid B hmN ⟶
        Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule B.RLoc (Fin (M_dim + 1) → B.RLoc))),
      IsClosedImmersion jMid ∧ jMid.IsOver (Spec (.of B.RLoc)) ∧
      LineBundleClass.pullback jMid (LineBundleClass.mk
        ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule B.RLoc
          (Fin (M_dim + 1) → B.RLoc)) 1, inferInstance⟩) =
        (LineBundleClass.mk (ℒ_mid B hmN)) ^ d₀ :=
  exists_closedImmersion_proj_of_isAmple_commRing (yMid B hmN) (ℒ_mid B hmN) (isAmple_ℒ_mid B hmN)

end YMidCurve

end Lib.HilbertModularForms.Silliman.DegreeOne
