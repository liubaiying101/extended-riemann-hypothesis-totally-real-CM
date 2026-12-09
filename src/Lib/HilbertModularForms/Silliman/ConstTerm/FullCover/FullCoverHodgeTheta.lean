module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeThetaBaseO
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeThetaIsoO
public import Lib.HilbertModularForms.Silliman.ConstTerm.FullCover.FullCoverHodge
import Mathlib.Tactic.Choose
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Integral and Generic-Fiber Hodge–Theta Comparisons (`hiso_ωℒ`) on `Y_full`

Connects `ω_full U`, `f_theta_full U^* 𝒪(1)`, `ℒ_even_full U`, and `Q.toQuot.ℒ_even` (for any
`Q : S7QuotientProjPowModel (levelCover U) M_key`) via `HodgeThetaIsoO`:
1. `pullback_projSigmaCoordIncl_mvProjTwistingOne`: `projSigmaCoordIncl^* [𝒪(1)] = [𝒪(1)]`.
2. `pullback_f_theta_full_eq_ℒ_even_full`:
   `f_theta_full^* [𝒪(1)] = [ℒ_even_full U]` on `Y_full U`.
3. `exists_hodge_fTheta_iso_full_odd` & `exists_hodge_quotient_ℒ_even_iso_full_odd`:
   unconditional integral Hodge–`ℒ_even` comparison on `U_full U` for all odd primes `p` (`¬ p ∣ 2`).
4. `hodge_fTheta_iso_full_genFiber` & `hodge_quotient_ℒ_even_iso_full_genFiber`:
   unconditional generic-fiber Hodge–`ℒ_even` comparison on `D(ϖ) ⊆ U_full U` for all primes `p`
   (including `p = 2`) with uniform exponent `K.commonExp`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Limits
  MonoidalCategory MvPolynomial NumberField TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.GAGA Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
open scoped Classical Function nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.FullCover
attribute [local instance] MvPolynomial.gradedAlgebra funLeftMulAction
section TwistingSheafComparisons

/-- Linear coordinate inclusion `projSigmaCoordIncl R τ a` pulls back `𝒪(1)` to `𝒪(1)`. -/
theorem pullback_projSigmaCoordIncl_mvProjTwistingOne (R : Type) [CommRing R]
    {α : Type} [DecidableEq α] (τ : α → Type) (a : α) :
    LineBundleClass.pullback (projSigmaCoordIncl R τ a)
        (LineBundleClass.mk (mvProjTwistingOne R (Σ b, τ b))) =
      LineBundleClass.mk (mvProjTwistingOne R (τ a)) := by
  rw [LineBundleClass.pullback_mk]
  refine LineBundleClass.mk_eq_mk_iff.mpr ?_
  dsimp only [projSigmaCoordIncl, mvProjTwistingOne]
  exact ⟨Proj.pullbackTwistingSheafIso (projSigmaCoordGradedHom R τ a)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (projSigmaCoordAlgHom_surjective R τ a))
    (MvPolynomial.X : (Σ b, τ b) → MvPolynomial (Σ b, τ b) R)
    (fun t ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X R t))
    (Proj.iSup_basicOpen_eq_top _ _ (MvPolynomial.irrelevant_eq_span_X (Σ b, τ b) R).le) 1⟩

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- On `Y_tame_unr U c`, `(f_theta_tame_unr U c)^* [𝒪(1)]` equals `prY_tame_unr^* [L_Y]`. -/
theorem pullback_f_theta_tame_unr_mvProjTwistingOne (U : Design2Setup P p 𝔫)
    (c : NarrowClassGroup F) :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    LineBundleClass.pullback (f_theta_tame_unr U c)
        (LineBundleClass.mk (mvProjTwistingOne U.S.OUnr (σ_tame U c))) =
      LineBundleClass.pullback (prY_tame_unr U c)
        (LineBundleClass.mk (rmMinCompactAugThetaLine (U.G.X c) (U.G.C_aug c))) := by
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  rw [mvProjTwistingOne_eq_projSpacePullback U.S.OUnr (σ_tame U c), ← LineBundleClass.pullback_mk,
    LineBundleClass.pullback_comp]
  dsimp only [f_theta_tame_unr, baseChangeProjImmersion]
  rw [Category.assoc, Category.assoc, ← Category.assoc (projSpaceProdSpecIsoProjMvPoly _ _).hom,
    Iso.hom_inv_id, Category.id_comp, Limits.prod.lift_fst]
  dsimp only [rmMinCompactAugThetaLine]
  rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]

/-- On `Y_comp U c`, `(f_theta_comp U c)^* [𝒪(1)] = [ℒ_even_norm U c (L1_field U c)]`. -/
theorem pullback_f_theta_comp_mvProjTwistingOne (U : Design2Setup P p 𝔫)
    (c : NarrowClassGroup F) :
    LineBundleClass.pullback (f_theta_comp U c)
        (LineBundleClass.mk (mvProjTwistingOne U.S.OUnr (σ_full U))) =
      LineBundleClass.mk (ℒ_even_norm U c (L1_field U c)) := by
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  dsimp only [f_theta_comp, f_theta_norm]
  rw [← LineBundleClass.pullback_comp, pullback_projSigmaCoordIncl_mvProjTwistingOne,
    ← LineBundleClass.pullback_comp, pullback_f_theta_tame_unr_mvProjTwistingOne,
    LineBundleClass.pullback_mk, LineBundleClass.pullback_mk]

/-- Globally on `Y_full U`, `(f_theta_full U)^* [𝒪(1)] = [ℒ_even_full U]`. -/
theorem pullback_f_theta_full_eq_ℒ_even_full (U : Design2Setup P p 𝔫) :
    LineBundleClass.pullback (f_theta_full U)
        (LineBundleClass.mk (mvProjTwistingOne U.S.OUnr (σ_full U))) =
      LineBundleClass.mk (ℒ_even_full U) := by
  rw [LineBundleClass.pullback_mk]
  refine lineBundleClass_eq_of_disjointOpenCover (yCompOpen U) (pairwise_disjoint_yCompOpen U)
    (iSup_yCompOpen U) _ _ fun idx ↦ ?_
  calc LineBundleClass.pullback (yCompOpen U idx).ι
        (LineBundleClass.mk ((InvertibleSheaf.pullback (f_theta_full U)).obj
          (mvProjTwistingOne U.S.OUnr (σ_full U))))
      = LineBundleClass.pullback ((yCompOpenIso U idx).hom ≫ f_theta_comp U idx.1)
          (LineBundleClass.mk (mvProjTwistingOne U.S.OUnr (σ_full U))) := by
        rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp,
          ← yCompOpenIso_hom_comp U idx, Category.assoc, compι_comp_f_theta_full U idx.1 idx.2]
    _ = LineBundleClass.pullback (yCompOpenIso U idx).hom
          (LineBundleClass.mk (ℒ_even_norm U idx.1 (L1_field U idx.1))) := by
        rw [← LineBundleClass.pullback_comp, pullback_f_theta_comp_mvProjTwistingOne U idx.1]
    _ = LineBundleClass.pullback (yCompOpen U idx).ι (LineBundleClass.mk (ℒ_even_full U)) := by
        dsimp only [ℒ_even_full]; rw [pullback_invertibleSheafDisjointGlue, LineBundleClass.pullback_mk]

/-- Compatibility of `U_norm_to_unramifiedCurve` with `unramifiedToOpen` and `π_norm ≫ prY_tame_unr`. -/
theorem U_norm_to_unramifiedCurve_comp_toY (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    U_norm_to_unramifiedCurve U c (L1_field U c) ≫
        unramifiedToOpen U c ≫ (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι =
      (U_norm U c (L1_field U c)).ι ≫ π_norm U c (L1_field U c) ≫ prY_tame_unr U c := by
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  dsimp only [U_norm_to_unramifiedCurve, U_norm_to_tame, isoUnramifiedCurve, unramifiedToOpen,
    unramifiedCurve, S7CommonGlobalModels.sY]
  rw [Category.assoc, ← Category.assoc (pullback.lift _ _ _), pullback.lift_fst,
    Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]

/-- On `U_norm U c (L1_field U c)`, pulling back `mvProjTwistingOne` along `ι ≫ f_theta_comp`
matches the pullback of `unramifiedThetaLine U c` along `U_norm_to_unramifiedCurve`. -/
theorem pullback_U_norm_f_theta_comp_eq_unramifiedThetaLine (U : Design2Setup P p 𝔫)
    (c : NarrowClassGroup F) :
    LineBundleClass.pullback ((U_norm U c (L1_field U c)).ι ≫ f_theta_comp U c)
        (LineBundleClass.mk (mvProjTwistingOne U.S.OUnr (σ_full U))) =
      LineBundleClass.pullback (U_norm_to_unramifiedCurve U c (L1_field U c))
        (LineBundleClass.mk (unramifiedThetaLine U c)) := by
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  rw [← LineBundleClass.pullback_comp, pullback_f_theta_comp_mvProjTwistingOne]
  dsimp only [ℒ_even_norm, unramifiedThetaLine, rmMinCompactAugThetaLine, augMinCompactThetaLine]
  simp only [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, Category.assoc]
  rw [← Category.assoc (U_norm U c (L1_field U c)).ι,
    ← Category.assoc ((U_norm U c (L1_field U c)).ι ≫ π_norm U c (L1_field U c)),
    Category.assoc (U_norm U c (L1_field U c)).ι, ← U_norm_to_unramifiedCurve_comp_toY U c]
  simp only [Category.assoc]

end TwistingSheafComparisons
section IntegralHodgeThetaOdd
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

private theorem isIntegral_unramifiedCurve_of_setup (U : Design2Setup P p 𝔫)
    (c : NarrowClassGroup F) : AlgebraicGeometry.IsIntegral (unramifiedCurve U c) :=
  isIntegral_unramifiedCurve U c (geometricallyConnected_Y_glob U c)

/-- **Unconditional Integral Hodge–`f_theta` Key Formula on `U_full U` for ALL odd primes `p`
(`¬ p ∣ 2`):** produces a SINGLE uniform exponent `E > 0` across all narrow classes `c` with
`[ω_full U] ^ (2 * 2^g * E) = [(U_full U).ι ≫ f_theta_full U]^* [𝒪(1)] ^ E`. -/
theorem exists_hodge_fTheta_iso_full_odd (hg : 2 ≤ Module.finrank ℚ F) (hp2 : ¬ p ∣ 2)
    (U : Design2Setup P p 𝔫) :
    ∃ E : ℕ, 0 < E ∧
      LineBundleClass.mk (ω_full U) ^ (2 * 2 ^ Module.finrank ℚ F * E) =
        LineBundleClass.pullback ((U_full U).ι ≫ f_theta_full U)
          (LineBundleClass.mk (mvProjTwistingOne U.S.OUnr (σ_full U))) ^ E := by
  let : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  have hcomp : ∀ c : NarrowClassGroup F, ∃ expM : ℕ, 0 < expM ∧
      Nonempty ((TauCeti.tensorPow (unramifiedHodgeLine U c)
          (2 * 2 ^ Module.finrank ℚ F * expM)).obj ≅
        (TauCeti.tensorPow (unramifiedThetaLine U c) expM).obj) := fun c ↦ by
    have := isIntegral_unramifiedCurve_of_setup U c
    obtain ⟨expM, hexpM, _, hth⟩ := exists_integral_hodge_theta_iso_unramified_odd hg hp2 U c
    exact ⟨expM, hexpM, hth⟩
  choose expM hexpM hth using hcomp
  let E : ℕ := ∏ c : NarrowClassGroup F, expM c
  refine ⟨E, Finset.prod_pos fun c _ ↦ hexpM c, ?_⟩
  rw [← LineBundleClass.mk_tensorPow, LineBundleClass.pullback_mk, ← LineBundleClass.mk_tensorPow]
  refine lineBundleClass_eq_of_disjointOpenCover (subOpen U) (pairwise_disjoint_subOpen U)
    (iSup_subOpen U) _ _ fun idx ↦ ?_
  rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow,
    LineBundleClass.pullback_pow, LineBundleClass.pullback_pow]
  dsimp only [ω_full]
  rw [pullback_invertibleSheafDisjointGlue, ← LineBundleClass.pullback_mk ((U_full U).ι ≫ f_theta_full U),
    LineBundleClass.pullback_comp, ← Category.assoc, ← subOpenIso_hom_comp U idx,
    Category.assoc, Category.assoc, compι_comp_f_theta_full U idx.1 idx.2,
    ← LineBundleClass.pullback_comp (subOpenIso U idx).hom,
    pullback_U_norm_f_theta_comp_eq_unramifiedThetaLine U idx.1]
  dsimp only [ω_norm]
  rw [← LineBundleClass.pullback_mk (subOpenIso U idx).hom,
    ← LineBundleClass.pullback_mk (U_norm_to_unramifiedCurve U idx.1 (L1_field U idx.1)),
    ← LineBundleClass.pullback_pow, ← LineBundleClass.pullback_pow,
    ← LineBundleClass.pullback_pow, ← LineBundleClass.pullback_pow]
  congr 1; congr 1
  obtain ⟨r, hr⟩ : expM idx.1 ∣ E := Finset.dvd_prod_of_mem expM (Finset.mem_univ idx.1)
  have hbase : LineBundleClass.mk (unramifiedHodgeLine U idx.1) ^
        (2 * 2 ^ Module.finrank ℚ F * expM idx.1) =
      LineBundleClass.mk (unramifiedThetaLine U idx.1) ^ expM idx.1 := by
    rw [← LineBundleClass.mk_tensorPow, ← LineBundleClass.mk_tensorPow]
    exact LineBundleClass.mk_eq_mk_iff.mpr (hth idx.1)
  change LineBundleClass.mk (unramifiedHodgeLine U idx.1) ^ (2 * 2 ^ Module.finrank ℚ F * E) = _
  rw [hr, ← mul_assoc, pow_mul, hbase, ← pow_mul]

/-- **Unconditional Integral `ω_full` ↔ `Q.toQuot.ℒ_even` Isomorphism (`hiso_ωℒ`) for ALL odd
primes `p` (`¬ p ∣ 2`):** for ANY `M_key > 0` and `Q : S7QuotientProjPowModel (levelCover U) M_key`,
produces `E > 0` with an integral isomorphism on `U_full U`:
`(π^* Q.toQuot.ℒ_even|_{U_full})^{⊗ E} ≅ ω_full^{⊗ (|G| * 2 * M_key * vg.D * 2 * 2^g * E)}`. -/
theorem exists_hodge_quotient_ℒ_even_iso_full_odd (hg : 2 ≤ Module.finrank ℚ F) (hp2 : ¬ p ∣ 2)
    (U : Design2Setup P p 𝔫) {M_key : ℕ} (Q : S7QuotientProjPowModel (levelCover U) M_key) :
    ∃ E : ℕ, 0 < E ∧
      Nonempty ((TauCeti.tensorPow ((InvertibleSheaf.pullback
            ((U_full U).ι ≫ projection (levelCover U).σY' Q.toQuot.hσ)).obj Q.toQuot.ℒ_even) E).obj ≅
        (TauCeti.tensorPow (ω_full U)
          (Fintype.card (G_full 𝔫) * (2 * M_key * Q.toQuot.vg.D) *
            (2 * 2 ^ Module.finrank ℚ F * E))).obj) := by
  obtain ⟨E, hE, hkey⟩ := exists_hodge_fTheta_iso_full_odd hg hp2 U
  exact ⟨E, hE, pullback_quotient_ℒ_even_hodge_iso Q (U_full U) (isInvariant_U_full U) (ω_full U)
    (lineBundleClass_ω_full_invariant U) hkey⟩

end IntegralHodgeThetaOdd
section GenericFiberHodgeThetaAllPrimes
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- Generic-fiber open `D(ϖ) ⊆ (U_full U).toScheme` for any nonzero `ϖ ∈ maximalIdeal U.S.OUnr`. -/
def U_full_genFiber (U : Design2Setup P p 𝔫) (ϖ : U.S.OUnr) : (U_full U).toScheme.Opens :=
  (U_full U).toScheme.basicOpen
    (((U_full U).ι ≫ sY_full U).appTop ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv ϖ))

private theorem unramifiedCurve_basicOpen_comm (U : Design2Setup P p 𝔫)
    (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) (ϖ : U.S.OUnr) :
    let D_full := U_full_genFiber U ϖ
    let D_c := (unramifiedCurve U idx.1).basicOpen
      ((unramifiedToBase U idx.1).appTop ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv ϖ))
    let f_idx : (subOpen U idx).toScheme ⟶ unramifiedCurve U idx.1 :=
      (subOpenIso U idx).hom ≫ U_norm_to_unramifiedCurve U idx.1 (L1_field U idx.1)
    f_idx ⁻¹ᵁ D_c = (subOpen U idx).ι ⁻¹ᵁ D_full := by
  intro D_full D_c f_idx
  dsimp only [D_full, D_c, U_full_genFiber]
  rw [Scheme.Hom.preimage_basicOpen, Scheme.Hom.preimage_basicOpen]
  congr 1
  have hbase : f_idx ≫ unramifiedToBase U idx.1 = (subOpen U idx).ι ≫ (U_full U).ι ≫ sY_full U := by
    have h1 : U_norm_to_unramifiedCurve U idx.1 (L1_field U idx.1) ≫ unramifiedToBase U idx.1 =
        (U_norm U idx.1 (L1_field U idx.1)).ι ≫ sY_norm U idx.1 (L1_field U idx.1) := by
      dsimp only [U_norm_to_unramifiedCurve, U_norm_to_tame, isoUnramifiedCurve, unramifiedToBase,
        unramifiedCurve, S7CommonGlobalModels.sY]
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc, Scheme.Hom.resLE_comp_ι, sY_norm,
        Category.assoc]
    dsimp only [f_idx]
    rw [Category.assoc, h1, ← compι_comp_sY_full U idx.1 idx.2, ← Category.assoc,
      ← Category.assoc, Category.assoc (subOpenIso U idx).hom, subOpenIso_hom_comp U idx,
      Category.assoc]
  have happ := congrArg (fun h ↦ h.appTop ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv ϖ)) hbase
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at happ
  exact happ

/-- **All-Primes (Including `p = 2`) Generic-Fiber Hodge–`f_theta` Comparison on `D(ϖ) ⊆ U_full U`**
with uniform exponent `K.commonExp` from `mkS7CommonKeyFormulaPkg hg U.G`. -/
theorem hodge_fTheta_iso_full_genFiber (hg : 2 ≤ Module.finrank ℚ F) (U : Design2Setup P p 𝔫)
    {ϖ : U.S.OUnr} (hϖ_mem : ϖ ∈ maximalIdeal U.S.OUnr) (hϖ_ne : ϖ ≠ 0) :
    let K := mkS7CommonKeyFormulaPkg hg U.G
    let D := U_full_genFiber U ϖ
    LineBundleClass.pullback D.ι (LineBundleClass.mk (ω_full U)) ^
        (2 * 2 ^ Module.finrank ℚ F * K.commonExp) =
      LineBundleClass.pullback (D.ι ≫ (U_full U).ι ≫ f_theta_full U)
        (LineBundleClass.mk (mvProjTwistingOne U.S.OUnr (σ_full U))) ^ K.commonExp := by
  intro K D
  rw [← LineBundleClass.pullback_pow, ← LineBundleClass.pullback_comp,
    ← LineBundleClass.pullback_pow, LineBundleClass.pullback_mk ((U_full U).ι ≫ f_theta_full U),
    ← LineBundleClass.mk_tensorPow, ← LineBundleClass.mk_tensorPow,
    LineBundleClass.pullback_mk, LineBundleClass.pullback_mk]
  let W_D : (Σ _ : NarrowClassGroup F, Q_cl 𝔫) → D.toScheme.Opens := fun idx ↦ D.ι ⁻¹ᵁ subOpen U idx
  have hdisj_D : Pairwise (Disjoint on W_D) := fun i j hij ↦ by
    change Disjoint (D.ι ⁻¹ᵁ subOpen U i) (D.ι ⁻¹ᵁ subOpen U j)
    rw [disjoint_iff]; apply SetLike.ext; rintro ⟨x, hx⟩
    change (x ∈ subOpen U i ∧ x ∈ subOpen U j) ↔ False
    rw [iff_false]; intro h
    exact (disjoint_iff.mp (pairwise_disjoint_subOpen U hij) ▸ h : x ∈ (⊥ : (U_full U).toScheme.Opens))
  have hcov_D : ⨆ idx, W_D idx = ⊤ := by
    apply top_unique; rintro ⟨x, _⟩ _
    obtain ⟨idx, hidx⟩ := Opens.mem_iSup.mp ((iSup_subOpen U) ▸ TopologicalSpace.Opens.mem_top x)
    exact Opens.mem_iSup.mpr ⟨idx, hidx⟩
  refine lineBundleClass_eq_of_disjointOpenCover W_D hdisj_D hcov_D _ _ fun idx ↦ ?_
  let D_c := (unramifiedCurve U idx.1).basicOpen
    ((unramifiedToBase U idx.1).appTop ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv ϖ))
  let f_idx : (subOpen U idx).toScheme ⟶ unramifiedCurve U idx.1 :=
    (subOpenIso U idx).hom ≫ U_norm_to_unramifiedCurve U idx.1 (L1_field U idx.1)
  let g_idx : (W_D idx).toScheme ⟶ (subOpen U idx).toScheme :=
    D.ι.resLE (subOpen U idx) (W_D idx) le_rfl
  have hg_ι : g_idx ≫ (subOpen U idx).ι = (W_D idx).ι ≫ D.ι :=
    Scheme.Hom.resLE_comp_ι D.ι le_rfl
  have hle_Dc : g_idx ⁻¹ᵁ (f_idx ⁻¹ᵁ D_c) = ⊤ := by
    rw [unramifiedCurve_basicOpen_comm U idx ϖ, ← Scheme.Hom.comp_preimage, hg_ι,
      Scheme.Hom.comp_preimage]
    apply top_unique; intro x _; exact ((W_D idx).ι x).2
  let q_idx : (W_D idx).toScheme ⟶ D_c.toScheme :=
    IsOpenImmersion.lift D_c.ι (g_idx ≫ f_idx) (by
      rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩
      change x ∈ (g_idx ≫ f_idx) ⁻¹ᵁ D_c; rw [Scheme.Hom.comp_preimage, hle_Dc]; trivial)
  have hq_ι : q_idx ≫ D_c.ι = g_idx ≫ f_idx := IsOpenImmersion.lift_fac _ _ _
  rw [← LineBundleClass.pullback_mk D.ι, ← LineBundleClass.pullback_mk D.ι,
    LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow,
    LineBundleClass.pullback_pow, LineBundleClass.pullback_pow,
    LineBundleClass.pullback_pow, LineBundleClass.pullback_pow,
    LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, ← hg_ι,
    ← LineBundleClass.pullback_comp g_idx, ← LineBundleClass.pullback_comp g_idx]
  dsimp only [ω_full]
  rw [pullback_invertibleSheafDisjointGlue]
  have hθ_sub : LineBundleClass.pullback (subOpen U idx).ι
        (LineBundleClass.pullback ((U_full U).ι ≫ f_theta_full U)
          (LineBundleClass.mk (mvProjTwistingOne U.S.OUnr (σ_full U)))) =
      LineBundleClass.pullback f_idx (LineBundleClass.mk (unramifiedThetaLine U idx.1)) := by
    rw [LineBundleClass.pullback_comp, ← Category.assoc, ← subOpenIso_hom_comp U idx,
      Category.assoc, Category.assoc, compι_comp_f_theta_full U idx.1 idx.2,
      ← LineBundleClass.pullback_comp (subOpenIso U idx).hom,
      pullback_U_norm_f_theta_comp_eq_unramifiedThetaLine U idx.1,
      LineBundleClass.pullback_comp]
  rw [← LineBundleClass.pullback_mk ((U_full U).ι ≫ f_theta_full U), hθ_sub]
  dsimp only [ω_norm]
  rw [← LineBundleClass.pullback_mk (subOpenIso U idx).hom,
    ← LineBundleClass.pullback_mk (U_norm_to_unramifiedCurve U idx.1 (L1_field U idx.1)),
    LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
    LineBundleClass.pullback_comp, Category.assoc g_idx, ← hq_ι,
    ← LineBundleClass.pullback_comp q_idx, ← LineBundleClass.pullback_comp q_idx]
  simp only [← LineBundleClass.pullback_pow]
  apply congrArg (LineBundleClass.pullback q_idx)
  obtain ⟨_, ⟨e_gen⟩⟩ := unramifiedHodge_thetaLine_genFiber hg U idx.1 hϖ_mem hϖ_ne
  change (Scheme.Modules.restrictFunctor D_c.ι).obj
      (TauCeti.tensorPow (unramifiedHodgeLine U idx.1) _).obj ≅
    (Scheme.Modules.restrictFunctor D_c.ι).obj
      (TauCeti.tensorPow (unramifiedThetaLine U idx.1) K.commonExp).obj at e_gen
  rw [← LineBundleClass.mk_tensorPow, ← LineBundleClass.mk_tensorPow,
    LineBundleClass.pullback_mk, LineBundleClass.pullback_mk]
  refine LineBundleClass.mk_eq_mk_iff.mpr ⟨?_⟩
  exact ((Scheme.Modules.restrictFunctorIsoPullback D_c.ι).app _).symm ≪≫ e_gen ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback D_c.ι).app _

/-- **All-Primes (Including `p = 2`) Generic-Fiber `ω_full` ↔ `Q.toQuot.ℒ_even` Comparison**
on `D(ϖ) ⊆ U_full U`. -/
theorem hodge_quotient_ℒ_even_iso_full_genFiber (hg : 2 ≤ Module.finrank ℚ F)
    (U : Design2Setup P p 𝔫) {M_key : ℕ} (Q : S7QuotientProjPowModel (levelCover U) M_key)
    {ϖ : U.S.OUnr} (hϖ_mem : ϖ ∈ maximalIdeal U.S.OUnr) (hϖ_ne : ϖ ≠ 0) :
    let K := mkS7CommonKeyFormulaPkg hg U.G
    let D := U_full_genFiber U ϖ
    Nonempty ((TauCeti.tensorPow ((InvertibleSheaf.pullback
          (D.ι ≫ (U_full U).ι ≫ projection (levelCover U).σY' Q.toQuot.hσ)).obj Q.toQuot.ℒ_even)
          K.commonExp).obj ≅
      (TauCeti.tensorPow ((InvertibleSheaf.pullback D.ι).obj (ω_full U))
        (Fintype.card (G_full 𝔫) * (2 * M_key * Q.toQuot.vg.D) *
          (2 * 2 ^ Module.finrank ℚ F * K.commonExp))).obj) := by
  intro K D
  have hkey := hodge_fTheta_iso_full_genFiber hg U hϖ_mem hϖ_ne
  let ιU : (U_full U).toScheme ⟶ (levelCover U).Y' := (U_full U).ι
  apply LineBundleClass.mk_eq_mk_iff.mp
  rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow]
  change LineBundleClass.mk ((InvertibleSheaf.pullback
        (D.ι ≫ ιU ≫ projection (levelCover U).σY' Q.toQuot.hσ)).obj Q.toQuot.ℒ_even) ^
      K.commonExp = _
  rw [← LineBundleClass.pullback_mk (D.ι ≫ ιU ≫ projection (levelCover U).σY' Q.toQuot.hσ),
    ← LineBundleClass.pullback_comp D.ι, ← LineBundleClass.pullback_comp ιU, Q.hπ_ℒ,
    LineBundleClass.pullback_pow, LineBundleClass.pullback_pow,
    ← LineBundleClass.pullbackHom_apply ιU, map_prod,
    ← LineBundleClass.pullbackHom_apply D.ι, map_prod]
  simp only [LineBundleClass.pullbackHom_apply]
  have hterm : ∀ g : (levelCover U).G,
      LineBundleClass.pullback D.ι
        (LineBundleClass.pullback ιU
          (LineBundleClass.pullback (((levelCover U).σY' g⁻¹).asIso.hom ≫ (levelCover U).f_theta)
            (LineBundleClass.mk (mvProjTwistingOne (levelCover U).E.O' (levelCover U).σ)))) ^
          K.commonExp =
      LineBundleClass.pullback D.ι (LineBundleClass.mk (ω_full U)) ^
        (2 * 2 ^ Module.finrank ℚ F * K.commonExp) := fun g ↦ by
    let g' : G_full 𝔫 := g
    have hD_inv : (restrictAction (σY_full U) (isInvariant_U_full U) g'⁻¹).asIso.hom ⁻¹ᵁ D = D := by
      dsimp only [D, U_full_genFiber]; rw [Scheme.Hom.preimage_basicOpen]; congr 1
      have hcomm : (restrictAction (σY_full U) (isInvariant_U_full U) g'⁻¹).asIso.hom ≫
          (U_full U).ι ≫ sY_full U = (U_full U).ι ≫ sY_full U := by
        rw [← Category.assoc, restrictAction_hom_ι, Category.assoc, hσY_full_over]
      have happ := congrArg (fun h ↦ h.appTop ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv ϖ)) hcomm
      rw [Scheme.Hom.comp_appTop] at happ; exact happ
    let σD : D.toScheme ⟶ D.toScheme :=
      (restrictAction (σY_full U) (isInvariant_U_full U) g'⁻¹).asIso.hom.resLE D D hD_inv.ge
    have hσD : σD ≫ D.ι = D.ι ≫ (restrictAction (σY_full U) (isInvariant_U_full U) g'⁻¹).asIso.hom :=
      Scheme.Hom.resLE_comp_ι _ hD_inv.ge
    change LineBundleClass.pullback D.ι
        (LineBundleClass.pullback (U_full U).ι
          (LineBundleClass.pullback ((σY_full U g'⁻¹).asIso.hom ≫ f_theta_full U)
            (LineBundleClass.mk (mvProjTwistingOne U.S.OUnr (σ_full U))))) ^ K.commonExp = _
    rw [LineBundleClass.pullback_comp (U_full U).ι, ← Category.assoc,
      ← restrictAction_hom_ι (σY_full U) (isInvariant_U_full U) g'⁻¹, Category.assoc,
      LineBundleClass.pullback_comp D.ι, ← Category.assoc, ← hσD, Category.assoc,
      ← LineBundleClass.pullback_comp σD, ← LineBundleClass.pullback_pow, ← hkey,
      LineBundleClass.pullback_pow, LineBundleClass.pullback_comp σD, hσD,
      ← LineBundleClass.pullback_comp D.ι, lineBundleClass_ω_full_invariant U g']
  rw [← pow_mul, mul_comm (2 * M_key * Q.toQuot.vg.D) K.commonExp, pow_mul, ← Finset.prod_pow,
    Finset.prod_congr rfl (fun g _ ↦ hterm g), Finset.prod_const, Finset.card_univ,
    LineBundleClass.pullback_mk]
  simp only [← pow_mul]
  congr 1; change _ * Fintype.card (G_full 𝔫) * _ = _; ring

end GenericFiberHodgeThetaAllPrimes

end Lib.HilbertModularForms.Silliman.ConstTerm.FullCover
