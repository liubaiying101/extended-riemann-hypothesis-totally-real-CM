module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitAbPairForms
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitBaseFracEmb
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitK1RatioEval
import Lib.HilbertModularForms.Silliman.ConstTerm.NormBundlePullbackBase
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.BorelQExpAux
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitSegreRatioEval
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
import Mathlib.Algebra.CharP.Pi
import Mathlib.Tactic.HaveI

/-!
# Ratio Form Identities, `OrbitG0`-Equivariance, and Segre Chart Generation (`OrbitFracAct`)

1. `rmLevelRatioForm_div_eq_abHol`, `torsRatioForm_div_eq_abHol`, `orbitAbPairForm_div_mem_adjoin_K1`.
2. `orbitK1ToFracℂ_act`, `orbitTwistedToFracℂ_act`, `orbitTwistedToFracℂ_inv_of_mem_orbitCore`:
   `diamondOrbitSubgroup`-equivariance of `orbitK1ToFracℂ` and `orbitTwistedToFracℂ`.
3. `isAffineOpen_orbitBaseBasicOpen` and `orbitBaseBasicOpen_section_mem_adjoin_segre`:
   every regular function on `orbitBaseBasicOpen M 𝔫 c₀ s₀` maps under `orbitBaseToFracℂ` into
   `ℂ[segreThetaForm s / segreThetaForm s₀]`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter HomogeneousLocalization IsLocalRing Limits
  MvPolynomial NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular TauCeti.MvPolynomial Topology UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  New New.PointFn New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

attribute [local instance] MvPolynomial.gradedAlgebra

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

section RatioForms

private lemma mul_pow_div_mul_pow {K : Type*} [Field K] (a b : K) (n : ℕ) :
    (a * b ^ n) / (b * b ^ n) = a / b := by
  by_cases h0 : b = 0
  · simp [h0]
  · exact mul_div_mul_right _ _ (pow_ne_zero n h0)

theorem rmLevelRatioForm_div_eq_abHol (M : S7CommonGlobalModels P p m_aux hpm)
    (c₀ : NarrowClassGroup F) (ω : OrbitΩ M c₀) (s₁ s₂ : OrbitT M c₀) :
    algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
        (rmLevelRatioForm (P.t c₀) (M.he c₀) odd_one (M.r c₀) (M.i c₀) (s₁, ω) (s₂, ω)) /
      algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
        (rmLevelRatioForm (P.t c₀) (M.he c₀) odd_one (M.r c₀) (M.i c₀) (s₂, ω) (s₂, ω)) =
    algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
        (rmLevelAbHol M c₀ s₁ ω) /
      algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
        (rmLevelAbHol M c₀ s₂ ω) := by
  let N1 := 4 * 2 ^ Module.finrank ℚ F - 1
  have h1 : rmLevelRatioForm (P.t c₀) (M.he c₀) odd_one (M.r c₀) (M.i c₀) (s₁, ω) (s₂, ω) =
      rmLevelAbHol M c₀ s₁ ω * rmLevelAbHol M c₀ s₂ ω ^ N1 := rfl
  have h2 : rmLevelRatioForm (P.t c₀) (M.he c₀) odd_one (M.r c₀) (M.i c₀) (s₂, ω) (s₂, ω) =
      rmLevelAbHol M c₀ s₂ ω * rmLevelAbHol M c₀ s₂ ω ^ N1 := rfl
  rw [h1, h2, map_mul, map_mul, map_pow]; exact mul_pow_div_mul_pow _ _ N1

theorem torsRatioForm_div_eq_abHol (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (t : MuTorsIdx P 𝔫 c₀) (s₁ s₂ : OrbitT M c₀) :
    algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
        (torsRatioForm P 𝔫 c₀ (M.he c₀) (M.r c₀) t s₁ s₂) /
      algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
        (torsRatioForm P 𝔫 c₀ (M.he c₀) (M.r c₀) t s₂ s₂) =
    algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
        (torsAbHol M 𝔫 c₀ t s₁) /
      algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
        (torsAbHol M 𝔫 c₀ t s₂) := by
  let N1 := 4 * 2 ^ Module.finrank ℚ F - 1
  have h1 : torsRatioForm P 𝔫 c₀ (M.he c₀) (M.r c₀) t s₁ s₂ =
      torsAbHol M 𝔫 c₀ t s₁ * torsAbHol M 𝔫 c₀ t s₂ ^ N1 := rfl
  have h2 : torsRatioForm P 𝔫 c₀ (M.he c₀) (M.r c₀) t s₂ s₂ =
      torsAbHol M 𝔫 c₀ t s₂ * torsAbHol M 𝔫 c₀ t s₂ ^ N1 := rfl
  rw [h1, h2, map_mul, map_mul, map_pow]; exact mul_pow_div_mul_pow _ _ N1

theorem orbitAbPairForm_div_mem_adjoin_K1 (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (p₁ p₂ : OrbitAbIdx M c₀) :
    algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
        (orbitAbPairForm M c₀ p₁) /
      algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
        (orbitAbPairForm M c₀ p₂) ∈
      Algebra.adjoin ℂ (Set.range (orbitK1ToFracℂ M 𝔫 c₀)) := by
  let N1 := 4 * 2 ^ Module.finrank ℚ F - 1
  dsimp only [orbitAbPairForm]
  rw [map_prod, map_prod, ← Finset.prod_div_distrib]
  refine Subalgebra.prod_mem _ fun ω _ ↦ ?_
  have hfac (a b : OrbitT M c₀) :
      rmLevelRatioForm (P.t c₀) (M.he c₀) odd_one (M.r c₀) (M.i c₀) (a, ω) (b, ω) =
        rmLevelAbHol M c₀ a ω * rmLevelAbHol M c₀ b ω ^ N1 := rfl
  rw [hfac (p₁.1 ω) (p₁.2 ω), hfac (p₂.1 ω) (p₂.2 ω), map_mul, map_mul, map_pow, map_pow,
    ← div_mul_div_comm, ← div_pow]
  exact Subalgebra.mul_mem _ (rmLevelAbHol_div_mem_adjoin_K1 M 𝔫 c₀ ω (p₁.1 ω) (p₂.1 ω))
    (Subalgebra.pow_mem _ (rmLevelAbHol_div_mem_adjoin_K1 M 𝔫 c₀ ω (p₁.2 ω) (p₂.2 ω)) N1)

end RatioForms

section ActionEquivariance

/-- `orbitK1ToFracℂ` intertwines `orbitK1G0Aut (mk γ)` with `gl2SmulFracℂ γ.2.1`. -/
theorem orbitK1ToFracℂ_act (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (γ : diamondOrbitSubgroup P 𝔫 c₀) :
    letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    ∀ a : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField,
      orbitK1ToFracℂ M 𝔫 c₀ (orbitK1G0Aut M 𝔫 c₀ (QuotientGroup.mk γ) a) =
        gl2SmulFracℂ γ.2.1 (orbitK1ToFracℂ M 𝔫 c₀ a) := by
  let U' := orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : AlgebraicGeometry.IsIntegral U' := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let qd := stdBaseQD M 𝔫 c₀
  let h : OrbitG0 M 𝔫 c₀ := QuotientGroup.mk γ
  let act : U' ⟶ U' := (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h).asIso.hom
  have : Nonempty qd.ch.W_K1 :=
    ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point qd.ch.τ₀).left (closedPoint ℂ),
      qd.ch.hW_K1_pt trivial⟩⟩
  let : IsDomain Γ(U', qd.ch.W_K1) :=
    Function.Injective.isDomain (orbitK1ChartToFracℂ M 𝔫 c₀) (orbitK1ChartToFracℂ_injective M 𝔫 c₀)
  let : Algebra Γ(U', qd.ch.W_K1) U'.functionField := (U'.germToFunctionField qd.ch.W_K1).hom.toAlgebra
  have : IsFractionRing Γ(U', qd.ch.W_K1) U'.functionField :=
    functionField_isFractionRing_of_isAffineOpen U' qd.ch.W_K1 qd.ch.hW_K1_aff
  refine RingHom.congr_fun (IsFractionRing.ringHom_ext (A := Γ(U', qd.ch.W_K1)) (K := U'.functionField)
    (f1 := (orbitK1ToFracℂ M 𝔫 c₀).comp (orbitK1G0Aut M 𝔫 c₀ h).toRingHom)
    (f2 := (gl2SmulFracℂ γ.2.1).toRingHom.comp (orbitK1ToFracℂ M 𝔫 c₀)) fun sec ↦ ?_)
  change orbitK1ToFracℂ M 𝔫 c₀ (orbitK1G0Aut M 𝔫 c₀ h ((U'.germToFunctionField qd.ch.W_K1).hom sec)) =
    gl2SmulFracℂ γ.2.1 (orbitK1ToFracℂ M 𝔫 c₀ ((U'.germToFunctionField qd.ch.W_K1).hom sec))
  let W' : U'.Opens := act ⁻¹ᵁ qd.ch.W_K1
  have hpt_act (τ : HilbertHalfSpace F) :
      ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left ≫ act =
        ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point ((γ : GL (Fin 2) F) • τ)).left := by
    change ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ ≫
      orbitK1ActOver M 𝔫 c₀ (muLine P 𝔫) h).left = _
    rw [orbitK1ActOver_point, orbitK1Closure_point_eq_of_mk_eq M 𝔫 c₀ (mk_orbitG0Rep M 𝔫 c₀ h)]
  have hW'_ne : Nonempty W' := by
    let act_inv := (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h).asIso.inv
    refine ⟨⟨act_inv (((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point qd.ch.τ₀).left (closedPoint ℂ)), ?_⟩⟩
    change act (act_inv _) ∈ qd.ch.W_K1
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    exact qd.ch.hW_K1_pt (x := closedPoint ℂ) trivial
  have hact_germ : orbitK1G0Aut M 𝔫 c₀ h ((U'.germToFunctionField qd.ch.W_K1).hom sec) =
      (U'.germToFunctionField W').hom (act.app qd.ch.W_K1 sec) :=
    ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap act qd.ch.W_K1) sec
  rw [hact_germ, orbitK1ToFracℂ_germ]
  let ιH := algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
  change _ = gl2SmulFracℂ γ.2.1 (ιH (chartHolNum M 𝔫 c₀ sec) / ιH (chartHolDen M 𝔫 c₀ sec))
  rw [map_div₀, gl2SmulFracℂ_algebraMap, gl2SmulFracℂ_algebraMap]
  have hfD : gl2SmulHol γ.2.1 (chartHolDen M 𝔫 c₀ sec) ≠ 0 :=
    (map_ne_zero_iff _ (gl2SmulHol γ.2.1).injective).mpr (chartHolDen_ne_zero M 𝔫 c₀ sec)
  have hτ₀_W' : New.LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point qd.ch.τ₀).left W' := by
    intro (x : Spec (.of ℂ)) _
    change ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point qd.ch.τ₀).left x ∈ W'
    rw [Subsingleton.elim x (closedPoint ℂ), qd.ch.hτ₀_gen]
    exact Scheme.genericPoint_mem W'
  have hτ₀_γ : New.LandsIn
      ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point ((γ : GL (Fin 2) F) • qd.ch.τ₀)).left qd.ch.W_K1 := by
    rw [← hpt_act]; exact landsIn_preimage.mp hτ₀_W'
  obtain ⟨_, hres⟩ := orbitK1ToFracℂ_germ_eq_div_nhd M 𝔫 c₀ W' (act.app qd.ch.W_K1 sec)
    (f₁ := gl2SmulHol γ.2.1 (chartHolNum M 𝔫 c₀ sec))
    (f₂ := gl2SmulHol γ.2.1 (chartHolDen M 𝔫 c₀ sec))
    hfD qd.ch.τ₀ hτ₀_W' qd.ch.hW_K1_pt (by
      filter_upwards [landsIn_orbitK1_g_nhd qd.ch γ.2.1 qd.ch.τ₀ hτ₀_γ] with z hzγ
      let τz := fun w ↦ UpperHalfPlane.ofComplex (z w)
      have hzW' : New.LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τz).left W' :=
        landsIn_preimage.mpr (by rwa [hpt_act])
      refine ⟨hzW', ?_⟩
      rw [Scheme.Hom.app_eq_appLE, PointFn.ofSection_appLE act le_rfl sec hzW', hpt_act]
      exact (mul_comm _ _).trans (chartHol_eval M 𝔫 c₀ sec ((γ : GL (Fin 2) F) • τz) hzγ).2.symm)
  exact hres

/-- `orbitTwistedToFracℂ` intertwines `orbitTwistedFieldAct (mk γ)` with `gl2SmulFracℂ γ.2.1`. -/
theorem orbitTwistedToFracℂ_act (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (γ : diamondOrbitSubgroup P 𝔫 c₀)
    (x : OrbitTwistedField M 𝔫 c₀) :
    orbitTwistedToFracℂ M 𝔫 c₀ (orbitTwistedFieldAct M 𝔫 c₀ (QuotientGroup.mk γ) x) =
      gl2SmulFracℂ γ.2.1 (orbitTwistedToFracℂ M 𝔫 c₀ x) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  let h : OrbitG0 M 𝔫 c₀ := QuotientGroup.mk γ
  have hcomp (w : OrbitCompositumRing M 𝔫 c₀) :
      orbitCompToFracℂ M 𝔫 c₀ (orbitCompositumG0Aut M 𝔫 c₀ h w) =
        gl2SmulFracℂ γ.2.1 (orbitCompToFracℂ M 𝔫 c₀ w) := by
    induction w using TensorProduct.inductionOn with
    | add u v ihu ihv =>
      rw [map_add (orbitCompositumG0Aut M 𝔫 c₀ h), map_add, map_add, map_add, ihu, ihv]
    | tmul a c =>
      change orbitCompToFracℂ M 𝔫 c₀ (orbitK1G0Aut M 𝔫 c₀ h a ⊗ₜ[M.KGlob] c) = _
      rw [orbitCompToFracℂ_tmul, orbitCompToFracℂ_tmul, map_mul,
        orbitK1ToFracℂ_act M 𝔫 c₀ γ a, gl2SmulFracℂ_complex]
  exact hcomp (orbitTwistedValHom M 𝔫 c₀ x)

theorem orbitTwistedToFracℂ_inv_of_mem_orbitCore (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {γ : diamondOrbitSubgroup P 𝔫 c₀}
    (hγ : γ ∈ orbitCore M 𝔫 c₀) (x : OrbitTwistedField M 𝔫 c₀) :
    gl2SmulFracℂ γ.2.1 (orbitTwistedToFracℂ M 𝔫 c₀ x) = orbitTwistedToFracℂ M 𝔫 c₀ x := by
  rw [← orbitTwistedToFracℂ_act M 𝔫 c₀ γ x]
  have h1 : (QuotientGroup.mk γ : OrbitG0 M 𝔫 c₀) = 1 :=
    (QuotientGroup.eq_one_iff γ).mpr hγ
  rw [h1, orbitTwistedFieldAct_one]

end ActionEquivariance

section SegreChartGen

private lemma away_mvPoly_X_mem_subring {R σ : Type} [CommRing R] [Nontrivial R]
    (s₀ : σ) {K : Type*} [CommRing K] (A : Subring K)
    (φ : Away (homogeneousSubmodule σ R) (X s₀) →+* K)
    (hC : ∀ r : R, φ (algebraMap R (Away (homogeneousSubmodule σ R) (X s₀)) r) ∈ A)
    (hX : ∀ s : σ, φ (Away.isLocalizationElem (mem_X R s₀) (mem_X R s)) ∈ A)
    (x : Away (homogeneousSubmodule σ R) (X s₀)) : φ x ∈ A := by
  let 𝒜 := homogeneousSubmodule σ R
  obtain ⟨⟨deg, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, (rfl : _ = den)⟩⟩, rfl⟩ :=
    HomogeneousLocalization.mk_surjective x
  have hk : k = deg := by
    have hc : ((X s₀ : MvPolynomial σ R) ^ k).coeff (Finsupp.single s₀ k) ≠ 0 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl]; exact one_ne_zero
    simpa [Finsupp.weight_apply] using ((mem_homogeneousSubmodule _ _).mp hden) hc
  subst hk
  let S := Submonoid.powers (X s₀ : MvPolynomial σ R)
  let valH : Away 𝒜 (X s₀) →+* Localization.Away (X s₀ : MvPolynomial σ R) :=
    { toFun := HomogeneousLocalization.val, map_one' := HomogeneousLocalization.val_one,
      map_mul' := HomogeneousLocalization.val_mul, map_zero' := HomogeneousLocalization.val_zero,
      map_add' := HomogeneousLocalization.val_add }
  have hx_eq :
      (HomogeneousLocalization.mk ⟨k, ⟨num, hnum⟩, ⟨X s₀ ^ k, hden⟩, ⟨k, rfl⟩⟩ : Away 𝒜 (X s₀)) =
        ∑ d ∈ num.support, algebraMap R (Away 𝒜 (X s₀)) (num.coeff d) *
          ∏ s ∈ d.support, (Away.isLocalizationElem (mem_X R s₀) (mem_X R s)) ^ d s := by
    refine (show Function.Injective valH from HomogeneousLocalization.val_injective S) ?_
    let loc := algebraMap (MvPolynomial σ R) (Localization.Away (X s₀ : MvPolynomial σ R))
    refine (IsLocalization.map_units (M := S) _ ⟨X s₀ ^ k, k, rfl⟩).mul_right_cancel ?_
    have hvalH (z : Away 𝒜 (X s₀)) : valH z = z.val := rfl
    have hlhs : valH (HomogeneousLocalization.mk ⟨k, ⟨num, hnum⟩, ⟨X s₀ ^ k, hden⟩, ⟨k, rfl⟩⟩) *
        loc (X s₀ ^ k) = loc num := by
      rw [hvalH, HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
      exact IsLocalization.mk'_spec (M := S) (Localization.Away (X s₀ : MvPolynomial σ R)) num ⟨X s₀ ^ k, k, rfl⟩
    rw [hlhs, map_sum, Finset.sum_mul]
    have hterm (d : σ →₀ ℕ) (hd : d ∈ num.support) :
        valH (algebraMap R (Away 𝒜 (X s₀)) (num.coeff d) *
            ∏ s ∈ d.support, (Away.isLocalizationElem (mem_X R s₀) (mem_X R s)) ^ d s) *
          loc (X s₀ ^ k) = loc (MvPolynomial.monomial d (num.coeff d)) := by
      have hdk : ∑ s ∈ d.support, d s = k := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using
          ((mem_homogeneousSubmodule _ _).mp hnum) (MvPolynomial.mem_support_iff.mp hd)
      have hpow_k : loc (X s₀ ^ k) = ∏ s ∈ d.support, loc (X s₀) ^ d s := by
        rw [← hdk, ← Finset.prod_pow_eq_pow_sum, map_prod]; exact Finset.prod_congr rfl fun s _ ↦ map_pow loc _ _
      have hval_C : valH (algebraMap R (Away 𝒜 (X s₀)) (num.coeff d)) = loc (MvPolynomial.C (num.coeff d)) := by
        rw [hvalH]; exact Localization.mk_one_eq_algebraMap (MvPolynomial.C (num.coeff d))
      have hval_X (s : σ) : valH (Away.isLocalizationElem (mem_X R s₀) (mem_X R s)) * loc (X s₀) = loc (X s) := by
        rw [hvalH, Away.isLocalizationElem, Away.mk, HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
        simpa only [pow_one] using
          IsLocalization.mk'_spec (M := S) (Localization.Away (X s₀ : MvPolynomial σ R)) (X s) ⟨X s₀, 1, pow_one _⟩
      rw [map_mul, hval_C, map_prod, hpow_k, mul_assoc, ← Finset.prod_mul_distrib]
      have hpr : ∏ s ∈ d.support, (valH ((Away.isLocalizationElem (mem_X R s₀) (mem_X R s)) ^ d s) * loc (X s₀) ^ d s) =
          ∏ s ∈ d.support, loc (X s) ^ d s :=
        Finset.prod_congr rfl fun s _ ↦ by rw [map_pow, ← mul_pow, hval_X]
      rw [hpr, MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
      congr 1; exact Finset.prod_congr rfl fun s _ ↦ (map_pow loc _ _).symm
    rw [Finset.sum_congr rfl hterm, ← map_sum, ← MvPolynomial.as_sum num]
  rw [hx_eq, map_sum]
  refine A.sum_mem fun d _ ↦ ?_
  rw [map_mul, map_prod]
  exact A.mul_mem (hC _) (A.prod_mem fun s _ ↦ by rw [map_pow]; exact A.pow_mem (hX s) _)

private lemma toSpecCoeff_appLE_eq_awayToSection (R σ : Type) [CommRing R] (s₀ : σ) (r : R) :
    (Proj.toSpecCoeff (homogeneousSubmodule σ R)).appLE ⊤
        (Proj.basicOpen (homogeneousSubmodule σ R) (X s₀)) (by simp)
        ((Scheme.ΓSpecIso (.of R)).inv r) =
      Proj.awayToSection (homogeneousSubmodule σ R) (X s₀)
        (algebraMap R (Away (homogeneousSubmodule σ R) (X s₀)) r) := by
  let 𝒜 := homogeneousSubmodule σ R
  let B := Proj.basicOpen 𝒜 (X s₀)
  let e := Proj.basicOpenIsoAway 𝒜 (X s₀) (mem_X R s₀) one_pos
  let u : Away 𝒜 (X s₀) :=
    e.inv ((Proj.toSpecCoeff 𝒜).appLE ⊤ B (by simp) ((Scheme.ΓSpecIso (.of R)).inv r))
  have hu : Proj.awayToSection 𝒜 (X s₀) u =
      (Proj.toSpecCoeff 𝒜).appLE ⊤ B (by simp) ((Scheme.ΓSpecIso (.of R)).inv r) :=
    ConcreteCategory.congr_hom e.inv_hom_id _
  change (Proj.toSpecCoeff 𝒜).appLE ⊤ B (by simp) ((Scheme.ΓSpecIso (.of R)).inv r) = _
  rw [← hu]; congr 1
  have h1 := ofSection_awayToSection_comp_awayι (𝒜 := 𝒜) (f := X s₀) (mem_X R s₀) one_pos
    u (𝟙 (Spec (.of (Away 𝒜 (X s₀)))))
  rw [Category.id_comp, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id,
    CommRingCat.id_apply] at h1
  have hlands : New.LandsIn (Proj.awayι 𝒜 (X s₀) (mem_X R s₀) one_pos) B := fun x _ ↦ by
    change Proj.awayι 𝒜 (X s₀) (mem_X R s₀) one_pos x ∈ Proj.basicOpen 𝒜 (X s₀)
    rw [← Proj.opensRange_awayι 𝒜 (X s₀) (mem_X R s₀) one_pos]; exact ⟨x, rfl⟩
  rw [← h1, hu, PointFn.ofSection_appLE (Proj.toSpecCoeff 𝒜) (by simp) _ hlands,
    Proj.awayι_toSpecCoeff, PointFn.ofSection_ΓSpecIso_inv]
  rfl

lemma isAffineOpen_orbitBaseBasicOpen (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (s : OrbitBaseSegreCoord M 𝔫 c₀) :
    IsAffineOpen (orbitBaseBasicOpen M 𝔫 c₀ s) := by
  have : IsClosedImmersion (orbitBaseProjMap M 𝔫 c₀) := isClosedImmersion_orbitBaseProjMap M 𝔫 c₀
  exact IsAffineHom.isAffine_preimage _ (Proj.isAffineOpen_basicOpen
    (homogeneousSubmodule (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob) (X s) (mem_X M.OGlob s) one_pos)

/-- Every regular function on `orbitBaseBasicOpen M 𝔫 c₀ s₀` maps under `orbitBaseToFracℂ` into the
`ℂ`-subalgebra generated by `segreThetaForm s / segreThetaForm s₀`. -/
theorem orbitBaseBasicOpen_section_mem_adjoin_segre (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (s₀ : OrbitBaseSegreCoord M 𝔫 c₀) (hs₀ : segreThetaForm M 𝔫 c₀ s₀ ≠ 0) :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    ∃ _ : Nonempty (orbitBaseBasicOpen M 𝔫 c₀ s₀),
      ∀ b : Γ(orbitBaseScheme M 𝔫 c₀, orbitBaseBasicOpen M 𝔫 c₀ s₀),
        orbitBaseToFracℂ M 𝔫 c₀
            ((orbitBaseScheme M 𝔫 c₀).germToFunctionField (orbitBaseBasicOpen M 𝔫 c₀ s₀) b) ∈
          Algebra.adjoin ℂ (Set.range fun s : OrbitBaseSegreCoord M 𝔫 c₀ ↦
            algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
                (segreThetaForm M 𝔫 c₀ s) /
              algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
                (segreThetaForm M 𝔫 c₀ s₀)) := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsClosedImmersion (orbitBaseProjMap M 𝔫 c₀) := isClosedImmersion_orbitBaseProjMap M 𝔫 c₀
  let 𝒜 := homogeneousSubmodule (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob
  let B := Proj.basicOpen 𝒜 (X s₀)
  let U := orbitBaseBasicOpen M 𝔫 c₀ s₀
  obtain ⟨hne, _⟩ := segreThetaForm_div_eq_orbitBaseToFracℂ M 𝔫 c₀ s₀ s₀ hs₀
  refine ⟨hne, fun b ↦ ?_⟩
  have hB_aff : IsAffineOpen B := Proj.isAffineOpen_basicOpen 𝒜 (X s₀) (mem_X M.OGlob s₀) one_pos
  obtain ⟨b_proj, rfl⟩ := ((orbitBaseProjMap M 𝔫 c₀).app_surjective B hB_aff) b
  let e := Proj.basicOpenIsoAway 𝒜 (X s₀) (mem_X M.OGlob s₀) one_pos
  let x : Away 𝒜 (X s₀) := e.inv b_proj
  have hx : Proj.awayToSection 𝒜 (X s₀) x = b_proj := ConcreteCategory.congr_hom e.inv_hom_id b_proj
  rw [← hx]
  let φ : Away 𝒜 (X s₀) →+* FractionRing (HolomorphicHalfSpaceRing F) :=
    (orbitBaseToFracℂ M 𝔫 c₀).comp
      (((orbitBaseScheme M 𝔫 c₀).germToFunctionField U).hom.comp
        (((orbitBaseProjMap M 𝔫 c₀).app B).hom.comp (Proj.awayToSection 𝒜 (X s₀)).hom))
  let A := Algebra.adjoin ℂ (Set.range fun s : OrbitBaseSegreCoord M 𝔫 c₀ ↦
    algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
        (segreThetaForm M 𝔫 c₀ s) /
      algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
        (segreThetaForm M 𝔫 c₀ s₀))
  change φ x ∈ A.toSubring
  refine away_mvPoly_X_mem_subring s₀ A.toSubring φ (fun r ↦ ?_) (fun s ↦ ?_) x
  · have hφr : φ (algebraMap M.OGlob (Away 𝒜 (X s₀)) r) =
        orbitBaseToFracℂ M 𝔫 c₀ (orbitBaseConstHom M 𝔫 c₀ (algebraMap M.OGlob M.KGlob r)) := by
      change orbitBaseToFracℂ M 𝔫 c₀ (((orbitBaseScheme M 𝔫 c₀).germToFunctionField U).hom
        ((orbitBaseProjMap M 𝔫 c₀).app B (Proj.awayToSection 𝒜 (X s₀) (algebraMap M.OGlob _ r)))) = _
      rw [← toSpecCoeff_appLE_eq_awayToSection M.OGlob _ s₀ r, Scheme.Hom.app_eq_appLE]
      congr 1
      have happ : (orbitBaseProjMap M 𝔫 c₀).appLE B U le_rfl
          ((Proj.toSpecCoeff 𝒜).appLE ⊤ B (by simp) ((Scheme.ΓSpecIso (.of M.OGlob)).inv r)) =
          (orbitBaseBase M 𝔫 c₀).appLE ⊤ U (by simp) ((Scheme.ΓSpecIso (.of M.OGlob)).inv r) := by
        have hcomp : (Proj.toSpecCoeff 𝒜).appLE ⊤ B (by simp) ≫
            (orbitBaseProjMap M 𝔫 c₀).appLE B U le_rfl =
            (orbitBaseProjMap M 𝔫 c₀ ≫ Proj.toSpecCoeff 𝒜).appLE ⊤ U (by simp) := by
          simp only [Scheme.Hom.appLE, Category.assoc, Scheme.Hom.comp_app,
            Scheme.Hom.naturality_assoc, ← Functor.map_comp]; rfl
        have := ConcreteCategory.congr_hom hcomp ((Scheme.ΓSpecIso (.of M.OGlob)).inv r)
        have hbase : (orbitBaseProjMap M 𝔫 c₀ ≫ Proj.toSpecCoeff 𝒜).appLE ⊤ U (by simp) =
            (orbitBaseBase M 𝔫 c₀).appLE ⊤ U (by simp) := by
          congr 1; exact orbitBaseProjMap_toSpecCoeff M 𝔫 c₀
        simpa only [hbase, CommRingCat.hom_comp, RingHom.comp_apply] using this
      refine (congrArg ((orbitBaseScheme M 𝔫 c₀).germToFunctionField U).hom happ).trans ?_
      have hres : (orbitBaseBase M 𝔫 c₀).appLE ⊤ U (by simp) ((Scheme.ΓSpecIso (.of M.OGlob)).inv r) =
          (orbitBaseScheme M 𝔫 c₀).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
            ((orbitBaseBase M 𝔫 c₀).appTop ((Scheme.ΓSpecIso (.of M.OGlob)).inv r)) := rfl
      rw [hres]
      have hgerm := ConcreteCategory.congr_hom
        ((orbitBaseScheme M 𝔫 c₀).presheaf.germ_res (homOfLE (le_top : U ≤ ⊤))
          (genericPoint (orbitBaseScheme M 𝔫 c₀)) (Scheme.genericPoint_mem U))
        ((orbitBaseBase M 𝔫 c₀).appTop ((Scheme.ΓSpecIso (.of M.OGlob)).inv r))
      exact hgerm.trans (schemeConstFieldHom_algebraMap M (orbitBaseBase M 𝔫 c₀) _ r).symm
    rw [hφr, orbitBaseToFracℂ_comp_constHom]
    exact A.algebraMap_mem _
  · obtain ⟨_, hs_eq⟩ := segreThetaForm_div_eq_orbitBaseToFracℂ M 𝔫 c₀ s₀ s hs₀
    have hφs : φ (Away.isLocalizationElem (mem_X M.OGlob s₀) (mem_X M.OGlob s)) =
        orbitBaseToFracℂ M 𝔫 c₀ (((orbitBaseScheme M 𝔫 c₀).germToFunctionField U)
          (segreRatioSection M 𝔫 c₀ s₀ s)) := by
      change orbitBaseToFracℂ M 𝔫 c₀ (((orbitBaseScheme M 𝔫 c₀).germToFunctionField U).hom
        ((orbitBaseProjMap M 𝔫 c₀).app B (Proj.awayToSection 𝒜 (X s₀) _))) = _
      rw [Scheme.Hom.app_eq_appLE]; rfl
    rw [Subalgebra.mem_toSubring, hφs, hs_eq]
    exact Algebra.subset_adjoin ⟨s, rfl⟩

end SegreChartGen

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
