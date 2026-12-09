module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitFieldFracEmb
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitNoetherDim
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitSheetHelpers
public import Lib.HilbertModularForms.Silliman.Rationality.AugComplexModel
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.PrimitiveFormAlgebra
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.SheetLiftsLe
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitFracAct
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitNoetherAlg
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitSegreRatioEval
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SubgroupKoecher
import Lib.HilbertModularForms.Silliman.Rationality.RatioStabilizer
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.LevelSepPoint
import Lib.HilbertModularForms.Silliman.Rationality.SubgroupModularRing
import Mathlib.Algebra.CharP.Pi
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Analytic Sheet Package for `Gamma P 𝔫 c₀` over `segreThetaForm` (`OrbitSheetPackage`)

Builds `OrbitSheetPackage M 𝔫 c₀` (`exists_orbitSheetPackage`) with `orbitΓ₁ ≤ Γ₀ ≤ Gamma P 𝔫 c₀`
and primitive element `α = A / f₀^m ∈ ℂ(range (orbitK1ToFracℂ M 𝔫 c₀))`.
-/

@[expose] public section

noncomputable section

open Complex Filter NumberField NumberField.InfinitePlace TauCeti TauCeti.GlobalNumberFields
  TauCeti.HilbertModular Topology UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

section Package

/-- Analytic sheet package for `Gamma P 𝔫 c₀` over the sheared Segre Noether coordinates. -/
structure OrbitSheetPackage (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) [Fintype (OrbitBaseSegreCoord M 𝔫 c₀)] where
  nn : OrbitSegreNoether M 𝔫 c₀
  Γ₀ : Subgroup (GL (Fin 2) F)
  m : ℕ
  e : ℕ
  hm : 0 < m
  he : 0 < e
  A : HolomorphicHalfSpaceRing F
  R : (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)[X]
  B : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ
  hΓ₁ : orbitΓ₁ M 𝔫 c₀ ≤ Γ₀
  hΓ₀G : Γ₀ ≤ Gamma P 𝔫 c₀
  hA_mem : A ∈ classicalSubgroupSubmodule (orbitΓ₁ M 𝔫 c₀) ((m * segreWeight M 𝔫 c₀ : ℕ) : ℤ)
  hα_K1 : algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) A /
      algebraMap _ _ (nn.f₀ ^ m) ∈ IntermediateField.adjoin ℂ (Set.range (orbitK1ToFracℂ M 𝔫 c₀))
  hR_monic : R.Monic
  hR_deg : R.natDegree = e
  hR_irred : Irreducible (R.map (algebraMap (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
    (FractionRing (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ))))
  hR_eval : R.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℂ _)
      (fun k ↦ algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) (nn.fb k) /
        algebraMap _ _ nn.f₀)) (algebraMap _ _ A / algebraMap _ _ (nn.f₀ ^ m)) = 0
  hB_ne : B ≠ 0
  hB_imm : nn.B_imm ∣ B
  hinv : ∀ γ ∈ Γ₀, ∀ τ, nn.f₀.1 τ ≠ 0 → nn.f₀.1 (γ • τ) ≠ 0 ∧
    (∀ k, (nn.fb k).1 (γ • τ) / nn.f₀.1 (γ • τ) = (nn.fb k).1 τ / nn.f₀.1 τ) ∧
    A.1 (γ • τ) / nn.f₀.1 (γ • τ) ^ m = A.1 τ / nn.f₀.1 τ ^ m
  hsheets : HasSheetLifts Γ₀ nn.f₀ nn.fb (fun τ ↦ A.1 τ / nn.f₀.1 τ ^ m) e R B

lemma OrbitSheetPackage.hx_K1 {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} [Fintype (OrbitBaseSegreCoord M 𝔫 c₀)]
    (nn : OrbitSegreNoether M 𝔫 c₀)
    (k : Fin (Fintype.card (InfinitePlace F))) :
    algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) (nn.fb k) /
        algebraMap _ _ nn.f₀ ∈
      IntermediateField.adjoin ℂ (Set.range (orbitK1ToFracℂ M 𝔫 c₀)) := by
  let emb : HolomorphicHalfSpaceRing F →ₐ[ℂ] FractionRing (HolomorphicHalfSpaceRing F) :=
    IsScalarTower.toAlgHom ℂ _ _
  obtain ⟨s₀, hs₀_pt⟩ := segreThetaForm_nocommon M 𝔫 c₀ (fun _ ↦ UpperHalfPlane.I)
  have hs₀ : segreThetaForm M 𝔫 c₀ s₀ ≠ 0 := fun h0 ↦ hs₀_pt (by rw [h0]; rfl)
  have hs₀' : emb (segreThetaForm M 𝔫 c₀ s₀) ≠ 0 :=
    (map_ne_zero_iff emb (IsFractionRing.injective _ _)).mpr hs₀
  have hseg (s : OrbitBaseSegreCoord M 𝔫 c₀) :
      emb (segreThetaForm M 𝔫 c₀ s) / emb (segreThetaForm M 𝔫 c₀ s₀) ∈
        IntermediateField.adjoin ℂ (Set.range (orbitK1ToFracℂ M 𝔫 c₀)) := by
    obtain ⟨_, heq⟩ := segreThetaForm_div_eq_orbitBaseToFracℂ M 𝔫 c₀ s₀ s hs₀
    change algebraMap _ _ _ / algebraMap _ _ _ ∈ _
    rw [← heq]; exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have hlin (j : Fin (Fintype.card (InfinitePlace F) + 1)) :
      emb (∑ s, nn.Λ j s • segreThetaForm M 𝔫 c₀ s) / emb (segreThetaForm M 𝔫 c₀ s₀) ∈
        IntermediateField.adjoin ℂ (Set.range (orbitK1ToFracℂ M 𝔫 c₀)) := by
    simp only [map_sum, Finset.sum_div, Algebra.smul_def, map_mul, AlgHom.commutes, mul_div_assoc]
    exact sum_mem fun s _ ↦ mul_mem (IntermediateField.algebraMap_mem _ _) (hseg s)
  change emb (nn.fb k) / emb nn.f₀ ∈ _
  rw [← div_div_div_cancel_right₀ hs₀']
  exact div_mem (hlin k.succ) (hlin 0)

private lemma exists_ab_and_tors_denoms (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    (∀ ω : OrbitΩ M c₀, ∃ s : OrbitT M c₀, rmLevelAbHol M c₀ s ω ≠ 0) ∧
    (∀ t : MuTorsIdx P 𝔫 c₀, ∃ s : OrbitT M c₀, torsAbHol M 𝔫 c₀ t s ≠ 0) := by
  let τI : HilbertHalfSpace F := fun _ ↦ UpperHalfPlane.I
  refine ⟨fun ω ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨s, hs⟩ := exists_rmLevelThetaCoord_apply_ne_zero (P.t c₀) (M.he c₀) odd_one
      (M.hr c₀) τI (by have := M.hr3 c₀; omega)
      (rmLevelLift (P.t c₀) (M.e c₀) (M.r c₀ ^ M.i c₀ * (M.r c₀ * M.r c₀ * 1)) τI ω)
    obtain ⟨C, -, hC⟩ := exists_rmLevelAbFun_const (P.t c₀) (M.he c₀) one_ne_zero (M.hr c₀).pos.ne'
      (M.i c₀) ω s
    refine ⟨s, fun h0 ↦ hs ?_⟩
    have hm := hC τI
    rw [show rmLevelAbFun (P.t c₀) (M.e c₀) 1 (M.r c₀) (M.i c₀) (s, ω) τI = 0 from
      congrFun (congrArg Subtype.val h0) τI, mul_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_left (rmLevelUnitFactor_ne_zero _ _ _ _ _ _ _)
  · obtain ⟨s, hs⟩ := exists_rmLevelThetaCoord_apply_ne_zero (P.t c₀) (M.he c₀) odd_one
      (M.hr c₀) τI (by have := M.hr3 c₀; omega) (rmPeriodMap τI ![0, muTorsRep t])
    refine ⟨s, fun h0 ↦ hs ?_⟩
    have hm := rmLevelThetaCoord_muTorsRep_eq_torsAbFun P 𝔫 c₀ (M.he c₀) (M.hr c₀) t s τI
    rw [show torsAbFun P 𝔫 c₀ (M.e c₀) (M.r c₀) t s τI = 0 from
      congrFun (congrArg Subtype.val h0) τI, mul_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_left (rmShiftScaleFactor_ne_zero _ _ _ _ _)

private lemma pow_card_mem_segreWeight
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {φ : HolomorphicHalfSpaceRing F}
    (hφ : φ ∈ classicalSubgroupSubmodule (orbitΓ₁ M 𝔫 c₀) ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)) :
    φ ^ (orbitSegreFinset M 𝔫 c₀).card ∈
      classicalSubgroupSubmodule (orbitΓ₁ M 𝔫 c₀) ((1 * segreWeight M 𝔫 c₀ : ℕ) : ℤ) := by
  let c := (orbitSegreFinset M 𝔫 c₀).card
  have h := classicalSubgroupForms_pow_mem (mem_classicalSubgroupSubmodule_iff.mp hφ) c
  have hcast : ((1 * segreWeight M 𝔫 c₀ : ℕ) : ℤ) = (c : ℤ) * ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) := by
    simp [segreWeight, c]
  have hfn : (φ ^ c).1 = fun τ ↦ φ.1 τ ^ c := funext fun τ ↦ by rw [SubmonoidClass.coe_pow, Pi.pow_apply]
  rw [mem_classicalSubgroupSubmodule_iff, hcast, hfn]; exact h

private lemma rmLevelRatioForm_mem_orbitΓ₁ (hF : 2 ≤ Module.finrank ℚ F)
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (c₁ c₂ : OrbitT M c₀ × OrbitΩ M c₀) :
    rmLevelRatioForm (P.t c₀) (M.he c₀) odd_one (M.r c₀) (M.i c₀) c₁ c₂ ∈
      classicalSubgroupSubmodule (orbitΓ₁ M 𝔫 c₀) ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) :=
  mem_classicalSubgroupSubmodule_iff.mpr <|
    koecher_mem_classicalSubgroupForms_of_finiteIndex hF P c₀
      ((orbitΓ₁_le_gamma M 𝔫 c₀).trans (gamma_le_gammaPrincipal_one P 𝔫 c₀))
      (finiteIndex_orbitΓ₁_in_one M 𝔫 c₀) (rmLevelRatioForm _ _ _ _ _ _ _).2 fun γ hγ ↦
        slash_rmLevelRatioForm (M.he c₀) odd_one (M.hr c₀) (by have := M.hr3 c₀; omega)
          (M.i c₀) (orbitΓ₁_le_rmThetaCong_cut M 𝔫 c₀ hγ) c₁ c₂

theorem exists_orbitSheetPackage (hF : 2 ≤ Module.finrank ℚ F)
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    [Fintype (OrbitBaseSegreCoord M 𝔫 c₀)] :
    Nonempty (OrbitSheetPackage M 𝔫 c₀) := by
  let wS := segreWeight M 𝔫 c₀
  let ιH := algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
  obtain ⟨nn⟩ := exists_orbitSegreNoether hF M 𝔫 c₀
  obtain ⟨hex_ω, hex_t⟩ := exists_ab_and_tors_denoms M 𝔫 c₀
  choose h₀ hh₀ using hex_ω; choose s₀ hs₀ using hex_t
  let ι := (OrbitΩ M c₀ × OrbitT M c₀) ⊕ (MuTorsIdx P 𝔫 c₀ × OrbitT M c₀)
  let y : ι → FractionRing (HolomorphicHalfSpaceRing F)
    | .inl (ω, s) => ιH (rmLevelAbHol M c₀ s ω) / ιH (rmLevelAbHol M c₀ (h₀ ω) ω)
    | .inr (t, s) => ιH (torsAbHol M 𝔫 c₀ t s) / ιH (torsAbHol M 𝔫 c₀ t (s₀ t))
  have hy_K1 (a : ι) : y a ∈ Algebra.adjoin ℂ (Set.range (orbitK1ToFracℂ M 𝔫 c₀)) := by
    cases a with
    | inl p => exact rmLevelAbHol_div_mem_adjoin_K1 M 𝔫 c₀ p.1 p.2 (h₀ p.1)
    | inr p => exact torsAbHol_div_mem_adjoin_K1 M 𝔫 c₀ p.1 p.2 (s₀ p.1)
  let x : Fin (Fintype.card (InfinitePlace F)) → FractionRing (HolomorphicHalfSpaceRing F) :=
    fun k ↦ ιH (nn.fb k) / ιH nn.f₀
  obtain ⟨α, R, D, N, hα_adj, hR_monic, hR_pos, hR_irred, hR_eval, hDN⟩ :=
    exists_primitive_integral_poly_eval₂ x nn.hx_indep y
      (fun a ↦ exists_algDep_over_segre_noether M 𝔫 c₀ nn.Λ nn.hNN nn.hf₀_ne (hy_K1 a))
  have hf₀_ne' : nn.f₀ ≠ 0 := nn.hf₀_ne
  obtain ⟨m, A, hm, hA_eq⟩ := exists_hol_div_pow_of_monic hf₀_ne' nn.fb hR_monic hR_pos hR_eval
  have hα_K1 : ιH A / ιH (nn.f₀ ^ m) ∈ IntermediateField.adjoin ℂ (Set.range (orbitK1ToFracℂ M 𝔫 c₀)) := by
    change algebraMap _ _ A / algebraMap _ _ (nn.f₀ ^ m) ∈ _
    rw [hA_eq]
    refine Algebra.adjoin_le (S := (IntermediateField.adjoin ℂ (Set.range (orbitK1ToFracℂ M 𝔫 c₀))).toSubalgebra) ?_ hα_adj
    rintro _ (⟨k, rfl⟩ | ⟨a, rfl⟩)
    · exact OrbitSheetPackage.hx_K1 nn k
    · exact Algebra.adjoin_le (S := (IntermediateField.adjoin ℂ (Set.range (orbitK1ToFracℂ M 𝔫 c₀))).toSubalgebra)
        (fun _ hz ↦ IntermediateField.subset_adjoin _ _ hz) (hy_K1 a)
  have hf₀_mem := nn.hf₀_mem hF; have hfb_mem := nn.hfb_mem hF
  have hA_mem : A ∈ classicalSubgroupSubmodule (orbitΓ₁ M 𝔫 c₀) ((m * wS : ℕ) : ℤ) := by
    refine mem_classicalSubgroupSubmodule_iff.mpr <|
      koecher_mem_classicalSubgroupForms_of_finiteIndex hF P c₀
        ((orbitΓ₁_le_gamma M 𝔫 c₀).trans (gamma_le_gammaPrincipal_one P 𝔫 c₀))
        (finiteIndex_orbitΓ₁_in_one M 𝔫 c₀) A.2 fun γ hγ ↦ ?_
    have hγ_pos : γ ∈ GL2Plus F := (orbitΓ₁_le_gamma M 𝔫 c₀ hγ).1
    have hα_inv : gl2SmulFracℂ hγ_pos α = α := by
      refine Algebra.adjoin_induction ?_ (gl2SmulFracℂ_complex hγ_pos)
        (fun _ _ _ _ h1 h2 ↦ by rw [map_add, h1, h2])
        (fun _ _ _ _ h1 h2 ↦ by rw [map_mul, h1, h2]) hα_adj
      rintro _ (⟨k, rfl⟩ | ⟨a, rfl⟩)
      · exact gl2SmulFracℂ_div_of_slash_eq hγ_pos nn.hf₀_ne
          ((mem_classicalSubgroupForms_iff.mp (hfb_mem k)).1 γ hγ)
          ((mem_classicalSubgroupForms_iff.mp hf₀_mem).1 γ hγ)
      · cases a with
        | inl p =>
          dsimp only [y, ιH]
          rw [← rmLevelRatioForm_div_eq_abHol M c₀ p.1 p.2 (h₀ p.1)]
          exact gl2SmulFracℂ_div_of_slash_eq hγ_pos (mul_ne_zero (hh₀ p.1) (pow_ne_zero _ (hh₀ p.1)))
            ((mem_classicalSubgroupForms_iff.mp (rmLevelRatioForm_mem_orbitΓ₁ hF M 𝔫 c₀ (p.2, p.1) (h₀ p.1, p.1))).1 γ hγ)
            ((mem_classicalSubgroupForms_iff.mp (rmLevelRatioForm_mem_orbitΓ₁ hF M 𝔫 c₀ (h₀ p.1, p.1) (h₀ p.1, p.1))).1 γ hγ)
        | inr p =>
          dsimp only [y, ιH]
          rw [← torsRatioForm_div_eq_abHol M 𝔫 c₀ p.1 p.2 (s₀ p.1)]
          exact gl2SmulFracℂ_div_of_slash_eq hγ_pos (mul_ne_zero (hs₀ p.1) (pow_ne_zero _ (hs₀ p.1)))
            ((mem_classicalSubgroupForms_iff.mp (torsRatioForm_mem_orbitΓ₁ hF M 𝔫 c₀ p.1 p.2 (s₀ p.1))).1 γ hγ)
            ((mem_classicalSubgroupForms_iff.mp (torsRatioForm_mem_orbitΓ₁ hF M 𝔫 c₀ p.1 (s₀ p.1) (s₀ p.1))).1 γ hγ)
    have hf0m_sl : slash ((m * wS : ℕ) : ℤ) γ (nn.f₀ ^ m).1 = (nn.f₀ ^ m).1 := by
      have hfn : (nn.f₀ ^ m).1 = fun τ ↦ nn.f₀.1 τ ^ m := funext fun τ ↦ by rw [SubmonoidClass.coe_pow, Pi.pow_apply]
      have h1 : slash (wS : ℤ) γ nn.f₀.1 = nn.f₀.1 := (mem_classicalSubgroupForms_iff.mp hf₀_mem).1 γ hγ
      rw [hfn, Nat.cast_mul, slash_pow, h1]
    exact slash_eq_of_gl2SmulFracℂ_div_eq hγ_pos (pow_ne_zero m nn.hf₀_ne) hf0m_sl (hA_eq.symm ▸ hα_inv)
  let cS := (orbitSegreFinset M 𝔫 c₀).card
  have hcS_pos : cS ≠ 0 := (Finset.card_pos.mpr ⟨(1, 1), mem_orbitSegreFinset M 𝔫 c₀ (1, 1)⟩).ne'
  have hBω_ex (ω : OrbitΩ M c₀) := exists_badLocus_poly_classicalSubgroup
    (hasSubpolyGrowth_orbitΓ₁ M 𝔫 c₀) (segreWeight_pos M 𝔫 c₀) one_pos hf₀_mem nn.hf₀_ne nn.fb hfb_mem
    (pow_card_mem_segreWeight M 𝔫 c₀ (rmLevelRatioForm_mem_orbitΓ₁ hF M 𝔫 c₀ (h₀ ω, ω) (h₀ ω, ω)))
    (pow_ne_zero cS (mul_ne_zero (hh₀ ω) (pow_ne_zero _ (hh₀ ω))))
  have hBt_ex (t : MuTorsIdx P 𝔫 c₀) := exists_badLocus_poly_classicalSubgroup
    (hasSubpolyGrowth_orbitΓ₁ M 𝔫 c₀) (segreWeight_pos M 𝔫 c₀) one_pos hf₀_mem nn.hf₀_ne nn.fb hfb_mem
    (pow_card_mem_segreWeight M 𝔫 c₀ (torsRatioForm_mem_orbitΓ₁ hF M 𝔫 c₀ t (s₀ t) (s₀ t)))
    (pow_ne_zero cS (mul_ne_zero (hs₀ t) (pow_ne_zero _ (hs₀ t))))
  choose Bω hBω_ne hBω using hBω_ex; choose Bt hBt_ne hBt using hBt_ex
  let B_den := (∏ ω : OrbitΩ M c₀, Bω ω) * (∏ t : MuTorsIdx P 𝔫 c₀, Bt t)
  have hB_den : B_den ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun ω _ ↦ hBω_ne ω)
    (Finset.prod_ne_zero_iff.mpr fun t _ ↦ hBt_ne t)
  let B_bad := nn.B_imm * nn.B_cusp * (∏ a : ι, D a) * B_den
  have hB_bad : B_bad ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero nn.hB_imm nn.hB_cusp) (Finset.prod_ne_zero_iff.mpr fun a _ ↦ (hDN a).1))
    hB_den
  have h_nz {x₀} (hx : MvPolynomial.eval x₀ (monicDiscriminant R R.natDegree * B_bad) ≠ 0) :
      MvPolynomial.eval x₀ nn.B_imm ≠ 0 ∧ MvPolynomial.eval x₀ nn.B_cusp ≠ 0 ∧
      (∀ a, MvPolynomial.eval x₀ (D a) ≠ 0) ∧
      (∀ ω, MvPolynomial.eval x₀ (Bω ω) ≠ 0) ∧ (∀ t, MvPolynomial.eval x₀ (Bt t) ≠ 0) := by
    simp only [B_bad, B_den, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hx
    exact ⟨hx.2.1.1.1, hx.2.1.1.2, fun a ↦ hx.2.1.2 a (Finset.mem_univ a),
      fun ω ↦ hx.2.2.1 ω (Finset.mem_univ ω), fun t ↦ hx.2.2.2 t (Finset.mem_univ t)⟩
  have hω_nz {ω τ} (hτ : nn.f₀.1 τ ≠ 0)
      (hB : MvPolynomial.eval (fun k ↦ (nn.fb k).1 τ / nn.f₀.1 τ) (Bω ω) ≠ 0) :
      (rmLevelAbHol M c₀ (h₀ ω) ω).1 τ ≠ 0 := fun h0 ↦ hB <| hBω ω τ hτ <| by
    rw [SubmonoidClass.coe_pow, Pi.pow_apply]
    refine (congrArg (fun z : ℂ ↦ z ^ cS) ?_).trans (zero_pow hcS_pos)
    change (rmLevelAbHol M c₀ (h₀ ω) ω).1 τ * _ = 0; rw [h0, zero_mul]
  have ht_nz {t τ} (hτ : nn.f₀.1 τ ≠ 0)
      (hB : MvPolynomial.eval (fun k ↦ (nn.fb k).1 τ / nn.f₀.1 τ) (Bt t) ≠ 0) :
      (torsAbHol M 𝔫 c₀ t (s₀ t)).1 τ ≠ 0 := fun h0 ↦ hB <| hBt t τ hτ <| by
    rw [SubmonoidClass.coe_pow, Pi.pow_apply]
    refine (congrArg (fun z : ℂ ↦ z ^ cS) ?_).trans (zero_pow hcS_pos)
    change (torsAbHol M 𝔫 c₀ t (s₀ t)).1 τ * _ = 0; rw [h0, zero_mul]
  have : ((orbitΓ₁ M 𝔫 c₀).subgroupOf (GammaPrincipal P 1 c₀)).FiniteIndex :=
    finiteIndex_orbitΓ₁_in_one M 𝔫 c₀
  obtain ⟨Γ₀, B_orb, hΓ₁, hΓ₀G, hB_orb, hinv, hsheets⟩ :=
    exists_ratioStabilizer_sheet_lifts_le P c₀ (hasSubpolyGrowth_orbitΓ₁ M 𝔫 c₀)
      (orbitΓ₁_le_gamma M 𝔫 c₀) (gamma_le_gammaPrincipal_one P 𝔫 c₀)
      (fun g hg γ hγ ↦ conj_mem_orbitΓ₁ M 𝔫 c₀ hg hγ) (segreWeight_pos M 𝔫 c₀) hm
      hf₀_mem nn.hf₀_ne hfb_mem nn.hno_common nn.hx_indep hA_mem hR_pos R hR_monic rfl hR_irred
      B_bad hB_bad
      (fun τ hτ _ ↦ by
        have h := eval_algDep_div_at_halfSpace hf₀_ne' (pow_ne_zero m hf₀_ne') nn.fb
          (hA_eq.symm ▸ hR_eval) hτ (by rw [SubmonoidClass.coe_pow, Pi.pow_apply]; exact pow_ne_zero m hτ)
        simpa only [SubmonoidClass.coe_pow, Pi.pow_apply] using h)
      (fun τ hτ hB ↦ nn.himm τ hτ (h_nz hB).1)
      (fun τ₁ τ₂ hτ₁ hτ₂ hB hx_eq hα_eq ↦ by
        obtain ⟨-, -, hD_nz, hBω_nz, hBt_nz⟩ := h_nz hB
        have hω_prop (ω : OrbitΩ M c₀) : ∃ c : ℂ, c ≠ 0 ∧ ∀ s : OrbitT M c₀,
            rmLevelThetaCoord (P.t c₀) (M.e c₀) 1 (M.r c₀) τ₁ s
              (rmLevelLift (P.t c₀) (M.e c₀) (M.r c₀ ^ M.i c₀ * (M.r c₀ * M.r c₀ * 1)) τ₁ ω) =
            c * rmLevelThetaCoord (P.t c₀) (M.e c₀) 1 (M.r c₀) τ₂ s
              (rmLevelLift (P.t c₀) (M.e c₀) (M.r c₀ ^ M.i c₀ * (M.r c₀ * M.r c₀ * 1)) τ₂ ω) := by
          have hb1 := hω_nz hτ₁ (hBω_nz ω); have hb2 := hω_nz hτ₂ (hx_eq ▸ hBω_nz ω)
          have hu1 := rmLevelUnitFactor_ne_zero (P.t c₀) (M.e c₀) 1 (M.r c₀) (M.i c₀) ω τ₁
          have hu2 := rmLevelUnitFactor_ne_zero (P.t c₀) (M.e c₀) 1 (M.r c₀) (M.i c₀) ω τ₂
          refine ⟨(rmLevelAbHol M c₀ (h₀ ω) ω).1 τ₁ / (rmLevelAbHol M c₀ (h₀ ω) ω).1 τ₂ *
              rmLevelUnitFactor (P.t c₀) (M.e c₀) 1 (M.r c₀) (M.i c₀) ω τ₂ /
              rmLevelUnitFactor (P.t c₀) (M.e c₀) 1 (M.r c₀) (M.i c₀) ω τ₁,
            div_ne_zero (mul_ne_zero (div_ne_zero hb1 hb2) hu2) hu1, fun s ↦ ?_⟩
          have hr1 := eval_rat_rel_at_halfSpace hf₀_ne' (hh₀ ω) nn.fb (D (.inl (ω, s))) (N (.inl (ω, s)))
            (hA_eq.symm ▸ (hDN (.inl (ω, s))).2) hτ₁ hb1
          have hr2 := eval_rat_rel_at_halfSpace hf₀_ne' (hh₀ ω) nn.fb (D (.inl (ω, s))) (N (.inl (ω, s)))
            (hA_eq.symm ▸ (hDN (.inl (ω, s))).2) hτ₂ hb2
          rw [← hx_eq, ← hα_eq] at hr2
          have hdiv := mul_left_cancel₀ (hD_nz (.inl (ω, s))) (hr1.trans hr2.symm)
          have hab : (rmLevelAbHol M c₀ s ω).1 τ₁ * (rmLevelAbHol M c₀ (h₀ ω) ω).1 τ₂ =
              (rmLevelAbHol M c₀ s ω).1 τ₂ * (rmLevelAbHol M c₀ (h₀ ω) ω).1 τ₁ := (div_eq_div_iff hb1 hb2).mp hdiv
          obtain ⟨C, -, hC⟩ := exists_rmLevelAbFun_const (P.t c₀) (M.he c₀) one_ne_zero (M.hr c₀).pos.ne' (M.i c₀) ω s
          have e1 := hC τ₁; have e2 := hC τ₂
          refine mul_left_cancel₀ hu1 ?_; rw [e1]
          change C * (rmLevelAbHol M c₀ s ω).1 τ₁ = _
          change _ = C * (rmLevelAbHol M c₀ s ω).1 τ₂ at e2
          field_simp [hu1, hu2, hb2]; linear_combination C * hab - (rmLevelAbHol M c₀ (h₀ ω) ω).1 τ₁ * e2
        have ht_prop (t : MuTorsIdx P 𝔫 c₀) : ∃ c : ℂ, c ≠ 0 ∧ ∀ s : OrbitT M c₀,
            rmLevelThetaCoord (P.t c₀) (M.e c₀) 1 (M.r c₀) τ₂ s (rmPeriodMap τ₂ ![0, muTorsRep t]) =
            c * rmLevelThetaCoord (P.t c₀) (M.e c₀) 1 (M.r c₀) τ₁ s (rmPeriodMap τ₁ ![0, muTorsRep t]) := by
          have hb1 := ht_nz hτ₁ (hBt_nz t); have hb2 := ht_nz hτ₂ (hx_eq ▸ hBt_nz t)
          have hu1 := rmShiftScaleFactor_ne_zero (M.e c₀) (M.r c₀ * M.r c₀ * 1) 0 (muTorsRep t) τ₁
          have hu2 := rmShiftScaleFactor_ne_zero (M.e c₀) (M.r c₀ * M.r c₀ * 1) 0 (muTorsRep t) τ₂
          refine ⟨(torsAbHol M 𝔫 c₀ t (s₀ t)).1 τ₂ / (torsAbHol M 𝔫 c₀ t (s₀ t)).1 τ₁ *
              rmShiftScaleFactor (M.e c₀) (M.r c₀ * M.r c₀ * 1) 0 (muTorsRep t) τ₁ /
              rmShiftScaleFactor (M.e c₀) (M.r c₀ * M.r c₀ * 1) 0 (muTorsRep t) τ₂,
            div_ne_zero (mul_ne_zero (div_ne_zero hb2 hb1) hu1) hu2, fun s ↦ ?_⟩
          have hr1 := eval_rat_rel_at_halfSpace hf₀_ne' (hs₀ t) nn.fb (D (.inr (t, s))) (N (.inr (t, s)))
            (hA_eq.symm ▸ (hDN (.inr (t, s))).2) hτ₁ hb1
          have hr2 := eval_rat_rel_at_halfSpace hf₀_ne' (hs₀ t) nn.fb (D (.inr (t, s))) (N (.inr (t, s)))
            (hA_eq.symm ▸ (hDN (.inr (t, s))).2) hτ₂ hb2
          rw [← hx_eq, ← hα_eq] at hr2
          have hdiv := mul_left_cancel₀ (hD_nz (.inr (t, s))) (hr2.trans hr1.symm)
          have hab := (div_eq_div_iff hb2 hb1).mp hdiv
          have e1 := rmLevelThetaCoord_muTorsRep_eq_torsAbFun P 𝔫 c₀ (M.he c₀) (M.hr c₀) t s τ₁
          have e2 := rmLevelThetaCoord_muTorsRep_eq_torsAbFun P 𝔫 c₀ (M.he c₀) (M.hr c₀) t s τ₂
          refine mul_left_cancel₀ hu2 ?_; rw [e2]
          generalize rmShiftPhase (P.t c₀) (M.e c₀) 1 (M.r c₀) 0 s = C at e1 ⊢
          change C * (torsAbHol M 𝔫 c₀ t s).1 τ₂ = _
          change _ = C * (torsAbHol M 𝔫 c₀ t s).1 τ₁ at e1
          field_simp [hu1, hu2, hb1]
          linear_combination C * hab - (torsAbHol M 𝔫 c₀ t (s₀ t)).1 τ₂ * e1
        exact exists_gamma_smul_eq_of_ηU_and_torsCoord_prop P 𝔫 c₀ (M.X c₀)
          (ηU_eq_of_levelCoord_proportional (M.X c₀) hω_prop)
          (fun t ↦ by obtain ⟨c, hc, h⟩ := ht_prop t
                      exact ⟨c⁻¹, inv_ne_zero hc, fun s ↦ by rw [h s, inv_mul_cancel_left₀ hc]⟩))
      (fun δ hδ z hz x₀ hx₀ ⟨_, hlim⟩ ↦ by
        obtain ⟨ν, c, hc, hL⟩ := nn.slash_lin_tendsto (inv_mem hδ)
        have hlim' : Tendsto (fun n k ↦ (nn.fb k).1 (δ⁻¹ • z n) / nn.f₀.1 (δ⁻¹ • z n)) atTop
            (𝓝 fun k ↦ (∑ s, nn.Λ k.succ s * nn.L ν s) / (∑ s, nn.Λ 0 s * nn.L ν s)) := by
          refine tendsto_pi_nhds.mpr fun k ↦ ?_
          have hq : (fun n ↦ (nn.fb k).1 (δ⁻¹ • z n) / nn.f₀.1 (δ⁻¹ • z n)) =
              fun n ↦ slash (wS : ℤ) δ⁻¹ (nn.fb k).1 (z n) / slash (wS : ℤ) δ⁻¹ nn.f₀.1 (z n) :=
            funext fun n ↦ (mul_div_mul_left _ _ (automorphyFactor_ne_zero_of_gl (wS : ℤ) δ⁻¹ (z n))).symm
          rw [hq, ← mul_div_mul_left _ _ hc]
          exact ((hL k.succ).comp hz).div ((hL 0).comp hz) (mul_ne_zero hc (nn.hL_f0 ν))
        have hx_eq := tendsto_nhds_unique hlim hlim'
        exact (h_nz hx₀).2.1 (hx_eq ▸ nn.hcusp_zero ν))
  exact ⟨⟨nn, Γ₀, m, R.natDegree, hm, hR_pos, A, R, B_bad * B_orb, hΓ₁, hΓ₀G, hA_mem, hα_K1,
    hR_monic, rfl, hR_irred, hA_eq.symm ▸ hR_eval, mul_ne_zero hB_bad hB_orb,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _,
    hinv, hsheets⟩⟩

end Package

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
