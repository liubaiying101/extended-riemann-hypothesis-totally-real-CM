module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitLevelGroup
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.TorsionSepForms
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1FactorCharts
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SubgroupKoecher
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.LevelSepPoint
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.NullFiberCount
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.SheetLiftsLe
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Abelian Pair Forms and Torsion Ratio Forms (`OrbitAbPairForms`)

1. `orbitAbPairForm M c₀ q`: weight-`abPairWeight M c₀` `orbitΓ₁`-forms with no common zero and
   countable projective fibers (`countable_orbitAbPairForm_fiber`).
2. `torsRatioForm_mem_orbitΓ₁`: weight-`2 · 2^g` torsion ratio forms in `orbitΓ₁`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain
  NumberField NumberField.InfinitePlace Submodule
  TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular Topology UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

section AbPairAndTorsionForms

abbrev OrbitAbIdx (M : S7CommonGlobalModels P p m_aux hpm) (c₀ : NarrowClassGroup F) : Type :=
  (OrbitΩ M c₀ → OrbitT M c₀) × (OrbitΩ M c₀ → OrbitT M c₀)

def abPairWeight (M : S7CommonGlobalModels P p m_aux hpm) (c₀ : NarrowClassGroup F) : ℕ :=
  Nat.card (OrbitΩ M c₀) * (2 * 2 ^ Module.finrank ℚ F)

def orbitAbPairForm (M : S7CommonGlobalModels P p m_aux hpm) (c₀ : NarrowClassGroup F)
    (q : OrbitAbIdx M c₀) : HolomorphicHalfSpaceRing F :=
  ∏ ω : OrbitΩ M c₀,
    rmLevelRatioForm (P.t c₀) (M.he c₀) odd_one (M.r c₀) (M.i c₀) (q.1 ω, ω) (q.2 ω, ω)

lemma orbitAbPairForm_apply (M : S7CommonGlobalModels P p m_aux hpm) (c₀ : NarrowClassGroup F)
    (q : OrbitAbIdx M c₀) (τ : HilbertHalfSpace F) :
    (orbitAbPairForm M c₀ q).1 τ = ∏ ω : OrbitΩ M c₀,
      (rmLevelRatioForm (P.t c₀) (M.he c₀) odd_one (M.r c₀) (M.i c₀) (q.1 ω, ω) (q.2 ω, ω)).1 τ := by
  dsimp only [orbitAbPairForm]
  have hgen (T : Finset (OrbitΩ M c₀)) :
      (∏ ω ∈ T, rmLevelRatioForm (P.t c₀) (M.he c₀) odd_one (M.r c₀) (M.i c₀)
        (q.1 ω, ω) (q.2 ω, ω)).1 τ =
      ∏ ω ∈ T, (rmLevelRatioForm (P.t c₀) (M.he c₀) odd_one (M.r c₀) (M.i c₀)
        (q.1 ω, ω) (q.2 ω, ω)).1 τ := by
    induction T using Finset.induction_on with
    | empty => rfl
    | @insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact congrArg ((rmLevelRatioForm (P.t c₀) (M.he c₀) odd_one (M.r c₀) (M.i c₀)
        (q.1 a, a) (q.2 a, a)).1 τ * ·) ih
  exact hgen Finset.univ

theorem orbitAbPairForm_mem (hF : 2 ≤ Module.finrank ℚ F)
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (q : OrbitAbIdx M c₀) :
    orbitAbPairForm M c₀ q ∈
      classicalSubgroupSubmodule (orbitΓ₁ M 𝔫 c₀) ((abPairWeight M c₀ : ℕ) : ℤ) := by
  refine mem_classicalSubgroupSubmodule_iff.mpr <|
    koecher_mem_classicalSubgroupForms_of_finiteIndex hF P c₀ (orbitΓ₁_le_gamma M 𝔫 c₀ |>.trans
      (gamma_le_gammaPrincipal_one P 𝔫 c₀)) (finiteIndex_orbitΓ₁_in_one M 𝔫 c₀)
      (orbitAbPairForm M c₀ q).2 fun γ hγ ↦ ?_
  have hsum : ((abPairWeight M c₀ : ℕ) : ℤ) =
      (Finset.univ : Finset (OrbitΩ M c₀)).card • ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) := by
    simp [abPairWeight, Nat.card_eq_fintype_card]
  have hfn : (orbitAbPairForm M c₀ q).1 = fun t ↦ ∏ ω : OrbitΩ M c₀,
      (rmLevelRatioForm (P.t c₀) (M.he c₀) odd_one (M.r c₀) (M.i c₀) (q.1 ω, ω) (q.2 ω, ω)).1 t :=
    funext (orbitAbPairForm_apply M c₀ q)
  ext τ
  rw [hfn, hsum, slash_finset_prod]
  exact Finset.prod_congr rfl fun ω _ ↦ congrFun (slash_rmLevelRatioForm (M.he c₀) odd_one (M.hr c₀)
    (by have := M.hr3 c₀; omega) (M.i c₀) (orbitΓ₁_le_rmThetaCong_cut M 𝔫 c₀ hγ)
    (q.1 ω, ω) (q.2 ω, ω)) τ

theorem torsRatioForm_mem_orbitΓ₁ (hF : 2 ≤ Module.finrank ℚ F)
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (t : MuTorsIdx P 𝔫 c₀) (s₁ s₂ : OrbitT M c₀) :
    torsRatioForm P 𝔫 c₀ (M.he c₀) (M.r c₀) t s₁ s₂ ∈
      classicalSubgroupSubmodule (orbitΓ₁ M 𝔫 c₀) (((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)) :=
  mem_classicalSubgroupSubmodule_iff.mpr <|
    koecher_mem_classicalSubgroupForms_of_finiteIndex hF P c₀ (orbitΓ₁_le_gamma M 𝔫 c₀ |>.trans
      (gamma_le_gammaPrincipal_one P 𝔫 c₀)) (finiteIndex_orbitΓ₁_in_one M 𝔫 c₀)
      (torsRatioForm P 𝔫 c₀ (M.he c₀) (M.r c₀) t s₁ s₂).2 fun γ hγ ↦
        slash_torsRatioForm (M.he c₀) (M.hr c₀) (by have := M.hr3 c₀; omega)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
          (show torsNorm 𝔫 ∣ orbitLevelNumber M 𝔫 c₀ from
            dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
          (orbitLevelNumber_ne_zero M 𝔫 c₀) hγ.1 t s₁ s₂

theorem orbitAbPairForm_nocommon (M : S7CommonGlobalModels P p m_aux hpm) (c₀ : NarrowClassGroup F)
    (τ : HilbertHalfSpace F) : ∃ q : OrbitAbIdx M c₀, (orbitAbPairForm M c₀ q).1 τ ≠ 0 := by
  have hω : ∀ ω : OrbitΩ M c₀, ∃ s : OrbitT M c₀,
      rmLevelAbFun (P.t c₀) (M.e c₀) 1 (M.r c₀) (M.i c₀) (s, ω) τ ≠ 0 := fun ω ↦ by
    obtain ⟨s, hs⟩ := exists_rmLevelThetaCoord_apply_ne_zero (P.t c₀) (M.he c₀) odd_one
      (M.hr c₀) τ (by have := M.hr3 c₀; omega)
      (rmLevelLift (P.t c₀) (M.e c₀) (M.r c₀ ^ M.i c₀ * (M.r c₀ * M.r c₀ * 1)) τ ω)
    obtain ⟨C, -, hC⟩ := exists_rmLevelAbFun_const (P.t c₀) (M.he c₀) one_ne_zero (M.hr c₀).pos.ne'
      (M.i c₀) ω s
    refine ⟨s, fun h0 ↦ hs ?_⟩
    have hmul0 : rmLevelUnitFactor (P.t c₀) (M.e c₀) 1 (M.r c₀) (M.i c₀) ω τ *
        rmLevelThetaCoord (P.t c₀) (M.e c₀) 1 (M.r c₀) τ s
          (rmLevelLift (P.t c₀) (M.e c₀) (M.r c₀ ^ M.i c₀ * (M.r c₀ * M.r c₀ * 1)) τ ω) = 0 := by
      rw [hC τ, h0, mul_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left (rmLevelUnitFactor_ne_zero _ _ _ _ _ _ _)
  choose g hg using hω
  refine ⟨(g, g), ?_⟩
  rw [orbitAbPairForm_apply]
  exact Finset.prod_ne_zero_iff.mpr fun ω _ ↦ mul_ne_zero (hg ω) (pow_ne_zero _ (hg ω))

theorem countable_orbitAbPairForm_fiber (M : S7CommonGlobalModels P p m_aux hpm)
    (c₀ : NarrowClassGroup F) (τ₀ : HilbertHalfSpace F) :
    {τ : HilbertHalfSpace F | ∀ p q : OrbitAbIdx M c₀,
      (orbitAbPairForm M c₀ p).1 τ * (orbitAbPairForm M c₀ q).1 τ₀ =
        (orbitAbPairForm M c₀ q).1 τ * (orbitAbPairForm M c₀ p).1 τ₀}.Countable := by
  obtain ⟨⟨h₀, _⟩, hh₀⟩ := orbitAbPairForm_nocommon M c₀ τ₀
  have hh₀_ne : (orbitAbPairForm M c₀ (h₀, h₀)).1 τ₀ ≠ 0 := by
    have h1 : ∀ ω, rmLevelAbFun (P.t c₀) (M.e c₀) 1 (M.r c₀) (M.i c₀) (h₀ ω, ω) τ₀ ≠ 0 := fun ω h0 ↦ by
      rw [orbitAbPairForm_apply] at hh₀
      exact hh₀ (Finset.prod_eq_zero (Finset.mem_univ ω) (by simp [rmLevelRatioForm, h0]))
    rw [orbitAbPairForm_apply]
    exact Finset.prod_ne_zero_iff.mpr fun ω _ ↦ mul_ne_zero (h1 ω) (pow_ne_zero _ (h1 ω))
  refine (countable_gl_orbit τ₀).mono fun τ hτ ↦ ?_
  have hτ_h₀ : (orbitAbPairForm M c₀ (h₀, h₀)).1 τ ≠ 0 := fun h0 ↦ by
    obtain ⟨p₁, hp₁⟩ := orbitAbPairForm_nocommon M c₀ τ
    have h1 := hτ (h₀, h₀) p₁; rw [h0, zero_mul] at h1
    exact mul_ne_zero hp₁ hh₀_ne h1.symm
  have hτ_ω (ω : OrbitΩ M c₀) :
      rmLevelAbFun (P.t c₀) (M.e c₀) 1 (M.r c₀) (M.i c₀) (h₀ ω, ω) τ ≠ 0 := fun h0 ↦ by
    rw [orbitAbPairForm_apply] at hτ_h₀
    exact hτ_h₀ (Finset.prod_eq_zero (Finset.mem_univ ω) (by simp [rmLevelRatioForm, h0]))
  have hτ₀_ω (ω : OrbitΩ M c₀) :
      rmLevelAbFun (P.t c₀) (M.e c₀) 1 (M.r c₀) (M.i c₀) (h₀ ω, ω) τ₀ ≠ 0 := fun h0 ↦ by
    rw [orbitAbPairForm_apply] at hh₀_ne
    exact hh₀_ne (Finset.prod_eq_zero (Finset.mem_univ ω) (by simp [rmLevelRatioForm, h0]))
  have hω_prop (ω : OrbitΩ M c₀) : ∃ c : ℂ, c ≠ 0 ∧ ∀ s : OrbitT M c₀,
      rmLevelThetaCoord (P.t c₀) (M.e c₀) 1 (M.r c₀) τ s
        (rmLevelLift (P.t c₀) (M.e c₀) (M.r c₀ ^ M.i c₀ * (M.r c₀ * M.r c₀ * 1)) τ ω) =
        c * rmLevelThetaCoord (P.t c₀) (M.e c₀) 1 (M.r c₀) τ₀ s
          (rmLevelLift (P.t c₀) (M.e c₀) (M.r c₀ ^ M.i c₀ * (M.r c₀ * M.r c₀ * 1)) τ₀ ω) := by
    let ab (s : OrbitT M c₀) (t : HilbertHalfSpace F) :=
      rmLevelAbFun (P.t c₀) (M.e c₀) 1 (M.r c₀) (M.i c₀) (s, ω) t
    have hu1 := rmLevelUnitFactor_ne_zero (P.t c₀) (M.e c₀) 1 (M.r c₀) (M.i c₀) ω τ
    have hu0 := rmLevelUnitFactor_ne_zero (P.t c₀) (M.e c₀) 1 (M.r c₀) (M.i c₀) ω τ₀
    refine ⟨ab (h₀ ω) τ / ab (h₀ ω) τ₀ *
        rmLevelUnitFactor (P.t c₀) (M.e c₀) 1 (M.r c₀) (M.i c₀) ω τ₀ /
        rmLevelUnitFactor (P.t c₀) (M.e c₀) 1 (M.r c₀) (M.i c₀) ω τ,
      div_ne_zero (mul_ne_zero (div_ne_zero (hτ_ω ω) (hτ₀_ω ω)) hu0) hu1, fun s ↦ ?_⟩
    have hrel := hτ (Function.update h₀ ω s, h₀) (h₀, h₀)
    have hfactor (t : HilbertHalfSpace F) :
        (orbitAbPairForm M c₀ (Function.update h₀ ω s, h₀)).1 t * ab (h₀ ω) t =
        (orbitAbPairForm M c₀ (h₀, h₀)).1 t * ab s t := by
      rw [orbitAbPairForm_apply, orbitAbPairForm_apply,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ω),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ω)]
      have heq_rest : ∏ ω' ∈ Finset.univ.erase ω, (rmLevelRatioForm (P.t c₀) (M.he c₀) odd_one
            (M.r c₀) (M.i c₀) (Function.update h₀ ω s ω', ω') (h₀ ω', ω')).1 t =
          ∏ ω' ∈ Finset.univ.erase ω, (rmLevelRatioForm (P.t c₀) (M.he c₀) odd_one
            (M.r c₀) (M.i c₀) (h₀ ω', ω') (h₀ ω', ω')).1 t :=
        Finset.prod_congr rfl fun ω' hω' ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hω')]
      rw [heq_rest]; simp only [Function.update_self, rmLevelRatioForm, ab]; ring
    have hab_eq : ab s τ * ab (h₀ ω) τ₀ = ab (h₀ ω) τ * ab s τ₀ := by
      have h2 := hfactor τ; have h3 := hfactor τ₀
      have hmul_ne : (orbitAbPairForm M c₀ (h₀, h₀)).1 τ * (orbitAbPairForm M c₀ (h₀, h₀)).1 τ₀ ≠ 0 :=
        mul_ne_zero hτ_h₀ hh₀_ne
      refine mul_left_cancel₀ hmul_ne ?_
      calc ((orbitAbPairForm M c₀ (h₀, h₀)).1 τ * (orbitAbPairForm M c₀ (h₀, h₀)).1 τ₀) *
            (ab s τ * ab (h₀ ω) τ₀)
          = ((orbitAbPairForm M c₀ (h₀, h₀)).1 τ * ab s τ) *
              ((orbitAbPairForm M c₀ (h₀, h₀)).1 τ₀ * ab (h₀ ω) τ₀) := by ring
        _ = ((orbitAbPairForm M c₀ (Function.update h₀ ω s, h₀)).1 τ * ab (h₀ ω) τ) *
              ((orbitAbPairForm M c₀ (h₀, h₀)).1 τ₀ * ab (h₀ ω) τ₀) := by rw [← h2]
        _ = ((orbitAbPairForm M c₀ (h₀, h₀)).1 τ * ab (h₀ ω) τ) *
              ((orbitAbPairForm M c₀ (Function.update h₀ ω s, h₀)).1 τ₀ * ab (h₀ ω) τ₀) := by
            linear_combination (ab (h₀ ω) τ * ab (h₀ ω) τ₀) * hrel
        _ = ((orbitAbPairForm M c₀ (h₀, h₀)).1 τ * ab (h₀ ω) τ) *
              ((orbitAbPairForm M c₀ (h₀, h₀)).1 τ₀ * ab s τ₀) := by rw [h3]
        _ = _ := by ring
    obtain ⟨C, -, hC⟩ := exists_rmLevelAbFun_const (P.t c₀) (M.he c₀) one_ne_zero (M.hr c₀).pos.ne'
      (M.i c₀) ω s
    have e1 := hC τ; have e0 := hC τ₀
    refine mul_left_cancel₀ hu1 ?_
    rw [e1]; dsimp only [ab] at hab_eq ⊢
    have e1' : C * rmLevelAbFun (P.t c₀) (M.e c₀) 1 (M.r c₀) (M.i c₀) (s, ω) τ *
          rmLevelAbFun (P.t c₀) (M.e c₀) 1 (M.r c₀) (M.i c₀) (h₀ ω, ω) τ₀ =
        C * rmLevelAbFun (P.t c₀) (M.e c₀) 1 (M.r c₀) (M.i c₀) (h₀ ω, ω) τ *
          rmLevelAbFun (P.t c₀) (M.e c₀) 1 (M.r c₀) (M.i c₀) (s, ω) τ₀ := by
      linear_combination C * hab_eq
    have hbt : rmLevelAbFun (P.t c₀) (M.e c₀) 1 (M.r c₀) (M.i c₀) (h₀ ω, ω) τ₀ ≠ 0 := hτ₀_ω ω
    field_simp [hu1, hu0, hbt]
    linear_combination e1' - rmLevelAbFun (P.t c₀) (M.e c₀) 1 (M.r c₀) (M.i c₀) (h₀ ω, ω) τ * e0
  obtain ⟨γ, -, hγ⟩ := exists_gammaPrincipal_one_smul_eq_of_levelCoord_proportional P c₀ (M.X c₀)
    hω_prop
  exact ⟨γ, hγ⟩

end AbPairAndTorsionForms

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
