module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitLevelGroup
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitBaseClosure
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspIdeals
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspKoecherLimit
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspLimits
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspNonvanishing
import Lib.HilbertModularForms.Silliman.Rationality.AugThetaModularity
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SubgroupKoecher
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.SheetLiftsLe
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Segre Base Forms and Finite Cusp Rays (`OrbitSegreForms`)

Constructs `segreThetaForm M 𝔫 c₀ s` (`s : OrbitBaseSegreCoord M 𝔫 c₀`), proves it has weight
`segreWeight M 𝔫 c₀` for `orbitΓ₁ M 𝔫 c₀`, has no common zero on `HilbertHalfSpace F`, and has
finitely many projective cusp-limit rays at all cusps `δ ∈ GL2Plus F` with `segreE0Coord` nonzero.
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
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

section SegreForms

/-- Canonical finite set of all elements in `OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫`. -/
def orbitSegreFinset (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Finset (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :=
  (Fintype.ofFinite _).elems

lemma mem_orbitSegreFinset (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    j ∈ orbitSegreFinset M 𝔫 c₀ :=
  (Fintype.ofFinite _).complete j

def segreWeight (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : ℕ :=
  (orbitSegreFinset M 𝔫 c₀).card * (2 * 2 ^ Module.finrank ℚ F)

lemma segreWeight_pos (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : 0 < segreWeight M 𝔫 c₀ :=
  Nat.mul_pos (Finset.card_pos.mpr ⟨(1, 1), mem_orbitSegreFinset M 𝔫 c₀ (1, 1)⟩)
    (Nat.mul_pos two_pos (pow_pos two_pos _))

def factorAugForm (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    (c : OrbitBaseFactorCoord M 𝔫 c₀) : HolomorphicHalfSpaceRing F :=
  if h : c.1 = j.2 then
    gl2SlashHol ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) (orbitElem M 𝔫 c₀ j.1 j.2)
      (orbitElem_mem_GL2Plus M 𝔫 c₀ j.1 j.2)
      (rmAugNullForm P (orbitClass 𝔫 c₀ j.2) (M.he _) odd_one (M.hr _) (h ▸ c.2))
  else 0

def segreThetaForm (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (s : OrbitBaseSegreCoord M 𝔫 c₀) : HolomorphicHalfSpaceRing F :=
  ∏ j ∈ orbitSegreFinset M 𝔫 c₀, factorAugForm M 𝔫 c₀ j (s j)

lemma slash_gl2SlashHol_mem (hF : 2 ≤ Module.finrank ℚ F) (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    (c : OrbitBaseFactorCoord M 𝔫 c₀) :
    factorAugForm M 𝔫 c₀ j c ∈
      classicalSubgroupSubmodule (orbitΓ₁ M 𝔫 c₀) (((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)) := by
  refine mem_classicalSubgroupSubmodule_iff.mpr
    (koecher_mem_classicalSubgroupForms_of_finiteIndex hF P c₀ (orbitΓ₁_le_gamma M 𝔫 c₀ |>.trans
      (gamma_le_gammaPrincipal_one P 𝔫 c₀)) (finiteIndex_orbitΓ₁_in_one M 𝔫 c₀)
      (factorAugForm M 𝔫 c₀ j c).2 fun γ hγ ↦ ?_)
  dsimp only [factorAugForm]
  split_ifs with h
  · let w0 : ℤ := ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)
    let g_j := orbitElem M 𝔫 c₀ j.1 j.2
    have hg_j := orbitElem_mem_GL2Plus M 𝔫 c₀ j.1 j.2
    have hγ' := orbitΓ₁_conj_mem_rmThetaCong M 𝔫 c₀ j hγ
    have hinv := slash_rmAugNullCoords (P.t (orbitClass 𝔫 c₀ j.2)) (M.he _) odd_one (M.hr _)
      (by have := M.hr3 (orbitClass 𝔫 c₀ j.2); omega) hγ' (h ▸ c.2)
    change slash w0 γ (slash w0 g_j (rmAugNullForm P (orbitClass 𝔫 c₀ j.2)
      (M.he _) odd_one (M.hr _) (h ▸ c.2)).1) = _
    rw [← slash_mul w0 hg_j (orbitΓ₁_le_gamma M 𝔫 c₀ hγ).1,
      show g_j * γ = (g_j * γ * g_j⁻¹) * g_j by group,
      slash_mul w0 ((GL2Plus F).mul_mem ((GL2Plus F).mul_mem hg_j (orbitΓ₁_le_gamma M 𝔫 c₀ hγ).1)
        (inv_mem hg_j)) hg_j]
    exact congrArg (slash w0 g_j) hinv
  · ext τ; simp [slash]

lemma segreThetaForm_apply (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (s : OrbitBaseSegreCoord M 𝔫 c₀) (τ : HilbertHalfSpace F) :
    (segreThetaForm M 𝔫 c₀ s).1 τ =
      ∏ j ∈ orbitSegreFinset M 𝔫 c₀, (factorAugForm M 𝔫 c₀ j (s j)).1 τ := by
  dsimp only [segreThetaForm]
  have hgen (T : Finset (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)) :
      (∏ j ∈ T, factorAugForm M 𝔫 c₀ j (s j)).1 τ = ∏ j ∈ T, (factorAugForm M 𝔫 c₀ j (s j)).1 τ := by
    induction T using Finset.induction_on with
    | empty => rfl
    | @insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact congrArg ((factorAugForm M 𝔫 c₀ a (s a)).1 τ * ·) ih
  exact hgen _

private lemma tendsto_finset_prod_nhds {ι : Type*} (T : Finset ι) {α : Type*} {l : Filter α}
    (f : ι → α → ℂ) (L : ι → ℂ) (hf : ∀ i ∈ T, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun x ↦ ∏ i ∈ T, f i x) l (𝓝 (∏ i ∈ T, L i)) := by
  induction T using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a T ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a T)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma slash_segreThetaForm_eq (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (δ : GL (Fin 2) F) (s : OrbitBaseSegreCoord M 𝔫 c₀) :
    slash ((segreWeight M 𝔫 c₀ : ℕ) : ℤ) δ (segreThetaForm M 𝔫 c₀ s).1 =
      fun τ ↦ ∏ j ∈ orbitSegreFinset M 𝔫 c₀,
        slash ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) δ (factorAugForm M 𝔫 c₀ j (s j)).1 τ := by
  ext τ
  have hfn : (segreThetaForm M 𝔫 c₀ s).1 =
      fun t ↦ ∏ j ∈ orbitSegreFinset M 𝔫 c₀, (factorAugForm M 𝔫 c₀ j (s j)).1 t :=
    funext (segreThetaForm_apply M 𝔫 c₀ s)
  have hsum : ((segreWeight M 𝔫 c₀ : ℕ) : ℤ) =
      (orbitSegreFinset M 𝔫 c₀).card • ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) := by
    rw [segreWeight, nsmul_eq_mul, Nat.cast_mul]
  rw [hfn, hsum]
  exact slash_finset_prod _ _ δ _ τ

theorem segreThetaForm_mem (hF : 2 ≤ Module.finrank ℚ F) (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (s : OrbitBaseSegreCoord M 𝔫 c₀) :
    segreThetaForm M 𝔫 c₀ s ∈
      classicalSubgroupSubmodule (orbitΓ₁ M 𝔫 c₀) ((segreWeight M 𝔫 c₀ : ℕ) : ℤ) := by
  have hsum : ∑ _j ∈ orbitSegreFinset M 𝔫 c₀, ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) =
      ((segreWeight M 𝔫 c₀ : ℕ) : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul, segreWeight]; push_cast; rfl
  rw [← hsum]; dsimp only [segreThetaForm]
  refine (orbitSegreFinset M 𝔫 c₀).induction_on
    (by simp [classicalSubgroupSubmodule_one_mem]) fun a T ha ih ↦ ?_
  rw [Finset.prod_insert ha, Finset.sum_insert ha]
  exact classicalSubgroupSubmodule_mul_mem (slash_gl2SlashHol_mem hF M 𝔫 c₀ a (s a)) ih

theorem segreThetaForm_nocommon (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (τ : HilbertHalfSpace F) :
    ∃ s : OrbitBaseSegreCoord M 𝔫 c₀, (segreThetaForm M 𝔫 c₀ s).1 τ ≠ 0 := by
  have h1 : ∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, ∃ c : OrbitBaseFactorType M 𝔫 c₀ j.2,
      (factorAugForm M 𝔫 c₀ j ⟨j.2, c⟩).1 τ ≠ 0 := fun j ↦ by
    obtain ⟨s0, hs0⟩ := exists_rmLevelThetaCoord_apply_ne_zero (P.t (orbitClass 𝔫 c₀ j.2))
      (M.he (orbitClass 𝔫 c₀ j.2)) odd_one (M.hr (orbitClass 𝔫 c₀ j.2))
      (orbitElem M 𝔫 c₀ j.1 j.2 • τ) (by have := M.hr3 (orbitClass 𝔫 c₀ j.2); omega) 0
    refine ⟨Sum.inl s0, ?_⟩
    dsimp only [factorAugForm]
    split_ifs with h_eq
    swap; · exact (h_eq rfl).elim
    change automorphyFactor ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) (orbitElem M 𝔫 c₀ j.1 j.2) τ *
        (rmAugNullCoords (P.t (orbitClass 𝔫 c₀ j.2)) (M.e _) 1 (M.r _)
          (orbitElem M 𝔫 c₀ j.1 j.2 • τ) (Sum.inl s0)) ≠ 0
    have hnorm_ne : (Algebra.norm ℚ ((orbitElem M 𝔫 c₀ j.1 j.2).det : F) : ℝ) ≠ 0 := by
      rw [Rat.cast_ne_zero]
      exact (Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr
        (Matrix.GeneralLinearGroup.det (orbitElem M 𝔫 c₀ j.1 j.2)).ne_zero
    have haf_ne : automorphyFactor ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) (orbitElem M 𝔫 c₀ j.1 j.2) τ ≠ 0 :=
      mul_ne_zero (by rw [detNormFactor, Complex.ofReal_ne_zero]; exact (Real.rpow_pos_of_pos (abs_pos.mpr hnorm_ne) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun w _ ↦ zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _))
    exact mul_ne_zero haf_ne (pow_ne_zero _ hs0)
  choose c hc using h1
  refine ⟨fun j ↦ ⟨j.2, c j⟩, ?_⟩
  rw [segreThetaForm_apply]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hc j

/-- Canonical cusp-nonvanishing coordinate `s_E0 j = ⟨j.2, Sum.inr ()⟩`. -/
def segreE0Coord (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : OrbitBaseSegreCoord M 𝔫 c₀ :=
  fun j ↦ ⟨j.2, Sum.inr ()⟩

/-- Finite projective cusp-limit rays for `segreThetaForm M 𝔫 c₀` with `s_E0` nonzero. -/
theorem segreThetaForm_finite_cusp_rays (hF : 2 ≤ Module.finrank ℚ F)
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    let wS : ℤ := ((segreWeight M 𝔫 c₀ : ℕ) : ℤ)
    ∃ (K : ℕ) (L : Fin K → OrbitBaseSegreCoord M 𝔫 c₀ → ℂ),
      (∀ ν, L ν (segreE0Coord M 𝔫 c₀) ≠ 0) ∧
      (∀ ν, ∃ δ ∈ GL2Plus F, ∀ s,
        Tendsto (slash wS δ (segreThetaForm M 𝔫 c₀ s).1) (atImInfty (F := F)) (𝓝 (L ν s))) ∧
      ∀ δ ∈ GL2Plus F, ∃ (ν : Fin K) (c : ℂ), c ≠ 0 ∧
        ∀ s, Tendsto (slash wS δ (segreThetaForm M 𝔫 c₀ s).1) (atImInfty (F := F)) (𝓝 (c * L ν s)) := by
  intro wS
  have _ : (atImInfty (F := F)).NeBot := neBot_atImInfty
  have _ : ((orbitΓ₁ M 𝔫 c₀).subgroupOf (GammaPrincipal P 1 c₀)).FiniteIndex :=
    finiteIndex_orbitΓ₁_in_one M 𝔫 c₀
  obtain ⟨S, hS_pos, hS_cov⟩ := exists_finite_cusp_double_coset_reps P 1 c₀ (orbitΓ₁ M 𝔫 c₀)
  have hlim_fac (δ : GL (Fin 2) F) (hδ : δ ∈ GL2Plus F) (s : OrbitBaseSegreCoord M 𝔫 c₀)
      (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
      ∃ L : ℂ, Tendsto (slash ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) δ
        (factorAugForm M 𝔫 c₀ j (s j)).1) (atImInfty (F := F)) (𝓝 L) := by
    dsimp only [factorAugForm]
    split_ifs with h
    · let g_j := orbitElem M 𝔫 c₀ j.1 j.2
      have hg_j := orbitElem_mem_GL2Plus M 𝔫 c₀ j.1 j.2
      have hM_j : 8 * (M.r (orbitClass 𝔫 c₀ j.2) * M.r (orbitClass 𝔫 c₀ j.2) * 1) *
          polDegree (P.t (orbitClass 𝔫 c₀ j.2)) (M.e (orbitClass 𝔫 c₀ j.2)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero
          (M.hr (orbitClass 𝔫 c₀ j.2)).pos.ne' (M.hr (orbitClass 𝔫 c₀ j.2)).pos.ne') one_ne_zero))
          (odd_polDegree_of_isOddPolChoice (M.he (orbitClass 𝔫 c₀ j.2))).pos.ne'
      obtain ⟨L, hL⟩ := exists_slash_tendsto_atImInfty_of_rmThetaCongSubgroup hF P
        (orbitClass 𝔫 c₀ j.2) hM_j
        (rmAugNullForm P (orbitClass 𝔫 c₀ j.2) (M.he (orbitClass 𝔫 c₀ j.2)) odd_one
          (M.hr (orbitClass 𝔫 c₀ j.2)) (h ▸ (s j).2)).2
        (fun γ hγ ↦ slash_rmAugNullCoords (P.t (orbitClass 𝔫 c₀ j.2)) (M.he (orbitClass 𝔫 c₀ j.2))
          odd_one (M.hr (orbitClass 𝔫 c₀ j.2))
          (by have := M.hr3 (orbitClass 𝔫 c₀ j.2); omega) hγ (h ▸ (s j).2))
        ((GL2Plus F).mul_mem hg_j hδ)
      refine ⟨L, ?_⟩
      change Tendsto (slash ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) δ
        (slash ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) g_j _)) atImInfty (𝓝 L)
      rwa [← slash_mul _ hg_j hδ _]
    · exact ⟨0, by change Tendsto (fun τ ↦ automorphyFactor _ δ τ * 0) _ _; simp⟩
  have hlim_all (δ : GL (Fin 2) F) (hδ : δ ∈ GL2Plus F) (s : OrbitBaseSegreCoord M 𝔫 c₀) :
      ∃ L : ℂ, Tendsto (slash wS δ (segreThetaForm M 𝔫 c₀ s).1) (atImInfty (F := F)) (𝓝 L) := by
    choose Lf hLf using hlim_fac δ hδ s
    refine ⟨∏ j ∈ orbitSegreFinset M 𝔫 c₀, Lf j, ?_⟩
    rw [show wS = ((segreWeight M 𝔫 c₀ : ℕ) : ℤ) from rfl, slash_segreThetaForm_eq]
    exact tendsto_finset_prod_nhds _ _ _ fun j _ ↦ hLf j
  choose Lfn hLfn using hlim_all
  let eS : Fin S.card ≃ {s // s ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨S.card, fun ν s ↦ Lfn (eS ν).1 (hS_pos _ (eS ν).2) s, fun ν ↦ ?_,
    fun ν ↦ ⟨(eS ν).1, hS_pos _ (eS ν).2, fun s ↦ hLfn _ _ s⟩, fun δ hδ ↦ ?_⟩
  · let δν := (eS ν).1; have hδν := hS_pos _ (eS ν).2
    have hfac (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
        ∃ L_j : ℂ, L_j ≠ 0 ∧ Tendsto (slash ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) δν
          (factorAugForm M 𝔫 c₀ j (segreE0Coord M 𝔫 c₀ j)).1) atImInfty (𝓝 L_j) := by
      let c_j := orbitClass 𝔫 c₀ j.2
      let g_j := orbitElem M 𝔫 c₀ j.1 j.2
      have hg_j := orbitElem_mem_GL2Plus M 𝔫 c₀ j.1 j.2
      obtain ⟨L_j, hLj_ne, hLj_t⟩ := exists_slash_rmAugE0_tendsto_ne_zero (P.t c_j) (M.he c_j)
        odd_one (M.hr c_j) ((GL2Plus F).mul_mem hg_j hδν)
      refine ⟨L_j, hLj_ne, ?_⟩
      have hfn : slash ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) δν
            (factorAugForm M 𝔫 c₀ j (segreE0Coord M 𝔫 c₀ j)).1 =
          slash ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) (g_j * δν) (rmAugE0 (P.t c_j) (M.e c_j) 1 (M.r c_j)) := by
        dsimp only [factorAugForm, segreE0Coord]
        split_ifs with h_eq
        · exact (slash_mul _ hg_j hδν _).symm
        · exact (h_eq rfl).elim
      rwa [hfn]
    choose L_j hL_ne hL_t using hfac
    have hprod_t : Tendsto (slash wS δν (segreThetaForm M 𝔫 c₀ (segreE0Coord M 𝔫 c₀)).1)
        atImInfty (𝓝 (∏ j ∈ orbitSegreFinset M 𝔫 c₀, L_j j)) := by
      rw [show wS = ((segreWeight M 𝔫 c₀ : ℕ) : ℤ) from rfl, slash_segreThetaForm_eq]
      exact tendsto_finset_prod_nhds _ _ _ fun j _ ↦ hL_t j
    dsimp only
    rw [tendsto_nhds_unique (hLfn δν hδν (segreE0Coord M 𝔫 c₀)) hprod_t]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hL_ne j
  · obtain ⟨γ, hγ, s, hsS, b, hb_pos, hb10, rfl⟩ := hS_cov δ hδ
    have hdet_eq : b 0 0 * b 1 1 = (b.det : F) := by
      have h := Matrix.det_fin_two (b : Matrix (Fin 2) (Fin 2) F)
      rw [hb10, mul_zero, sub_zero] at h; exact h.symm
    have hd_ne : b 1 1 ≠ 0 := fun h0 ↦ b.det.ne_zero (by rw [← hdet_eq, h0, mul_zero])
    let cb : ℂ := detNormFactor wS b * ∏ w : InfinitePlace F, (realEmb w (b 1 1) : ℂ) ^ (-wS)
    have hcb_ne : cb ≠ 0 := mul_ne_zero (by
      rw [detNormFactor, Complex.ofReal_ne_zero]
      exact (Real.rpow_pos_of_pos (abs_pos.mpr (Rat.cast_ne_zero.mpr
        ((Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr b.det.ne_zero))) _).ne')
      (Finset.prod_ne_zero_iff.mpr fun w _ ↦
        zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hd_ne)))
    have hsmul_inf : Tendsto (fun τ : HilbertHalfSpace F ↦ b • τ) atImInfty atImInfty := by
      rw [atImInfty, Filter.tendsto_comap_iff, Filter.tendsto_pi]; intro w
      have him : Tendsto (fun τ : HilbertHalfSpace F ↦ (τ w).im) atImInfty atTop :=
        (Filter.tendsto_pi.mp (Filter.tendsto_comap :
          Tendsto (fun τ : HilbertHalfSpace F ↦ fun v ↦ (τ v).im) atImInfty (Filter.pi fun _ ↦ atTop))) w
      have hdet : 0 < realEmb w (b.det : F) := realEmb_det_pos_of_mem_GL2Plus hb_pos w
      have hdw : realEmb w (b 1 1) ≠ 0 := mt (map_eq_zero (realEmb w)).mp hd_ne
      have had : realEmb w (b 0 0) / realEmb w (b 1 1) = realEmb w (b.det : F) / (realEmb w (b 1 1)) ^ 2 := by
        have hm : realEmb w (b 0 0) * realEmb w (b 1 1) = realEmb w (b.det : F) := by rw [← map_mul, hdet_eq]
        field_simp [hdw]; linarith
      have him_eq : (fun τ : HilbertHalfSpace F ↦ ((b • τ) w).im) =
          fun τ ↦ (realEmb w (b 0 0) / realEmb w (b 1 1)) * (τ w).im := by
        ext τ
        rw [show ((b • τ) w).im = (((b • τ) w : ℂ)).im from rfl, smul_apply,
          UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hb_pos w)]
        have hsp : UpperHalfPlane.num (toGLReal w b) (τ w) / UpperHalfPlane.denom (toGLReal w b) (τ w) =
            ((realEmb w (b 0 0) / realEmb w (b 1 1) : ℝ) : ℂ) * (τ w : ℂ) +
              ((realEmb w (b 0 1) / realEmb w (b 1 1) : ℝ) : ℂ) := by
          simp only [toGLReal, UpperHalfPlane.num, UpperHalfPlane.denom,
            Matrix.GeneralLinearGroup.map_apply, hb10, map_zero, Complex.ofReal_zero, zero_mul, zero_add]
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hdw]
        rw [hsp, Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, UpperHalfPlane.coe_im]
      exact him_eq ▸ him.const_mul_atTop (by rw [had]; positivity)
    refine ⟨eS.symm ⟨s, hsS⟩, cb, hcb_ne, fun t ↦ ?_⟩
    have hγ_sl : slash wS γ (segreThetaForm M 𝔫 c₀ t).1 = (segreThetaForm M 𝔫 c₀ t).1 :=
      (mem_classicalSubgroupForms_iff.mp (mem_classicalSubgroupSubmodule_iff.mp (segreThetaForm_mem hF M 𝔫 c₀ t))).1 γ hγ
    have hsl_eq : slash wS (γ * s * b) (segreThetaForm M 𝔫 c₀ t).1 =
        fun τ ↦ cb * slash wS s (segreThetaForm M 𝔫 c₀ t).1 (b • τ) := by
      rw [slash_mul wS (mul_mem (orbitΓ₁_le_gamma M 𝔫 c₀ hγ).1 (hS_pos s hsS)) hb_pos,
        slash_mul wS (orbitΓ₁_le_gamma M 𝔫 c₀ hγ).1 (hS_pos s hsS), hγ_sl]
      ext τ
      have hden (w : InfinitePlace F) :
          UpperHalfPlane.denom (toGLReal w b) (τ w) = (realEmb w (b 1 1) : ℂ) := by
        simp only [toGLReal, UpperHalfPlane.denom, Matrix.GeneralLinearGroup.map_apply, hb10,
          map_zero, Complex.ofReal_zero, zero_mul, zero_add]
      simp only [slash, automorphyFactor, hden, cb]
    rw [hsl_eq]
    dsimp only
    rw [show Lfn (eS (eS.symm ⟨s, hsS⟩)).1 (hS_pos _ (eS (eS.symm ⟨s, hsS⟩)).2) t =
      Lfn s (hS_pos s hsS) t by congr 1; exact congrArg Subtype.val (eS.apply_symm_apply ⟨s, hsS⟩)]
    exact ((hLfn s (hS_pos s hsS) t).comp hsmul_inf).const_mul cb

end SegreForms

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
