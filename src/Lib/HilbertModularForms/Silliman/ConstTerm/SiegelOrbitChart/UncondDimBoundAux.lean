module

public import Lib.HilbertModularForms.Geometry.Engine.GAGA.ThetaKoecherPkg
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitBaseClosure
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.SplitCuspShift
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.YOrbGamma
public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupAlgDep
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Silliman.Rationality.AugThetaModularity
import Lib.HilbertModularForms.Silliman.Rationality.RatioStabilizer
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj

/-!
# Auxiliary Lemmas for Unconditional Krull Dimension Bound (`UncondDimBoundAux`)

1. `hasSubpolyGrowth_of_principalLevel`: `HasSubpolyGrowth Γ` for any `Γ ≤ GL2Plus F` containing
   a principal congruence subgroup `principalLevel F (Fin 2) M_cong`.
2. `orbitFactorAugForm`, `orbitProdAugDenForm`, `orbitProdAugNumForm`: equal-weight modular forms
   in `classicalSubgroupSubmodule Γ w` from slashed `rmAugNullCoords`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing Limits MvPolynomial NumberField NumberField.InfinitePlace Over
  TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  New New.PointFn
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section SubpolyGrowth

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Any subgroup `Γ ≤ GL2Plus F` containing a principal congruence subgroup has subpolynomial
dimension growth (`HasSubpolyGrowth Γ`). -/
theorem hasSubpolyGrowth_of_principalLevel (P : PolarizationData F)
    {Γ : Subgroup (GL (Fin 2) F)} (_ : Γ ≤ GL2Plus F) (M_cong : (Ideal (𝓞 F))⁰)
    (hcong_le : ∀ γ : GL (Fin 2) F, γ ∈ GL2Plus F →
      diagEmb γ ∈ principalLevel F (Fin 2) M_cong.1 → γ ∈ Γ) :
    HasSubpolyGrowth Γ := by
  have hM0 : M_cong.1 ≠ ⊥ := by
    simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero M_cong.2
  obtain ⟨M₂, hM₂_ne, hconj⟩ :=
    exists_map_conj_principalLevel_le F (componentRep P 1)⁻¹ hM0
  let 𝔪₂ : (Ideal (𝓞 F))⁰ :=
    ⟨M₂, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hM₂_ne)⟩
  have hΓ₁_le : GammaPrincipal P 𝔪₂ 1 ≤ Γ := by
    intro γ hγ
    refine hcong_le γ hγ.1 ?_
    obtain ⟨u, hu, hu_eq⟩ := hγ.2
    rw [← hu_eq]
    exact hconj ⟨u, hu, by simp [MulAut.conj_apply]⟩
  exact hasSubpolyGrowth_of_commutator_le P 𝔪₂ 1 le_rfl
    (fun g hg h hh ↦ mul_mem (mul_mem (mul_mem hg hh) (inv_mem hg)) (inv_mem hh))
    hΓ₁_le

end SubpolyGrowth

section AugOrbitForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma rmAugNullCoords_holomorphic (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (q : OrbitQ 𝔫)
    (t : OrbitBaseFactorType M 𝔫 c₀ q) :
    IsHolomorphic (fun τ ↦ rmAugNullCoords (P.t (orbitClass 𝔫 c₀ q)) (M.e (orbitClass 𝔫 c₀ q))
      1 (M.r (orbitClass 𝔫 c₀ q)) τ t) := by
  intro z hz
  have han : AnalyticAt ℂ (fun w : InfinitePlace F → ℂ ↦
      rmAugNullCoords (P.t (orbitClass 𝔫 c₀ q)) (M.e (orbitClass 𝔫 c₀ q))
        1 (M.r (orbitClass 𝔫 c₀ q)) (fun v ↦ UpperHalfPlane.ofComplex (w v)) t) z := by
    rcases t with s | ⟨⟩
    · refine ((rmLevelThetaCoord_levelLift_scaled_analyticAt_tau (P.t (orbitClass 𝔫 c₀ q))
          (M.he (orbitClass 𝔫 c₀ q)) (n := 1) (r := M.r (orbitClass 𝔫 c₀ q)) one_ne_zero
          (M.r (orbitClass 𝔫 c₀ q) * M.r (orbitClass 𝔫 c₀ q) * 1) 0 s hz).pow
          (4 * 2 ^ Module.finrank ℚ F)).congr (Filter.Eventually.of_forall fun τ ↦ ?_)
      simp [rmAugNullCoords, rmLevelLift_zero]
      have hg : rmGaussFactor (M.e (orbitClass 𝔫 c₀ q))
          (M.r (orbitClass 𝔫 c₀ q) * M.r (orbitClass 𝔫 c₀ q))
          (fun w ↦ UpperHalfPlane.ofComplex (τ w)) 0 = 1 := by
        simp [rmGaussFactor]
      rw [hg, inv_one, one_mul]
    · exact analyticAt_rmAugE0 (P.t (orbitClass 𝔫 c₀ q)) (M.he _) odd_one (M.hr _) hz
  exact han.differentiableAt.differentiableWithinAt

/-- Factor-level weight-`2 * 2^g` holomorphic modular form attached to `(j, t)` at cusp `g_q`. -/
def orbitFactorAugForm (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg_q : g_q ∈ GL2Plus F)
    (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : OrbitBaseFactorType M 𝔫 c₀ j.2) :
    HolomorphicHalfSpaceRing F :=
  let c_j := orbitClass 𝔫 c₀ j.2
  let h_j := orbitElem M 𝔫 c₀ j.1 j.2 * g_q
  let w_aug : ℤ := ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)
  ⟨slash w_aug h_j (fun τ ↦ rmAugNullCoords (P.t c_j) (M.e c_j) 1 (M.r c_j) τ t),
    (rmAugNullCoords_holomorphic M 𝔫 c₀ j.2 t).slash w_aug
      (mul_mem (orbitElem_mem_GL2Plus M 𝔫 c₀ j.1 j.2) hg_q)⟩

lemma orbitFactorAugForm_apply (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg_q : g_q ∈ GL2Plus F)
    (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : OrbitBaseFactorType M 𝔫 c₀ j.2)
    (τ : HilbertHalfSpace F) :
    (orbitFactorAugForm M 𝔫 c₀ hg_q j t).1 τ =
      automorphyFactor ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)
        (orbitElem M 𝔫 c₀ j.1 j.2 * g_q) τ *
      rmAugNullCoords (P.t (orbitClass 𝔫 c₀ j.2)) (M.e (orbitClass 𝔫 c₀ j.2)) 1
        (M.r (orbitClass 𝔫 c₀ j.2)) ((orbitElem M 𝔫 c₀ j.1 j.2 * g_q) • τ) t := rfl

/-- `orbitFactorAugForm M 𝔫 c₀ hg_q j t` lies in `classicalSubgroupSubmodule Γ (2 * 2^g)` for any
`Γ ≤ g_q⁻¹ (yOrbThetaGamma M 𝔫 c₀) g_q` when `2 ≤ [F : ℚ]`. -/
theorem orbitFactorAugForm_mem (hg : 2 ≤ Module.finrank ℚ F)
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g_q : GL (Fin 2) F} (hg_q : g_q ∈ GL2Plus F) {Γ : Subgroup (GL (Fin 2) F)}
    (hΓ : Γ ≤ Subgroup.comap (MulAut.conj g_q).toMonoidHom (yOrbThetaGamma M 𝔫 c₀))
    (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : OrbitBaseFactorType M 𝔫 c₀ j.2) :
    orbitFactorAugForm M 𝔫 c₀ hg_q j t ∈
      classicalSubgroupSubmodule Γ ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) := by
  let c_j := orbitClass 𝔫 c₀ j.2
  let h_j := orbitElem M 𝔫 c₀ j.1 j.2 * g_q
  let w_aug : ℤ := ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)
  have hh_pos : h_j ∈ GL2Plus F := mul_mem (orbitElem_mem_GL2Plus M 𝔫 c₀ j.1 j.2) hg_q
  refine ⟨⟨?_, (orbitFactorAugForm M 𝔫 c₀ hg_q j t).2⟩, fun δ hδ ↦ ?_⟩
  · change (orbitFactorAugForm M 𝔫 c₀ hg_q j t).1 ∈
      ⨅ γ ∈ Γ, (slashLinear w_aug γ - LinearMap.id).ker
    rw [Submodule.mem_iInf]; intro γ; rw [Submodule.mem_iInf]; intro hγ
    rw [LinearMap.mem_ker]; ext z
    change slash w_aug γ (orbitFactorAugForm M 𝔫 c₀ hg_q j t).1 z -
        (orbitFactorAugForm M 𝔫 c₀ hg_q j t).1 z = 0
    dsimp only [orbitFactorAugForm]
    rw [slash_rmAugNullCoords_of_conj_yOrbThetaGamma M 𝔫 c₀ hg_q hΓ hγ j t, sub_self]
  · have hm : 8 * (M.r c_j * M.r c_j * 1) * polDegree (P.t c_j) (M.e c_j) ≠ 0 := by
      have := (M.hr c_j).pos.ne'
      have := (odd_polDegree_of_isOddPolChoice (M.he c_j)).pos.ne'
      positivity
    have hk := koecher_isBigO_slash_of_rmThetaCongSubgroup hg P c_j (k := w_aug) hm
      (rmAugNullCoords_holomorphic M 𝔫 c₀ j.2 t)
      (fun γ hγ ↦ slash_rmAugNullCoords (P.t c_j) (M.he c_j) odd_one (M.hr c_j)
        (by have := M.hr3 c_j; omega) hγ t)
      (h_j * δ) (mul_mem hh_pos hδ)
    change slash w_aug δ (slash w_aug h_j (fun τ ↦
      rmAugNullCoords (P.t c_j) (M.e c_j) 1 (M.r c_j) τ t)) =O[atImInfty] fun _ ↦ (1 : ℂ)
    rw [← slash_mul w_aug hh_pos hδ]
    exact hk

/-- Common weight `|OrbitG0 × OrbitQ| * (2 * 2^g)` for product-denominated orbit forms. -/
def orbitProdAugWeight (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : ℕ :=
  letI : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  Fintype.card (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) * (2 * 2 ^ Module.finrank ℚ F)

lemma orbitProdAugWeight_pos (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : 0 < orbitProdAugWeight M 𝔫 c₀ := by
  let : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  have : Nonempty (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := ⟨(1, 1)⟩
  exact Nat.mul_pos Fintype.card_pos (Nat.mul_pos two_pos (pow_pos two_pos _))

/-- Common denominator form `∏ k, f k (t₀ k)` in `classicalSubgroupSubmodule Γ (orbitProdAugWeight)`. -/
def orbitProdAugDenForm (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg_q : g_q ∈ GL2Plus F)
    (t₀ : ∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, OrbitBaseFactorType M 𝔫 c₀ j.2) :
    HolomorphicHalfSpaceRing F :=
  letI : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  ∏ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, orbitFactorAugForm M 𝔫 c₀ hg_q j (t₀ j)

/-- Equal-weight numerator form `f j t * ∏ k ≠ j, f k (t₀ k)`. -/
def orbitProdAugNumForm (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg_q : g_q ∈ GL2Plus F)
    (t₀ : ∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, OrbitBaseFactorType M 𝔫 c₀ j.2)
    (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : OrbitBaseFactorType M 𝔫 c₀ j.2) :
    HolomorphicHalfSpaceRing F :=
  letI : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  orbitFactorAugForm M 𝔫 c₀ hg_q j t *
    ∏ k ∈ Finset.univ.erase j, orbitFactorAugForm M 𝔫 c₀ hg_q k (t₀ k)

lemma orbitProdAugForm_mem (hg : 2 ≤ Module.finrank ℚ F)
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g_q : GL (Fin 2) F} (hg_q : g_q ∈ GL2Plus F) {Γ : Subgroup (GL (Fin 2) F)}
    (hΓ : Γ ≤ Subgroup.comap (MulAut.conj g_q).toMonoidHom (yOrbThetaGamma M 𝔫 c₀))
    (t₀ : ∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, OrbitBaseFactorType M 𝔫 c₀ j.2)
    (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : OrbitBaseFactorType M 𝔫 c₀ j.2) :
    orbitProdAugDenForm M 𝔫 c₀ hg_q t₀ ∈
        classicalSubgroupSubmodule Γ (orbitProdAugWeight M 𝔫 c₀ : ℤ) ∧
      orbitProdAugNumForm M 𝔫 c₀ hg_q t₀ j t ∈
        classicalSubgroupSubmodule Γ (orbitProdAugWeight M 𝔫 c₀ : ℤ) := by
  let : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  let w_aug : ℤ := ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)
  have hprod (s : Finset (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫))
      (g : ∀ k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, HolomorphicHalfSpaceRing F)
      (hg_mem : ∀ k ∈ s, g k ∈ classicalSubgroupSubmodule Γ w_aug) :
      ∏ k ∈ s, g k ∈ classicalSubgroupSubmodule Γ ((s.card : ℤ) * w_aug) := by
    induction s using Finset.induction with
    | empty => simpa using classicalSubgroupSubmodule_one_mem Γ
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have h1 := classicalSubgroupSubmodule_mul_mem (hg_mem a (Finset.mem_insert_self a s))
        (ih fun k hk ↦ hg_mem k (Finset.mem_insert_of_mem hk))
      have hw : w_aug + (s.card : ℤ) * w_aug = (((s.card + 1 : ℕ) : ℤ) * w_aug) := by
        push_cast; ring
      rwa [hw] at h1
  have hden := hprod Finset.univ (fun k ↦ orbitFactorAugForm M 𝔫 c₀ hg_q k (t₀ k))
    fun k _ ↦ orbitFactorAugForm_mem hg M 𝔫 c₀ hg_q hΓ k (t₀ k)
  have her := hprod (Finset.univ.erase j) (fun k ↦ orbitFactorAugForm M 𝔫 c₀ hg_q k (t₀ k))
    fun k _ ↦ orbitFactorAugForm_mem hg M 𝔫 c₀ hg_q hΓ k (t₀ k)
  have hnum := classicalSubgroupSubmodule_mul_mem
    (orbitFactorAugForm_mem hg M 𝔫 c₀ hg_q hΓ j t) her
  have hc_er : (Finset.univ.erase j).card + 1 = Fintype.card (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
    exact Nat.sub_add_cancel Fintype.card_pos
  have hw1 : (orbitProdAugWeight M 𝔫 c₀ : ℤ) =
      ((Fintype.card (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) : ℤ) * w_aug) := by
    dsimp only [orbitProdAugWeight, w_aug]; push_cast; ring
  have hw2 : w_aug + ((Finset.univ.erase j).card : ℤ) * w_aug =
      (orbitProdAugWeight M 𝔫 c₀ : ℤ) := by
    rw [hw1, ← hc_er]; push_cast; ring
  rw [Finset.card_univ, ← hw1] at hden
  rw [hw2] at hnum
  exact ⟨hden, hnum⟩

lemma orbitProdAugNumForm_div_denForm (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg_q : g_q ∈ GL2Plus F)
    (t₀ : ∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, OrbitBaseFactorType M 𝔫 c₀ j.2)
    (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : OrbitBaseFactorType M 𝔫 c₀ j.2)
    {τ : HilbertHalfSpace F}
    (hden : (orbitProdAugDenForm M 𝔫 c₀ hg_q t₀).1 τ ≠ 0) :
    (orbitProdAugNumForm M 𝔫 c₀ hg_q t₀ j t).1 τ / (orbitProdAugDenForm M 𝔫 c₀ hg_q t₀).1 τ =
      rmAugNullCoords (P.t (orbitClass 𝔫 c₀ j.2)) (M.e (orbitClass 𝔫 c₀ j.2)) 1
        (M.r (orbitClass 𝔫 c₀ j.2)) ((orbitElem M 𝔫 c₀ j.1 j.2 * g_q) • τ) t /
      rmAugNullCoords (P.t (orbitClass 𝔫 c₀ j.2)) (M.e (orbitClass 𝔫 c₀ j.2)) 1
        (M.r (orbitClass 𝔫 c₀ j.2)) ((orbitElem M 𝔫 c₀ j.1 j.2 * g_q) • τ) (t₀ j) := by
  let : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  let f := fun k ↦ (orbitFactorAugForm M 𝔫 c₀ hg_q k (t₀ k)).1 τ
  have hden_fac : (orbitProdAugDenForm M 𝔫 c₀ hg_q t₀).1 τ =
      f j * ∏ k ∈ Finset.univ.erase j, f k := by
    change ((holomorphicHalfSpaceSubalgebra F).val
      (∏ k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, orbitFactorAugForm M 𝔫 c₀ hg_q k (t₀ k))) τ = _
    rw [map_prod, Finset.prod_apply]
    exact (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)).symm
  have hnum_fac : (orbitProdAugNumForm M 𝔫 c₀ hg_q t₀ j t).1 τ =
      (orbitFactorAugForm M 𝔫 c₀ hg_q j t).1 τ * ∏ k ∈ Finset.univ.erase j, f k := by
    change ((holomorphicHalfSpaceSubalgebra F).val (orbitFactorAugForm M 𝔫 c₀ hg_q j t *
      ∏ k ∈ Finset.univ.erase j, orbitFactorAugForm M 𝔫 c₀ hg_q k (t₀ k))) τ = _
    rw [map_mul, map_prod]
    simp [f, Finset.prod_apply]
  have hf_er_ne : (∏ k ∈ Finset.univ.erase j, f k) ≠ 0 := by
    intro h0; apply hden; rw [hden_fac, h0, mul_zero]
  rw [hnum_fac, hden_fac, mul_div_mul_right _ _ hf_er_ne]
  dsimp only [f]
  rw [orbitFactorAugForm_apply, orbitFactorAugForm_apply]
  have haf_ne : automorphyFactor ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)
      (orbitElem M 𝔫 c₀ j.1 j.2 * g_q) τ ≠ 0 :=
    automorphyFactor_ne_zero_of_gl _ _ _
  exact mul_div_mul_left _ _ haf_ne

end AugOrbitForms

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
