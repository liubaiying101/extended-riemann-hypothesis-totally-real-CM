module

public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaDimension
import Lib.Shimura.ComplexTheta.DimensionFormula
import Mathlib.Tactic.Lemma

/-!
# Change of Level on RM Level-Torsion Indices and Level Scaling of the RM Theta Data

For `N ∣ M` the inclusion `(N e)⁻¹ P / 𝓞_F ↪ (M e)⁻¹ P / 𝓞_F` (and likewise on the second factor)
gives an injective additive map `rmLevelIndexMap : RMLevelIndex P e N → RMLevelIndex P e M`
compatible with `rmLevelLift` modulo `rmLattice P τ`. Also records that `rmLevelLift` represents
the whole dual lattice modulo the period lattice, and that `rmAutomorphyForm`, `rmMultiplier`
scale linearly in the level (so `r ^ j • B_N = B_{r ^ j N}`), with the resulting theta ranks.
-/

@[expose] public section

noncomputable section

open Complex NumberField Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Change-of-level map `RMLevelIndex P e N → RMLevelIndex P e M` induced by the inclusions of the
dual coordinate ideals (junk value `0` on components whose lift is not in the level-`M` ideal;
this never happens when `N ∣ M`, `M ≠ 0`). -/
def rmLevelIndexMap (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N M : ℕ)
    (s : RMLevelIndex P e N) : RMLevelIndex P e M :=
  open Classical in
  (if h : rmThetaLift P e N s.1 ∈ rmDualIdeal0 P e M then Submodule.Quotient.mk ⟨_, h⟩ else 0,
   if h : rmDualLift1 P e N s.2 ∈ rmDualIdeal1 e M then Submodule.Quotient.mk ⟨_, h⟩ else 0)

/-- Dimension `(r ^ j · r² n)^g · deg` of the theta space of `r ^ j • rmAutomorphyForm e (r² n) τ`
(the rank function of the flat closure of the level-`r² n` RM theta coordinates). -/
def rmThetaRank (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r j : ℕ) : ℕ :=
  (r ^ j * (r * r * n)) ^ Module.finrank ℚ F * polDegree P e

omit [NumberField.IsTotallyReal F] in
private theorem inv_spanSingleton_mul_le_of_dvd {e : F} {N M : ℕ} (hNM : N ∣ M) (hM : M ≠ 0)
    (I : FractionalIdeal (𝓞 F)⁰ F) :
    (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((N : F) * e))⁻¹ * I ≤
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((M : F) * e))⁻¹ * I := by
  rcases eq_or_ne e 0 with rfl | he0
  · simp
  · have hN : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hNM
    obtain ⟨k, hk⟩ := hNM
    have hk0 : k ≠ 0 := right_ne_zero_of_mul (hk ▸ hM)
    intro y hy
    rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hy ⊢
    obtain ⟨u, hu, rfl⟩ := hy
    refine ⟨(k : 𝓞 F) • u, (I : Submodule (𝓞 F) F).smul_mem (k : 𝓞 F) hu, ?_⟩
    rw [hk, Nat.cast_mul, Algebra.smul_def, map_natCast]
    field_simp [hN, he0, hk0]

private lemma rmLevelLift_sub_periodMap_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (τ : HilbertHalfSpace F) (s : RMLevelIndex P e n) :
    rmLevelLift P e n τ s - rmPeriodMap τ ![rmThetaLift P e n s.1, rmDualLift1 P e n s.2] ∈
      rmLattice P τ := by
  classical
  have h0 : (if s.1 = 0 then 0 else rmThetaLift P e n s.1) - rmThetaLift P e n s.1 ∈
      rmLatIdeal0 (F := F) := by
    split_ifs with h
    · rw [zero_sub, neg_mem_iff]; exact h ▸ rmThetaLift_zero_mem_lat P e n
    · simp
  have h1 : (if s.2 = 0 then 0 else rmDualLift1 P e n s.2) - rmDualLift1 P e n s.2 ∈
      rmLatIdeal1 P := by
    split_ifs with h
    · rw [zero_sub, neg_mem_iff]
      exact (Submodule.Quotient.mk_eq_zero ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e n))).mp
        (show Submodule.Quotient.mk (Quotient.out s.2) = 0 from (Quotient.out_eq s.2).trans h)
    · simp
  rw [rmLevelLift, ← map_sub]
  exact ⟨_, TauCeti.HilbertModular.mem_polarizationLattice.mpr
    ⟨h0, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P ▸ h1⟩, rfl⟩

private lemma rmPeriodMap_sub_rmLevelLift_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (τ : HilbertHalfSpace F) {x : Fin 2 → F} (hx0 : x 0 ∈ rmDualIdeal0 P e n)
    (hx1 : x 1 ∈ rmDualIdeal1 e n) :
    rmPeriodMap τ x -
        rmLevelLift P e n τ (Submodule.Quotient.mk ⟨x 0, hx0⟩, Submodule.Quotient.mk ⟨x 1, hx1⟩) ∈
      rmLattice P τ := by
  let s : RMLevelIndex P e n :=
    (Submodule.Quotient.mk ⟨x 0, hx0⟩, Submodule.Quotient.mk ⟨x 1, hx1⟩)
  have h0 : x 0 - rmThetaLift P e n s.1 ∈ rmLatIdeal0 (F := F) :=
    (Submodule.Quotient.eq (rmLatIdeal0.submoduleOf (rmDualIdeal0 P e n))).mp
      (Quotient.out_eq s.1).symm
  have h1 : x 1 - rmDualLift1 P e n s.2 ∈ rmLatIdeal1 P :=
    (Submodule.Quotient.eq ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e n))).mp
      (Quotient.out_eq s.2).symm
  have hpm : rmPeriodMap τ x -
      rmPeriodMap τ ![rmThetaLift P e n s.1, rmDualLift1 P e n s.2] ∈ rmLattice P τ := by
    rw [← map_sub]
    exact ⟨_, TauCeti.HilbertModular.mem_polarizationLattice.mpr
      ⟨h0, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P ▸ h1⟩, rfl⟩
  simpa using sub_mem hpm (rmLevelLift_sub_periodMap_mem P e n τ s)

theorem rmDualIdeal_le_of_dvd (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) {N M : ℕ}
    (hNM : N ∣ M) (hM : M ≠ 0) :
    rmDualIdeal0 P e N ≤ rmDualIdeal0 P e M ∧ rmDualIdeal1 e N ≤ rmDualIdeal1 e M := by
  have _ := ‹NumberField.IsTotallyReal F›
  exact ⟨fun _ hx ↦ inv_spanSingleton_mul_le_of_dvd hNM hM (P : FractionalIdeal (𝓞 F)⁰ F) hx,
    fun _ hx ↦ inv_spanSingleton_mul_le_of_dvd hNM hM (FractionalIdeal.dual ℤ ℚ 1) hx⟩

theorem exists_addMonoidHom_rmLevelIndexMap (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) {N M : ℕ}
    (hNM : N ∣ M) (hM : M ≠ 0) :
    ∃ ι : RMLevelIndex P e N →+ RMLevelIndex P e M,
      (ι : RMLevelIndex P e N → RMLevelIndex P e M) = rmLevelIndexMap P e N M ∧
        Function.Injective ι := by
  classical
  have _ := ‹NumberField.IsTotallyReal F›
  obtain ⟨h0, h1⟩ := rmDualIdeal_le_of_dvd P e hNM hM
  let ι0 : RMThetaIndex P e N →ₗ[ℤ] RMThetaIndex P e M :=
    Submodule.mapQ ((rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P e N))
      ((rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P e M))
      (Submodule.inclusion h0) (fun _ hx ↦ hx)
  let ι1 : RMDualIndex1 P e N →ₗ[ℤ] RMDualIndex1 P e M :=
    Submodule.mapQ ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e N))
      ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e M))
      (Submodule.inclusion h1) (fun _ hx ↦ hx)
  have h_eq (s : RMLevelIndex P e N) : rmLevelIndexMap P e N M s = (ι0 s.1, ι1 s.2) := by
    have hs1 : s.1 = Submodule.Quotient.mk (Quotient.out s.1) := (Quotient.out_eq s.1).symm
    have hs2 : s.2 = Submodule.Quotient.mk (Quotient.out s.2) := (Quotient.out_eq s.2).symm
    dsimp only [rmLevelIndexMap]
    split_ifs with h0s h1s
    · ext
      · conv_rhs => rw [hs1]
        rfl
      · conv_rhs => rw [hs2]
        rfl
    · exact absurd (h1 (Quotient.out s.2 : rmDualIdeal1 e N).2) h1s
    · exact absurd (h0 (rmThetaLift_mem P e N s.1)) h0s
    · exact absurd (h0 (rmThetaLift_mem P e N s.1)) h0s
  refine ⟨{ toFun := rmLevelIndexMap P e N M
            map_zero' := by simp [h_eq]
            map_add' := fun s t ↦ by simp [h_eq] }, rfl, ?_⟩
  intro s t hst
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, h_eq, Prod.mk.injEq] at hst
  have hinj0 : Function.Injective ι0 := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    change (Submodule.Quotient.mk ⟨x.1, h0 x.2⟩ : RMThetaIndex P e M) = 0 at ha
    rw [Submodule.Quotient.mk_eq_zero] at ha ⊢
    exact ha
  have hinj1 : Function.Injective ι1 := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    change (Submodule.Quotient.mk ⟨y.1, h1 y.2⟩ : RMDualIndex1 P e M) = 0 at hb
    rw [Submodule.Quotient.mk_eq_zero] at hb ⊢
    exact hb
  exact Prod.ext (hinj0 hst.1) (hinj1 hst.2)

theorem rmLevelLift_rmLevelIndexMap_sub_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) {N M : ℕ}
    (hNM : N ∣ M) (hM : M ≠ 0) (τ : HilbertHalfSpace F) (s : RMLevelIndex P e N) :
    rmLevelLift P e M τ (rmLevelIndexMap P e N M s) - rmLevelLift P e N τ s ∈ rmLattice P τ := by
  classical
  obtain ⟨h0, h1⟩ := rmDualIdeal_le_of_dvd P e hNM hM
  have hx0 : rmThetaLift P e N s.1 ∈ rmDualIdeal0 P e M := h0 (rmThetaLift_mem P e N s.1)
  have hx1 : rmDualLift1 P e N s.2 ∈ rmDualIdeal1 e M :=
    h1 (Quotient.out s.2 : rmDualIdeal1 e N).2
  have hmap : rmLevelIndexMap P e N M s =
      (Submodule.Quotient.mk ⟨rmThetaLift P e N s.1, hx0⟩,
       Submodule.Quotient.mk ⟨rmDualLift1 P e N s.2, hx1⟩) := by
    dsimp only [rmLevelIndexMap]
    split_ifs
    rfl
  have hp1 := rmPeriodMap_sub_rmLevelLift_mem P e M τ
    (x := ![rmThetaLift P e N s.1, rmDualLift1 P e N s.2]) hx0 hx1
  have hp2 := rmLevelLift_sub_periodMap_mem P e N τ s
  have hdiff : rmLevelLift P e M τ (rmLevelIndexMap P e N M s) - rmLevelLift P e N τ s =
      -(rmPeriodMap τ ![rmThetaLift P e N s.1, rmDualLift1 P e N s.2] -
          rmLevelLift P e M τ (rmLevelIndexMap P e N M s) +
        (rmLevelLift P e N τ s -
          rmPeriodMap τ ![rmThetaLift P e N s.1, rmDualLift1 P e N s.2])) := by
    abel
  rw [hdiff]
  exact neg_mem (add_mem (hmap ▸ hp1) hp2)

theorem rmLevelLift_add_sub_mem' (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ)
    (τ : HilbertHalfSpace F) (s t : RMLevelIndex P e N) :
    rmLevelLift P e N τ s + rmLevelLift P e N τ t - rmLevelLift P e N τ (s + t) ∈
      rmLattice P τ := by
  let xs : Fin 2 → F := ![rmThetaLift P e N s.1, rmDualLift1 P e N s.2]
  let xt : Fin 2 → F := ![rmThetaLift P e N t.1, rmDualLift1 P e N t.2]
  have hx0 : (xs + xt) 0 ∈ rmDualIdeal0 P e N :=
    add_mem (rmThetaLift_mem P e N s.1) (rmThetaLift_mem P e N t.1)
  have hx1 : (xs + xt) 1 ∈ rmDualIdeal1 e N :=
    add_mem (Quotient.out s.2 : rmDualIdeal1 e N).2 (Quotient.out t.2 : rmDualIdeal1 e N).2
  have hmk : (Submodule.Quotient.mk ⟨(xs + xt) 0, hx0⟩,
      Submodule.Quotient.mk ⟨(xs + xt) 1, hx1⟩) = s + t := by
    ext
    · change Submodule.Quotient.mk (Quotient.out s.1 + Quotient.out t.1) = s.1 + t.1
      rw [Submodule.Quotient.mk_add]
      exact congrArg₂ (· + ·) (Quotient.out_eq s.1) (Quotient.out_eq t.1)
    · change Submodule.Quotient.mk (Quotient.out s.2 + Quotient.out t.2) = s.2 + t.2
      rw [Submodule.Quotient.mk_add]
      exact congrArg₂ (· + ·) (Quotient.out_eq s.2) (Quotient.out_eq t.2)
  have hp := hmk ▸ rmPeriodMap_sub_rmLevelLift_mem P e N τ hx0 hx1
  rw [map_add] at hp
  have h_eq : rmLevelLift P e N τ s + rmLevelLift P e N τ t - rmLevelLift P e N τ (s + t) =
      (rmLevelLift P e N τ s - rmPeriodMap τ xs) +
        (rmLevelLift P e N τ t - rmPeriodMap τ xt) +
        (rmPeriodMap τ xs + rmPeriodMap τ xt - rmLevelLift P e N τ (s + t)) := by
    abel
  rw [h_eq]
  exact add_mem (add_mem (rmLevelLift_sub_periodMap_mem P e N τ s)
    (rmLevelLift_sub_periodMap_mem P e N τ t)) hp

theorem rmLevelLift_neg_add_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ)
    (τ : HilbertHalfSpace F) (s : RMLevelIndex P e N) :
    rmLevelLift P e N τ (-s) + rmLevelLift P e N τ s ∈ rmLattice P τ := by
  simpa [rmLevelLift_zero, sub_eq_add_neg] using rmLevelLift_add_sub_mem' P e N τ (-s) s

theorem rmLevelLift_sub_mem_iff (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ)
    (τ : HilbertHalfSpace F) (s t : RMLevelIndex P e N) :
    rmLevelLift P e N τ s - rmLevelLift P e N τ t ∈ rmLattice P τ ↔ s = t := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ by rw [sub_self]; exact zero_mem _⟩
  let xs : Fin 2 → F := ![rmThetaLift P e N s.1, rmDualLift1 P e N s.2]
  let xt : Fin 2 → F := ![rmThetaLift P e N t.1, rmDualLift1 P e N t.2]
  have hpm : rmPeriodMap τ (xs - xt) ∈ rmLattice P τ := by
    rw [map_sub]
    have h1 := sub_mem h (rmLevelLift_sub_periodMap_mem P e N τ s)
    have h2 := add_mem h1 (rmLevelLift_sub_periodMap_mem P e N τ t)
    rwa [show rmLevelLift P e N τ s - rmLevelLift P e N τ t -
        (rmLevelLift P e N τ s - rmPeriodMap τ xs) +
        (rmLevelLift P e N τ t - rmPeriodMap τ xt) =
        rmPeriodMap τ xs - rmPeriodMap τ xt by abel] at h2
  rcases hpm with ⟨y, hy, hy_eq⟩
  have hxy : xs - xt = y := rmPeriodMap_injective τ hy_eq.symm
  have hpol := TauCeti.HilbertModular.mem_polarizationLattice.mp (hxy ▸ hy)
  ext
  · exact (Quotient.out_eq s.1).symm.trans <|
      ((Submodule.Quotient.eq ((rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P e N))).mpr
        hpol.1).trans (Quotient.out_eq t.1)
  · have h2 : (Quotient.out s.2 - Quotient.out t.2 : rmDualIdeal1 e N) ∈
        (rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e N) := by
      change (xs - xt) 1 ∈ (TauCeti.HilbertModular.polarizationCoordinateIdeal P :
        FractionalIdeal (𝓞 F)⁰ F)
      rw [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P]
      exact hpol.2
    exact (Quotient.out_eq s.2).symm.trans <|
      ((Submodule.Quotient.eq ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e N))).mpr h2).trans
        (Quotient.out_eq t.2)

theorem exists_rmLevelLift_sub_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {M : ℕ} (hM : M ≠ 0) (τ : HilbertHalfSpace F)
    {u : RMComplexSpace F} (hu : u ∈ rmDualLattice P e M τ) :
    ∃ ω : RMLevelIndex P e M, rmLevelLift P e M τ ω - u ∈ rmLattice P τ := by
  have := rmLattice_discrete P τ
  have := rmLattice_isZLattice P τ
  have hAH := rmIsAppellHumbert P he.1 M τ
  have hpos := rmAutomorphyForm_isPosRiemann he.2.1 hM τ
  obtain ⟨K, hK, hKL⟩ := hAH.exists_nsmul_mem_of_mem_dualLattice
  obtain ⟨y, _, hy_eq⟩ := hKL u hu
  have hsmul : (K : ℝ) • rmPeriodMap τ ((K : F)⁻¹ • y) = (K : ℝ) • u := by
    rw [Nat.cast_smul_eq_nsmul ℝ K u, ← hy_eq, Nat.cast_smul_eq_nsmul ℝ K,
      ← map_nsmul, ← Nat.cast_smul_eq_nsmul F K, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hK), one_smul]
  have heq := (smul_right_inj (Nat.cast_ne_zero.mpr hK)).mp hsmul
  have hx := (mem_rmDualLattice_periodMap_iff P (ne_zero_of_isTotallyPositive he.2.1) hM τ _).mp
    (heq ▸ hu)
  refine ⟨(Submodule.Quotient.mk ⟨_, hx.1⟩, Submodule.Quotient.mk ⟨_, hx.2⟩), ?_⟩
  rw [← heq, ← neg_sub]
  exact neg_mem (rmPeriodMap_sub_rmLevelLift_mem P e M τ hx.1 hx.2)

theorem rmDualLattice_le_of_dvd (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) {N M : ℕ}
    (hNM : N ∣ M) (τ : HilbertHalfSpace F) :
    rmDualLattice P e N τ ≤ rmDualLattice P e M τ := by
  obtain ⟨k, rfl⟩ := hNM
  intro u hu l hl
  obtain ⟨c, hc⟩ := hu l hl
  refine ⟨(k : ℤ) * c, ?_⟩
  have hsc : (rmAutomorphyForm e (N * k) τ).riemannForm u l =
      (k : ℝ) * (rmAutomorphyForm e N τ).riemannForm u l := by
    simp only [riemannForm_def, rmAutomorphyForm_apply, Nat.cast_mul, ← Finset.sum_sub_distrib,
      Complex.im_sum]
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [show ((Real.pi * ((N : ℝ) * (k : ℝ)) * realEmb w e / (τ w).im : ℝ) : ℂ) *
          starRingEnd ℂ (u w) * l w -
        ((Real.pi * ((N : ℝ) * (k : ℝ)) * realEmb w e / (τ w).im : ℝ) : ℂ) *
          starRingEnd ℂ (l w) * u w =
      (k : ℝ) • (((Real.pi * (N : ℝ) * realEmb w e / (τ w).im : ℝ) : ℂ) *
          starRingEnd ℂ (u w) * l w -
        ((Real.pi * (N : ℝ) * realEmb w e / (τ w).im : ℝ) : ℂ) *
          starRingEnd ℂ (l w) * u w) by rw [Complex.real_smul]; push_cast; ring,
      Complex.smul_im, smul_eq_mul]
  rw [hsc, hc]
  push_cast
  ring

theorem card_rmLevelIndex (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {N : ℕ} (hN : N ≠ 0) :
    Nat.card (RMLevelIndex P e N) = (N ^ Module.finrank ℚ F * polDegree P e) ^ 2 := by
  obtain ⟨eqv⟩ := nonempty_rmDualTorsion_addEquiv_prod P he hN (fun _ ↦ ⟨Complex.I, by simp⟩)
  rw [← Nat.card_congr eqv.toEquiv, card_rmDualTorsion P he hN _]

theorem card_rmLevelIndex_nsmul_mem_rmLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {N : ℕ} (hN : N ≠ 0) (τ : HilbertHalfSpace F)
    {u : RMComplexSpace F} (hu : u ∈ rmDualLattice P e N τ) :
    Nat.card (RMLevelIndex P e N) • u ∈ rmLattice P τ := by
  obtain ⟨eqv⟩ := nonempty_rmDualTorsion_addEquiv_prod P he hN τ
  have hq : Nat.card (rmDualTorsion P e N τ) •
      (QuotientAddGroup.mk ⟨u, hu⟩ : rmDualTorsion P e N τ) = 0 := card_nsmul_eq_zero'
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hq
  rwa [(Nat.card_congr eqv.toEquiv).symm]

theorem rmLevelIndexSmul_one (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ)
    (s : RMLevelIndex P e N) : rmLevelIndexSmul P e N 1 s = s := by
  have _ := ‹NumberField.IsTotallyReal F›
  ext <;> simp [rmLevelIndexSmul, rmThetaLift, rmDualLift1]

theorem nsmul_rmAutomorphyForm (e : F) (m N : ℕ) (τ : HilbertHalfSpace F) :
    m • rmAutomorphyForm e N τ = rmAutomorphyForm e (m * N) τ := by
  ext u v
  simp only [_root_.smul_apply, nsmul_eq_mul, rmAutomorphyForm_apply,
    Finset.mul_sum, Nat.cast_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  push_cast
  ring

theorem rmMultiplier_pow (e : F) (m N : ℕ) (τ : HilbertHalfSpace F) :
    rmMultiplier e N τ ^ m = rmMultiplier e (m * N) τ := by
  ext z
  simp only [Pi.pow_apply, rmMultiplier, ← Complex.exp_natCast_mul, Nat.cast_mul]
  congr 1
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  push_cast
  ring

theorem finrank_thetaSpace_pow_nsmul (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (τ : HilbertHalfSpace F)
    (j : ℕ) :
    Module.finrank ℂ
        (((r ^ j • rmAutomorphyForm e (r * r * n) τ : RealComplexForm (RMComplexSpace F)) :
          LatticeForm (rmLattice P τ)).thetaSpace (L := rmLattice P τ)
            (rmMultiplier e (r * r * n) τ ^ r ^ j)) =
      rmThetaRank P e n r j := by
  rw [nsmul_rmAutomorphyForm, rmMultiplier_pow]
  exact rmThetaSpace_finrank P he
    (mul_ne_zero (pow_ne_zero j hr) (mul_ne_zero (mul_ne_zero hr hr) hn)) τ

end Lib.HilbertModularForms.Geometry.Engine
