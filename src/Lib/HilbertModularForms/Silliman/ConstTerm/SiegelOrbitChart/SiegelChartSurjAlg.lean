module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularity
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexChartNoether
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioFormsB
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.PrimitiveFormTransfer
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.Rationality.SheetedCoverConstruction
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Etale.IndEtale

/-!
# Algebraic Point-Lifting and Meromorphic Embedding for `ThetaRatioBData` (`SiegelChartSurjAlg`)

1. `exists_point_lift_poly`: pure-algebra lying-over lemma extending any `ℂ`-point `p : B →ₐ[ℂ] ℂ`
   away from a single nonzero base element `G_sec ∈ R₀` to `(x₀, α₀) ∈ ℂ^g × ℂ` avoiding a given
   nonzero `G_x ∈ ℂ[X₁..X_g]` and preserving `R(x, α) = 0` and `D_a(x) · x_gen_a = N_a(x, α)`.
2. `exists_thetaRatioB_toFrac`: constructs the injective `ℂ`-algebra embedding
   `B_ℂ ↪ Frac(HolomorphicHalfSpaceRing F)` sending `tb.x_gen a ↦ N'_Fn a / Δ₀_Fn`.
-/

@[expose] public section

noncomputable section

open Complex Filter MvPolynomial NumberField Polynomial Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
open scoped nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section PointLiftAlg

private lemma exists_algHom_extend_of_isIntegral_complex {B A : Type}
    [CommRing B] [CommRing A] [Algebra ℂ B] [Algebra ℂ A] [Algebra B A] [IsScalarTower ℂ B A]
    (hBA_inj : Function.Injective (algebraMap B A)) (hint : Algebra.IsIntegral B A)
    (p : B →ₐ[ℂ] ℂ) :
    ∃ q : A →ₐ[ℂ] ℂ, ∀ b : B, q (algebraMap B A b) = p b := by
  have hp_surj : Function.Surjective p.toRingHom := fun c ↦ ⟨algebraMap ℂ B c, p.commutes c⟩
  let 𝔭 : Ideal B := RingHom.ker p.toRingHom
  have h𝔭_max : 𝔭.IsMaximal := RingHom.ker_isMaximal_of_surjective p.toRingHom hp_surj
  obtain ⟨𝔮, _, h𝔮_prime, h𝔮_comap⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral 𝔭 (⊥ : Ideal A)
      (by change RingHom.ker (algebraMap B A) ≤ 𝔭
          rw [(RingHom.injective_iff_ker_eq_bot _).mp hBA_inj]; exact bot_le)
  have h𝔮_max : 𝔮.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under 𝔮 (h𝔮_comap.symm ▸ h𝔭_max)
  let K_q := A ⧸ 𝔮
  let _ : Field K_q := Ideal.Quotient.field 𝔮
  have hmk_b (b : B) : Ideal.Quotient.mk 𝔮 (algebraMap B A b) = algebraMap ℂ K_q (p b) := by
    have hmem : b - algebraMap ℂ B (p b) ∈ 𝔭 := by
      change p (b - algebraMap ℂ B (p b)) = 0
      rw [map_sub, p.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    rw [← h𝔮_comap] at hmem
    change algebraMap B A (b - algebraMap ℂ B (p b)) ∈ 𝔮 at hmem
    rw [map_sub, ← IsScalarTower.algebraMap_apply] at hmem
    exact Ideal.Quotient.eq.mpr hmem
  have _ : Algebra.IsAlgebraic ℂ K_q := ⟨fun y ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨P, hPm, hPa⟩ := hint.isIntegral a
    refine ⟨P.map p.toRingHom, (hPm.map p.toRingHom).ne_zero, ?_⟩
    have h0 := congrArg (Ideal.Quotient.mk 𝔮) hPa
    rw [map_zero, Polynomial.hom_eval₂] at h0
    have hcomp : (Ideal.Quotient.mk 𝔮).comp (algebraMap B A) =
        (algebraMap ℂ K_q).comp p.toRingHom := RingHom.ext hmk_b
    rw [hcomp] at h0
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact h0⟩
  let e : K_q →ₐ[ℂ] ℂ := IsAlgClosed.lift
  refine ⟨e.comp (Ideal.Quotient.mkₐ ℂ 𝔮), fun b ↦ ?_⟩
  change e (Ideal.Quotient.mk 𝔮 (algebraMap B A b)) = p b
  rw [hmk_b b, e.commutes]; rfl

/-- Given `R₀ ↪ B ↪ L` over `ℂ` with `B` module-finite over `R₀`, `x : Fin g → L` algebraic over
`R₀`, and `α ∈ ℂ[x, ψ(x_gen)]` satisfying `R(x, α) = 0` and `D_a(x) · ψ(x_gen a) = N_a(x, α)`,
there is a nonzero `G_sec ∈ R₀` such that every `p : B →ₐ[ℂ] ℂ` with `p (ι G_sec) ≠ 0` lifts to
`(x₀, α₀) ∈ ℂ^g × ℂ` avoiding `G_x = 0` and preserving those polynomial relations. -/
theorem exists_point_lift_poly {g : ℕ} {ι_gen : Type} {R₀ B L : Type}
    [CommRing R₀] [IsDomain R₀] [Algebra ℂ R₀]
    [CommRing B] [IsDomain B] [Algebra ℂ B]
    [Field L] [Algebra ℂ L]
    (ι : R₀ →ₐ[ℂ] B) (hι_inj : Function.Injective ι)
    (hfin : letI : Algebra R₀ B := ι.toRingHom.toAlgebra; Module.Finite R₀ B)
    (ψ : B →ₐ[ℂ] L) (hψ_inj : Function.Injective ψ)
    (x_gen : ι_gen → B) (x : Fin g → L)
    (hx_alg : ∀ k, ∃ Q : R₀[X], Q ≠ 0 ∧ Q.eval₂ (ψ.comp ι).toRingHom (x k) = 0)
    (α : L) (hα_mem : α ∈ Algebra.adjoin ℂ (Set.range x ∪ Set.range (ψ ∘ x_gen)))
    (G_x : MvPolynomial (Fin g) ℂ) (hGx_ne : MvPolynomial.aeval x G_x ≠ 0)
    (R : (MvPolynomial (Fin g) ℂ)[X]) (hR_eq : R.eval₂ (MvPolynomial.aeval x).toRingHom α = 0)
    (D_a : ι_gen → MvPolynomial (Fin g) ℂ) (N_a : ι_gen → (MvPolynomial (Fin g) ℂ)[X])
    (hDN : ∀ a, MvPolynomial.aeval x (D_a a) * ψ (x_gen a) =
      (N_a a).eval₂ (MvPolynomial.aeval x).toRingHom α) :
    ∃ G_sec : R₀, G_sec ≠ 0 ∧
      ∀ p : B →ₐ[ℂ] ℂ, p (ι G_sec) ≠ 0 →
        ∃ (x₀ : Fin g → ℂ) (α₀ : ℂ),
          MvPolynomial.eval x₀ G_x ≠ 0 ∧
          (R.map (MvPolynomial.eval x₀)).eval α₀ = 0 ∧
          ∀ a, MvPolynomial.eval x₀ (D_a a) * p (x_gen a) =
            ((N_a a).map (MvPolynomial.eval x₀)).eval α₀ := by
  classical
  let _ : Algebra R₀ B := ι.toRingHom.toAlgebra
  let _ : Algebra B L := ψ.toRingHom.toAlgebra
  let _ : Algebra R₀ L := (ψ.comp ι).toRingHom.toAlgebra
  have _ : IsScalarTower R₀ B L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower ℂ B L := IsScalarTower.of_algebraMap_eq fun c ↦ (ψ.commutes c).symm
  have _ : IsScalarTower ℂ R₀ B := IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  have hR0L_inj : Function.Injective (algebraMap R₀ L) := hψ_inj.comp hι_inj
  have _ : FaithfulSMul R₀ L := (faithfulSMul_iff_algebraMap_injective _ _).mpr hR0L_inj
  have hRB_int : Algebra.IsIntegral R₀ B := Algebra.IsIntegral.of_finite R₀ B
  choose c_k hc_k_ne hc_k_int using fun k : Fin g ↦
    (show IsAlgebraic R₀ (x k) from hx_alg k).exists_integral_multiple
  let s₀ : R₀ := ∏ k : Fin g, c_k k
  have hs₀_ne : s₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hc_k_ne k
  have hsx_int (k : Fin g) : IsIntegral R₀ (s₀ • x k) := by
    have hfac : s₀ = (∏ j ∈ Finset.univ.erase k, c_k j) * c_k k := by
      rw [mul_comm]; exact (Finset.mul_prod_erase Finset.univ c_k (Finset.mem_univ k)).symm
    rw [hfac, mul_smul]; exact (hc_k_int k).smul _
  let A_int : Subalgebra B L := Algebra.adjoin B (Set.range fun k : Fin g ↦ s₀ • x k)
  let _ : Algebra ℂ A_int := ((algebraMap B A_int).comp (algebraMap ℂ B)).toAlgebra
  let _ : Algebra R₀ A_int := ((algebraMap B A_int).comp (algebraMap R₀ B)).toAlgebra
  have _ : IsScalarTower ℂ B A_int := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower R₀ B A_int := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower R₀ A_int L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hA_int_R0 : Algebra.IsIntegral R₀ A_int := ⟨fun ⟨w, hw⟩ ↦ by
    have hL : IsIntegral R₀ w := by
      induction hw using Algebra.adjoin_induction with
      | mem _ h => rcases h with ⟨k, rfl⟩; exact hsx_int k
      | algebraMap b => exact (hRB_int.isIntegral b).map (IsScalarTower.toAlgHom R₀ B L)
      | add _ _ _ _ ha hb => exact ha.add hb
      | mul _ _ _ _ ha hb => exact ha.mul hb
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom R₀ A_int L) Subtype.val_injective).mp hL⟩
  have hA_int_B : Algebra.IsIntegral B A_int :=
    ⟨fun a ↦ (hA_int_R0.isIntegral a).tower_top⟩
  have hBA_inj : Function.Injective (algebraMap B A_int) := fun b₁ b₂ h ↦
    hψ_inj (congrArg Subtype.val h)
  have hpow_mem : ∀ w ∈ Algebra.adjoin ℂ (Set.range x ∪ Set.range (ψ ∘ x_gen)),
      ∃ n : ℕ, (s₀ ^ n) • w ∈ A_int := fun w hw ↦ by
    induction hw using Algebra.adjoin_induction with
    | mem _ h =>
      rcases h with ⟨k, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨1, by rw [pow_one]; exact Algebra.subset_adjoin ⟨k, rfl⟩⟩
      · exact ⟨0, by rw [pow_zero, one_smul]; exact Subalgebra.algebraMap_mem A_int (x_gen a)⟩
    | algebraMap c =>
      refine ⟨0, by rw [pow_zero, one_smul, IsScalarTower.algebraMap_apply ℂ B L c]
                    exact Subalgebra.algebraMap_mem A_int (algebraMap ℂ B c)⟩
    | add u v _ _ hu hv =>
      rcases hu with ⟨n₁, h₁⟩; rcases hv with ⟨n₂, h₂⟩
      refine ⟨n₁ + n₂, ?_⟩
      rw [smul_add, pow_add, mul_comm (s₀ ^ n₁), mul_smul, mul_comm (s₀ ^ n₂), mul_smul]
      exact A_int.add_mem (by rw [← algebraMap_smul B (s₀ ^ n₂)]; exact A_int.smul_mem h₁ _)
        (by rw [← algebraMap_smul B (s₀ ^ n₁)]; exact A_int.smul_mem h₂ _)
    | mul u v _ _ hu hv =>
      rcases hu with ⟨n₁, h₁⟩; rcases hv with ⟨n₂, h₂⟩
      exact ⟨n₁ + n₂, by rw [pow_add, ← smul_mul_smul_comm]; exact A_int.mul_mem h₁ h₂⟩
  have hGx_mem : MvPolynomial.aeval x G_x ∈ Algebra.adjoin ℂ (Set.range x ∪ Set.range (ψ ∘ x_gen)) :=
    MvPolynomial.eval₂_mem (fun _ _ ↦ Subalgebra.algebraMap_mem _ _)
      (fun k ↦ Algebra.subset_adjoin (Or.inl ⟨k, rfl⟩))
  obtain ⟨m_α, hm_α⟩ := hpow_mem α hα_mem
  obtain ⟨m_G, hm_G⟩ := hpow_mem (MvPolynomial.aeval x G_x) hGx_mem
  let z_A : A_int := ⟨(s₀ ^ m_G) • MvPolynomial.aeval x G_x, hm_G⟩
  have hz_ne : z_A ≠ 0 := fun h0 ↦ by
    have hv : algebraMap R₀ L (s₀ ^ m_G) * MvPolynomial.aeval x G_x = 0 := by
      rw [← Algebra.smul_def]; exact congrArg Subtype.val h0
    exact mul_ne_zero ((map_ne_zero_iff _ hR0L_inj).mpr (pow_ne_zero m_G hs₀_ne)) hGx_ne hv
  obtain ⟨w_inv, s₁, hs₁_ne, hzw⟩ := exists_mul_eq_algMap_of_isIntegral hA_int_R0 hz_ne
  refine ⟨s₀ * s₁, mul_ne_zero hs₀_ne hs₁_ne, fun p hp ↦ ?_⟩
  rw [map_mul, map_mul] at hp
  have hs₀_p : p (ι s₀) ≠ 0 := left_ne_zero_of_mul hp
  have hs₁_p : p (ι s₁) ≠ 0 := right_ne_zero_of_mul hp
  obtain ⟨q₀, hq₀⟩ := exists_algHom_extend_of_isIntegral_complex hBA_inj hA_int_B p
  let s₀_A : A_int := algebraMap R₀ A_int s₀
  have hs₀_q₀ : q₀ s₀_A ≠ 0 := by change q₀ (algebraMap B A_int (ι s₀)) ≠ 0; rwa [hq₀]
  have hs₀_L : A_int.val.toRingHom s₀_A ≠ 0 := (map_ne_zero_iff _ hR0L_inj).mpr hs₀_ne
  let A_loc := Localization.Away s₀_A
  let toL : A_loc →+* L := IsLocalization.Away.lift s₀_A (IsUnit.mk0 _ hs₀_L)
  let q : A_loc →+* ℂ := IsLocalization.Away.lift s₀_A (g := q₀.toRingHom) (IsUnit.mk0 _ hs₀_q₀)
  have htoL_inj : Function.Injective toL := by
    rw [injective_iff_map_eq_zero]; intro u hu
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s₀_A) u
    have h1 := congrArg toL (IsLocalization.mk'_spec A_loc a s)
    rw [map_mul, hu, zero_mul, IsLocalization.Away.lift_eq] at h1
    have ha0 : a = 0 := Subtype.ext h1.symm
    rw [ha0, IsLocalization.mk'_zero]
  let cLoc : ℂ →+* A_loc := (algebraMap A_int A_loc).comp (algebraMap ℂ A_int)
  let x_loc (k : Fin g) : A_loc :=
    IsLocalization.mk' A_loc (⟨s₀ • x k, Algebra.subset_adjoin ⟨k, rfl⟩⟩ : A_int)
      (⟨s₀_A, 1, pow_one _⟩ : Submonoid.powers s₀_A)
  let α_loc : A_loc :=
    IsLocalization.mk' A_loc (⟨(s₀ ^ m_α) • α, hm_α⟩ : A_int)
      (⟨s₀_A ^ m_α, m_α, rfl⟩ : Submonoid.powers s₀_A)
  have htoL_x (k : Fin g) : toL (x_loc k) = x k := by
    have hs := congrArg toL (IsLocalization.mk'_spec A_loc
      (⟨s₀ • x k, Algebra.subset_adjoin ⟨k, rfl⟩⟩ : A_int)
      (⟨s₀_A, 1, pow_one _⟩ : Submonoid.powers s₀_A))
    rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at hs
    refine mul_right_cancel₀ hs₀_L (hs.trans ?_)
    change s₀ • x k = x k * algebraMap R₀ L s₀
    rw [Algebra.smul_def, mul_comm]
  have htoL_α : toL α_loc = α := by
    have hs := congrArg toL (IsLocalization.mk'_spec A_loc
      (⟨(s₀ ^ m_α) • α, hm_α⟩ : A_int) (⟨s₀_A ^ m_α, m_α, rfl⟩ : Submonoid.powers s₀_A))
    rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, map_pow] at hs
    refine mul_right_cancel₀ (pow_ne_zero m_α hs₀_L) (hs.trans ?_)
    change (s₀ ^ m_α) • α = α * (algebraMap R₀ L s₀) ^ m_α
    rw [Algebra.smul_def, map_pow, mul_comm]
  let evLoc : MvPolynomial (Fin g) ℂ →+* A_loc := MvPolynomial.eval₂Hom cLoc x_loc
  let x₀ (k : Fin g) : ℂ := q (x_loc k)
  let α₀ : ℂ := q α_loc
  have htoL_ev : toL.comp evLoc = (MvPolynomial.aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp only [RingHom.comp_apply, evLoc, cLoc, MvPolynomial.eval₂Hom_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      rw [IsLocalization.Away.lift_eq]; exact ψ.commutes c
    · intro k; simp [evLoc, htoL_x k]
  have hq_ev : q.comp evLoc = MvPolynomial.eval x₀ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp only [RingHom.comp_apply, evLoc, cLoc, MvPolynomial.eval₂Hom_C, MvPolynomial.eval_C]
      rw [IsLocalization.Away.lift_eq]; exact q₀.commutes c
    · intro k; simp [evLoc, x₀]
  refine ⟨x₀, α₀, ?_, ?_, fun a ↦ ?_⟩
  · intro hG0
    have hloc_eq : algebraMap A_int A_loc z_A =
        (algebraMap A_int A_loc s₀_A) ^ m_G * evLoc G_x := htoL_inj <| by
      rw [map_mul, map_pow, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
        ← RingHom.comp_apply toL evLoc, htoL_ev]
      change (s₀ ^ m_G) • MvPolynomial.aeval x G_x = (algebraMap R₀ L s₀) ^ m_G * MvPolynomial.aeval x G_x
      rw [Algebra.smul_def, map_pow]
    have h1 := congrArg q (congrArg (algebraMap A_int A_loc) hzw)
    rw [map_mul (algebraMap A_int A_loc), map_mul q, hloc_eq, map_mul q,
      ← RingHom.comp_apply q evLoc, hq_ev, hG0, mul_zero, zero_mul,
      IsLocalization.Away.lift_eq] at h1
    exact hs₁_p (by rw [← hq₀ (ι s₁)]; exact h1.symm)
  · have hR_loc : R.eval₂ evLoc α_loc = 0 := htoL_inj <| by
      rw [map_zero, Polynomial.hom_eval₂, htoL_ev, htoL_α]; exact hR_eq
    have h1 := congrArg q hR_loc
    rw [map_zero, Polynomial.hom_eval₂, hq_ev, ← Polynomial.eval_map] at h1
    exact h1
  · have hDN_loc : evLoc (D_a a) * algebraMap A_int A_loc (algebraMap B A_int (x_gen a)) =
        (N_a a).eval₂ evLoc α_loc := htoL_inj <| by
      rw [map_mul, ← RingHom.comp_apply toL evLoc, htoL_ev, IsLocalization.Away.lift_eq,
        Polynomial.hom_eval₂, htoL_ev, htoL_α]
      exact hDN a
    have h1 := congrArg q hDN_loc
    rw [map_mul, ← RingHom.comp_apply q evLoc, hq_ev, IsLocalization.Away.lift_eq,
      Polynomial.hom_eval₂, hq_ev, ← Polynomial.eval_map] at h1
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hq₀ (x_gen a)] using h1

end PointLiftAlg

section ToFrac

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Injective `ℂ`-algebra embedding `B_ℂ ↪ Frac(HolomorphicHalfSpaceRing F)` mapping
`tb.x_gen a ↦ tb.N'_Fn a / tb.Δ₀_Fn` and agreeing with any pointwise quotient matching `tb.η₀`. -/
theorem exists_thetaRatioB_toFrac {P : PolarizationData F} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    {B_ℂ : Type} [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ]
    {qExpB : B_ℂ →+* FormalQSeries F M ℂ} (hqExpB_inj : Function.Injective qExpB)
    (hqExpB_alg : ∀ c : ℂ, qExpB (algebraMap ℂ B_ℂ c) = FormalQSeries.constHom c)
    (tb : ThetaRatioBData P M M_core c_star B_ℂ qExpB) :
    letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
    let Δ₀_f : HolomorphicHalfSpaceRing F := ⟨tb.Δ₀_Fn, tb.hΔ₀_mod.1⟩
    let N'_f : Fin tb.N_gen → HolomorphicHalfSpaceRing F := fun a ↦ ⟨tb.N'_Fn a, (tb.hN'_mod a).1⟩
    ∃ ψ : B_ℂ →ₐ[ℂ] FractionRing (HolomorphicHalfSpaceRing F),
      Function.Injective ψ ∧
      (∀ a, ψ (tb.x_gen a) = algebraMap _ _ (N'_f a) / algebraMap _ _ Δ₀_f) ∧
      ∀ (b : B_ℂ) (f : HolomorphicHalfSpaceRing F),
        (∀ τ (hτ : tb.Δ₀_Fn τ ≠ 0), tb.η₀ τ hτ b = f.1 τ / tb.Δ₀_Fn τ) →
        ψ b = algebraMap _ _ f / algebraMap _ _ Δ₀_f := by
  classical
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let L := FractionRing (HolomorphicHalfSpaceRing F)
  let Δ₀_f : HolomorphicHalfSpaceRing F := ⟨tb.Δ₀_Fn, tb.hΔ₀_mod.1⟩
  have hΔ₀_f_ne : Δ₀_f ≠ 0 := fun h0 ↦ tb.hΔ₀_ne (congrArg Subtype.val h0)
  let N'_f : Fin tb.N_gen → HolomorphicHalfSpaceRing F := fun a ↦ ⟨tb.N'_Fn a, (tb.hN'_mod a).1⟩
  let y_gen : Fin tb.N_gen → L := fun a ↦ algebraMap _ L (N'_f a) / algebraMap _ L Δ₀_f
  let evL : MvPolynomial (Fin tb.N_gen) ℂ →ₐ[ℂ] L := MvPolynomial.aeval y_gen
  have hker_le (Q : MvPolynomial (Fin tb.N_gen) ℂ) (hQ : MvPolynomial.aeval tb.x_gen Q = 0) :
      evL Q = 0 := by
    obtain ⟨num, hnum_alg, hnum_ev⟩ :=
      mvPoly_clear_denom_eval_halfSpace Q Δ₀_f N'_f hΔ₀_f_ne Q.totalDegree le_rfl
    have hnum_zero : num = 0 := by
      have hprod : ∀ τ, num.1 τ * Δ₀_f.1 τ = 0 := fun τ ↦ by
        by_cases hτ : tb.Δ₀_Fn τ = 0
        · change num.1 τ * tb.Δ₀_Fn τ = 0; rw [hτ, mul_zero]
        · have hev : MvPolynomial.eval (fun a ↦ tb.N'_Fn a τ / tb.Δ₀_Fn τ) Q = 0 := by
            have hcmp : (tb.η₀ τ hτ).comp (MvPolynomial.aeval tb.x_gen) =
                MvPolynomial.aeval (fun a ↦ tb.N'_Fn a τ / tb.Δ₀_Fn τ) :=
              MvPolynomial.algHom_ext fun a ↦ by simp [tb.hη₀_gen τ hτ a]
            have h0 := AlgHom.congr_fun hcmp Q
            rw [AlgHom.comp_apply, hQ, map_zero] at h0; exact h0.symm
          have hn := hnum_ev τ (fun a ↦ tb.N'_Fn a τ / tb.Δ₀_Fn τ) hτ
            (fun a ↦ (div_mul_cancel₀ _ hτ).symm)
          rw [hev, zero_mul] at hn; rw [hn, zero_mul]
      exact (mul_eq_zero.mp (Subtype.ext (funext hprod) : num * Δ₀_f = 0)).resolve_right hΔ₀_f_ne
    rw [hnum_zero, map_zero] at hnum_alg
    exact (mul_eq_zero.mp hnum_alg.symm).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr (pow_ne_zero _ hΔ₀_f_ne))
  have hwell (Q : MvPolynomial (Fin tb.N_gen) ℂ) (b : B_ℂ) (hQb : MvPolynomial.aeval tb.x_gen Q = b) :
      evL Q = evL (tb.hx_surj b).choose := sub_eq_zero.mp <| by
    rw [← map_sub]
    exact hker_le _ (by rw [map_sub, hQb, (tb.hx_surj b).choose_spec, sub_self])
  let ψ : B_ℂ →ₐ[ℂ] L :=
    { toFun := fun b ↦ evL (tb.hx_surj b).choose
      map_one' := by rw [← hwell 1 1 (map_one _), map_one]
      map_mul' := fun b₁ b₂ ↦ by
        rw [← hwell ((tb.hx_surj b₁).choose * (tb.hx_surj b₂).choose) (b₁ * b₂)
          (by rw [map_mul, (tb.hx_surj b₁).choose_spec, (tb.hx_surj b₂).choose_spec]), map_mul]
      map_zero' := by rw [← hwell 0 0 (map_zero _), map_zero]
      map_add' := fun b₁ b₂ ↦ by
        rw [← hwell ((tb.hx_surj b₁).choose + (tb.hx_surj b₂).choose) (b₁ + b₂)
          (by rw [map_add, (tb.hx_surj b₁).choose_spec, (tb.hx_surj b₂).choose_spec]), map_add]
      commutes' := fun c ↦ by
        rw [← hwell (MvPolynomial.C c) (algebraMap ℂ B_ℂ c) (MvPolynomial.aeval_C _ c)]
        exact MvPolynomial.aeval_C _ c }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]; intro b hb
    let Q := (tb.hx_surj b).choose
    have hQb : MvPolynomial.aeval tb.x_gen Q = b := (tb.hx_surj b).choose_spec
    have hQ0 : evL Q = 0 := hb
    obtain ⟨num, hnum_alg, hnum_ev⟩ :=
      mvPoly_clear_denom_eval_halfSpace Q Δ₀_f N'_f hΔ₀_f_ne Q.totalDegree le_rfl
    have hnum_zero : num = 0 := by
      change MvPolynomial.eval₂Hom (algebraMap ℂ L) y_gen Q = 0 at hQ0
      rw [hQ0, zero_mul] at hnum_alg
      exact IsFractionRing.injective _ L (hnum_alg.trans (map_zero _).symm)
    let H_S := homogEval (FormalQSeries.constHom : ℂ →+* FormalQSeries F M ℂ)
      Q.totalDegree tb.Δ₀_S tb.N'_S Q
    obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀, tb.Δ₀_Fn τ₀ ≠ 0 := by by_contra! hall; exact tb.hΔ₀_ne (funext hall)
    have h_nhd : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
        homogEval (RingHom.id ℂ) Q.totalDegree (tb.Δ₀_Fn (fun w ↦ UpperHalfPlane.ofComplex (z w)))
          (fun a ↦ tb.N'_Fn a (fun w ↦ UpperHalfPlane.ofComplex (z w))) Q = 0 := by
      have hτ₀' : tb.Δ₀_Fn (fun w ↦ UpperHalfPlane.ofComplex (τ₀ w : ℂ)) ≠ 0 := by
        simpa [funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₀ w).im_pos] using hτ₀
      filter_upwards [(tb.hΔ₀_mod.1.continuousOn.continuousAt
        (isOpen_halfSpaceSet.mem_nhds (fun w ↦ (τ₀ w).im_pos))).eventually_ne hτ₀'] with z hz
      let τ' := fun w ↦ UpperHalfPlane.ofComplex (z w)
      have h1 := homogEval_eq_pow_mul_eval₂ (RingHom.id ℂ) hz (fun a ↦ tb.N'_Fn a τ') (Q := Q) le_rfl
      have h2 := hnum_ev τ' (fun a ↦ tb.N'_Fn a τ' / tb.Δ₀_Fn τ') hz fun a ↦ (div_mul_cancel₀ _ hz).symm
      rw [hnum_zero] at h2; change _ = _ ^ _ * MvPolynomial.eval _ Q at h1
      rw [h1, mul_right_cancel₀ (pow_ne_zero _ hz) (h2.symm.trans (zero_mul _).symm), mul_zero]
    have hHS0 : H_S = 0 := formalQSeries_eq_zero_of_isConvergentQSeries_nhd
      (fun _ _ h ↦ h : Function.Injective (RingHom.id ℂ))
      (by rw [show TateCuspData.mapFormalQSeries (RingHom.id ℂ) H_S = H_S from by ext ν; rfl]
          exact isConvergentQSeries_homogEval_constHom Q.totalDegree tb.hΔ₀_conv tb.hN'_conv Q) h_nhd
    have hcl := cleared_aeval_eq_homogEval hqExpB_alg tb.hqExp_gen Q
    rw [hQb] at hcl; change _ = H_S at hcl; rw [hHS0] at hcl
    let _ : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
    exact hqExpB_inj (((mul_eq_zero.mp hcl).resolve_left (pow_ne_zero _ tb.hΔ₀_Sne)).trans
      (map_zero qExpB).symm)
  refine ⟨ψ, hψ_inj, fun a ↦ by
      change evL (tb.hx_surj (tb.x_gen a)).choose = y_gen a
      rw [← hwell (MvPolynomial.X a) (tb.x_gen a) (MvPolynomial.aeval_X _ a)]
      exact MvPolynomial.aeval_X y_gen a,
    fun b f hf ↦ ?_⟩
  obtain ⟨Q, hQb, hQ_ev⟩ := tb.hη₀_poly b
  have hψb : ψ b = evL Q := (hwell Q b hQb).symm
  rw [hψb]
  obtain ⟨num, hnum_alg, hnum_ev⟩ :=
    mvPoly_clear_denom_eval_halfSpace Q Δ₀_f N'_f hΔ₀_f_ne Q.totalDegree le_rfl
  have hring : num * Δ₀_f = f * Δ₀_f ^ Q.totalDegree := by
    have hprod : ∀ τ, (num * Δ₀_f - f * Δ₀_f ^ Q.totalDegree).1 τ * Δ₀_f.1 τ = 0 := fun τ ↦ by
      by_cases hτ : tb.Δ₀_Fn τ = 0
      · change _ * tb.Δ₀_Fn τ = 0; rw [hτ, mul_zero]
      · have hn := hnum_ev τ (fun a ↦ tb.N'_Fn a τ / tb.Δ₀_Fn τ) hτ
          (fun a ↦ (div_mul_cancel₀ _ hτ).symm)
        have hfeq : MvPolynomial.eval (fun a ↦ tb.N'_Fn a τ / tb.Δ₀_Fn τ) Q = f.1 τ / tb.Δ₀_Fn τ :=
          (hQ_ev τ hτ).symm.trans (hf τ hτ)
        rw [hfeq] at hn
        change (num.1 τ * tb.Δ₀_Fn τ - f.1 τ * tb.Δ₀_Fn τ ^ Q.totalDegree) * tb.Δ₀_Fn τ = 0
        rw [hn, mul_right_comm, div_mul_cancel₀ _ hτ]
        change (f.1 τ * tb.Δ₀_Fn τ ^ Q.totalDegree - f.1 τ * tb.Δ₀_Fn τ ^ Q.totalDegree) * tb.Δ₀_Fn τ = 0
        rw [sub_self, zero_mul]
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp (Subtype.ext (funext hprod) :
        (num * Δ₀_f - f * Δ₀_f ^ Q.totalDegree) * Δ₀_f = 0)).resolve_right hΔ₀_f_ne)
  have hΔL : algebraMap _ L Δ₀_f ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr hΔ₀_f_ne
  have hpowL : algebraMap _ L (Δ₀_f ^ Q.totalDegree) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hΔL
  have h1 := congrArg (algebraMap (HolomorphicHalfSpaceRing F) L) hring
  rw [map_mul, map_mul, hnum_alg] at h1
  change (evL Q * algebraMap _ L (Δ₀_f ^ Q.totalDegree)) * algebraMap _ L Δ₀_f =
    algebraMap _ L f * algebraMap _ L (Δ₀_f ^ Q.totalDegree) at h1
  rw [eq_div_iff hΔL]
  exact mul_right_cancel₀ hpowL (by linear_combination h1)

end ToFrac

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
