module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtNullClosure
public import Lib.Shimura.ComplexTheta.DimensionFormula
import Lib.HilbertModularForms.Geometry.Engine.RMThetaBasis
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.Contractible
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar
import TauCeti.FieldTheory.Galois.Complex
import TauCeti.RingTheory.CohenMacaulay.Ring
import TauCeti.RingTheory.RegularLocalRing.RegularAlgebraMap.Basic

/-!
# Non-Coset Vanishing of Extended Level-`N₂` Theta-Nulls (Part 1, `ThetaCosetNonvanishing`)

Establishes `rmThetaAb_four_eq_zero_iff_rmThetaCoord`, `exists_prime_index_subgroup_ge`,
`rmLevelIndex_four_le_two_smul`, `exists_nonzero_thetaShift_product`, lattice lift helpers, and
`case1_coset_impossible` (`ι.range ≤ M`).
-/

@[expose] public section
noncomputable section

open Complex Filter Module NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
open scoped Classical nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge
section CosetNonvanishing

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

lemma rmThetaAb_four_eq_zero_iff_rmThetaCoord (ep : ExtParams P 𝔫 cl)
    (τ : HilbertHalfSpace F) (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) :
    rmThetaAb ep.e 4 (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
        (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s) τ = 0 ↔
      rmThetaCoord (P.t cl) ep.e 4 τ 0 (rmLevelLift (P.t cl) ep.e (extEvenLevel F 𝔫) τ s) = 0 := by
  let N₂ := extEvenLevel F 𝔫; let u₀ := rmLevelU0 (P.t cl) ep.e N₂ s
  let u₁ := rmLevelU1 (P.t cl) ep.e N₂ s; let z_s := rmLevelLift (P.t cl) ep.e N₂ τ s
  obtain ⟨k₀, hk₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (rmThetaLift_zero_mem_lat (P.t cl) ep.e 4)
  let ph : ℂ := Complex.exp (-Real.pi * Complex.I * ∑ w : InfinitePlace F,
    ((4 : ℝ) * realEmb w ep.e : ℂ) * ((realEmb w u₀ : ℂ) ^ 2 * (τ w : ℂ) + 2 * (realEmb w u₀ : ℂ) * (realEmb w u₁ : ℂ)))
  have hterm (x : 𝓞 F) : rmThetaTerm ep.e 4 τ (rmThetaLift (P.t cl) ep.e 4 0) z_s x =
      ph * rmThetaTerm ep.e 4 τ u₀ (fun w ↦ (realEmb w u₁ : ℂ)) (x + k₀) := by
    rw [rmThetaTerm, rmThetaTerm]; dsimp only [ph]; rw [← Complex.exp_add]; congr 1
    rw [show -Real.pi * Complex.I * ∑ w : InfinitePlace F, ((4 : ℝ) * realEmb w ep.e : ℂ) *
          ((realEmb w u₀ : ℂ) ^ 2 * (τ w : ℂ) + 2 * (realEmb w u₀ : ℂ) * (realEmb w u₁ : ℂ)) =
        Real.pi * Complex.I * ∑ w : InfinitePlace F, -(((4 : ℝ) * realEmb w ep.e : ℂ) *
          ((realEmb w u₀ : ℂ) ^ 2 * (τ w : ℂ) + 2 * (realEmb w u₀ : ℂ) * (realEmb w u₁ : ℂ))) by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_; ring, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hzs : z_s w = (realEmb w u₀ : ℂ) * (τ w : ℂ) + (realEmb w u₁ : ℂ) := rfl
    have hk₀' : (x : F) + rmThetaLift (P.t cl) ep.e 4 0 = ((x + k₀ : 𝓞 F) : F) := by
      rw [← hk₀]; push_cast; ring
    rw [hzs, hk₀']; simp only [map_add, Complex.ofReal_add]; push_cast; ring
  have hsum : Summable (fun x : 𝓞 F ↦ rmThetaTerm ep.e 4 τ u₀ (fun w ↦ (realEmb w u₁ : ℂ)) (x + k₀)) :=
    (summable_rmThetaTerm ep.he.2.1 (by norm_num) τ u₀ _).comp_injective (Equiv.addRight k₀).injective
  have hcl : rmClassicalTheta ep.e 4 τ (rmThetaLift (P.t cl) ep.e 4 0) z_s = ph * rmThetaAb ep.e 4 u₀ u₁ τ := by
    change ∑' x : 𝓞 F, rmThetaTerm ep.e 4 τ _ z_s x = _
    simp_rw [hterm, hsum.tsum_mul_left]; exact congrArg (ph * ·) ((Equiv.addRight k₀).tsum_eq _)
  have hcoord : rmThetaCoord (P.t cl) ep.e 4 τ 0 z_s = (rmGaussFactor ep.e 4 τ z_s * ph) * rmThetaAb ep.e 4 u₀ u₁ τ := by
    rw [rmThetaCoord, hcl, mul_assoc]
  have hne : rmGaussFactor ep.e 4 τ z_s * ph ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  exact ⟨fun h0 ↦ by rw [hcoord, h0, mul_zero], fun h0 ↦ (mul_eq_zero.mp (hcoord ▸ h0)).resolve_left hne⟩

lemma exists_prime_index_subgroup_ge {A : Type*} [AddCommGroup A] [Finite A]
    {H : AddSubgroup A} (hH : H < ⊤) :
    ∃ (M : AddSubgroup A) (p : ℕ), Nat.Prime p ∧ H ≤ M ∧ Nat.card (A ⧸ M) = p := by
  classical
  let Q := A ⧸ H
  have : Nontrivial Q := QuotientAddGroup.nontrivial_iff.mpr hH.ne
  have hQ_gt : 1 < Nat.card Q := Finite.one_lt_card
  let p := (Nat.card Q).minFac
  have hp : Nat.Prime p := Nat.minFac_prime hQ_gt.ne'
  have : Fact p.Prime := ⟨hp⟩
  let mulP : Q →+ Q := nsmulAddMonoidHom p
  let pQ : AddSubgroup Q := mulP.range
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype (Multiplicative Q) := inferInstance
  have hpQ_lt : pQ < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have hinj := Finite.injective_iff_surjective.mpr (fun q : Q ↦ by
      have hq : q ∈ pQ := htop ▸ trivial; exact hq)
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := Multiplicative Q) p (by
      rw [Fintype.card_multiplicative]; simpa [p, Nat.card_eq_fintype_card] using Nat.minFac_dvd (Nat.card Q))
    have hx0 : mulP (Multiplicative.toAdd x) = 0 := by
      change p • Multiplicative.toAdd x = 0; rw [← hx]; exact pow_orderOf_eq_one x
    have hx1 : Multiplicative.toAdd x = 0 := hinj (hx0.trans mulP.map_zero.symm)
    rw [show x = 1 from hx1, orderOf_one] at hx; exact hp.ne_one hx.symm
  let W := Q ⧸ pQ
  have : Nontrivial W := QuotientAddGroup.nontrivial_iff.mpr hpQ_lt.ne
  have hpw : ∀ y : W, p • y = 0 := fun y ↦ by
    induction y using QuotientAddGroup.induction_on with | _ q =>
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]; exact ⟨q, rfl⟩
  have hmod_smul (n : ℕ) (y : W) : (n % p) • y = n • y := by
    conv_rhs => rw [← Nat.mod_add_div n p, add_nsmul, mul_nsmul, hpw, smul_zero, add_zero]
  let : SMul (ZMod p) W := ⟨fun c w ↦ c.val • w⟩
  let : Module (ZMod p) W :=
    { one_smul := fun w ↦ by change (1 : ZMod p).val • w = w; rw [ZMod.val_one, one_nsmul]
      mul_smul := fun a b w ↦ by change (a * b).val • w = a.val • (b.val • w); rw [ZMod.val_mul, hmod_smul, mul_nsmul']
      smul_zero := fun _ ↦ nsmul_zero _
      smul_add := fun _ x y ↦ nsmul_add x y _
      add_smul := fun a b w ↦ by change (a + b).val • w = a.val • w + b.val • w; rw [ZMod.val_add, hmod_smul, add_nsmul]
      zero_smul := fun w ↦ by change (0 : ZMod p).val • w = 0; simp }
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  obtain ⟨ℓ, hℓ⟩ := Projective.exists_dual_eq_one (ZMod p) hw₀
  let φ : A →+ ZMod p := ℓ.toAddMonoidHom.comp ((QuotientAddGroup.mk' pQ).comp (QuotientAddGroup.mk' H))
  have hφ_surj : Function.Surjective φ := fun c ↦ by
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk'_surjective pQ w₀
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective H q
    exact ⟨c.val • a, by
      change ℓ ((QuotientAddGroup.mk' pQ) ((QuotientAddGroup.mk' H) (c.val • a))) = c
      rw [map_nsmul, map_nsmul, ha, hq]; change ℓ (c • w₀) = c; rw [ℓ.map_smul, hℓ, smul_eq_mul, mul_one]⟩
  refine ⟨φ.ker, p, hp, fun x hx ↦ ?_, ?_⟩
  · change ℓ (QuotientAddGroup.mk' pQ (QuotientAddGroup.mk' H x)) = 0
    have h0 : QuotientAddGroup.mk' H x = QuotientAddGroup.mk' H 0 :=
      QuotientAddGroup.eq.mpr (by simpa using hx)
    rw [h0, map_zero, map_zero, map_zero]
  · rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv, Nat.card_zmod]

lemma rmLevelIndex_four_le_two_smul (ep : ExtParams P 𝔫 cl)
    (ι : RMLevelIndex (P.t cl) ep.e 4 →+ RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫))
    (hι : (ι : RMLevelIndex (P.t cl) ep.e 4 → RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) =
      rmLevelIndexMap (P.t cl) ep.e 4 (extEvenLevel F 𝔫))
    (t : RMLevelIndex (P.t cl) ep.e 4) :
    ∃ s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫), ι t = (2 : ℕ) • s := by
  let N₂ := extEvenLevel F 𝔫
  have hN₂_ne : N₂ ≠ 0 := extEvenLevel_ne_zero F 𝔫
  have he0 : ep.e ≠ 0 := ne_zero_of_isTotallyPositive ep.he.2.1
  have hdvd : 64 ∣ N₂ := ⟨2 ^ Module.finrank ℚ F * (NumberField.discr F).natAbs * Ideal.absNorm 𝔫.1, by dsimp [N₂, extEvenLevel]; ring⟩
  have h4N₂ : 4 ∣ N₂ := dvd_trans ⟨16, by norm_num⟩ hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hk_ne : (k : F) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 ↦ hN₂_ne (by simp [hk, h0])
  have h4e_le := rmDualIdeal_le_of_dvd (P.t cl) ep.e h4N₂ hN₂_ne
  have hdiv0 : (16 : F)⁻¹ * rmThetaLift (P.t cl) ep.e 4 t.1 ∈ rmDualIdeal0 (P.t cl) ep.e N₂ := by
    have hmem := rmThetaLift_mem (P.t cl) ep.e 4 t.1
    rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hmem ⊢
    obtain ⟨p, hp, hp_eq⟩ := hmem
    refine ⟨((k : 𝓞 F) : F) * p, ?_, ?_⟩
    · simpa [Algebra.smul_def] using Submodule.smul_mem ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) (k : 𝓞 F) hp
    · rw [hp_eq, hk, Nat.cast_mul]; simp only [map_natCast]; field_simp [he0, hk_ne]; ring
  have hdiv1 : (16 : F)⁻¹ * rmDualLift1 (P.t cl) ep.e 4 t.2 ∈ rmDualIdeal1 ep.e N₂ := by
    have hmem : rmDualLift1 (P.t cl) ep.e 4 t.2 ∈
        ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e))⁻¹ *
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) :=
      (Quotient.out t.2 : rmDualIdeal1 ep.e 4).2
    rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hmem
    obtain ⟨d, hd, hd_eq⟩ := hmem
    rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
    refine ⟨((k : 𝓞 F) : F) * d, ?_, ?_⟩
    · exact FractionalIdeal.mem_coeToSubmodule.mp (by
        simpa [Algebra.smul_def] using Submodule.smul_mem
          ((FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
          (k : 𝓞 F) hd)
    · rw [hd_eq, hk, Nat.cast_mul]; simp only [map_natCast]; field_simp [he0, hk_ne]; ring
  let s₀ : RMLevelIndex (P.t cl) ep.e N₂ := (Submodule.Quotient.mk ⟨_, hdiv0⟩, Submodule.Quotient.mk ⟨_, hdiv1⟩)
  refine ⟨(8 : ℕ) • s₀, ?_⟩
  rw [← mul_nsmul', show (2 * 8 : ℕ) = 16 by norm_num, hι]; dsimp only [rmLevelIndexMap]
  ext
  · change (if h : _ then _ else _) = (16 : ℕ) • s₀.1
    split_ifs with h_mem
    · change (Submodule.mkQ _) _ = (16 : ℕ) • (Submodule.mkQ _) _
      rw [← map_nsmul]; congr 1; apply Subtype.ext
      change rmThetaLift (P.t cl) ep.e 4 t.1 = (16 : ℕ) • ((16 : F)⁻¹ * rmThetaLift (P.t cl) ep.e 4 t.1)
      rw [nsmul_eq_mul]; ring
    · exact False.elim (h_mem (h4e_le.1 (rmThetaLift_mem (P.t cl) ep.e 4 t.1)))
  · change (if h : _ then _ else _) = (16 : ℕ) • s₀.2
    split_ifs with h_mem
    · change (Submodule.mkQ _) _ = (16 : ℕ) • (Submodule.mkQ _) _
      rw [← map_nsmul]; congr 1; apply Subtype.ext
      change rmDualLift1 (P.t cl) ep.e 4 t.2 = (16 : ℕ) • ((16 : F)⁻¹ * rmDualLift1 (P.t cl) ep.e 4 t.2)
      rw [nsmul_eq_mul]; ring
    · exact False.elim (h_mem (h4e_le.2 (Quotient.out t.2 : rmDualIdeal1 ep.e 4).2))

lemma rmAutomorphyForm_four_eq (e : F) (τ : HilbertHalfSpace F) :
    (4 : ℕ) • rmAutomorphyForm e 1 τ = rmAutomorphyForm e 4 τ := by
  ext u v
  change (4 : ℕ) • (rmAutomorphyForm e 1 τ u v) = rmAutomorphyForm e 4 τ u v
  rw [nsmul_eq_mul]
  simp only [rmAutomorphyForm_apply, Nat.cast_one, Nat.cast_ofNat]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_; push_cast; ring

lemma rmMultiplier_four_eq (e : F) (τ : HilbertHalfSpace F) :
    rmMultiplier e 1 τ ^ 4 = rmMultiplier e 4 τ := by
  ext z; simp only [Pi.pow_apply, rmMultiplier, ← Complex.exp_natCast_mul, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_; push_cast; ring

lemma exists_nonzero_thetaShift_product (ep : ExtParams P 𝔫 cl) (τ : HilbertHalfSpace F)
    {L₀ : Submodule ℤ (RMComplexSpace F)} [IsFullRankLattice L₀] {ψ₁ : RMComplexSpace F → ℂ}
    (hB₁ : IsAppellHumbert (L := L₀) (rmAutomorphyForm ep.e 1 τ) ψ₁) (u : RMComplexSpace F) :
    ∃ Φ ∈ (rmAutomorphyForm ep.e 4 τ).thetaSpace (L := L₀)
        (fun l ↦ ψ₁ l ^ 4 * (rmAutomorphyForm ep.e 4 τ).riemannPhase l u),
      Φ 0 ≠ 0 := by
  have : IsPosRiemann (rmAutomorphyForm ep.e 1 τ) := rmAutomorphyForm_isPosRiemann ep.he.2.1 one_ne_zero τ
  have : Module.Finite ℂ ((rmAutomorphyForm ep.e 1 τ).thetaSpace (L := L₀) ψ₁) := hB₁.finite_thetaSpace
  have : Nontrivial ((rmAutomorphyForm ep.e 1 τ).thetaSpace (L := L₀) ψ₁) :=
    Module.finrank_pos_iff.mp hB₁.finrank_thetaSpace_pos
  obtain ⟨⟨φ₁, hφ₁_mem⟩, hφ₁_ne⟩ := exists_ne (0 : (rmAutomorphyForm ep.e 1 τ).thetaSpace (L := L₀) ψ₁)
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp (fun h0 ↦ hφ₁_ne (Subtype.ext h0))
  let B₁ : ThetaTori.LatticeForm L₀ := rmAutomorphyForm ep.e 1 τ
  let d : RMComplexSpace F := (1 / 3 : ℂ) • ((4 : ℕ) • u - (4 : ℕ) • p₀)
  let γ : ℂ → RMComplexSpace F := fun t ↦ p₀ + t • d
  let g₁ : ℂ → ℂ := fun t ↦ φ₁ (γ t); let g₂ : ℂ → ℂ := fun t ↦ φ₁ ((4 : ℕ) • u - (3 : ℕ) • γ t)
  have hdiffγ : Differentiable ℂ γ := (differentiable_id.smul_const d).const_add p₀
  have hdiff₁ : Differentiable ℂ g₁ := (differentiable_of_mem_thetaSpace hφ₁_mem).comp hdiffγ
  have hdiff₂ : Differentiable ℂ g₂ := by
    change Differentiable ℂ fun t ↦ φ₁ ((4 : ℕ) • u - (3 : ℕ) • γ t)
    simp_rw [show ∀ w : RMComplexSpace F, (3 : ℕ) • w = (3 : ℂ) • w from fun w ↦ by ext i; simp]
    exact (differentiable_of_mem_thetaSpace hφ₁_mem).comp ((hdiffγ.const_smul (3 : ℂ)).const_sub ((4 : ℕ) • u))
  have hg₁₀ : g₁ 0 ≠ 0 := by simpa [g₁, γ] using hp₀
  have hg₂₁ : g₂ 1 ≠ 0 := by
    have hγ1 : (4 : ℕ) • u - (3 : ℕ) • γ 1 = p₀ := by
      dsimp only [γ, d]
      rw [show (4 : ℕ) • u = (4 : ℂ) • u from by ext i; simp,
        show (4 : ℕ) • p₀ = (4 : ℂ) • p₀ from by ext i; simp,
        show (3 : ℕ) • (p₀ + (1 : ℂ) • ((1 / 3 : ℂ) • ((4 : ℂ) • u - (4 : ℂ) • p₀))) =
          (3 : ℂ) • (p₀ + (1 / 3 : ℂ) • ((4 : ℂ) • u - (4 : ℂ) • p₀)) by ext i; simp; ring]
      rw [smul_add, smul_smul, show (3 : ℂ) * (1 / 3 : ℂ) = 1 by norm_num, one_smul]; module
    change φ₁ ((4 : ℕ) • u - (3 : ℕ) • γ 1) ≠ 0; rwa [hγ1]
  have hex : ∃ t : ℂ, g₁ t ≠ 0 ∧ g₂ t ≠ 0 := by
    by_contra h0; push Not at h0
    have hev : g₁ =ᶠ[𝓝 (1 : ℂ)] 0 := by
      filter_upwards [hdiff₂.continuous.continuousAt.eventually_ne hg₂₁] with t ht
      by_cases h1 : g₁ t = 0; · exact h1
      · exact absurd (h0 t h1) (by simp [ht])
    exact hg₁₀ ((hdiff₁.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ (1 : ℂ)) hev (Set.mem_univ (0 : ℂ)))
  obtain ⟨t, ht1, ht2⟩ := hex
  let v := γ t; let v₀ := (4 : ℕ) • u - (3 : ℕ) • v
  let Φ : RMComplexSpace F → ℂ := B₁.thetaShift v₀ φ₁ * (B₁.thetaShift v φ₁) ^ 3
  have hΦ_mem_raw := thetaSpace.mul (hB₁.thetaShift_mem hφ₁_mem v₀) (thetaSpace.pow (hB₁.thetaShift_mem hφ₁_mem v) 3)
  have hform : B₁ + (3 : ℕ) • B₁ = rmAutomorphyForm ep.e 4 τ :=
    calc B₁ + (3 : ℕ) • B₁ = (1 : ℕ) • B₁ + (3 : ℕ) • B₁ := by rw [one_smul]
      _ = (4 : ℕ) • B₁ := (add_smul 1 3 B₁).symm
      _ = rmAutomorphyForm ep.e 4 τ := rmAutomorphyForm_four_eq ep.e τ
  have hχ_eq : (fun l ↦ ψ₁ l * B₁.riemannPhase l v₀) * (fun l ↦ ψ₁ l * B₁.riemannPhase l v) ^ 3 =
      fun l ↦ ψ₁ l ^ 4 * (rmAutomorphyForm ep.e 4 τ).riemannPhase l u := by
    ext l; simp only [Pi.mul_apply, Pi.pow_apply, RealComplexForm.riemannPhase, coe_fourierChar_eq_exp]
    have hE4 : (rmAutomorphyForm ep.e 4 τ).riemannForm l u = 4 * B₁.riemannForm l u := by
      rw [← rmAutomorphyForm_four_eq]; simp [B₁]
    have hsum : B₁.riemannForm l v₀ + 3 * B₁.riemannForm l v = 4 * B₁.riemannForm l u := by
      dsimp only [v₀]; rw [map_sub, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]; push_cast; ring
    have hpow : (ψ₁ l * Complex.exp (2 * Real.pi * Complex.I * B₁.riemannForm l v₀)) *
          (ψ₁ l * Complex.exp (2 * Real.pi * Complex.I * B₁.riemannForm l v)) ^ 3 =
        ψ₁ l ^ 4 * Complex.exp (2 * Real.pi * Complex.I * (B₁.riemannForm l v₀ + 3 * B₁.riemannForm l v)) := by
      rw [mul_pow, ← Complex.exp_natCast_mul, mul_assoc, mul_left_comm (Complex.exp _), ← mul_assoc,
        ← pow_succ', ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hpow, show (B₁.riemannForm l v₀ : ℂ) + 3 * (B₁.riemannForm l v : ℂ) =
        ((B₁.riemannForm l v₀ + 3 * B₁.riemannForm l v : ℝ) : ℂ) by push_cast; ring, hsum, hE4]
  refine ⟨Φ, by dsimp only [B₁] at hform hχ_eq; rw [hform, hχ_eq] at hΦ_mem_raw; exact hΦ_mem_raw, ?_⟩
  change (Complex.exp (-(B₁ v₀ 0 + B₁ v₀ v₀ / 2)) * φ₁ (0 + v₀)) *
      (Complex.exp (-(B₁ v 0 + B₁ v v / 2)) * φ₁ (0 + v)) ^ 3 ≠ 0
  rw [zero_add, zero_add]
  exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) ht2) (pow_ne_zero 3 (mul_ne_zero (Complex.exp_ne_zero _) ht1))

private lemma periodMap_sub_mem_rmLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (τ : HilbertHalfSpace F)
    {a0 b0 a1 b1 : F} (h0 : a0 - b0 ∈ rmLatIdeal0 (F := F)) (h1 : a1 - b1 ∈ rmLatIdeal1 P) :
    rmPeriodMap τ ![a0, a1] - rmPeriodMap τ ![b0, b1] ∈ rmLattice P τ := by
  rw [← map_sub]; exact ⟨_, TauCeti.HilbertModular.mem_polarizationLattice.mpr ⟨h0, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P ▸ h1⟩, rfl⟩

lemma rmLevelLift_sub_periodMap_mem_rmLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (e : F) (n : ℕ) (τ : HilbertHalfSpace F) (s : RMLevelIndex P e n) :
    rmLevelLift P e n τ s - rmPeriodMap τ ![rmThetaLift P e n s.1, rmDualLift1 P e n s.2] ∈ rmLattice P τ := by
  classical
  have h0 : (if s.1 = 0 then 0 else rmThetaLift P e n s.1) - rmThetaLift P e n s.1 ∈ rmLatIdeal0 (F := F) := by
    split_ifs with h; · rw [zero_sub, neg_mem_iff, h]; exact rmThetaLift_zero_mem_lat P e n
    · simp
  have h1 : (if s.2 = 0 then 0 else rmDualLift1 P e n s.2) - rmDualLift1 P e n s.2 ∈ rmLatIdeal1 P := by
    split_ifs with h
    · rw [zero_sub, neg_mem_iff]
      exact (Submodule.Quotient.mk_eq_zero ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e n))).mp
        (show Submodule.Quotient.mk (Quotient.out s.2) = 0 from (Quotient.out_eq s.2).trans h)
    · simp
  exact periodMap_sub_mem_rmLattice P τ h0 h1

lemma rmLevelLift_add_sub_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (τ : HilbertHalfSpace F) (s₁ s₂ : RMLevelIndex P e n) :
    rmLevelLift P e n τ (s₁ + s₂) - (rmLevelLift P e n τ s₁ + rmLevelLift P e n τ s₂) ∈ rmLattice P τ := by
  have h0 : rmThetaLift P e n (s₁ + s₂).1 - (rmThetaLift P e n s₁.1 + rmThetaLift P e n s₂.1) ∈ rmLatIdeal0 (F := F) :=
    (Submodule.Quotient.eq (rmLatIdeal0.submoduleOf (rmDualIdeal0 P e n))).mp
      ((Quotient.out_eq (s₁ + s₂).1).trans ((Submodule.Quotient.mk_add _).trans
        (congrArg₂ (· + ·) (Quotient.out_eq s₁.1) (Quotient.out_eq s₂.1))).symm)
  have h1 : rmDualLift1 P e n (s₁ + s₂).2 - (rmDualLift1 P e n s₁.2 + rmDualLift1 P e n s₂.2) ∈ rmLatIdeal1 P :=
    (Submodule.Quotient.eq ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e n))).mp
      ((Quotient.out_eq (s₁ + s₂).2).trans ((Submodule.Quotient.mk_add _).trans
        (congrArg₂ (· + ·) (Quotient.out_eq s₁.2) (Quotient.out_eq s₂.2))).symm)
  have hpm := periodMap_sub_mem_rmLattice P τ h0 h1
  rw [show ![rmThetaLift P e n s₁.1 + rmThetaLift P e n s₂.1, rmDualLift1 P e n s₁.2 + rmDualLift1 P e n s₂.2] =
      ![rmThetaLift P e n s₁.1, rmDualLift1 P e n s₁.2] + ![rmThetaLift P e n s₂.1, rmDualLift1 P e n s₂.2] from
    funext fun i ↦ by fin_cases i <;> rfl, map_add] at hpm
  have h := add_mem (rmLevelLift_sub_periodMap_mem_rmLattice P e n τ (s₁ + s₂))
    (sub_mem hpm (add_mem (rmLevelLift_sub_periodMap_mem_rmLattice P e n τ s₁)
      (rmLevelLift_sub_periodMap_mem_rmLattice P e n τ s₂)))
  convert h using 1; abel

lemma rmLevelLift_four_iota_sub_mem (ep : ExtParams P 𝔫 cl) (τ : HilbertHalfSpace F)
    {ι : RMLevelIndex (P.t cl) ep.e 4 →+ RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)}
    (hι : (ι : RMLevelIndex (P.t cl) ep.e 4 → RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) =
      rmLevelIndexMap (P.t cl) ep.e 4 (extEvenLevel F 𝔫))
    (t : RMLevelIndex (P.t cl) ep.e 4) :
    rmLevelLift (P.t cl) ep.e (extEvenLevel F 𝔫) τ (ι t) - rmLevelLift (P.t cl) ep.e 4 τ t ∈ rmLattice (P.t cl) τ := by
  let N₂ := extEvenLevel F 𝔫
  have h4N₂ : 4 ∣ N₂ := ⟨16 * 2 ^ Module.finrank ℚ F * (NumberField.discr F).natAbs * Ideal.absNorm 𝔫.1,
    by dsimp [N₂, extEvenLevel]; ring⟩
  have hle := rmDualIdeal_le_of_dvd (P.t cl) ep.e h4N₂ (extEvenLevel_ne_zero F 𝔫)
  have h0 : rmThetaLift (P.t cl) ep.e N₂ (ι t).1 - rmThetaLift (P.t cl) ep.e 4 t.1 ∈ rmLatIdeal0 (F := F) := by
    rw [hι, rmLevelIndexMap]; change rmThetaLift (P.t cl) ep.e N₂ (if h : _ then _ else _) - _ ∈ _
    split_ifs with h_mem
    · exact (Submodule.Quotient.eq (rmLatIdeal0.submoduleOf (rmDualIdeal0 (P.t cl) ep.e N₂))).mp (Quotient.out_eq' _)
    · exact False.elim (h_mem (hle.1 (rmThetaLift_mem (P.t cl) ep.e 4 t.1)))
  have h1 : rmDualLift1 (P.t cl) ep.e N₂ (ι t).2 - rmDualLift1 (P.t cl) ep.e 4 t.2 ∈ rmLatIdeal1 (P.t cl) := by
    rw [hι, rmLevelIndexMap]; change rmDualLift1 (P.t cl) ep.e N₂ (if h : _ then _ else _) - _ ∈ _
    split_ifs with h_mem
    · exact (Submodule.Quotient.eq ((rmLatIdeal1 (P.t cl)).submoduleOf (rmDualIdeal1 ep.e N₂))).mp (Quotient.out_eq' _)
    · exact False.elim (h_mem (hle.2 (Quotient.out t.2 : rmDualIdeal1 ep.e 4).2))
  have h := sub_mem (add_mem (rmLevelLift_sub_periodMap_mem_rmLattice (P.t cl) ep.e N₂ τ (ι t))
    (periodMap_sub_mem_rmLattice (P.t cl) τ h0 h1)) (rmLevelLift_sub_periodMap_mem_rmLattice (P.t cl) ep.e 4 τ t)
  convert h using 1; abel

lemma exists_rmLevelLift_sub_mem_dualLattice (ep : ExtParams P 𝔫 cl) (τ : HilbertHalfSpace F)
    {a : RMComplexSpace F} (ha : a ∈ (rmAutomorphyForm ep.e 4 τ).dualLattice (L := rmLattice (P.t cl) τ)) :
    ∃ t : RMLevelIndex (P.t cl) ep.e 4, a - rmLevelLift (P.t cl) ep.e 4 τ t ∈ rmLattice (P.t cl) τ := by
  have := rmLattice_discrete (P.t cl) τ; have := rmLattice_isZLattice (P.t cl) τ
  have hAH := rmIsAppellHumbert (P.t cl) ep.he.1 4 τ
  have : IsPosRiemann (rmAutomorphyForm ep.e 4 τ) := rmAutomorphyForm_isPosRiemann ep.he.2.1 (by norm_num) τ
  obtain ⟨N, hN, hNL⟩ := hAH.exists_nsmul_mem_of_mem_dualLattice
  obtain ⟨y, _, hy⟩ := hNL a ha
  have hx_eq : (N : ℝ) • rmPeriodMap τ ((N : F)⁻¹ • y) = (N : ℝ) • a := by
    rw [Nat.cast_smul_eq_nsmul ℝ N a, ← hy, Nat.cast_smul_eq_nsmul ℝ N, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul F N, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN), one_smul]
  have ha_eq : rmPeriodMap τ ((N : F)⁻¹ • y) = a := (smul_right_inj (Nat.cast_ne_zero.mpr hN)).mp hx_eq
  have hmem := (mem_rmDualLattice_periodMap_iff (P.t cl) (ne_zero_of_isTotallyPositive ep.he.2.1)
    (by norm_num) τ ((N : F)⁻¹ • y)).mp (ha_eq.symm ▸ ha)
  let t : RMLevelIndex (P.t cl) ep.e 4 := (Submodule.Quotient.mk ⟨_, hmem.1⟩, Submodule.Quotient.mk ⟨_, hmem.2⟩)
  refine ⟨t, ?_⟩
  have h0 : ((N : F)⁻¹ • y) 0 - rmThetaLift (P.t cl) ep.e 4 t.1 ∈ rmLatIdeal0 (F := F) :=
    (Submodule.Quotient.eq (rmLatIdeal0.submoduleOf (rmDualIdeal0 (P.t cl) ep.e 4))).mp (Quotient.out_eq t.1).symm
  have h1 : ((N : F)⁻¹ • y) 1 - rmDualLift1 (P.t cl) ep.e 4 t.2 ∈ rmLatIdeal1 (P.t cl) :=
    (Submodule.Quotient.eq ((rmLatIdeal1 (P.t cl)).submoduleOf (rmDualIdeal1 ep.e 4))).mp (Quotient.out_eq t.2).symm
  have hpm := periodMap_sub_mem_rmLattice (P.t cl) τ h0 h1
  rw [show ![((N : F)⁻¹ • y) 0, ((N : F)⁻¹ • y) 1] = (N : F)⁻¹ • y from funext fun i ↦ by fin_cases i <;> rfl,
    ha_eq] at hpm
  have hdiff := sub_mem hpm (rmLevelLift_sub_periodMap_mem_rmLattice (P.t cl) ep.e 4 τ t)
  convert hdiff using 1; abel

omit [NumberField.IsTotallyReal F] in
lemma thetaShift_add_mem_lattice_apply_eq_zero {L₀ : Submodule ℤ (RMComplexSpace F)}
    {B : ThetaTori.LatticeForm L₀} {χ f : RMComplexSpace F → ℂ} (hf : f ∈ B.thetaSpace χ)
    {u v : RMComplexSpace F} (huv : u - v ∈ L₀) (hv : f v = 0) : f u = 0 := by
  have h := apply_add_of_mem_thetaSpace hf huv v; rwa [add_sub_cancel, hv, mul_zero] at h

lemma case1_coset_impossible (ep : ExtParams P 𝔫 cl) (τ : HilbertHalfSpace F)
    {s₀ : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)}
    {M : AddSubgroup (RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫))} (hM : M < ⊤)
    (ι : RMLevelIndex (P.t cl) ep.e 4 →+ RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫))
    (hι : (ι : RMLevelIndex (P.t cl) ep.e 4 → RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) =
      rmLevelIndexMap (P.t cl) ep.e 4 (extEvenLevel F 𝔫))
    (hιM : ι.range ≤ M)
    (hzero : ∀ s, s - s₀ ∉ M → rmThetaCoord (P.t cl) ep.e 4 τ 0
      (rmLevelLift (P.t cl) ep.e (extEvenLevel F 𝔫) τ s) = 0) : False := by
  have := rmLattice_discrete (P.t cl) τ; have := rmLattice_isZLattice (P.t cl) τ
  have hB₄ := rmIsAppellHumbert (P.t cl) ep.he.1 4 τ
  have hB₁ := rmIsAppellHumbert (P.t cl) ep.he.1 1 τ
  have : IsPosRiemann (rmAutomorphyForm ep.e 4 τ) := rmAutomorphyForm_isPosRiemann ep.he.2.1 (by norm_num) τ
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ ∉ M := by
    have hne : M ≠ ⊤ := hM.ne; rw [ne_eq, AddSubgroup.eq_top_iff'] at hne; push Not at hne; exact hne
  let s₂ := s₀ + s₁; let z₂ := rmLevelLift (P.t cl) ep.e (extEvenLevel F 𝔫) τ s₂
  let B₄ : ThetaTori.LatticeForm (rmLattice (P.t cl) τ) := rmAutomorphyForm ep.e 4 τ
  let χ' : RMComplexSpace F → ℂ := fun l ↦ rmMultiplier ep.e 4 τ l * B₄.riemannPhase l z₂
  let f := B₄.thetaShift z₂ (rmThetaCoord (P.t cl) ep.e 4 τ 0)
  have hθ0 := rmThetaCoord_mem_rmThetaSpace (P.t cl) ep.he.1 ep.he.2.1 (n := 4) (by norm_num) τ 0
  have hf_mem : f ∈ B₄.thetaSpace χ' := hB₄.thetaShift_mem hθ0 z₂
  have hf_ne : f ≠ 0 := fun h0 ↦ rmThetaCoord_ne_zero (P.t cl) ep.he.2.1 (n := 4) (by norm_num) τ 0 <| by
    ext z; have hz := congrFun h0 (z - z₂)
    change Complex.exp (-(B₄ z₂ (z - z₂) + B₄ z₂ z₂ / 2)) * rmThetaCoord (P.t cl) ep.e 4 τ 0 ((z - z₂) + z₂) = 0 at hz
    rw [sub_add_cancel] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Complex.exp_ne_zero (-(B₄ z₂ (z - z₂) + B₄ z₂ z₂ / 2)))
  let S : Submodule ℂ (RMComplexSpace F → ℂ) :=
    { carrier := {φ | φ 0 = 0}, add_mem' := fun ha hb ↦ by simp_all, zero_mem' := rfl, smul_mem' := fun _ _ ha ↦ by simp_all }
  have hS : ∀ a ∈ B₄.dualLattice, B₄.thetaShift a f ∈ S := fun a ha ↦ by
    obtain ⟨t, ht⟩ := exists_rmLevelLift_sub_mem_dualLattice ep τ ha
    have ht_not : s₂ + ι t - s₀ ∉ M := fun hm ↦ hs₁ <| by
      simpa using M.sub_mem (show s₁ + ι t ∈ M by convert hm using 1; dsimp [s₂]; abel) (hιM ⟨t, rfl⟩)
    have hdiff : z₂ + a - rmLevelLift (P.t cl) ep.e (extEvenLevel F 𝔫) τ (s₂ + ι t) ∈ rmLattice (P.t cl) τ := by
      convert sub_mem (sub_mem ht (rmLevelLift_four_iota_sub_mem ep τ hι t))
        (rmLevelLift_add_sub_mem (P.t cl) ep.e (extEvenLevel F 𝔫) τ s₂ (ι t)) using 1; abel
    have hf_zero := thetaShift_add_mem_lattice_apply_eq_zero hθ0 hdiff (hzero (s₂ + ι t) ht_not)
    change B₄.thetaShift a f 0 = 0
    dsimp only [f]; rw [thetaShift_apply_apply, thetaShift_apply_apply, zero_add, add_comm a z₂, hf_zero, mul_zero, mul_zero]
  have hle := IsAppellHumbert.thetaSpace_le_of_thetaShift_mem hf_mem hf_ne S hS
  obtain ⟨Φ, hΦ_mem, hΦ_ne⟩ := exists_nonzero_thetaShift_product ep τ hB₁ z₂
  rw [show (fun l ↦ rmMultiplier ep.e 1 τ l ^ 4 * (rmAutomorphyForm ep.e 4 τ).riemannPhase l z₂) = χ' from
    funext fun l ↦ by rw [← Pi.pow_apply, rmMultiplier_four_eq]] at hΦ_mem
  exact hΦ_ne (hle hΦ_mem)
end CosetNonvanishing
end Lib.HilbertModularForms.Silliman.Rationality.Discharge
