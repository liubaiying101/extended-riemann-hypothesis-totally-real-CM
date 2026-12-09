module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtNullClosure
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaCosetNonvanishing
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaDualKer
import Lib.HilbertModularForms.Geometry.Engine.RMThetaBasis
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaCosetExt
import Lib.Shimura.ComplexTheta.DimensionFormula
import Mathlib.Algebra.Order.Star.Int
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower
import TauCeti.RingTheory.RegularLocalRing.RegularAlgebraMap.Basic

/-!
# Main Non-Coset Vanishing Theorem for Extended Level-`N₂` Theta-Nulls (`ThetaCosetNonvanishingMain`)

Proves Case 2 (`¬ ι.range ≤ M`) and packages `not_subset_properCoset_rmThetaAb_four`: for any
proper subgroup `H < T_ev` and basepoint `s₀`, there exists `s` outside `s₀ + H` with
`rmThetaAb ep.e N₂ τ s ^ 4 ≠ 0`.
-/

@[expose] public section
noncomputable section
open Complex Filter Module NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
open scoped Classical nonZeroDivisors NumberField Real Topology
namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge
section CosetNonvanishingMain

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

private lemma riemannPhase_four_eq (e : F) (τ : HilbertHalfSpace F) (l u : RMComplexSpace F) :
    (rmAutomorphyForm e 1 τ).riemannPhase l u ^ 4 = (rmAutomorphyForm e 4 τ).riemannPhase l u := by
  have hE4 : (rmAutomorphyForm e 4 τ).riemannForm l u =
      4 * (rmAutomorphyForm e 1 τ).riemannForm l u := by
    rw [← rmAutomorphyForm_four_eq e τ]; simp
  simp only [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, ← Complex.exp_natCast_mul, hE4]
  congr 1; push_cast; ring

private lemma riemannForm_four_eq (e : F) (τ : HilbertHalfSpace F) (u v : RMComplexSpace F) :
    (rmAutomorphyForm e 4 τ).riemannForm u v = 4 * (rmAutomorphyForm e 1 τ).riemannForm u v := by
  rw [← rmAutomorphyForm_four_eq e τ]; simp

private lemma case2_coset_impossible (ep : ExtParams P 𝔫 cl) (τ : HilbertHalfSpace F)
    {s₀ : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)}
    {M : AddSubgroup (RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫))} {p : ℕ}
    (hp : Nat.Prime p) (hp2 : 2 < p)
    (hMcard : Nat.card (RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫) ⧸ M) = p)
    (ι : RMLevelIndex (P.t cl) ep.e 4 →+ RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫))
    (hι : (ι : RMLevelIndex (P.t cl) ep.e 4 → RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) =
      rmLevelIndexMap (P.t cl) ep.e 4 (extEvenLevel F 𝔫))
    (hιM : ¬ ι.range ≤ M)
    (hzero : ∀ s, s - s₀ ∉ M → rmThetaCoord (P.t cl) ep.e 4 τ 0
      (rmLevelLift (P.t cl) ep.e (extEvenLevel F 𝔫) τ s) = 0) : False := by
  classical
  let N₂ := extEvenLevel F 𝔫
  let G := RMLevelIndex (P.t cl) ep.e 4
  let L := rmLattice (P.t cl) τ
  let B₁ : ThetaTori.LatticeForm L := rmAutomorphyForm ep.e 1 τ
  let B₄ : ThetaTori.LatticeForm L := rmAutomorphyForm ep.e 4 τ
  let z_4 := rmLevelLift (P.t cl) ep.e 4 τ
  have : Finite G := finite_rmLevelIndex (P.t cl) ep.he (by norm_num)
  have : Finite (RMLevelIndex (P.t cl) ep.e N₂) :=
    finite_rmLevelIndex (P.t cl) ep.he (extEvenLevel_ne_zero F 𝔫)
  have := rmLattice_discrete (P.t cl) τ; have := rmLattice_isZLattice (P.t cl) τ
  have hB₁ := rmIsAppellHumbert (P.t cl) ep.he.1 1 τ
  have hB₄ := rmIsAppellHumbert (P.t cl) ep.he.1 4 τ
  have : IsPosRiemann B₁ := rmAutomorphyForm_isPosRiemann ep.he.2.1 (by norm_num) τ
  have : IsPosRiemann B₄ := rmAutomorphyForm_isPosRiemann ep.he.2.1 (by norm_num) τ
  let M₄ : AddSubgroup G := M.comap ι
  have hM4_lt : M₄ < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
    hιM (fun _ ⟨x, hx⟩ ↦ hx ▸ (htop ▸ trivial : x ∈ M₄))
  have hM4_card : Nat.card (G ⧸ M₄) = p := by
    let qMap : (G ⧸ M₄) →+ (RMLevelIndex (P.t cl) ep.e N₂ ⧸ M) :=
      QuotientAddGroup.lift M₄ ((QuotientAddGroup.mk' M).comp ι) fun x hx ↦ by
        rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
          QuotientAddGroup.eq_zero_iff]
        exact hx
    have hq_inj : Function.Injective qMap := (injective_iff_map_eq_zero qMap).mpr fun a ha ↦ by
      induction a using QuotientAddGroup.induction_on with | _ x =>
      change QuotientAddGroup.mk (ι x) = 0 at ha
      rw [QuotientAddGroup.eq_zero_iff] at ha ⊢
      exact ha
    have hdvd : Nat.card (G ⧸ M₄) ∣ p := by
      rw [← hMcard]
      let _ : Finite (G ⧸ M₄) := inferInstance
      let _ : Finite (RMLevelIndex (P.t cl) ep.e N₂ ⧸ M) := inferInstance
      rw [Nat.card_congr (AddMonoidHom.ofInjective hq_inj).toEquiv]
      exact ⟨qMap.range.index, (AddSubgroup.card_mul_index qMap.range).symm⟩
    have : Nontrivial (G ⧸ M₄) := QuotientAddGroup.nontrivial_iff.mpr hM4_lt.ne
    have hgt : 1 < Nat.card (G ⧸ M₄) := Finite.one_lt_card
    exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hgt.ne'
  obtain ⟨u₀, _, hpu₀, hu₀_mem, _, hord, hz_B1, hphase⟩ :=
    exists_dual_ker_of_prime_index ep τ hp hp2 hM4_card
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : G, v₀ ∉ M₄ := by
    have hne := hM4_lt.ne; rw [ne_eq, AddSubgroup.eq_top_iff'] at hne; push Not at hne; exact hne
  let z₀ := rmLevelLift (P.t cl) ep.e N₂ τ s₀
  let χ' : RMComplexSpace F → ℂ := fun l ↦ rmMultiplier ep.e 4 τ l * B₄.riemannPhase l z₀
  let χ₁' : RMComplexSpace F → ℂ := fun l ↦ rmMultiplier ep.e 1 τ l * B₁.riemannPhase l (z₀ - z_4 v₀)
  have hχ' : IsAppellHumbert (L := L) B₄ χ' := hB₄.mul_riemannPhase z₀
  have hχ₁' : IsAppellHumbert (L := L) B₁ χ₁' := hB₁.mul_riemannPhase (z₀ - z_4 v₀)
  let S_van : Submodule ℂ (RMComplexSpace F → ℂ) :=
    { carrier := {g | ∀ t ∉ M₄, g (z_4 t) = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun ha hb t ht ↦ by simp [ha t ht, hb t ht]
      smul_mem' := fun c _ ha t ht ↦ by simp [ha t ht] }
  let W : Submodule ℂ (RMComplexSpace F → ℂ) := B₄.thetaSpace χ' ⊓ S_van
  have hθ0 := rmThetaCoord_mem_rmThetaSpace (P.t cl) ep.he.1 ep.he.2.1 (n := 4) (by norm_num) τ 0
  let f₀ := B₄.thetaShift z₀ (rmThetaCoord (P.t cl) ep.e 4 τ 0)
  have hf₀_mem : f₀ ∈ W := ⟨hB₄.thetaShift_mem hθ0 z₀, fun t ht ↦ by
    have htM : s₀ + ι t - s₀ ∉ M := fun hm ↦ ht (by simpa [M₄] using hm)
    have hdiff : z_4 t + z₀ - rmLevelLift (P.t cl) ep.e N₂ τ (s₀ + ι t) ∈ L := by
      have h1 := neg_mem_iff.mpr (rmLevelLift_four_iota_sub_mem ep τ hι t)
      have h2 := rmLevelLift_add_sub_mem (P.t cl) ep.e N₂ τ s₀ (ι t)
      convert sub_mem h1 h2 using 1; abel
    have h0 := thetaShift_add_mem_lattice_apply_eq_zero hθ0 hdiff (hzero (s₀ + ι t) htM)
    change Complex.exp (-(B₄ z₀ (z_4 t) + B₄ z₀ z₀ / 2)) *
        rmThetaCoord (P.t cl) ep.e 4 τ 0 (z_4 t + z₀) = 0
    rw [h0, mul_zero]⟩
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦
    rmThetaCoord_ne_zero (P.t cl) ep.he.2.1 (n := 4) (by norm_num) τ 0 <| by
      ext z; have hz := congrFun h0 (z - z₀)
      change Complex.exp (-(B₄ z₀ (z - z₀) + B₄ z₀ z₀ / 2)) *
        rmThetaCoord (P.t cl) ep.e 4 τ 0 ((z - z₀) + z₀) = 0 at hz
      rw [sub_add_cancel] at hz
      exact (mul_eq_zero.mp hz).resolve_left (Complex.exp_ne_zero _)
  have hz4u₀_dual : z_4 u₀ ∈ B₄.dualLattice := rmLevelLift_mem_rmDualLattice (P.t cl) ep.he (by norm_num) τ u₀
  have hshift_W : ∀ g ∈ W, B₄.thetaShift (z_4 u₀) g ∈ W := fun g ⟨hg1, hg2⟩ ↦
    ⟨hχ'.thetaShift_mem_of_mem_dualLattice hz4u₀_dual hg1, fun t ht ↦ by
      have htu : t + u₀ ∉ M₄ := fun hm ↦ ht <| by simpa using M₄.sub_mem hm hu₀_mem
      have hdiff : z_4 t + z_4 u₀ - z_4 (t + u₀) ∈ L :=
        neg_mem_iff.mp (by simpa [sub_eq_add_neg, add_comm] using rmLevelLift_add_sub_mem (P.t cl) ep.e 4 τ t u₀)
      have hg0 := thetaShift_add_mem_lattice_apply_eq_zero hg1 hdiff (hg2 (t + u₀) htu)
      change Complex.exp (-(B₄ (z_4 u₀) (z_4 t) + B₄ (z_4 u₀) (z_4 u₀) / 2)) * g (z_4 t + z_4 u₀) = 0
      rw [hg0, mul_zero]⟩
  let T : Module.End ℂ W := (B₄.thetaShift (z_4 u₀)).restrict hshift_W
  have : Module.Finite ℂ (B₄.thetaSpace χ') := hχ'.finite_thetaSpace
  let W_sub : Submodule ℂ (B₄.thetaSpace χ') :=
    (S_van.comap (B₄.thetaSpace χ').subtype)
  have hW_fin : Module.Finite ℂ W := by
    let e : W ≃ₗ[ℂ] W_sub :=
      { toFun := fun g ↦ ⟨⟨g.1, g.2.1⟩, g.2.2⟩
        invFun := fun g ↦ ⟨g.1.1, g.1.2, g.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Module.Finite.equiv e.symm
  have hW_nontriv : Nontrivial W := ⟨⟨⟨f₀, hf₀_mem⟩, 0, fun h ↦ hf₀_ne (congrArg Subtype.val h)⟩⟩
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue T
  obtain ⟨g₀, hg₀_eig, hg₀_ne⟩ := hlam.exists_hasEigenvector
  have hg₀_fun_ne : (g₀ : RMComplexSpace F → ℂ) ≠ 0 := fun h0 ↦ hg₀_ne (Subtype.ext h0)
  have hg₀_shift : B₄.thetaShift (z_4 u₀) g₀.1 = lam • g₀.1 :=
    congrArg (fun x : W ↦ x.1) (Module.End.mem_eigenspace_iff.mp hg₀_eig)
  have hpu₀_L : (p : ℕ) • z_4 u₀ ∈ L := by
    have h := rmLevelLift_nsmul_sub_mem (P.t cl) ep.e 4 τ p u₀
    rw [hpu₀, rmLevelLift_zero, zero_sub, neg_mem_iff] at h; exact h
  let m₀ : RMComplexSpace F := (p : ℕ) • z_4 u₀
  have hpow_shift (k : ℕ) : B₄.thetaShift (k • z_4 u₀) g₀.1 = lam ^ k • g₀.1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hcomp := hχ'.thetaShift_thetaShift (z_4 u₀) (k • z_4 u₀) (f := g₀.1)
      have hrf : B₄.riemannForm (z_4 u₀) (k • z_4 u₀) = 0 := by
        rw [map_nsmul, riemannForm_self_zero, smul_zero]
      rw [hrf, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, ← succ_nsmul'] at hcomp
      rw [← hcomp, ih, map_smul, hg₀_shift, smul_smul, ← pow_succ]
  have hlam_pow : lam ^ p = χ' m₀ := by
    have h1 : B₄.thetaShift m₀ g₀.1 = lam ^ p • g₀.1 := hpow_shift p
    rw [thetaShift_of_mem g₀.2.1 hpu₀_L] at h1
    exact smul_left_injective ℂ hg₀_fun_ne h1.symm
  have hlam_norm : ‖lam‖ = 1 := by
    have hp_ne : p ≠ 0 := hp.ne_zero
    have hnorm_p : ‖lam‖ ^ p = 1 := by
      rw [← norm_pow, hlam_pow, hχ'.norm_eq_one m₀ hpu₀_L]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg lam) hp_ne).mp hnorm_p
  let L' : Submodule ℤ (RMComplexSpace F) := L ⊔ Submodule.span ℤ {z_4 u₀}
  have hL'_le_B1 : L' ≤ B₁.dualLattice (L := L) :=
    sup_le hB₁.le_dualLattice (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz_B1))
  have hL'_le_B4 : L' ≤ B₄.dualLattice (L := L) :=
    sup_le hB₄.le_dualLattice (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz4u₀_dual))
  have : DiscreteTopology L' := discreteTopology_of_le_dualLattice hL'_le_B4
  have : IsZLattice ℝ L' := isZLattice_of_le_dualLattice le_sup_left
  let ψ₄ : RMComplexSpace F → ℂ := adjoinChar L B₄ χ' (z_4 u₀) lam
  have hψ₄ : IsAppellHumbert (L := L') B₄ ψ₄ :=
    isAppellHumbert_adjoinChar hχ' hz4u₀_dual hp.ne_zero hpu₀_L hord hlam_norm hlam_pow
  have hg₀_L' : g₀.1 ∈ B₄.thetaSpace (L := L') ψ₄ := by
    refine ⟨differentiable_of_mem_thetaSpace g₀.2.1, fun x hx z ↦ ?_⟩
    obtain ⟨l, hl, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hk_shift : B₄.thetaShift (k • z_4 u₀) g₀.1 = lam ^ k • g₀.1 := by
      have hz_inv : B₄.thetaShift (-z_4 u₀) g₀.1 = lam⁻¹ • g₀.1 := by
        have hcomp := hχ'.thetaShift_thetaShift (-z_4 u₀) (z_4 u₀) (f := g₀.1)
        have hrf : B₄.riemannForm (-z_4 u₀) (z_4 u₀) = 0 := by
          rw [map_neg, LinearMap.neg_apply, riemannForm_self_zero, neg_zero]
        rw [hrf, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, neg_add_cancel,
          thetaShift_zero] at hcomp
        have hlne : lam ≠ 0 := norm_ne_zero_iff.mp (by simp [hlam_norm])
        calc B₄.thetaShift (-z_4 u₀) g₀.1
            = lam⁻¹ • (lam • B₄.thetaShift (-z_4 u₀) g₀.1) := by rw [smul_smul, inv_mul_cancel₀ hlne, one_smul]
          _ = lam⁻¹ • B₄.thetaShift (-z_4 u₀) (B₄.thetaShift (z_4 u₀) g₀.1) := by
              rw [hg₀_shift, map_smul]
          _ = lam⁻¹ • g₀.1 := by rw [hcomp]
      cases k with
      | ofNat n => simpa using hpow_shift n
      | negSucc n =>
        have hpow_neg (m : ℕ) : B₄.thetaShift (-(m • z_4 u₀)) g₀.1 = (lam⁻¹) ^ m • g₀.1 := by
          induction m with
          | zero => simp
          | succ m ihm =>
            have hcomp := hχ'.thetaShift_thetaShift (-z_4 u₀) (-(m • z_4 u₀)) (f := g₀.1)
            have hrf : B₄.riemannForm (-z_4 u₀) (-(m • z_4 u₀)) = 0 := by
              rw [map_neg, map_neg, map_nsmul]; simp
            rw [hrf, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
              show -z_4 u₀ + -(m • z_4 u₀) = -((m + 1) • z_4 u₀) from by rw [succ_nsmul]; abel] at hcomp
            rw [← hcomp, ihm, map_smul, hz_inv, smul_smul, ← pow_succ]
        rw [Int.negSucc_eq, neg_smul, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) from by push_cast; rfl,
          natCast_zsmul, zpow_neg, zpow_natCast, ← inv_pow]; exact hpow_neg (n + 1)
    have hcomp := hχ'.thetaShift_thetaShift l (k • z_4 u₀) (f := g₀.1)
    have hsw := New.riemannForm_swap (B := B₄) l (k • z_4 u₀)
    have h_mul : B₄.thetaShift (l + k • z_4 u₀) g₀.1 = ψ₄ (l + k • z_4 u₀) • g₀.1 := by
      have hexp_inv : Complex.exp (-(Real.pi * Complex.I * B₄.riemannForm l (k • z_4 u₀))) *
          Complex.exp (Real.pi * Complex.I * B₄.riemannForm l (k • z_4 u₀)) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      calc B₄.thetaShift (l + k • z_4 u₀) g₀.1
          = Complex.exp (-(Real.pi * Complex.I * B₄.riemannForm l (k • z_4 u₀))) •
              (Complex.exp (Real.pi * Complex.I * B₄.riemannForm l (k • z_4 u₀)) •
                B₄.thetaShift (l + k • z_4 u₀) g₀.1) := by
            rw [smul_smul, hexp_inv, one_smul]
        _ = Complex.exp (-(Real.pi * Complex.I * B₄.riemannForm l (k • z_4 u₀))) •
              B₄.thetaShift l (B₄.thetaShift (k • z_4 u₀) g₀.1) := by rw [← hcomp]
        _ = (Complex.exp (-(Real.pi * Complex.I * B₄.riemannForm l (k • z_4 u₀))) *
              (χ' l * lam ^ k)) • g₀.1 := by
            rw [hk_shift, LinearMap.map_smul, thetaShift_of_mem g₀.2.1 hl, smul_smul, smul_smul]
            congr 1; ring
        _ = ψ₄ (l + k • z_4 u₀) • g₀.1 := by
            dsimp only [ψ₄]
            rw [adjoinChar_apply_add_zsmul hχ' hp.ne_zero hpu₀_L hord hlam_pow hl k, hsw,
              Complex.ofReal_neg, mul_neg]; congr 1; ring
    have hz_eq := congrFun h_mul z
    rw [thetaShift_apply_apply, Complex.exp_neg, inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)] at hz_eq
    simpa [mul_left_comm, mul_assoc] using hz_eq
  have hB₄_L' : B₄.thetaSpace (L := L') ψ₄ ≤ S_van := by
    refine hψ₄.thetaSpace_le_of_thetaShift_mem hg₀_L' hg₀_fun_ne S_van fun a ha ↦ ?_
    have ha4 : a ∈ B₄.dualLattice (L := L) := fun l hl ↦ ha l (Submodule.mem_sup_left hl)
    obtain ⟨t, ht⟩ := exists_rmLevelLift_sub_mem_dualLattice ep τ ha4
    obtain ⟨k, hk⟩ := ha (z_4 u₀) (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    have hphase_1 : B₄.riemannPhase (z_4 u₀) (z_4 t) = 1 := by
      obtain ⟨c, hc⟩ := hz4u₀_dual _ ht
      have hsw := New.riemannForm_swap (B := B₄) a (z_4 u₀)
      have hrf : B₄.riemannForm (z_4 u₀) (z_4 t) = ((-k - c : ℤ) : ℝ) := by
        rw [show z_4 t = a - (a - z_4 t) by abel, map_sub, hsw, hk, hc]; push_cast; ring
      rw [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, hrf]
      simpa [mul_comm (2 * Real.pi * Complex.I)] using Complex.exp_int_mul_two_pi_mul_I (-k - c)
    have ht_mem : t ∈ M₄ := by_contra fun hn ↦ hphase t hn hphase_1
    intro v hv
    have hvt : v + t ∉ M₄ := fun hm ↦ hv <| by simpa using M₄.sub_mem hm ht_mem
    have hdiff : z_4 v + a - z_4 (v + t) ∈ L := by
      have h1 := rmLevelLift_add_sub_mem (P.t cl) ep.e 4 τ v t
      convert add_mem (neg_mem_iff.mpr h1) ht using 1; abel
    have hg0 := thetaShift_add_mem_lattice_apply_eq_zero g₀.2.1 hdiff (g₀.2.2 (v + t) hvt)
    change Complex.exp (-(B₄ a (z_4 v) + B₄ a a / 2)) * g₀.1 (z_4 v + a) = 0
    rw [hg0, mul_zero]
  let lam' : ℂ := B₄.riemannPhase (z_4 u₀) (-z_4 v₀) * lam
  have hlam'_norm : ‖lam'‖ = 1 := by
    simp [lam', hlam_norm, RealComplexForm.riemannPhase, Complex.norm_exp]
  have hlam'_pow : lam' ^ p = χ₁' m₀ ^ 4 := by
    have hp4 : B₄.riemannPhase (z_4 u₀) (-z_4 v₀) ^ p = B₄.riemannPhase m₀ (-z_4 v₀) := by
      simp only [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, ← Complex.exp_natCast_mul]
      congr 1; dsimp only [m₀]
      rw [← Nat.cast_smul_eq_nsmul ℝ p (z_4 u₀), map_smul, LinearMap.smul_apply, smul_eq_mul]
      push_cast; ring
    have hχ₁_4 : χ₁' m₀ ^ 4 = χ' m₀ * B₄.riemannPhase m₀ (-z_4 v₀) := by
      dsimp only [χ₁', χ', B₄]; rw [mul_pow, ← Pi.pow_apply, rmMultiplier_four_eq, riemannPhase_four_eq,
        mul_assoc]; congr 1
      simp only [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, ← Complex.exp_add]
      congr 1; simp only [map_sub, map_neg]; push_cast; ring
    rw [mul_pow, hp4, hlam_pow, hχ₁_4, mul_comm]
  have hcop4 : IsCoprime (4 : ℤ) p := Nat.isCoprime_iff_coprime.mpr
    (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
      have hle := Nat.le_of_dvd (by norm_num) (Nat.Prime.dvd_of_dvd_pow hp
        (show p ∣ 2 ^ 2 from by simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hd))
      omega))
  obtain ⟨a, b, hab⟩ := hcop4
  let μ₁ : ℂ := χ₁' m₀ ^ b * lam' ^ a
  have hμ₁_norm : ‖μ₁‖ = 1 := by
    simp [μ₁, norm_zpow, hχ₁'.norm_eq_one m₀ hpu₀_L, hlam'_norm]
  have hμ₁_ne : μ₁ ≠ 0 := norm_ne_zero_iff.mp (by simp [hμ₁_norm])
  have hχ₁_ne : χ₁' m₀ ≠ 0 := hχ₁'.ne_zero hpu₀_L
  have hlam'_ne : lam' ≠ 0 := norm_ne_zero_iff.mp (by simp [hlam'_norm])
  have hμ₁_pow_p : μ₁ ^ p = χ₁' m₀ := by
    rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm a (p : ℤ),
      zpow_mul lam' (p : ℤ) a, zpow_natCast, hlam'_pow, ← zpow_natCast, ← zpow_mul,
      ← zpow_add₀ hχ₁_ne, show b * (p : ℤ) + ((4 : ℕ) : ℤ) * a = 1 by push_cast; linarith, zpow_one]
  have hμ₁_pow_4 : μ₁ ^ 4 = lam' := by
    rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm b ((4 : ℕ) : ℤ),
      zpow_mul (χ₁' m₀) ((4 : ℕ) : ℤ) b, zpow_natCast, ← hlam'_pow, ← zpow_natCast, ← zpow_mul,
      ← zpow_add₀ hlam'_ne, show (p : ℤ) * b + a * ((4 : ℕ) : ℤ) = 1 by push_cast; linarith, zpow_one]
  let ψ₁ := adjoinChar L B₁ χ₁' (z_4 u₀) μ₁
  have hψ₁ : IsAppellHumbert (L := L') B₁ ψ₁ :=
    isAppellHumbert_adjoinChar hχ₁' hz_B1 hp.ne_zero hpu₀_L hord hμ₁_norm hμ₁_pow_p
  obtain ⟨Φ, hΦ_mem, hΦ_ne⟩ := exists_nonzero_thetaShift_product ep τ hψ₁ 0
  have hψ₁_eq (x : RMComplexSpace F) (hx : x ∈ L') :
      ψ₁ x ^ 4 * (rmAutomorphyForm ep.e 4 τ).riemannPhase x (z_4 v₀) = ψ₄ x := by
    obtain ⟨l, hl, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hy
    dsimp only [ψ₁, ψ₄]
    rw [adjoinChar_apply_add_zsmul hχ₁' hp.ne_zero hpu₀_L hord hμ₁_pow_p hl k,
      adjoinChar_apply_add_zsmul hχ' hp.ne_zero hpu₀_L hord hlam_pow hl k]
    have h4exp : Complex.exp (Real.pi * Complex.I * B₁.riemannForm (k • z_4 u₀) l) ^ 4 =
        Complex.exp (Real.pi * Complex.I * B₄.riemannForm (k • z_4 u₀) l) := by
      rw [← Complex.exp_natCast_mul, riemannForm_four_eq]
      congr 1; push_cast; ring
    have hχ₁4 : χ₁' l ^ 4 = χ' l * B₄.riemannPhase l (-z_4 v₀) := by
      dsimp only [χ₁', χ', B₄]; rw [mul_pow, ← Pi.pow_apply, rmMultiplier_four_eq, riemannPhase_four_eq, mul_assoc]
      congr 1
      simp only [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, ← Complex.exp_add]
      congr 1; simp only [map_sub, map_neg]; push_cast; ring
    have hμk : (μ₁ ^ k) ^ 4 = lam' ^ k := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm k ((4 : ℕ) : ℤ), zpow_mul, zpow_natCast, hμ₁_pow_4]
    have hlam'k : lam' ^ k = (B₄.riemannPhase (z_4 u₀) (-z_4 v₀)) ^ k * lam ^ k := mul_zpow _ _ _
    have hph_z : (B₄.riemannPhase (z_4 u₀) (-z_4 v₀)) ^ k *
          B₄.riemannPhase l (-z_4 v₀) * B₄.riemannPhase (l + k • z_4 u₀) (z_4 v₀) = 1 := by
      simp only [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, ← Complex.exp_intCast_mul,
        ← Complex.exp_add]
      rw [show (k : ℂ) * (2 * Real.pi * Complex.I * B₄.riemannForm (z_4 u₀) (-z_4 v₀)) +
          2 * Real.pi * Complex.I * B₄.riemannForm l (-z_4 v₀) +
          2 * Real.pi * Complex.I * B₄.riemannForm (l + k • z_4 u₀) (z_4 v₀) = 0 by
        rw [← Int.cast_smul_eq_zsmul ℝ k (z_4 u₀)]
        simp only [map_neg, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        push_cast; ring, Complex.exp_zero]
    rw [mul_pow, mul_pow, h4exp, hχ₁4, hμk, hlam'k]
    linear_combination (χ' l * lam ^ k * Complex.exp (Real.pi * Complex.I * B₄.riemannForm (k • z_4 u₀) l)) * hph_z
  have hB₄_L'_pow : IsAppellHumbert (L := L') B₄ (fun l ↦ ψ₁ l ^ 4) := by
    have h := hψ₁.nsmul (n := 4)
    rwa [rmAutomorphyForm_four_eq ep.e τ] at h
  have hf_mem : B₄.thetaShift (z_4 v₀) Φ ∈ B₄.thetaSpace (L := L') ψ₄ := by
    have hm := hB₄_L'_pow.thetaShift_mem (by simpa using hΦ_mem) (z_4 v₀)
    refine ⟨hm.1, fun x hx z ↦ ?_⟩
    rw [← hψ₁_eq x hx]
    exact hm.2 x hx z
  have hf_zero : B₄.thetaShift (z_4 v₀) Φ (z_4 (-v₀)) = 0 :=
    hB₄_L' hf_mem (-v₀) (fun hm ↦ hv₀ (neg_mem_iff.mp hm))
  have hdiff0 : (-z_4 v₀) - z_4 (-v₀) ∈ L' := Submodule.mem_sup_left <| by
    have h1 := rmLevelLift_add_sub_mem (P.t cl) ep.e 4 τ (-v₀) v₀
    rw [neg_add_cancel, rmLevelLift_zero, zero_sub, neg_mem_iff] at h1
    rw [show (-z_4 v₀) - z_4 (-v₀) = -(z_4 (-v₀) + z_4 v₀) by abel, neg_mem_iff]
    exact h1
  have hf0 := thetaShift_add_mem_lattice_apply_eq_zero hf_mem hdiff0 hf_zero
  change Complex.exp (-(B₄ (z_4 v₀) (-z_4 v₀) + B₄ (z_4 v₀) (z_4 v₀) / 2)) *
    Φ (-z_4 v₀ + z_4 v₀) = 0 at hf0
  rw [neg_add_cancel] at hf0
  exact hΦ_ne ((mul_eq_zero.mp hf0).resolve_left (Complex.exp_ne_zero _))

/-- For any proper subgroup `H < T_ev` and basepoint `s₀`, some `s` outside `s₀ + H` has
`rmThetaAb ep.e 4 (rmLevelU0 ... s) (rmLevelU1 ... s) τ ≠ 0`. -/
theorem not_subset_properCoset_rmThetaAb_four (ep : ExtParams P 𝔫 cl)
    (τ : HilbertHalfSpace F) (s₀ : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫))
    {H : AddSubgroup (RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫))} (hH : H < ⊤) :
    ∃ s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫),
      s - s₀ ∉ H ∧
        rmThetaAb ep.e 4 (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
          (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s) τ ≠ 0 := by
  classical
  let N₂ := extEvenLevel F 𝔫
  have hN₂_ne : N₂ ≠ 0 := extEvenLevel_ne_zero F 𝔫
  have : Finite (RMLevelIndex (P.t cl) ep.e N₂) := finite_rmLevelIndex (P.t cl) ep.he hN₂_ne
  by_contra h_all
  push Not at h_all
  have hzero : ∀ s, s - s₀ ∉ H →
      rmThetaCoord (P.t cl) ep.e 4 τ 0 (rmLevelLift (P.t cl) ep.e N₂ τ s) = 0 := fun s hs ↦
    (rmThetaAb_four_eq_zero_iff_rmThetaCoord ep τ s).mp (h_all s hs)
  obtain ⟨M, p, hp, hHM, hMcard⟩ := exists_prime_index_subgroup_ge hH
  have hM : M < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have : Nat.card (RMLevelIndex (P.t cl) ep.e N₂ ⧸ M) = 1 := by
      have : Subsingleton (RMLevelIndex (P.t cl) ep.e N₂ ⧸ M) :=
        ⟨fun a b ↦ by
          induction a using QuotientAddGroup.induction_on
          induction b using QuotientAddGroup.induction_on
          exact QuotientAddGroup.eq.mpr (htop ▸ trivial)⟩
      exact Nat.card_unique
    exact hp.ne_one (hMcard.symm.trans this)
  have hzeroM : ∀ s, s - s₀ ∉ M →
      rmThetaCoord (P.t cl) ep.e 4 τ 0 (rmLevelLift (P.t cl) ep.e N₂ τ s) = 0 :=
    fun s hs ↦ hzero s fun hm ↦ hs (hHM hm)
  have h4N₂ : 4 ∣ N₂ := ⟨16 * 2 ^ Module.finrank ℚ F * (NumberField.discr F).natAbs * Ideal.absNorm 𝔫.1,
    by dsimp [N₂, extEvenLevel]; ring⟩
  obtain ⟨ι, hι, _⟩ := exists_addMonoidHom_rmLevelIndexMap (P.t cl) ep.e h4N₂ hN₂_ne
  by_cases hιM : ι.range ≤ M
  · exact case1_coset_impossible ep τ hM ι hι hιM hzeroM
  · have hp2 : 2 < p := by
      rcases eq_or_lt_of_le hp.two_le with rfl | hp2
      · exfalso; apply hιM; rintro _ ⟨t, rfl⟩
        obtain ⟨s, hs⟩ := rmLevelIndex_four_le_two_smul ep ι hι t
        rw [hs, ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, ← hMcard]
        exact card_nsmul_eq_zero'
      · exact hp2
    exact case2_coset_impossible ep τ hp hp2 hMcard ι hι hιM hzeroM

end CosetNonvanishingMain
end Lib.HilbertModularForms.Silliman.Rationality.Discharge
