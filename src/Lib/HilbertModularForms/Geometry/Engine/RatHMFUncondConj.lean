module

public import Lib.HilbertModularForms.Eisenstein.GroupRingW
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFClauses12
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFUncondConjBase
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFUncondConjDiv
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.ModularForm
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
import Lib.HilbertModularForms.Geometry.Engine.RatModularCurveEngine
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ModularForms.WeakForm

/-! # Conjugation of cusp forms on `Γ₁(N)` and unconditional `k ≥ 3` Clause 1 over `ℚ` -/
@[expose] public section
noncomputable section

open CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm NumberField UpperHalfPlane
open TauCeti Lib.HilbertModularForms
open scoped Manifold MatrixGroups ModularForm nonZeroDivisors Topology

namespace Lib.HilbertModularForms.Geometry.Engine

private lemma mul_pow11_slash_mapGL (k : ℤ) (u v : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (u ∣[k] mapGL ℝ γ) * (v ∣[k] mapGL ℝ γ) ^ 11 = (u * v ^ 11) ∣[(12 * k)] mapGL ℝ γ := by
  change (u ∣[k] (γ : GL (Fin 2) ℝ)) * (v ∣[k] (γ : GL (Fin 2) ℝ)) ^ 11 =
    (u * v ^ 11) ∣[(12 * k)] (γ : GL (Fin 2) ℝ)
  rw [← ModularForm.SL_slash, ← ModularForm.SL_slash, ← ModularForm.SL_slash, ← pow_slash_SL,
    show 12 * k = k + (11 : ℕ) * k by ring, ModularForm.mul_slash_SL2]

private def cuspMulPow11 {N k : ℕ} [NeZero N]
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (f₀ : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    CuspForm ((Gamma1 N).map (mapGL ℝ)) (12 * (k : ℤ)) where
  toFun := (f : ℍ → ℂ) * (f₀ : ℍ → ℂ) ^ 11
  holo' := f.holo'.mul (f₀.holo'.pow 11)
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    change ((f : ℍ → ℂ) * (f₀ : ℍ → ℂ) ^ 11) ∣[12 * (k : ℤ)] mapGL ℝ γ =
      (f : ℍ → ℂ) * (f₀ : ℍ → ℂ) ^ 11
    rw [← mul_pow11_slash_mapGL,
      SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ),
      SlashInvariantFormClass.slash_action_eq f₀ _ (Subgroup.mem_map_of_mem _ hγ)]
  zero_at_cusps' := fun {c} hc ↦ by
    have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    refine (OnePoint.isZeroAt_iff_forall_SL2Z hc').mpr fun γ _ ↦ ?_
    rw [show (12 * (k : ℤ)) = k + (11 : ℕ) * k by ring, ModularForm.mul_slash_SL2, pow_slash_SL]
    exact (CuspFormClass.zero_at_infty_slash f γ).mul_boundedAtFilter
      (((ModularFormClass.bdd_at_infty_slash f₀ γ).pow 11).trans
        (Asymptotics.isBigO_of_le _ fun _ ↦ by simp))

private def cuspPow12 {N k : ℕ} [NeZero N] (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    CuspForm ((Gamma1 N).map (mapGL ℝ)) (12 * (k : ℤ)) where
  toFun := (f : ℍ → ℂ) ^ 12
  holo' := f.holo'.pow 12
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    change ((f : ℍ → ℂ) ^ 12) ∣[12 * (k : ℤ)] (γ : GL (Fin 2) ℝ) = (f : ℍ → ℂ) ^ 12
    rw [show (12 : ℤ) * k = ((12 : ℕ) : ℤ) * k by norm_num, ← ModularForm.SL_slash, pow_slash_SL,
      (ModularForm.SL_slash (f : ℍ → ℂ) γ).trans
        (SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ))]
  zero_at_cusps' := fun {c} hc ↦ by
    have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    refine (OnePoint.isZeroAt_iff_forall_SL2Z hc').mpr fun γ _ ↦ ?_
    rw [show (12 : ℤ) * k = ((12 : ℕ) : ℤ) * k by norm_num, pow_slash_SL,
      show ((f : ℍ → ℂ) ∣[(k : ℤ)] γ) ^ 12 =
        ((f : ℍ → ℂ) ∣[(k : ℤ)] γ) * ((f : ℍ → ℂ) ∣[(k : ℤ)] γ) ^ 11 from by ring]
    exact (CuspFormClass.zero_at_infty_slash f γ).mul_boundedAtFilter
      (((ModularFormClass.bdd_at_infty_slash f γ).pow 11).trans
        (Asymptotics.isBigO_of_le _ fun _ ↦ by simp))

private lemma cuspForm_exists_conj_rel {N k : ℕ} [NeZero N]
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (σ : ℂ ≃+* ℂ) (e : (ZMod N)ˣ)
    {f₀ g₀ : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hg₀0 : g₀ ≠ 0)
    (hqg : qExpansion 1 g₀ = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 f₀)) :
    ∃ (G : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
      (G₁ : CuspForm ((Gamma1 N).map (mapGL ℝ)) (12 * (k : ℤ))),
      (G : ℍ → ℂ) * (g₀ : ℍ → ℂ) ^ 11 = G₁ ∧
      qExpansion 1 G = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 f) ∧
      qExpansion 1 (TauCeti.diamondOpCusp (12 * (k : ℤ)) e G₁) =
        PowerSeries.map (σ : ℂ →+* ℂ)
          (qExpansion 1 (TauCeti.diamondOpCusp (12 * (k : ℤ)) e (cuspMulPow11 f f₀))) := by
  let f11 := cuspMulPow11 f f₀
  let f12 := cuspPow12 f
  obtain ⟨G₁, hG₁q, hG₁d⟩ := cuspForm_exists_conj_twelve_mul f11 σ e
  obtain ⟨G₂, hG₂q, _⟩ := cuspForm_exists_conj_twelve_mul f12 σ e
  have pN := TauCeti.one_mem_strictPeriods_Gamma1_map N
  have hrel : (G₁ : ℍ → ℂ) ^ 12 = (G₂ : ℍ → ℂ) * (g₀ : ℍ → ℂ) ^ 132 := by
    refine mdiff_eq_of_qExp1_eq (G₁.holo'.pow 12) (G₂.holo'.mul (g₀.holo'.pow 132))
      (fun z ↦ by
        simpa only [Function.comp_apply, Pi.pow_apply, Complex.ofReal_one] using
          congrArg (· ^ 12) (SlashInvariantFormClass.periodic_comp_ofComplex G₁ pN z))
      (fun z ↦ by
        simpa only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply, Complex.ofReal_one] using
          congrArg₂ (fun x y ↦ x * y ^ 132)
            (SlashInvariantFormClass.periodic_comp_ofComplex G₂ pN z)
            (SlashInvariantFormClass.periodic_comp_ofComplex g₀ pN z))
      (((ModularFormClass.bdd_at_infty G₁).pow 12).trans (Asymptotics.isBigO_of_le _ fun _ ↦ by simp))
      (((ModularFormClass.bdd_at_infty G₂).mul (((ModularFormClass.bdd_at_infty g₀).pow 132).trans
        (Asymptotics.isBigO_of_le _ fun _ ↦ by simp))).trans
        (Asymptotics.isBigO_of_le _ fun _ ↦ by norm_num)) ?_
    rw [TauCeti.UpperHalfPlane.qExpansion_pow (analyticAt_cuspFunction_zero one_pos
        (SlashInvariantFormClass.periodic_comp_ofComplex G₁ pN) G₁.holo'
        (ModularFormClass.bdd_at_infty G₁)) 12,
      qExp1_mul_pow G₂ g₀ 132, hG₁q, hG₂q]
    have hf11 : (f11 : ℍ → ℂ) = (f : ℍ → ℂ) * (f₀ : ℍ → ℂ) ^ 11 := rfl
    have hf12 : (f12 : ℍ → ℂ) = (f : ℍ → ℂ) ^ 12 := rfl
    rw [show qExpansion 1 f11 = qExpansion 1 f * qExpansion 1 f₀ ^ 11 by rw [hf11, qExp1_mul_pow f f₀ 11],
      show qExpansion 1 f12 = qExpansion 1 f ^ 12 by
        rw [hf12]
        exact TauCeti.UpperHalfPlane.qExpansion_pow (analyticAt_cuspFunction_zero one_pos
          (SlashInvariantFormClass.periodic_comp_ofComplex f pN) f.holo'
          (ModularFormClass.bdd_at_infty f)) 12,
      hqg, map_mul, map_pow, map_pow, mul_pow, ← pow_mul]
  obtain ⟨G, hG_mul⟩ := cuspForm_div_pow11 g₀ hg₀0 G₁ G₂ hrel
  have hqg₀_nz : qExpansion 1 g₀ ≠ 0 := fun h ↦
    hg₀0 (DFunLike.ext' <| mdiff_eq_of_qExp1_eq g₀.holo' mdifferentiable_const
      (SlashInvariantFormClass.periodic_comp_ofComplex g₀ pN) (fun _ ↦ rfl)
      (ModularFormClass.bdd_at_infty g₀)
      (ModularFormClass.bdd_at_infty (0 : ModularForm ((Gamma1 N).map (mapGL ℝ)) k))
      (by simpa [UpperHalfPlane.qExpansion_zero] using h))
  refine ⟨G, G₁, hG_mul, mul_right_cancel₀ (pow_ne_zero 11 hqg₀_nz) ?_, hG₁d⟩
  have h1 := congrArg (qExpansion 1) hG_mul
  rw [qExp1_mul_pow G g₀ 11, hG₁q] at h1
  have hf11 : (f11 : ℍ → ℂ) = (f : ℍ → ℂ) * (f₀ : ℍ → ℂ) ^ 11 := rfl
  rw [hf11, qExp1_mul_pow f f₀ 11, map_mul, map_pow, ← hqg] at h1
  exact h1

lemma cuspForm_exists_conj_and_diamond {N k : ℕ} [NeZero N] (hk : 2 ≤ k)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (σ : ℂ ≃+* ℂ) (e : (ZMod N)ˣ) :
    ∃ g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k,
      qExpansion 1 g = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 f) ∧
      qExpansion 1 (TauCeti.diamondOpCusp k e g) =
        PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 (TauCeti.diamondOpCusp k e f)) := by
  by_cases htriv : (k = 2 ∧ N = 1) ∨ (Odd k ∧ N ≤ 2)
  · have hf0 : f = 0 := htriv.elim
      (fun ⟨hk2, hN1⟩ ↦ by
        subst hk2 hN1
        have hΓ1 : ((Gamma1 (1 : ℕ)).map (mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
          rw [show Gamma1 (1 : ℕ) = ⊤ from by ext g; simp [Gamma1_mem, Subsingleton.elim _ (0 : ZMod 1)],
            MonoidHom.range_eq_map]
        exact CuspForm.ext fun z ↦ congrFun (congrArg DFunLike.coe
          (rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero
            (ModularForm.mcast rfl (CuspForm.toModularFormₗ f) hΓ1.symm))) z)
      fun ⟨hodd, hN2⟩ ↦ by
        have hneg1 : (-1 : ZMod N) = 1 := by
          rcases (by have := NeZero.pos N; omega : N = 1 ∨ N = 2) with rfl | rfl <;> decide
        have hw := ModularFormClass.isWeakForm (Γ := Gamma1 N) f
        exact CuspForm.ext fun z ↦ congrFun (hw.eq_zero_of_neg_one_mem
          ((Gamma1_mem N (-1)).mpr ⟨by simp [hneg1], by simp [hneg1], by simp⟩)
          (by exact_mod_cast hodd)) z
    subst hf0
    exact ⟨0, by simp [UpperHalfPlane.qExpansion_zero], by simp [UpperHalfPlane.qExpansion_zero]⟩
  have hvalid : (k = 2 ∧ 2 ≤ N) ∨ (Even k ∧ 3 ≤ k) ∨ (Odd k ∧ 3 ≤ k ∧ 3 ≤ N) :=
    if hk2 : k = 2 then Or.inl ⟨hk2, by by_contra!; exact htriv (Or.inl ⟨hk2, by have := NeZero.pos N; omega⟩)⟩
    else (Nat.even_or_odd k).elim (fun hev ↦ Or.inr (Or.inl ⟨hev, by omega⟩))
      fun hodd ↦ Or.inr (Or.inr ⟨hodd, by omega, by by_contra!; exact htriv (Or.inr ⟨hodd, by omega⟩)⟩)
  obtain ⟨f₀, g₀, χ₀, _, hg₀0, hqg, hdia⟩ := exists_nonzero_conj_form hvalid σ
  obtain ⟨G, G₁, hG_mul, hGq, hG₁d⟩ := cuspForm_exists_conj_rel f σ e hg₀0 hqg
  have pN := TauCeti.one_mem_strictPeriods_Gamma1_map N
  have hqg₀_nz : qExpansion 1 g₀ ≠ 0 := fun h ↦
    hg₀0 (DFunLike.ext' <| mdiff_eq_of_qExp1_eq g₀.holo' mdifferentiable_const
      (SlashInvariantFormClass.periodic_comp_ofComplex g₀ pN) (fun _ ↦ rfl)
      (ModularFormClass.bdd_at_infty g₀)
      (ModularFormClass.bdd_at_infty (0 : ModularForm ((Gamma1 N).map (mapGL ℝ)) k))
      (by simpa [UpperHalfPlane.qExpansion_zero] using h))
  obtain ⟨γ₀, hγ₀⟩ := CongruenceSubgroup.Gamma0Map_toHomUnits_surjective (N := N) e
  have hslashG : (⇑(TauCeti.diamondOpCusp k e G)) * (⇑(σ (χ₀ e : ℂ) • g₀)) ^ 11 =
      ⇑(TauCeti.diamondOpCusp (12 * (k : ℤ)) e G₁) := by
    rw [TauCeti.coe_diamondOpCusp k e γ₀ hγ₀ G, TauCeti.coe_diamondOpCusp (12 * (k : ℤ)) e γ₀ hγ₀ G₁,
      ← (hdia e).2, TauCeti.coe_diamondOp k e γ₀ hγ₀ g₀, mul_pow11_slash_mapGL, hG_mul]
  have hslashf : (⇑(TauCeti.diamondOpCusp k e f)) * (⇑((χ₀ e : ℂ) • f₀)) ^ 11 =
      ⇑(TauCeti.diamondOpCusp (12 * (k : ℤ)) e (cuspMulPow11 f f₀)) := by
    have hf11 : ((cuspMulPow11 f f₀ : CuspForm ((Gamma1 N).map (mapGL ℝ)) (12 * (k : ℤ))) : ℍ → ℂ) =
        (f : ℍ → ℂ) * (f₀ : ℍ → ℂ) ^ 11 := rfl
    rw [TauCeti.coe_diamondOpCusp k e γ₀ hγ₀ f, TauCeti.coe_diamondOpCusp (12 * (k : ℤ)) e γ₀ hγ₀ _,
      ← (hdia e).1, TauCeti.coe_diamondOp k e γ₀ hγ₀ f₀, mul_pow11_slash_mapGL, hf11]
  have hc_nz : (PowerSeries.C (σ (χ₀ e : ℂ)) * qExpansion 1 g₀) ^ 11 ≠ 0 :=
    pow_ne_zero 11 (mul_ne_zero (fun h ↦ (σ.map_ne_zero_iff.mpr (Units.ne_zero (χ₀ e)))
      (by simpa using congrArg PowerSeries.constantCoeff h)) hqg₀_nz)
  refine ⟨G, hGq, mul_right_cancel₀ hc_nz ?_⟩
  have hL := congrArg (qExpansion 1) hslashG
  have hR := congrArg (PowerSeries.map (σ : ℂ →+* ℂ) ∘ qExpansion 1) hslashf
  dsimp only [Function.comp_apply] at hR
  rw [qExp1_mul_pow (TauCeti.diamondOpCusp k e G) (σ (χ₀ e : ℂ) • g₀) 11, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos pN, Algebra.smul_def, PowerSeries.algebraMap_eq] at hL
  rw [qExp1_mul_pow (TauCeti.diamondOpCusp k e f) ((χ₀ e : ℂ) • f₀) 11, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos pN, Algebra.smul_def, PowerSeries.algebraMap_eq,
    map_mul, map_pow, map_mul, PowerSeries.map_C, ← hqg, ← hG₁d] at hR
  exact hL.trans hR.symm

/-- Every cusp form on `Γ₁(N)` of weight `k ≥ 2` is a `ℂ`-linear combination of `ℚ`-rational cusp forms. -/
theorem rat_cuspForm_mem_span_rat {N k : ℕ} [NeZero N] (hk : 2 ≤ k)
    (Fcl : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    Fcl ∈ Submodule.span ℂ
      {G : CuspForm ((Gamma1 N).map (mapGL ℝ)) k | ∀ n : ℕ, ∃ r : ℚ, (qExpansion 1 G).coeff n = r} := by
  let qL : CuspForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] (ℕ → ℂ) :=
    { toFun := fun F n ↦ (qExpansion 1 F).coeff n
      map_add' := fun F₁ F₂ ↦ funext fun n ↦ by
        simp [FunLike.coe_add, ModularForm.qExpansion_add one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N)]
      map_smul' := fun c F ↦ funext fun n ↦ by
        simp [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N)] }
  let V := LinearMap.range qL
  have hmem := (sep_and_rat_span (Module.finrank ℂ V) V (Module.Finite.range qL) rfl).2
    (by
      rintro σ _ ⟨F, rfl⟩
      obtain ⟨G, hG, _⟩ := cuspForm_exists_conj_and_diamond hk F σ.toRingEquiv 1
      exact ⟨G, funext fun n ↦ by simp [qL, hG, PowerSeries.coeff_map]⟩)
    (qL Fcl) ⟨Fcl, rfl⟩
  have hle : Submodule.span ℂ {y : ℕ → ℂ | y ∈ V ∧ ∀ n : ℕ, ∃ r : ℚ, y n = r} ≤
      (Submodule.span ℂ {G : CuspForm ((Gamma1 N).map (mapGL ℝ)) k |
        ∀ n : ℕ, ∃ r : ℚ, (qExpansion 1 G).coeff n = r}).map qL :=
    Submodule.span_le.mpr fun y ⟨⟨G, hG⟩, hy⟩ ↦
      Submodule.mem_map.mpr ⟨G, Submodule.subset_span (fun n ↦ by simpa [qL, ← hG] using hy n), hG⟩
  obtain ⟨G, hGmem, hGq⟩ := Submodule.mem_map.mp (hle hmem)
  rwa [← CuspForm.qExpansion_injective one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N)
    (PowerSeries.ext fun n ↦ congrFun hGq n)]

/-- Unconditional Clause 1 over `ℚ` for all weights `k ≥ 3` and all levels `𝔫`. -/
theorem rat_integralLatticeFull_ge_three_uncond (P : PolarizationData ℚ) {k : ℕ} (hk : 3 ≤ (k : ℤ))
    (𝔫 : (Ideal (𝓞 ℚ))⁰) :
    IntegralLatticeFull P k 𝔫 ∧ qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ :=
  haveI : NeZero (Ideal.absNorm 𝔫.1) := ⟨(rat_ideal_eq_span_absNorm 𝔫).2.ne'⟩
  rat_integralLatticeFull_of_cuspRatSpan P hk 𝔫 (rat_cuspForm_mem_span_rat (by omega))

end Lib.HilbertModularForms.Geometry.Engine
