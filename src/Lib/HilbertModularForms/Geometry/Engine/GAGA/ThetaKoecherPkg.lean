module

public import Lib.HilbertModularForms.Geometry.Engine.GAGA.Interface
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.ThetaModularLaw
public import Lib.HilbertModularForms.Geometry.Engine.RMConcreteSheetCover
public import Lib.HilbertModularForms.Geometry.Engine.RMKoecherPrinciple
import Lib.HilbertModularForms.Geometry.Engine.RMKoecherFourier
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj
import TauCeti.RingTheory.Henselian.Basic

/-!
# Koecher Boundedness for `rmThetaCongSubgroup` and `ThetaModularLawPkg`

Proves `ThetaModularLawPkg`:
- `koecher_isBigO_slash_of_rmThetaCongSubgroup`: analytic Koecher boundedness at all cusps for
  `2 ≤ [F : ℚ]` and any holomorphic `rmThetaCongSubgroup`-invariant function.
- `thetaModularLawPkg`: unconditional instance of `ThetaModularLawPkg`, combining the full-level
  theta modular law (`ThetaModularLaw`) with Koecher boundedness and coset-product upgrade to
  produce nonzero elements of `classicalPrincipalSubmodule`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter Function IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  Module NumberField NumberField.InfinitePlace Submodule TauCeti TauCeti.HilbertModular
  UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real Topology UpperHalfPlane

namespace Lib.HilbertModularForms.Geometry.Engine.GAGA

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section KoecherAndPkg

omit [NumberField.IsTotallyReal F] in
private lemma mem_rmThetaCongSubgroup_of_mem_GammaPrincipal_det_sq (P : PolarizationData F)
    (e : F) (n r : ℕ) (cl : NarrowClassGroup F)
    (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0) {γ : GL (Fin 2) F}
    (hγ : γ ∈ GammaPrincipal P (natIdeal F hM) cl) {v : (𝓞 F)ˣ}
    (hv_det : (γ.det : F) = algebraMap (𝓞 F) F v ^ 2)
    (hv_cong : (v : 𝓞 F) - 1 ∈ (natIdeal F hM).1) :
    γ ∈ rmThetaCongSubgroup (P.t cl) e n r := by
  let 𝔪 := natIdeal F hM
  obtain ⟨_, _, h00s, h01, h10, _, h11s, _⟩ := (mem_GammaPrincipal_iff P 𝔪 cl).mp hγ
  have hM_eq : (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree (P.t cl) e : ℕ) : F) := by
    dsimp only [𝔪]; rw [natIdeal, FractionalIdeal.coeIdeal_span_singleton, map_natCast]
  have hper : (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) =
      (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1 := by
    rw [periodIdeal, coe_polarizationCoordinateIdeal, FractionalIdeal.dual_eq_mul_inv, inv_one, mul_one]
  have hper_inv : (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ =
      (P.t cl : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹ := by
    rw [hper, mul_inv, inv_inv]
  have hdiag (x : F) (hxs : x - 1 ∈ (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F)) :
      ∃ a₀ : 𝓞 F, x = algebraMap (𝓞 F) F v +
        ((8 * (r * r * n) * polDegree (P.t cl) e : ℕ) : F) * algebraMap (𝓞 F) F a₀ := by
    have hvF : algebraMap (𝓞 F) F v - 1 ∈ (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.mem_coeIdeal]; exact ⟨(v : 𝓞 F) - 1, hv_cong, by simp⟩
    have hdiff : x - algebraMap (𝓞 F) F v ∈
        FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree (P.t cl) e : ℕ) : F) := by
      rw [← hM_eq, show x - algebraMap (𝓞 F) F v = (x - 1) - (algebraMap (𝓞 F) F v - 1) by ring]
      exact ((𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem hxs hvF
    rw [FractionalIdeal.mem_spanSingleton] at hdiff; obtain ⟨a₀, ha₀⟩ := hdiff
    exact ⟨a₀, by rw [Algebra.smul_def] at ha₀; linear_combination -ha₀⟩
  obtain ⟨a₀, ha₀⟩ := hdiag _ h00s; obtain ⟨d₀, hd₀⟩ := hdiag _ h11s
  exact ⟨v, hv_det, ⟨a₀, d₀, ha₀, hd₀⟩,
    by rwa [hper, hM_eq, mul_comm] at h01, by rwa [hper_inv, hM_eq, mul_comm] at h10⟩

/-- **Analytic Koecher Principle for `rmThetaCongSubgroup`:** when `2 ≤ [F : ℚ]`, every holomorphic
`rmThetaCongSubgroup`-invariant function is automatically `=O[atImInfty] 1` at all cusps. -/
theorem koecher_isBigO_slash_of_rmThetaCongSubgroup (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) {k : ℤ} {e : F} {n r : ℕ} (cl : NarrowClassGroup F)
    (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0) {φ : HilbertHalfSpace F → ℂ}
    (hhol : IsHolomorphic φ)
    (hinv : ∀ γ ∈ rmThetaCongSubgroup (P.t cl) e n r, slash k γ φ = φ) :
    ∀ γ ∈ GL2Plus F, slash k γ φ =O[atImInfty] fun _ ↦ (1 : ℂ) := by
  intro γ hγ
  have hγ_inv : γ⁻¹ ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, map_inv, Units.val_inv_eq_inv_val]
    exact NumberField.isTotallyPositive_iff.mpr fun w hw ↦ by
      rw [map_inv₀]; exact inv_pos.mpr (NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ) w hw)
  let 𝔪 := natIdeal F hM
  have h𝔪0 : 𝔪.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
  let h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (diagEmb γ)⁻¹ * componentRep P cl
  obtain ⟨M, hM0, hconj⟩ := exists_map_conj_principalLevel_le F h h𝔪0
  let M₀ : (Ideal (𝓞 F))⁰ :=
    ⟨M, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hM0)⟩
  let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := FractionalIdeal.mk0 F M₀
  have hslash_delta : ∀ δ ∈ GL2Plus F, diagEmb δ ∈ principalLevel F (Fin 2) M →
      ∀ v : (𝓞 F)ˣ, (δ.det : F) = algebraMap (𝓞 F) F v ^ 2 → (v : 𝓞 F) - 1 ∈ 𝔪.1 →
      slash k δ (slash k γ φ) = slash k γ φ := fun δ hδ_pos hδ_M v hv_det hv_cong ↦ by
    have hgp : γ * δ * γ⁻¹ ∈ GammaPrincipal P 𝔪 cl := by
      refine ⟨mul_mem (mul_mem hγ hδ_pos) hγ_inv, h⁻¹ * diagEmb δ * h, hconj ⟨diagEmb δ, hδ_M, rfl⟩, ?_⟩
      change componentRep P cl * (h⁻¹ * diagEmb δ * h) * (componentRep P cl)⁻¹ = _
      simp [h, map_mul, map_inv, mul_assoc]
    have hdet_conj : ((γ * δ * γ⁻¹).det : F) = algebraMap (𝓞 F) F v ^ 2 := by
      have : (γ * δ * γ⁻¹).det = δ.det := by
        rw [map_mul, map_mul, map_inv, mul_comm γ.det δ.det, mul_assoc, mul_inv_cancel, mul_one]
      rw [this, hv_det]
    have hmem := mem_rmThetaCongSubgroup_of_mem_GammaPrincipal_det_sq P e n r cl hM hgp hdet_conj hv_cong
    rw [← slash_mul k hγ hδ_pos, show γ * δ = (γ * δ * γ⁻¹) * γ by group,
      slash_mul k (mul_mem (mul_mem hγ hδ_pos) hγ_inv) hγ, hinv _ hmem]
  have hper : IsPeriodic I (slash k γ φ) := fun β hβ z ↦ by
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hβ; obtain ⟨t, htM, rfl⟩ := hβ
    let δ : GL (Fin 2) F := Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) F t)
    have hδ_det : (δ.det : F) = 1 := by simp [δ, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    have hδ_pos : δ ∈ GL2Plus F := by rw [mem_GL2Plus_iff, hδ_det]; exact NumberField.isTotallyPositive_one
    have hδ_M : diagEmb δ ∈ principalLevel F (Fin 2) M := by
      have heq : diagEmb δ = Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] t) := by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
          simp [δ, diagEmb, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
      exact heq ▸ (upperRightHom_algebraMap_mem_principalLevel_iff hM0).mpr htM
    have hs := congr_fun (hslash_delta δ hδ_pos hδ_M 1 (by simp [hδ_det]) (by simp)) z
    rwa [slash_upperRightHom] at hs
  let M' : Ideal (𝓞 F) := M ⊓ 𝔪.1
  have hM'0 : M' ≠ ⊥ := fun h0 ↦
    (Ideal.mul_eq_bot.mp (le_bot_iff.mp (h0 ▸ Ideal.mul_le_inf))).elim hM0 h𝔪0
  let qHom : (𝓞 F)ˣ →* (𝓞 F ⧸ M')ˣ := Units.map (Ideal.Quotient.mk M').toMonoidHom
  let U : Subgroup (𝓞 F)ˣ := qHom.ker
  have : Finite (𝓞 F ⧸ M') := Ideal.finiteQuotientOfFreeOfNeBot M' hM'0
  have : U.FiniteIndex := Subgroup.finiteIndex_ker qHom
  have hunit : ∀ u ∈ U, ∀ z,
      slash k γ φ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 • z) =
        slash k γ φ z := fun u hu z ↦ by
    let α : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)
    let δ : GL (Fin 2) F := diagGLF α 1
    have hδ_det : (δ.det : F) = algebraMap (𝓞 F) F u ^ 2 := by simp [δ, diagGLF, TauCeti.det_diagGL, α]
    have hδ_pos : δ ∈ GL2Plus F := by
      rw [mem_GL2Plus_iff, hδ_det]
      exact NumberField.isTotallyPositive_iff.mpr fun w hw ↦ by
        rw [map_pow]; exact sq_pos_of_ne_zero ((map_ne_zero (InfinitePlace.embedding_of_isReal hw)).mpr
          ((FaithfulSMul.algebraMap_injective (𝓞 F) F).ne_iff.mpr u.ne_zero))
    have hu_subM' : (u : 𝓞 F) - 1 ∈ M' := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
      exact Units.ext_iff.mp (MonoidHom.mem_ker.mp hu)
    have hsubM : (u : 𝓞 F) ^ 2 - 1 ∈ M := by
      rw [show (u : 𝓞 F) ^ 2 - 1 = ((u : 𝓞 F) + 1) * ((u : 𝓞 F) - 1) by ring]
      exact M.mul_mem_left _ hu_subM'.1
    have had_mem (x : 𝓞 F) : algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F x) ∈ integralAdeles (𝓞 F) F := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]; exact (integralAdeles (𝓞 F) F).algebraMap_mem x
    have hδ_M : diagEmb δ ∈ principalLevel F (Fin 2) M := by
      rw [mem_principalLevel_iff]
      have h_int (i j) : (diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
        fin_cases i <;> fin_cases j <;> dsimp
        · exact (show (diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
              algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F ((u : 𝓞 F) ^ 2)) by
            simp [δ, diagEmb, diagGLF, α]) ▸ had_mem ((u : 𝓞 F) ^ 2)
        · simp [δ, diagEmb, diagGLF, zero_mem]
        · simp [δ, diagEmb, diagGLF, zero_mem]
        · simp [δ, diagEmb, diagGLF, one_mem]
      have hδ_inv_eq : δ⁻¹ = diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u⁻¹ ^ 2)) 1 := by
        refine (eq_inv_of_mul_eq_one_left ?_).symm
        apply Units.ext; ext a b; fin_cases a <;> fin_cases b <;>
          simp [δ, diagGLF, α, Matrix.mul_apply, Fin.sum_univ_two, inv_pow]
      have h_inv (i j) : ((diagEmb δ)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]).val i j ∈ integralAdeles (𝓞 F) F := by
        rw [← map_inv, hδ_inv_eq]; fin_cases i <;> fin_cases j <;> dsimp
        · exact (show ((diagEmb (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u⁻¹ ^ 2)) 1) :
              Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) =
              algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) ^ 2)) by
            simp [diagEmb, diagGLF]; rw [← map_pow (algebraMap F 𝔸ᶠ[𝓞 F, F]), inv_pow]) ▸ had_mem _
        · simp [diagEmb, diagGLF, zero_mem]
        · simp [diagEmb, diagGLF, zero_mem]
        · simp [diagEmb, diagGLF, one_mem]
      refine ⟨h_int, h_inv, fun i j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> dsimp
      · change (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0, h_int 0 0⟩ :
            integralAdeles (𝓞 F) F) - 1 ∈ completedIdeal F M
        have h00 : (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0, h_int 0 0⟩ :
              integralAdeles (𝓞 F) F) - 1 =
            algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) ((u : 𝓞 F) ^ 2 - 1) := by
          apply Subtype.ext
          change (diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 - 1 =
            algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] ((u : 𝓞 F) ^ 2 - 1)
          rw [show (diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
              algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F ((u : 𝓞 F) ^ 2)) by simp [δ, diagEmb, diagGLF, α],
            ← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F], map_sub, map_one]
        rw [h00]; exact algebraMap_mem_completedIdeal (K := F) hsubM
      · have h01' : (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1, h_int 0 1⟩ :
            integralAdeles (𝓞 F) F) = 0 := Subtype.ext (by simp [δ, diagEmb, diagGLF])
        change (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1, h_int 0 1⟩ :
          integralAdeles (𝓞 F) F) - 0 ∈ _; simp [h01']
      · have h10' : (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0, h_int 1 0⟩ :
            integralAdeles (𝓞 F) F) = 0 := Subtype.ext (by simp [δ, diagEmb, diagGLF])
        change (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0, h_int 1 0⟩ :
          integralAdeles (𝓞 F) F) - 0 ∈ _; simp [h10']
      · have h11' : (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1, h_int 1 1⟩ :
            integralAdeles (𝓞 F) F) = 1 := Subtype.ext (by simp [δ, diagEmb, diagGLF])
        change (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1, h_int 1 1⟩ :
          integralAdeles (𝓞 F) F) - 1 ∈ _; simp [h11']
    have hs := congr_fun (hslash_delta δ hδ_pos hδ_M u hδ_det hu_subM'.2) z
    have hnorm1 : |(Algebra.norm ℚ ((δ.det : F)) : ℝ)| = 1 := by
      have hsq : Algebra.norm ℤ ((u : 𝓞 F) ^ 2) = 1 := by rw [map_pow]; exact Int.isUnit_sq (u.isUnit.map _)
      have hq : Algebra.norm ℚ (((u : 𝓞 F) : F) ^ 2) = 1 := by
        rw [← map_pow (algebraMap (𝓞 F) F), ← Algebra.coe_norm_int]; exact_mod_cast hsq
      rw [hδ_det]; exact_mod_cast (by rw [hq, abs_one] : |Algebra.norm ℚ (algebraMap (𝓞 F) F u ^ 2)| = 1)
    have haf : automorphyFactor k δ z = 1 := by
      rw [automorphyFactor, show detNormFactor k δ = 1 by rw [detNormFactor, hnorm1]; simp, one_mul]
      refine Finset.prod_eq_one fun w _ ↦ ?_
      have hdiag : toGLReal w δ = TauCeti.diagGL ![Units.map (realEmb w).toMonoidHom α, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, δ, diagGLF]
      rw [hdiag]; simp [UpperHalfPlane.denom]
    rwa [slash, haf, one_mul] at hs
  exact isBigO_atImInfty_of_unitInv hF Subgroup.FiniteIndex.index_ne_zero (hhol.slash k hγ) hper hunit

/-- **Unconditional Pillar 1 (`S10`) instance:** full-level theta modular transformation law +
nonzero `ClassicalPrincipalForms` production for `2 ≤ [F : ℚ]`. -/
theorem thetaModularLawPkg (P : PolarizationData F) {p0 : ℕ} {e : F}
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (c : NarrowClassGroup F)
    (he : IsOddPolChoice (P.t c) p0 e) :
    ThetaModularLawPkg P hn hr hr1 c he where
  slash_rmThetaAb_pow_eight := fun {_} hγ {_ _} ha hb ↦
    slash_rmThetaAb_pow_eight he hn.pos.ne' hr.pos.ne' hγ ha hb
  slash_rmLevelThetaCoord_pow_eight := fun {_} hγ s ↦
    slash_rmLevelThetaCoord_pow_eight (P.t c) he hn.pos.ne' hr.pos.ne' hγ s
  exists_nonzero_classicalPrincipalForm hF := by
    intro hM
    let τ₀ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
    obtain ⟨s, hs_ne⟩ := exists_rmLevelThetaCoord_pow_eight_ne_zero (P.t c) he hn hr hr1 τ₀
    let φ : HilbertHalfSpace F → ℂ := fun τ ↦ rmLevelThetaCoord (P.t c) e n r τ s 0 ^ 8
    have hhol : IsHolomorphic φ :=
      (rmLevelThetaCoord_zero_isHolomorphic (P.t c) he hn.pos.ne' s).pow 8
    have hφ_ne : φ ≠ 0 := fun h0 ↦ hs_ne (Subtype.ext h0)
    have hinv : ∀ γ ∈ rmThetaCongSubgroup (P.t c) e n r, slash 4 γ φ = φ :=
      fun _ hγ ↦ slash_rmLevelThetaCoord_pow_eight (P.t c) he hn.pos.ne' hr.pos.ne' hγ s
    have hbdd := koecher_isBigO_slash_of_rmThetaCongSubgroup hF P c hM hhol hinv
    let Γ₀ := rmThetaCongSubgroup (P.t c) e n r; let 𝔪 := natIdeal F hM
    let Γ₀' : Subgroup (GL (Fin 2) F) := (Γ₀.subgroupOf (GammaPrincipal P 𝔪 c)).map
      (GammaPrincipal P 𝔪 c).subtype
    let _ : (Γ₀'.subgroupOf (GammaPrincipal P 𝔪 c)).FiniteIndex :=
      rmThetaCongSubgroup_map_finiteIndex P e n r c hM
    obtain ⟨Ψ, hΨ_mem, hΨ_ne⟩ :=
      cosetProd_theta_mem_classicalPrincipalSubmodule P 4 e n r c hM hhol hφ_ne hinv hbdd
    refine ⟨4 * Fintype.card (CosetSpace P 𝔪 c Γ₀'), Ψ,
      Nat.mul_pos (by norm_num) (Fintype.card_pos_iff.mpr ⟨QuotientGroup.mk 1⟩), ?_, hΨ_ne⟩
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hΨ_mem

end KoecherAndPkg

end Lib.HilbertModularForms.Geometry.Engine.GAGA
