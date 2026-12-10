module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeDefs
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverStab
public import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift
import Lib.HilbertGalois.Carayol.CarayolGPrimeEllStab
import Lib.HilbertGalois.Carayol.CarayolGPrimeNeat
import Lib.HilbertGalois.Carayol.CarayolHyperbolicField
import Lib.HilbertGalois.Carayol.CarayolKugaSatoAdelicTop
import Mathlib.Algebra.Order.Star.Real

/-!
# Neat Freeness on `ℍ` & Openness of `carayolExtraLevelStab`

Proves:
1. `carayol_free_of_neatLevel`: `g⁻¹ * ι γ * g ∈ K → γ • z = z → γ = 1` under `CarayolGPrimeNeatLevel`.
2. `isOpen_carayolExtraLevelStab`: openness of `carayolExtraLevelStab` in `carayolSimilAdelic`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix UpperHalfPlane Topology Lib.HilbertModularForms
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Freeness on `ℍ` under `CarayolGPrimeNeatLevel`**: if `g⁻¹ * ι γ * g ∈ K` and `γ • z = z`,
then `γ = 1`. -/
theorem carayol_free_of_neatLevel {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K) (g : carayolSimilAdelic D d)
    (γ : carayolSimilRatPos D d) (z : UpperHalfPlane)
    (hg : g⁻¹ * carayolSimilRatPosToAdelic γ * g ∈ K)
    (hz : carayolSimilActUHP τ₀ hindef.1 γ z = z) : γ = 1 := by
  let c : G'CurveComponents D d K := Quotient.mk (gPrimeCurveSetoid D d K) g
  obtain ⟨δ, k, hg_eq⟩ := Quotient.exact (Quotient.out_eq c)
  let γ' : carayolSimilRatPos D d := δ⁻¹ * γ * δ
  have hγ'_mem : γ' ∈ gPrimeGammaStab D d K c.out := by
    change c.out⁻¹ * carayolSimilRatPosToAdelic (δ⁻¹ * γ * δ) * c.out ∈ K
    have hconj : c.out⁻¹ * carayolSimilRatPosToAdelic (δ⁻¹ * γ * δ) * c.out =
        k.1 * (g⁻¹ * carayolSimilRatPosToAdelic γ * g) * k.1⁻¹ := by
      rw [← hg_eq, map_mul, map_mul, map_inv]; group
    rw [hconj]; exact K.mul_mem (K.mul_mem k.2 hg) (K.inv_mem k.2)
  let z' : UpperHalfPlane := carayolSimilActUHP τ₀ hindef.1 δ⁻¹ z
  have hz' : carayolSimilActUHP τ₀ hindef.1 γ' z' = z' := by
    dsimp only [γ', z']
    rw [carayolSimilActUHP_mul, carayolSimilActUHP_mul, ← carayolSimilActUHP_mul (γ₁ := δ),
      mul_inv_cancel, carayolSimilActUHP_one, hz]
  obtain ⟨d₀, -, hd₀_nrd, hγ'_d₀, -⟩ := gPrimeToGammaBar_apply_spec τ₀ 𝒪 hNeat c ⟨γ', hγ'_mem⟩
  let M : GL (Fin 2) ℝ := D.toGL2Real τ₀ hindef.1 d₀.1
  have hM_det : M.val.det = 1 := by
    have htd := (toGL2Real_trace_and_det D τ₀ hindef.1 d₀.1).2
    have hcoe : (M.det : ℝ) = M.val.det := rfl
    rw [← hcoe, htd, hd₀_nrd, map_one]
  have hM_det_pos : 0 < M.det.val := by rw [Matrix.GeneralLinearGroup.val_det_apply, hM_det]; exact one_pos
  have hM_fix : M • z' = z' := by
    have h1 := carayolSimilActUHP_eq τ₀ hindef.1 γ' (e := 1) (d₀ := d₀.1)
      (by simpa [one_smul] using hγ'_d₀) z'
    exact h1.symm.trans hz'
  have hγ'_one : γ' = 1 := by
    have hM_eq : ((M.val 0 0 : ℂ) * (z' : ℂ) + (M.val 0 1 : ℂ)) /
        ((M.val 1 0 : ℂ) * (z' : ℂ) + (M.val 1 1 : ℂ)) = (z' : ℂ) := by
      have h1 := congrArg (fun w : UpperHalfPlane ↦ (w : ℂ)) hM_fix
      rwa [UpperHalfPlane.coe_smul_of_det_pos hM_det_pos] at h1
    have hden_ne : (M.val 1 0 : ℂ) * (z' : ℂ) + (M.val 1 1 : ℂ) ≠ 0 := by
      simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero M z'
    have hquad : (M.val 0 0 : ℂ) * (z' : ℂ) + (M.val 0 1 : ℂ) =
        (z' : ℂ) * ((M.val 1 0 : ℂ) * (z' : ℂ) + (M.val 1 1 : ℂ)) :=
      (div_eq_iff hden_ne).mp hM_eq
    have him := congrArg Complex.im hquad
    have hre := congrArg Complex.re hquad
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.add_re, Complex.mul_re, sub_zero] at him hre
    have hzim : (z' : ℂ).im = z'.im := rfl
    have hzre : (z' : ℂ).re = z'.re := rfl
    rw [hzim, hzre] at him hre
    by_cases hc0 : M.val 1 0 = 0
    · have had : M.val 0 0 = M.val 1 1 := by
        have h1 : (M.val 0 0 - M.val 1 1) * z'.im = 0 := by rw [hc0] at him; linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right z'.im_pos.ne')
      have hb0 : M.val 0 1 = 0 := by rw [hc0, had] at hre; linarith
      have ha2 : M.val 0 0 ^ 2 = 1 := by
        rw [Matrix.det_fin_two, hc0, mul_zero, sub_zero, ← had] at hM_det; nlinarith
      have hM2 : M.val * M.val = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hc0, hb0, had]
        all_goals rw [← had, ← sq]; exact ha2
      have hd2 : d₀.1 ^ 2 = 1 := Units.ext <| by
        have h1 : (Classical.choice hindef.1) (quatMap (realEmb τ₀) (d₀.1 ^ 2).val) =
            (Classical.choice hindef.1) (quatMap (realEmb τ₀) (1 : D.Carrier)) := by
          rw [map_one, map_one, Units.val_pow_eq_pow_val, map_pow, map_pow, sq]; exact hM2
        have h2 := (Classical.choice hindef.1).injective h1
        exact QuaternionAlgebra.ext
          ((realEmb τ₀).injective (congrArg QuaternionAlgebra.re h2))
          ((realEmb τ₀).injective (congrArg QuaternionAlgebra.imI h2))
          ((realEmb τ₀).injective (congrArg QuaternionAlgebra.imJ h2))
          ((realEmb τ₀).injective (congrArg QuaternionAlgebra.imK h2))
      have hγ'2 : (⟨γ', hγ'_mem⟩ : gPrimeGammaStab D d K c.out) ^ 2 = 1 := by
        apply Subtype.ext; apply Subtype.ext; apply Units.ext
        change γ'.1.val ^ 2 = 1
        rw [hγ'_d₀, ← map_pow, ← Units.val_pow_eq_pow_val, hd2, Units.val_one, map_one]
      exact congrArg Subtype.val (gPrimeGammaStab_torsionFree τ₀ hindef.1 𝒪 hNeat c ⟨γ', hγ'_mem⟩ 2 two_pos hγ'2)
    · have hdisc : M.val.discr < 0 := by
        rw [Matrix.discr_fin_two, Matrix.trace_fin_two, hM_det]
        have h1 : M.val 0 0 - M.val 1 1 = 2 * M.val 1 0 * z'.re := by
          have : (M.val 0 0 - M.val 1 1 - 2 * M.val 1 0 * z'.re) * z'.im = 0 := by linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right z'.im_pos.ne')
        have h2 : M.val 0 1 = M.val 1 0 * (z'.re ^ 2 - z'.im ^ 2) + (M.val 1 1 - M.val 0 0) * z'.re := by
          linarith
        have h3 : (M.val 0 0 + M.val 1 1) ^ 2 - 4 * (M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0) =
            -4 * M.val 1 0 ^ 2 * z'.im ^ 2 := by
          rw [h2]; linear_combination (M.val 0 0 - M.val 1 1 - 2 * M.val 1 0 * z'.re) * h1
        rw [Matrix.det_fin_two] at hM_det
        have hpos : 0 < 4 * M.val 1 0 ^ 2 * z'.im ^ 2 :=
          mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hc0)) (sq_pos_of_ne_zero z'.im_pos.ne')
        linarith
      have hcard1 := gPrime_rat_elliptic_stabilizer_card_one τ₀ hindef hindef.1 𝒪 hNeat c hγ'_d₀ hdisc
      have hsub : Subsingleton {η : gPrimeGammaStab D d K c.out | η.1 * γ' * η.1⁻¹ = γ'} :=
        (Nat.card_eq_one_iff_unique.mp hcard1).1
      have hmem : (⟨γ', hγ'_mem⟩ : gPrimeGammaStab D d K c.out) ∈
          {η : gPrimeGammaStab D d K c.out | η.1 * γ' * η.1⁻¹ = γ'} := by simp
      have h1 : (⟨⟨γ', hγ'_mem⟩, hmem⟩ : {η : gPrimeGammaStab D d K c.out | η.1 * γ' * η.1⁻¹ = γ'}) =
          ⟨1, by simp⟩ := Subsingleton.elim _ _
      exact congrArg (fun x ↦ x.1.1) h1
  have hconj : δ * γ' * δ⁻¹ = γ := by dsimp only [γ']; group
  rw [← hconj, hγ'_one, mul_one, mul_inv_cancel]

/-- Openness of `carayolExtraLevelStab` in `carayolSimilAdelic D d`. -/
theorem isOpen_carayolExtraLevelStab {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) (N₁ r i_cut s : ℕ)
    (hN₁ : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b,
      ∀ v ∈ carayolSelfDualAdelicLat 𝒪 d α Q b, carayolAdelicPairing α u (N₁ • v) = 1)
    [Finite (carayolLevelQuot 𝒪 d α Q b N₁ r i_cut)]
    {α_lev : 𝓞 (cmCompositum F d)} (hα_ne : α_lev ≠ 0)
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    (ha_tor : ∀ j : Fin s,
      carayolCMInclAdelic D (cmCompositum F d)
        (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (α_lev : cmCompositum F d)) * a j ∈
        carayolSelfDualAdelicLat 𝒪 d α Q b) :
    IsOpen (carayolExtraLevelStab 𝒪 d α Q b N₁ (r ^ i_cut) s a : Set (carayolSimilAdelic D d)) := by
  obtain ⟨M_Y, hM_Y, hle⟩ :=
    exists_carayolCongruenceSimil_le_extraLevelStab hindef 𝒪 d α Q b N₁ r i_cut s hN₁ hα_ne ha_tor
  let U := carayolCongruenceSimil 𝒪 d M_Y
  have hU_open : IsOpen (U : Set (carayolSimilAdelic D d)) :=
    (carayolCongruenceSimil_open_and_stab 𝒪 d α Q b hM_Y).1
  let K := carayolExtraLevelStab 𝒪 d α Q b N₁ (r ^ i_cut) s a
  have hcont_mul (k : carayolSimilAdelic D d) : Continuous fun x : carayolSimilAdelic D d ↦ k⁻¹ * x := by
    refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _
    · change Continuous fun x : carayolSimilAdelic D d ↦ (k⁻¹ : carayolSimilAdelic D d).val.val * x.val.val
      exact (carayolAdelicAlg_continuous_mul_left _).comp (Units.continuous_iff.mp continuous_subtypeVal).1
    · have hinv : (fun x : carayolSimilAdelic D d ↦ ((k⁻¹ * x).val⁻¹ : _).val) =
          fun x ↦ (x.val⁻¹ : _).val * k.val.val := funext fun x ↦ carayolAdelicAlg_ext fun w ↦ by
        change carayolEvalAtE D _ w ((k⁻¹ * x)⁻¹ : carayolSimilAdelic D d).val.val = _
        rw [_root_.mul_inv_rev, inv_inv]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, RingHom.map_mul]
      change Continuous fun x : carayolSimilAdelic D d ↦ ((k⁻¹ * x).val⁻¹ : _).val
      rw [hinv]
      exact (carayolAdelicAlg_continuous_mul_right _).comp (Units.continuous_iff.mp continuous_subtypeVal).2
  have hunion : (K : Set (carayolSimilAdelic D d)) = ⋃ k ∈ K, (fun x ↦ k⁻¹ * x) ⁻¹' (U : Set _) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe]
    exact ⟨fun hx ↦ ⟨x, hx, by simp⟩,
      fun ⟨k, hk, hkx⟩ ↦ by simpa [mul_assoc] using K.mul_mem hk (hle hkx)⟩
  rw [hunion]
  exact isOpen_biUnion fun k _ ↦ hU_open.preimage (hcont_mul k)

end Lib.HilbertGalois.Carayol
