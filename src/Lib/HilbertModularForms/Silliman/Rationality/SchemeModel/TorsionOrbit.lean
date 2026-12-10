module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalEmbedding
public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
import Lib.HilbertModularForms.Silliman.Rationality.RMLatticeOrbit

/-!
# Torsion Refinement of the Lattice Orbit Theorem (`SchemeModel.TorsionOrbit`)

Item (e) of the scheme-side inputs, lattice level. Let `𝔟 = (t_cl 𝔡)⁻¹`, so that
`rmLattice (P.t cl) τ = 𝓞 τ + 𝔟`, and let `Φ` be an `𝓞 F`-linear `ℂ`-linear equivalence between
the period lattices of `τ₁` and `τ₂`.

1. `exists_gammaPrincipal_one_smul_eq_and_action`: the matrix `γ ∈ GammaPrincipal P 1 cl` with
   `γ • τ₂ = τ₁` of `RMLatticeOrbit` can be chosen so that `Φ` acts on period coordinates by
   right multiplication with `γ`: `Φ (v₀ τ₁ + v₁) = (v₀ a + v₁ c) τ₂ + (v₀ b + v₁ d)`.
2. `exists_gammaPrincipal_smul_eq_of_torsion_congr`: if `Φ` carries every `𝔪`-torsion point
   `v₀ τ₁ + v₁` (`v ∈ 𝔪⁻¹ ⊕ 𝔟 𝔪⁻¹`) to the torsion point of `τ₂` with the same coordinates modulo
   the lattice — i.e. `Φ` preserves the standard full level-`𝔪` structure — then
   `γ ∈ GammaPrincipal P 𝔪 cl`. Valid for every nonzero integral ideal `𝔪` (even or odd).
3. `exists_gamma_smul_eq_of_torsion_congr`: if `Φ` only preserves the `τ`-independent torsion
   points `t ∈ 𝔟 𝔫⁻¹ / 𝔟` (the `Γ₁(𝔫)`-structure), then `γ ∈ Gamma P 𝔫 cl`.
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace FractionalIdeal
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  TauCeti TauCeti.HilbertModular
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Lattice equivalence ⇒ modular orbit, with the action on period coordinates:** the matrix
`γ ∈ GammaPrincipal P 1 cl` with `γ • τ₂ = τ₁` attached to an `𝓞 F`-linear lattice equivalence
`Φ` satisfies `Φ (rmPeriodMap τ₁ v) = rmPeriodMap τ₂ (v ᵥ* γ)`. -/
theorem exists_gammaPrincipal_one_smul_eq_and_action (P : PolarizationData F)
    (cl : NarrowClassGroup F) {τ₁ τ₂ : HilbertHalfSpace F}
    (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F)
    (hΦ : ∀ (d : 𝓞 F) (z : RMComplexSpace F), Φ (rmIntAction d z) = rmIntAction d (Φ z))
    (hlat : ∀ z, z ∈ rmLattice (P.t cl) τ₁ → Φ z ∈ rmLattice (P.t cl) τ₂)
    (hlat' : ∀ z, z ∈ rmLattice (P.t cl) τ₂ → Φ.symm z ∈ rmLattice (P.t cl) τ₁) :
    ∃ γ ∈ GammaPrincipal P 1 cl, γ • τ₂ = τ₁ ∧
      ∀ v : Fin 2 → F, Φ (rmPeriodMap τ₁ v) = rmPeriodMap τ₂
        ![v 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 0 + v 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0,
          v 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 + v 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 1] := by
  set 𝔟 : FractionalIdeal (𝓞 F)⁰ F :=
    ((P.t cl : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * dual ℤ ℚ 1 with h𝔟
  have h𝔟_ne : 𝔟 ≠ 0 :=
    mul_ne_zero (inv_ne_zero (P.t cl).ne_zero) (dual_ne_zero ℤ ℚ one_ne_zero)
  have hΦ' (d : 𝓞 F) (z : RMComplexSpace F) :
      Φ.symm (rmIntAction d z) = rmIntAction d (Φ.symm z) :=
    Φ.injective (by rw [Φ.apply_symm_apply, hΦ, Φ.apply_symm_apply])
  obtain ⟨a, b, c, d, ha, hb, hc, hd, h⟩ :=
    exists_matrix_of_lattice_map (P.t cl) (Φ : RMComplexSpace F →L[ℂ] RMComplexSpace F) hΦ hlat
  obtain ⟨a', b', c', d', ha', hb', hc', hd', h'⟩ :=
    exists_matrix_of_lattice_map (P.t cl) (Φ.symm : RMComplexSpace F →L[ℂ] RMComplexSpace F)
      hΦ' hlat'
  simp only [ContinuousLinearEquiv.coe_coe] at h h'
  -- `lam = Φ 1`, `mu = Φ⁻¹ 1` are pointwise inverse.
  have hmul (w : InfinitePlace F) : Φ (fun _ ↦ 1) w * Φ.symm (fun _ ↦ 1) w = 1 := by
    have h1 := apply_eq_mul_of_comm_rmIntAction (Φ : RMComplexSpace F →L[ℂ] RMComplexSpace F) hΦ
      (Φ.symm (fun _ ↦ 1)) w
    rw [ContinuousLinearEquiv.coe_coe, Φ.apply_symm_apply] at h1
    exact h1.symm
  -- Matrix identities via injectivity of `rmPeriodMap τ₂`.
  have hE1 : ![c' * a + d' * c, c' * b + d' * d] = ![(0 : F), 1] := by
    refine rmPeriodMap_injective τ₂ (funext fun w ↦ ?_)
    rw [rmPeriodMap_apply, rmPeriodMap_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_zero, map_one,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero, Complex.ofReal_one, zero_mul,
      zero_add]
    linear_combination -(realEmb w c' : ℂ) * (h w).1 - (realEmb w d' : ℂ) * (h w).2 -
      Φ (fun _ ↦ 1) w * (h' w).2 + hmul w
  have hE2 : ![a' * a + b' * c, a' * b + b' * d] = ![(1 : F), 0] := by
    refine rmPeriodMap_injective τ₂ (funext fun w ↦ ?_)
    rw [rmPeriodMap_apply, rmPeriodMap_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_zero, map_one,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero, Complex.ofReal_one, one_mul,
      add_zero]
    linear_combination -(realEmb w a' : ℂ) * (h w).1 - (realEmb w b' : ℂ) * (h w).2 -
      Φ (fun _ ↦ 1) w * (h' w).1 + (τ₂ w : ℂ) * hmul w
  have h3 : c' * a + d' * c = 0 := by simpa using congrFun hE1 0
  have h4 : c' * b + d' * d = 1 := by simpa using congrFun hE1 1
  have h1 : a' * a + b' * c = 1 := by simpa using congrFun hE2 0
  have h2 : a' * b + b' * d = 0 := by simpa using congrFun hE2 1
  have hdet : (a' * d' - b' * c') * (a * d - b * c) = 1 := by
    linear_combination (c' * b + d' * d) * h1 + h4 - (c' * a + d' * c) * h2
  -- Integrality of the determinants.
  have hint {a b c d : F} (ha : a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) (hb : b ∈ 𝔟) (hc : c ∈ 𝔟⁻¹)
      (hd : d ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
      a * d - b * c ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 : a * d ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by simpa using mul_mem_mul ha hd
    have h2 : b * c ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have := mul_mem_mul hb hc
      rwa [mul_inv_cancel₀ h𝔟_ne] at this
    exact ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem h1 h2
  obtain ⟨x, hx⟩ := (mem_one_iff (𝓞 F)⁰).mp (hint ha hb hc hd)
  obtain ⟨x', hx'⟩ := (mem_one_iff (𝓞 F)⁰).mp (hint ha' hb' hc' hd')
  have hxx' : x' * x = 1 := IsFractionRing.injective (𝓞 F) F (by
    rw [map_mul, hx, hx', hdet, map_one])
  let u : (𝓞 F)ˣ := ⟨x, x', by rw [mul_comm]; exact hxx', hxx'⟩
  have hD_ne : a * d - b * c ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hdet; exact zero_ne_one hdet
  -- Total positivity of the determinant.
  have hlam_ne (w : InfinitePlace F) : Φ (fun _ ↦ 1) w ≠ 0 := left_ne_zero_of_mul_eq_one (hmul w)
  have hpos (w : InfinitePlace F) : 0 < realEmb w (a * d - b * c) := by
    have him₁ := (τ₁ w).im_pos
    have him₂ := (τ₂ w).im_pos
    have hns : 0 < Complex.normSq (Φ (fun _ ↦ 1) w) := Complex.normSq_pos.mpr (hlam_ne w)
    have key : (((τ₁ w : ℂ)) * Φ (fun _ ↦ 1) w * (starRingEnd ℂ) (Φ (fun _ ↦ 1) w)).im =
        (τ₁ w).im * Complex.normSq (Φ (fun _ ↦ 1) w) := by
      rw [mul_assoc, Complex.mul_conj, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add, UpperHalfPlane.coe_im]
    have key2 : (((τ₁ w : ℂ)) * Φ (fun _ ↦ 1) w * (starRingEnd ℂ) (Φ (fun _ ↦ 1) w)).im =
        realEmb w (a * d - b * c) * (τ₂ w).im := by
      rw [mul_comm (τ₁ w : ℂ), (h w).1]
      conv_lhs => rw [(h w).2]
      simp only [map_add, map_mul, map_sub, Complex.conj_ofReal, Complex.add_im, Complex.mul_im,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
      ring
    have hprod : 0 < realEmb w (a * d - b * c) * (τ₂ w).im := by
      rw [← key2, key]; exact mul_pos him₁ hns
    exact (mul_pos_iff_of_pos_right him₂).mp hprod
  let γ : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d]
    (by rw [Matrix.det_fin_two_of]; exact hD_ne)
  have hγ_det : (γ.det : F) = a * d - b * c := by
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    exact Matrix.det_fin_two_of a b c d
  have hγ_pos : γ ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, hγ_det]
    exact isTotallyPositive_iff.mpr fun w _ ↦ hpos w
  have h𝔪 : (((1 : (Ideal (𝓞 F))⁰) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
    rw [Submonoid.coe_one, Ideal.one_eq_top, coeIdeal_top]
  have hper : (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) = 𝔟 := by
    rw [periodIdeal, coe_polarizationCoordinateIdeal]
  refine ⟨γ, (mem_GammaPrincipal_iff P 1 cl).mpr ⟨hγ_pos, ha, ?_, ?_, ?_, hd, ?_, u, ?_⟩,
    funext fun w ↦ ?_, fun v ↦ funext fun w ↦ ?_⟩
  · rw [h𝔪]
    exact ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem ha (one_mem_one _)
  · rw [h𝔪, mul_one, hper]; exact hb
  · rw [h𝔪, mul_one, hper]; exact hc
  · rw [h𝔪]
    exact ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem hd (one_mem_one _)
  · exact Units.ext (by rw [hγ_det, ← hx]; rfl)
  · apply UpperHalfPlane.ext
    rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hγ_pos w)]
    have hnum : UpperHalfPlane.num (toGLReal w γ) (τ₂ w) =
        (realEmb w a : ℂ) * (τ₂ w : ℂ) + (realEmb w b : ℂ) := rfl
    have hden : UpperHalfPlane.denom (toGLReal w γ) (τ₂ w) =
        (realEmb w c : ℂ) * (τ₂ w : ℂ) + (realEmb w d : ℂ) := rfl
    rw [hnum, hden, ← (h w).1, ← (h w).2, mul_div_cancel_left₀ _ (hlam_ne w)]
  · have hdiag := apply_eq_mul_of_comm_rmIntAction
      (Φ : RMComplexSpace F →L[ℂ] RMComplexSpace F) hΦ (rmPeriodMap τ₁ v) w
    rw [ContinuousLinearEquiv.coe_coe] at hdiag
    rw [hdiag, rmPeriodMap_apply, rmPeriodMap_apply]
    change Φ (fun _ ↦ 1) w * ((realEmb w (v 0) : ℂ) * (τ₁ w : ℂ) + (realEmb w (v 1) : ℂ)) =
      (realEmb w (v 0 * a + v 1 * c) : ℂ) * (τ₂ w : ℂ) + (realEmb w (v 0 * b + v 1 * d) : ℂ)
    simp only [map_add, map_mul, Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination (realEmb w (v 0) : ℂ) * (h w).1 + (realEmb w (v 1) : ℂ) * (h w).2

omit [NumberField.IsTotallyReal F] in
/-- For fractional ideals of a Dedekind domain: `J x ⊆ I` implies `x ∈ I J⁻¹`. -/
theorem mem_mul_inv_of_forall_mul_mem {I J : FractionalIdeal (𝓞 F)⁰ F} (hJ : J ≠ 0) {x : F}
    (h : ∀ t ∈ J, t * x ∈ I) : x ∈ I * J⁻¹ := by
  rw [← div_eq_mul_inv, mem_div_iff_of_ne_zero hJ]
  exact fun y hy ↦ by rw [mul_comm]; exact h y hy

/-- **Torsion refinement (full level `𝔪`):** if the lattice equivalence `Φ` maps every
`𝔪`-torsion point `rmPeriodMap τ₁ v`, `v ∈ 𝔪⁻¹ ⊕ 𝔟 𝔪⁻¹`, to the torsion point
`rmPeriodMap τ₂ v` modulo `rmLattice (P.t cl) τ₂`, then `γ • τ₂ = τ₁` for some
`γ ∈ GammaPrincipal P 𝔪 cl`. No parity assumption on `𝔪`. -/
theorem exists_gammaPrincipal_smul_eq_of_torsion_congr (P : PolarizationData F)
    (cl : NarrowClassGroup F) (𝔪 : (Ideal (𝓞 F))⁰) {τ₁ τ₂ : HilbertHalfSpace F}
    (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F)
    (hΦ : ∀ (d : 𝓞 F) (z : RMComplexSpace F), Φ (rmIntAction d z) = rmIntAction d (Φ z))
    (hlat : ∀ z, z ∈ rmLattice (P.t cl) τ₁ → Φ z ∈ rmLattice (P.t cl) τ₂)
    (hlat' : ∀ z, z ∈ rmLattice (P.t cl) τ₂ → Φ.symm z ∈ rmLattice (P.t cl) τ₁)
    (htors : ∀ v : Fin 2 → F, v 0 ∈ ((𝔪.1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ →
      v 1 ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) *
        ((𝔪.1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ →
      Φ (rmPeriodMap τ₁ v) - rmPeriodMap τ₂ v ∈ rmLattice (P.t cl) τ₂) :
    ∃ γ ∈ GammaPrincipal P 𝔪 cl, γ • τ₂ = τ₁ := by
  obtain ⟨γ, hγ, hγτ, hact⟩ := exists_gammaPrincipal_one_smul_eq_and_action P cl Φ hΦ hlat hlat'
  refine ⟨γ, ?_, hγτ⟩
  set 𝔟 : FractionalIdeal (𝓞 F)⁰ F := (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) with h𝔟
  set M : FractionalIdeal (𝓞 F)⁰ F := (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) with hM
  have h𝔟_ne : 𝔟 ≠ 0 := (periodIdeal P cl).ne_zero
  have hM_ne : M ≠ 0 := by
    rw [hM, Ne, coeIdeal_eq_zero]
    simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
  have hper : 𝔟 = (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * dual ℤ ℚ 1 := by
    rw [h𝔟, periodIdeal, coe_polarizationCoordinateIdeal]
  -- Coordinates of `Φ (period₁ v) - period₂ v` lie in `𝓞 ⊕ 𝔟`.
  have hcoord (v : Fin 2 → F) (h0 : v 0 ∈ M⁻¹) (h1 : v 1 ∈ 𝔟 * M⁻¹) :
      v 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 0 + v 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 - v 0 ∈
          (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
        v 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 + v 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 1 - v 1 ∈
          𝔟 := by
    obtain ⟨u, hu0, hu1, hu⟩ := mem_rmLattice_iff.mp (htors v h0 h1)
    rw [hact v, ← map_sub] at hu
    have hEq := rmPeriodMap_injective τ₂ hu
    rw [← hper] at hu1
    have e0 := congrFun hEq 0
    have e1 := congrFun hEq 1
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    exact ⟨e0 ▸ hu0, e1 ▸ hu1⟩
  obtain ⟨hpos, h00, -, h01, h10, h11, -, hdet⟩ := (mem_GammaPrincipal_iff P 1 cl).mp hγ
  have hMM : M * M⁻¹ = 1 := mul_inv_cancel₀ hM_ne
  refine (mem_GammaPrincipal_iff P 𝔪 cl).mpr ⟨hpos, h00, ?_, ?_, ?_, h11, ?_, hdet⟩
  · have := mem_mul_inv_of_forall_mul_mem (I := 1) (J := M⁻¹) (inv_ne_zero hM_ne)
      (x := (γ : Matrix (Fin 2) (Fin 2) F) 0 0 - 1) fun t ht ↦ by
        have := (hcoord ![t, 0] ht (zero_mem _)).1
        simpa [mul_sub] using this
    rwa [one_mul, inv_inv] at this
  · have := mem_mul_inv_of_forall_mul_mem (I := 𝔟) (J := M⁻¹) (inv_ne_zero hM_ne)
      (x := (γ : Matrix (Fin 2) (Fin 2) F) 0 1) fun t ht ↦ by
        have := (hcoord ![t, 0] ht (zero_mem _)).2
        simpa using this
    rwa [inv_inv] at this
  · have := mem_mul_inv_of_forall_mul_mem (I := 1) (J := 𝔟 * M⁻¹)
      (mul_ne_zero h𝔟_ne (inv_ne_zero hM_ne))
      (x := (γ : Matrix (Fin 2) (Fin 2) F) 1 0) fun t ht ↦ by
        have := (hcoord ![0, t] (zero_mem _) ht).1
        simpa using this
    rwa [one_mul, mul_inv, inv_inv] at this
  · have := mem_mul_inv_of_forall_mul_mem (I := 𝔟) (J := 𝔟 * M⁻¹)
      (mul_ne_zero h𝔟_ne (inv_ne_zero hM_ne))
      (x := (γ : Matrix (Fin 2) (Fin 2) F) 1 1 - 1) fun t ht ↦ by
        have := (hcoord ![0, t] (zero_mem _) ht).2
        simpa [mul_sub] using this
    rwa [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ h𝔟_ne, one_mul] at this

/-- **Torsion refinement (`Γ₁(𝔫)`-structure):** if the lattice equivalence `Φ` fixes modulo
`rmLattice (P.t cl) τ₂` the `τ`-independent `𝔫`-torsion points `rmPeriodMap τ ![0, t]`,
`t ∈ 𝔟 𝔫⁻¹`, then `γ • τ₂ = τ₁` for some `γ ∈ Gamma P 𝔫 cl`. No parity assumption on `𝔫`. -/
theorem exists_gamma_smul_eq_of_torsion_congr (P : PolarizationData F)
    (cl : NarrowClassGroup F) (𝔫 : (Ideal (𝓞 F))⁰) {τ₁ τ₂ : HilbertHalfSpace F}
    (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F)
    (hΦ : ∀ (d : 𝓞 F) (z : RMComplexSpace F), Φ (rmIntAction d z) = rmIntAction d (Φ z))
    (hlat : ∀ z, z ∈ rmLattice (P.t cl) τ₁ → Φ z ∈ rmLattice (P.t cl) τ₂)
    (hlat' : ∀ z, z ∈ rmLattice (P.t cl) τ₂ → Φ.symm z ∈ rmLattice (P.t cl) τ₁)
    (htors : ∀ t : F, t ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) *
        ((𝔫.1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ →
      Φ (rmPeriodMap τ₁ ![0, t]) - rmPeriodMap τ₂ ![0, t] ∈ rmLattice (P.t cl) τ₂) :
    ∃ γ ∈ Gamma P 𝔫 cl, γ • τ₂ = τ₁ := by
  obtain ⟨γ, hγ, hγτ, hact⟩ := exists_gammaPrincipal_one_smul_eq_and_action P cl Φ hΦ hlat hlat'
  refine ⟨γ, ?_, hγτ⟩
  set 𝔟 : FractionalIdeal (𝓞 F)⁰ F := (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) with h𝔟
  set M : FractionalIdeal (𝓞 F)⁰ F := (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) with hM
  have h𝔟_ne : 𝔟 ≠ 0 := (periodIdeal P cl).ne_zero
  have hM_ne : M ≠ 0 := by
    rw [hM, Ne, coeIdeal_eq_zero]
    simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have hper : 𝔟 = (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * dual ℤ ℚ 1 := by
    rw [h𝔟, periodIdeal, coe_polarizationCoordinateIdeal]
  have hcoord (t : F) (ht : t ∈ 𝔟 * M⁻¹) :
      t * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
        t * ((γ : Matrix (Fin 2) (Fin 2) F) 1 1 - 1) ∈ 𝔟 := by
    obtain ⟨u, hu0, hu1, hu⟩ := mem_rmLattice_iff.mp (htors t ht)
    rw [hact ![0, t], ← map_sub] at hu
    have hEq := rmPeriodMap_injective τ₂ hu
    rw [← hper] at hu1
    have e0 := congrFun hEq 0
    have e1 := congrFun hEq 1
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add,
      sub_zero] at e0 e1
    exact ⟨e0 ▸ hu0, by rw [mul_sub, mul_one]; exact e1 ▸ hu1⟩
  obtain ⟨hpos, h00, -, h01, h10, h11, -, hdet⟩ := (mem_GammaPrincipal_iff P 1 cl).mp hγ
  have h𝔪 : (((1 : (Ideal (𝓞 F))⁰) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
    rw [Submonoid.coe_one, Ideal.one_eq_top, coeIdeal_top]
  rw [h𝔪, mul_one] at h01
  refine (mem_Gamma_iff P 𝔫 cl).mpr ⟨hpos, h00, h01, ?_, h11, ?_, hdet⟩
  · have := mem_mul_inv_of_forall_mul_mem (I := 1) (J := 𝔟 * M⁻¹)
      (mul_ne_zero h𝔟_ne (inv_ne_zero hM_ne))
      (x := (γ : Matrix (Fin 2) (Fin 2) F) 1 0) fun t ht ↦ (hcoord t ht).1
    rwa [one_mul, mul_inv, inv_inv] at this
  · have := mem_mul_inv_of_forall_mul_mem (I := 𝔟) (J := 𝔟 * M⁻¹)
      (mul_ne_zero h𝔟_ne (inv_ne_zero hM_ne))
      (x := (γ : Matrix (Fin 2) (Fin 2) F) 1 1 - 1) fun t ht ↦ (hcoord t ht).2
    rwa [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ h𝔟_ne, one_mul] at this

end Lib.HilbertModularForms.Silliman.Rationality
