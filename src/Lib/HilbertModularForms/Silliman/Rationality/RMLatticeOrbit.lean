module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalEmbedding
public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups

/-!
# `𝓞_F`-Linear Period-Lattice Equivalences and `GammaPrincipal P 1 cl`-Orbits (`RMLatticeOrbit`)

Pure linear algebra behind the uniformisation orbit theorem:

1. `exists_realEmb_ne`: distinct infinite places are separated by an element of `𝓞 F`.
2. `apply_eq_mul_of_comm_rmIntAction`: a `ℂ`-linear endomorphism of `RMComplexSpace F` commuting
   with the diagonal `𝓞 F`-action is diagonal.
3. `exists_matrix_of_lattice_map`: such an endomorphism carrying `rmLattice 𝔠 τ₁` into
   `rmLattice 𝔠 τ₂` is given by a matrix `[[a, b], [c, d]]` with entries in
   `𝓞, 𝔟, 𝔟⁻¹, 𝓞` (`𝔟 = 𝔠⁻¹ 𝔡⁻¹`).
4. `exists_gammaPrincipal_one_smul_eq_of_lattice_equiv`: an `𝓞 F`-linear `ℂ`-linear equivalence
   between the period lattices of `τ₁` and `τ₂` yields `γ ∈ GammaPrincipal P 1 cl` with
   `γ • τ₂ = τ₁`.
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

section Diagonal

/-- Distinct infinite places of a totally real field are separated by an algebraic integer. -/
theorem exists_realEmb_ne {v w : InfinitePlace F} (h : v ≠ w) :
    ∃ d : 𝓞 F, realEmb v (d : F) ≠ realEmb w (d : F) := by
  by_contra! hall
  have hx (x : F) : realEmb v x = realEmb w x := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
    have ha : realEmb v (algebraMap (𝓞 F) F a) = realEmb w (algebraMap (𝓞 F) F a) := hall a
    have hb : realEmb v (algebraMap (𝓞 F) F b) = realEmb w (algebraMap (𝓞 F) F b) := hall b
    rw [map_div₀, map_div₀, ha, hb]
  have hemb : v.embedding = w.embedding := RingHom.ext fun x ↦ by
    rw [← embedding_of_isReal_apply (IsTotallyReal.isReal v),
      ← embedding_of_isReal_apply (IsTotallyReal.isReal w)]
    exact congrArg ((↑) : ℝ → ℂ) (hx x)
  exact h (by rw [← mk_embedding v, hemb, mk_embedding])

theorem rmIntAction_apply_apply (c : 𝓞 F) (z : RMComplexSpace F) (w : InfinitePlace F) :
    rmIntAction c z w = (realEmb w (c : F) : ℂ) * z w := by
  simp [rmIntAction]

/-- A `ℂ`-linear endomorphism of `RMComplexSpace F` commuting with the diagonal `𝓞 F`-action is
multiplication by the vector `Φ 1`. -/
theorem apply_eq_mul_of_comm_rmIntAction (Φ : RMComplexSpace F →L[ℂ] RMComplexSpace F)
    (hΦ : ∀ (d : 𝓞 F) (z : RMComplexSpace F), Φ (rmIntAction d z) = rmIntAction d (Φ z))
    (z : RMComplexSpace F) (w : InfinitePlace F) :
    Φ z w = Φ (fun _ ↦ 1) w * z w := by
  classical
  have hoff (v : InfinitePlace F) (hv : v ≠ w) : Φ (Pi.single v 1) w = 0 := by
    obtain ⟨d, hd⟩ := exists_realEmb_ne hv
    have h1 : rmIntAction d (Pi.single v (1 : ℂ)) =
        (realEmb v (d : F) : ℂ) • Pi.single v (1 : ℂ) := by
      ext u
      rw [rmIntAction_apply_apply, Pi.smul_apply, smul_eq_mul]
      by_cases huv : u = v
      · subst huv; simp
      · simp [Pi.single_eq_of_ne huv]
    have h2 := congrFun (hΦ d (Pi.single v 1)) w
    rw [h1, map_smul, Pi.smul_apply, smul_eq_mul, rmIntAction_apply_apply] at h2
    have h3 : ((realEmb v (d : F) : ℂ) - (realEmb w (d : F) : ℂ)) * Φ (Pi.single v 1) w = 0 := by
      rw [sub_mul, h2, sub_self]
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd (Complex.ofReal_injective (sub_eq_zero.mp h4)) hd
    · exact h4
  have hsum (y : RMComplexSpace F) : Φ y w = ∑ v, y v * Φ (Pi.single v 1) w := by
    have hy : y = ∑ v, y v • Pi.single v (1 : ℂ) := by
      conv_lhs => rw [← Finset.univ_sum_single y]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      ext u
      by_cases huv : u = v
      · subst huv; simp
      · simp [Pi.single_eq_of_ne huv]
    conv_lhs => rw [hy]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hsum z, hsum (fun _ ↦ 1),
    Finset.sum_eq_single w (fun v _ hv ↦ by rw [hoff v hv, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ w) h),
    Finset.sum_eq_single w (fun v _ hv ↦ by rw [hoff v hv, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ w) h)]
  ring

end Diagonal

section LatticeMap

theorem mem_rmLattice_iff {𝔠 : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {τ : HilbertHalfSpace F}
    {z : RMComplexSpace F} :
    z ∈ rmLattice 𝔠 τ ↔ ∃ v : Fin 2 → F, v 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      v 1 ∈ (𝔠 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * dual ℤ ℚ 1 ∧ rmPeriodMap τ v = z := by
  simp only [rmLattice, Submodule.mem_map, Submodule.restrictScalars_mem,
    mem_polarizationLattice, and_assoc]

theorem rmPeriodMap_apply (τ : HilbertHalfSpace F) (v : Fin 2 → F) (w : InfinitePlace F) :
    rmPeriodMap τ v w = (realEmb w (v 0) : ℂ) * (τ w : ℂ) + (realEmb w (v 1) : ℂ) :=
  rfl

/-- A diagonal-commuting `ℂ`-linear map carrying `rmLattice 𝔠 τ₁` into `rmLattice 𝔠 τ₂` is given
by a matrix `[[a, b], [c, d]]` with `a, d ∈ 𝓞`, `b ∈ 𝔟`, `c ∈ 𝔟⁻¹`, where `𝔟 = 𝔠⁻¹ 𝔡⁻¹`:
`Ψ(1)_w τ₁_w = a τ₂_w + b` and `Ψ(1)_w = c τ₂_w + d`. -/
theorem exists_matrix_of_lattice_map (𝔠 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {τ₁ τ₂ : HilbertHalfSpace F} (Ψ : RMComplexSpace F →L[ℂ] RMComplexSpace F)
    (hΨ : ∀ (d : 𝓞 F) (z : RMComplexSpace F), Ψ (rmIntAction d z) = rmIntAction d (Ψ z))
    (hlat : ∀ z, z ∈ rmLattice 𝔠 τ₁ → Ψ z ∈ rmLattice 𝔠 τ₂) :
    ∃ a b c d : F, a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      b ∈ (𝔠 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * dual ℤ ℚ 1 ∧
      c ∈ ((𝔠 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * dual ℤ ℚ 1)⁻¹ ∧
      d ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      ∀ w : InfinitePlace F,
        Ψ (fun _ ↦ 1) w * (τ₁ w : ℂ) = (realEmb w a : ℂ) * (τ₂ w : ℂ) + (realEmb w b : ℂ) ∧
        Ψ (fun _ ↦ 1) w = (realEmb w c : ℂ) * (τ₂ w : ℂ) + (realEmb w d : ℂ) := by
  set 𝔟 : FractionalIdeal (𝓞 F)⁰ F := (𝔠 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * dual ℤ ℚ 1 with h𝔟
  have h𝔟_ne : 𝔟 ≠ 0 := mul_ne_zero (inv_ne_zero 𝔠.ne_zero) (dual_ne_zero ℤ ℚ one_ne_zero)
  have hdiag := apply_eq_mul_of_comm_rmIntAction Ψ hΨ
  -- Image of the lattice vector `τ₁ = rmPeriodMap τ₁ ![1, 0]`.
  obtain ⟨v₁, hv₁0, hv₁1, hv₁⟩ := mem_rmLattice_iff.mp (hlat (rmPeriodMap τ₁ ![1, 0])
    (mem_rmLattice_iff.mpr ⟨![1, 0], one_mem_one _,
      (𝔟 : Submodule (𝓞 F) F).zero_mem, rfl⟩))
  have hτ (w : InfinitePlace F) : Ψ (fun _ ↦ 1) w * (τ₁ w : ℂ) =
      (realEmb w (v₁ 0) : ℂ) * (τ₂ w : ℂ) + (realEmb w (v₁ 1) : ℂ) := by
    have h := congrFun hv₁ w
    rw [rmPeriodMap_apply, hdiag, rmPeriodMap_apply] at h
    rw [h]; simp
  -- Images of the lattice vectors `t = rmPeriodMap τ₁ ![0, t]`, `t ∈ 𝔟`.
  have hB (t : F) (ht : t ∈ 𝔟) : ∃ v : Fin 2 → F, v 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      v 1 ∈ 𝔟 ∧ ∀ w : InfinitePlace F, (realEmb w (v 0) : ℂ) * (τ₂ w : ℂ) + (realEmb w (v 1) : ℂ) =
        Ψ (fun _ ↦ 1) w * (realEmb w t : ℂ) := by
    obtain ⟨v, hv0, hv1, hv⟩ := mem_rmLattice_iff.mp (hlat (rmPeriodMap τ₁ ![0, t])
      (mem_rmLattice_iff.mpr ⟨![0, t],
        ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).zero_mem, ht, rfl⟩))
    refine ⟨v, hv0, hv1, fun w ↦ ?_⟩
    have h := congrFun hv w
    rw [rmPeriodMap_apply, hdiag, rmPeriodMap_apply] at h
    rw [h]; simp
  obtain ⟨x₀, hx₀_ne, hx₀_mem⟩ := exists_ne_zero_mem_isInteger h𝔟_ne
  set t₀ : F := algebraMap (𝓞 F) F x₀ with ht₀
  have ht₀_ne : t₀ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr hx₀_ne
  obtain ⟨v₀, -, -, hv₀⟩ := hB t₀ hx₀_mem
  have hlam (w : InfinitePlace F) : Ψ (fun _ ↦ 1) w =
      (realEmb w (v₀ 0 / t₀) : ℂ) * (τ₂ w : ℂ) + (realEmb w (v₀ 1 / t₀) : ℂ) := by
    have ht₀w : (realEmb w t₀ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb w)).mpr ht₀_ne)
    rw [map_div₀, map_div₀, Complex.ofReal_div, Complex.ofReal_div, eq_comm, div_mul_eq_mul_div,
      ← add_div, div_eq_iff ht₀w]
    exact hv₀ w
  have hcd (t : F) (ht : t ∈ 𝔟) : v₀ 0 / t₀ * t ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      v₀ 1 / t₀ * t ∈ 𝔟 := by
    obtain ⟨v, hv0, hv1, hv⟩ := hB t ht
    have heq : ![v₀ 0 / t₀ * t, v₀ 1 / t₀ * t] = v := by
      refine rmPeriodMap_injective τ₂ (funext fun w ↦ ?_)
      rw [rmPeriodMap_apply, rmPeriodMap_apply, hv w, hlam w]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, Complex.ofReal_mul]
      ring
    rw [← heq] at hv0 hv1
    exact ⟨by simpa using hv0, by simpa using hv1⟩
  refine ⟨v₁ 0, v₁ 1, v₀ 0 / t₀, v₀ 1 / t₀, hv₁0, hv₁1,
    (mem_inv_iff h𝔟_ne).mpr fun t ht ↦ (hcd t ht).1, ?_, fun w ↦ ⟨hτ w, hlam w⟩⟩
  have hone : (1 : F) ∈ 𝔟 * 𝔟⁻¹ := by rw [mul_inv_cancel₀ h𝔟_ne]; exact one_mem_one _
  have hd1 : v₀ 1 / t₀ * 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    FractionalIdeal.mul_induction_on (C := fun x ↦ v₀ 1 / t₀ * x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
      hone
      (fun i hi j hj ↦ by
        rw [← mul_assoc, ← mul_inv_cancel₀ h𝔟_ne]
        exact mul_mem_mul (hcd i hi).2 hj)
      (fun x y hx hy ↦ by
        rw [mul_add]
        exact ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem hx hy)
  rwa [mul_one] at hd1

end LatticeMap

section Orbit

/-- **Lattice equivalence ⇒ modular orbit:** an `𝓞 F`-linear `ℂ`-linear equivalence `Φ` of
`RMComplexSpace F` with `Φ (rmLattice (P.t cl) τ₁) = rmLattice (P.t cl) τ₂` yields
`γ ∈ GammaPrincipal P 1 cl` (the full lattice stabiliser on the component `cl`) with
`γ • τ₂ = τ₁`. -/
theorem exists_gammaPrincipal_one_smul_eq_of_lattice_equiv (P : PolarizationData F)
    (cl : NarrowClassGroup F) {τ₁ τ₂ : HilbertHalfSpace F}
    (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F)
    (hΦ : ∀ (d : 𝓞 F) (z : RMComplexSpace F), Φ (rmIntAction d z) = rmIntAction d (Φ z))
    (hlat : ∀ z, z ∈ rmLattice (P.t cl) τ₁ → Φ z ∈ rmLattice (P.t cl) τ₂)
    (hlat' : ∀ z, z ∈ rmLattice (P.t cl) τ₂ → Φ.symm z ∈ rmLattice (P.t cl) τ₁) :
    ∃ γ ∈ GammaPrincipal P 1 cl, γ • τ₂ = τ₁ := by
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
    funext fun w ↦ ?_⟩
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

end Orbit

end Lib.HilbertModularForms.Silliman.Rationality
