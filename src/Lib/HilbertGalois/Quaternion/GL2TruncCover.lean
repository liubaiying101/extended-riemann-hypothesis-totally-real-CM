module

public import Lib.HilbertGalois.Quaternion.HilbertQuotMeasure
public import Lib.HilbertGalois.Quaternion.SiegelTrunc
import Lib.HilbertGalois.Quaternion.BergmanPoincareKernel
import Lib.HilbertModularForms.Analytic.FourierShift
import Lib.HilbertModularForms.FiniteDim.Sturm
import Lib.HilbertModularForms.Petersson.FiniteVolume
import Lib.Speed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Shared Siegel cover, compact cover of `siegelTruncSet`, and diagonal Bergman invariance

Round-6 shared helper skeleton:
* `GL2PlusQuot 𝔫`: `GL₂⁺(F) / (Z_{K₁(𝔫)} ∩ GL₂⁺(F))` with `projGamma P 𝔫 c` conjugation action.
* `bergmanDiagArch` and `bergmanDiag`: diagonal Bergman kernel summand and its center/conjugation
  invariance (`bergmanDiagArch_mul_center`, `bergmanDiagArch_conj_smul`, `bergmanDiag_conj_smul`).
* `exists_siegel_fund_cover`: finite Siegel cover `(y₀, R, S)` of `ℍ^F` mod `projGamma P 𝔫 c`.
* `exists_compact_cover_siegelTruncSet`: compact `K` covering `siegelTruncSet P c T` mod
  `projGamma P 𝔫 c`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Projective quotient `GL₂⁺(F) / (Z_{K₁(𝔫)} ∩ GL₂⁺(F))`. -/
abbrev GL2PlusQuot (𝔫 : (Ideal (𝓞 F))⁰) : Type _ :=
  GL2Plus F ⧸ (gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F)

/-- Conjugation action of `projGamma P 𝔫 c` on `GL2PlusQuot 𝔫`. -/
instance instMulActionProjGammaGL2PlusQuot (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : MulAction (projGamma P 𝔫 c) (GL2PlusQuot 𝔫) where
  smul q y := Quotient.liftOn₂' q y
    (fun (δ : Gamma P 𝔫 c) (γ : GL2Plus F) ↦
      QuotientGroup.mk (⟨δ.1 * γ.1 * δ.1⁻¹, by
        rw [mem_GL2Plus_iff]; simp only [map_mul, map_inv, mul_inv_cancel_comm]
        exact mem_GL2Plus_iff.mp γ.2⟩ : GL2Plus F))
    (fun δ₁ γ₁ δ₂ γ₂ hδ hγ ↦ by
      obtain ⟨⟨a, ha⟩, _⟩ := Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hδ)
      have hδ₂ : δ₂.1 = δ₁.1 * Matrix.GeneralLinearGroup.scalar (Fin 2) a := by
        have h1 : δ₁.1⁻¹ * δ₂.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) a := ha.symm
        rw [← h1, mul_inv_cancel_left]
      have hcomm (x : GL (Fin 2) F) : x * Matrix.GeneralLinearGroup.scalar (Fin 2) a =
          Matrix.GeneralLinearGroup.scalar (Fin 2) a * x :=
        Units.ext (Matrix.ext fun i j ↦ by simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm])
      apply QuotientGroup.eq.mpr
      show (δ₁.1 * γ₁.1 * δ₁.1⁻¹)⁻¹ * (δ₂.1 * γ₂.1 * δ₂.1⁻¹) ∈ gl2CenterUnitsIn 𝔫
      have hconj_eq : δ₂.1 * γ₂.1 * δ₂.1⁻¹ = δ₁.1 * γ₂.1 * δ₁.1⁻¹ := by
        rw [hδ₂, mul_inv_rev, mul_assoc δ₁.1, mul_assoc, ← hcomm γ₂.1, ← mul_assoc _ _ δ₁.1⁻¹,
          mul_inv_cancel_right, mul_assoc]
      rw [hconj_eq, show (δ₁.1 * γ₁.1 * δ₁.1⁻¹)⁻¹ * (δ₁.1 * γ₂.1 * δ₁.1⁻¹) =
        δ₁.1 * (γ₁.1⁻¹ * γ₂.1) * δ₁.1⁻¹ by group]
      exact (instNormal_gl2CenterUnitsIn 𝔫).conj_mem _
        (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hγ)) δ₁.1)
  one_smul y := QuotientGroup.induction_on y fun γ ↦ by
    change QuotientGroup.mk (⟨1 * γ.1 * 1⁻¹, _⟩ : GL2Plus F) = QuotientGroup.mk γ
    congr 1; apply Subtype.ext; group
  mul_smul q₁ q₂ y := QuotientGroup.induction_on q₁ fun δ₁ ↦
    QuotientGroup.induction_on q₂ fun δ₂ ↦ QuotientGroup.induction_on y fun γ ↦ by
      rw [← QuotientGroup.mk_mul]
      change QuotientGroup.mk (⟨(δ₁.1 * δ₂.1) * γ.1 * (δ₁.1 * δ₂.1)⁻¹, _⟩ : GL2Plus F) =
        QuotientGroup.mk (⟨δ₁.1 * (δ₂.1 * γ.1 * δ₂.1⁻¹) * δ₁.1⁻¹, _⟩ : GL2Plus F)
      congr 1; apply Subtype.ext; group

/-- Archimedean diagonal Bergman factor `K_k(z, γ • z) * conj(j_k(γ, z)) * (prodIm z)^k`. -/
def bergmanDiagArch (k : ℕ) (γ : GL (Fin 2) F) (z : HilbertHalfSpace F) : ℂ :=
  bergmanKernel F k z (γ • z) * conj (automorphyFactor (k : ℤ) γ z) * ((prodIm z) ^ k : ℂ)

/-- Full diagonal Bergman summand `φ(g_c⁻¹ γ g_c) * bergmanDiagArch k γ z`. -/
def bergmanDiag (P : PolarizationData F) (k : ℕ)
    (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) (c : NarrowClassGroup F)
    (γ : GL (Fin 2) F) (z : HilbertHalfSpace F) : ℂ :=
  φ ((componentRep P c)⁻¹ * diagEmb γ * componentRep P c) * bergmanDiagArch k γ z

private lemma automorphyFactor_one (k : ℕ) (z : HilbertHalfSpace F) :
    automorphyFactor (k : ℤ) 1 z = 1 := by
  simpa [slash] using congrFun (slash_one (k : ℤ) (fun _ ↦ (1 : ℂ))) z

private lemma automorphyFactor_mul (k : ℕ) {g₁ g₂ : GL (Fin 2) F}
    (hg₁ : g₁ ∈ GL2Plus F) (hg₂ : g₂ ∈ GL2Plus F) (z : HilbertHalfSpace F) :
    automorphyFactor (k : ℤ) (g₁ * g₂) z =
      automorphyFactor (k : ℤ) g₁ (g₂ • z) * automorphyFactor (k : ℤ) g₂ z := by
  simpa [slash, mul_comm] using congrFun (slash_mul (k : ℤ) hg₁ hg₂ (fun _ ↦ (1 : ℂ))) z

theorem bergmanDiagArch_mul_center {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {γ a : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (ha : a ∈ gl2CenterUnitsIn 𝔫)
    (z : HilbertHalfSpace F) :
    bergmanDiagArch k (γ * a) z = bergmanDiagArch k γ z := by
  have ha' := ha
  obtain ⟨⟨α, hα⟩, _⟩ := ha'
  have ha_pos : a ∈ GL2Plus F := by
    rw [← hα, mem_GL2Plus_iff, Matrix.GeneralLinearGroup.det_scalar]
    exact NumberField.isTotallyPositive_sq α.ne_zero
  have ha_smul : a • z = z :=
    smul_eq_self_of_mem_center (Subgroup.mem_center_iff.mpr fun M ↦ Units.ext (Matrix.ext fun i j ↦ by
      simp [← hα, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal,
        Matrix.diagonal_mul, mul_comm])) z
  rw [bergmanDiagArch, bergmanDiagArch, mul_smul, ha_smul, automorphyFactor_mul k hγ ha_pos z,
    ha_smul, automorphyFactor_gl2CenterUnitsIn k 𝔫 hZ ha z, mul_one]

theorem bergmanDiagArch_conj_smul (k : ℕ) {σ γ : GL (Fin 2) F}
    (hσ : σ ∈ GL2Plus F) (hγ : γ ∈ GL2Plus F) (z : HilbertHalfSpace F) :
    bergmanDiagArch k (σ * γ * σ⁻¹) (σ • z) = bergmanDiagArch k γ z := by
  have hσ_inv : σ⁻¹ ∈ GL2Plus F := (GL2Plus F).inv_mem hσ
  have hσγ : σ * γ ∈ GL2Plus F := (GL2Plus F).mul_mem hσ hγ
  have hsmul : (σ * γ * σ⁻¹) • (σ • z) = σ • (γ • z) := by
    rw [← mul_smul, show (σ * γ * σ⁻¹) * σ = σ * γ by group, mul_smul]
  have hinv_cancel : automorphyFactor (k : ℤ) σ⁻¹ (σ • z) * automorphyFactor (k : ℤ) σ z = 1 := by
    rw [← automorphyFactor_mul k hσ_inv hσ z, inv_mul_cancel, automorphyFactor_one]
  have hconj_inv : conj (automorphyFactor (k : ℤ) σ⁻¹ (σ • z)) *
      conj (automorphyFactor (k : ℤ) σ z) = 1 := by
    rw [← map_mul, hinv_cancel, map_one]
  rw [bergmanDiagArch, bergmanDiagArch, hsmul, automorphyFactor_mul k hσγ hσ_inv (σ • z),
    inv_smul_smul, automorphyFactor_mul k hσ hγ z, map_mul, map_mul, prodIm_smul_eq k hσ z]
  calc bergmanKernel F k (σ • z) (σ • (γ • z)) *
        (conj (automorphyFactor (k : ℤ) σ (γ • z)) * conj (automorphyFactor (k : ℤ) γ z) *
          conj (automorphyFactor (k : ℤ) σ⁻¹ (σ • z))) *
        (automorphyFactor (k : ℤ) σ z * conj (automorphyFactor (k : ℤ) σ z) * ((prodIm z) ^ k : ℂ))
      = (bergmanKernel F k (σ • z) (σ • (γ • z)) * automorphyFactor (k : ℤ) σ z *
          conj (automorphyFactor (k : ℤ) σ (γ • z))) *
          (conj (automorphyFactor (k : ℤ) σ⁻¹ (σ • z)) * conj (automorphyFactor (k : ℤ) σ z)) *
          conj (automorphyFactor (k : ℤ) γ z) * ((prodIm z) ^ k : ℂ) := by ring
    _ = bergmanKernel F k z (γ • z) * 1 * conj (automorphyFactor (k : ℤ) γ z) *
          ((prodIm z) ^ k : ℂ) := by
        rw [bergmanKernel_smul k hσ z (γ • z), hconj_inv]
    _ = bergmanKernel F k z (γ • z) * conj (automorphyFactor (k : ℤ) γ z) *
          ((prodIm z) ^ k : ℂ) := by ring

theorem bergmanDiag_conj_smul (P : PolarizationData F) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c : NarrowClassGroup F) {δ γ : GL (Fin 2) F}
    (hδ : δ ∈ Gamma P 𝔫 c) (hγ : γ ∈ GL2Plus F) (z : HilbertHalfSpace F) :
    bergmanDiag P k φ c (δ * γ * δ⁻¹) (δ • z) = bergmanDiag P k φ c γ z := by
  have hδ_pos : δ ∈ GL2Plus F := ((mem_Gamma_iff P 𝔫 c).mp hδ).1
  obtain ⟨u, hu, hu_eq⟩ := hδ.2
  have hconj : (componentRep P c)⁻¹ * diagEmb δ * componentRep P c = u := by
    have h1 : componentRep P c * u * (componentRep P c)⁻¹ = diagEmb δ := hu_eq
    rw [← h1]; group
  have hconj_inv : (componentRep P c)⁻¹ * diagEmb δ⁻¹ * componentRep P c = u⁻¹ := by
    rw [map_inv, ← hconj]; group
  have harg : (componentRep P c)⁻¹ * diagEmb (δ * γ * δ⁻¹) * componentRep P c =
      u * ((componentRep P c)⁻¹ * diagEmb γ * componentRep P c) * u⁻¹ := by
    rw [show (componentRep P c)⁻¹ * diagEmb (δ * γ * δ⁻¹) * componentRep P c =
        ((componentRep P c)⁻¹ * diagEmb δ * componentRep P c) *
          ((componentRep P c)⁻¹ * diagEmb γ * componentRep P c) *
          ((componentRep P c)⁻¹ * diagEmb δ⁻¹ * componentRep P c) by
      simp only [map_mul]; group, hconj, hconj_inv]
  rw [bergmanDiag, bergmanDiag, harg, hφ.2.1 u⁻¹ ((K1 𝔫).inv_mem hu), hφ.1 u hu,
    bergmanDiagArch_conj_smul k hδ_pos hγ z]

/-- Finite Siegel fundamental cover of `HilbertHalfSpace F` modulo `projGamma P 𝔫 c`. -/
theorem exists_siegel_fund_cover (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) :
    ∃ (y₀ R : ℝ) (S : Finset (GL (Fin 2) F)), 0 < y₀ ∧ 0 ≤ R ∧ (∀ σ ∈ S, σ ∈ GL2Plus F) ∧
      ∀ z : HilbertHalfSpace F, ∃ q : projGamma P 𝔫 c, ∃ σ ∈ S,
        (∀ τ : InfinitePlace F, y₀ ≤ ((σ • (q • z)) τ).im) ∧
        (∀ τ : InfinitePlace F, |((σ • (q • z)) τ).re| ≤ R) := by
  classical
  let _ := ‹NumberField.IsTotallyReal F›
  let U' : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :=
    (K1 𝔫).map (MulAut.conj (componentRep P c)).toMonoidHom
  have hK1_open : IsOpen (K1 𝔫 : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) :=
    isOpen_level1 F (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)
  have hU'_open : IsOpen (U' : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
    rw [Subgroup.coe_map]
    convert (Homeomorph.mulRight (componentRep P c)⁻¹).isOpenMap _
      ((Homeomorph.mulLeft (componentRep P c)).isOpenMap _ hK1_open) using 1
    ext x; simp only [Set.mem_image, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨componentRep P c * y, ⟨y, hy, rfl⟩, h⟩,
      fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨y, hy, h⟩⟩
  obtain ⟨y₀, H, hy₀, hcov⟩ := exists_siegel_cover_of_isOpen hU'_open
  let H_hit := H.filter fun h ↦ ∃ γ ∈ GL2Plus F, ∃ u ∈ U', diagEmb γ = h * u
  let γ_h (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : GL (Fin 2) F :=
    Classical.epsilon fun γ : GL (Fin 2) F ↦ γ ∈ GL2Plus F ∧ ∃ u ∈ U', diagEmb γ = h * u
  let S : Finset (GL (Fin 2) F) := H_hit.image γ_h
  let R : ℝ := ∑ h ∈ H, ∑ τ : InfinitePlace F,
    ∑ j, |realEmb τ (basisOfFractionalIdeal F (cuspPeriodIdeal 𝔫 (h * componentRep P c)) j)|
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hS_pos : ∀ σ ∈ S, σ ∈ GL2Plus F := by
    intro σ hσ
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hσ
    exact (Classical.epsilon_spec (Finset.mem_filter.mp hh).2).1
  refine ⟨y₀, R, S, hy₀, hR, hS_pos, fun z ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, h, hh, u, hu, hgu, hy⟩ := hcov z 1
  rw [mul_one] at hgu
  have hh_hit : h ∈ H_hit := Finset.mem_filter.mpr ⟨hh, γ₀, hγ₀, u, hu, hgu⟩
  obtain ⟨hγh_pos, u_h, hu_h, hγh_eq⟩ := Classical.epsilon_spec
    (p := fun γ : GL (Fin 2) F ↦ γ ∈ GL2Plus F ∧ ∃ u ∈ U', diagEmb γ = h * u) ⟨γ₀, hγ₀, u, hu, hgu⟩
  let I := cuspPeriodIdeal 𝔫 (h * componentRep P c)
  obtain ⟨M, hM_eq, hM_conj⟩ := cuspPeriodIdeal_spec 𝔫 (h * componentRep P c)
  have hM0 : M.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero M.2
  let x : InfinitePlace F → ℝ := fun τ ↦ ((γ₀ • z) τ).re
  let t := (basisEmbRealEquiv I).symm x
  let n : Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℤ := fun j ↦ -⌊t j⌋
  let r : F := ∑ j, n j • basisOfFractionalIdeal F I j
  have hr_mem : r ∈ (cuspPeriodIdeal 𝔫 (h * componentRep P c) : FractionalIdeal (𝓞 F)⁰ F) := by
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul (𝓞 F)]
    exact Submodule.smul_mem _ _ ((mem_span_basisOfFractionalIdeal (K := F) (I := I)).mp
      (Submodule.subset_span ⟨j, rfl⟩))
  rw [hM_eq, FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hr_mem
  obtain ⟨r₀, hr₀M, hr₀_eq⟩ := hr_mem
  let γ_u : GL (Fin 2) F := Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) F r₀)
  have hγ_u_pos : γ_u ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, show (γ_u.det : F) = 1 by
      simp [γ_u, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]]
    exact NumberField.isTotallyPositive_one
  have hγ_u_mem : diagEmb γ_u ∈ principalLevel F (Fin 2) M.1 := by
    have heq : diagEmb γ_u =
        Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] r₀) := by
      apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [γ_u, diagEmb, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
    rw [heq]
    exact (upperRightHom_algebraMap_mem_principalLevel_iff hM0).mpr hr₀M
  have hu_conj : h⁻¹ * diagEmb γ_u * h ∈ U' := by
    have hk : (h * componentRep P c)⁻¹ * diagEmb γ_u * (h * componentRep P c) ∈ K1 𝔫 :=
      hM_conj ⟨diagEmb γ_u, hγ_u_mem, rfl⟩
    refine ⟨_, hk, ?_⟩
    rw [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]
    group
  let γ : GL (Fin 2) F := (γ_h h)⁻¹ * (γ_u * γ₀)
  have hγ_pos : γ ∈ GL2Plus F := mul_mem (inv_mem hγh_pos) (mul_mem hγ_u_pos hγ₀)
  have hγ_mem : γ ∈ Gamma P 𝔫 c := by
    refine ⟨hγ_pos, ?_⟩
    have hdiag_U' : diagEmb γ ∈ U' := by
      have hγh_eq' : diagEmb (γ_h h) = h * u_h := hγh_eq
      rw [show diagEmb γ = u_h⁻¹ * (h⁻¹ * diagEmb γ_u * h * u) by
        simp only [γ, map_mul, map_inv, hγh_eq', hgu]; group]
      exact mul_mem (inv_mem hu_h) (mul_mem hu_conj hu)
    obtain ⟨k, hk, hk_eq⟩ := hdiag_U'
    exact ⟨k, hk, hk_eq⟩
  let q : projGamma P 𝔫 c := QuotientGroup.mk ⟨γ, hγ_mem⟩
  have hact : γ_h h • (q • z) = addReal (algebraMap (𝓞 F) F r₀) (γ₀ • z) := by
    change γ_h h • (γ • z) = _
    rw [← mul_smul, show γ_h h * γ = γ_u * γ₀ by simp [γ], mul_smul, upperRightHom_smul]
  refine ⟨q, γ_h h, Finset.mem_image.mpr ⟨h, hh_hit, rfl⟩, fun τ ↦ ?_, fun τ ↦ ?_⟩
  · rw [hact]
    change y₀ ≤ (addReal (algebraMap (𝓞 F) F r₀) (γ₀ • z) τ : ℂ).im
    rw [addReal, UpperHalfPlane.coe_vadd, Complex.add_im, Complex.ofReal_im, zero_add]
    exact hy τ
  · have hx_eq : x τ = ∑ j, t j * realEmb τ (basisOfFractionalIdeal F I j) := by
      have := congrFun ((basisEmbRealEquiv I).apply_symm_apply x) τ
      simpa [t, basisEmbRealEquiv_apply] using this.symm
    have hr_eq : realEmb τ (algebraMap (𝓞 F) F r₀) =
        ∑ j, (n j : ℝ) * realEmb τ (basisOfFractionalIdeal F I j) := by
      rw [hr₀_eq]; simp [r, map_sum, zsmul_eq_mul]
    have hre : ((γ_h h • (q • z)) τ).re =
        ∑ j, (t j + (n j : ℝ)) * realEmb τ (basisOfFractionalIdeal F I j) := by
      rw [hact]
      change (addReal (algebraMap (𝓞 F) F r₀) (γ₀ • z) τ : ℂ).re = _
      rw [addReal, UpperHalfPlane.coe_vadd, Complex.add_re, Complex.ofReal_re, hr_eq]
      change _ + x τ = _
      rw [hx_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    calc |((γ_h h • (q • z)) τ).re|
        = |∑ j, (t j + (n j : ℝ)) * realEmb τ (basisOfFractionalIdeal F I j)| := by rw [hre]
      _ ≤ ∑ j, |(t j + (n j : ℝ)) * realEmb τ (basisOfFractionalIdeal F I j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |realEmb τ (basisOfFractionalIdeal F I j)| := Finset.sum_le_sum fun j _ ↦ by
          have htn : |t j + (n j : ℝ)| ≤ 1 := abs_le.mpr
            ⟨by have := Int.floor_le (t j); simp only [n, Int.cast_neg]; linarith,
             by have := Int.lt_floor_add_one (t j); simp only [n, Int.cast_neg]; linarith⟩
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) htn
      _ ≤ R := (Finset.single_le_sum (f := fun τ' : InfinitePlace F ↦ ∑ j,
            |realEmb τ' (basisOfFractionalIdeal F I j)|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ τ)).trans
          (Finset.single_le_sum (f := fun h' ↦ ∑ τ' : InfinitePlace F, ∑ j,
            |realEmb τ' (basisOfFractionalIdeal F (cuspPeriodIdeal 𝔫 (h' * componentRep P c)) j)|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hh)

/-- `siegelTruncSet P c T` is covered modulo `projGamma P 𝔫 c` by a compact set `K ⊆ ℍ^F`. -/
theorem exists_compact_cover_siegelTruncSet (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (T : ℝ) :
    ∃ K : Set (HilbertHalfSpace F), IsCompact K ∧
      ∀ z ∈ siegelTruncSet P c T, ∃ q : projGamma P 𝔫 c, q • z ∈ K := by
  classical
  let _ := ‹NumberField.IsTotallyReal F›
  obtain ⟨y₀, R, S, hy₀, hR, hS_pos, hcov⟩ := exists_siegel_fund_cover P 𝔫 c
  let Mσ (σ : GL (Fin 2) F) : ℝ :=
    (Algebra.norm ℚ (σ.det : F) : ℝ) /
      ((FractionalIdeal.absNorm (rowIdeal P c (σ.1 1 0) (σ.1 1 1)) : ℝ) ^ 2) * T
  let d1 : ℕ := Fintype.card (InfinitePlace F) - 1
  let Y : ℝ := (∑ σ ∈ S, max 0 (Mσ σ)) / y₀ ^ d1
  let Box1 : Set UpperHalfPlane := {τ : UpperHalfPlane | y₀ ≤ τ.im ∧ τ.im ≤ Y ∧ |τ.re| ≤ R}
  let Box : Set (HilbertHalfSpace F) := Set.univ.pi fun _ ↦ Box1
  have hBox1_cpt : IsCompact Box1 := by
    rw [UpperHalfPlane.isOpenEmbedding_coe.isInducing.isCompact_iff]
    let φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
    have hcont : Continuous φ := by fun_prop
    have himg : ((↑) : UpperHalfPlane → ℂ) '' Box1 = φ '' (Set.Icc (-R) R ×ˢ Set.Icc y₀ Y) := by
      ext ζ; constructor
      · rintro ⟨τ, ⟨h1, h2, h3⟩, rfl⟩
        exact ⟨(τ.re, τ.im), ⟨abs_le.mp h3, ⟨h1, h2⟩⟩, by
          simp [φ, UpperHalfPlane.re_add_im]⟩
      · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, rfl⟩
        refine ⟨⟨φ (u, v), by simpa [φ] using hy₀.trans_le hv1⟩, ⟨?_, ?_, ?_⟩, rfl⟩
        · simpa [φ] using hv1
        · simpa [φ] using hv2
        · simpa [φ, abs_le] using ⟨hu1, hu2⟩
    rw [himg]
    exact (isCompact_Icc.prod isCompact_Icc).image hcont
  have hBox_cpt : IsCompact Box := isCompact_univ_pi fun _ ↦ hBox1_cpt
  let K : Set (HilbertHalfSpace F) := ⋃ σ ∈ S, (fun w : HilbertHalfSpace F ↦ σ⁻¹ • w) '' Box
  have hK_cpt : IsCompact K := S.finite_toSet.isCompact_biUnion fun σ _ ↦
    hBox_cpt.image (continuous_pi fun τ ↦
      (continuous_const_smul (toGLReal τ σ⁻¹)).comp (continuous_apply τ))
  refine ⟨K, hK_cpt, fun z hz ↦ ?_⟩
  obtain ⟨q, σ, hσS, hw_im, hw_re⟩ := hcov z
  have hσ_pos : σ ∈ GL2Plus F := hS_pos σ hσS
  let z' : HilbertHalfSpace F := q • z
  have hz' : z' ∈ siegelTruncSet P c T := by
    induction q using QuotientGroup.induction_on with
    | H δ => exact (siegelTruncSet_smul_iff P 𝔫 c δ.2 T z).mpr hz
  have hrow_ne : σ.1 1 0 ≠ 0 ∨ σ.1 1 1 ≠ 0 := by
    by_contra h0
    push Not at h0
    have hdet0 : (σ.det : F) = 0 := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h0.1, h0.2]; ring
    exact σ.det.ne_zero hdet0
  have hrow_id_ne : rowIdeal P c (σ.1 1 0) (σ.1 1 1) ≠ 0 := by
    rcases hrow_ne with hx | hy
    · have hsub : FractionalIdeal.spanSingleton (𝓞 F)⁰ (σ.1 1 0) *
          (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) ≤ rowIdeal P c (σ.1 1 0) (σ.1 1 1) :=
        le_sup_left
      have hne : FractionalIdeal.spanSingleton (𝓞 F)⁰ (σ.1 1 0) *
          (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
        mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx) (periodIdeal P c).ne_zero
      exact fun h0 ↦ hne (le_antisymm (h0 ▸ hsub) bot_le)
    · have hsub : FractionalIdeal.spanSingleton (𝓞 F)⁰ (σ.1 1 1) ≤
          rowIdeal P c (σ.1 1 0) (σ.1 1 1) := le_sup_right
      have hne : FractionalIdeal.spanSingleton (𝓞 F)⁰ (σ.1 1 1) ≠ 0 :=
        FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy
      exact fun h0 ↦ hne (le_antisymm (h0 ▸ hsub) bot_le)
  have hnorm_pos : 0 < (FractionalIdeal.absNorm (rowIdeal P c (σ.1 1 0) (σ.1 1 1)) : ℝ) :=
    Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hrow_id_ne)))
  have hdet_pos (τ : InfinitePlace F) : 0 < realEmb τ (σ.det : F) :=
    NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hσ_pos) τ (IsTotallyReal.isReal τ)
  have hnorm_det_pos : 0 < (Algebra.norm ℚ (σ.det : F) : ℝ) := by
    rw [← prod_realEmb_eq_norm]; exact Finset.prod_pos fun τ _ ↦ hdet_pos τ
  have hprod_im : prodIm (σ • z') = ((Algebra.norm ℚ (σ.det : F) : ℝ) /
      ((FractionalIdeal.absNorm (rowIdeal P c (σ.1 1 0) (σ.1 1 1)) : ℝ) ^ 2)) *
      siegelHeightAt P c z' (σ.1 1 0) (σ.1 1 1) := by
    have hterm (τ : InfinitePlace F) : ((σ • z') τ).im = realEmb τ (σ.det : F) * (z' τ).im /
        Complex.normSq ((realEmb τ (σ.1 1 0) : ℂ) * (z' τ : ℂ) + (realEmb τ (σ.1 1 1) : ℂ)) := by
      have hdet_eq : ((toGLReal τ σ).det : ℝ) = realEmb τ (σ.det : F) := by
        simp [toGLReal, RingHom.map_det]
      have hden_eq : UpperHalfPlane.denom (toGLReal τ σ) (z' τ) =
          (realEmb τ (σ.1 1 0) : ℂ) * (z' τ : ℂ) + (realEmb τ (σ.1 1 1) : ℂ) := by
        simp [UpperHalfPlane.denom, toGLReal]
      rw [HilbertModularForms.smul_apply, UpperHalfPlane.im_smul_eq_div_normSq, hdet_eq,
        abs_of_pos (hdet_pos τ), hden_eq]
    have him_eq : prodIm (σ • z') = (Algebra.norm ℚ (σ.det : F) : ℝ) * prodIm z' /
        ∏ τ : InfinitePlace F,
          Complex.normSq ((realEmb τ (σ.1 1 0) : ℂ) * (z' τ : ℂ) + (realEmb τ (σ.1 1 1) : ℂ)) := by
      simp only [prodIm, hterm, Finset.prod_div_distrib, Finset.prod_mul_distrib, prod_realEmb_eq_norm]
    rw [him_eq, siegelHeightAt]
    have hnsq_ne : (FractionalIdeal.absNorm (rowIdeal P c (σ.1 1 0) (σ.1 1 1)) : ℝ) ^ 2 ≠ 0 :=
      (sq_pos_of_pos hnorm_pos).ne'
    field_simp [hnsq_ne]
  have hprod_le : prodIm (σ • z') ≤ Mσ σ := by
    rw [hprod_im]
    exact mul_le_mul_of_nonneg_left (hz' (σ.1 1 0) (σ.1 1 1) hrow_ne)
      (div_nonneg hnorm_det_pos.le (sq_nonneg _))
  have hw_im_le : ∀ τ : InfinitePlace F, ((σ • z') τ).im ≤ Y := fun τ ↦ by
    have hpow_le : y₀ ^ d1 ≤ ∏ τ' ∈ Finset.univ.erase τ, ((σ • z') τ').im := by
      calc y₀ ^ d1 = ∏ _τ' ∈ Finset.univ.erase τ, y₀ := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ τ), Finset.card_univ]
        _ ≤ ∏ τ' ∈ Finset.univ.erase τ, ((σ • z') τ').im := by gcongr with τ' _; exact hw_im τ'
    have hmul_erase : ((σ • z') τ).im * ∏ τ' ∈ Finset.univ.erase τ, ((σ • z') τ').im =
        prodIm (σ • z') :=
      Finset.mul_prod_erase Finset.univ (fun τ' ↦ ((σ • z') τ').im) (Finset.mem_univ τ)
    have h1 : ((σ • z') τ).im * y₀ ^ d1 ≤ Mσ σ :=
      (mul_le_mul_of_nonneg_left hpow_le ((σ • z') τ).im_pos.le).trans
        (hmul_erase.symm ▸ hprod_le)
    have h2 : Mσ σ ≤ ∑ σ' ∈ S, max 0 (Mσ σ') :=
      (le_max_right 0 (Mσ σ)).trans (Finset.single_le_sum (fun _ _ ↦ le_max_left 0 _) hσS)
    exact (le_div_iff₀ (pow_pos hy₀ d1)).mpr (h1.trans h2)
  refine ⟨q, Set.mem_iUnion₂.mpr ⟨σ, hσS, σ • z', fun τ _ ↦ ⟨hw_im τ, hw_im_le τ, hw_re τ⟩, ?_⟩⟩
  simp [z', ← mul_smul]

end Lib.HilbertGalois
