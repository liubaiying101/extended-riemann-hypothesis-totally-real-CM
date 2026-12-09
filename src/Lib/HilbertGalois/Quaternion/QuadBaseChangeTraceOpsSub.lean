module

public import Lib.HilbertGalois.Quaternion.GL2CharProj
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsProj
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsRamProj
public import Lib.HilbertGalois.Quaternion.QuadTwistedTrace
public import Lib.HilbertGalois.Quaternion.SubLevelTraceBase
import Lib.HilbertGalois.Quaternion.GL2SubLevelFiniteDim
import Lib.HilbertGalois.Quaternion.HeckeTestFnBridge
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma

/-!
# Base-field projector `qbcProjTestFn` and finite-dimensional subspace `QuadBCSubspace`

Defines `qbcProjTestFn := charProjNormTestFn ⋆ ramProjTestFn`, proves it induces an idempotent
endomorphism `qbcProjEnd` on `CuspForms k (quadRamBaseSubgroup F d 𝔫)` fixing
`CuspFormsChar k 𝔫 χ`, and defines `QuadBCSubspace := range qbcProjEnd` together with
`finiteDimensional_quadBCSubspace`, `cuspFormsChar_le_quadBCSubspace`, and
`trace_restrict_quadBCSubspace_eq`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

section Subspace

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
lemma gl2Conv_assoc {K : Subgroup (GL (Fin 2) (New.𝔸f F))}
    {φ₁ φ₂ φ₃ : GL (Fin 2) (New.𝔸f F) → ℂ}
    (h₁ : IsGL2TestFn K φ₁) (h₂ : IsGL2TestFn K φ₂) (h₃ : IsGL2TestFn K φ₃) :
    gl2Conv K (gl2Conv K φ₁ φ₂) φ₃ = gl2Conv K φ₁ (gl2Conv K φ₂ φ₃) := by
  let S₁ := h₁.2.2.toFinset
  let S₂ := h₂.2.2.toFinset
  let S_r : Finset (GL (Fin 2) (New.𝔸f F) ⧸ K) :=
    (S₁ ×ˢ S₂).image fun p ↦ QuotientGroup.mk (p.1.out * p.2.out)
  have h10 : ∀ p ∉ S₁, φ₁ p.out = 0 := fun p hp ↦
    Classical.byContradiction fun hne ↦ hp (h₁.2.2.mem_toFinset.mpr hne)
  have h20 : ∀ q ∉ S₂, φ₂ q.out = 0 := fun q hq ↦
    Classical.byContradiction fun hne ↦ hq (h₂.2.2.mem_toFinset.mpr hne)
  have h120 : ∀ r ∉ S_r, gl2Conv K φ₁ φ₂ r.out = 0 := fun r hr ↦ by
    rw [gl2Conv, tsum_eq_sum (s := S₁) fun p hp ↦ by simp [h10 p hp]]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    by_cases h2ne : φ₂ (p.out⁻¹ * r.out) = 0
    · simp [h2ne]
    · exfalso; apply hr; refine Finset.mem_image.mpr ?_
      let q : GL (Fin 2) (New.𝔸f F) ⧸ K := QuotientGroup.mk (p.out⁻¹ * r.out)
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (p.out⁻¹ * r.out)
      have hq_mem : q ∈ S₂ := h₂.2.2.mem_toFinset.mpr (by
        change φ₂ q.out ≠ 0; rwa [show q.out = p.out⁻¹ * r.out * k.1 from hk, h₂.2.1 k.1 k.2])
      refine ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq_mem⟩, ?_⟩
      dsimp only
      rw [show q.out = p.out⁻¹ * r.out * k.1 from hk, show p.out * (p.out⁻¹ * r.out * k.1) = r.out * k.1 by group]
      exact (QuotientGroup.eq.mpr (by simp)).symm.trans (QuotientGroup.out_eq' r)
  ext g
  rw [gl2Conv, tsum_eq_sum (s := S_r) fun r hr ↦ by simp [h120 r hr],
    gl2Conv, tsum_eq_sum (s := S₁) fun p hp ↦ by simp [h10 p hp]]
  have hL : ∑ r ∈ S_r, gl2Conv K φ₁ φ₂ r.out * φ₃ (r.out⁻¹ * g) =
      ∑ p ∈ S₁, ∑ q ∈ S₂, φ₁ p.out * φ₂ q.out * φ₃ ((p.out * q.out)⁻¹ * g) := by
    have hL1 (r : GL (Fin 2) (New.𝔸f F) ⧸ K) :
        gl2Conv K φ₁ φ₂ r.out * φ₃ (r.out⁻¹ * g) =
          ∑ p ∈ S₁, φ₁ p.out * φ₂ (p.out⁻¹ * r.out) * φ₃ (r.out⁻¹ * g) := by
      rw [gl2Conv, tsum_eq_sum (s := S₁) fun p hp ↦ by simp [h10 p hp], Finset.sum_mul]
    simp_rw [hL1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hinj : ∀ q₁ ∈ S₂, ∀ q₂ ∈ S₂,
        (QuotientGroup.mk (s := K) (p.out * q₁.out) : GL (Fin 2) (New.𝔸f F) ⧸ K) =
          QuotientGroup.mk (p.out * q₂.out) → q₁ = q₂ := fun q₁ _ q₂ _ heq ↦ by
      have hrel := QuotientGroup.eq.mp heq
      rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
      exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using hrel)
    rw [← Finset.sum_subset (s₁ := S₂.image fun q ↦ QuotientGroup.mk (s := K) (p.out * q.out))
        (fun r hr ↦ by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
          exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)
        (fun r _ hr ↦ by
          by_cases h2z : φ₂ (p.out⁻¹ * r.out) = 0
          · simp [h2z]
          · exfalso; apply hr; refine Finset.mem_image.mpr ?_
            let q : GL (Fin 2) (New.𝔸f F) ⧸ K := QuotientGroup.mk (p.out⁻¹ * r.out)
            obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (p.out⁻¹ * r.out)
            have hq_mem : q ∈ S₂ := h₂.2.2.mem_toFinset.mpr (by
              change φ₂ q.out ≠ 0; rwa [show q.out = p.out⁻¹ * r.out * k.1 from hk, h₂.2.1 k.1 k.2])
            refine ⟨q, hq_mem, ?_⟩
            rw [show q.out = p.out⁻¹ * r.out * k.1 from hk, show p.out * (p.out⁻¹ * r.out * k.1) = r.out * k.1 by group]
            exact (QuotientGroup.eq.mpr (by simp)).symm.trans (QuotientGroup.out_eq' r)),
      Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (p.out * q.out)
    rw [hk, show p.out⁻¹ * (p.out * q.out * k.1) = q.out * k.1 by group, h₂.2.1 k.1 k.2,
      show (p.out * q.out * k.1)⁻¹ * g = k.1⁻¹ * ((p.out * q.out)⁻¹ * g) by group,
      h₃.1 k.1⁻¹ (K.inv_mem k.2)]
  rw [hL]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [gl2Conv, tsum_eq_sum (s := S₂) fun q hq ↦ by simp [h20 q hq], Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [show q.out⁻¹ * (p.out⁻¹ * g) = (p.out * q.out)⁻¹ * g by group, mul_assoc]

/-- Combined projector test function `charProjNormTestFn ⋆ ramProjTestFn` on `quadRamBaseSubgroup`. -/
def qbcProjTestFn {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫))) :
    GL (Fin 2) (New.𝔸f F) → ℂ :=
  gl2Conv (quadRamBaseSubgroup F d 𝔫)
    (charProjNormTestFn F d hσ 𝔫 χ rep₀) (ramProjTestFn F d h2 𝔫)

lemma isGL2TestFn_qbcProjTestFn {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫))) :
    IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) (qbcProjTestFn F h2 hσ 𝔫 χ rep₀) :=
  isGL2TestFn_gl2Conv (isGL2TestFn_charProjNormTestFn F hσ 𝔫 χ rep₀)
    (isGL2TestFn_ramProjTestFn F hd hd8 h2 hσ 𝔫 hsplit_n)

omit [NumberField.IsTotallyReal F] in
lemma gl2Conv_qbcProjTestFn_comm {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ)
    (hcomm : gl2Conv (quadRamBaseSubgroup F d 𝔫) (ramProjTestFn F d h2 𝔫) φ =
      gl2Conv (quadRamBaseSubgroup F d 𝔫) φ (ramProjTestFn F d h2 𝔫)) :
    gl2Conv (quadRamBaseSubgroup F d 𝔫) (qbcProjTestFn F h2 hσ 𝔫 χ rep₀) φ =
      gl2Conv (quadRamBaseSubgroup F d 𝔫) φ (qbcProjTestFn F h2 hσ 𝔫 χ rep₀) := by
  have hP := isGL2TestFn_charProjNormTestFn F hσ 𝔫 χ rep₀
  have hR := isGL2TestFn_ramProjTestFn F hd hd8 h2 hσ 𝔫 hsplit_n
  rw [qbcProjTestFn, gl2Conv_assoc F hP hR hφ, hcomm, ← gl2Conv_assoc F hP hφ hR,
    gl2Conv_charProjNormTestFn_comm F hσ 𝔫 χ rep₀ hφ, gl2Conv_assoc F hφ hP hR]

/-- Endomorphism of `CuspForms k (quadRamBaseSubgroup F d 𝔫)` induced by `qbcProjTestFn`. -/
def qbcProjEnd {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫))) :
    Module.End ℂ (CuspForms (k : ℤ) (quadRamBaseSubgroup F d 𝔫)) :=
  (gl2ConvLin (quadRamBaseSubgroup F d 𝔫)
    (isGL2TestFn_qbcProjTestFn F hd hd8 h2 hσ 𝔫 hsplit_n χ rep₀)).restrict
    fun _ hf ↦ gl2ConvOp_mem_cuspForms_of_isGL2TestFn F
      (isGL2TestFn_qbcProjTestFn F hd hd8 h2 hσ 𝔫 hsplit_n χ rep₀) hf

lemma qbcProjEnd_idempotent {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    (hrep₀ : ∀ c, rayClassMk (narrowRayModulus (quadExtLevel F d 𝔫)) (rep₀ c) = c) :
    qbcProjEnd F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ *
        qbcProjEnd F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ =
      qbcProjEnd F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ := by
  have hP := isGL2TestFn_charProjNormTestFn F hσ 𝔫 χ rep₀
  have hR := isGL2TestFn_ramProjTestFn F hd hd8 h2 hσ 𝔫 hsplit_n
  have hQ := isGL2TestFn_qbcProjTestFn F hd hd8 h2 hσ 𝔫 hsplit_n χ rep₀
  ext f z g
  have hf_ram : f.1 ∈ invariantSubmodule (quadRamBaseSubgroup F d 𝔫) := f.2.1.1.1.2
  have hRf_cusp : gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (ramProjTestFn F d h2 𝔫) f.1 ∈
      CuspForms (k : ℤ) (quadRamBaseSubgroup F d 𝔫) :=
    gl2ConvOp_mem_cuspForms_of_isGL2TestFn F hR f.2
  have hRf_ram : gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (ramProjTestFn F d h2 𝔫) f.1 ∈
      invariantSubmodule (quadRamBaseSubgroup F d 𝔫) := hRf_cusp.1.1.1.2
  change gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (qbcProjTestFn F h2 hσ 𝔫 χ rep₀)
      (gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (qbcProjTestFn F h2 hσ 𝔫 χ rep₀) f.1) z g =
    gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (qbcProjTestFn F h2 hσ 𝔫 χ rep₀) f.1 z g
  have heq : gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (qbcProjTestFn F h2 hσ 𝔫 χ rep₀)
        (gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (qbcProjTestFn F h2 hσ 𝔫 χ rep₀) f.1) =
      gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (qbcProjTestFn F h2 hσ 𝔫 χ rep₀) f.1 := by
    have hQf_ram : gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (qbcProjTestFn F h2 hσ 𝔫 χ rep₀) f.1 ∈
        invariantSubmodule (quadRamBaseSubgroup F d 𝔫) :=
      (gl2ConvOp_mem_cuspForms_of_isGL2TestFn F hQ f.2).1.1.1.2
    nth_rw 1 [qbcProjTestFn]
    rw [gl2ConvOp_gl2Conv_eq hP hR hQf_ram,
      ← gl2ConvOp_gl2Conv_eq hR hQ hf_ram, qbcProjTestFn,
      ← gl2Conv_assoc F hR hP hR, ← gl2Conv_charProjNormTestFn_comm F hσ 𝔫 χ rep₀ hR,
      gl2Conv_assoc F hP hR hR, gl2Conv_ramProjTestFn_self F hd hd8 h2 hσ 𝔫 hsplit_n,
      gl2ConvOp_gl2Conv_eq hP hR hf_ram,
      gl2ConvOp_charProjNormTestFn_idempotent F hd hd8 h2 hσ 𝔫 hsplit_n χ rep₀ hrep₀ hRf_cusp,
      ← gl2ConvOp_gl2Conv_eq hP hR hf_ram]
  exact congrFun (congrFun heq z) g

/-- The base-field subspace `V := range qbcProjEnd ≤ CuspForms k (quadRamBaseSubgroup F d 𝔫)`. -/
def QuadBCSubspace {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫))) :
    Submodule ℂ (AdelicFn F) :=
  (LinearMap.range (qbcProjEnd F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀)).map
    (CuspForms (k : ℤ) (quadRamBaseSubgroup F d 𝔫)).subtype

lemma quadBCSubspace_le_cuspForms {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫))) :
    QuadBCSubspace F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ ≤
      CuspForms (k : ℤ) (quadRamBaseSubgroup F d 𝔫) := by
  rintro _ ⟨x, -, rfl⟩; exact x.2

lemma finiteDimensional_quadBCSubspace {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫))) :
    FiniteDimensional ℂ (QuadBCSubspace F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀) := by
  have : FiniteDimensional ℂ (CuspForms (k : ℤ) (quadRamBaseSubgroup F d 𝔫)) :=
    finiteDimensional_cuspForms_quadRamBase F d (k : ℤ) 𝔫
  exact Submodule.finiteDimensional_of_le (quadBCSubspace_le_cuspForms F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀)

lemma cuspFormsChar_le_quadBCSubspace {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    (hrep₀ : ∀ c, rayClassMk (narrowRayModulus (quadExtLevel F d 𝔫)) (rep₀ c) = c) :
    CuspFormsChar (k : ℤ) 𝔫 χ ≤ QuadBCSubspace F hd.pos hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ := by
  intro f hf
  have hf_cusp : f ∈ CuspForms (k : ℤ) (quadRamBaseSubgroup F d 𝔫) :=
    (cuspFormsChar_le_cuspFormsNormChar F d (k : ℤ) 𝔫 χ hf).1
  have hf_K1 : f ∈ invariantSubmodule (K1 𝔫) := (CuspFormsChar_le_CuspForms (k : ℤ) 𝔫 χ hf).1.1.1.2
  have hf_ram : f ∈ invariantSubmodule (quadRamBaseSubgroup F d 𝔫) := hf_cusp.1.1.1.2
  refine ⟨⟨f, hf_cusp⟩, ⟨⟨f, hf_cusp⟩, Subtype.ext ?_⟩, rfl⟩
  change gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (qbcProjTestFn F h2 hσ 𝔫 χ rep₀) f = f
  rw [qbcProjTestFn, gl2ConvOp_gl2Conv_eq (isGL2TestFn_charProjNormTestFn F hσ 𝔫 χ rep₀)
    (isGL2TestFn_ramProjTestFn F hd.pos hd8 h2 hσ 𝔫 hsplit_n) hf_ram,
    gl2ConvOp_ramProjTestFn_eq_self_of_K1 F hd.pos hd8 h2 hσ 𝔫 hsplit_n hf_K1,
    gl2ConvOp_charProjNormTestFn_eq_self_of_mem_cuspFormsChar F hd h2 hσ 𝔫 χ rep₀ hrep₀ hf]

lemma gl2ConvOp_mem_quadBCSubspace {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ)
    (hcomm : gl2Conv (quadRamBaseSubgroup F d 𝔫) (qbcProjTestFn F h2 hσ 𝔫 χ rep₀) φ =
      gl2Conv (quadRamBaseSubgroup F d 𝔫) φ (qbcProjTestFn F h2 hσ 𝔫 χ rep₀))
    {f : AdelicFn F} (hf : f ∈ QuadBCSubspace F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀) :
    gl2ConvOp (quadRamBaseSubgroup F d 𝔫) φ f ∈
      QuadBCSubspace F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ := by
  rcases hf with ⟨_, ⟨y, rfl⟩, rfl⟩
  have hQ := isGL2TestFn_qbcProjTestFn F hd hd8 h2 hσ 𝔫 hsplit_n χ rep₀
  have hφy : gl2ConvOp (quadRamBaseSubgroup F d 𝔫) φ y.1 ∈
      CuspForms (k : ℤ) (quadRamBaseSubgroup F d 𝔫) :=
    gl2ConvOp_mem_cuspForms_of_isGL2TestFn F hφ y.2
  refine ⟨qbcProjEnd F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ ⟨_, hφy⟩, ⟨⟨_, hφy⟩, rfl⟩, ?_⟩
  change gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (qbcProjTestFn F h2 hσ 𝔫 χ rep₀)
      (gl2ConvOp (quadRamBaseSubgroup F d 𝔫) φ y.1) =
    gl2ConvOp (quadRamBaseSubgroup F d 𝔫) φ
      (gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (qbcProjTestFn F h2 hσ 𝔫 χ rep₀) y.1)
  rw [← gl2ConvOp_gl2Conv_eq hQ hφ y.2.1.1.1.2, hcomm, gl2ConvOp_gl2Conv_eq hφ hQ y.2.1.1.1.2]

/-- Trace reduction: for any `φ` commuting with `qbcProjTestFn`, the trace of `gl2ConvOp φ` on
`QuadBCSubspace` equals the trace of `gl2ConvOp (qbcProjTestFn ⋆ φ)` on `CuspForms k K_ram`. -/
theorem trace_restrict_quadBCSubspace_eq {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    (hrep₀ : ∀ c, rayClassMk (narrowRayModulus (quadExtLevel F d 𝔫)) (rep₀ c) = c)
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ)
    (hcomm : gl2Conv (quadRamBaseSubgroup F d 𝔫) (qbcProjTestFn F h2 hσ 𝔫 χ rep₀) φ =
      gl2Conv (quadRamBaseSubgroup F d 𝔫) φ (qbcProjTestFn F h2 hσ 𝔫 χ rep₀)) :
    let V := QuadBCSubspace F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀
    haveI : FiniteDimensional ℂ V :=
      finiteDimensional_quadBCSubspace F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀
    haveI : FiniteDimensional ℂ (CuspForms (k : ℤ) (quadRamBaseSubgroup F d 𝔫)) :=
      finiteDimensional_cuspForms_quadRamBase F d (k : ℤ) 𝔫
    let hQ := isGL2TestFn_qbcProjTestFn F hd hd8 h2 hσ 𝔫 hsplit_n χ rep₀
    LinearMap.trace ℂ V ((gl2ConvLin (quadRamBaseSubgroup F d 𝔫) hφ).restrict
      fun _ hf ↦ gl2ConvOp_mem_quadBCSubspace F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ hφ hcomm hf) =
    LinearMap.trace ℂ (CuspForms (k : ℤ) (quadRamBaseSubgroup F d 𝔫))
      ((gl2ConvLin (quadRamBaseSubgroup F d 𝔫) (isGL2TestFn_gl2Conv hQ hφ)).restrict
        fun _ hf ↦ gl2ConvOp_mem_cuspForms_of_isGL2TestFn F (isGL2TestFn_gl2Conv hQ hφ) hf) := by
  intro V hQ
  let C := CuspForms (k : ℤ) (quadRamBaseSubgroup F d 𝔫)
  let P := qbcProjEnd F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀
  let T : Module.End ℂ C := (gl2ConvLin (quadRamBaseSubgroup F d 𝔫) hφ).restrict
    fun _ hf ↦ gl2ConvOp_mem_cuspForms_of_isGL2TestFn F hφ hf
  let incl : V →ₗ[ℂ] C := Submodule.inclusion (quadBCSubspace_le_cuspForms F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀)
  let proj : C →ₗ[ℂ] V :=
    { toFun := fun x ↦ ⟨(P x).1, ⟨P x, ⟨x, rfl⟩, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun c x ↦ Subtype.ext (by simp [map_smul]) }
  have hP_idem := qbcProjEnd_idempotent F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ hrep₀
  have hpi : proj.comp incl = LinearMap.id := by
    ext ⟨_, ⟨_, ⟨y, rfl⟩, rfl⟩⟩ z g
    have h1 := congrFun (congrFun (congrArg Subtype.val (LinearMap.congr_fun hP_idem y)) z) g
    exact h1
  have hip : incl.comp proj = P := by ext x z g; rfl
  let T_V : Module.End ℂ V := (gl2ConvLin (quadRamBaseSubgroup F d 𝔫) hφ).restrict
    fun _ hf ↦ gl2ConvOp_mem_quadBCSubspace F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ hφ hcomm hf
  have hTV : T_V = (proj.comp T).comp incl := by
    ext x z g
    have hmem : T (incl x) = incl (T_V x) := Subtype.ext rfl
    have hpx : proj (incl (T_V x)) = T_V x := LinearMap.congr_fun hpi (T_V x)
    exact (congrFun (congrFun (congrArg Subtype.val hpx) z) g).symm
  have hPT : P.comp T = (gl2ConvLin (quadRamBaseSubgroup F d 𝔫) (isGL2TestFn_gl2Conv hQ hφ)).restrict
      fun _ hf ↦ gl2ConvOp_mem_cuspForms_of_isGL2TestFn F (isGL2TestFn_gl2Conv hQ hφ) hf := by
    ext x z g
    exact congrFun (congrFun (gl2ConvOp_gl2Conv_eq hQ hφ x.2.1.1.1.2).symm z) g
  have : Module.Finite ℂ V := finiteDimensional_quadBCSubspace F hd hd8 h2 hσ k 𝔫 hsplit_n χ rep₀
  have : Module.Finite ℂ C := finiteDimensional_cuspForms_quadRamBase F d (k : ℤ) 𝔫
  change LinearMap.trace ℂ V T_V = _
  rw [hTV, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, hip, hPT]

end Subspace

end Lib.HilbertGalois
