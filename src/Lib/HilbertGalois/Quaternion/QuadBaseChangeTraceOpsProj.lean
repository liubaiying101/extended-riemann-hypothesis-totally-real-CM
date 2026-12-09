module

public import Lib.Adelic.Hecke.ClassSums
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsCentral
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsNorm
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsIdeal
import Lib.HilbertGalois.Quaternion.SubLevelTraceBase
import Lib.HilbertModularForms.Newforms.DescentAux
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma

/-!
# Norm-character projector test function `charProjNormTestFn` on `quadRamBaseSubgroup`

Defines `charProjNormTestFn` and proves idempotence, fixation of `CuspFormsChar`, and convolution.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- Norm-character projector test function on `GL₂(𝔸_F^f)` at level `quadRamBaseSubgroup F d 𝔫`,
matching `charProjTestFn (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ) rep₀` on `F₀`. -/
def charProjNormTestFn (d : ℕ)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫))) :
    GL (Fin 2) (New.𝔸f F) → ℂ :=
  fun g ↦ ((Nat.card (NarrowRayClassGroup (quadExtLevel F d 𝔫)) : ℂ)⁻¹) *
    ∑' c₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫),
      ((quadExtChar F d 𝔫 χ c₀)⁻¹ : ℂ) *
        centralCosetTestFn F (quadRamBaseSubgroup F d 𝔫)
          (quadNormIdele F d hσ (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀))) g

lemma isGL2TestFn_charProjNormTestFn {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫))) :
    IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) (charProjNormTestFn F d hσ 𝔫 χ rep₀) := by
  have : Finite (NarrowRayClassGroup (quadExtLevel F d 𝔫)) :=
    finite_narrowRayClassGroup_ops (quadExtLevel F d 𝔫)
  let _ : Fintype (NarrowRayClassGroup (quadExtLevel F d 𝔫)) := Fintype.ofFinite _
  have hsum : charProjNormTestFn F d hσ 𝔫 χ rep₀ = fun g ↦
      ∑ c₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫),
        (((Nat.card (NarrowRayClassGroup (quadExtLevel F d 𝔫)) : ℂ)⁻¹) *
          ((quadExtChar F d 𝔫 χ c₀)⁻¹ : ℂ)) *
          centralCosetTestFn F (quadRamBaseSubgroup F d 𝔫)
            (quadNormIdele F d hσ (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀))) g := by
    ext g; simp only [charProjNormTestFn, tsum_fintype, Finset.mul_sum, mul_assoc]
  rw [hsum]
  refine isGL2TestFn_sum F Finset.univ fun c₀ _ ↦ ?_
  have hc := isGL2TestFn_centralCosetTestFn F (quadRamBaseSubgroup F d 𝔫)
    (quadNormIdele F d hσ (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀)))
  refine ⟨fun u hu g ↦ by simp only [hc.1 u hu g], fun u hu g ↦ by simp only [hc.2.1 u hu g],
    hc.2.2.subset fun q hq ↦ right_ne_zero_of_mul hq⟩

lemma gl2ConvOp_charProjNormTestFn_eq [NumberField.IsTotallyReal F] {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    {f : AdelicFn F} (hf : f ∈ invariantSubmodule (quadRamBaseSubgroup F d 𝔫)) :
    letI := Fintype.ofFinite (NarrowRayClassGroup (quadExtLevel F d 𝔫))
    gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (charProjNormTestFn F d hσ 𝔫 χ rep₀) f =
      ((Nat.card (NarrowRayClassGroup (quadExtLevel F d 𝔫)) : ℂ)⁻¹) •
        ∑ c₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫),
          ((quadExtChar F d 𝔫 χ c₀)⁻¹ : ℂ) •
            rightTranslate (scalarGL (quadNormIdele F d hσ
              (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀)))) f := by
  have : Finite (NarrowRayClassGroup (quadExtLevel F d 𝔫)) :=
    finite_narrowRayClassGroup_ops (quadExtLevel F d 𝔫)
  let _ : Fintype (NarrowRayClassGroup (quadExtLevel F d 𝔫)) := Fintype.ofFinite _
  have hfn : charProjNormTestFn F d hσ 𝔫 χ rep₀ = fun g ↦
      ∑ c₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫),
        (((Nat.card (NarrowRayClassGroup (quadExtLevel F d 𝔫)) : ℂ)⁻¹) *
          ((quadExtChar F d 𝔫 χ c₀)⁻¹ : ℂ)) *
          centralCosetTestFn F (quadRamBaseSubgroup F d 𝔫)
            (quadNormIdele F d hσ (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀))) g := by
    ext g; simp only [charProjNormTestFn, tsum_fintype, Finset.mul_sum, mul_assoc]
  have hterm (c₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫)) :
      IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) (fun g ↦
        (((Nat.card (NarrowRayClassGroup (quadExtLevel F d 𝔫)) : ℂ)⁻¹) *
          ((quadExtChar F d 𝔫 χ c₀)⁻¹ : ℂ)) *
          centralCosetTestFn F (quadRamBaseSubgroup F d 𝔫)
            (quadNormIdele F d hσ (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀))) g) := by
    have hc := isGL2TestFn_centralCosetTestFn F (quadRamBaseSubgroup F d 𝔫)
      (quadNormIdele F d hσ (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀)))
    exact ⟨fun u hu g ↦ by simp only [hc.1 u hu g], fun u hu g ↦ by simp only [hc.2.1 u hu g],
      hc.2.2.subset fun q hq ↦ right_ne_zero_of_mul hq⟩
  rw [hfn, gl2ConvOp_sum F Finset.univ (fun c₀ _ ↦ hterm c₀) f, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
  ext z g
  have h1 := congrFun (congrFun (gl2ConvOp_centralCosetTestFn F
    (quadNormIdele F d hσ (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀))) hf) z) g
  simp only [gl2ConvOp, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left] at h1 ⊢
  rw [h1]

lemma rightTranslate_quadNormIdele_eq_of_rayClassMk [NumberField.IsTotallyReal F]
    {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {f : AdelicFn F} (hf : f ∈ ModularForms k (quadRamBaseSubgroup F d 𝔫))
    {x₁ x₂ : (New.𝔸f (quadExtField F d))ˣ}
    {𝔞₁ 𝔞₂ : idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫))}
    (hx₁_id : toFractionalIdeal x₁ = 𝔞₁.1) (hx₂_id : toFractionalIdeal x₂ = 𝔞₂.1)
    (hx₁_1 : ∀ w : HeightOneSpectrum (𝓞 (quadExtField F d)),
      w.asIdeal ∣ (quadExtLevel F d 𝔫).1 → (x₁ : New.𝔸f (quadExtField F d)) w = 1)
    (hx₂_1 : ∀ w : HeightOneSpectrum (𝓞 (quadExtField F d)),
      w.asIdeal ∣ (quadExtLevel F d 𝔫).1 → (x₂ : New.𝔸f (quadExtField F d)) w = 1)
    (hray : rayClassMk (narrowRayModulus (quadExtLevel F d 𝔫)) 𝔞₁ =
      rayClassMk (narrowRayModulus (quadExtLevel F d 𝔫)) 𝔞₂) :
    rightTranslate (scalarGL (quadNormIdele F d hσ x₁)) f =
      rightTranslate (scalarGL (quadNormIdele F d hσ x₂)) f := by
  let F₀ := quadExtField F d; let 𝔫₀ := quadExtLevel F d 𝔫
  obtain ⟨α, hα_cong, hα_id⟩ := mem_ray_iff.mp
    (by rw [← rayClassMk_eq_one_iff, map_mul, map_inv, hray, mul_inv_cancel] :
      𝔞₁ * 𝔞₂⁻¹ ∈ ray (narrowRayModulus 𝔫₀))
  let uα := unitEmbedding (𝓞 F₀) F₀ α; let u := uα⁻¹ * (x₁ * x₂⁻¹)
  have hu_unit : u ∈ integralUnits (𝓞 F₀) F₀ := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker]
    exact Units.ext (by rw [map_mul, map_inv, map_mul, map_inv, toFractionalIdeal_unitEmbedding,
      hα_id, hx₁_id, hx₂_id]; simp [Subgroup.coe_mul])
  have hu_cong : (⟨(u : New.𝔸f F₀), (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu_unit).1⟩ - 1 :
      integralAdeles (𝓞 F₀) F₀) ∈ completedIdeal F₀ 𝔫₀.1 := by
    rw [mem_completedIdeal_iff_forall_val]; intro w
    change Valued.v ((u : New.𝔸f F₀) w - 1) ≤ _
    by_cases hw : w.asIdeal ∣ 𝔫₀.1
    · have hval (a : F₀) : Valued.v (algebraMap F₀ (w.adicCompletion F₀) a) = w.valuation F₀ a :=
        w.valuedAdicCompletion_eq_valuation' a
      have hu_eq : (u : New.𝔸f F₀) w - 1 =
          algebraMap F₀ (w.adicCompletion F₀) (-(α⁻¹ : F₀) * ((α : F₀) - 1)) := by
        have hval_uα : (uα : New.𝔸f F₀) w = algebraMap F₀ (w.adicCompletion F₀) (α : F₀) :=
          FiniteAdeleRing.algebraMap_apply (𝓞 F₀) F₀ (α : F₀) w
        simp only [u, Units.val_mul, FiniteAdeleRing.mul_apply, coe_units_inv_apply,
          hx₁_1 w hw, hx₂_1 w hw, inv_one, mul_one, hval_uα, map_mul, map_neg, map_inv₀,
          map_sub, map_one]
        field_simp [(map_ne_zero (algebraMap F₀ (w.adicCompletion F₀))).mpr α.ne_zero]; ring
      have hα_v : Valued.v (algebraMap F₀ (w.adicCompletion F₀) (-(α⁻¹ : F₀))) = 1 := by
        rw [map_neg, Valuation.map_neg, hval, map_inv₀, hα_cong.valuation_eq_one hw, inv_one]
      have hsub_v := hα_cong.valuation_sub_one_le hw
      rw [Modulus.exponent_def, narrowRayModulus_finitePart, ← hval,
        ← FractionalIdeal.count_coeIdeal F₀ w (ne_zero_ideal0 𝔫₀)] at hsub_v
      rw [hu_eq, map_mul, map_mul, hα_v, one_mul]; exact hsub_v
    · rw [count_eq_zero_of_not_dvd hw, neg_zero, WithZero.exp_zero]
      exact (Valuation.map_sub _ _ _).trans
        (max_le (mem_integralUnits_iff.mp hu_unit w).le (by simp))
  have hKram := scalarGL_quadNormIdele_mem_quadRamBaseSubgroup F hd hd8 h2 hσ 𝔫 hsplit_n hu_unit hu_cong
  let nα : Fˣ := Units.map (Algebra.norm F) α
  have hnα_pos : NumberField.IsTotallyPositive (nα : F) := by
    have hα_pos : NumberField.IsTotallyPositive (α : F₀) :=
      isTotallyPositive_iff.mpr fun w hw ↦
        hα_cong.pos (w := ⟨w, hw⟩) (mem_narrowModulus_infinitePart ⟨w, hw⟩)
    refine isTotallyPositive_iff.mpr fun τ hτ ↦ ?_
    let _ : Algebra F ℂ := τ.embedding.toAlgebra
    have hnorm_c : τ.embedding (nα : F) = ∏ φ : F₀ →ₐ[F] ℂ, φ (α : F₀) :=
      Algebra.norm_eq_prod_embeddings F ℂ (α : F₀)
    have hφ_pos : ∀ φ : F₀ →ₐ[F] ℂ, ∃ r : ℝ, 0 < r ∧ φ (α : F₀) = (r : ℂ) := fun φ ↦ by
      let wφ := InfinitePlace.mk φ.toRingHom
      have hwφ : wφ.IsReal := (NumberField.isTotallyReal_iff (K := F₀)).mp inferInstance wφ
      have hemb_eq : wφ.embedding = φ.toRingHom := by
        rcases InfinitePlace.mk_eq_iff.mp wφ.mk_embedding with h | h
        · exact h
        · exact (ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hwφ)).symm.trans h
      refine ⟨InfinitePlace.embedding_of_isReal hwφ (α : F₀),
        (NumberField.isTotallyPositive_iff.mp hα_pos) wφ hwφ, ?_⟩
      rw [InfinitePlace.embedding_of_isReal_apply, hemb_eq]; rfl
    choose r hr_pos hr_eq using hφ_pos
    have hc : ((InfinitePlace.embedding_of_isReal hτ (nα : F) : ℝ) : ℂ) =
        ((∏ φ : F₀ →ₐ[F] ℂ, r φ : ℝ) : ℂ) := by
      rw [InfinitePlace.embedding_of_isReal_apply, hnorm_c, Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun φ _ ↦ hr_eq φ
    rw [Complex.ofReal_injective hc]; exact Finset.prod_pos fun φ _ ↦ hr_pos φ
  have hγ_act (z g) : f z (g * scalarGL (unitEmbedding (𝓞 F) F nα)) = f z g := by
    let γ_mat : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) nα
    have hγ_pos : γ_mat ∈ GL2Plus F := by rw [mem_GL2Plus_iff]; simp [γ_mat, sq]
    have hdiag : diagEmb γ_mat = scalarGL (unitEmbedding (𝓞 F) F nα) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [diagEmb, γ_mat, scalarGL, Matrix.GeneralLinearGroup.coe_scalar, unitEmbedding_apply]
    have hsm : γ_mat • z = z := by
      ext w; rw [HilbertModularForms.smul_apply, UpperHalfPlane.coe_smul_of_det_pos (by simp [toGLReal, γ_mat, sq])]
      simp [toGLReal, γ_mat, UpperHalfPlane.num, UpperHalfPlane.denom]
    have hnp : 0 < Algebra.norm ℚ (nα : F) :=
      NumberField.norm_pos_of_isTotallyPositive nα.ne_zero hnα_pos
    have haut := congrFun (mem_automorphicSubmodule_iff.mp hf.1.1.1 γ_mat hγ_pos g) z
    simp only [slash, γ_mat, automorphyFactor_scalar, hnp, ↓reduceIte, one_mul] at haut
    rw [hsm, hdiag, scalarGL_mul_comm_ops] at haut; exact haut
  have hx1_eq : quadNormIdele F d hσ x₁ =
      quadNormIdele F d hσ x₂ * quadNormIdele F d hσ u * unitEmbedding (𝓞 F) F nα := by
    rw [← quadNormIdele_unitEmbedding F h2 hσ α, ← map_mul, ← map_mul]
    congr 1; simp [u, uα, F₀, mul_assoc, mul_left_comm]
  ext z g
  change f z (g * scalarGL (quadNormIdele F d hσ x₁)) = f z (g * scalarGL (quadNormIdele F d hσ x₂))
  rw [hx1_eq, map_mul, map_mul, ← mul_assoc, ← mul_assoc, hγ_act,
    mem_invariantSubmodule_iff.mp hf.1.1.2 _ hKram]

theorem gl2ConvOp_charProjNormTestFn_idempotent [NumberField.IsTotallyReal F]
    {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {k : ℤ} (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    (hrep₀ : ∀ c, rayClassMk (narrowRayModulus (quadExtLevel F d 𝔫)) (rep₀ c) = c)
    {f : AdelicFn F} (hf : f ∈ CuspForms k (quadRamBaseSubgroup F d 𝔫)) :
    gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (charProjNormTestFn F d hσ 𝔫 χ rep₀)
        (gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (charProjNormTestFn F d hσ 𝔫 χ rep₀) f) =
      gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (charProjNormTestFn F d hσ 𝔫 χ rep₀) f := by
  have hfin : Finite (NarrowRayClassGroup (quadExtLevel F d 𝔫)) :=
    finite_narrowRayClassGroup_ops (quadExtLevel F d 𝔫)
  let _ : Fintype (NarrowRayClassGroup (quadExtLevel F d 𝔫)) := Fintype.ofFinite _
  let K := quadRamBaseSubgroup F d 𝔫; let ψ₀ := quadExtChar F d 𝔫 χ
  let R (c : NarrowRayClassGroup (quadExtLevel F d 𝔫)) : AdelicFn F →ₗ[ℂ] AdelicFn F :=
    rightTranslate (scalarGL (quadNormIdele F d hσ (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c))))
  have hR_mul (c₁ c₂ : NarrowRayClassGroup (quadExtLevel F d 𝔫)) :
      R c₁ (R c₂ f) = R (c₁ * c₂) f := by
    have hcomp : R c₁ (R c₂ f) = rightTranslate (scalarGL (quadNormIdele F d hσ
        (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₁) *
          primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₂)))) f := by
      ext z g; simp only [R, rightTranslate, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_assoc]
    rw [hcomp]
    exact rightTranslate_quadNormIdele_eq_of_rayClassMk F hd hd8 h2 hσ hsplit_n hf.1
      (𝔞₁ := rep₀ c₁ * rep₀ c₂) (𝔞₂ := rep₀ (c₁ * c₂))
      (by simp [map_mul, toFractionalIdeal_primeToIdele])
      (toFractionalIdeal_primeToIdele _ _)
      (fun w hw ↦ by simp [primeToIdele_apply_eq_one _ _ hw])
      (fun w hw ↦ primeToIdele_apply_eq_one _ _ hw)
      (by rw [map_mul, hrep₀, hrep₀, hrep₀])
  have hPf_cusp := gl2ConvOp_mem_cuspForms_of_isGL2TestFn F
    (isGL2TestFn_charProjNormTestFn F hσ 𝔫 χ rep₀) hf
  rw [gl2ConvOp_charProjNormTestFn_eq F hσ 𝔫 χ rep₀ hPf_cusp.1.1.1.2,
    gl2ConvOp_charProjNormTestFn_eq F hσ 𝔫 χ rep₀ hf.1.1.1.2]
  simp only [map_smul, map_sum]
  have hinner (c₁ : NarrowRayClassGroup (quadExtLevel F d 𝔫)) :
      ((ψ₀ c₁)⁻¹ : ℂ) • ∑ c₂ : NarrowRayClassGroup (quadExtLevel F d 𝔫), ((ψ₀ c₂)⁻¹ : ℂ) • R c₁ (R c₂ f) =
        ∑ c : NarrowRayClassGroup (quadExtLevel F d 𝔫), ((ψ₀ c)⁻¹ : ℂ) • R c f := by
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft c₁) _ _ fun c₂ ↦ ?_
    dsimp only [Equiv.coe_mulLeft]
    rw [hR_mul c₁ c₂, smul_smul, map_mul, Units.val_mul, mul_inv]
  change ((Nat.card (NarrowRayClassGroup (quadExtLevel F d 𝔫)) : ℂ)⁻¹) •
      ∑ c₁, ((ψ₀ c₁)⁻¹ : ℂ) • ((Nat.card (NarrowRayClassGroup (quadExtLevel F d 𝔫)) : ℂ)⁻¹ •
        ∑ c₂, ((ψ₀ c₂)⁻¹ : ℂ) • R c₁ (R c₂ f)) = _
  simp_rw [smul_comm ((ψ₀ _ )⁻¹ : ℂ) ((Nat.card (NarrowRayClassGroup (quadExtLevel F d 𝔫)) : ℂ)⁻¹),
    hinner, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, ← Nat.card_eq_fintype_card]
  have hne : (Nat.card (NarrowRayClassGroup (quadExtLevel F d 𝔫)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, hfin⟩)
  rw [inv_mul_cancel₀ hne, mul_one]

theorem gl2ConvOp_charProjNormTestFn_eq_self_of_mem_cuspFormsChar [NumberField.IsTotallyReal F]
    {d : ℕ} (hd : d.Prime) [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {k : ℤ} (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    (hrep₀ : ∀ c, rayClassMk (narrowRayModulus (quadExtLevel F d 𝔫)) (rep₀ c) = c)
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 χ) :
    gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (charProjNormTestFn F d hσ 𝔫 χ rep₀) f = f := by
  have hfin : Finite (NarrowRayClassGroup (quadExtLevel F d 𝔫)) :=
    finite_narrowRayClassGroup_ops (quadExtLevel F d 𝔫)
  let _ : Fintype (NarrowRayClassGroup (quadExtLevel F d 𝔫)) := Fintype.ofFinite _
  have hf_ram : f ∈ invariantSubmodule (quadRamBaseSubgroup F d 𝔫) :=
    (cuspFormsChar_le_cuspFormsNormChar F d k 𝔫 χ hf).1.1.1.1.2
  rw [gl2ConvOp_charProjNormTestFn_eq F hσ 𝔫 χ rep₀ hf_ram]
  have hterm (c₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫)) :
      ((quadExtChar F d 𝔫 χ c₀)⁻¹ : ℂ) •
        rightTranslate (scalarGL (quadNormIdele F d hσ
          (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀)))) f = f := by
    rw [rightTranslate_quadNormIdele_eq_char_of_mem_cuspFormsChar F hd h2 hσ hf (rep₀ c₀),
      hrep₀ c₀, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]
  rw [Finset.sum_congr rfl fun c₀ _ ↦ hterm c₀, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← Nat.card_eq_fintype_card,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, hfin⟩)), one_smul]

theorem gl2Conv_charProjNormTestFn_eq {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ)
    (g : GL (Fin 2) (New.𝔸f F)) :
    letI := Fintype.ofFinite (NarrowRayClassGroup (quadExtLevel F d 𝔫))
    gl2Conv (quadRamBaseSubgroup F d 𝔫) (charProjNormTestFn F d hσ 𝔫 χ rep₀) φ g =
      ((Nat.card (NarrowRayClassGroup (quadExtLevel F d 𝔫)) : ℂ)⁻¹) *
        ∑ c₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫),
          ((quadExtChar F d 𝔫 χ c₀)⁻¹ : ℂ) *
            φ (scalarGL (quadNormIdele F d hσ
              (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀)))⁻¹ * g) := by
  have : Finite (NarrowRayClassGroup (quadExtLevel F d 𝔫)) :=
    finite_narrowRayClassGroup_ops (quadExtLevel F d 𝔫)
  let _ : Fintype (NarrowRayClassGroup (quadExtLevel F d 𝔫)) := Fintype.ofFinite _
  let K := quadRamBaseSubgroup F d 𝔫
  let S := (isGL2TestFn_charProjNormTestFn F hσ 𝔫 χ rep₀).2.2.toFinset ∪
    Finset.univ.biUnion fun c₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) ↦
      (isGL2TestFn_centralCosetTestFn F K
        (quadNormIdele F d hσ (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀)))).2.2.toFinset
  rw [gl2Conv, tsum_eq_sum (s := S) fun q hq ↦ by
    have h0 : charProjNormTestFn F d hσ 𝔫 χ rep₀ q.out = 0 := by
      by_contra hne
      exact hq (Finset.mem_union_left _
        ((isGL2TestFn_charProjNormTestFn F hσ 𝔫 χ rep₀).2.2.mem_toFinset.mpr hne))
    simp [h0]]
  simp only [charProjNormTestFn, tsum_fintype, mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  rw [← gl2Conv_centralCosetTestFn_left F _ hφ g, gl2Conv]
  refine (tsum_eq_sum (s := S) fun q hq ↦ ?_).symm
  have h0 : centralCosetTestFn F K
      (quadNormIdele F d hσ (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀))) q.out = 0 := by
    by_contra hne
    exact hq (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c₀, Finset.mem_univ _,
      (isGL2TestFn_centralCosetTestFn F K _).2.2.mem_toFinset.mpr hne⟩))
  dsimp only [K] at h0; rw [h0, zero_mul]

theorem gl2Conv_charProjNormTestFn_comm {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ) :
    gl2Conv (quadRamBaseSubgroup F d 𝔫) (charProjNormTestFn F d hσ 𝔫 χ rep₀) φ =
      gl2Conv (quadRamBaseSubgroup F d 𝔫) φ (charProjNormTestFn F d hσ 𝔫 χ rep₀) := by
  have : Finite (NarrowRayClassGroup (quadExtLevel F d 𝔫)) :=
    finite_narrowRayClassGroup_ops (quadExtLevel F d 𝔫)
  let _ : Fintype (NarrowRayClassGroup (quadExtLevel F d 𝔫)) := Fintype.ofFinite _
  ext g
  rw [gl2Conv_charProjNormTestFn_eq F hσ 𝔫 χ rep₀ hφ g, gl2Conv,
    tsum_eq_sum (s := hφ.2.2.toFinset) fun q hq ↦ by
      have h0 : φ q.out = 0 := by by_contra hne; exact hq (hφ.2.2.mem_toFinset.mpr hne)
      simp [h0]]
  simp only [charProjNormTestFn, tsum_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
  have h1 : ∑ q ∈ hφ.2.2.toFinset, φ q.out *
      (((Nat.card (NarrowRayClassGroup (quadExtLevel F d 𝔫)) : ℂ)⁻¹) *
        (((quadExtChar F d 𝔫 χ c₀)⁻¹ : ℂ) *
          centralCosetTestFn F (quadRamBaseSubgroup F d 𝔫)
            (quadNormIdele F d hσ (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀))) (q.out⁻¹ * g))) =
      ((Nat.card (NarrowRayClassGroup (quadExtLevel F d 𝔫)) : ℂ)⁻¹) *
        (((quadExtChar F d 𝔫 χ c₀)⁻¹ : ℂ) *
          ∑ q ∈ hφ.2.2.toFinset, φ q.out *
            centralCosetTestFn F (quadRamBaseSubgroup F d 𝔫)
              (quadNormIdele F d hσ (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀))) (q.out⁻¹ * g)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [h1]
  congr 2
  rw [← gl2Conv_centralCosetTestFn_right F _ hφ g, gl2Conv]
  exact tsum_eq_sum (s := hφ.2.2.toFinset) fun q hq ↦ by
    have h0 : φ q.out = 0 := by by_contra hne; exact hq (hφ.2.2.mem_toFinset.mpr hne)
    rw [h0, zero_mul]

end Lib.HilbertGalois
