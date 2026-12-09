module

public import Lib.HilbertGalois.Quaternion.SubLevelTraceBase
public import Lib.HilbertModularForms.FiniteDim.FiniteDimensional
import Lib.HilbertGalois.Quaternion.DetTwistConv
import Lib.HilbertGalois.Quaternion.GL2SubLevelFiniteDim
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma

/-!
# Spectral trace decomposition for `quadRamBaseSubgroup`

Combines `trace_quadRamBase_eq_trace_quadRamCore`, conjugation invariance of the trace on
`CuspForms k (quadRamCore F d 𝔫)`, and the determinant twist equiv `detTwistCuspEquiv` to prove:
* `trace_quadRamBase_eq_sum_detTwist`:
  `[K_ram : K''] * Tr_{K_ram}(φ) = |Q| * ∑ ψ, Tr_{K₁(𝔪)}(detTwistTestFn F (ρ ψ) (φ_ψ))`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [NumberField.IsTotallyReal F] in
private lemma isGL2TestFn_conj_quadRamCore {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamCore F d 𝔫) φ)
    (u : QuadRamQuot F d 𝔫) :
    IsGL2TestFn (quadRamCore F d 𝔫) (fun x ↦ φ (u.out.1 * x * u.out.1⁻¹)) := by
  refine ⟨fun k hk x ↦ ?_, fun k hk x ↦ ?_, ?_⟩
  · dsimp only
    rw [show u.out.1 * (k * x) * u.out.1⁻¹ =
        (u.out.1 * k * u.out.1⁻¹) * (u.out.1 * x * u.out.1⁻¹) by group,
      hφ.1 _ (quadRamCore_conj_mem F d 𝔫 u.out.2 hk)]
  · dsimp only
    rw [show u.out.1 * (x * k) * u.out.1⁻¹ =
        (u.out.1 * x * u.out.1⁻¹) * (u.out.1 * k * u.out.1⁻¹) by group,
      hφ.2.1 _ (quadRamCore_conj_mem F d 𝔫 u.out.2 hk)]
  · let f : GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫 →
        GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫 :=
      fun q ↦ QuotientGroup.mk (u.out.1⁻¹ * q.out * u.out.1)
    refine (hφ.2.2.image f).subset fun q hq ↦ ?_
    let r : GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫 :=
      QuotientGroup.mk (u.out.1 * q.out * u.out.1⁻¹)
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (quadRamCore F d 𝔫)
      (u.out.1 * q.out * u.out.1⁻¹)
    refine ⟨r, ?_, ?_⟩
    · change φ r.out ≠ 0
      rwa [hk₀, hφ.2.1 k₀.1 k₀.2]
    · dsimp only [f]
      rw [← QuotientGroup.out_eq' q]
      apply QuotientGroup.eq.mpr
      rw [hk₀, show (u.out.1⁻¹ * (u.out.1 * q.out * u.out.1⁻¹ * k₀.1) * u.out.1)⁻¹ * q.out =
          u.out.1⁻¹ * k₀.1⁻¹ * u.out.1 by group]
      exact quadRamCore_conj_mem F d 𝔫 ((K1 _).inv_mem u.out.2) ((quadRamCore F d 𝔫).inv_mem k₀.2)

private lemma trace_quadRamCore_conj_eq {k : ℤ} {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamCore F d 𝔫) φ)
    (u : QuadRamQuot F d 𝔫) :
    haveI := finiteDimensional_cuspForms_quadRamCore F d k 𝔫
    let hφu := isGL2TestFn_conj_quadRamCore F hφ u
    LinearMap.trace ℂ (CuspForms k (quadRamCore F d 𝔫))
      ((gl2ConvLin (quadRamCore F d 𝔫) hφu).restrict
        (fun _ hf ↦ gl2ConvOp_mem_cuspForms_of_isGL2TestFn F hφu hf)) =
    LinearMap.trace ℂ (CuspForms k (quadRamCore F d 𝔫))
      ((gl2ConvLin (quadRamCore F d 𝔫) hφ).restrict
        (fun _ hf ↦ gl2ConvOp_mem_cuspForms_of_isGL2TestFn F hφ hf)) := by
  have := finiteDimensional_cuspForms_quadRamCore F d k 𝔫
  let W := CuspForms (F := F) k (quadRamCore F d 𝔫)
  let R : W ≃ₗ[ℂ] W :=
    { toFun := fun f ↦ ⟨rightTranslate u.out.1 f.1,
        rightTranslate_mem_cuspForms_quadRamCore F u.out.2 f.2⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext ((rightTranslate u.out.1).map_add f₁.1 f₂.1)
      map_smul' := fun c f ↦ Subtype.ext ((rightTranslate u.out.1).map_smul c f.1)
      invFun := fun f ↦ ⟨rightTranslate u.out.1⁻¹ f.1,
        rightTranslate_mem_cuspForms_quadRamCore F ((K1 _).inv_mem u.out.2) f.2⟩
      left_inv := fun f ↦ Subtype.ext (by ext z g; simp [rightTranslate, mul_assoc])
      right_inv := fun f ↦ Subtype.ext (by ext z g; simp [rightTranslate, mul_assoc]) }
  let hφu := isGL2TestFn_conj_quadRamCore F hφ u
  let Tu : Module.End ℂ W :=
    (gl2ConvLin (quadRamCore F d 𝔫) hφu).restrict
      (fun _ hf ↦ gl2ConvOp_mem_cuspForms_of_isGL2TestFn F hφu hf)
  let T : Module.End ℂ W :=
    (gl2ConvLin (quadRamCore F d 𝔫) hφ).restrict
      (fun _ hf ↦ gl2ConvOp_mem_cuspForms_of_isGL2TestFn F hφ hf)
  have hconj : R.conj Tu = T := by
    ext f z g
    change ∑' q : GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫,
        φ (u.out.1 * q.out * u.out.1⁻¹) * f.1 z (g * u.out.1 * q.out * u.out.1⁻¹) =
      ∑' q : GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫, φ q.out * f.1 z (g * q.out)
    let e : (GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫) ≃
        (GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫) :=
      { toFun := fun q ↦ QuotientGroup.mk (u.out.1⁻¹ * q.out * u.out.1)
        invFun := fun q ↦ QuotientGroup.mk (u.out.1 * q.out * u.out.1⁻¹)
        left_inv := fun q ↦ by
          dsimp only
          obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (quadRamCore F d 𝔫)
            (u.out.1⁻¹ * q.out * u.out.1)
          conv_rhs => rw [← QuotientGroup.out_eq' q]
          apply QuotientGroup.eq.mpr
          rw [hk₀, show (u.out.1 * (u.out.1⁻¹ * q.out * u.out.1 * k₀.1) * u.out.1⁻¹)⁻¹ * q.out =
              u.out.1 * k₀.1⁻¹ * u.out.1⁻¹ by group]
          exact quadRamCore_conj_mem F d 𝔫 u.out.2 ((quadRamCore F d 𝔫).inv_mem k₀.2)
        right_inv := fun q ↦ by
          dsimp only
          obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (quadRamCore F d 𝔫)
            (u.out.1 * q.out * u.out.1⁻¹)
          conv_rhs => rw [← QuotientGroup.out_eq' q]
          apply QuotientGroup.eq.mpr
          rw [hk₀, show (u.out.1⁻¹ * (u.out.1 * q.out * u.out.1⁻¹ * k₀.1) * u.out.1)⁻¹ * q.out =
              u.out.1⁻¹ * k₀.1⁻¹ * u.out.1 by group]
          exact quadRamCore_conj_mem F d 𝔫 ((K1 _).inv_mem u.out.2)
            ((quadRamCore F d 𝔫).inv_mem k₀.2) }
    rw [← e.tsum_eq]
    refine tsum_congr fun q ↦ ?_
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (quadRamCore F d 𝔫)
      (u.out.1⁻¹ * q.out * u.out.1)
    have hq_eq : (e q).out = u.out.1⁻¹ * q.out * u.out.1 * k₀.1 := hk₀
    have hk_conj : u.out.1 * k₀.1 * u.out.1⁻¹ ∈ quadRamCore F d 𝔫 :=
      quadRamCore_conj_mem F d 𝔫 u.out.2 k₀.2
    rw [hq_eq,
      show u.out.1 * (u.out.1⁻¹ * q.out * u.out.1 * k₀.1) * u.out.1⁻¹ =
        q.out * (u.out.1 * k₀.1 * u.out.1⁻¹) by group,
      hφ.2.1 _ hk_conj,
      show g * u.out.1 * (u.out.1⁻¹ * q.out * u.out.1 * k₀.1) * u.out.1⁻¹ =
        (g * q.out) * (u.out.1 * k₀.1 * u.out.1⁻¹) by group,
      mem_invariantSubmodule_iff.mp f.2.1.1.1.2 _ hk_conj]
  exact (LinearMap.trace_conj' Tu R).symm.trans (congrArg (LinearMap.trace ℂ W) hconj)

private lemma gl2ConvOp_quadRamTestProj_mem_cuspFormsIso {k : ℤ} {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : QuadRamChar F d 𝔫) {φ : GL (Fin 2) (New.𝔸f F) → ℂ}
    (hφ : IsGL2TestFn (quadRamCore F d 𝔫) φ)
    {f : AdelicFn F} (hf : f ∈ CuspForms k (quadRamCore F d 𝔫)) :
    gl2ConvOp (quadRamCore F d 𝔫) (quadRamTestProj F d 𝔫 ψ φ) f ∈ CuspFormsIso F k d 𝔫 ψ := by
  have hφ_ψ := isGL2TestFn_quadRamTestProj F ψ hφ
  rw [mem_cuspFormsIso_iff]
  refine ⟨gl2ConvOp_mem_cuspForms_of_isGL2TestFn F hφ_ψ hf, fun u ↦ ?_⟩
  ext z g
  change ∑' q : GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫,
      quadRamTestProj F d 𝔫 ψ φ q.out * f z (g * u.1 * q.out) =
    evalQuadRamChar F ψ u * ∑' q : GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫,
      quadRamTestProj F d 𝔫 ψ φ q.out * f z (g * q.out)
  let e : (GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫) ≃
      (GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫) :=
    { toFun := fun q ↦ QuotientGroup.mk (u.1⁻¹ * q.out)
      invFun := fun q ↦ QuotientGroup.mk (u.1 * q.out)
      left_inv := fun q ↦ by
        dsimp only
        obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (quadRamCore F d 𝔫) (u.1⁻¹ * q.out)
        conv_rhs => rw [← QuotientGroup.out_eq' q]
        exact QuotientGroup.eq.mpr (by
          rw [hk₀, show (u.1 * (u.1⁻¹ * q.out * k₀.1))⁻¹ * q.out = k₀.1⁻¹ by group]
          exact (quadRamCore F d 𝔫).inv_mem k₀.2)
      right_inv := fun q ↦ by
        dsimp only
        obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (quadRamCore F d 𝔫) (u.1 * q.out)
        conv_rhs => rw [← QuotientGroup.out_eq' q]
        exact QuotientGroup.eq.mpr (by
          rw [hk₀, show (u.1⁻¹ * (u.1 * q.out * k₀.1))⁻¹ * q.out = k₀.1⁻¹ by group]
          exact (quadRamCore F d 𝔫).inv_mem k₀.2) }
  have hsumm : Summable fun q : GL (Fin 2) (New.𝔸f F) ⧸ quadRamCore F d 𝔫 ↦
      quadRamTestProj F d 𝔫 ψ φ q.out * f z (g * q.out) :=
    summable_of_ne_finset_zero (s := hφ_ψ.2.2.toFinset) fun q hq ↦ by
      simp [show quadRamTestProj F d 𝔫 ψ φ q.out = 0 by simpa [Set.Finite.mem_toFinset] using hq]
  rw [← hsumm.tsum_mul_left, ← e.tsum_eq]
  refine tsum_congr fun q ↦ ?_
  obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (quadRamCore F d 𝔫) (u.1⁻¹ * q.out)
  have hq_eq : (e q).out = u.1⁻¹ * q.out * k₀.1 := hk₀
  have hinv_char : evalQuadRamChar F ψ u⁻¹ = evalQuadRamChar F ψ u := by
    have hsq : evalQuadRamChar F ψ u * evalQuadRamChar F ψ u = 1 := by
      rw [← sq]; exact quadRamChar_sq_eq_one F ψ (QuotientGroup.mk u)
    have hmul : evalQuadRamChar F ψ u⁻¹ * evalQuadRamChar F ψ u = 1 := by
      rw [← evalQuadRamChar_mul, inv_mul_cancel, evalQuadRamChar_one]
    have hne : evalQuadRamChar F ψ u ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hsq; exact zero_ne_one hsq
    exact mul_right_cancel₀ hne (hmul.trans hsq.symm)
  rw [hq_eq, hφ_ψ.2.1 k₀.1 k₀.2, ← Subgroup.coe_inv,
    quadRamTestProj_mul_left F ψ hφ u⁻¹ q.out, hinv_char,
    Subgroup.coe_inv, show g * u.1 * (u.1⁻¹ * q.out * k₀.1) = (g * q.out) * k₀.1 by group,
    mem_invariantSubmodule_iff.mp hf.1.1.1.2 k₀.1 k₀.2]
  ring

private lemma trace_quadRamTestProj_eq_card_mul_trace_K1 {k : ℤ} {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : QuadRamChar F d 𝔫) {ρ : (New.𝔸f F)ˣ →* ℂˣ}
    (hρ_K1 : ∀ u : K1 (quadRamModulus F d 𝔫), (ρ u.1.det : ℂ) = evalQuadRamChar F ψ u)
    (hρ_pos : ∀ γ ∈ GL2Plus F, ρ (diagEmb γ).det = 1)
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamCore F d 𝔫) φ) :
    haveI := finiteDimensional_cuspForms_quadRamCore F d k 𝔫
    haveI : FiniteDimensional ℂ (CuspForms k (K1 (quadRamModulus F d 𝔫))) :=
      haveI := finiteDimensional_modularForms k (quadRamModulus F d 𝔫)
      Submodule.finiteDimensional_of_le (CuspForms_le_ModularForms _ _)
    let hφ_ψ := isGL2TestFn_quadRamTestProj F ψ hφ
    let hΦ_ψ := isGL2TestFn_K1_detTwistTestFn F hρ_K1 hφ
    LinearMap.trace ℂ (CuspForms k (quadRamCore F d 𝔫))
      ((gl2ConvLin (quadRamCore F d 𝔫) hφ_ψ).restrict
        (fun _ hf ↦ gl2ConvOp_mem_cuspForms_of_isGL2TestFn F hφ_ψ hf)) =
    (Nat.card (QuadRamQuot F d 𝔫) : ℂ) *
      LinearMap.trace ℂ (CuspForms k (K1 (quadRamModulus F d 𝔫)))
        ((gl2ConvLin (K1 (quadRamModulus F d 𝔫)) hΦ_ψ).restrict
          (fun _ hf ↦ gl2ConvOp_mem_cuspForms_of_isGL2TestFn F hΦ_ψ hf)) := by
  have := finiteDimensional_cuspForms_quadRamCore F d k 𝔫
  have : FiniteDimensional ℂ (CuspFormsIso F k d 𝔫 ψ) :=
    Submodule.finiteDimensional_of_le (cuspFormsIso_le F ψ)
  have : FiniteDimensional ℂ (CuspForms k (K1 (quadRamModulus F d 𝔫))) :=
    have := finiteDimensional_modularForms k (quadRamModulus F d 𝔫)
    Submodule.finiteDimensional_of_le (CuspForms_le_ModularForms _ _)
  let hφ_ψ := isGL2TestFn_quadRamTestProj F ψ hφ
  let hΦ_ψ := isGL2TestFn_K1_detTwistTestFn F hρ_K1 hφ
  let i := Submodule.inclusion (cuspFormsIso_le F (k := k) (d := d) (𝔫 := 𝔫) ψ)
  let P : CuspForms k (quadRamCore F d 𝔫) →ₗ[ℂ] CuspFormsIso F k d 𝔫 ψ :=
    { toFun := fun f ↦ ⟨gl2ConvOp (quadRamCore F d 𝔫) (quadRamTestProj F d 𝔫 ψ φ) f.1,
        gl2ConvOp_quadRamTestProj_mem_cuspFormsIso F ψ hφ f.2⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext ((gl2ConvLin (quadRamCore F d 𝔫) hφ_ψ).map_add f₁.1 f₂.1)
      map_smul' := fun c f ↦ Subtype.ext ((gl2ConvLin (quadRamCore F d 𝔫) hφ_ψ).map_smul c f.1) }
  have hiP : (gl2ConvLin (quadRamCore F d 𝔫) hφ_ψ).restrict
      (fun _ hf ↦ gl2ConvOp_mem_cuspForms_of_isGL2TestFn F hφ_ψ hf) = i.comp P := by
    ext f z g; rfl
  let E := detTwistCuspEquiv F (k := k) hρ_K1 hρ_pos
  let T_K1 : Module.End ℂ (CuspForms k (K1 (quadRamModulus F d 𝔫))) :=
    (gl2ConvLin (K1 (quadRamModulus F d 𝔫)) hΦ_ψ).restrict
      (fun _ hf ↦ gl2ConvOp_mem_cuspForms_of_isGL2TestFn F hΦ_ψ hf)
  have hconj : E.conj (P.comp i) = (Nat.card (QuadRamQuot F d 𝔫) : ℂ) • T_K1 := by
    ext f z g
    have hinv_eq := congrFun (congrFun (detTwistFn_inv_gl2ConvOp F hρ_K1 hρ_pos hφ
      (detTwistFn_mem_cuspFormsIso F hρ_K1 hρ_pos f.2)) z) g
    simpa [E, detTwistCuspEquiv, LinearEquiv.conj_apply, T_K1, i, P, gl2ConvLin] using hinv_eq
  dsimp only
  rw [hiP, LinearMap.trace_comp_comm', ← LinearMap.trace_conj' (P.comp i) E, hconj, map_smul,
    smul_eq_mul]

theorem trace_quadRamBase_eq_sum_detTwist {d : ℕ} {k : ℤ} (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ)
    (hpres : ∀ f ∈ CuspForms k (quadRamBaseSubgroup F d 𝔫),
      gl2ConvOp (quadRamBaseSubgroup F d 𝔫) φ f ∈ CuspForms k (quadRamBaseSubgroup F d 𝔫))
    (ρ : QuadRamChar F d 𝔫 → (New.𝔸f F)ˣ →* ℂˣ)
    (hρ : ∀ ψ : QuadRamChar F d 𝔫,
      (∀ u : K1 (quadRamModulus F d 𝔫), (ρ ψ u.1.det : ℂ) = evalQuadRamChar F ψ u) ∧
      (∀ γ ∈ GL2Plus F, ρ ψ (diagEmb γ).det = 1)) :
    haveI := finiteDimensional_cuspForms_quadRamBase F d k 𝔫
    haveI : FiniteDimensional ℂ (CuspForms k (K1 (quadRamModulus F d 𝔫))) :=
      haveI := finiteDimensional_modularForms k (quadRamModulus F d 𝔫)
      Submodule.finiteDimensional_of_le (CuspForms_le_ModularForms _ _)
    ((quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) : ℂ) *
      LinearMap.trace ℂ (CuspForms k (quadRamBaseSubgroup F d 𝔫))
        ((gl2ConvLin (quadRamBaseSubgroup F d 𝔫) hφ).restrict hpres) =
    (Nat.card (QuadRamQuot F d 𝔫) : ℂ) *
      ∑ ψ : QuadRamChar F d 𝔫,
        LinearMap.trace ℂ (CuspForms k (K1 (quadRamModulus F d 𝔫)))
          ((gl2ConvLin (K1 (quadRamModulus F d 𝔫))
            (isGL2TestFn_K1_detTwistTestFn F (hρ ψ).1
              (isGL2TestFn_quadRamCore_of_quadRamBase F hφ))).restrict
            (fun _ hf ↦ gl2ConvOp_mem_cuspForms_of_isGL2TestFn F
              (isGL2TestFn_K1_detTwistTestFn F (hρ ψ).1
                (isGL2TestFn_quadRamCore_of_quadRamBase F hφ)) hf)) := by
  let _ := Fintype.ofFinite (QuadRamQuot F d 𝔫)
  let _ := Fintype.ofFinite (QuadRamChar F d 𝔫)
  have := finiteDimensional_cuspForms_quadRamBase F d k 𝔫
  have := finiteDimensional_cuspForms_quadRamCore F d k 𝔫
  have : FiniteDimensional ℂ (CuspForms k (K1 (quadRamModulus F d 𝔫))) :=
    have := finiteDimensional_modularForms k (quadRamModulus F d 𝔫)
    Submodule.finiteDimensional_of_le (CuspForms_le_ModularForms _ _)
  let hφ'' := isGL2TestFn_quadRamCore_of_quadRamBase F hφ
  let φu (u : QuadRamQuot F d 𝔫) : GL (Fin 2) (New.𝔸f F) → ℂ :=
    fun x ↦ φ (u.out.1 * x * u.out.1⁻¹)
  have hφu : ∀ u : QuadRamQuot F d 𝔫, IsGL2TestFn (quadRamCore F d 𝔫) (φu u) :=
    fun u ↦ isGL2TestFn_conj_quadRamCore F hφ'' u
  let φavg : GL (Fin 2) (New.𝔸f F) → ℂ := quadRamConjAvg F d 𝔫 φ
  have hφavg_eq : φavg = fun x ↦ ∑ u : QuadRamQuot F d 𝔫, φu u x :=
    funext fun x ↦ quadRamConjAvg_eq_sum F φ x
  have hφavg : IsGL2TestFn (quadRamCore F d 𝔫) φavg := by
    rw [hφavg_eq]; exact isGL2TestFn_sum F Finset.univ fun u _ ↦ hφu u
  let W := CuspForms (F := F) k (quadRamCore F d 𝔫)
  let T (ψ : GL (Fin 2) (New.𝔸f F) → ℂ) (hψ : IsGL2TestFn (quadRamCore F d 𝔫) ψ) :
      Module.End ℂ W :=
    (gl2ConvLin (quadRamCore F d 𝔫) hψ).restrict
      (fun _ hf ↦ gl2ConvOp_mem_cuspForms_of_isGL2TestFn F hψ hf)
  have htr_avg : LinearMap.trace ℂ W (T φavg hφavg) =
      (Nat.card (QuadRamQuot F d 𝔫) : ℂ) * LinearMap.trace ℂ W (T φ hφ'') := by
    have hT_avg : T φavg hφavg = ∑ u : QuadRamQuot F d 𝔫, T (φu u) (hφu u) := by
      ext f z g
      have h1 := congrFun (congrFun (gl2ConvOp_sum F Finset.univ (fun u _ ↦ hφu u) f.1) z) g
      simpa only [T, LinearMap.restrict_apply, gl2ConvLin, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, hφavg_eq] using h1
    rw [hT_avg, map_sum,
      Finset.sum_congr rfl fun u _ ↦ trace_quadRamCore_conj_eq F hφ'' u]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  have hsum_proj_eq : (fun x ↦ ∑ ψ : QuadRamChar F d 𝔫, quadRamTestProj F d 𝔫 ψ φ x) =
      ((Nat.card (QuadRamQuot F d 𝔫) : ℂ)⁻¹) • φavg := by
    ext x; simp [φavg, sum_quadRamTestProj F hφ'']
  have hφ_proj (ψ : QuadRamChar F d 𝔫) :
      IsGL2TestFn (quadRamCore F d 𝔫) (quadRamTestProj F d 𝔫 ψ φ) :=
    isGL2TestFn_quadRamTestProj F ψ hφ''
  have hφ_sum_proj : IsGL2TestFn (quadRamCore F d 𝔫)
      (fun x ↦ ∑ ψ : QuadRamChar F d 𝔫, quadRamTestProj F d 𝔫 ψ φ x) :=
    isGL2TestFn_sum F Finset.univ fun ψ _ ↦ hφ_proj ψ
  have hT_proj : T _ hφ_sum_proj = ∑ ψ : QuadRamChar F d 𝔫, T _ (hφ_proj ψ) := by
    ext f z g
    have h1 := congrFun (congrFun (gl2ConvOp_sum F Finset.univ (fun ψ _ ↦ hφ_proj ψ) f.1) z) g
    simpa only [T, LinearMap.restrict_apply, gl2ConvLin, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply] using h1
  have hT_smul : T _ hφ_sum_proj = ((Nat.card (QuadRamQuot F d 𝔫) : ℂ)⁻¹) • T φavg hφavg := by
    ext f z g
    simp only [T, LinearMap.restrict_apply, gl2ConvLin, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, hsum_proj_eq,
      gl2ConvOp, mul_assoc, tsum_mul_left]
  have hcard : (Nat.card (QuadRamQuot F d 𝔫) : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [trace_quadRamBase_eq_trace_quadRamCore F hφ hpres]
  calc LinearMap.trace ℂ W (T φ hφ'')
      = ((Nat.card (QuadRamQuot F d 𝔫) : ℂ)⁻¹) * LinearMap.trace ℂ W (T φavg hφavg) := by
        rw [htr_avg, inv_mul_cancel_left₀ hcard]
    _ = LinearMap.trace ℂ W (T _ hφ_sum_proj) := by
        rw [hT_smul, map_smul, smul_eq_mul]
    _ = ∑ ψ : QuadRamChar F d 𝔫, LinearMap.trace ℂ W (T _ (hφ_proj ψ)) := by
        rw [hT_proj, map_sum]
    _ = (Nat.card (QuadRamQuot F d 𝔫) : ℂ) * ∑ ψ : QuadRamChar F d 𝔫, _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        exact trace_quadRamTestProj_eq_card_mul_trace_K1 F ψ (hρ ψ).1 (hρ ψ).2 hφ''

end Lib.HilbertGalois
