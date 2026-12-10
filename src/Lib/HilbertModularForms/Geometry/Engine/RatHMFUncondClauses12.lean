module

public import Lib.HilbertModularForms.Eisenstein.GroupRingW
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFClauses12
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFUncondBridge
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFUncondWtTwo
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Lib.HilbertModularForms.Geometry.Engine.IntegralDiamondFromAlgHMF
import Lib.HilbertModularForms.Geometry.Engine.RatModularCurveEngine
import Mathlib.Tactic.TypeStar

/-! # Unconditional Clause 1 and `ℚ`-Rationality for Clause 2 (`[F : ℚ] = 1`) -/
@[expose] public section
noncomputable section

open NumberField IsDedekindDomain TauCeti TauCeti.GlobalNumberFields Lib.HilbertModularForms
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

private def qExpTransport (F : Type) [Field F] [NumberField F]
    (hsub : Subsingleton (NarrowClassGroup F)) (eIdeal : (Ideal (𝓞 F))⁰ ≃ (Ideal (𝓞 ℚ))⁰)
    (A : Type*) [AddCommMonoid A] : QExpansion F A ≃+ QExpansion ℚ A where
  toFun c := (fun 𝔪ℚ ↦ c.1 (eIdeal.symm 𝔪ℚ), fun _ ↦ c.2 1)
  invFun c := (fun 𝔪 ↦ c.1 (eIdeal 𝔪), fun _ ↦ c.2 1)
  left_inv _ := Prod.ext (funext fun _ ↦ by simp)
    (funext fun cl ↦ by rw [@Subsingleton.elim _ hsub cl 1])
  right_inv _ := Prod.ext (funext fun _ ↦ by simp)
    (funext fun cl ↦ by rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl 1])
  map_add' _ _ := rfl

/-- Unconditional Clause 1 for all totally real `F` with `Module.finrank ℚ F = 1`, all `P`, all `k ≥ 2`, all `𝔫`. -/
theorem finrank_one_integralLatticeFull_uncond (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (hF1 : Module.finrank ℚ F = 1) (P : PolarizationData F)
    (k : ℤ) (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) :
    IntegralLatticeFull P k 𝔫 ∧ qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ := by
  obtain ⟨P₀, 𝔫ℚ, Φ, eIdeal, hsub, hMod, hCusp, hqExp, _⟩ := exists_finrank_one_bridge F hF1 k 𝔫
  have huncond := rat_integralLatticeFull_uncond ratDefaultPolData k hk 𝔫ℚ
  let eQL : QExpansion F ℂ ≃ₗ[ℂ] QExpansion ℚ ℂ :=
    { qExpTransport F hsub eIdeal ℂ with map_smul' := fun _ _ ↦ rfl }
  have hqEq {f} (hf : f ∈ ModularForms k (K1 𝔫)) :
      qExp ratDefaultPolData k (Φ f) = eQL (qExp P k f) := by
    rw [qExp_independent_of_P P P₀ hf]
    refine Prod.ext (funext fun 𝔪ℚ ↦ ?_) (funext fun cl ↦ ?_)
    · rw [show (eQL (qExp P₀ k f)).1 𝔪ℚ = (qExp P₀ k f).coeff (eIdeal.symm 𝔪ℚ) from rfl,
        ← (hqExp hf).2 (eIdeal.symm 𝔪ℚ), eIdeal.apply_symm_apply]
      rfl
    · rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl 1]
      exact (hqExp hf).1
  have hmap_Z (cℚ : QExpansion ℚ ℤ) :
      QExpansion.map (Int.castRingHom ℂ) ((qExpTransport F hsub eIdeal ℤ).symm cℚ) =
        eQL.symm (QExpansion.map (Int.castRingHom ℂ) cℚ) :=
    Prod.ext (funext fun _ ↦ rfl) (funext fun cl ↦ by rw [@Subsingleton.elim _ hsub cl 1]; rfl)
  refine ⟨fun q ⟨⟨f, hhol⟩, hf, hqf⟩ ↦ ?_, fun q ⟨⟨f, hhol⟩, hf, hqf⟩ ↦ ?_⟩
  · have hf' : f ∈ ModularForms k (K1 𝔫) := hf
    change qExp P k f = q at hqf
    have hqℚ : eQL q ∈ formsOver ratDefaultPolData k (K1 𝔫ℚ) ℂ := huncond.1
      ⟨⟨Φ f, ModularForms_le_holomorphic k _ ((hMod f).mp hf')⟩, (hMod f).mp hf',
        by change qExp ratDefaultPolData k (Φ f) = eQL q; rw [← hqf, hqEq hf']⟩
    have hle : (formsOver ratDefaultPolData k (K1 𝔫ℚ) ℂ).map eQL.symm.toLinearMap ≤
        formsOver P k (K1 𝔫) ℂ := by
      refine Submodule.map_le_iff_le_comap.mpr <| Submodule.span_le.mpr ?_
      rintro _ ⟨cℚ, ⟨⟨fℚ, _⟩, hfℚ, hcfℚ⟩, rfl⟩
      have hfℚ' : fℚ ∈ ModularForms k (K1 𝔫ℚ) := hfℚ
      have hΦfℚ : Φ.symm fℚ ∈ ModularForms k (K1 𝔫) :=
        (hMod (Φ.symm fℚ)).mpr (by rwa [Φ.apply_symm_apply])
      change eQL.symm (QExpansion.map (Int.castRingHom ℂ) cℚ) ∈ formsOver P k (K1 𝔫) ℂ
      rw [← hmap_Z]
      refine Submodule.subset_span ⟨(qExpTransport F hsub eIdeal ℤ).symm cℚ,
        ⟨⟨Φ.symm fℚ, ModularForms_le_holomorphic k _ hΦfℚ⟩, hΦfℚ, ?_⟩, rfl⟩
      change qExp P k (Φ.symm fℚ) = _
      rw [hmap_Z, ← hcfℚ]
      change _ = eQL.symm (qExp ratDefaultPolData k fℚ)
      conv_rhs => rw [← Φ.apply_symm_apply fℚ]
      rw [hqEq hΦfℚ, eQL.symm_apply_apply]
    exact eQL.symm_apply_apply q ▸ hle (Submodule.mem_map_of_mem (f := eQL.symm.toLinearMap) hqℚ)
  · have hf' : f ∈ CuspForms k (K1 𝔫) := hf
    change qExp P k f = q at hqf
    have hqℚ : eQL q ∈ cuspFormsOver ratDefaultPolData k (K1 𝔫ℚ) ℂ := huncond.2
      ⟨⟨Φ f, ModularForms_le_holomorphic k _ ((hMod f).mp hf'.1)⟩, (hCusp f).mp hf',
        by change qExp ratDefaultPolData k (Φ f) = eQL q; rw [← hqf, hqEq hf'.1]⟩
    have hle : (cuspFormsOver ratDefaultPolData k (K1 𝔫ℚ) ℂ).map eQL.symm.toLinearMap ≤
        cuspFormsOver P k (K1 𝔫) ℂ := by
      refine Submodule.map_le_iff_le_comap.mpr <| Submodule.span_le.mpr ?_
      rintro _ ⟨cℚ, ⟨⟨fℚ, _⟩, hfℚ, hcfℚ⟩, rfl⟩
      have hfℚ' : fℚ ∈ CuspForms k (K1 𝔫ℚ) := hfℚ
      have hΦfℚ : Φ.symm fℚ ∈ CuspForms k (K1 𝔫) :=
        (hCusp (Φ.symm fℚ)).mpr (by rwa [Φ.apply_symm_apply])
      change eQL.symm (QExpansion.map (Int.castRingHom ℂ) cℚ) ∈ cuspFormsOver P k (K1 𝔫) ℂ
      rw [← hmap_Z]
      refine Submodule.subset_span ⟨(qExpTransport F hsub eIdeal ℤ).symm cℚ,
        ⟨⟨Φ.symm fℚ, ModularForms_le_holomorphic k _ hΦfℚ.1⟩, hΦfℚ, ?_⟩, rfl⟩
      change qExp P k (Φ.symm fℚ) = _
      rw [hmap_Z, ← hcfℚ]
      change _ = eQL.symm (qExp ratDefaultPolData k fℚ)
      conv_rhs => rw [← Φ.apply_symm_apply fℚ]
      rw [hqEq hΦfℚ.1, eQL.symm_apply_apply]
    exact eQL.symm_apply_apply q ▸ hle (Submodule.mem_map_of_mem (f := eQL.symm.toLinearMap) hqℚ)

/-- Unconditional `ℚ`-rationality of `diamond 𝔫 𝔞 f` for all totally real `F` with `Module.finrank ℚ F = 1`. -/
theorem finrank_one_diamond_rat_uncond (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (hF1 : Module.finrank ℚ F = 1) (P : PolarizationData F)
    (k : ℤ) (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    {f : AdelicFn F} (hf : f ∈ CuspForms k (K1 𝔫))
    (hc : ∃ c : QExpansion F ℤ, QExpansion.map (Int.castRingHom ℂ) c = qExp P k f) :
    ∃ q : QExpansion F ℚ, QExpansion.map (algebraMap ℚ ℂ) q = qExp P k (diamond 𝔫 𝔞 f) := by
  obtain ⟨P₀, 𝔫ℚ, Φ, eIdeal, hsub, _, hCusp, hqExp, hdia⟩ := exists_finrank_one_bridge F hF1 k 𝔫
  have hqEq {g} (hg : g ∈ ModularForms k (K1 𝔫)) :
      qExp ratDefaultPolData k (Φ g) = qExpTransport F hsub eIdeal ℂ (qExp P k g) := by
    rw [qExp_independent_of_P P P₀ hg]
    refine Prod.ext (funext fun 𝔪ℚ ↦ ?_) (funext fun cl ↦ ?_)
    · rw [show (qExpTransport F hsub eIdeal ℂ (qExp P₀ k g)).1 𝔪ℚ =
        (qExp P₀ k g).coeff (eIdeal.symm 𝔪ℚ) from rfl, ← (hqExp hg).2 (eIdeal.symm 𝔪ℚ),
        eIdeal.apply_symm_apply]
      rfl
    · rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl 1]
      exact (hqExp hg).1
  obtain ⟨c, hcf⟩ := hc
  have hcfℚ : QExpansion.map (Int.castRingHom ℂ) (qExpTransport F hsub eIdeal ℤ c) =
      qExp ratDefaultPolData k (Φ f) := by
    rw [hqEq hf.1, ← hcf]
    exact Prod.ext (funext fun _ ↦ rfl)
      (funext fun cl ↦ by rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl 1]; rfl)
  obtain ⟨𝔞ℚ, hdia_eq⟩ := hdia 𝔞
  obtain ⟨qℚ, hqℚ⟩ :=
    rat_diamond_rat_uncond ratDefaultPolData hk 𝔫ℚ 𝔞ℚ ((hCusp f).mp hf)
      ⟨qExpTransport F hsub eIdeal ℤ c, hcfℚ⟩
  refine ⟨(qExpTransport F hsub eIdeal ℚ).symm qℚ, (qExpTransport F hsub eIdeal ℂ).injective ?_⟩
  rw [← hqEq (diamond_mem_cuspForms_gen 𝔞 hf).1, hdia_eq f hf.1, ← hqℚ]
  exact Prod.ext (funext fun _ ↦ by simp [qExpTransport, QExpansion.map])
    (funext fun cl ↦ by rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl 1]; rfl)

/-- Clause 2 for all totally real `F` with `Module.finrank ℚ F = 1`, `k ≥ 2`, `𝔫`, `𝔞` reduced strictly to `p`-adic integrality. -/
theorem finrank_one_diamondIntegralCuspStable_of_all_padic (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (hF1 : Module.finrank ℚ F = 1) (P : PolarizationData F)
    (k : ℤ) (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    {f : AdelicFn F} (hf : f ∈ CuspForms k (K1 𝔫))
    (hc : ∃ c : QExpansion F ℤ, QExpansion.map (Int.castRingHom ℂ) c = qExp P k f)
    (hpadic : ∀ (p : ℕ) [Fact p.Prime],
      ∃ (K : Type) (_ : Field K) (_ : Algebra ℤ_[p] K) (ιK : K →+* ℂ) (qₚ : QExpansion F ℤ_[p]),
        QExpansion.map (ιK.comp (algebraMap ℤ_[p] K)) qₚ = qExp P k (diamond 𝔫 𝔞 f)) :
    ∃ c' : QExpansion F ℤ, QExpansion.map (Int.castRingHom ℂ) c' = qExp P k (diamond 𝔫 𝔞 f) :=
  diamond_int_of_rat_and_all_padic 𝔞 (finrank_one_diamond_rat_uncond F hF1 P k hk 𝔫 𝔞 hf hc) hpadic

end Lib.HilbertModularForms.Geometry.Engine
