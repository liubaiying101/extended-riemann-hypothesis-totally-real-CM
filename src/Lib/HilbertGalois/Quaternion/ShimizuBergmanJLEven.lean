module

public import Lib.HilbertGalois.Interface.QuaternionJL
import Lib.HilbertGalois.Quaternion.AlignedEichlerOrder
import Lib.HilbertGalois.Quaternion.EllipticMatching
import Lib.HilbertGalois.Quaternion.GL2CharProj
import Lib.HilbertGalois.Quaternion.HeckeTestFnBridge
import Lib.HilbertGalois.Quaternion.Ramification
import Lib.HilbertGalois.Quaternion.TraceEigensystemTransfer
import Lib.HilbertModularForms.FiniteDim.FiniteDimensional
import Lib.HilbertModularForms.Hecke.Commutative
import Lib.HilbertModularForms.Hecke.QExpCompat
import Lib.HilbertModularForms.Newforms.Decomposition
import Lib.HilbertModularForms.Newforms.HilbertNewformsImpl
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Even-degree Shimizu–Bergman Jacquet–Langlands transfer

Combines the Shimizu–Bergman trace formula (`trace_cuspFormsChar_eq_trace_definiteQuatFormsChar`),
Strong Multiplicity One, `heckeU_charpoly_on_oldSpan`, `AlignedEichlerOrder`, `HeckeTestFnBridge`,
and `TraceEigensystemTransfer` to prove `QuaternionJLProp.shimizu_bergman_jl_even`.
-/

@[expose] public section
noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped NumberField nonZeroDivisors Matrix Lib.HilbertGalois

namespace Lib.HilbertGalois

private lemma mem_iSup_finset_decomp {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ι : Type*} (W : ι → Submodule ℂ V) (s : Finset ι) {x : V} (hx : x ∈ ⨆ i ∈ s, W i) :
    ∃ v : ι → V, (∀ i, v i ∈ W i) ∧ x = ∑ i ∈ s, v i := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hx
             exact ⟨fun _ ↦ 0, fun _ ↦ Submodule.zero_mem _, by simp [hx]⟩
  | @insert a s ha ih =>
    rw [Finset.iSup_insert] at hx; obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨v, hvW, rfl⟩ := ih hz
    refine ⟨fun i ↦ if i = a then y else v i, fun i ↦ by by_cases h : i = a <;> simp [h, hy, hvW], ?_⟩
    rw [Finset.sum_insert ha]; simp only [↓reduceIte]; congr 1
    exact Finset.sum_congr rfl fun i hi ↦ (ite_eq_right (fun h ↦ absurd (h ▸ hi) ha)).symm

private lemma eq_zero_of_sum_iSupIndep {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ι : Type*} [Fintype ι] {W : ι → Submodule ℂ V} (hW : iSupIndep W)
    {v : ι → V} (hv : ∀ i, v i ∈ W i) (hsum : ∑ i, v i = 0) (i : ι) : v i = 0 := by
  classical
  refine Submodule.disjoint_def.mp (iSupIndep_def.mp hW i) (v i) (hv i) ?_
  have hneg : v i = ∑ j ∈ Finset.univ.erase i, (-v j) := by
    rw [Finset.sum_neg_distrib, eq_neg_iff_add_eq_zero]
    rwa [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ i)] at hsum
  rw [hneg]; exact Submodule.sum_mem _ fun j hj ↦
    Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hj).1 ((W j).neg_mem (hv j)))

private lemma heckeT_eq_smul_oldSpan {F : Type*} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 𝔪 : (Ideal (𝓞 F))⁰} (hdiv : 𝔪.1 ∣ 𝔫.1) {χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ}
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} (hχ : χ₀.comp (narrowClassMap hdiv) = χ) {f : AdelicFn F}
    (hf : IsNormalizedNewform P k 𝔪 χ₀ f) {v : HeightOneSpectrum (𝓞 F)}
    (hndvd : ¬ v.asIdeal ∣ 𝔫.1) {g : AdelicFn F} (hg : g ∈ oldSpanOfNewform k 𝔫 𝔪 f) :
    heckeT k 𝔫 (primeIdeal0 v) g = (qExp P k f).coeff (primeIdeal0 v) • g := by
  induction hg using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨𝔡, h𝔡, rfl⟩
    rw [heckeT_levelRaise_eq hk hdiv h𝔡 hχ hndvd hf.1
      (oldSpanOfNewform_le_CuspFormsChar hdiv hχ hf.1 (Submodule.subset_span ⟨𝔡, h𝔡, rfl⟩)), hf.2.2.1 v, map_smul]
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, smul_add]
  | smul _ _ _ h1 => rw [map_smul, h1, smul_comm]

private lemma charOnIdeal_eq_of_common_pullback {F : Type*} [Field F] [NumberField F]
    {𝔫 𝔪₁ 𝔪₂ : (Ideal (𝓞 F))⁰} (h₁ : 𝔪₁.1 ∣ 𝔫.1) (h₂ : 𝔪₂.1 ∣ 𝔫.1)
    {χ₁ : NarrowRayClassGroup 𝔪₁ →* ℂˣ} {χ₂ : NarrowRayClassGroup 𝔪₂ →* ℂˣ}
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} (hχ₁ : χ₁.comp (narrowClassMap h₁) = χ)
    (hχ₂ : χ₂.comp (narrowClassMap h₂) = χ) {v : HeightOneSpectrum (𝓞 F)}
    (hv₁ : ¬ v.asIdeal ∣ 𝔪₁.1) (hv₂ : ¬ v.asIdeal ∣ 𝔪₂.1) :
    charOnIdeal χ₁ v.asIdeal = charOnIdeal χ₂ v.asIdeal := by
  let 𝔏 := (𝔪₁ * 𝔪₂) * 𝔫
  have hcomp : χ₁.comp (narrowClassMap (𝔫 := 𝔪₁ * 𝔪₂) (dvd_mul_right 𝔪₁.1 𝔪₂.1)) =
      χ₂.comp (narrowClassMap (𝔫 := 𝔪₁ * 𝔪₂) (dvd_mul_left 𝔪₂.1 𝔪₁.1)) := MonoidHom.ext fun c ↦ by
    obtain ⟨y, rfl⟩ := classMap_surjective (Modulus.dvd_iff.mpr ⟨dvd_mul_right (𝔪₁ * 𝔪₂).1 𝔫.1, Finset.Subset.refl _⟩ :
      narrowRayModulus (𝔪₁ * 𝔪₂) ∣ narrowRayModulus 𝔏) c
    have hside : ∀ {𝔪 : (Ideal (𝓞 F))⁰} (hm : 𝔪.1 ∣ 𝔫.1) (hm2 : 𝔪.1 ∣ (𝔪₁ * 𝔪₂).1)
        (χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ), χ₀.comp (narrowClassMap hm) = χ →
        (χ₀.comp (narrowClassMap hm2)) (narrowClassMap (𝔫 := 𝔏) (dvd_mul_right (𝔪₁ * 𝔪₂).1 𝔫.1) y) =
          χ (narrowClassMap (𝔫 := 𝔏) (dvd_mul_left 𝔫.1 (𝔪₁ * 𝔪₂).1) y) := fun hm hm2 χ₀ hχ₀ ↦ by
      rw [← hχ₀]; simp only [MonoidHom.comp_apply, narrowClassMap]; congr 1
      exact (DFunLike.congr_fun (classMap_comp_classMap _ _) y).trans (DFunLike.congr_fun (classMap_comp_classMap _ _) y).symm
    exact (hside h₁ (dvd_mul_right 𝔪₁.1 𝔪₂.1) χ₁ hχ₁).trans (hside h₂ (dvd_mul_left 𝔪₂.1 𝔪₁.1) χ₂ hχ₂).symm
  have hv₁₂ : ¬ v.asIdeal ∣ (𝔪₁ * 𝔪₂).1 := fun hd ↦
    (v.isPrime.mul_le.mp (Ideal.le_of_dvd hd)).elim (fun h ↦ hv₁ (Ideal.dvd_iff_le.mpr h)) (fun h ↦ hv₂ (Ideal.dvd_iff_le.mpr h))
  rw [← charOnIdeal_comp_narrowClassMap (dvd_mul_right 𝔪₁.1 𝔪₂.1) hv₁₂, hcomp,
    charOnIdeal_comp_narrowClassMap (dvd_mul_left 𝔪₂.1 𝔪₁.1) hv₁₂]

private lemma prime_dvd_absNorm_of_mem {F : Type*} [Field F] [NumberField F]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {v₀ : HeightOneSpectrum (𝓞 F)} (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal) :
    ℓ ∣ Ideal.absNorm v₀.asIdeal := by
  have hdvd_norm := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv₀))
  rw [Ideal.absNorm_span_singleton, show (ℓ : 𝓞 F) = algebraMap ℤ (𝓞 F) ℓ by simp,
    Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast] at hdvd_norm
  have hgt1 : 1 < Ideal.absNorm v₀.asIdeal := by
    have h0 := Ideal.absNorm_eq_zero_iff.not.mpr v₀.ne_bot
    have h1 := Ideal.absNorm_eq_one_iff.not.mpr v₀.isPrime.ne_top; omega
  have hp := Nat.minFac_prime hgt1.ne'
  exact ((Nat.dvd_prime hℓ).mp (hp.dvd_of_dvd_pow ((Nat.minFac_dvd _).trans hdvd_norm)) |>.resolve_left hp.ne_one) ▸ Nat.minFac_dvd _

private lemma not_isUnit_natCast_padicAlg {ℓ : ℕ} [Fact ℓ.Prime]
    (O' : Type) [CommRing O'] [IsDomain O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] :
    ¬ IsUnit (ℓ : O') := fun hunit ↦ by
  have hnonunit : ¬ IsUnit (ℓ : ℤ_[ℓ]) := fun hu ↦ by
    have h1 : ‖(ℓ : ℤ_[ℓ])‖ * ‖((hu.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])‖ = 1 := by
      rw [← norm_mul, show (ℓ : ℤ_[ℓ]) * ((hu.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1 from hu.mul_val_inv, norm_one]
    have hp : ‖(ℓ : ℤ_[ℓ])‖ = (ℓ : ℝ)⁻¹ := by simp [PadicInt.norm_p]
    have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
    linarith [mul_le_mul (le_of_eq hp) (PadicInt.norm_le_one ((hu.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) (norm_nonneg _) (by positivity),
      inv_lt_one_of_one_lt₀ hℓ1]
  have hbot : (⊤ : Submodule ℤ_[ℓ] O') = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {(ℓ : ℤ_[ℓ])})
    ⊤ Module.Finite.fg_top (fun x _ ↦ by
      have hx : x = (ℓ : ℤ_[ℓ]) • (((hunit.unit⁻¹ : O'ˣ) : O') * x) := by
        rw [Algebra.smul_def, map_natCast, ← mul_assoc, hunit.mul_val_inv, one_mul]
      rw [hx]; exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top)
    (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.span_le, Set.singleton_subset_iff]
        exact (IsLocalRing.mem_maximalIdeal (ℓ : ℤ_[ℓ])).mpr (mem_nonunits_iff.mpr hnonunit))
  exact one_ne_zero ((Submodule.mem_bot ℤ_[ℓ]).mp (hbot ▸ Submodule.mem_top))

/-- For an `ℓ`-ordinary simultaneous eigenform `f ∈ CuspFormsChar k 𝔫 ψ` (`k ≥ 3`, `v₀ ∣ ℓ ∣ 𝔫`,
`IsUnit (α v₀)`), no nonzero `g ∈ CuspFormsChar k 𝔫 ψ` shares all good Hecke eigenvalues `a v`
(`v ∤ 𝔫`) while having opposite `U_{v₀}`-eigenvalue `-ι (α v₀)`. -/
theorem no_neg_heckeU_eigenform_of_ordinary
    (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (k : ℕ) (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hℓ : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1)
    (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (ι : O' →+* ℂ) (hι : Function.Injective ι)
    (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ)
    (f : AdelicFn F)
    (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ))
    (hf0 : f ≠ 0)
    (a α : HeightOneSpectrum (𝓞 F) → O')
    (ha : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f)
    (v₀ : HeightOneSpectrum (𝓞 F)) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    (hα₀ : heckeU (k : ℤ) 𝔫 (primeIdeal0 v₀) f = ι (α v₀) • f)
    (hα₀_unit : IsUnit (α v₀))
    (g : AdelicFn F)
    (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ))
    (hga : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 v) g = ι (a v) • g)
    (hgα : heckeU (k : ℤ) 𝔫 (primeIdeal0 v₀) g = (-ι (α v₀)) • g) :
    g = 0 := by
  classical
  by_contra hg0
  let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  let χ : NarrowRayClassGroup 𝔫 →* ℂˣ := (Units.map ι.toMonoidHom).comp ψ
  have hk2 : (2 : ℤ) ≤ (k : ℤ) := by omega
  obtain ⟨ι_idx, _, 𝔪, hdiv, χ₀, h, hχ, hnew, hinj, hindep, hsup⟩ := hilbertNewform.directSumDecomp F P (k : ℤ) hk2 𝔫 χ
  let V (i : ι_idx) : Submodule ℂ (AdelicFn F) := oldSpanOfNewform (k : ℤ) 𝔫 (𝔪 i) (h i)
  obtain ⟨fi, hfi_mem, hf_sum⟩ := mem_iSup_finset_decomp V Finset.univ (by rw [← hsup] at hf; simpa [V] using hf)
  obtain ⟨gi, hgi_mem, hg_sum⟩ := mem_iSup_finset_decomp V Finset.univ (by rw [← hsup] at hg; simpa [V] using hg)
  have hgx : g = ∑ i, gi i := hg_sum
  obtain ⟨i₀, hfi₀⟩ : ∃ i₀ : ι_idx, fi i₀ ≠ 0 := by by_contra hnone; push Not at hnone; exact hf0 (by rw [hf_sum]; simp [hnone])
  have hmatch : ∀ {x : AdelicFn F} {xi : ι_idx → AdelicFn F}, (∀ i, xi i ∈ V i) → x = ∑ i, xi i →
      (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → heckeT (k : ℤ) 𝔫 (primeIdeal0 v) x = ι (a v) • x) →
      ∀ i, xi i ≠ 0 → ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (qExp P (k : ℤ) (h i)).coeff (primeIdeal0 v) = ι (a v) :=
    fun {x xi} hxi_mem hx_sum hxa i hxi_ne v hndvd ↦ by
      have hsum0 : ∑ j : ι_idx, ((qExp P (k : ℤ) (h j)).coeff (primeIdeal0 v) - ι (a v)) • xi j = 0 := by
        have h1 : heckeT (k : ℤ) 𝔫 (primeIdeal0 v) x = ∑ j, (qExp P (k : ℤ) (h j)).coeff (primeIdeal0 v) • xi j := by
          rw [hx_sum, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ heckeT_eq_smul_oldSpan P (by omega) (hdiv j) (hχ j) (hnew j) hndvd (hxi_mem j)
        simp_rw [sub_smul, Finset.sum_sub_distrib, ← h1, ← Finset.smul_sum, ← hx_sum, hxa v hndvd, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp (eq_zero_of_sum_iSupIndep hindep (fun j ↦ (V j).smul_mem _ (hxi_mem j)) hsum0 i)).resolve_right hxi_ne)
  have hsame : ∀ i, (fi i ≠ 0 ∨ gi i ≠ 0) → i = i₀ := fun i hi ↦ by
    have hcoeff : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
        (qExp P (k : ℤ) (h i)).coeff (primeIdeal0 v) = (qExp P (k : ℤ) (h i₀)).coeff (primeIdeal0 v) := fun v hndvd ↦ by
      have hci₀ := hmatch hfi_mem hf_sum ha i₀ hfi₀ v hndvd
      rcases hi with hfi_ne | hgi_ne
      · exact (hmatch hfi_mem hf_sum ha i hfi_ne v hndvd).trans hci₀.symm
      · exact (hmatch hgi_mem hgx hga i hgi_ne v hndvd).trans hci₀.symm
    have hsmo := hilbertNewform.strongMultiplicityOne F P (k : ℤ) hk2 (𝔪 i) (𝔪 i₀) (χ₀ i) (χ₀ i₀) (h i) (h i₀)
      (hnew i) (hnew i₀) (fun v hv₁ hv₂ ↦ charOnIdeal_eq_of_common_pullback (hdiv i) (hdiv i₀) (hχ i) (hχ i₀) hv₁ hv₂)
      ⟨(narrowRayModulus 𝔫).support, fun v hv ↦ hcoeff v fun hd ↦ hv ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mpr hd)⟩
    by_contra hne; exact hinj i i₀ hne hsmo.2
  have hfV : f ∈ V i₀ := by rw [hf_sum, Finset.sum_eq_single i₀ (fun i _ hi ↦ by_contra fun h0 ↦ hi (hsame i (Or.inl h0))) (fun h ↦ absurd (Finset.mem_univ i₀) h)]; exact hfi_mem i₀
  have hgV : g ∈ V i₀ := by rw [hgx, Finset.sum_eq_single i₀ (fun i _ hi ↦ by_contra fun h0 ↦ hi (hsame i (Or.inr h0))) (fun h ↦ absurd (Finset.mem_univ i₀) h)]; exact hgi_mem i₀
  have hpoly_f := hilbertNewform.heckeU_charpoly_on_oldSpan F P (k : ℤ) hk2 𝔫 (𝔪 i₀) (hdiv i₀) (χ₀ i₀) (h i₀) (hnew i₀) v₀ (hℓ v₀ hv₀) f hfV
  have hpoly_g := hilbertNewform.heckeU_charpoly_on_oldSpan F P (k : ℤ) hk2 𝔫 (𝔪 i₀) (hdiv i₀) (χ₀ i₀) (h i₀) (hnew i₀) v₀ (hℓ v₀ hv₀) g hgV
  let U : Module.End ℂ (AdelicFn F) := heckeU (k : ℤ) 𝔫 (primeIdeal0 v₀)
  let μ : ℂ := ι (α v₀); let c₀ : ℂ := (qExp P (k : ℤ) (h i₀)).coeff (primeIdeal0 v₀)
  have hμ : μ ≠ 0 := (hα₀_unit.map ι).ne_zero
  have hU_pow : ∀ (m : ℕ) (x : AdelicFn F) (lam : ℂ), U x = lam • x → (U ^ m) x = lam ^ m • x := fun m x lam hx ↦ by
    induction m with | zero => simp | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hx, smul_smul, mul_comm, pow_succ']
  by_cases hvm : v₀.asIdeal ∣ (𝔪 i₀).1
  · have hlin : ∀ {x : AdelicFn F} {lam : ℂ}, lam ≠ 0 → x ≠ 0 → U x = lam • x →
        (U ^ ((narrowRayModulus 𝔫).exponent v₀ - (narrowRayModulus (𝔪 i₀)).exponent v₀) * (U - c₀ • 1)) x = 0 → lam = c₀ := fun {x lam} hlam hx0 hxU hpx ↦ by
      rw [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hxU, ← sub_smul, map_smul, hU_pow _ x lam hxU, smul_smul] at hpx
      exact sub_eq_zero.mp ((mul_eq_zero.mp ((smul_eq_zero.mp hpx).resolve_right hx0)).resolve_right (pow_ne_zero _ hlam))
    exact hμ ((mul_eq_zero.mp (show (2 : ℂ) * μ = 0 by linear_combination hlin hμ hf0 hα₀ (hpoly_f.1 hvm) - hlin (neg_ne_zero.mpr hμ) hg0 hgα (hpoly_g.1 hvm))).resolve_left two_ne_zero)
  · let β : ℂ := charOnIdeal (χ₀ i₀) v₀.asIdeal * (Ideal.absNorm v₀.asIdeal : ℂ) ^ ((k : ℤ) - 1).toNat
    have hquad : ∀ {x : AdelicFn F} {lam : ℂ}, lam ≠ 0 → x ≠ 0 → U x = lam • x →
        (U ^ ((narrowRayModulus 𝔫).exponent v₀ - 1) * (U ^ 2 - c₀ • U + β • (1 : Module.End ℂ (AdelicFn F)))) x = 0 → lam ^ 2 - c₀ * lam + β = 0 := fun {x lam} hlam hx0 hxU hpx ↦ by
      have hq : (U ^ 2 - c₀ • U + β • (1 : Module.End ℂ (AdelicFn F))) x = (lam ^ 2 - c₀ * lam + β) • x := by
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hU_pow 2 x lam hxU, hxU, smul_smul, ← sub_smul, ← add_smul]
      rw [mul_apply_eq_comp, hq, map_smul, hU_pow _ x lam hxU, smul_smul] at hpx
      exact (mul_eq_zero.mp ((smul_eq_zero.mp hpx).resolve_right hx0)).resolve_right (pow_ne_zero _ hlam)
    have hf_quad := hquad hμ hf0 hα₀ (hpoly_f.2 hvm)
    have hg_quad : μ ^ 2 + c₀ * μ + β = 0 := by linear_combination hquad (neg_ne_zero.mpr hμ) hg0 hgα (hpoly_g.2 hvm)
    have hc0 : c₀ = 0 := (mul_eq_zero.mp (show (2 * μ) * c₀ = 0 by linear_combination hg_quad - hf_quad)).resolve_left (mul_ne_zero two_ne_zero hμ)
    have hμ2 : μ ^ 2 = -β := by rw [hc0, zero_mul, sub_zero] at hf_quad; exact eq_neg_of_add_eq_zero_left hf_quad
    let N := Nat.card (NarrowRayClassGroup (𝔪 i₀)); let _ : Fintype (NarrowRayClassGroup (𝔪 i₀)) := Fintype.ofFinite _
    have hv_mem : v₀.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus (𝔪 i₀)) := mem_integralIdealsPrimeTo_of_not_dvd (𝔮 := primeIdeal0 v₀) v₀.isPrime hvm
    have hchar_pow : charOnIdeal (χ₀ i₀) v₀.asIdeal ^ N = 1 := by
      simp only [charOnIdeal, hv_mem, ↓reduceDIte]; rw [← Units.val_pow_eq_pow_val, ← map_pow,
        show (idealClass (narrowRayModulus (𝔪 i₀)) ⟨v₀.asIdeal, hv_mem⟩) ^ N = 1 from by
          rw [show N = Fintype.card (NarrowRayClassGroup (𝔪 i₀)) from Nat.card_eq_fintype_card]; exact pow_card_eq_one, map_one, Units.val_one]
    have hpow_C : μ ^ (4 * N) = (Ideal.absNorm v₀.asIdeal : ℂ) ^ (2 * ((k : ℤ) - 1).toNat * N) := by
      rw [show 4 * N = 2 * (2 * N) by ring, pow_mul, hμ2, pow_mul (-β) 2 N, neg_sq]
      simp only [β, mul_pow, pow_right_comm _ 2 N, hchar_pow, one_pow, one_mul, ← pow_mul]; congr 1; ring
    have hpow_O : (α v₀) ^ (4 * N) = (Ideal.absNorm v₀.asIdeal : O') ^ (2 * ((k : ℤ) - 1).toNat * N) := hι (by simpa only [map_pow, map_natCast] using hpow_C)
    have hunit_norm : IsUnit (Ideal.absNorm v₀.asIdeal : O') :=
      (isUnit_pow_iff (Nat.mul_ne_zero (Nat.mul_ne_zero two_ne_zero (by omega)) (Nat.card_pos (α := NarrowRayClassGroup (𝔪 i₀))).ne')).mp (hpow_O ▸ hα₀_unit.pow (4 * N))
    obtain ⟨m, hm⟩ := prime_dvd_absNorm_of_mem (Fact.out : ℓ.Prime) hv₀; rw [hm, Nat.cast_mul] at hunit_norm
    exact not_isUnit_natCast_padicAlg O' (isUnit_of_mul_isUnit_left hunit_norm)

/-- Exact discharge of Field 1 (`shimizu_bergman_jl_even`) of frozen `QuaternionJLProp`. -/
theorem shimizu_bergman_jl_even_impl
    (ℓ : ℕ) [hℓ_prime : Fact ℓ.Prime]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (_hF : 2 ≤ Module.finrank ℚ F)
    (hFeven : Even (Module.finrank ℚ F))
    (k : ℕ) (_hk_odd : Odd k) (hk3 : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hℓ : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1)
    (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (ι : O' →+* ℂ) (hι : Function.Injective ι)
    (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ)
    (f : AdelicFn F)
    (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ))
    (hf0 : f ≠ 0)
    (a α : HeightOneSpectrum (𝓞 F) → O')
    (ha : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f)
    (hα : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
      heckeU (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (α v) • f)
    (hα_unit : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → IsUnit (α v)) :
    ∃ (D : QuatAlg F) (𝒪 : D.QuatOrder)
      (φ : ∀ v : New.FinPlace F,
        D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
      (K : Subgroup D.QuatAdelic)
      (f_D : DefiniteQuatFn D (QuatWeight.parallel k)),
      D.IsDefiniteQuat ∧
      D.IsEichlerOrder 𝔫 𝒪 ∧
      IsExactQuatLevelK1 D 𝒪 𝔫 φ K ∧
      IsOpen (K : Set D.QuatAdelic) ∧
      f_D ∈ DefiniteQuatForms D (QuatWeight.parallel k) K ∧
      f_D ≠ 0 ∧
      (∀ v : New.FinPlace F, ¬ v.asIdeal ∣ 𝔫.1 →
        quatHeckeT D v (φ v) K f_D = ι (a v) • f_D) ∧
      (∀ v : New.FinPlace F, (ℓ : 𝓞 F) ∈ v.asIdeal →
        quatHeckeU D v (φ v) K f_D = ι (α v) • f_D) ∧
      (∀ (𝔞 : (Ideal (𝓞 F))⁰) (x : (New.𝔸f F)ˣ),
        (∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 → ¬ v.asIdeal ∣ 𝔞.1) →
        IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal x = FractionalIdeal.mk0 F 𝔞 →
        (∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 → (x : New.𝔸f F) v = 1) →
        quatRightTranslate (D.scalarAdelic x) f_D =
          (ι (charOnIdeal ψ 𝔞.1) * (Ideal.absNorm 𝔞.1 : ℂ) ^ (k - 2)) • f_D) := by
  classical
  obtain ⟨D, hdef, hfin⟩ := exists_definite_quatAlg_of_even_finrank (F := F) hFeven
  obtain ⟨e⟩ := exists_adelicSplitIso D hfin
  obtain ⟨𝒪, hEich, hK1_exact, hK1_open, hK1_cpt⟩ := exists_aligned_eichlerOrder_exactK1 D e 𝔫
  let K := D.K1Quat e 𝔫; let χ : NarrowRayClassGroup 𝔫 →* ℂˣ := (Units.map ι.toMonoidHom).comp ψ
  let V := CuspFormsChar (F := F) (k : ℤ) 𝔫 χ; let V' := DefiniteQuatFormsChar D e k 𝔫 χ
  have : FiniteDimensional ℂ (DefiniteQuatForms D (QuatWeight.parallel k) K) :=
    finiteDimensional_definiteQuatForms D hdef (QuatWeight.parallel k) K hK1_open
  have : FiniteDimensional ℂ V' := FiniteDimensional.of_injective
    (Submodule.inclusion (inf_le_left : V' ≤ DefiniteQuatForms D (QuatWeight.parallel k) K)) (Submodule.inclusion_injective _)
  have hℓ_not_top : Ideal.span {(ℓ : 𝓞 F)} ≠ ⊤ := fun htop ↦ by
    have hnu := (Ideal.span_singleton_eq_top.mp htop).map (Algebra.norm ℤ)
    rw [show (ℓ : 𝓞 F) = algebraMap ℤ (𝓞 F) ℓ by simp, Algebra.norm_algebraMap] at hnu
    have hgt := one_lt_pow₀ (by exact_mod_cast hℓ_prime.out.one_lt : (1 : ℤ) < ℓ) (Module.finrank_pos (R := ℤ) (M := 𝓞 F)).ne'
    rcases Int.isUnit_iff.mp hnu with h | h <;> omega
  obtain ⟨M, hM_max, hM_le⟩ := Ideal.exists_le_maximal (Ideal.span {(ℓ : 𝓞 F)}) hℓ_not_top
  let v₀ : HeightOneSpectrum (𝓞 F) := ⟨M, hM_max.isPrime, fun hb ↦
    (Nat.cast_ne_zero.mpr hℓ_prime.out.ne_zero) (Ideal.mem_bot.mp (hb ▸ hM_le (Ideal.subset_span rfl)))⟩
  have hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal := hM_le (Ideal.subset_span rfl)
  let I : Type _ := {v : HeightOneSpectrum (𝓞 F) // ¬ v.asIdeal ∣ 𝔫.1 ∨ (ℓ : 𝓞 F) ∈ v.asIdeal}
  let φ_hk (v : HeightOneSpectrum (𝓞 F)) := heckeTestFn (F := F) (k : ℤ) 𝔫 (primeIdeal0 v)
  let T_op (v : HeightOneSpectrum (𝓞 F)) : Module.End ℂ V :=
    (heckeT (k : ℤ) 𝔫 (primeIdeal0 v)).restrict (fun _ hx ↦ heckeT_mem_CuspFormsChar hx)
  let T'_op (v : New.FinPlace F) : Module.End ℂ V' :=
    (quatConvLin D (QuatWeight.parallel k) K (isQuatTestFn_pullback D e k 𝔫 (isGL2TestFn_heckeTestFn (k : ℤ) 𝔫 v))).restrict
      (fun _ hx ↦ quatConvOp_pullback_mem_definiteQuatFormsChar D e (isGL2TestFn_heckeTestFn (k : ℤ) 𝔫 v) hx)
  have hT'_eq (v : New.FinPlace F) (x : V') : (T'_op v x).1 = quatHeckeT D v (e.localSplit v) K x.1 :=
    quatConvOp_pullback_heckeTestFn_eq_quatHeckeT D e k 𝔫 v x.2.1
  have hT_comm : ∀ v₁ v₂ : HeightOneSpectrum (𝓞 F), Commute (T_op v₁) (T_op v₂) := fun v₁ v₂ ↦ by
    ext x z g; exact congrFun (congrFun (heckeT_comm_on_ModularFormsChar (k := (k : ℤ))
      (primeIdeal0_isPrime v₁) (primeIdeal0_isPrime v₂) x.2.1) z) g
  have hT'_comm : ∀ v₁ v₂ : New.FinPlace F, Commute (T'_op v₁) (T'_op v₂) := fun v₁ v₂ ↦ by
    by_cases h12 : v₁ = v₂; · subst h12; rfl
    · ext x g idx; change (T'_op v₁ (T'_op v₂ x)).1 g idx = (T'_op v₂ (T'_op v₁ x)).1 g idx
      rw [hT'_eq v₁ _, hT'_eq v₂ x, hT'_eq v₂ _, hT'_eq v₁ x]
      exact congrFun (congrFun (quatHeckeT_comm D h12 (e.localSplit v₁) (e.localSplit v₂) K
        hK1_open hK1_cpt (isLocalProductAt_K1Quat D e 𝔫 v₁) (isLocalProductAt_K1Quat D e 𝔫 v₂) x.2.1.2.2) g) idx
  let B : Module.End ℂ V := T_op v₀; let B' : Module.End ℂ V' := T'_op v₀; let i₀ : I := ⟨v₀, Or.inr hv₀⟩
  let A (i : I) : Module.End ℂ V := if i.1 = v₀ then B ^ 2 else T_op i.1
  let A' (i : I) : Module.End ℂ V' := if i.1 = v₀ then B' ^ 2 else T'_op i.1
  have hA : ∀ i j : I, Commute (A i) (A j) := fun i j ↦ by
    dsimp only [A]; split_ifs <;> [rfl; exact (hT_comm v₀ j.1).pow_left 2; exact (hT_comm i.1 v₀).pow_right 2; exact hT_comm i.1 j.1]
  have hA' : ∀ i j : I, Commute (A' i) (A' j) := fun i j ↦ by
    dsimp only [A']; split_ifs <;> [rfl; exact (hT'_comm v₀ j.1).pow_left 2; exact (hT'_comm i.1 v₀).pow_right 2; exact hT'_comm i.1 j.1]
  have hBA : ∀ i : I, Commute B (A i) := fun i ↦ by dsimp only [A]; split_ifs <;> [exact (Commute.refl B).pow_right 2; exact hT_comm v₀ i.1]
  have hBA' : ∀ i : I, Commute B' (A' i) := fun i ↦ by dsimp only [A']; split_ifs <;> [exact (Commute.refl B').pow_right 2; exact hT'_comm v₀ i.1]
  let μ : ℂ := ι (α v₀); have hμ : μ ≠ 0 := ((hα_unit v₀ hv₀).map ι).ne_zero
  let θ (i : I) : ℂ := if i.1 = v₀ then μ ^ 2 else if _ : ¬ i.1.asIdeal ∣ 𝔫.1 then ι (a i.1) else ι (α i.1)
  have h_tr : ∀ L : List I, LinearMap.trace ℂ V (B * (L.map A).prod) = LinearMap.trace ℂ V' (B' * (L.map A').prod) := by
    let φ_A (i : I) := if i.1 = v₀ then gl2Conv (K1 𝔫) (φ_hk v₀) (φ_hk v₀) else φ_hk i.1
    have hφ_A_test (i : I) : IsGL2TestFn (K1 𝔫) (φ_A i) := by
      dsimp only [φ_A]; split_ifs <;> [exact isGL2TestFn_gl2Conv (isGL2TestFn_heckeTestFn _ _ _) (isGL2TestFn_heckeTestFn _ _ _); exact isGL2TestFn_heckeTestFn _ _ _]
    have hφ_A_even (i : I) : SupportedOnEvenDet v₀ (φ_A i) := by
      dsimp only [φ_A]; split_ifs with hi
      · intro g hg; by_contra hnone; apply hg
        have hzero (q : GL (Fin 2) (New.𝔸f F) ⧸ K1 𝔫) : φ_hk v₀ q.out * φ_hk v₀ (q.out⁻¹ * g) = 0 := by
          by_contra hq; simp only [mul_eq_zero, not_or] at hq
          have hadd : HasEvenDetOrd v₀ (q.out * (q.out⁻¹ * g)) := by
            rw [HasEvenDetOrd, detOrdAt_mul]
            exact (supportedOnOddDet_heckeTestFn_self (k : ℤ) 𝔫 (primeIdeal0 v₀) v₀.isPrime _ hq.1).add_odd
              (supportedOnOddDet_heckeTestFn_self (k : ℤ) 𝔫 (primeIdeal0 v₀) v₀.isPrime _ hq.2)
          exact hnone (by simpa only [mul_inv_cancel_left] using hadd)
        simp [gl2Conv, hzero]
      · exact supportedOnEvenDet_heckeTestFn_ne (k : ℤ) 𝔫 (primeIdeal0 v₀) (primeIdeal0 i.1)
          v₀.isPrime i.1.isPrime (fun heq ↦ hi (HeightOneSpectrum.ext (congrArg Subtype.val heq)))
    let opV {φ₁} (hφ₁ : IsGL2TestFn (K1 𝔫) φ₁) : Module.End ℂ V :=
      (gl2ConvLin (K1 𝔫) hφ₁).restrict (fun _ hx ↦ gl2ConvOp_mem_cuspFormsChar hφ₁ hx)
    let opV' {φ₁} (hφ₁ : IsGL2TestFn (K1 𝔫) φ₁) : Module.End ℂ V' :=
      (quatConvLin D (QuatWeight.parallel k) K (isQuatTestFn_pullback D e k 𝔫 hφ₁)).restrict
        (fun _ hx ↦ quatConvOp_pullback_mem_definiteQuatFormsChar D e hφ₁ hx)
    have hstep : ∀ (L : List I) (φ₀ : GL (Fin 2) (New.𝔸f F) → ℂ) (hφ₀ : IsGL2TestFn (K1 𝔫) φ₀),
        SupportedOnOddDet v₀ φ₀ → ∃ (φ₁ : GL (Fin 2) (New.𝔸f F) → ℂ) (hφ₁ : IsGL2TestFn (K1 𝔫) φ₁),
          SupportedOnOddDet v₀ φ₁ ∧ opV hφ₁ = opV hφ₀ * (L.map A).prod ∧ opV' hφ₁ = opV' hφ₀ * (L.map A').prod := by
      intro L; induction L with
      | nil => intro φ₀ hφ₀ hodd₀; exact ⟨φ₀, hφ₀, hodd₀, by simp, by simp⟩
      | cons i L ih =>
        intro φ₀ hφ₀ hodd₀; let ψ₀ := gl2Conv (K1 𝔫) φ₀ (φ_A i); have hψ₀ := isGL2TestFn_gl2Conv hφ₀ (hφ_A_test i)
        have hop_V : opV hψ₀ = opV hφ₀ * A i := by
          ext x z g; change gl2ConvOp (K1 𝔫) ψ₀ x.1 z g = gl2ConvOp (K1 𝔫) φ₀ (A i x).1 z g
          rw [gl2ConvOp_gl2Conv_eq hφ₀ (hφ_A_test i) (CuspFormsChar_le_CuspForms _ _ _ x.2).1.1.1.2]; congr 2; dsimp only [φ_A, A]; split_ifs
          · rw [pow_two, mul_apply_eq_comp,
              gl2ConvOp_gl2Conv_eq (isGL2TestFn_heckeTestFn _ _ _) (isGL2TestFn_heckeTestFn _ _ _) (CuspFormsChar_le_CuspForms _ _ _ x.2).1.1.1.2,
              gl2ConvOp_heckeTestFn_eq_heckeT _ _ _ (CuspFormsChar_le_CuspForms _ _ _ x.2).1.1.1.2,
              gl2ConvOp_heckeTestFn_eq_heckeT _ _ _ (CuspFormsChar_le_CuspForms _ _ _ (heckeT_mem_CuspFormsChar x.2)).1.1.1.2]; rfl
          · exact gl2ConvOp_heckeTestFn_eq_heckeT _ _ _ (CuspFormsChar_le_CuspForms _ _ _ x.2).1.1.1.2
        have hop_V' : opV' hψ₀ = opV' hφ₀ * A' i := by
          ext x g idx; change quatConvOp D (QuatWeight.parallel k) K (pullbackQuatTestFn D e k ψ₀) x.1 g idx =
            quatConvOp D (QuatWeight.parallel k) K (pullbackQuatTestFn D e k φ₀) (A' i x).1 g idx
          rw [quatConvOp_pullback_gl2Conv_eq D e k 𝔫 hφ₀ (hφ_A_test i) x.2.1]; congr 3; dsimp only [φ_A, A']; split_ifs
          · rw [pow_two, mul_apply_eq_comp, quatConvOp_pullback_gl2Conv_eq D e k 𝔫
              (isGL2TestFn_heckeTestFn _ _ _) (isGL2TestFn_heckeTestFn _ _ _) x.2.1]; rfl
          · rfl
        obtain ⟨φ₁, hφ₁, hodd₁, h1, h2⟩ := ih ψ₀ hψ₀ (supportedOnOddDet_gl2Conv_odd_even v₀ (K1 𝔫) hodd₀ (hφ_A_even i))
        exact ⟨φ₁, hφ₁, hodd₁, by rw [h1, hop_V, List.map_cons, List.prod_cons, mul_assoc],
          by rw [h2, hop_V', List.map_cons, List.prod_cons, mul_assoc]⟩
    intro L; obtain ⟨φ₁, hφ₁, hodd₁, hV_eq, hV'_eq⟩ := hstep L (φ_hk v₀) (isGL2TestFn_heckeTestFn _ _ _)
      (supportedOnOddDet_heckeTestFn_self _ _ _ v₀.isPrime)
    have hB_eq : opV (isGL2TestFn_heckeTestFn (k : ℤ) 𝔫 v₀) = B := by
      ext x z g; exact congrFun (congrFun (gl2ConvOp_heckeTestFn_eq_heckeT _ _ _ (CuspFormsChar_le_CuspForms _ _ _ x.2).1.1.1.2) z) g
    rw [← hB_eq, ← hV_eq, show B' = opV' (isGL2TestFn_heckeTestFn (k : ℤ) 𝔫 v₀) from rfl, ← hV'_eq]
    exact trace_cuspFormsChar_eq_trace_definiteQuatFormsChar D hdef e hk3 𝔫 χ v₀ hφ₁ hodd₁
  have h_pos : ∃ v : V, v ≠ 0 ∧ B v = μ • v ∧ ∀ i : I, A i v = θ i • v := by
    refine ⟨⟨f, hf⟩, fun h0 ↦ hf0 (congrArg Subtype.val h0), Subtype.ext (hα v₀ hv₀), fun i ↦ Subtype.ext ?_⟩
    dsimp only [A, θ]; by_cases hi : i.1 = v₀
    · simp only [hi, ↓reduceIte, pow_two, mul_apply_eq_comp]
      change heckeU (k : ℤ) 𝔫 (primeIdeal0 v₀) (heckeU (k : ℤ) 𝔫 (primeIdeal0 v₀) f) = _
      rw [hα v₀ hv₀, map_smul, hα v₀ hv₀, smul_smul, ← sq]; rfl
    · by_cases hnd : ¬ i.1.asIdeal ∣ 𝔫.1
      · simp only [hi, hnd, ↓reduceIte]; exact ha i.1 hnd
      · simp only [hi, hnd, ↓reduceIte]; exact hα i.1 (i.2.resolve_left hnd)
  have h_no_neg : ∀ v : V, (∀ i : I, A i v = θ i • v) → B v = (-μ) • v → v = 0 := fun v hvA hvB ↦ Subtype.ext <|
    no_neg_heckeU_eigenform_of_ordinary ℓ F k hk3 𝔫 hℓ O' ι hι ψ f hf hf0 a α ha v₀ hv₀ (hα v₀ hv₀) (hα_unit v₀ hv₀)
      v.1 v.2 (fun w hnd ↦ by
        simpa [A, θ, T_op, show w ≠ v₀ from fun heq ↦ hnd (heq ▸ hℓ v₀ hv₀), hnd] using congrArg Subtype.val (hvA ⟨w, Or.inl hnd⟩))
      (congrArg Subtype.val hvB)
  obtain ⟨f_D, hfD_ne, hfD_B, hfD_A⟩ := exists_joint_eigenvector_of_signed_trace_eq hA hA' hBA hBA' θ μ hμ i₀
    (by simp [A, i₀]) (by simp [A', i₀]) (by simp [θ, i₀]) h_tr h_pos h_no_neg
  refine ⟨D, 𝒪, e.localSplit, K, f_D.1, hdef, hEich, hK1_exact, hK1_open, f_D.2.1, fun h0 ↦ hfD_ne (Subtype.ext h0),
    fun v hnd ↦ ?_, fun v hv ↦ ?_, fun 𝔞 x hcop hfrac hone ↦ ?_⟩
  · have hne : v ≠ v₀ := fun heq ↦ hnd (heq ▸ hℓ v₀ hv₀)
    have h1 := congrArg Subtype.val (hfD_A ⟨v, Or.inl hnd⟩); dsimp only [A', θ] at h1; simp [hne, hnd] at h1; rw [← hT'_eq v f_D, h1]
  · by_cases heq : v = v₀
    · subst heq; rw [← hT'_eq v₀ f_D]; exact congrArg Subtype.val hfD_B
    · have h1 := congrArg Subtype.val (hfD_A ⟨v, Or.inr hv⟩); dsimp only [A', θ] at h1; simp [heq, hℓ v hv] at h1; rw [← hT'_eq v f_D, h1]
  · rw [definiteQuatFormsChar_centralChar D e (by omega : 2 ≤ k) f_D.2 𝔞 x hcop hfrac hone, charOnIdeal_map]

end Lib.HilbertGalois
