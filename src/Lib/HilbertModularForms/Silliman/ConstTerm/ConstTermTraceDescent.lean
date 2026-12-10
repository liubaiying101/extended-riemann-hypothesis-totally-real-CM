module

public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
public import Lib.HilbertModularForms.Silliman.ConstTerm.FlatBaseChangeRPrime
public import Lib.HilbertModularForms.Silliman.PIDRetraction
import Lib.HilbertModularForms.Hecke.CuspConstantTerms
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.TraceDescent
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Galois Trace Descent for `formsOverChar` and Exact `constTermMap`

Descends odd-weight constant-term lifts from `R' := extRing E R = R ⊗[ℤ_[p]] E.O'` down to an
arbitrary finite flat `ℤ_[p]`-algebra `R` using `IntegralConstTerm.TraceDescent` (without
inverting `|Gal|`):
1. `trace_descent_formsOverChar_and_constTerm`: applies `QExpansion.mapLinear (extRingTrace E R)`
   to descend `G_k' ∈ formsOverChar P k 𝔫 R' ψ'` down to `G_k ∈ formsOverChar P k 𝔫 R ψ`,
   preserving exact `constTermMap P p k 𝔫 f = φ ∘ v` at every `φ : R →+* ℂ`.
2. `exists_constTermLift_descent_of_extRing`: wraps `trace_descent_formsOverChar_and_constTerm`
   to lift any `C_pkChar` constant-term surjectivity theorem from `extRing E R` to `R`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
  TauCeti.GlobalNumberFields Lib.BrumerStark Lib.HilbertModularForms
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section ConstTermTraceDescent

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
  [NumberField.IsTotallyReal F]

omit [Fact p.Prime] in
private lemma constTermMap_sum_smul (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (f : ι → AdelicFn F)
    (hf : ∀ i ∈ s, f i ∈ ModularForms k (K1 𝔫)) :
    constTermMap P p k 𝔫 (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • constTermMap P p k 𝔫 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext g
    simp only [Finset.sum_empty, constTermMap, normConstTermAdelic, normConstTerm, Pi.zero_apply]
    split_ifs
    · have h0 : rawConstTerm 𝔫 (0 : AdelicFn F) (cuspRepToGL P (cuspRepOfGL P 𝔫 g)) = 0 :=
        rawConstTerm_eq_of_tendsto (ModularForms k (K1 𝔫)).zero_mem tendsto_const_nhds
      change rawConstTerm 𝔫 (0 : AdelicFn F) (cuspRepToGL P (cuspRepOfGL P 𝔫 g)) * _ * _ * _ = 0
      rw [h0, zero_mul, zero_mul, zero_mul]
    · rfl
  | @insert a s ha ih =>
    have hf_a : f a ∈ ModularForms k (K1 𝔫) := hf a (Finset.mem_insert_self a s)
    have hf_s : ∑ i ∈ s, c i • f i ∈ ModularForms k (K1 𝔫) :=
      Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ← ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    ext g
    simp only [constTermMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with hg
    · simp only [normConstTermAdelic, normConstTerm]
      change rawConstTerm 𝔫 (c a • f a + ∑ i ∈ s, c i • f i) _ * _ * _ * _ = _
      rw [rawConstTerm_add (Submodule.smul_mem _ _ hf_a) hf_s, rawConstTerm_smul (c a) hf_a]
      change (c a * rawConstTerm 𝔫 (f a) _ + rawConstTerm 𝔫 (∑ i ∈ s, c i • f i) _) * _ * _ * _ =
        c a * (rawConstTerm 𝔫 (f a) _ * _ * _ * _) +
          rawConstTerm 𝔫 (∑ i ∈ s, c i • f i) _ * _ * _ * _
      ring
    · simp

omit [NumberField.IsTotallyReal F] in
/-- Base-changed `v ∈ C_pkChar p k 𝔫 R ψ` belongs to `C_pkChar p k 𝔫 (extRing E R) ψ'`. -/
theorem mem_C_pkChar_extRing (E : UnramifiedPadicExt p)
    {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {R : Type} [CommRing R] [Algebra ℤ_[p] R]
    {ψ : NarrowRayClassGroup 𝔫 →* Rˣ} {v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R}
    (hv : v ∈ C_pkChar p k 𝔫 R ψ) :
    (algebraMap R (extRing E R) ∘ v) ∈
      C_pkChar p k 𝔫 (extRing E R)
        ((Units.map (algebraMap R (extRing E R)).toMonoidHom).comp ψ) := by
  let ι := algebraMap R (extRing E R)
  refine ⟨⟨fun g hg ↦ by simp [Function.comp_apply, hv.1.1 g hg],
    fun g u hu ↦ by simp [Function.comp_apply, hv.1.2.1 g u hu],
    fun g b hb ↦ ?_⟩, ?_⟩
  · change ι (v (diagEmb b * g)) = borelSign k (extRing E R) b * ι (v g)
    rw [hv.1.2.2 g b hb, map_mul]
    congr 1
    unfold borelSign
    split_ifs <;> simp
  · rw [SetLike.mem_coe, Submodule.mem_iInf]
    intro 𝔞
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
    ext g
    have hmem := (Submodule.mem_iInf _).mp hv.2 𝔞
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hmem
    have hg := congrFun hmem g
    change ι (diamondCusp 𝔫 𝔞 R v g) = ι (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : R) * ι (v g)
    rw [← map_mul, hg]
    rfl

/-- **FT4 Constant-Term & `formsOverChar` Trace Descent for Arbitrary Finite Flat `R`:**
descends `G_k' ∈ formsOverChar P k 𝔫 (extRing E R) ψ'` matching `constTermMap` against
`algebraMap R (extRing E R) ∘ v` down to `G_k := QExpansion.mapLinear (extRingTrace E R) G_k'`
matching `constTermMap` against `v` at EVERY `φ : R →+* ℂ`. -/
theorem trace_descent_formsOverChar_and_constTerm
    (E : UnramifiedPadicExt p)
    (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R]
    (ψ : NarrowRayClassGroup 𝔫 →* Rˣ)
    (v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R)
    (G_k' : QExpansion F (extRing E R))
    (hGk' : G_k' ∈ formsOverChar P k 𝔫 (extRing E R)
      ((Units.map (algebraMap R (extRing E R)).toMonoidHom).comp ψ))
    (hconst' : ∀ (φ' : extRing E R →+* ℂ) (f' : AdelicFn F),
      f' ∈ ModularFormsChar k 𝔫
        ((Units.map φ'.toMonoidHom).comp
          ((Units.map (algebraMap R (extRing E R)).toMonoidHom).comp ψ)) →
      qExp P k f' = QExpansion.map φ' G_k' →
      constTermMap P p k 𝔫 f' = φ' ∘ (algebraMap R (extRing E R) ∘ v)) :
    let G_k := QExpansion.mapLinear (extRingTrace E R) G_k'
    G_k ∈ formsOverChar P k 𝔫 R ψ ∧
      ∀ (φ : R →+* ℂ) (f : AdelicFn F),
        f ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ) →
        qExp P k f = QExpansion.map φ G_k →
        constTermMap P p k 𝔫 f = φ ∘ v := by
  classical
  intro G_k
  let R' := extRing E R
  let tR : R' := (1 : R) ⊗ₜ[ℤ_[p]] E.t
  have hforms : G_k ∈ formsOverChar P k 𝔫 R ψ :=
    QExpansion_mapLinear_mem_formsOverChar_of_trace_general P k 𝔫
      (algebraMap_extRing_injective E R) (instModuleFinite_extRing E R)
      (extRingAct E R) (extRingAct_commutes E R) (extRingTrace E R) tR
      (extRingTrace_eq_sum E R) hGk'
  have hmap_sum (φ : R →+* ℂ) (φtilde : R' →+* ℂ)
      (hφtilde : φtilde.comp (algebraMap R R') = φ) :
      QExpansion.map φ G_k =
        ∑ σ : E.Gal, (φtilde (extRingAct E R σ tR)) •
          QExpansion.map (φtilde.comp (extRingAct E R σ).toRingHom) G_k' := by
    have hcoeff (x : R') : φ (extRingTrace E R x) =
        ∑ σ : E.Gal,
          φtilde (extRingAct E R σ tR) * (φtilde.comp (extRingAct E R σ).toRingHom) x := by
      rw [← hφtilde, RingHom.comp_apply, extRingTrace_eq_sum E R x]
      change φtilde.toAddMonoidHom (∑ σ : E.Gal, extRingAct E R σ (tR * x)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      change φtilde (extRingAct E R σ (tR * x)) = _
      rw [map_mul, map_mul]; rfl
    ext 𝔪
    · change φ (extRingTrace E R (G_k'.1 𝔪)) =
        (∑ σ : E.Gal, φtilde (extRingAct E R σ tR) •
          QExpansion.map (φtilde.comp (extRingAct E R σ).toRingHom) G_k').1 𝔪
      rw [Prod.fst_sum, Finset.sum_apply, hcoeff]; rfl
    · change φ (extRingTrace E R (G_k'.2 𝔪)) =
        (∑ σ : E.Gal, φtilde (extRingAct E R σ tR) •
          QExpansion.map (φtilde.comp (extRingAct E R σ).toRingHom) G_k').2 𝔪
      rw [Prod.snd_sum, Finset.sum_apply, hcoeff]; rfl
  have hchar_eq (φ : R →+* ℂ) (φtilde : R' →+* ℂ)
      (hφtilde : φtilde.comp (algebraMap R R') = φ) (σ : E.Gal) :
      (Units.map (φtilde.comp (extRingAct E R σ).toRingHom).toMonoidHom).comp
        ((Units.map (algebraMap R R').toMonoidHom).comp ψ) =
        (Units.map φ.toMonoidHom).comp ψ := by
    refine MonoidHom.ext fun a ↦ Units.ext ?_
    change φtilde (extRingAct E R σ (algebraMap R R' (ψ a : R))) = φ (ψ a : R)
    rw [extRingAct_commutes E R σ (ψ a : R), ← RingHom.comp_apply φtilde (algebraMap R R'), hφtilde]
  refine ⟨hforms, fun φ f hf hq ↦ ?_⟩
  obtain ⟨φtilde, hφtilde⟩ := exists_complex_extension_of_finite_injective
    (algebraMap_extRing_injective E R) (instModuleFinite_extRing E R) φ
  have hex_σ (σ : E.Gal) : ∃ fσ : AdelicFn F,
      fσ ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ) ∧
      qExp P k fσ = QExpansion.map (φtilde.comp (extRingAct E R σ).toRingHom) G_k' ∧
      constTermMap P p k 𝔫 fσ = φ ∘ v := by
    let φσ : R' →+* ℂ := φtilde.comp (extRingAct E R σ).toRingHom
    have hinf : G_k' ∈ ⨅ φ : R' →+* ℂ,
        Submodule.comap (QExpansion.mapSemilinear φ)
          (qExpImage P k (ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp
            ((Units.map (algebraMap R R').toMonoidHom).comp ψ)))) := hGk'.2
    rw [Submodule.mem_iInf] at hinf
    obtain ⟨⟨fσ, _⟩, hfσ, hqfσ⟩ := Submodule.mem_comap.mp (hinf φσ)
    have hfσ_mem : fσ ∈ ModularFormsChar k 𝔫
        ((Units.map φσ.toMonoidHom).comp ((Units.map (algebraMap R R').toMonoidHom).comp ψ)) := hfσ
    have hfσ' : fσ ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ) := by
      rwa [← hchar_eq φ φtilde hφtilde σ]
    refine ⟨fσ, hfσ', hqfσ, ?_⟩
    rw [hconst' φσ fσ hfσ_mem hqfσ]
    ext g
    change φtilde (extRingAct E R σ (algebraMap R R' (v g))) = φ (v g)
    rw [extRingAct_commutes E R σ (v g), ← RingHom.comp_apply φtilde (algebraMap R R'), hφtilde]
  choose fσ hfσ hqfσ hcfσ using hex_σ
  let fsum : AdelicFn F := ∑ σ : E.Gal, (φtilde (extRingAct E R σ tR)) • fσ σ
  have hfsum_mem : fsum ∈ ModularForms k (K1 𝔫) :=
    Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ (hfσ σ).1
  have hqfsum : qExp P k fsum = QExpansion.map φ G_k := by
    let gsum : holomorphicSubmodule (F := F) :=
      ∑ σ : E.Gal, (φtilde (extRingAct E R σ tR)) •
        ⟨fσ σ, ModularForms_le_holomorphic k (K1 𝔫) (hfσ σ).1⟩
    have hgsum_val : (gsum : AdelicFn F) = fsum := by simp [gsum, fsum]
    rw [← hgsum_val]
    change qExpLinear P k gsum = QExpansion.map φ G_k
    rw [map_sum, hmap_sum φ φtilde hφtilde]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [_root_.map_smul]
    exact congrArg (_ • ·) (hqfσ σ)
  have hfeq : f = fsum := qExp_injOn P k 𝔫 hf.1 hfsum_mem (hq.trans hqfsum.symm)
  have hsum_t : ∑ σ : E.Gal, φtilde (extRingAct E R σ tR) = 1 := by
    have h1 : ∑ σ : E.Gal, extRingAct E R σ tR = 1 := by
      have h2 : ∑ σ : E.Gal, extRingAct E R σ tR =
          (1 : R) ⊗ₜ[ℤ_[p]] (∑ σ : E.Gal, E.act σ E.t) := by
        rw [TensorProduct.tmul_sum]; rfl
      rw [h2, E.ht_trace]; rfl
    rw [← map_sum, h1, map_one]
  rw [hfeq, constTermMap_sum_smul P k 𝔫 Finset.univ _ _ (fun σ _ ↦ (hfσ σ).1)]
  ext g
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcfσ]
  rw [← Finset.sum_mul, hsum_t, one_mul]

/-- Descend a uniform odd-weight constant-term lifting theorem from `extRing E R` to `R`. -/
theorem exists_constTermLift_descent_of_extRing
    (E : UnramifiedPadicExt p)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R]
    (ψ : NarrowRayClassGroup 𝔫 →* Rˣ)
    (hlift' : ∃ K₀ : ℕ, ∀ (k : ℕ), K₀ ≤ k → k % 2 = 1 →
      IsAdmissibleWeight p k 𝔫 R →
      let ψ' := (Units.map (algebraMap R (extRing E R)).toMonoidHom).comp ψ
      ∀ (v' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → extRing E R), v' ∈ C_pkChar p k 𝔫 (extRing E R) ψ' →
        ∃ G_k' ∈ formsOverChar P k 𝔫 (extRing E R) ψ',
          ∀ (φ' : extRing E R →+* ℂ) (f' : AdelicFn F),
            f' ∈ ModularFormsChar k 𝔫 ((Units.map φ'.toMonoidHom).comp ψ') →
            qExp P k f' = QExpansion.map φ' G_k' →
            constTermMap P p k 𝔫 f' = φ' ∘ v') :
    ∃ K₀ : ℕ, ∀ (k : ℕ), K₀ ≤ k → k % 2 = 1 →
      IsAdmissibleWeight p k 𝔫 R →
      ∀ (v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R), v ∈ C_pkChar p k 𝔫 R ψ →
        ∃ G_k ∈ formsOverChar P k 𝔫 R ψ,
          ∀ (φ : R →+* ℂ) (f : AdelicFn F),
            f ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ) →
            qExp P k f = QExpansion.map φ G_k →
            constTermMap P p k 𝔫 f = φ ∘ v := by
  obtain ⟨K₀, hK₀⟩ := hlift'
  refine ⟨K₀, fun k hk hkodd hadm v hv ↦ ?_⟩
  obtain ⟨G_k', hGk', hconst'⟩ := hK₀ k hk hkodd hadm
    (algebraMap R (extRing E R) ∘ v) (mem_C_pkChar_extRing E hv)
  obtain ⟨hmem, hmatch⟩ :=
    trace_descent_formsOverChar_and_constTerm E P k 𝔫 R ψ v G_k' hGk' hconst'
  exact ⟨QExpansion.mapLinear (extRingTrace E R) G_k', hmem, hmatch⟩

end ConstTermTraceDescent

end Lib.HilbertModularForms.Silliman.ConstTerm
