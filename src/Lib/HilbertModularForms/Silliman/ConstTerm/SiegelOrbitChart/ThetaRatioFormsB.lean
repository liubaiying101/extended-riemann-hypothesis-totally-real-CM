module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioModFrac
import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularity
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Ring

/-!
# Common-Denominator Modular Forms & Complex Point Map on `B_ℂ` (`ThetaRatioFormsB`)

Given finite `ℂ`-algebra generators `x_gen : Fin N_gen → B_ℂ` whose `q`-expansions lie in
`modFracSubfield P M M_core c_star`, clears all generators plus a positive-weight base form onto
a common denominator `(Δ₀_S, Δ₀_Fn)` and numerators `(N'_S, N'_Fn)` of weight `4 * w₁` (`0 < w₁`),
constructing `η₀ : ∀ τ, Δ₀_Fn τ ≠ 0 → (B_ℂ →ₐ[ℂ] ℂ)` and cleared-denominator `hqExp_cleared`.
-/

@[expose] public section

noncomputable section

open Complex Filter NumberField TauCeti TauCeti.HilbertModular
  Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section ThetaRatioB

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Cleared-denominator modular-form package on a finite-type integral domain `ℂ`-algebra `B_ℂ`. -/
structure ThetaRatioBData (P : PolarizationData F) (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (M_core : (Ideal (𝓞 F))⁰) (c_star : NarrowClassGroup F)
    (B_ℂ : Type) [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ]
    (qExpB : B_ℂ →+* FormalQSeries F M ℂ) where
  N_gen : ℕ
  x_gen : Fin N_gen → B_ℂ
  hx_adjoin : Algebra.adjoin ℂ (Set.range x_gen) = ⊤
  hx_surj : Function.Surjective (MvPolynomial.aeval x_gen : MvPolynomial (Fin N_gen) ℂ →ₐ[ℂ] B_ℂ)
  w₁ : ℕ
  hw₁ : 0 < w₁
  Δ₀_S : FormalQSeries F M ℂ
  Δ₀_Fn : HilbertHalfSpace F → ℂ
  N'_S : Fin N_gen → FormalQSeries F M ℂ
  N'_Fn : Fin N_gen → HilbertHalfSpace F → ℂ
  hΔ₀_Sne : Δ₀_S ≠ 0
  hΔ₀_ne : Δ₀_Fn ≠ 0
  hΔ₀_conv : IsConvergentQSeries Δ₀_S Δ₀_Fn
  hN'_conv : ∀ k, IsConvergentQSeries (N'_S k) (N'_Fn k)
  hΔ₀_mod : ClassicalModularForm (GammaPrincipal P M_core c_star) ((4 * w₁ : ℕ) : ℤ) Δ₀_Fn
  hN'_mod : ∀ k, ClassicalModularForm (GammaPrincipal P M_core c_star) ((4 * w₁ : ℕ) : ℤ) (N'_Fn k)
  hqExp_gen : ∀ k, qExpB (x_gen k) * Δ₀_S = N'_S k
  η₀ : ∀ τ : HilbertHalfSpace F, Δ₀_Fn τ ≠ 0 → (B_ℂ →ₐ[ℂ] ℂ)
  hη₀_gen : ∀ τ (hτ : Δ₀_Fn τ ≠ 0) k, η₀ τ hτ (x_gen k) = N'_Fn k τ / Δ₀_Fn τ
  hη₀_poly : ∀ b : B_ℂ, ∃ Q : MvPolynomial (Fin N_gen) ℂ, MvPolynomial.aeval x_gen Q = b ∧
    ∀ τ (hτ : Δ₀_Fn τ ≠ 0), η₀ τ hτ b = MvPolynomial.eval (fun k ↦ N'_Fn k τ / Δ₀_Fn τ) Q
  hqExp_cleared : ∀ b : B_ℂ,
    ∃ (N_b D_b : FormalQSeries F M ℂ) (fN_b fD_b : HilbertHalfSpace F → ℂ),
      D_b ≠ 0 ∧ IsConvergentQSeries N_b fN_b ∧ IsConvergentQSeries D_b fD_b ∧
      D_b * qExpB b = N_b ∧ ∀ τ (hτ : Δ₀_Fn τ ≠ 0), fN_b τ = fD_b τ * η₀ τ hτ b

omit [NumberField.IsTotallyReal F] in
lemma isHolomorphic_prod_ne_zero {ι : Type*} (s : Finset ι)
    (f : ι → HilbertHalfSpace F → ℂ) (hf : ∀ i ∈ s, IsHolomorphic (f i))
    (hne : ∀ i ∈ s, f i ≠ 0) :
    IsHolomorphic (fun τ ↦ ∏ i ∈ s, f i τ) ∧ (fun τ ↦ ∏ i ∈ s, f i τ) ≠ 0 := by
  induction s using Finset.induction with
  | empty => exact ⟨by simpa using isHolomorphic_const (F := F) 1, fun h0 ↦ by simpa using congrFun h0 default⟩
  | @insert a s ha ih =>
    obtain ⟨ih_hol, ih_ne⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hne i (Finset.mem_insert_of_mem hi))
    have hfun : (fun τ ↦ ∏ i ∈ insert a s, f i τ) = fun τ ↦ f a τ * ∏ i ∈ s, f i τ := by
      ext τ; rw [Finset.prod_insert ha]
    rw [hfun]
    refine ⟨(hf a (Finset.mem_insert_self a s)).mul ih_hol, fun h0 ↦ ?_⟩
    exact (mul_eq_zero_of_isHolomorphic (hf a (Finset.mem_insert_self a s)) ih_hol
      (congrFun h0)).elim (hne a (Finset.mem_insert_self a s)) ih_ne

lemma isConvergentQSeries_prod_finset {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {ι : Type*} (s : Finset ι) (S : ι → FormalQSeries F M ℂ) (f : ι → HilbertHalfSpace F → ℂ)
    (hc : ∀ i ∈ s, IsConvergentQSeries (S i) (f i)) :
    IsConvergentQSeries (∏ i ∈ s, S i) (fun τ ↦ ∏ i ∈ s, f i τ) := by
  induction s using Finset.induction with
  | empty =>
    simpa [map_one] using isConvergentQSeries_constHom (M := M) 1
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hfun : (fun τ ↦ ∏ i ∈ insert a s, f i τ) = fun τ ↦ f a τ * ∏ i ∈ s, f i τ := by
      ext τ; rw [Finset.prod_insert ha]
    rw [hfun]
    exact hasSum_formalQSeries_mul (hc a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))

lemma isConvergentQSeries_homogEval_constHom {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {ι : Type*}
    (d : ℕ) {S_D : FormalQSeries F M ℂ} {f_D : HilbertHalfSpace F → ℂ}
    {S_N : ι → FormalQSeries F M ℂ} {f_N : ι → HilbertHalfSpace F → ℂ}
    (hcD : IsConvergentQSeries S_D f_D) (hcN : ∀ i, IsConvergentQSeries (S_N i) (f_N i))
    (Q : MvPolynomial ι ℂ) :
    IsConvergentQSeries (homogEval (FormalQSeries.constHom : ℂ →+* FormalQSeries F M ℂ) d S_D S_N Q)
      (fun τ ↦ homogEval (RingHom.id ℂ) d (f_D τ) (fun i ↦ f_N i τ) Q) := by
  simp only [homogEval, RingHom.id_apply]
  have hs := isConvergentQSeries_sum Q.support
    (f := fun m ↦ FormalQSeries.constHom (Q.coeff m) * (∏ i ∈ m.support, S_N i ^ m i) *
      S_D ^ (d - m.sum fun _ e ↦ e))
    (Ffn := fun m τ ↦ Q.coeff m * (∏ i ∈ m.support, f_N i τ ^ m i) * f_D τ ^ (d - m.sum fun _ e ↦ e))
    fun m _ ↦ hasSum_formalQSeries_mul
      (hasSum_formalQSeries_mul (isConvergentQSeries_constHom (Q.coeff m))
        (isConvergentQSeries_prod_finset m.support _ _ fun i _ ↦ (hcN i).pow _))
      (hcD.pow _)
  exact fun τ ↦ ⟨(hs τ).1, by simpa only [Finset.sum_apply] using (hs τ).2⟩

lemma cleared_aeval_eq_homogEval {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {B_ℂ : Type} [CommRing B_ℂ] [Algebra ℂ B_ℂ] {N_gen : ℕ} {x_gen : Fin N_gen → B_ℂ}
    {qExpB : B_ℂ →+* FormalQSeries F M ℂ}
    (hqExpB_alg : ∀ c : ℂ, qExpB (algebraMap ℂ B_ℂ c) = FormalQSeries.constHom c)
    {Δ₀_S : FormalQSeries F M ℂ} {N'_S : Fin N_gen → FormalQSeries F M ℂ}
    (hqExp_gen : ∀ k, qExpB (x_gen k) * Δ₀_S = N'_S k) (Q : MvPolynomial (Fin N_gen) ℂ) :
    Δ₀_S ^ Q.totalDegree * qExpB (MvPolynomial.aeval x_gen Q) =
      homogEval (FormalQSeries.constHom : ℂ →+* FormalQSeries F M ℂ) Q.totalDegree Δ₀_S N'_S Q := by
  nth_rw 2 [MvPolynomial.as_sum Q]
  rw [map_sum, map_sum, Finset.mul_sum, homogEval]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : (m.sum fun _ e ↦ e) ≤ Q.totalDegree := MvPolynomial.le_totalDegree hm
  rw [MvPolynomial.aeval_monomial, map_mul, hqExpB_alg, Finsupp.prod, map_prod]
  have hprod : (∏ k ∈ m.support, qExpB (x_gen k ^ m k)) * ∏ k ∈ m.support, Δ₀_S ^ m k =
      ∏ k ∈ m.support, N'_S k ^ m k := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [map_pow, ← mul_pow, hqExp_gen k]
  have hpow : Δ₀_S ^ Q.totalDegree =
      (∏ k ∈ m.support, Δ₀_S ^ m k) * Δ₀_S ^ (Q.totalDegree - m.sum fun _ e ↦ e) := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]; congr 1; exact (Nat.add_sub_cancel' hle).symm
  calc Δ₀_S ^ Q.totalDegree * (FormalQSeries.constHom (Q.coeff m) * ∏ k ∈ m.support, qExpB (x_gen k ^ m k))
      = FormalQSeries.constHom (Q.coeff m) *
          ((∏ k ∈ m.support, qExpB (x_gen k ^ m k)) * ∏ k ∈ m.support, Δ₀_S ^ m k) *
          Δ₀_S ^ (Q.totalDegree - m.sum fun _ e ↦ e) := by rw [hpow]; ring
    _ = FormalQSeries.constHom (Q.coeff m) * (∏ k ∈ m.support, N'_S k ^ m k) *
          Δ₀_S ^ (Q.totalDegree - m.sum fun _ e ↦ e) := by rw [hprod]

/-- Unconditional constructor of `ThetaRatioBData` from `modFracSubfield` membership and a
positive-weight nonzero modular form `(E_S, E_Fn)` of weight `4 * w_extra`. -/
noncomputable def mkThetaRatioBData
    (P : PolarizationData F) (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (M_core : (Ideal (𝓞 F))⁰) (c_star : NarrowClassGroup F)
    (B_ℂ : Type) [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ] [Algebra.FiniteType ℂ B_ℂ]
    (qExpB : B_ℂ →+* FormalQSeries F M ℂ)
    (hqExpB_alg : ∀ c : ℂ, qExpB (algebraMap ℂ B_ℂ c) = FormalQSeries.constHom c)
    (hqExpB_mem :
      letI : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
      ∀ b : B_ℂ, algebraMap (FormalQSeries F M ℂ) _ (qExpB b) ∈ modFracSubfield P M M_core c_star)
    (w_extra : ℕ) (hw_extra : 0 < w_extra) (E_S : FormalQSeries F M ℂ) (E_Fn : HilbertHalfSpace F → ℂ)
    (hES_ne : E_S ≠ 0) (hEFn_ne : E_Fn ≠ 0) (hE_conv : IsConvergentQSeries E_S E_Fn)
    (hE_mod : ClassicalModularForm (GammaPrincipal P M_core c_star) ((4 * w_extra : ℕ) : ℤ) E_Fn) :
    ThetaRatioBData P M M_core c_star B_ℂ qExpB := by
  let _ : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
  have hS_gen := (inferInstance : Algebra.FiniteType ℂ B_ℂ).out
  let S_gen : Finset B_ℂ := hS_gen.choose
  have hS_adjoin : Algebra.adjoin ℂ (S_gen : Set B_ℂ) = ⊤ := hS_gen.choose_spec
  let N_gen := S_gen.card
  let e_S : S_gen ≃ Fin N_gen := S_gen.equivFin
  let x_gen : Fin N_gen → B_ℂ := fun k ↦ (e_S.symm k).1
  have hrange : Set.range x_gen = (S_gen : Set B_ℂ) := Set.ext fun b ↦
    ⟨by rintro ⟨k, rfl⟩; exact (e_S.symm k).2, fun hb ↦ ⟨e_S ⟨b, hb⟩, by simp [x_gen]⟩⟩
  have hx_adjoin : Algebra.adjoin ℂ (Set.range x_gen) = ⊤ := hrange ▸ hS_adjoin
  have hx_surj : Function.Surjective (MvPolynomial.aeval x_gen : MvPolynomial (Fin N_gen) ℂ →ₐ[ℂ] B_ℂ) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, hx_adjoin]
  choose w Nk Dk fNk fDk hDk_Sne hDk_ne hcNk hcDk hmNk hmDk hqk using fun k ↦ hqExpB_mem (x_gen k)
  have hmul_gen (k : Fin N_gen) : qExpB (x_gen k) * Dk k = Nk k := by
    have h1 := hqk k
    rw [eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hDk_Sne k)),
      ← map_mul] at h1
    exact IsFractionRing.injective _ _ h1
  let w₁ : ℕ := w_extra + ∑ k : Fin N_gen, w k
  have hw₁ : 0 < w₁ := Nat.add_pos_left hw_extra _
  let Δ₀_S : FormalQSeries F M ℂ := E_S * ∏ k : Fin N_gen, Dk k
  let Δ₀_Fn : HilbertHalfSpace F → ℂ := fun τ ↦ E_Fn τ * ∏ k : Fin N_gen, fDk k τ
  let N'_S : Fin N_gen → FormalQSeries F M ℂ :=
    fun k ↦ (Nk k * E_S) * ∏ l ∈ Finset.univ.erase k, Dk l
  let N'_Fn : Fin N_gen → HilbertHalfSpace F → ℂ :=
    fun k τ ↦ (fNk k τ * E_Fn τ) * ∏ l ∈ Finset.univ.erase k, fDk l τ
  have hΔ₀_Sne : Δ₀_S ≠ 0 := mul_ne_zero hES_ne (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hDk_Sne k)
  have hprod_hol_ne := isHolomorphic_prod_ne_zero Finset.univ fDk (fun k _ ↦ (hmDk k).1) fun k _ ↦ hDk_ne k
  have hΔ₀_ne : Δ₀_Fn ≠ 0 := fun h0 ↦
    (mul_eq_zero_of_isHolomorphic hE_mod.1 hprod_hol_ne.1 (congrFun h0)).elim hEFn_ne hprod_hol_ne.2
  have hΔ₀_conv : IsConvergentQSeries Δ₀_S Δ₀_Fn :=
    hasSum_formalQSeries_mul hE_conv (isConvergentQSeries_prod_finset Finset.univ Dk fDk fun k _ ↦ hcDk k)
  have hN'_conv (k : Fin N_gen) : IsConvergentQSeries (N'_S k) (N'_Fn k) :=
    hasSum_formalQSeries_mul (hasSum_formalQSeries_mul (hcNk k) hE_conv)
      (isConvergentQSeries_prod_finset (Finset.univ.erase k) Dk fDk fun l _ ↦ hcDk l)
  have hΔ₀_mod : ClassicalModularForm (GammaPrincipal P M_core c_star) ((4 * w₁ : ℕ) : ℤ) Δ₀_Fn := by
    have hprod_mod := cmf_finset_prod M_core c_star Finset.univ w fDk fun k _ ↦ hmDk k
    exact cmf_mul hE_mod hprod_mod
  have hN'_mod (k : Fin N_gen) :
      ClassicalModularForm (GammaPrincipal P M_core c_star) ((4 * w₁ : ℕ) : ℤ) (N'_Fn k) := by
    have herase_mod := cmf_finset_prod M_core c_star (Finset.univ.erase k) w fDk fun l _ ↦ hmDk l
    have hN_raw := cmf_mul (cmf_mul (hmNk k) hE_mod) herase_mod
    have hw_eq : w k + w_extra + ∑ l ∈ Finset.univ.erase k, w l = w₁ := by
      have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ k)
      dsimp only [w₁]; linarith
    rw [hw_eq] at hN_raw
    exact hN_raw
  have hqExp_gen (k : Fin N_gen) : qExpB (x_gen k) * Δ₀_S = N'_S k := by
    dsimp only [Δ₀_S, N'_S]
    rw [← Finset.mul_prod_erase Finset.univ Dk (Finset.mem_univ k)]
    calc qExpB (x_gen k) * (E_S * (Dk k * ∏ l ∈ Finset.univ.erase k, Dk l))
        = (qExpB (x_gen k) * Dk k * E_S) * ∏ l ∈ Finset.univ.erase k, Dk l := by ring
      _ = (Nk k * E_S) * ∏ l ∈ Finset.univ.erase k, Dk l := by rw [hmul_gen k]
  have hker_vanish (τ : HilbertHalfSpace F) (hτ : Δ₀_Fn τ ≠ 0) (Q : MvPolynomial (Fin N_gen) ℂ)
      (hQ : MvPolynomial.aeval x_gen Q = 0) :
      MvPolynomial.eval (fun k ↦ N'_Fn k τ / Δ₀_Fn τ) Q = 0 := by
    have h0 : homogEval (FormalQSeries.constHom : ℂ →+* FormalQSeries F M ℂ)
        Q.totalDegree Δ₀_S N'_S Q = 0 := by
      rw [← cleared_aeval_eq_homogEval hqExpB_alg hqExp_gen Q, hQ, map_zero, mul_zero]
    have hc := (isConvergentQSeries_homogEval_constHom Q.totalDegree hΔ₀_conv hN'_conv Q τ).2
    rw [h0] at hc
    have hsum0 : homogEval (RingHom.id ℂ) Q.totalDegree (Δ₀_Fn τ) (fun k ↦ N'_Fn k τ) Q = 0 := by
      have h0_sum : HasSum (fun ν : PosSupport M ↦ (0 : FormalQSeries F M ℂ).coeff ν * eF ν.1 τ) 0 := by
        have hfn : (fun ν : PosSupport M ↦ (0 : FormalQSeries F M ℂ).coeff ν * eF ν.1 τ) =
            fun _ ↦ (0 : ℂ) := funext fun ν ↦ by change (0 : ℂ) * _ = 0; exact zero_mul _
        rw [hfn]; exact hasSum_zero
      exact (h0_sum.unique hc).symm
    rw [homogEval_eq_pow_mul_eval₂ (RingHom.id ℂ) hτ (fun k ↦ N'_Fn k τ) (Q := Q) le_rfl] at hsum0
    change (MvPolynomial.eval₂ (RingHom.id ℂ) (fun k ↦ N'_Fn k τ / Δ₀_Fn τ) Q) = 0
    exact (mul_eq_zero.mp hsum0).resolve_left (pow_ne_zero _ hτ)
  let η₀ (τ : HilbertHalfSpace F) (hτ : Δ₀_Fn τ ≠ 0) : B_ℂ →ₐ[ℂ] ℂ :=
    let ev : MvPolynomial (Fin N_gen) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval fun k ↦ N'_Fn k τ / Δ₀_Fn τ
    have hwell (Q : MvPolynomial (Fin N_gen) ℂ) (b : B_ℂ) (hQb : MvPolynomial.aeval x_gen Q = b) :
        ev Q = ev (hx_surj b).choose := sub_eq_zero.mp <| by
      rw [← map_sub]; exact hker_vanish τ hτ _ (by rw [map_sub, hQb, (hx_surj b).choose_spec, sub_self])
    { toFun := fun b ↦ ev (hx_surj b).choose
      map_one' := by rw [← hwell 1 1 (map_one _), map_one]
      map_mul' := fun b₁ b₂ ↦ by
        rw [← hwell ((hx_surj b₁).choose * (hx_surj b₂).choose) (b₁ * b₂)
          (by rw [map_mul, (hx_surj b₁).choose_spec, (hx_surj b₂).choose_spec]), map_mul]
      map_zero' := by rw [← hwell 0 0 (map_zero _), map_zero]
      map_add' := fun b₁ b₂ ↦ by
        rw [← hwell ((hx_surj b₁).choose + (hx_surj b₂).choose) (b₁ + b₂)
          (by rw [map_add, (hx_surj b₁).choose_spec, (hx_surj b₂).choose_spec]), map_add]
      commutes' := fun c ↦ by rw [← hwell (MvPolynomial.C c) (algebraMap ℂ B_ℂ c) (by simp)]; simp [ev] }
  have hη₀_poly (b : B_ℂ) : ∃ Q : MvPolynomial (Fin N_gen) ℂ, MvPolynomial.aeval x_gen Q = b ∧
      ∀ τ (hτ : Δ₀_Fn τ ≠ 0), η₀ τ hτ b = MvPolynomial.eval (fun k ↦ N'_Fn k τ / Δ₀_Fn τ) Q :=
    ⟨(hx_surj b).choose, (hx_surj b).choose_spec, fun _ _ ↦ rfl⟩
  have hη₀_gen (τ : HilbertHalfSpace F) (hτ : Δ₀_Fn τ ≠ 0) (k : Fin N_gen) :
      η₀ τ hτ (x_gen k) = N'_Fn k τ / Δ₀_Fn τ := by
    obtain ⟨Q, hQ, hQ_ev⟩ := hη₀_poly (x_gen k)
    have h0 := hker_vanish τ hτ (MvPolynomial.X k - Q) (by rw [map_sub, MvPolynomial.aeval_X, hQ, sub_self])
    rw [map_sub, MvPolynomial.eval_X, sub_eq_zero] at h0
    exact (hQ_ev τ hτ).trans h0.symm
  refine ⟨N_gen, x_gen, hx_adjoin, hx_surj, w₁, hw₁, Δ₀_S, Δ₀_Fn, N'_S, N'_Fn,
    hΔ₀_Sne, hΔ₀_ne, hΔ₀_conv, hN'_conv, hΔ₀_mod, hN'_mod, hqExp_gen, η₀, hη₀_gen, hη₀_poly, fun b ↦ ?_⟩
  obtain ⟨Q, hQ, hQ_ev⟩ := hη₀_poly b
  refine ⟨homogEval (FormalQSeries.constHom : ℂ →+* FormalQSeries F M ℂ) Q.totalDegree Δ₀_S N'_S Q,
    Δ₀_S ^ Q.totalDegree,
    fun τ ↦ homogEval (RingHom.id ℂ) Q.totalDegree (Δ₀_Fn τ) (fun k ↦ N'_Fn k τ) Q,
    fun τ ↦ Δ₀_Fn τ ^ Q.totalDegree, pow_ne_zero _ hΔ₀_Sne,
    isConvergentQSeries_homogEval_constHom Q.totalDegree hΔ₀_conv hN'_conv Q,
    isConvergentQSeries_pow hΔ₀_conv _,
    by rw [← hQ]; exact cleared_aeval_eq_homogEval hqExpB_alg hqExp_gen Q,
    fun τ hτ ↦ by
      dsimp only
      rw [hQ_ev τ hτ]
      exact homogEval_eq_pow_mul_eval₂ (RingHom.id ℂ) hτ (fun k ↦ N'_Fn k τ) (Q := Q) le_rfl⟩

end ThetaRatioB

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
