module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
import Lib.BrumerStark.GroupRingForms.DyadicRingProps
import Lib.BrumerStark.GroupRingForms.OddRingProps
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Lib.HilbertModularForms.FiniteDim.FiniteDimensional
import Lib.HilbertModularForms.FiniteDim.IntegralLatticeFG
import Lib.HilbertModularForms.Hecke.Commutative
import Lib.HilbertModularForms.Hecke.QExpCompat
import Lib.HilbertModularForms.Newforms.Decomposition
import Lib.HilbertModularForms.Newforms.StrongMultiplicityOne
import Lib.HilbertModularForms.Newforms.UOperator
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Reducedness of ordinary Hecke algebras

Proves the unified `ℤ_[ℓ]`-algebra ordinary Hecke reducedness theorem
`ordinaryHeckeReduced_of_padicInt` (handling both `v ∤ 𝔫` via normality/direct-sum scalar action
and `v ∣ 𝔫`, `v ∈ Sord` via `heckeU_charpoly_on_oldSpan` + `ℓ`-adic unit separability), and
specializes it to odd primes (`ordinaryHeckeReducedOdd`) and dyadic primes
(`ordinaryHeckeReducedDyadic`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField MonoidAlgebra AlgebraMonoidAlgebra

namespace Lib.HilbertModularForms

/-- No `ℓ`-adic unit eigenvalue `λ` (meaning `λ⁻¹` is integral over `φ₀(ℤ_[ℓ])`) can be a double
root of the Hecke polynomial `X^2 - c X + ζ · (N 𝔭)^{(k-1).toNat}` for `2 ≤ k` and `ℓ ∈ 𝔭`. -/
theorem not_double_root_of_inv_integral_padicInt {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type} [Field F] [NumberField F] {k : ℤ} (hk : 2 ≤ k)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hℓ : (ℓ : 𝓞 F) ∈ 𝔭.asIdeal)
    (φ₀ : ℤ_[ℓ] →+* ℂ) (hφ₀ : Function.Injective φ₀) {ζ u : ℂ}
    (hζ : ∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) (hu0 : u ≠ 0)
    (hsq : u ^ 2 = ζ * (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (k - 1).toNat)
    (hint : @IsIntegral ℤ_[ℓ] ℂ _ _ φ₀.toAlgebra u⁻¹) : False := by
  let : Algebra ℤ_[ℓ] ℂ := φ₀.toAlgebra; obtain ⟨m, hm_pos, hm_eq⟩ := hζ
  have hζ_int : IsIntegral ℤ_[ℓ] ζ := ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm_pos.ne', by simp [hm_eq]⟩
  let a : ℕ := (Ideal.absNorm 𝔭.asIdeal) ^ (k - 1).toNat
  have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr 𝔭.ne_bot)) _).ne'
  have hmul_one : (a : ℂ) * (ζ * (u⁻¹) ^ 2) = 1 := by rw [inv_pow, ← mul_assoc, mul_comm (a : ℂ) ζ, show ζ * (a : ℂ) = u ^ 2 by simpa [a] using hsq.symm, mul_inv_cancel₀ (pow_ne_zero 2 hu0)]
  obtain ⟨p, hp_monic, hp_eval⟩ := eq_inv_of_mul_eq_one_right hmul_one ▸ hζ_int.mul (hint.pow 2); let d := p.natDegree
  have hd_eq : (1 : ℂ) + ∑ i ∈ Finset.range d, φ₀ (p.coeff i) * (a : ℂ) ^ (d - i) = 0 := by
    have h1 : p.eval₂ (algebraMap ℤ_[ℓ] ℂ) (a : ℂ)⁻¹ * (a : ℂ) ^ d = 0 := by rw [hp_eval, zero_mul]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp_monic.coeff_natDegree, map_one, one_mul, add_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero d haC), Finset.sum_mul, add_comm] at h1
    rw [← h1]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_; have hid : i ≤ d := (Finset.mem_range.mp hi).le; symm
    change φ₀ (p.coeff i) * (a : ℂ)⁻¹ ^ i * (a : ℂ) ^ d = φ₀ (p.coeff i) * (a : ℂ) ^ (d - i)
    rw [mul_assoc, inv_pow, show (a : ℂ) ^ d = (a : ℂ) ^ i * (a : ℂ) ^ (d - i) by rw [← pow_add, Nat.add_sub_cancel' hid], ← mul_assoc _ ((a : ℂ) ^ i), inv_mul_cancel₀ (pow_ne_zero i haC), one_mul]
  have hpadic : (1 : ℤ_[ℓ]) + ∑ i ∈ Finset.range d, p.coeff i * (a : ℤ_[ℓ]) ^ (d - i) = 0 := hφ₀ <| by simpa [map_add, map_one, map_sum, map_mul, map_pow, map_natCast] using hd_eq
  have hℓ_dvd_norm : ℓ ∣ Ideal.absNorm 𝔭.asIdeal := by
    let Q := 𝓞 F ⧸ 𝔭.asIdeal; have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr 𝔭.isPrime.ne_top; have : Finite Q := Ideal.finiteQuotientOfFreeOfNeBot 𝔭.asIdeal 𝔭.ne_bot; let : Fintype Q := Fintype.ofFinite Q
    have hord_eq : addOrderOf (1 : Q) = ℓ := ((Nat.dvd_prime Fact.out).mp (addOrderOf_dvd_of_nsmul_eq_zero (by simpa [nsmul_eq_mul] using Ideal.Quotient.eq_zero_iff_mem.mpr hℓ))).resolve_left fun h ↦ one_ne_zero (α := Q) (by simpa [h] using addOrderOf_nsmul_eq_zero (1 : Q))
    simpa [hord_eq, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] using addOrderOf_dvd_card (x := (1 : Q))
  have ha0 : (PadicInt.toZMod (a : ℤ_[ℓ]) : ZMod ℓ) = 0 := by rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact hℓ_dvd_norm.trans (dvd_pow_self _ (by omega : (k - 1).toNat ≠ 0))
  have hsum0 : ∑ i ∈ Finset.range d, PadicInt.toZMod (p.coeff i) * (PadicInt.toZMod (a : ℤ_[ℓ])) ^ (d - i) = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [ha0, zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi))]
  have hzmod := congrArg PadicInt.toZMod hpadic; simp only [map_add, map_one, map_sum, map_mul, map_pow, map_zero, hsum0, add_zero] at hzmod; exact one_ne_zero hzmod

section Helpers
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] [NumberField.IsTotallyReal F] in
private theorem primeIdeal0_eq (w : HeightOneSpectrum (𝓞 F)) : primeIdeal0 w = ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩ := Subtype.ext (primeIdeal0_val w)

omit [NumberField.IsTotallyReal F] in
private theorem ideal_mul_dvd_mul_iff_left {a b c : (Ideal (𝓞 F))⁰} : (a * b).1 ∣ (a * c).1 ↔ b.1 ∣ c.1 :=
  ⟨fun ⟨d, hd⟩ ↦ ⟨d, mul_left_cancel₀ (nonZeroDivisors.ne_zero a.2) <| by rw [← mul_assoc, ← Submonoid.coe_mul, hd, Submonoid.coe_mul, mul_assoc]⟩, fun ⟨d, hd⟩ ↦ ⟨d, by rw [Submonoid.coe_mul, Submonoid.coe_mul, hd, mul_assoc]⟩⟩

private theorem levelRaise_mul_eq (P : PolarizationData F) {k : ℤ} {𝔪 a b : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔪)) : levelRaise k (a * b) f = levelRaise k a (levelRaise k b f) := by
  have hmem : levelRaise k a (levelRaise k b f) ∈ ModularForms k (K1 (𝔪 * (a * b))) := by rw [show 𝔪 * (a * b) = (𝔪 * b) * a by ac_rfl]; exact levelRaise_mem (levelRaise_mem hf)
  exact qExp_injOn P k (𝔪 * (a * b)) (levelRaise_mem hf) hmem (by rw [qExp_levelRaise P hf, qExp_levelRaise P (levelRaise_mem hf), qExp_levelRaise P hf, levelRaiseQ_comp])

private theorem heckeT_mem_oldSpanOfNewform (P : PolarizationData F) {k : ℤ} (hk : 2 ≤ k) {𝔫 𝔪 : (Ideal (𝓞 F))⁰} (hdiv : 𝔪.1 ∣ 𝔫.1) {χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} (hχ : χ₀.comp (narrowClassMap hdiv) = χ) {f : AdelicFn F} (hf : IsNormalizedNewform P k 𝔪 χ₀ f) (w : HeightOneSpectrum (𝓞 F)) :
    (∀ g ∈ oldSpanOfNewform k 𝔫 𝔪 f, heckeT k 𝔫 (primeIdeal0 w) g ∈ oldSpanOfNewform k 𝔫 𝔪 f) ∧ (¬ w.asIdeal ∣ 𝔫.1 → ∀ g ∈ oldSpanOfNewform k 𝔫 𝔪 f, heckeT k 𝔫 (primeIdeal0 w) g = (qExp P k f).coeff (primeIdeal0 w) • g) := by
  have hmem (𝔡 : (Ideal (𝓞 F))⁰) (h𝔡 : (𝔪 * 𝔡).1 ∣ 𝔫.1) : levelRaise k 𝔡 f ∈ oldSpanOfNewform k 𝔫 𝔪 f := Submodule.subset_span ⟨𝔡, h𝔡, rfl⟩
  have hnd : ¬ w.asIdeal ∣ 𝔫.1 → ∀ g ∈ oldSpanOfNewform k 𝔫 𝔪 f, heckeT k 𝔫 (primeIdeal0 w) g = (qExp P k f).coeff (primeIdeal0 w) • g := fun hndvd g hg ↦ by
    induction hg using Submodule.span_induction with | mem _ hy => rcases hy with ⟨𝔡, h𝔡, rfl⟩; rw [heckeT_levelRaise_eq (by omega) hdiv h𝔡 hχ hndvd hf.1 (oldSpanOfNewform_le_CuspFormsChar hdiv hχ hf.1 (hmem 𝔡 h𝔡)), hf.2.2.1 w, map_smul] | zero => simp | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, smul_add] | smul _ _ _ h1 => rw [map_smul, h1, smul_comm]
  refine ⟨fun g hg ↦ ?_, hnd⟩; by_cases hwd : w.asIdeal ∣ 𝔫.1
  · induction hg using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with ⟨𝔡, h𝔡, rfl⟩; by_cases hwd_d : w.asIdeal ∣ 𝔡.1
      · let 𝔡' := idealDiv 𝔡 (primeIdeal0 w); have h𝔡_eq : 𝔡 = primeIdeal0 w * 𝔡' := idealDiv_spec hwd_d
        have h𝔡' : (𝔪 * 𝔡').1 ∣ 𝔫.1 := (show (𝔪 * 𝔡').1 ∣ (𝔪 * 𝔡).1 by rw [h𝔡_eq]; exact ⟨w.asIdeal, by simp only [Submonoid.coe_mul, primeIdeal0_val]; ring⟩).trans h𝔡
        have hdiv_w : (𝔪 * 𝔡').1 ∣ (idealDiv 𝔫 (primeIdeal0 w)).1 := by rw [← ideal_mul_dvd_mul_iff_left (a := primeIdeal0 w), ← idealDiv_spec (𝔮 := primeIdeal0 w) hwd, show primeIdeal0 w * (𝔪 * 𝔡') = 𝔪 * 𝔡 by rw [h𝔡_eq]; ac_rfl]; exact h𝔡
        have hlr : levelRaise k 𝔡' f ∈ CuspForms k (K1 (idealDiv 𝔫 (primeIdeal0 w))) := have h1 := levelRaise_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔪 χ₀ hf.1) (𝔮 := 𝔡'); ⟨ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd hdiv_w)) h1.1, h1.2⟩
        rw [h𝔡_eq, levelRaise_mul_eq P (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hf.1).1]; change heckeU k 𝔫 (primeIdeal0 w) (levelRaise k (primeIdeal0 w) (levelRaise k 𝔡' f)) ∈ _; rw [heckeU_levelRaise_self (by omega) hwd hlr]; exact hmem 𝔡' h𝔡'
      · by_cases hwd_m : w.asIdeal ∣ 𝔪.1
        · change heckeU k 𝔫 (primeIdeal0 w) (levelRaise k 𝔡 f) ∈ _; rw [heckeU_levelRaise_coprime_of_dvd (by omega) hwd hwd_m hwd_d h𝔡 hf.1, hf.2.2.1 w, map_smul]; exact Submodule.smul_mem _ _ (hmem 𝔡 h𝔡)
        · have hcop : IsCoprime w.asIdeal (𝔪 * 𝔡).1 := by rw [Ideal.isCoprime_iff_sup_eq]; by_contra htop; have hdvd_md : w.asIdeal ∣ (𝔪 * 𝔡).1 := Ideal.dvd_iff_le.mpr (le_sup_right.trans ((w.isPrime.isMaximal w.ne_bot).eq_of_le htop le_sup_left).ge); rw [Submonoid.coe_mul, Ideal.dvd_iff_le, w.isPrime.mul_le, ← Ideal.dvd_iff_le, ← Ideal.dvd_iff_le] at hdvd_md; exact hdvd_md.elim hwd_m hwd_d
          have h𝔡w : (𝔪 * (𝔡 * primeIdeal0 w)).1 ∣ 𝔫.1 := by rw [← mul_assoc, Submonoid.coe_mul, mul_comm (𝔪 * 𝔡).1]; exact hcop.mul_dvd hwd h𝔡
          change heckeU k 𝔫 (primeIdeal0 w) (levelRaise k 𝔡 f) ∈ _; rw [heckeU_levelRaise_coprime_of_not_dvd (by omega) hwd hwd_m hwd_d h𝔡 hf.1, hf.2.2.1 w, map_smul]; exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hmem 𝔡 h𝔡)) (Submodule.smul_mem _ _ (hmem (𝔡 * primeIdeal0 w) h𝔡w))
    | zero => simp | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2 | smul c _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ c h1
  · rw [hnd hwd g hg]; exact Submodule.smul_mem _ _ hg

private theorem strongMultiplicityOne_of_comp_eq (P : PolarizationData F) {k : ℤ} (hk : 2 ≤ k) {𝔫 𝔪₁ 𝔪₂ : (Ideal (𝓞 F))⁰} {hdiv₁ : 𝔪₁.1 ∣ 𝔫.1} {hdiv₂ : 𝔪₂.1 ∣ 𝔫.1} {χ₁ : NarrowRayClassGroup 𝔪₁ →* ℂˣ} {χ₂ : NarrowRayClassGroup 𝔪₂ →* ℂˣ} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} (hχ₁ : χ₁.comp (narrowClassMap hdiv₁) = χ) (hχ₂ : χ₂.comp (narrowClassMap hdiv₂) = χ) {f₁ f₂ : AdelicFn F} (hf₁ : IsNormalizedNewform P k 𝔪₁ χ₁ f₁) (hf₂ : IsNormalizedNewform P k 𝔪₂ χ₂ f₂) (S : Finset (HeightOneSpectrum (𝓞 F))) (hagree : ∀ v ∉ S, (qExp P k f₁).coeff (primeIdeal0 v) = (qExp P k f₂).coeff (primeIdeal0 v)) : f₁ = f₂ := by
  have hχeq : χ₁.comp (narrowClassMap (𝔫 := 𝔪₁ * 𝔪₂) (dvd_mul_right 𝔪₁.1 𝔪₂.1)) = χ₂.comp (narrowClassMap (𝔫 := 𝔪₁ * 𝔪₂) (dvd_mul_left 𝔪₂.1 𝔪₁.1)) := by
    refine MonoidHom.ext fun x ↦ ?_; have hd1 : narrowRayModulus (𝔪₁ * 𝔪₂) ∣ narrowRayModulus (𝔪₁ * 𝔪₂ * 𝔫) := Modulus.dvd_iff.mpr ⟨dvd_mul_right _ _, Finset.Subset.refl _⟩; have hd2 : narrowRayModulus 𝔫 ∣ narrowRayModulus (𝔪₁ * 𝔪₂ * 𝔫) := Modulus.dvd_iff.mpr ⟨dvd_mul_left _ _, Finset.Subset.refl _⟩
    obtain ⟨y, rfl⟩ := classMap_surjective hd1 x; have h1 := congrArg (· (classMap hd2 y)) hχ₁; have h2 := congrArg (· (classMap hd2 y)) hχ₂
    simp only [MonoidHom.comp_apply, narrowClassMap, classMap_classMap] at h1 h2 ⊢; exact h1.trans h2.symm
  exact (strongMultiplicityOne_of_char_eq P hk hf₁ hf₂ hχeq S hagree).2

private theorem nilpotent_eq_zero_of_adjoin_quad {W : Type*} [AddCommGroup W] [Module ℂ W] (S : Set (Module.End ℂ W)) (hcomm : ∀ A ∈ S, ∀ B ∈ S, Commute A B) (hquad : ∀ A ∈ S, ∃ r₁ r₂ : ℂ, r₁ ≠ r₂ ∧ (A - r₁ • 1) * (A - r₂ • 1) = 0) {t : Module.End ℂ W} (ht : t ∈ Algebra.adjoin ℂ S) {N : ℕ} (hN : t ^ N = 0) : t = 0 := by
  have hL_ex : ∀ x ∈ Algebra.adjoin ℂ S, ∃ L : List (Module.End ℂ W), (∀ a ∈ L, a ∈ S) ∧ x ∈ Algebra.adjoin ℂ {a | a ∈ L} := fun x hx ↦ by
    induction hx using Algebra.adjoin_induction with
    | mem z hz => exact ⟨[z], fun _ ha ↦ (List.mem_singleton.mp ha) ▸ hz, Algebra.subset_adjoin (by simp)⟩ | algebraMap r => exact ⟨[], fun _ h ↦ by simp at h, Subalgebra.algebraMap_mem _ r⟩
    | add _ _ _ _ hx hy => obtain ⟨Lx, h1, h2⟩ := hx; obtain ⟨Ly, h3, h4⟩ := hy; exact ⟨Lx ++ Ly, fun a ha ↦ (List.mem_append.mp ha).elim (h1 a) (h3 a), Subalgebra.add_mem _ (Algebra.adjoin_mono (fun _ h ↦ List.mem_append_left Ly h) h2) (Algebra.adjoin_mono (fun _ h ↦ List.mem_append_right Lx h) h4)⟩
    | mul _ _ _ _ hx hy => obtain ⟨Lx, h1, h2⟩ := hx; obtain ⟨Ly, h3, h4⟩ := hy; exact ⟨Lx ++ Ly, fun a ha ↦ (List.mem_append.mp ha).elim (h1 a) (h3 a), Subalgebra.mul_mem _ (Algebra.adjoin_mono (fun _ h ↦ List.mem_append_left Ly h) h2) (Algebra.adjoin_mono (fun _ h ↦ List.mem_append_right Lx h) h4)⟩
  obtain ⟨L, hLS, htL⟩ := hL_ex t ht
  have hspan : ∀ K : List (Module.End ℂ W), (∀ A ∈ K, A ∈ S) → Submodule.span ℂ {y : W | ∀ A ∈ K, ∃ μ : ℂ, A y = μ • y} = ⊤ := fun K hKS ↦ by
    induction K with
    | nil => rw [eq_top_iff]; exact fun y _ ↦ Submodule.subset_span (fun _ h ↦ by simp at h)
    | cons A K' ih =>
      rw [eq_top_iff, ← ih (fun B hB ↦ hKS B (List.mem_cons_of_mem A hB)), Submodule.span_le]; intro y hy; obtain ⟨r₁, r₂, hne, hA⟩ := hquad A (hKS A List.mem_cons_self)
      let y₁ := (r₁ - r₂)⁻¹ • (A y - r₂ • y); let y₂ := (r₂ - r₁)⁻¹ • (A y - r₁ • y)
      have hsub : y₁ + y₂ = y := by dsimp only [y₁, y₂]; rw [show (r₂ - r₁)⁻¹ = -(r₁ - r₂)⁻¹ by rw [← inv_neg, neg_sub], neg_smul, ← smul_neg, ← smul_add, show A y - r₂ • y + -(A y - r₁ • y) = (r₁ - r₂) • y by module, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]
      have hAy₁ : A y₁ = r₁ • y₁ := by have h0 := LinearMap.congr_fun hA y; simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, LinearMap.zero_apply] at h0; rw [map_smul, sub_eq_zero.mp h0, smul_comm]
      have hAy₂ : A y₂ = r₂ • y₂ := by
        have hA' : (A - r₂ • 1) * (A - r₁ • 1) = 0 := by ext x; rw [← LinearMap.congr_fun hA x]; simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul, smul_sub]; rw [smul_comm r₁ r₂]; abel
        have h0 := LinearMap.congr_fun hA' y; simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, LinearMap.zero_apply] at h0; rw [map_smul, sub_eq_zero.mp h0, smul_comm]
      have hBy (c r : ℂ) : ∀ B ∈ K', ∃ μ : ℂ, B (c • (A y - r • y)) = μ • (c • (A y - r • y)) := fun B hB ↦ by
        obtain ⟨μ, hμ⟩ := hy B hB; refine ⟨μ, ?_⟩; have hcB := LinearMap.congr_fun (hcomm A (hKS A List.mem_cons_self) B (hKS B (List.mem_cons_of_mem A hB))).eq y
        simp only [mul_apply_eq_comp] at hcB; rw [map_smul, map_sub, map_smul, ← hcB, hμ, map_smul]; module
      rw [← hsub]; exact Submodule.add_mem _ (Submodule.subset_span fun B hB ↦ by rcases List.mem_cons.mp hB with rfl | hB'; exact ⟨r₁, hAy₁⟩; exact hBy _ _ B hB') (Submodule.subset_span fun B hB ↦ by rcases List.mem_cons.mp hB with rfl | hB'; exact ⟨r₂, hAy₂⟩; exact hBy _ _ B hB')
  have heig_t : ∀ y : W, (∀ A ∈ L, ∃ μ : ℂ, A y = μ • y) → ∀ x ∈ Algebra.adjoin ℂ {a | a ∈ L}, ∃ lam : ℂ, x y = lam • y := fun y hy x hx ↦ by
    induction hx using Algebra.adjoin_induction with | mem A hA => exact hy A hA | algebraMap c => exact ⟨c, rfl⟩ | add _ _ _ _ ih₁ ih₂ => obtain ⟨a, ha⟩ := ih₁; obtain ⟨b, hb⟩ := ih₂; exact ⟨a + b, by simp [ha, hb, add_smul]⟩ | mul _ _ _ _ ih₁ ih₂ => obtain ⟨a, ha⟩ := ih₁; obtain ⟨b, hb⟩ := ih₂; exact ⟨a * b, by simp [mul_apply_eq_comp, hb, ha, smul_smul, mul_comm]⟩
  ext w; change t w = 0; have hw : w ∈ Submodule.span ℂ {y : W | ∀ A ∈ L, ∃ μ : ℂ, A y = μ • y} := (hspan L hLS) ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨lam, hlam⟩ := heig_t y hy t htL; have hpow (m : ℕ) : (t ^ m) y = lam ^ m • y := by induction m with | zero => simp | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hlam, smul_smul, ← pow_succ]
    rcases smul_eq_zero.mp (by rw [← hpow N, hN, LinearMap.zero_apply] : lam ^ N • y = 0) with h0 | hy0
    · rw [hlam, eq_zero_of_pow_eq_zero h0, zero_smul]
    · rw [hy0, map_zero]
  | zero => simp | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero] | smul _ _ _ h1 => rw [map_smul, h1, smul_zero]

omit [NumberField.IsTotallyReal F] in
private theorem dvd_wkLevel_cases {w : HeightOneSpectrum (𝓞 F)} {𝔠 : (Ideal (𝓞 F))⁰} {T Pdep : Finset (HeightOneSpectrum (𝓞 F))} {v : WkVariant} (hdiv : w.asIdeal ∣ (wkLevel 𝔠 T Pdep v).1) : w.asIdeal ∣ 𝔠.1 ∨ w ∈ T ∨ w ∈ Pdep := by
  have h2 (A B : (Ideal (𝓞 F))⁰) (h : w.asIdeal ∣ (A * B).1) : w.asIdeal ∣ A.1 ∨ w.asIdeal ∣ B.1 := by simp only [Submonoid.coe_mul, Ideal.dvd_iff_le, w.isPrime.mul_le] at h ⊢; exact h
  have h3 (A B C : (Ideal (𝓞 F))⁰) (h : w.asIdeal ∣ (A * B * C).1) : w.asIdeal ∣ A.1 ∨ w.asIdeal ∣ B.1 ∨ w.asIdeal ∣ C.1 := (h2 (A * B) C h).elim (fun h1 ↦ (h2 A B h1).elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr)
  have hcases : w.asIdeal ∣ 𝔠.1 ∨ w.asIdeal ∣ (prodIdeal T).1 ∨ w.asIdeal ∣ (prodIdeal Pdep).1 := by
    cases v <;> simp only [wkLevel] at hdiv
    · exact (h2 _ _ hdiv).elim Or.inl (Or.inr ∘ Or.inl)
    · exact h3 _ _ _ hdiv
    · exact h3 _ _ _ hdiv
    · exact (h2 _ _ hdiv).elim Or.inl (Or.inr ∘ Or.inl)
  rcases hcases with h | h | h; exact Or.inl h; exact Or.inr (Or.inl (prime_dvd_prodIdeal_iff.mp h)); exact Or.inr (Or.inr (prime_dvd_prodIdeal_iff.mp h))

omit [NumberField.IsTotallyReal F] in
private theorem padicInt_hom_injective {ℓ : ℕ} [Fact ℓ.Prime] (φ₀ : ℤ_[ℓ] →+* ℂ) : Function.Injective φ₀ :=
  (injective_iff_map_eq_zero φ₀).mpr fun x hx ↦ by
    by_contra hx0; obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible ℤ_[ℓ]; obtain ⟨e₁, u₁, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ
    have hϖ0 : φ₀ ϖ = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (by rwa [map_mul, map_pow] at hx)).resolve_left (φ₀.isUnit_map u₁.isUnit).ne_zero)
    obtain ⟨e₂, u₂, hℓe⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero : (ℓ : ℤ_[ℓ]) ≠ 0) hϖ
    have he₂ : e₂ ≠ 0 := by rintro rfl; have huZ := (show IsUnit (ℓ : ℤ_[ℓ]) by rw [hℓe, pow_zero, mul_one]; exact u₂.isUnit).map PadicInt.toZMod; rw [map_natCast, ZMod.natCast_self] at huZ; exact one_ne_zero (isUnit_zero_iff.mp huZ).symm
    exact (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero) (by have := congrArg φ₀ hℓe; rwa [map_natCast, map_mul, map_pow, hϖ0, zero_pow he₂, mul_zero] at this)

omit [NumberField.IsTotallyReal F] in
private theorem isIntegral_inv_of_eigen_bij {ℓ : ℕ} [Fact ℓ.Prime] {R : Type} [CommRing R] [Algebra ℤ_[ℓ] R]
    (M : Submodule R (QExpansion F R)) [Module.Finite ℤ_[ℓ] M] (Uw : Module.End R M) (hUw_bij : Function.Bijective Uw) (φ : R →+* ℂ)
    (Uℂ : Module.End ℂ (QExpansion F ℂ)) (hU_map : ∀ d : M, QExpansion.map φ (Uw d).1 = Uℂ (QExpansion.map φ d.1))
    {z : QExpansion F ℂ} (hzM : z ∈ Submodule.span ℂ ((QExpansion.map φ) '' (M : Set (QExpansion F R)))) (hz0 : z ≠ 0) {u : ℂ} (hu0 : u ≠ 0) (heig : Uℂ z = u • z) :
    @IsIntegral ℤ_[ℓ] ℂ _ _ (φ.comp (algebraMap ℤ_[ℓ] R)).toAlgebra u⁻¹ := by
  let φ₀ := φ.comp (algebraMap ℤ_[ℓ] R); let UwZ := Uw.restrictScalars ℤ_[ℓ]; let VwZ : Module.End ℤ_[ℓ] M := (LinearEquiv.ofBijective UwZ hUw_bij).symm.toLinearMap
  have hUV : UwZ * VwZ = 1 := LinearMap.ext fun d ↦ (LinearEquiv.ofBijective UwZ hUw_bij).apply_symm_apply d
  let B := Algebra.adjoin ℤ_[ℓ] ({VwZ} : Set (Module.End ℤ_[ℓ] M))
  have hB_comm (a b : B) : a * b = b * a := Subtype.ext <| by
    obtain ⟨a, ha⟩ := a; obtain ⟨b, hb⟩ := b; change a * b = b * a
    induction ha using Algebra.adjoin_induction with
    | mem _ hx => rcases Set.mem_singleton_iff.mp hx with rfl; induction hb using Algebra.adjoin_induction with | mem _ hy => rcases Set.mem_singleton_iff.mp hy with rfl; rfl | algebraMap r => exact (Algebra.commute_algebraMap_right r VwZ).eq | add _ _ _ _ h1 h2 => rw [mul_add, add_mul, h1, h2] | mul _ _ _ _ h1 h2 => rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc]
    | algebraMap r => exact (Algebra.commute_algebraMap_left r b).eq | add _ _ _ _ h1 h2 => rw [add_mul, mul_add, h1, h2] | mul _ _ _ _ h1 h2 => rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  let : CommRing B := { (inferInstance : Ring B) with mul_comm := hB_comm }
  have : Module.Finite ℤ_[ℓ] B := by
    obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℤ_[ℓ]) (M := M); let ev : B →ₗ[ℤ_[ℓ]] (Fin n → M) := ⟨⟨fun b j ↦ b.1 (s j), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    refine Module.Finite.of_injective ev ((injective_iff_map_eq_zero ev).mpr fun b hb ↦ Subtype.ext <| LinearMap.ext fun d ↦ ?_)
    change b.1 d = 0; have hd : d ∈ Submodule.span ℤ_[ℓ] (Set.range s) := hs ▸ Submodule.mem_top
    induction hd using Submodule.span_induction with | mem _ hy => rcases hy with ⟨j, rfl⟩; exact congr_fun hb j | zero => simp | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero] | smul r _ _ h1 => rw [map_smul, h1, smul_zero]
  have : Algebra.IsIntegral ℤ_[ℓ] B := Algebra.IsIntegral.of_finite ℤ_[ℓ] B
  obtain ⟨P, hP_mon, hP_eval⟩ := Algebra.IsIntegral.isIntegral (R := ℤ_[ℓ]) (⟨VwZ, Algebra.subset_adjoin rfl⟩ : B); let d := P.natDegree
  have hP_sum : VwZ ^ d + ∑ j ∈ Finset.range d, (P.coeff j) • VwZ ^ j = 0 := by
    have hval := congrArg Subtype.val hP_eval; rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP_mon.coeff_natDegree, map_one, one_mul, add_comm] at hval; simpa [Algebra.algebraMap_eq_smul_one] using hval
  have hU_rel (dM : M) : dM + ∑ j ∈ Finset.range d, (P.coeff j) • ((UwZ ^ (d - j)) dM) = 0 := by
    have hpow_UV (a b : ℕ) (hba : b ≤ a) : UwZ ^ a * VwZ ^ b = UwZ ^ (a - b) := by induction b generalizing a with | zero => simp | succ b ih => obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' hba; rw [← add_assoc, pow_succ, pow_succ', ← mul_assoc, mul_assoc (UwZ ^ (a' + b)), hUV, mul_one, ih (a' + b) (Nat.le_add_left b a')]; congr 1; omega
    have h0 := congrArg (UwZ ^ d * ·) hP_sum; rw [mul_zero, mul_add, Finset.mul_sum, hpow_UV d d le_rfl, Nat.sub_self, pow_zero] at h0
    have h0' := congrArg (fun f : Module.End ℤ_[ℓ] M ↦ f dM) h0; simp only [LinearMap.zero_apply, LinearMap.add_apply, one_apply_eq_self, LinearMap.sum_apply] at h0'
    rw [← h0']; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [mul_smul_comm, hpow_UV d j (Finset.mem_range.mp hj).le]; rfl
  have hMφ_rel : ∀ z' ∈ Submodule.span ℂ ((QExpansion.map φ) '' (M : Set (QExpansion F R))), z' + ∑ j ∈ Finset.range d, φ₀ (P.coeff j) • (Uℂ ^ (d - j)) z' = 0 := fun z' hz' ↦ by
    induction hz' using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with ⟨dM, hdM, rfl⟩; have hmap_sum := congrArg (fun x : M ↦ QExpansion.map φ x.1) (hU_rel ⟨dM, hdM⟩)
      simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_zero, map_add, map_sum, map_zero] at hmap_sum; rw [← hmap_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsm : ((P.coeff j) • ((UwZ ^ (d - j)) ⟨dM, hdM⟩)).1 = (algebraMap ℤ_[ℓ] R (P.coeff j)) • ((UwZ ^ (d - j)) ⟨dM, hdM⟩).1 := by rw [Submodule.coe_smul_of_tower, algebraMap_smul R]
      symm; rw [hsm, ← QExpansion.mapSemilinear_apply φ, (QExpansion.mapSemilinear φ).map_smulₛₗ]; simp only [QExpansion.mapSemilinear_apply]; congr 1
      let m := d - j; change QExpansion.map φ ((UwZ ^ m) ⟨dM, hdM⟩).1 = (Uℂ ^ m) (QExpansion.map φ dM); induction m with | zero => rfl | succ m ihm => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ihm, ← hU_map]; rfl
    | zero => simp | add _ _ _ _ h1 h2 => simp only [map_add, smul_add, Finset.sum_add_distrib]; rw [add_add_add_comm, h1, h2, add_zero]
    | smul a _ _ h1 => simp only [map_smul]; rw [← smul_zero a, ← h1, smul_add, Finset.smul_sum]; congr 1; refine Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
  have hU_eig (m : ℕ) : (Uℂ ^ m) z = u ^ m • z := by induction m with | zero => simp | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, heig, smul_smul, ← pow_succ]
  have hrel := hMφ_rel z hzM; simp_rw [hU_eig, smul_smul] at hrel; rw [← Finset.sum_smul, show z + (∑ i ∈ Finset.range d, φ₀ (P.coeff i) * u ^ (d - i)) • z = ((1 : ℂ) + ∑ i ∈ Finset.range d, φ₀ (P.coeff i) * u ^ (d - i)) • z by rw [add_smul, one_smul]] at hrel
  have hcoeff0 : (1 : ℂ) + ∑ j ∈ Finset.range d, φ₀ (P.coeff j) * u ^ (d - j) = 0 := (smul_eq_zero.mp hrel).resolve_right hz0
  let : Algebra ℤ_[ℓ] ℂ := φ₀.toAlgebra; refine ⟨P, hP_mon, ?_⟩; change P.eval₂ φ₀ u⁻¹ = 0
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP_mon.coeff_natDegree, map_one, one_mul, add_comm]
  have hmul0 := congrArg (· * (u⁻¹) ^ d) hcoeff0; rw [zero_mul, add_mul, one_mul, Finset.sum_mul] at hmul0; rw [← hmul0]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := (Finset.mem_range.mp hj).le; rw [mul_assoc, inv_pow, inv_pow]; congr 1; field_simp [hu0]; rw [← pow_add, Nat.add_sub_cancel' hjd]

end Helpers

/-- Unified reducedness of ordinary Hecke algebras over any finite `ℤ_[ℓ]`-algebra `R` separated
by `ℂ`-points: every `w ∈ Sgood` is coprime to `𝔫`, `Sgoodᶜ` is finite, and every `w ∈ Sord`
divides `ℓ`. -/
theorem ordinaryHeckeReduced_of_padicInt {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) {R : Type} [CommRing R] [Algebra ℤ_[ℓ] R] [Module.Finite ℤ_[ℓ] R]
    (hsep : ∀ a : R, (∀ φ : R →+* ℂ, φ a = 0) → a = 0)
    {k : ℤ} (hk : 2 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰} (ψ : NarrowRayClassGroup 𝔫 →* Rˣ)
    (Sord : Finset (HeightOneSpectrum (𝓞 F))) (hSord : ∀ w ∈ Sord, (ℓ : 𝓞 F) ∈ w.asIdeal)
    (Sgood : Set (HeightOneSpectrum (𝓞 F))) (hSgood_cofin : Sgoodᶜ.Finite)
    (hSgood_coprime : ∀ w ∈ Sgood, ¬ w.asIdeal ∣ 𝔫.1) :
    Lib.BrumerStark.OrdinaryHeckeReduced P k 𝔫 ψ Sord Sgood := by
  classical
  intro M hMle hM hbij; have : IsNoetherianRing R := Lib.BrumerStark.isNoetherianRing_of_finite_padicInt (p := ℓ) R
  have : Module.Finite R M := Module.Finite.of_injective (Submodule.inclusion hMle) (Submodule.inclusion_injective hMle); have : Module.Finite ℤ_[ℓ] M := Module.Finite.trans R M
  have hQ_eq_zero : ∀ t ∈ Lib.BrumerStark.heckeAlgebraOn k 𝔫 ψ (Sgood ∪ (Sord : Set (HeightOneSpectrum (𝓞 F)))) M hM, ∀ N : ℕ, t ^ N = 0 → ∀ (φ : R →+* ℂ) (c : M), QExpansion.map φ (t c).1 = 0 := by
    intro t ht N hN φ c; let φ₀ := φ.comp (algebraMap ℤ_[ℓ] R); let χ := (Units.map φ.toMonoidHom).comp ψ; let S := Sgood ∪ (Sord : Set (HeightOneSpectrum (𝓞 F))); let Tℂ := Algebra.adjoin ℂ (Set.range fun v : S ↦ heckeQ k 𝔫 χ (primeIdeal0 v.1))
    have ht_lift : ∀ x ∈ Lib.BrumerStark.heckeAlgebraOn k 𝔫 ψ S M hM, ∃ xφ ∈ Tℂ, ∀ d : M, QExpansion.map φ (x d).1 = xφ (QExpansion.map φ d.1) := fun x hx ↦ by
      induction hx using Algebra.adjoin_induction with
      | mem _ hy => rcases hy with ⟨v, rfl⟩; exact ⟨_, Algebra.subset_adjoin ⟨v, rfl⟩, fun d ↦ heckeQ_map φ k 𝔫 ψ (primeIdeal0 v.1) d.1⟩
      | algebraMap r => exact ⟨algebraMap ℂ _ (φ r), Subalgebra.algebraMap_mem _ _, fun d ↦ by change QExpansion.map φ (r • d.1) = φ r • QExpansion.map φ d.1; rw [← QExpansion.mapSemilinear_apply φ, (QExpansion.mapSemilinear φ).map_smulₛₗ, QExpansion.mapSemilinear_apply]⟩
      | add _ _ _ _ hx hy => obtain ⟨xφ, hxφ, h1⟩ := hx; obtain ⟨yφ, hyφ, h2⟩ := hy; exact ⟨xφ + yφ, Subalgebra.add_mem _ hxφ hyφ, fun d ↦ by change QExpansion.map φ (_ + _) = _; rw [map_add, h1 d, h2 d]; rfl⟩
      | mul x y _ _ hx hy => obtain ⟨xφ, hxφ, h1⟩ := hx; obtain ⟨yφ, hyφ, h2⟩ := hy; exact ⟨xφ * yφ, Subalgebra.mul_mem _ hxφ hyφ, fun d ↦ by change QExpansion.map φ (x (y d)).1 = xφ (yφ _); rw [h1 (y d), h2 d]⟩
    obtain ⟨tφ, htφ_mem, htφ_eq⟩ := ht_lift t ht
    have htφ_pow (m : ℕ) (d : M) : QExpansion.map φ ((t ^ m) d).1 = (tφ ^ m) (QExpansion.map φ d.1) := by induction m with | zero => rfl | succ m ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, htφ_eq, ih]
    let Mφ : Submodule ℂ (QExpansion F ℂ) := Submodule.span ℂ ((QExpansion.map φ) '' (M : Set (QExpansion F R)))
    have hCusp_hol : CuspFormsChar (F := F) k 𝔫 χ ≤ holomorphicSubmodule := (CuspFormsChar_le_ModularFormsChar k 𝔫 χ).trans ((ModularFormsChar_le k 𝔫 χ).trans (ModularForms_le_holomorphic k (K1 𝔫)))
    have hMφ_le : Mφ ≤ qExpImage P k (CuspFormsChar k 𝔫 χ) := Submodule.span_le.mpr <| by rintro _ ⟨d, hd, rfl⟩; exact (Submodule.mem_iInf _).1 (hMle hd).2 φ
    let Nφ : Submodule ℂ (AdelicFn F) := { carrier := {g | g ∈ CuspFormsChar k 𝔫 χ ∧ qExp P k g ∈ Mφ}, zero_mem' := ⟨(CuspFormsChar k 𝔫 χ).zero_mem, by change qExpLinear P k 0 ∈ Mφ; rw [map_zero]; exact Mφ.zero_mem⟩, add_mem' := fun h₁ h₂ ↦ ⟨(CuspFormsChar k 𝔫 χ).add_mem h₁.1 h₂.1, by have ha := (qExpLinear P k).map_add ⟨_, hCusp_hol h₁.1⟩ ⟨_, hCusp_hol h₂.1⟩; rw [show qExp P k (_ + _) = _ from ha]; exact Mφ.add_mem h₁.2 h₂.2⟩, smul_mem' := fun a _ hg ↦ ⟨(CuspFormsChar k 𝔫 χ).smul_mem a hg.1, by have hs := (qExpLinear P k).map_smul a ⟨_, hCusp_hol hg.1⟩; rw [show qExp P k (_ • _) = _ from hs]; exact Mφ.smul_mem a hg.2⟩ }
    have hMφ_stable : ∀ v ∈ S, ∀ x ∈ Mφ, heckeQ k 𝔫 χ (primeIdeal0 v) x ∈ Mφ := fun v hv x hx ↦ by induction hx using Submodule.span_induction with | mem _ hy => rcases hy with ⟨d, hd, rfl⟩; rw [← heckeQ_map]; exact Submodule.subset_span ⟨_, hM v hv d hd, rfl⟩ | zero => simp | add _ _ _ _ h1 h2 => rw [map_add]; exact Mφ.add_mem h1 h2 | smul _ _ _ h1 => rw [map_smul]; exact Mφ.smul_mem _ h1
    have hNφ_stable : ∀ v ∈ S, ∀ g ∈ Nφ, heckeT k 𝔫 (primeIdeal0 v) g ∈ Nφ := fun v hv g hg ↦ ⟨heckeT_mem_CuspFormsChar hg.1, by rw [qExp_heckeT P (by omega) v.isPrime (CuspFormsChar_le_ModularFormsChar k 𝔫 χ hg.1)]; exact hMφ_stable v hv _ hg.2⟩
    have : FiniteDimensional ℂ Nφ := FiniteDimensional.of_injective (Submodule.inclusion fun _ h ↦ h.1) (Submodule.inclusion_injective _)
    have heckeQProd_map : ∀ (T : Finset (HeightOneSpectrum (𝓞 F))) (d : QExpansion F R), QExpansion.map φ (heckeQProd k 𝔫 ψ T d) = heckeQProd k 𝔫 χ T (QExpansion.map φ d) := fun T d ↦ by induction T using Finset.induction_on generalizing d with | empty => simp [heckeQProd_empty] | insert w T hw ih => rw [heckeQProd_insert k 𝔫 ψ hw, heckeQProd_insert k 𝔫 χ hw, mul_apply_eq_comp, mul_apply_eq_comp, ← primeIdeal0_eq, heckeQ_map, ih]
    have hSord_bij_M (w : HeightOneSpectrum (𝓞 F)) (hw : w ∈ Sord) : Function.Bijective ((heckeQ k 𝔫 ψ (primeIdeal0 w)).restrict (hM w (Set.mem_union_right _ hw))) := by
      let Uw := (heckeQ k 𝔫 ψ (primeIdeal0 w)).restrict (hM w (Set.mem_union_right _ hw)); let Urest := (heckeQProd k 𝔫 ψ (Sord.erase w)).restrict fun d hd ↦ heckeQProd_mem_of_stable k 𝔫 ψ (Sord.erase w) (fun u hu ↦ hM u (Set.mem_union_right _ (Finset.erase_subset _ _ hu))) hd
      have hprod (d : M) : (Uw (Urest d)).1 = heckeQProd k 𝔫 ψ Sord d.1 := by change heckeQ k 𝔫 ψ (primeIdeal0 w) (heckeQProd k 𝔫 ψ (Sord.erase w) d.1) = _; conv_rhs => rw [← Finset.insert_erase hw, heckeQProd_insert k 𝔫 ψ (Finset.notMem_erase w Sord), mul_apply_eq_comp, ← primeIdeal0_eq]; rfl
      have hcommU : Uw * Urest = Urest * Uw := by ext d : 1; apply Subtype.ext; change heckeQ k 𝔫 ψ (primeIdeal0 w) (heckeQProd k 𝔫 ψ (Sord.erase w) d.1) = heckeQProd k 𝔫 ψ (Sord.erase w) (heckeQ k 𝔫 ψ (primeIdeal0 w) d.1); induction Sord.erase w using Finset.induction_on generalizing d with | empty => simp [heckeQProd_empty] | insert u T hu ih => rw [heckeQProd_insert k 𝔫 ψ hu, mul_apply_eq_comp, mul_apply_eq_comp, ← primeIdeal0_eq, heckeQ_comm k 𝔫 ψ w.isPrime u.isPrime]; congr 1; exact ih _
      have hbij_prod : Function.Bijective (fun d : M ↦ Uw (Urest d)) := ⟨fun d₁ d₂ h ↦ Subtype.ext (hbij.injOn d₁.2 d₂.2 (by simpa [hprod] using congrArg Subtype.val h)), fun y ↦ let ⟨x, hxM, hx⟩ := hbij.surjOn y.2; ⟨⟨x, hxM⟩, Subtype.ext (by rw [hprod]; exact hx)⟩⟩
      refine ⟨fun d₁ d₂ h ↦ hbij_prod.1 (by change (Uw * Urest) d₁ = (Uw * Urest) d₂; rw [hcommU]; exact congrArg Urest h), fun y ↦ let ⟨d, hd⟩ := hbij_prod.2 y; ⟨Urest d, hd⟩⟩
    have hw_inj_Nφ (w : HeightOneSpectrum (𝓞 F)) (hw : w ∈ Sord) : Function.Injective ((heckeT k 𝔫 (primeIdeal0 w)).restrict (hNφ_stable w (Set.mem_union_right _ hw))) := by
      let Uprod_Mφ : Module.End ℂ Mφ := (heckeQProd k 𝔫 χ Sord).restrict fun x hx ↦ heckeQProd_mem_of_stable k 𝔫 χ Sord (fun u hu ↦ hMφ_stable u (Set.mem_union_right _ hu)) hx
      have hUprod_Mφ_surj : Function.Surjective Uprod_Mφ := fun y ↦ by
        have hy : y.1 ∈ LinearMap.range (LinearMap.comp Mφ.subtype Uprod_Mφ) := by refine Submodule.span_induction (fun z hz ↦ ?_) (Submodule.zero_mem _) (fun _ _ _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2) (fun a _ _ h1 ↦ Submodule.smul_mem _ a h1) y.2; rcases hz with ⟨d, hd, rfl⟩; obtain ⟨d', hd'M, hd'⟩ := hbij.surjOn hd; exact ⟨⟨QExpansion.map φ d', Submodule.subset_span ⟨d', hd'M, rfl⟩⟩, by simp [Uprod_Mφ, ← heckeQProd_map, hd']⟩
        obtain ⟨z, hz⟩ := hy; exact ⟨z, Subtype.ext hz⟩
      let hT_Nφ (u : HeightOneSpectrum (𝓞 F)) (hu : u ∈ S) : Module.End ℂ Nφ := (heckeT k 𝔫 (primeIdeal0 u)).restrict (hNφ_stable u hu); let f_Nφ (u : HeightOneSpectrum (𝓞 F)) : Module.End ℂ Nφ := if hu : u ∈ Sord then hT_Nφ u (Set.mem_union_right _ hu) else 1
      have hcomm_Nφ : (Sord : Set (HeightOneSpectrum (𝓞 F))).Pairwise (Function.onFun Commute f_Nφ) := fun w₁ hw₁ w₂ hw₂ _ ↦ by simp only [Finset.mem_coe] at hw₁ hw₂; simp only [Function.onFun, f_Nφ, hw₁, hw₂, ↓reduceDIte]; ext g : 1; apply Subtype.ext; exact heckeT_comm_on_ModularFormsChar (𝔮₁ := primeIdeal0 w₁) (𝔮₂ := primeIdeal0 w₂) w₁.isPrime w₂.isPrime (CuspFormsChar_le_ModularFormsChar k 𝔫 χ g.2.1)
      have hqExp_Uprod : ∀ (T : Finset (HeightOneSpectrum (𝓞 F))) (hT : ∀ u ∈ T, u ∈ Sord) (hT' : (T : Set (HeightOneSpectrum (𝓞 F))).Pairwise (Function.onFun Commute f_Nφ)) (g : Nφ), qExp P k (T.noncommProd f_Nφ hT' g).1 = heckeQProd k 𝔫 χ T (qExp P k g.1) := fun T hT hT' g ↦ by induction T using Finset.induction_on generalizing g with | empty => simp [heckeQProd_empty] | insert u T hu ih => rw [Finset.noncommProd_insert_of_notMem T u _ _ hu, heckeQProd_insert k 𝔫 χ hu, mul_apply_eq_comp, mul_apply_eq_comp, ← primeIdeal0_eq]; simp only [f_Nφ, hT u (Finset.mem_insert_self u T), ↓reduceDIte]; rw [← ih (fun v hv ↦ hT v (Finset.mem_insert_of_mem hv)) _ g]; exact qExp_heckeT P (by omega) u.isPrime (CuspFormsChar_le_ModularFormsChar k 𝔫 χ ((T.noncommProd f_Nφ _ g).2.1))
      have hUprod_Nφ_inj : Function.Injective ⇑(Sord.noncommProd f_Nφ hcomm_Nφ) := (LinearMap.injective_iff_surjective (f := Sord.noncommProd f_Nφ hcomm_Nφ)).mpr fun g ↦ by obtain ⟨y, hy⟩ := hUprod_Mφ_surj ⟨qExp P k g.1, g.2.2⟩; obtain ⟨f', hf'C, hf'q⟩ := (mem_qExpImage_iff P k hCusp_hol).mp (hMφ_le y.2); refine ⟨⟨f', hf'C, hf'q.symm ▸ y.2⟩, Subtype.ext <| qExp_injOn P k 𝔫 (CuspFormsChar_le_ModularFormsChar k 𝔫 χ (Sord.noncommProd f_Nφ hcomm_Nφ ⟨f', hf'C, hf'q.symm ▸ y.2⟩).2.1).1 (CuspFormsChar_le_ModularFormsChar k 𝔫 χ g.2.1).1 ?_⟩; rw [hqExp_Uprod Sord (fun _ h ↦ h) hcomm_Nφ _, hf'q]; exact congrArg Subtype.val hy
      have hcomm_erase : (Sord.erase w : Set _).Pairwise (Function.onFun Commute f_Nφ) := hcomm_Nφ.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
      have hUprod_eq : Sord.noncommProd f_Nφ hcomm_Nφ = (Sord.erase w).noncommProd f_Nφ hcomm_erase * hT_Nφ w (Set.mem_union_right _ hw) := by
        have hcomm_ins : (↑(insert w (Sord.erase w)) : Set _).Pairwise (Function.onFun Commute f_Nφ) := by rw [Finset.insert_erase hw]; exact hcomm_Nφ
        have heq0 : Sord.noncommProd f_Nφ hcomm_Nφ = (insert w (Sord.erase w)).noncommProd f_Nφ hcomm_ins := by simp only [Finset.insert_erase hw]
        have heq1 : Sord.noncommProd f_Nφ hcomm_Nφ = hT_Nφ w (Set.mem_union_right _ hw) * (Sord.erase w).noncommProd f_Nφ hcomm_erase := by rw [heq0, Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase w Sord)]; simp only [f_Nφ, hw, ↓reduceDIte]
        rw [heq1]; exact (Finset.noncommProd_induction (Sord.erase w) f_Nφ hcomm_erase (fun X ↦ Commute (hT_Nφ w (Set.mem_union_right _ hw)) X) (fun _ _ h1 h2 ↦ h1.mul_right h2) (Commute.one_right _) fun u hu ↦ by simpa [Function.onFun, f_Nφ, hw] using hcomm_Nφ hw (Finset.erase_subset _ _ hu) (Ne.symm (Finset.ne_of_mem_erase hu))).eq
      exact fun x₁ x₂ h ↦ hUprod_Nφ_inj (by rw [hUprod_eq, mul_apply_eq_comp, mul_apply_eq_comp, h])
    obtain ⟨ι, _, 𝔪, hdiv, χ₀, f, hχ₀, hnew, hinj, _, hsup⟩ := directSumDecomp F P k hk 𝔫 χ; let V (i : ι) := oldSpanOfNewform k 𝔫 (𝔪 i) (f i)
    have hV_stable (i : ι) (v : HeightOneSpectrum (𝓞 F)) (g : AdelicFn F) (hg : g ∈ V i) : heckeT k 𝔫 (primeIdeal0 v) g ∈ V i := (heckeT_mem_oldSpanOfNewform P hk (hdiv i) (hχ₀ i) (hnew i) v).1 g hg
    have hV_scalar (i : ι) {v : HeightOneSpectrum (𝓞 F)} (hv : ¬ v.asIdeal ∣ 𝔫.1) (g : AdelicFn F) (hg : g ∈ V i) : heckeT k 𝔫 (primeIdeal0 v) g = (qExp P k (f i)).coeff (primeIdeal0 v) • g := (heckeT_mem_oldSpanOfNewform P hk (hdiv i) (hχ₀ i) (hnew i) v).2 hv g hg
    have hsep_new : ∀ i j : ι, i ≠ j → ∃ v ∈ Sgood, (qExp P k (f i)).coeff (primeIdeal0 v) ≠ (qExp P k (f j)).coeff (primeIdeal0 v) := fun i j hij ↦ by by_contra hno; push Not at hno; exact hinj i j hij (strongMultiplicityOne_of_comp_eq P hk (hχ₀ i) (hχ₀ j) (hnew i) (hnew j) hSgood_cofin.toFinset fun v hv ↦ hno v (by simpa using hv))
    choose v_sep hv_sep using hsep_new
    have hNφ_split : ∀ g ∈ Nφ, ∃ gs : ι → AdelicFn F, (∀ i, gs i ∈ Nφ ⊓ V i) ∧ ∑ i, gs i = g := fun g hg ↦ by
      obtain ⟨gs, hgsV, hgs_sum⟩ : ∃ gs : ι → AdelicFn F, (∀ i, gs i ∈ V i) ∧ ∑ i, gs i = g :=
        Submodule.iSup_induction V (motive := fun x ↦ ∃ gs : ι → AdelicFn F, (∀ i, gs i ∈ V i) ∧ ∑ i, gs i = x) (hsup ▸ hg.1)
          (fun i x hx ↦ ⟨Pi.single i x, fun j ↦ by by_cases hj : j = i; subst hj; simpa using hx; simp [Pi.single_eq_of_ne hj], by simp⟩)
          ⟨0, fun _ ↦ (V _).zero_mem, by simp⟩
          (fun _ _ ⟨g₁, h1, hs1⟩ ⟨g₂, h2, hs2⟩ ↦ ⟨g₁ + g₂, fun i ↦ (V i).add_mem (h1 i) (h2 i), by simp [Finset.sum_add_distrib, hs1, hs2]⟩)
      refine ⟨gs, fun i₀ ↦ ⟨?_, hgsV i₀⟩, hgs_sum⟩
      let fac (j : ι) : Module.End ℂ (AdelicFn F) := if hij : i₀ = j then 1 else ((qExp P k (f i₀)).coeff (primeIdeal0 (v_sep i₀ j hij)) - (qExp P k (f j)).coeff (primeIdeal0 (v_sep i₀ j hij)))⁻¹ • (heckeT k 𝔫 (primeIdeal0 (v_sep i₀ j hij)) - (qExp P k (f j)).coeff (primeIdeal0 (v_sep i₀ j hij)) • 1)
      have hL₀_NV : ∀ (K : List ι) (x : AdelicFn F), (x ∈ Nφ → (K.map fac).prod x ∈ Nφ) ∧ ∀ i, x ∈ V i → (K.map fac).prod x ∈ V i ∧ (i = i₀ → (K.map fac).prod x = x) ∧ (i ≠ i₀ → i ∈ K → (K.map fac).prod x = 0) := fun K x ↦ by
        induction K with
        | nil => exact ⟨fun hx ↦ hx, fun _ hx ↦ ⟨hx, fun _ ↦ rfl, fun _ h ↦ by simp at h⟩⟩
        | cons j K ih =>
          have hfac_Nφ (y : AdelicFn F) (hy : y ∈ Nφ) : fac j y ∈ Nφ := by
            by_cases hij : i₀ = j
            · simpa [fac, hij] using hy
            · simp only [fac, hij, ↓reduceDIte, LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self]; exact Nφ.smul_mem _ (Nφ.sub_mem (hNφ_stable _ (Set.mem_union_left _ (hv_sep i₀ j hij).1) y hy) (Nφ.smul_mem _ hy))
          have hfac_V (i : ι) (y : AdelicFn F) (hy : y ∈ V i) : fac j y ∈ V i ∧ (i = i₀ → fac j y = y) ∧ (j = i → i ≠ i₀ → fac j y = 0) := by
            by_cases hij : i₀ = j
            · simp [fac, hij, hy]; intro hji hne; exact absurd hji.symm hne
            · have hsc : fac j y = (((qExp P k (f i₀)).coeff (primeIdeal0 (v_sep i₀ j hij)) - (qExp P k (f j)).coeff (primeIdeal0 (v_sep i₀ j hij)))⁻¹ * ((qExp P k (f i)).coeff (primeIdeal0 (v_sep i₀ j hij)) - (qExp P k (f j)).coeff (primeIdeal0 (v_sep i₀ j hij)))) • y := by simp only [fac, hij, ↓reduceDIte, LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self]; rw [hV_scalar i (hSgood_coprime _ (hv_sep i₀ j hij).1) y hy, ← sub_smul, smul_smul]
              refine ⟨hsc ▸ (V i).smul_mem _ hy, fun hi ↦ by subst hi; rw [hsc, inv_mul_cancel₀ (sub_ne_zero.mpr (hv_sep _ j hij).2), one_smul], fun hji _ ↦ by subst hji; rw [hsc, sub_self, mul_zero, zero_smul]⟩
          refine ⟨fun hx ↦ by simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]; exact hfac_Nφ _ (ih.1 hx), fun i hx ↦ ?_⟩
          have hih := ih.2 i hx; simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]; refine ⟨(hfac_V i _ hih.1).1, fun hi ↦ by rw [hih.2.1 hi, (hfac_V i x hx).2.1 hi], fun hne hjK ↦ ?_⟩; rcases List.mem_cons.mp hjK with rfl | hjK'; exact (hfac_V i _ hih.1).2.2 rfl hne; rw [hih.2.2 hne hjK', map_zero]
      have heq_gs : ((Finset.univ.erase i₀).toList.map fac).prod g = gs i₀ := by
        rw [← hgs_sum, map_sum, Finset.sum_eq_single i₀]
        · exact ((hL₀_NV _ (gs i₀)).2 i₀ (hgsV i₀)).2.1 rfl
        · intro i _ hne; exact ((hL₀_NV _ (gs i)).2 i (hgsV i)).2.2 hne (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩))
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [← heq_gs]; exact (hL₀_NV _ g).1 hg
    have hW_zero (i : ι) (x : AdelicFn F) (hx : x ∈ Nφ ⊓ V i) : tφ (qExp P k x) = 0 := by
      let W := (Nφ ⊓ V i : Submodule ℂ (AdelicFn F))
      by_cases hsub : Subsingleton W
      · have hx0 : x = 0 := congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : W) 0); change tφ (qExpLinear P k ⟨x, hCusp_hol hx.1.1⟩) = 0; rw [show (⟨x, hCusp_hol hx.1.1⟩ : _) = (0 : holomorphicSubmodule) from Subtype.ext hx0, map_zero, map_zero]
      have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hsub; let A_op (v : S) : Module.End ℂ W := (heckeT k 𝔫 (primeIdeal0 v.1)).restrict fun y hy ↦ ⟨hNφ_stable v.1 v.2 y hy.1, hV_stable i v.1 y hy.2⟩
      have ht_W : ∀ xφ ∈ Tℂ, ∃ xW ∈ Algebra.adjoin ℂ (Set.range A_op), ∀ y : W, qExp P k (xW y).1 = xφ (qExp P k y.1) := fun xφ hxφ ↦ by
        induction hxφ using Algebra.adjoin_induction with
        | mem _ hy => rcases hy with ⟨v, rfl⟩; exact ⟨A_op v, Algebra.subset_adjoin ⟨v, rfl⟩, fun y ↦ qExp_heckeT P (by omega) v.1.isPrime (CuspFormsChar_le_ModularFormsChar k 𝔫 χ y.2.1.1)⟩
        | algebraMap a => exact ⟨algebraMap ℂ _ a, Subalgebra.algebraMap_mem _ a, fun y ↦ (qExpLinear P k).map_smul a ⟨y.1, hCusp_hol y.2.1.1⟩⟩
        | add _ _ _ _ ih₁ ih₂ => obtain ⟨w₁, hw₁, h1⟩ := ih₁; obtain ⟨w₂, hw₂, h2⟩ := ih₂; refine ⟨w₁ + w₂, Subalgebra.add_mem _ hw₁ hw₂, fun y ↦ ?_⟩; change qExp P k ((w₁ y).1 + (w₂ y).1) = _; rw [show qExp P k ((w₁ y).1 + (w₂ y).1) = qExp P k (w₁ y).1 + qExp P k (w₂ y).1 from (qExpLinear P k).map_add ⟨(w₁ y).1, hCusp_hol (w₁ y).2.1.1⟩ ⟨(w₂ y).1, hCusp_hol (w₂ y).2.1.1⟩, h1 y, h2 y]; rfl
        | mul _ _ _ _ ih₁ ih₂ => obtain ⟨w₁, hw₁, h1⟩ := ih₁; obtain ⟨w₂, hw₂, h2⟩ := ih₂; exact ⟨w₁ * w₂, Subalgebra.mul_mem _ hw₁ hw₂, fun y ↦ by change qExp P k (w₁ (w₂ y)).1 = _; rw [h1 (w₂ y), h2 y]; rfl⟩
      obtain ⟨tW, htW_mem, htW_eq⟩ := ht_W tφ htφ_mem
      have htW_pow : tW ^ N = 0 := by
        ext y : 1; apply Subtype.ext; have hpow (m : ℕ) (z : W) : qExp P k ((tW ^ m) z).1 = (tφ ^ m) (qExp P k z.1) := by induction m with | zero => rfl | succ m ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, htW_eq, ih]
        have hnil_Mφ : ∀ z ∈ Mφ, (tφ ^ N) z = 0 := fun z hz ↦ by induction hz using Submodule.span_induction with | mem _ h => rcases h with ⟨d, hd, rfl⟩; rw [← htφ_pow N ⟨d, hd⟩, hN]; simp | zero => simp | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero] | smul _ _ _ h1 => rw [map_smul, h1, smul_zero]
        exact qExp_injOn P k 𝔫 (CuspFormsChar_le_ModularFormsChar k 𝔫 χ ((tW ^ N) y).2.1.1).1 (ModularForms k (K1 𝔫)).zero_mem ((hpow N y).trans (hnil_Mφ _ y.2.1.2) |>.trans (qExpLinear P k).map_zero.symm)
      have hA_quad : ∀ A ∈ Set.range A_op, ∃ r₁ r₂ : ℂ, r₁ ≠ r₂ ∧ (A - r₁ • 1) * (A - r₂ • 1) = 0 := by
        rintro _ ⟨v, rfl⟩; let cv := (qExp P k (f i)).coeff (primeIdeal0 v.1); by_cases hvd : v.1.asIdeal ∣ 𝔫.1
        · have hv_ord : v.1 ∈ Sord := v.2.elim (fun hg ↦ absurd hvd (hSgood_coprime _ hg)) id
          have hAv_inj : Function.Injective (A_op v) := fun y₁ y₂ h ↦ by have h1 : (heckeT k 𝔫 (primeIdeal0 v.1)) y₁.1 = (heckeT k 𝔫 (primeIdeal0 v.1)) y₂.1 := congrArg Subtype.val h; have h' : (heckeT k 𝔫 (primeIdeal0 v.1)).restrict (hNφ_stable v.1 (Set.mem_union_right _ hv_ord)) ⟨y₁.1, y₁.2.1⟩ = (heckeT k 𝔫 (primeIdeal0 v.1)).restrict (hNφ_stable v.1 (Set.mem_union_right _ hv_ord)) ⟨y₂.1, y₂.2.1⟩ := Subtype.ext h1; exact Subtype.ext (congrArg (fun z : Nφ ↦ z.1) (hw_inj_Nφ v.1 hv_ord h'))
          have hAv_pow (n : ℕ) (y : W) : (A_op v ^ n) y = 0 → y = 0 := by induction n with | zero => simp | succ n ih => intro h; rw [pow_succ', mul_apply_eq_comp] at h; exact ih (hAv_inj (h.trans (map_zero _).symm))
          have hApow (m : ℕ) (y : W) : ((A_op v ^ m) y).1 = (heckeU k 𝔫 (primeIdeal0 v.1) ^ m) y.1 := by induction m with | zero => rfl | succ m ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]; rfl
          by_cases hvm : v.1.asIdeal ∣ (𝔪 i).1
          · have hpoly : (A_op v) ^ ((narrowRayModulus 𝔫).exponent v.1 - (narrowRayModulus (𝔪 i)).exponent v.1) * (A_op v - cv • 1) = 0 := by ext y : 1; apply Subtype.ext; simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero]; rw [mul_apply_eq_comp, hApow, show ((A_op v - cv • 1) y).1 = (heckeU k 𝔫 (primeIdeal0 v.1) - cv • 1) y.1 from rfl, ← mul_apply_eq_comp]; exact (heckeU_charpoly_on_oldSpan F P k hk 𝔫 (𝔪 i) (hdiv i) (χ₀ i) (f i) (hnew i) v.1 hvd y.1 y.2.2).1 hvm
            have hlin : A_op v - cv • 1 = 0 := by ext y : 1; exact hAv_pow _ _ (by simpa [mul_apply_eq_comp] using LinearMap.congr_fun hpoly y)
            exact ⟨cv, cv + 1, fun h ↦ one_ne_zero (by linear_combination -h : (1 : ℂ) = 0), by rw [hlin, zero_mul]⟩
          · let ζ := charOnIdeal (χ₀ i) v.1.asIdeal; let D := ζ * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (k - 1).toNat
            have hpoly : (A_op v) ^ ((narrowRayModulus 𝔫).exponent v.1 - 1) * (A_op v ^ 2 - cv • A_op v + D • 1) = 0 := by
              ext y : 1; apply Subtype.ext; simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero]; rw [mul_apply_eq_comp, hApow]
              have hq : ((A_op v ^ 2 - cv • A_op v + D • (1 : Module.End ℂ W)) y).1 = (heckeU k 𝔫 (primeIdeal0 v.1) ^ 2 - cv • heckeU k 𝔫 (primeIdeal0 v.1) + D • (1 : Module.End ℂ (AdelicFn F))) y.1 := by simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, Submodule.coe_add, Submodule.coe_sub, SetLike.val_smul, hApow 2]; rfl
              rw [hq, ← mul_apply_eq_comp]; exact (heckeU_charpoly_on_oldSpan F P k hk 𝔫 (𝔪 i) (hdiv i) (χ₀ i) (f i) (hnew i) v.1 hvd y.1 y.2.2).2 hvm
            have hquad_Av : A_op v ^ 2 - cv • A_op v + D • 1 = 0 := by ext y : 1; exact hAv_pow _ _ (by simpa [mul_apply_eq_comp] using LinearMap.congr_fun hpoly y)
            have hdisc : cv ^ 2 - 4 * D ≠ 0 := by
              intro hdisc0; let u := cv / 2; have hu2 : u ^ 2 = D := by dsimp only [u]; linear_combination hdisc0 / 4
              have h2u : cv = 2 * u := by dsimp only [u]; ring
              have hsq_Av : (A_op v - u • 1) ^ 2 = 0 := by rw [← hquad_Av, ← hu2, h2u, sq, sq]; ext y : 1; simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul]; rw [sq]; module
              obtain ⟨x₀, hx₀⟩ := exists_ne (0 : W); obtain ⟨g₀, hg₀, hAeig⟩ : ∃ g₀ : W, g₀ ≠ 0 ∧ A_op v g₀ = u • g₀ := by
                by_cases h1 : (A_op v - u • 1) x₀ = 0; exact ⟨x₀, hx₀, sub_eq_zero.mp h1⟩
                have h_sq0 : ((A_op v - u • 1) * (A_op v - u • 1)) x₀ = 0 := by rw [← sq, hsq_Av, LinearMap.zero_apply]
                rw [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at h_sq0
                exact ⟨(A_op v - u • 1) x₀, h1, sub_eq_zero.mp h_sq0⟩
              have hu0 : u ≠ 0 := fun hu ↦ hg₀ (hAv_inj (by rw [hAeig, hu, zero_smul, map_zero]))
              have hζ : ∃ m : ℕ, 0 < m ∧ ζ ^ m = 1 := by
                have hv_mem : v.1.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus (𝔪 i)) := by simpa [primeIdeal0_val] using mem_integralIdealsPrimeTo_of_not_dvd (𝔮 := primeIdeal0 v.1) v.1.isPrime hvm
                have hζ_eq : ζ = ((χ₀ i (idealClass (narrowRayModulus (𝔪 i)) ⟨v.1.asIdeal, hv_mem⟩) : ℂˣ) : ℂ) := by simp only [ζ, charOnIdeal]; split_ifs; rfl
                let : Fintype (NarrowRayClassGroup (𝔪 i)) := Fintype.ofFinite _; refine ⟨Fintype.card (NarrowRayClassGroup (𝔪 i)), Fintype.card_pos, ?_⟩
                rw [hζ_eq, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
              have hq0 : qExp P k g₀.1 ≠ 0 := fun hq ↦ hg₀ <| Subtype.ext <| qExp_injOn P k 𝔫 (CuspFormsChar_le_ModularFormsChar k 𝔫 χ g₀.2.1.1).1 (ModularForms k (K1 𝔫)).zero_mem (hq.trans (qExpLinear P k).map_zero.symm)
              have hq_eig : heckeQ k 𝔫 χ (primeIdeal0 v.1) (qExp P k g₀.1) = u • qExp P k g₀.1 := by rw [← qExp_heckeT P (by omega) v.1.isPrime (CuspFormsChar_le_ModularFormsChar k 𝔫 χ g₀.2.1.1)]; change qExp P k (A_op v g₀).1 = _; rw [hAeig]; exact (qExpLinear P k).map_smul u ⟨g₀.1, hCusp_hol g₀.2.1.1⟩
              exact not_double_root_of_inv_integral_padicInt hk (hSord v.1 hv_ord) φ₀ (padicInt_hom_injective φ₀) hζ hu0 hu2 (isIntegral_inv_of_eigen_bij M ((heckeQ k 𝔫 ψ (primeIdeal0 v.1)).restrict (hM v.1 (Set.mem_union_right _ hv_ord))) (hSord_bij_M v.1 hv_ord) φ (heckeQ k 𝔫 χ (primeIdeal0 v.1)) (fun d ↦ heckeQ_map φ k 𝔫 ψ (primeIdeal0 v.1) d.1) g₀.2.1.2 hq0 hu0 hq_eig)
            obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C (cv ^ 2 - 4 * D)) (by rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; decide); rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hδ
            refine ⟨(cv + δ) / 2, (cv - δ) / 2, fun heq ↦ hdisc (by rw [← hδ, show δ = 0 by linear_combination heq, sq, zero_mul]), ?_⟩
            have hsum_r : (cv + δ) / 2 + (cv - δ) / 2 = cv := by ring
            have hprod_r : (cv + δ) / 2 * ((cv - δ) / 2) = D := by linear_combination -hδ / 4
            rw [← hquad_Av, ← hsum_r, ← hprod_r, sq]; ext y : 1; simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul]; module
        · have hsc : A_op v = cv • 1 := by ext y : 1; apply Subtype.ext; exact hV_scalar i hvd y.1 y.2.2
          exact ⟨cv, cv + 1, fun h ↦ one_ne_zero (by linear_combination -h : (1 : ℂ) = 0), by rw [hsc, sub_self, zero_mul]⟩
      have htW_zero : tW = 0 := nilpotent_eq_zero_of_adjoin_quad (Set.range A_op) (by rintro _ ⟨v₁, rfl⟩ _ ⟨v₂, rfl⟩; ext y : 1; apply Subtype.ext; exact heckeT_comm_on_ModularFormsChar (𝔮₁ := primeIdeal0 v₁.1) (𝔮₂ := primeIdeal0 v₂.1) v₁.1.isPrime v₂.1.isPrime (CuspFormsChar_le_ModularFormsChar k 𝔫 χ y.2.1.1)) hA_quad htW_mem htW_pow
      exact (htW_eq ⟨x, hx⟩).symm.trans (by rw [htW_zero]; exact (qExpLinear P k).map_zero)
    have hc_Mφ : QExpansion.map φ c.1 ∈ Mφ := Submodule.subset_span ⟨c.1, c.2, rfl⟩; obtain ⟨g, hgC, hgq⟩ := (mem_qExpImage_iff P k hCusp_hol).mp (hMφ_le hc_Mφ); obtain ⟨gs, hgs, hgs_sum⟩ := hNφ_split g ⟨hgC, hgq.symm ▸ hc_Mφ⟩
    have hq_sum : QExpansion.map φ c.1 = ∑ i, qExp P k (gs i) := by rw [← hgq, ← hgs_sum]; clear hgs_sum hgq; induction (Finset.univ : Finset ι) using Finset.induction_on with | empty => change qExpLinear P k 0 = 0; simp | insert i s hi ih => have hs : ∑ j ∈ s, gs j ∈ CuspFormsChar k 𝔫 χ := Submodule.sum_mem _ fun j _ ↦ (hgs j).1.1; rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; exact (qExpLinear P k).map_add ⟨gs i, hCusp_hol (hgs i).1.1⟩ ⟨∑ j ∈ s, gs j, hCusp_hol hs⟩
    rw [htφ_eq, hq_sum, map_sum]; exact Finset.sum_eq_zero fun i _ ↦ hW_zero i (gs i) (hgs i)
  refine ⟨fun ⟨t, ht⟩ ⟨N, hN⟩ ↦ Subtype.ext ?_⟩; ext c : 1; ext 𝔪
  · exact hsep ((t c).1.1 𝔪) fun φ ↦ by change (QExpansion.map φ (t c).1).1 𝔪 = 0; rw [hQ_eq_zero t ht N (congrArg Subtype.val hN) φ c]; rfl
  · exact hsep ((t c).1.2 𝔪) fun φ ↦ by change (QExpansion.map φ (t c).1).2 𝔪 = 0; rw [hQ_eq_zero t ht N (congrArg Subtype.val hN) φ c]; rfl

/-- **Contract `#7(d-odd)`:** reducedness of odd-`ℓ` ordinary Hecke algebras, matching
`HilbertNewformProp.ordinaryHeckeReducedOdd` in `Interface/HilbertNewforms.lean`. -/
theorem ordinaryHeckeReducedOdd : Lib.BrumerStark.OrdinaryHeckeReducedOddProp := by
  intro ℓ _ F H _ _ _ _ _ _ _ _ S Pdep hPdep v k hk Sord hSord; have : Module.Finite ℤ_[ℓ] S.R := Lib.BrumerStark.moduleFinite_oddR_padicInt S
  refine ordinaryHeckeReduced_of_padicInt S.P (Lib.BrumerStark.complex_separates_oddR S) hk (wkChar S.𝔠 S.D.T Pdep v S.ψ) Sord (fun w hw ↦ (hSord w).mp hw) _ ?_ fun w ⟨hwT, hwℓ⟩ hdiv ↦ ?_
  · have hcompl : {w : HeightOneSpectrum (𝓞 F) | w ∉ S.D.T ∧ (ℓ : 𝓞 F) ∉ w.asIdeal}ᶜ = (S.D.T : Set _) ∪ (Sord : Set _) := by ext w; simp [hSord w]; tauto
    rw [hcompl]; exact S.D.T.finite_toSet.union Sord.finite_toSet
  · rcases dvd_wkLevel_cases hdiv with h | h | h; exact hwℓ (by_contra fun hnot ↦ (S.hSram w).mp (S.h𝔠 w h) (S.D.hram w hnot)); exact hwT h; exact hwℓ (hPdep w h)

/-- **Contract `#7(d-dy)`:** reducedness of dyadic ordinary Hecke algebras, matching
`HilbertNewformProp.ordinaryHeckeReducedDyadic` in `Interface/HilbertNewforms.lean`. -/
theorem ordinaryHeckeReducedDyadic : Lib.BrumerStark.OrdinaryHeckeReducedDyadicProp := by
  intro F H _ _ _ _ _ _ _ _ D O₀ _ _ _ _ _ P 𝔠 hadm h𝔠 Pdep hPdep v k hk; have : Module.Finite ℤ_[2] (Lib.BrumerStark.dyadicHiRingOver F H O₀ D.τ) := Lib.BrumerStark.moduleFinite_dyadicHiRingOver_padicInt O₀ D.τ
  refine ordinaryHeckeReduced_of_padicInt P (Lib.BrumerStark.complex_separates_dyadicHiRingOver D O₀) hk (wkChar 𝔠 D.T Pdep v (Lib.BrumerStark.canonicalHMFChar hadm (Lib.BrumerStark.dyadicHiRingOver F H O₀ D.τ))) D.S D.hS_two {w | w ∉ D.S ∧ w ∉ D.T} (D.S.finite_toSet.union D.T.finite_toSet |>.subset fun w hw ↦ by simp at hw; tauto) fun w ⟨hwS, hwT⟩ hdiv ↦ ?_
  rcases dvd_wkLevel_cases hdiv with h | h | h; exact hwS (h𝔠 w h); exact hwT h; exact hwS (hPdep h)

end Lib.HilbertModularForms
