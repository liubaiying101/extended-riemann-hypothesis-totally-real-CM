module

public import Lib.HilbertModularForms.Interface.HilbertNewforms
import Lib.HilbertModularForms.Hecke.Commutative
import Lib.HilbertModularForms.Newforms.CasselmanEigenspaceAux
import Lib.HilbertModularForms.Newforms.CoprimeFilter
import Lib.HilbertModularForms.Newforms.LocalBorelAvgBase
import Lib.HilbertModularForms.Newforms.NewSpace
import Lib.HilbertModularForms.Newforms.UOperator
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Away-from-`𝔭` factorization of `localSubrep 𝔭 f` and 1-dim `U_𝔭`-eigenspace

Factors any good-Hecke + `U_𝔭` eigenform `f ∈ CuspFormsChar k 𝔫 ψ` as `f = T v₀`, where `T` is a
linear combination of away-from-`𝔭` level-raising operators (`levelRaiseAway`) commuting with
`GL₂(F_𝔭)` and `U_𝔭`, and `v₀` lies in the `𝔭`-power oldspan `M_𝔭 = span {V_{𝔭^j} g | j ≤ r}` of
a unique normalized newform `g` of level `𝔪 ∣ 𝔫`. Deduces 1-dimensionality of the `U_𝔭`-eigenspace
on `localSubrep 𝔭 f ∩ CuspFormsChar k 𝔫 ψ`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private theorem levelRaise_mul_of_mem {k : ℤ} {𝔫 a b : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) : levelRaise k (a * b) f = levelRaise k a (levelRaise k b f) := by
  let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  refine qExp_injOn P k (𝔫 * (a * b)) (levelRaise_mem hf) (by
    simpa [mul_assoc, mul_comm a b] using levelRaise_mem (𝔮 := a) (levelRaise_mem (𝔮 := b) hf)) ?_
  rw [qExp_levelRaise P hf, qExp_levelRaise P (levelRaise_mem hf), qExp_levelRaise P hf, levelRaiseQ_comp]

omit [NumberField.IsTotallyReal F] in private theorem exponent_mul (a b : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) :
    (narrowRayModulus (a * b)).exponent v = (narrowRayModulus a).exponent v + (narrowRayModulus b).exponent v := by
  simp only [Modulus.exponent_def, narrowRayModulus_finitePart, Submonoid.coe_mul, ← Associates.mk_mul_mk]
  exact Associates.count_mul (Associates.mk_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero a.2))
    (Associates.mk_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero b.2)) v.associates_irreducible

omit [NumberField.IsTotallyReal F] in private theorem exponent_le_of_dvd {a b : (Ideal (𝓞 F))⁰} (h : a.1 ∣ b.1)
    (v : HeightOneSpectrum (𝓞 F)) : (narrowRayModulus a).exponent v ≤ (narrowRayModulus b).exponent v :=
  Modulus.exponent_mono (Modulus.dvd_iff.mpr ⟨by simpa only [narrowRayModulus_finitePart] using h, Finset.Subset.refl _⟩ : narrowRayModulus a ∣ narrowRayModulus b) v

omit [NumberField.IsTotallyReal F] in private theorem exponent_eq_zero_iff_not_dvd {a : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)} :
    (narrowRayModulus a).exponent 𝔭 = 0 ↔ ¬ 𝔭.asIdeal ∣ a.1 := by
  rw [← not_iff_not, not_not]; change (narrowRayModulus a).exponent 𝔭 ≠ 0 ↔ 𝔭.asIdeal ∣ a.1
  rw [← Modulus.mem_support_iff_exponent_ne_zero, Modulus.mem_support_iff, narrowRayModulus_finitePart]

omit [NumberField.IsTotallyReal F] in private theorem exponent_prime_pow (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) :
    (narrowRayModulus (primeIdeal0 𝔭 ^ m)).exponent 𝔭 = m := by
  induction m with
  | zero => exact exponent_eq_zero_iff_not_dvd.mpr fun hd ↦ 𝔭.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd (by simpa using hd)))
  | succ m ih => rw [pow_succ, exponent_mul, ih]; simp [Modulus.exponent_def, narrowRayModulus_finitePart, primeIdeal0_val, Associates.count_self 𝔭.associates_irreducible]

omit [NumberField.IsTotallyReal F] in private theorem prime_dvd_mul_pow_sub {𝔫 𝔪 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1) : 𝔭.asIdeal ∣ (𝔪 * primeIdeal0 𝔭 ^ ((narrowRayModulus 𝔫).exponent 𝔭 - (narrowRayModulus 𝔪).exponent 𝔭)).1 := by
  have hne0 : (narrowRayModulus (𝔪 * primeIdeal0 𝔭 ^ ((narrowRayModulus 𝔫).exponent 𝔭 - (narrowRayModulus 𝔪).exponent 𝔭))).exponent 𝔭 ≠ 0 := by
    rw [exponent_mul, exponent_prime_pow]; have : (narrowRayModulus 𝔫).exponent 𝔭 ≠ 0 := fun h0 ↦ exponent_eq_zero_iff_not_dvd.mp h0 h𝔭; omega
  by_contra hnd; exact hne0 (exponent_eq_zero_iff_not_dvd.mpr hnd)

omit [NumberField.IsTotallyReal F] in private theorem prime_pow_dvd_of_le_exponent {𝔮 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)} :
    ∀ m : ℕ, m ≤ (narrowRayModulus 𝔮).exponent 𝔭 → (primeIdeal0 𝔭 ^ m).1 ∣ 𝔮.1
  | 0, _ => by simp
  | m + 1, hm => by
    let 𝔮' := idealDiv 𝔮 (primeIdeal0 𝔭 ^ m)
    have hsp : 𝔮 = primeIdeal0 𝔭 ^ m * 𝔮' := idealDiv_spec (prime_pow_dvd_of_le_exponent m (Nat.le_of_succ_le hm))
    have hexp : (narrowRayModulus 𝔮').exponent 𝔭 ≠ 0 := by have h1 := congrArg (fun a ↦ (narrowRayModulus a).exponent 𝔭) hsp; rw [exponent_mul, exponent_prime_pow] at h1; omega
    have hp : (primeIdeal0 𝔭).1 ∣ 𝔮'.1 := by by_contra hnd; exact hexp (exponent_eq_zero_iff_not_dvd.mpr hnd)
    rw [congrArg Subtype.val hsp, pow_succ, Submonoid.coe_mul, Submonoid.coe_mul]; exact mul_dvd_mul_left _ hp

omit [NumberField.IsTotallyReal F] in private theorem isCoprime_away_prime_pow {d : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hd : ¬ 𝔭.asIdeal ∣ d.1) (m : ℕ) : IsCoprime d.1 (primeIdeal0 𝔭 ^ m).1 := by
  rw [SubmonoidClass.coe_pow, primeIdeal0_val]; refine IsCoprime.pow_right ?_
  rw [Ideal.isCoprime_iff_sup_eq, sup_comm]; by_contra htop
  exact hd (Ideal.dvd_iff_le.mpr (le_sup_right.trans ((𝔭.isPrime.isMaximal 𝔭.ne_bot).eq_of_le htop le_sup_left).ge))

omit [NumberField.IsTotallyReal F] in private theorem mul_away_prime_pow_dvd {𝔫 𝔪 d : (Ideal (𝓞 F))⁰} (hdiv : 𝔪.1 ∣ 𝔫.1)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hndvd : ¬ 𝔭.asIdeal ∣ d.1) (hd : (𝔪 * d).1 ∣ 𝔫.1)
    {j : ℕ} (hj : j ≤ (narrowRayModulus 𝔫).exponent 𝔭 - (narrowRayModulus 𝔪).exponent 𝔭) :
    (𝔪 * (d * primeIdeal0 𝔭 ^ j)).1 ∣ 𝔫.1 := by
  let 𝔮 := idealDiv 𝔫 𝔪; have hsp : 𝔫 = 𝔪 * 𝔮 := idealDiv_spec hdiv; have h_eq : 𝔫.1 = 𝔪.1 * 𝔮.1 := congrArg Subtype.val hsp
  have hm0 : 𝔪.1 ≠ 0 := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
  have hd_q : d.1 ∣ 𝔮.1 := (mul_dvd_mul_iff_left hm0).mp (by rw [← h_eq]; exact hd)
  have hexp_q : (narrowRayModulus 𝔮).exponent 𝔭 = (narrowRayModulus 𝔫).exponent 𝔭 - (narrowRayModulus 𝔪).exponent 𝔭 := by
    have h1 := congrArg (fun a ↦ (narrowRayModulus a).exponent 𝔭) hsp; rw [exponent_mul] at h1; omega
  rw [h_eq, Submonoid.coe_mul]; exact mul_dvd_mul_left _ ((isCoprime_away_prime_pow hndvd j).mul_dvd hd_q (prime_pow_dvd_of_le_exponent j (hexp_q ▸ hj)))

omit [NumberField.IsTotallyReal F] in private theorem finite_away_dvd (𝔫 𝔪 : (Ideal (𝓞 F))⁰) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    Finite {d : (Ideal (𝓞 F))⁰ // ¬ 𝔭.asIdeal ∣ d.1 ∧ (𝔪 * d).1 ∣ 𝔫.1} := by
  classical
  have h𝔫0 : 𝔫.1 ≠ 0 := nonZeroDivisors.ne_zero 𝔫.2
  let S := (UniqueFactorizationMonoid.normalizedFactors 𝔫.1).powerset.toFinset
  refine Finite.of_injective (fun d : {d : (Ideal (𝓞 F))⁰ // ¬ 𝔭.asIdeal ∣ d.1 ∧ (𝔪 * d).1 ∣ 𝔫.1} ↦
    (⟨UniqueFactorizationMonoid.normalizedFactors d.1.1, Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr
      ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (nonZeroDivisors.ne_zero d.1.2) h𝔫0).mp (dvd_trans (dvd_mul_left _ _) d.2.2)))⟩ : S)) ?_
  intro d₁ d₂ heq; have hnf := congrArg Subtype.val heq
  exact Subtype.ext (Subtype.ext (le_antisymm
    (Ideal.le_of_dvd ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (nonZeroDivisors.ne_zero d₂.1.2) (nonZeroDivisors.ne_zero d₁.1.2)).mpr hnf.ge))
    (Ideal.le_of_dvd ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (nonZeroDivisors.ne_zero d₁.1.2) (nonZeroDivisors.ne_zero d₂.1.2)).mpr hnf.le))))

omit [NumberField.IsTotallyReal F] in private theorem away_mul_pow_inj {𝔫 𝔪 : (Ideal (𝓞 F))⁰} (𝔭 : HeightOneSpectrum (𝓞 F))
    {P : (Ideal (𝓞 F))⁰ → Prop} {r : ℕ} (h1 : ∀ p : {d : (Ideal (𝓞 F))⁰ // ¬ 𝔭.asIdeal ∣ d.1 ∧ P d} × Fin (r + 1), (𝔪 * (p.1.1 * primeIdeal0 𝔭 ^ (p.2 : ℕ))).1 ∣ 𝔫.1) :
    Function.Injective (fun p : {d : (Ideal (𝓞 F))⁰ // ¬ 𝔭.asIdeal ∣ d.1 ∧ P d} × Fin (r + 1) ↦ (⟨p.1.1 * primeIdeal0 𝔭 ^ (p.2 : ℕ), h1 p⟩ : {𝔡 : (Ideal (𝓞 F))⁰ // (𝔪 * 𝔡).1 ∣ 𝔫.1})) := by
  rintro ⟨⟨d₁, hd₁, _⟩, j₁⟩ ⟨⟨d₂, hd₂, _⟩, j₂⟩ heq; have hv := congrArg Subtype.val heq
  have hexp := congrArg (fun a ↦ (narrowRayModulus a).exponent 𝔭) hv
  rw [exponent_mul, exponent_mul, exponent_prime_pow, exponent_prime_pow, exponent_eq_zero_iff_not_dvd.mpr hd₁, exponent_eq_zero_iff_not_dvd.mpr hd₂, zero_add, zero_add] at hexp
  have hj : j₁ = j₂ := Fin.ext hexp; subst hj
  exact Prod.ext (Subtype.ext (Subtype.ext (mul_right_cancel₀ (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (primeIdeal0 𝔭 ^ (j₁ : ℕ)).2) (congrArg Subtype.val hv)))) rfl

private theorem levelRaise_mem_CuspFormsChar_of_dvd {k : ℤ} {𝔫 𝔪 𝔡 : (Ideal (𝓞 F))⁰}
    (hdiv : 𝔪.1 ∣ 𝔫.1) (h𝔡 : (𝔪 * 𝔡).1 ∣ 𝔫.1) {χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    (hχ : χ₀.comp (narrowClassMap hdiv) = χ) {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔪 χ₀) : levelRaise k 𝔡 f ∈ CuspFormsChar k 𝔫 χ := by
  have hcast : ∀ {𝔞 : (Ideal (𝓞 F))⁰} (_ : 𝔞 = (𝔪 * 𝔡) * idealDiv 𝔫 (𝔪 * 𝔡)) (hd : (𝔪 * 𝔡).1 ∣ 𝔞.1),
      CuspFormsChar (F := F) k (𝔪 * 𝔡) (χ₀.comp (classMap (narrowRayModulus_dvd_mul 𝔪 𝔡))) ≤
        CuspFormsChar k 𝔞 ((χ₀.comp (classMap (narrowRayModulus_dvd_mul 𝔪 𝔡))).comp (narrowClassMap hd)) := fun ha _ ↦ by subst ha; exact CuspFormsChar_le_mul _
  have hmem := hcast (idealDiv_spec h𝔡) h𝔡 ⟨levelRaise_mem_char hf.1, (levelRaise_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔪 χ₀ hf)).2⟩
  rwa [MonoidHom.comp_assoc, show (classMap (narrowRayModulus_dvd_mul 𝔪 𝔡)).comp (narrowClassMap h𝔡) = narrowClassMap hdiv from classMap_comp_classMap _ _, hχ] at hmem

private theorem heckeT_eq_smul_of_mem_oldSpanOfNewform (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 𝔪 : (Ideal (𝓞 F))⁰} (hdiv : 𝔪.1 ∣ 𝔫.1) {χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    (hχ : χ₀.comp (narrowClassMap hdiv) = χ) {f : AdelicFn F} (hf : IsNormalizedNewform P k 𝔪 χ₀ f)
    {v : HeightOneSpectrum (𝓞 F)} (hndvd : ¬ v.asIdeal ∣ 𝔫.1) {g : AdelicFn F} (hg : g ∈ oldSpanOfNewform k 𝔫 𝔪 f) :
    heckeT k 𝔫 (primeIdeal0 v) g = (qExp P k f).coeff (primeIdeal0 v) • g := by
  induction hg using Submodule.span_induction with
  | mem _ hx => rcases hx with ⟨𝔡, h𝔡, rfl⟩; rw [heckeT_levelRaise_eq hk hdiv h𝔡 hχ hndvd hf.1 (levelRaise_mem_CuspFormsChar_of_dvd hdiv h𝔡 hχ hf.1), hf.2.2.1 v, map_smul]
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, smul_add]
  | smul c _ _ h1 => rw [map_smul, h1, smul_comm]

private theorem oldSpanOfNewform_primePow_le {k : ℤ} {𝔪 𝔫' : (Ideal (𝓞 F))⁰}
    (𝔭 : HeightOneSpectrum (𝓞 F)) (N : ℕ) (h_eq : 𝔫' = 𝔪 * primeIdeal0 𝔭 ^ N) (g : AdelicFn F) :
    oldSpanOfNewform k 𝔫' 𝔪 g ≤ Submodule.span ℂ (Set.range fun j : Fin (N + 1) ↦ levelRaise k (primeIdeal0 𝔭 ^ (j : ℕ)) g) := by
  subst h_eq; refine Submodule.span_le.mpr ?_; rintro _ ⟨𝔡, h𝔡, rfl⟩; obtain ⟨d', j, hndvd, rfl⟩ := split_divisor_at_prime 𝔭 𝔡
  have hd'_one : d' = 1 := Subtype.ext <| by
    by_contra hntop; obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal d'.1 (by simpa [Ideal.one_eq_top] using hntop)
    have hm0 : 𝔪.1 ≠ 0 := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
    have h1 : (d' * primeIdeal0 𝔭 ^ j).1 ∣ (primeIdeal0 𝔭 ^ N).1 := (mul_dvd_mul_iff_left hm0).mp (by simpa only [Submonoid.coe_mul] using h𝔡)
    have hq_pow : q ∣ 𝔭.asIdeal ^ N := by simpa [SubmonoidClass.coe_pow, primeIdeal0_val] using dvd_trans (Ideal.dvd_iff_le.mpr hle) (dvd_trans (dvd_mul_right _ _) h1)
    have hq_le : ∀ m : ℕ, q ∣ 𝔭.asIdeal ^ m → 𝔭.asIdeal ≤ q := fun m hm ↦ by induction m with | zero => exact absurd (top_le_iff.mp (Ideal.le_of_dvd (by simpa using hm))) hq.ne_top | succ m ih => rw [pow_succ] at hm; exact (hq.isPrime.mul_le.mp (Ideal.le_of_dvd hm)).elim (fun h ↦ ih (Ideal.dvd_iff_le.mpr h)) id
    exact hndvd (Ideal.dvd_iff_le.mpr (((𝔭.isPrime.isMaximal 𝔭.ne_bot).eq_of_le hq.isPrime.ne_top (hq_le N hq_pow)) ▸ hle))
  have hj_le : j ≤ N := by
    have hexp := exponent_le_of_dvd h𝔡 𝔭; rw [hd'_one, one_mul, exponent_mul, exponent_mul, exponent_prime_pow, exponent_prime_pow] at hexp; omega
  exact Submodule.subset_span ⟨⟨j, Nat.lt_succ_of_le hj_le⟩, by simp [hd'_one]⟩

private theorem oldSpanOfNewform_away_decomp {k : ℤ} {𝔫 𝔪 : (Ideal (𝓞 F))⁰} (𝔭 : HeightOneSpectrum (𝓞 F))
    {g : AdelicFn F} (hg : g ∈ ModularForms k (K1 𝔪)) [Fintype {d : (Ideal (𝓞 F))⁰ // ¬ 𝔭.asIdeal ∣ d.1 ∧ (𝔪 * d).1 ∣ 𝔫.1}]
    {f : AdelicFn F} (hf : f ∈ oldSpanOfNewform k 𝔫 𝔪 g) :
    ∃ f_away : {d : (Ideal (𝓞 F))⁰ // ¬ 𝔭.asIdeal ∣ d.1 ∧ (𝔪 * d).1 ∣ 𝔫.1} → AdelicFn F,
      (∀ d, f_away d ∈ Submodule.span ℂ (Set.range fun j : Fin ((narrowRayModulus 𝔫).exponent 𝔭 -
        (narrowRayModulus 𝔪).exponent 𝔭 + 1) ↦ levelRaise k (primeIdeal0 𝔭 ^ (j : ℕ)) g)) ∧ f = ∑ d, levelRaiseAway k 𝔭 d.1 (f_away d) := by
  classical
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨𝔡, h𝔡, rfl⟩; obtain ⟨d', j, hndvd, rfl⟩ := split_divisor_at_prime 𝔭 𝔡
    have hmd' : (𝔪 * d').1 ∣ 𝔫.1 := dvd_trans (mul_dvd_mul_left 𝔪.1 (by rw [Submonoid.coe_mul]; exact dvd_mul_right _ _)) h𝔡
    have hj : j ≤ (narrowRayModulus 𝔫).exponent 𝔭 - (narrowRayModulus 𝔪).exponent 𝔭 := by
      have h := exponent_le_of_dvd h𝔡 𝔭; rw [exponent_mul, exponent_mul, exponent_prime_pow, exponent_eq_zero_iff_not_dvd.mpr hndvd, zero_add] at h; omega
    let d₀ : {d : (Ideal (𝓞 F))⁰ // ¬ 𝔭.asIdeal ∣ d.1 ∧ (𝔪 * d).1 ∣ 𝔫.1} := ⟨d', hndvd, hmd'⟩
    refine ⟨fun d ↦ if d = d₀ then levelRaise k (primeIdeal0 𝔭 ^ j) g else 0, fun d ↦ ?_, ?_⟩
    · dsimp only; split_ifs; exact Submodule.subset_span ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩; exact Submodule.zero_mem _
    · simp only [apply_ite (levelRaiseAway k 𝔭 _), map_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [levelRaise_mul_of_mem hg, levelRaiseAway_eq_levelRaise hndvd (levelRaise_mem hg).1.1.2]
  | zero => exact ⟨fun _ ↦ 0, fun _ ↦ Submodule.zero_mem _, by simp⟩
  | add _ _ _ _ h1 h2 => rcases h1 with ⟨f₁, hm₁, rfl⟩; rcases h2 with ⟨f₂, hm₂, rfl⟩; exact ⟨fun d ↦ f₁ d + f₂ d, fun d ↦ Submodule.add_mem _ (hm₁ d) (hm₂ d), by simp [map_add, Finset.sum_add_distrib]⟩
  | smul a _ _ h1 => rcases h1 with ⟨f₁, hm₁, rfl⟩; exact ⟨fun d ↦ a • f₁ d, fun d ↦ Submodule.smul_mem _ a (hm₁ d), by simp [map_smul, Finset.smul_sum]⟩

private theorem localSubrep_surj (P : PolarizationData F) {k : ℤ} (hk : 2 ≤ k) {𝔫 𝔪 : (Ideal (𝓞 F))⁰} (hdiv : 𝔪.1 ∣ 𝔫.1)
    {χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ} {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ} (hψ : ψ = χ₀.comp (narrowClassMap hdiv))
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1) {g : AdelicFn F} (hg : IsNormalizedNewform P k 𝔪 χ₀ g)
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 ψ) (hf_old : f ∈ oldSpanOfNewform k 𝔫 𝔪 g)
    (hchar_mem : ∀ {𝔫' : (Ideal (𝓞 F))⁰} (hdiv' : 𝔪.1 ∣ 𝔫'.1) {h : AdelicFn F}, h ∈ CuspFormsChar k 𝔫' (χ₀.comp (narrowClassMap hdiv')) →
      (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫'.1 → heckeT k 𝔫' (primeIdeal0 v) h = (qExp P k g).coeff (primeIdeal0 v) • h) → h ∈ oldSpanOfNewform k 𝔫' 𝔪 g)
    [Fintype {d : (Ideal (𝓞 F))⁰ // ¬ 𝔭.asIdeal ∣ d.1 ∧ (𝔪 * d).1 ∣ 𝔫.1}]
    (c : {d : (Ideal (𝓞 F))⁰ // ¬ 𝔭.asIdeal ∣ d.1 ∧ (𝔪 * d).1 ∣ 𝔫.1} → ℂ) (hc_ne : ∃ d₁, c d₁ ≠ 0)
    {T : AdelicFn F →ₗ[ℂ] AdelicFn F} (hT_def : T = ∑ d : {d : (Ideal (𝓞 F))⁰ // ¬ 𝔭.asIdeal ∣ d.1 ∧ (𝔪 * d).1 ∣ 𝔫.1}, c d • levelRaiseAway k 𝔭 d.1)
    {v₀ : AdelicFn F} (hv₀_mem : v₀ ∈ Submodule.span ℂ (Set.range fun j : Fin ((narrowRayModulus 𝔫).exponent 𝔭 - (narrowRayModulus 𝔪).exponent 𝔭 + 1) ↦ levelRaise k (primeIdeal0 𝔭 ^ (j : ℕ)) g))
    (hTv₀ : T v₀ = f) (hT_comm : ∀ (x : GL (Fin 2) (New.LocField 𝔭)) (w : AdelicFn F), T (rightTranslate (singlePlaceGL 𝔭 x) w) = rightTranslate (singlePlaceGL 𝔭 x) (T w)) :
    ∀ h ∈ localSubrep 𝔭 f, h ∈ CuspFormsChar k 𝔫 ψ → ∃ w ∈ Submodule.span ℂ (Set.range fun j : Fin ((narrowRayModulus 𝔫).exponent 𝔭 - (narrowRayModulus 𝔪).exponent 𝔭 + 1) ↦ levelRaise k (primeIdeal0 𝔭 ^ (j : ℕ)) g), T w = h := by
  classical
  let r := (narrowRayModulus 𝔫).exponent 𝔭 - (narrowRayModulus 𝔪).exponent 𝔭; let 𝔫₀ := 𝔪 * primeIdeal0 𝔭 ^ r
  have h𝔭₀ : 𝔭.asIdeal ∣ 𝔫₀.1 := prime_dvd_mul_pow_sub h𝔭; have hdiv₀ : 𝔪.1 ∣ 𝔫₀.1 := dvd_mul_right _ _
  let ψ₀ : NarrowRayClassGroup 𝔫₀ →* ℂˣ := χ₀.comp (narrowClassMap hdiv₀)
  have hv₀_char : v₀ ∈ CuspFormsChar k 𝔫₀ ψ₀ := (Submodule.span_le.mpr <| by
    rintro _ ⟨j, rfl⟩; exact levelRaise_mem_CuspFormsChar_of_dvd hdiv₀ (𝔡 := primeIdeal0 𝔭 ^ (j : ℕ)) (by simpa only [𝔫₀, r, Submonoid.coe_mul, SubmonoidClass.coe_pow] using mul_dvd_mul_left 𝔪.1 (pow_dvd_pow (primeIdeal0 𝔭).1 (Nat.lt_succ_iff.mp j.2))) rfl hg.1) hv₀_mem
  have hv₀_old : v₀ ∈ oldSpanOfNewform k 𝔫₀ 𝔪 g := (Submodule.span_le.mpr <| by
    rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨primeIdeal0 𝔭 ^ (j : ℕ), by simpa only [𝔫₀, r, Submonoid.coe_mul, SubmonoidClass.coe_pow] using mul_dvd_mul_left 𝔪.1 (pow_dvd_pow (primeIdeal0 𝔭).1 (Nat.lt_succ_iff.mp j.2)), rfl⟩) hv₀_mem
  have hv₀_cusp := CuspFormsChar_le_CuspForms k 𝔫₀ ψ₀ hv₀_char
  intro h hh_sub hh_char
  obtain ⟨u, hu_sub, hu_eq⟩ : ∃ u ∈ localSubrep 𝔭 v₀, T u = h := by
    clear hh_char; induction hh_sub using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨x, rfl⟩; exact ⟨_, Submodule.subset_span ⟨x, rfl⟩, by dsimp only; rw [hT_comm, hTv₀]⟩
    | zero => exact ⟨0, (localSubrep 𝔭 v₀).zero_mem, map_zero T⟩
    | add _ _ _ _ h1 h2 => rcases h1 with ⟨u₁, hu₁, rfl⟩; rcases h2 with ⟨u₂, hu₂, rfl⟩; exact ⟨u₁ + u₂, (localSubrep 𝔭 v₀).add_mem hu₁ hu₂, map_add T u₁ u₂⟩
    | smul a _ _ h1 => rcases h1 with ⟨u₁, hu₁, rfl⟩; exact ⟨a • u₁, (localSubrep 𝔭 v₀).smul_mem a hu₁, map_smul T a u₁⟩
  obtain ⟨m, hm, hfix⟩ := exists_localPrincipalCong_fixed 𝔭 hv₀_cusp hu_sub; let u' := localBorelAvg 𝔭 m u
  obtain ⟨instB1⟩ : Nonempty (Fintype (localB1 𝔭 ⧸ localB1Cong 𝔭 m)) := ⟨@Fintype.ofFinite _ (finite_localB1_quot (F := F) 𝔭 m)⟩
  have hu'_sub : u' ∈ localSubrep 𝔭 v₀ := by
    simp only [u', localBorelAvg, LinearMap.smul_apply, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ ↦ rightTranslate_mem_localSubrep 𝔭 v₀ _ hu_sub)
  have hTu' : T u' = h := (by
    simp only [u', localBorelAvg, LinearMap.smul_apply, finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_smul, map_sum]
    congr 1; exact Finset.sum_congr rfl fun q _ ↦ (hT_comm _ _).trans (by rw [hu_eq]) : T u' = localBorelAvg 𝔭 m h).trans
    (localBorelAvg_eq_self_of_mem_cuspForms m ⟨ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd (dvd_mul_right _ _))) (CuspFormsChar_le_CuspForms k 𝔫 ψ hh_char).1, hh_char.2⟩)
  let 𝔫₀' := 𝔫₀ * primeIdeal0 𝔭 ^ m; have hdiv₀m : 𝔪.1 ∣ 𝔫₀'.1 := dvd_trans hdiv₀ (dvd_mul_right _ _)
  have hu'_char' : u' ∈ CuspFormsChar k 𝔫₀' (χ₀.comp (narrowClassMap hdiv₀m)) := by
    have hcomp : ψ₀.comp (narrowClassMap (dvd_mul_right 𝔫₀.1 (primeIdeal0 𝔭 ^ m).1)) = χ₀.comp (narrowClassMap hdiv₀m) := by
      dsimp only [ψ₀]; rw [MonoidHom.comp_assoc]; congr 1; exact classMap_comp_classMap _ _
    rw [← hcomp]; exact localBorelAvg_mem_cuspFormsChar h𝔭₀ hv₀_char hm hu_sub hfix
  have hu'_heig : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫₀'.1 → heckeT k 𝔫₀' (primeIdeal0 v) u' = (qExp P k g).coeff (primeIdeal0 v) • u' :=
    fun v hv ↦ goodHecke_of_mem_localSubrep (dvd_mul_right 𝔫₀.1 _) hv₀_cusp (fun v hv' ↦ heckeT_eq_smul_of_mem_oldSpanOfNewform P (by omega)
      hdiv₀ rfl hg (fun hd ↦ hv' (dvd_trans hd (dvd_mul_right _ _))) hv₀_old) hu'_sub (CuspFormsChar_le_CuspForms k 𝔫₀' _ hu'_char') v hv fun hvp ↦ hv (dvd_trans (hvp ▸ h𝔭₀) (dvd_mul_right _ _))
  obtain ⟨b, hb_eq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (oldSpanOfNewform_primePow_le 𝔭 (r + m) (by simp [𝔫₀', 𝔫₀, pow_add, mul_assoc]) g (hchar_mem hdiv₀m hu'_char' hu'_heig))
  have hu'_sum : (∑ j : Fin (r + m + 1), b j • levelRaise k (primeIdeal0 𝔭 ^ (j : ℕ)) g) = u' := by simpa [Finsupp.sum_fintype] using hb_eq
  let e_fin : Fin (r + 1) ⊕ Fin m ≃ Fin (r + m + 1) :=
    { toFun := Sum.elim (fun j ↦ ⟨j.1, by omega⟩) (fun j ↦ ⟨r + 1 + j.1, by omega⟩)
      invFun := fun j ↦ if hj : j.1 < r + 1 then Sum.inl ⟨j.1, hj⟩ else Sum.inr ⟨j.1 - (r + 1), by omega⟩
      left_inv := fun x ↦ by cases x with | inl j => simp [j.isLt] | inr j => simp [show ¬ r + 1 + j.1 < r + 1 by omega]
      right_inv := fun j ↦ by dsimp only; split_ifs with hj; exact Fin.ext rfl; simp only [Sum.elim_inr]; exact Fin.ext (by dsimp; omega) }
  let u_low := ∑ j : Fin (r + 1), b (e_fin (Sum.inl j)) • levelRaise k (primeIdeal0 𝔭 ^ (j : ℕ)) g
  let u_high := ∑ j : Fin m, b (e_fin (Sum.inr j)) • levelRaise k (primeIdeal0 𝔭 ^ (r + 1 + j.1)) g
  have hu'_split : u' = u_low + u_high := by
    rw [← hu'_sum, ← Fintype.sum_equiv e_fin (fun x ↦ b (e_fin x) • levelRaise k (primeIdeal0 𝔭 ^ (e_fin x : ℕ)) g) _ (fun _ ↦ rfl), Fintype.sum_sum_type]; rfl
  have h_old : h ∈ oldSpanOfNewform k 𝔫 𝔪 g := hchar_mem hdiv (hψ ▸ hh_char) fun v hv ↦
    goodHecke_of_mem_localSubrep (dvd_refl 𝔫.1) (CuspFormsChar_le_CuspForms k 𝔫 ψ hf)
      (fun v hv' ↦ heckeT_eq_smul_of_mem_oldSpanOfNewform P (by omega) hdiv hψ.symm hg hv' hf_old)
      hh_sub (CuspFormsChar_le_CuspForms k 𝔫 ψ hh_char) v hv fun hvp ↦ hv (hvp ▸ h𝔭)
  have hT_high_old : T u_high ∈ oldSpanOfNewform k 𝔫 𝔪 g := by
    have hlow : T u_low ∈ oldSpanOfNewform k 𝔫 𝔪 g := by
      simp only [u_low, hT_def, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ ?_)
      rw [levelRaiseAway_eq_levelRaise d.2.1 (levelRaise_mem (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hg.1).1).1.1.2,
        ← levelRaise_mul_of_mem (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hg.1).1]
      exact Submodule.subset_span ⟨d.1 * primeIdeal0 𝔭 ^ (j : ℕ), mul_away_prime_pow_dvd hdiv d.2.1 d.2.2 (Nat.lt_succ_iff.mp j.2), rfl⟩
    rw [show T u_high = h - T u_low by rw [← hTu', hu'_split, map_add]; abel]; exact (oldSpanOfNewform k 𝔫 𝔪 g).sub_mem h_old hlow
  obtain ⟨h_away, hh_away_mem, hh_away_sum⟩ := oldSpanOfNewform_away_decomp 𝔭 (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hg.1).1 hT_high_old
  choose a ha_sum using fun d ↦ Finsupp.mem_span_range_iff_exists_finsupp.mp (hh_away_mem d)
  let 𝔫' := 𝔫 * primeIdeal0 𝔭 ^ m; have hdiv_nm : 𝔪.1 ∣ 𝔫'.1 := dvd_trans hdiv (dvd_mul_right _ _)
  let D := {d : (Ideal (𝓞 F))⁰ // ¬ 𝔭.asIdeal ∣ d.1 ∧ (𝔪 * d).1 ∣ 𝔫.1}
  have hdvd_nm : ∀ p : D × Fin (r + m + 1), (𝔪 * (p.1.1 * primeIdeal0 𝔭 ^ (p.2 : ℕ))).1 ∣ 𝔫'.1 := fun p ↦
    mul_away_prime_pow_dvd hdiv_nm p.1.2.1 (dvd_trans p.1.2.2 (dvd_mul_right _ _))
      (by have := exponent_le_of_dvd hdiv 𝔭; rw [exponent_mul, exponent_prime_pow]; have := p.2.isLt; omega)
  have hlin_sum := ((linearIndependent_levelRaise P hk hdiv_nm hg).comp
    (fun p : D × Fin (r + m + 1) ↦ ⟨p.1.1 * primeIdeal0 𝔭 ^ (p.2 : ℕ), hdvd_nm p⟩) (away_mul_pow_inj 𝔭 hdvd_nm)).comp
    (Prod.map id e_fin) (Function.Injective.prodMap Function.injective_id e_fin.injective)
  let coeff : D × (Fin (r + 1) ⊕ Fin m) → ℂ := fun p ↦ Sum.elim (fun j ↦ -a p.1 j) (fun j ↦ c p.1 * b (e_fin (Sum.inr j))) p.2
  have hsum_zero : ∑ p : D × (Fin (r + 1) ⊕ Fin m), coeff p • levelRaise k (p.1.1 * primeIdeal0 𝔭 ^ (e_fin p.2 : ℕ)) g = 0 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, coeff, Sum.elim_inl, Sum.elim_inr]
    have h1 : (∑ d : D, ∑ j : Fin (r + 1), (-a d j) • levelRaise k (d.1 * primeIdeal0 𝔭 ^ (e_fin (Sum.inl j) : ℕ)) g) = -T u_high := by
      rw [hh_away_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← ha_sum d, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), map_sum]; simp only [neg_smul, Finset.sum_neg_distrib]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, levelRaiseAway_eq_levelRaise d.2.1 (levelRaise_mem (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hg.1).1).1.1.2,
        ← levelRaise_mul_of_mem (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hg.1).1]; rfl
    have h2 : (∑ d : D, ∑ j : Fin m, (c d * b (e_fin (Sum.inr j))) • levelRaise k (d.1 * primeIdeal0 𝔭 ^ (e_fin (Sum.inr j) : ℕ)) g) = T u_high := by
      simp only [u_high, hT_def, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [levelRaiseAway_eq_levelRaise d.2.1 (levelRaise_mem (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hg.1).1).1.1.2,
        ← levelRaise_mul_of_mem (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hg.1).1, smul_smul, mul_comm (b _)]; rfl
    rw [Finset.sum_add_distrib, h1, h2, neg_add_cancel]
  obtain ⟨d₁, hd₁_ne⟩ := hc_ne
  have hu_high0 : u_high = 0 := Finset.sum_eq_zero fun j _ ↦ by
    rw [(mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin_sum coeff hsum_zero (d₁, Sum.inr j))).resolve_left hd₁_ne, zero_smul]
  exact ⟨u_low, Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), by rw [← hTu', hu'_split, hu_high0, add_zero]⟩

/-- Factors a nonzero good-Hecke + `U_𝔭` eigenform `f ∈ CuspFormsChar k 𝔫 ψ` as `f = T v₀` through
an away-from-`𝔭` level-raising operator `T` applied to the `𝔭`-power oldspan `M_𝔭` of a unique
normalized newform `g` of level `𝔪 ∣ 𝔫`. -/
theorem exists_local_newform_decomp (P : PolarizationData F)
    {k : ℤ} (hk : 3 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰} {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1) {α : ℂˣ}
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 ψ) (hf0 : f ≠ 0)
    (heig : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      ∃ a : ℂ, heckeT k 𝔫 (primeIdeal0 v) f = a • f)
    (hU : heckeU k 𝔫 (primeIdeal0 𝔭) f =
      ((α : ℂ) * (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) • f) :
    let lam : ℂ := (α : ℂ) * (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)
    ∃ (𝔪 : (Ideal (𝓞 F))⁰) (hdiv : 𝔪.1 ∣ 𝔫.1) (χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ)
      (g : AdelicFn F) (T : AdelicFn F →ₗ[ℂ] AdelicFn F) (v₀ : AdelicFn F),
      let r := (narrowRayModulus 𝔫).exponent 𝔭 - (narrowRayModulus 𝔪).exponent 𝔭
      let 𝔫₀ := 𝔪 * primeIdeal0 𝔭 ^ r
      let M_𝔭 : Submodule ℂ (AdelicFn F) :=
        Submodule.span ℂ (Set.range fun j : Fin (r + 1) ↦ levelRaise k (primeIdeal0 𝔭 ^ (j : ℕ)) g)
      IsNormalizedNewform P k 𝔪 χ₀ g ∧ ψ = χ₀.comp (narrowClassMap hdiv) ∧
      T v₀ = f ∧ v₀ ∈ M_𝔭 ∧ heckeU k 𝔫₀ (primeIdeal0 𝔭) v₀ = lam • v₀ ∧
      LinearIndependent ℂ (fun j : Fin (r + 1) ↦ levelRaise k (primeIdeal0 𝔭 ^ (j : ℕ)) g) ∧
      Function.Injective (T.domRestrict M_𝔭) ∧
      (∀ (x : GL (Fin 2) (New.LocField 𝔭)) (w : AdelicFn F),
        T (rightTranslate (singlePlaceGL 𝔭 x) w) = rightTranslate (singlePlaceGL 𝔭 x) (T w)) ∧
      (∀ w ∈ M_𝔭, T w ∈ CuspFormsChar k 𝔫 ψ ∧
        T (heckeU k 𝔫₀ (primeIdeal0 𝔭) w) = heckeU k 𝔫 (primeIdeal0 𝔭) (T w)) ∧
      (∀ h ∈ localSubrep 𝔭 f, h ∈ CuspFormsChar k 𝔫 ψ → ∃ w ∈ M_𝔭, T w = h) := by
  classical
  intro lam
  obtain ⟨𝔪, hdiv, χ₀, g, hg, hψ, hf_old, hchar_mem⟩ := mem_oldSpanOfNewform_of_goodHecke P (by omega) hf hf0 heig
  let r := (narrowRayModulus 𝔫).exponent 𝔭 - (narrowRayModulus 𝔪).exponent 𝔭; let 𝔫₀ := 𝔪 * primeIdeal0 𝔭 ^ r
  let M_𝔭 := Submodule.span ℂ (Set.range fun j : Fin (r + 1) ↦ levelRaise k (primeIdeal0 𝔭 ^ (j : ℕ)) g)
  have h𝔭₀ : 𝔭.asIdeal ∣ 𝔫₀.1 := prime_dvd_mul_pow_sub h𝔭; have hdiv₀ : 𝔪.1 ∣ 𝔫₀.1 := dvd_mul_right _ _
  have hndvd_one : ¬ 𝔭.asIdeal ∣ (1 : (Ideal (𝓞 F))⁰).1 := fun hd ↦ 𝔭.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd (by simpa using hd)))
  have hdiv_n₀n : 𝔫₀.1 ∣ 𝔫.1 := by simpa [𝔫₀] using mul_away_prime_pow_dvd hdiv hndvd_one (by simpa using hdiv) (le_refl r)
  let ψ₀ : NarrowRayClassGroup 𝔫₀ →* ℂˣ := χ₀.comp (narrowClassMap hdiv₀)
  have hM_sub_cusp : ∀ w ∈ M_𝔭, w ∈ CuspFormsChar k 𝔫₀ ψ₀ := fun w hw ↦ (Submodule.span_le.mpr <| by
    rintro _ ⟨j, rfl⟩; exact levelRaise_mem_CuspFormsChar_of_dvd hdiv₀ (𝔡 := primeIdeal0 𝔭 ^ (j : ℕ)) (by simpa only [𝔫₀, r, Submonoid.coe_mul, SubmonoidClass.coe_pow] using mul_dvd_mul_left 𝔪.1 (pow_dvd_pow (primeIdeal0 𝔭).1 (Nat.lt_succ_iff.mp j.2))) rfl hg.1) hw
  let D := {d : (Ideal (𝓞 F))⁰ // ¬ 𝔭.asIdeal ∣ d.1 ∧ (𝔪 * d).1 ∣ 𝔫.1}
  obtain ⟨instD⟩ : Nonempty (Fintype D) := ⟨@Fintype.ofFinite _ (finite_away_dvd 𝔫 𝔪 𝔭)⟩
  have hlin_prod : LinearIndependent ℂ (fun p : D × Fin (r + 1) ↦ levelRaise k (p.1.1 * primeIdeal0 𝔭 ^ (p.2 : ℕ)) g) :=
    (linearIndependent_levelRaise P (by omega) hdiv hg).comp (fun p : D × Fin (r + 1) ↦ ⟨p.1.1 * primeIdeal0 𝔭 ^ (p.2 : ℕ),
      mul_away_prime_pow_dvd hdiv p.1.2.1 p.1.2.2 (Nat.lt_succ_iff.mp p.2.2)⟩) (away_mul_pow_inj 𝔭 fun p ↦ mul_away_prime_pow_dvd hdiv p.1.2.1 p.1.2.2 (Nat.lt_succ_iff.mp p.2.2))
  have hlin_M : LinearIndependent ℂ (fun j : Fin (r + 1) ↦ levelRaise k (primeIdeal0 𝔭 ^ (j : ℕ)) g) :=
    (linearIndependent_levelRaise P (by omega) hdiv hg).comp (fun j : Fin (r + 1) ↦ ⟨primeIdeal0 𝔭 ^ (j : ℕ), dvd_trans
      (by simpa only [𝔫₀, Submonoid.coe_mul, SubmonoidClass.coe_pow] using mul_dvd_mul_left 𝔪.1 (pow_dvd_pow (primeIdeal0 𝔭).1 (Nat.lt_succ_iff.mp j.2))) hdiv_n₀n⟩)
      fun j₁ j₂ h ↦ Fin.ext <| by simpa [exponent_prime_pow] using congrArg (fun x ↦ (narrowRayModulus x.1).exponent 𝔭) h
  have haway_M : ∀ (d : D) (w : AdelicFn F), w ∈ CuspFormsChar k 𝔫₀ ψ₀ → levelRaiseAway k 𝔭 d.1 w = levelRaise k d.1 w :=
    fun d w hw ↦ levelRaiseAway_eq_levelRaise d.2.1 (CuspFormsChar_le_CuspForms k 𝔫₀ ψ₀ hw).1.1.1.2
  have haway_U : ∀ (d : D) {w : AdelicFn F}, w ∈ CuspFormsChar k 𝔫₀ ψ₀ →
      heckeU k 𝔫 (primeIdeal0 𝔭) (levelRaiseAway k 𝔭 d.1 w) = levelRaiseAway k 𝔭 d.1 (heckeU k 𝔫₀ (primeIdeal0 𝔭) w) := fun d {w} hw ↦ by
    have hn₀d : (𝔫₀ * d.1).1 ∣ 𝔫.1 := by simpa [𝔫₀, Submonoid.coe_mul, mul_assoc, mul_comm d.1 (primeIdeal0 𝔭 ^ r)] using mul_away_prime_pow_dvd hdiv d.2.1 d.2.2 (le_refl r)
    rw [haway_M d w hw, heckeU_levelRaise_coprime_of_dvd (by omega) h𝔭 h𝔭₀ d.2.1 hn₀d hw]; exact (haway_M d _ (heckeU_mem_CuspFormsChar hw)).symm
  obtain ⟨f_away, hf_away_mem, hf_eq_sum⟩ := oldSpanOfNewform_away_decomp 𝔭 (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hg.1).1 hf_old
  have hM_props := heckeU_M_props P (by omega) hg 𝔭 r h𝔭₀
  have hlam0 : lam ≠ 0 := mul_ne_zero (Units.ne_zero α) (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (New.FinPlace.q_pos 𝔭)) _).ne')
  have haway_zero : ∀ u : D → AdelicFn F, (∀ d, u d ∈ M_𝔭) → (∑ d : D, levelRaiseAway k 𝔭 d.1 (u d)) = 0 → ∀ d, u d = 0 := fun u hu hsum0 ↦ by
    choose coeff hcoeff using fun d ↦ Finsupp.mem_span_range_iff_exists_finsupp.mp (hu d)
    have hsum_P : ∑ p : D × Fin (r + 1), coeff p.1 p.2 • levelRaise k (p.1.1 * primeIdeal0 𝔭 ^ (p.2 : ℕ)) g = 0 := by
      rw [← hsum0, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← hcoeff d, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, haway_M d _ (hM_sub_cusp _ (Submodule.subset_span ⟨j, rfl⟩)), ← levelRaise_mul_of_mem (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hg.1).1]
    have hzero := (Fintype.linearIndependent_iff.mp hlin_prod) _ hsum_P
    intro d; rw [← hcoeff d, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; exact Finset.sum_eq_zero fun j _ ↦ by rw [hzero (d, j), zero_smul]
  have hf_away_eig : ∀ d : D, heckeU k 𝔫₀ (primeIdeal0 𝔭) (f_away d) = lam • f_away d := fun d ↦ by
    refine sub_eq_zero.mp (haway_zero (fun d ↦ heckeU k 𝔫₀ (primeIdeal0 𝔭) (f_away d) - lam • f_away d)
      (fun d ↦ M_𝔭.sub_mem (hM_props.1 _ (hf_away_mem d)) (M_𝔭.smul_mem lam (hf_away_mem d))) ?_ d)
    have h1 : heckeU k 𝔫 (primeIdeal0 𝔭) f - lam • f = 0 := by rw [hU, sub_self]
    rw [← h1, hf_eq_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [map_sub, map_smul, haway_U d (hM_sub_cusp _ (hf_away_mem d))]
  obtain ⟨d₀, hd₀_ne⟩ : ∃ d₀ : D, f_away d₀ ≠ 0 := by
    by_contra hall; push Not at hall; apply hf0; rw [hf_eq_sum]; exact Finset.sum_eq_zero fun d _ ↦ by rw [hall d, map_zero]
  obtain ⟨v₀, hv₀_def⟩ : ∃ v₀, v₀ = f_away d₀ := ⟨_, rfl⟩
  choose c hc using fun d : D ↦ hM_props.2 lam hlam0 v₀ (f_away d) (hv₀_def ▸ hf_away_mem d₀)
    (hf_away_mem d) (hv₀_def ▸ hf_away_eig d₀) (hf_away_eig d) (hv₀_def ▸ hd₀_ne)
  obtain ⟨T, hT_def⟩ : ∃ T : AdelicFn F →ₗ[ℂ] AdelicFn F, T = ∑ d : D, c d • levelRaiseAway k 𝔭 d.1 := ⟨_, rfl⟩
  have hT_v₀ : T v₀ = f := by rw [hf_eq_sum, hT_def]; simp only [LinearMap.sum_apply, LinearMap.smul_apply]; exact Finset.sum_congr rfl fun d _ ↦ by rw [← map_smul, ← hc d]
  have hT_comm : ∀ (x : GL (Fin 2) (New.LocField 𝔭)) (w : AdelicFn F), T (rightTranslate (singlePlaceGL 𝔭 x) w) = rightTranslate (singlePlaceGL 𝔭 x) (T w) := fun x w ↦ by
    rw [hT_def]; simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]; exact Finset.sum_congr rfl fun d _ ↦ congrArg (c d • ·) (levelRaiseAway_comm_singlePlace k 𝔭 d.1 x w)
  obtain ⟨d₁, hd₁_ne⟩ : ∃ d₁ : D, c d₁ ≠ 0 := by
    by_contra hall; push Not at hall; apply hf0; rw [← hT_v₀, hT_def]; simp only [LinearMap.sum_apply, LinearMap.smul_apply]; exact Finset.sum_eq_zero fun d _ ↦ by rw [hall d, zero_smul]
  have hT_inj : Function.Injective (T.domRestrict M_𝔭) := by
    rw [injective_iff_map_eq_zero]; rintro ⟨w, hw⟩ hTw; apply Subtype.ext
    refine (smul_eq_zero.mp (haway_zero (fun d ↦ c d • w) (fun d ↦ M_𝔭.smul_mem _ hw) ?_ d₁)).resolve_left hd₁_ne
    rw [← hTw, LinearMap.domRestrict_apply, hT_def]; simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_smul]
  have hT_M_props : ∀ w ∈ M_𝔭, T w ∈ CuspFormsChar k 𝔫 ψ ∧ T (heckeU k 𝔫₀ (primeIdeal0 𝔭) w) = heckeU k 𝔫 (primeIdeal0 𝔭) (T w) := fun w hw ↦ by
    have hw_char := hM_sub_cusp w hw
    have hψ₀ : ψ₀.comp (narrowClassMap hdiv_n₀n) = ψ := by rw [hψ]; dsimp only [ψ₀]; rw [MonoidHom.comp_assoc]; congr 1; exact classMap_comp_classMap _ _
    refine ⟨?_, by rw [hT_def]; simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]; exact Finset.sum_congr rfl fun d _ ↦ congrArg (c d • ·) (haway_U d hw_char).symm⟩
    rw [hT_def]; simp only [LinearMap.sum_apply, LinearMap.smul_apply]; refine (CuspFormsChar k 𝔫 ψ).sum_mem fun d _ ↦ (CuspFormsChar k 𝔫 ψ).smul_mem _ ?_
    rw [haway_M d w hw_char]; exact levelRaise_mem_CuspFormsChar_of_dvd hdiv_n₀n
      (by simpa [𝔫₀, Submonoid.coe_mul, mul_assoc, (mul_comm d.1 (primeIdeal0 𝔭 ^ r))] using mul_away_prime_pow_dvd hdiv d.2.1 d.2.2 (le_refl r)) hψ₀ hw_char
  exact ⟨𝔪, hdiv, χ₀, g, T, v₀, hg, hψ, hT_v₀, hv₀_def ▸ hf_away_mem d₀, hv₀_def ▸ hf_away_eig d₀, hlin_M, hT_inj,
    hT_comm, hT_M_props, localSubrep_surj P (by omega) hdiv hψ h𝔭 hg hf hf_old hchar_mem c ⟨d₁, hd₁_ne⟩ hT_def (hv₀_def ▸ hf_away_mem d₀) hT_v₀ hT_comm⟩

/-- One-dimensionality of the `U_𝔭`-eigenspace inside `localSubrep 𝔭 f ⊓ CuspFormsChar k 𝔫 ψ`. -/
theorem heckeU_eigenspace_eq_span_self
    {k : ℤ} (hk : 3 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰} {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1) {α : ℂˣ}
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 ψ) (hf0 : f ≠ 0)
    (heig : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      ∃ a : ℂ, heckeT k 𝔫 (primeIdeal0 v) f = a • f)
    (hU : heckeU k 𝔫 (primeIdeal0 𝔭) f =
      ((α : ℂ) * (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) • f)
    {h : AdelicFn F} (hh_sub : h ∈ localSubrep 𝔭 f) (hh_char : h ∈ CuspFormsChar k 𝔫 ψ)
    (hhU : heckeU k 𝔫 (primeIdeal0 𝔭) h =
      ((α : ℂ) * (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) • h) :
    ∃ c : ℂ, h = c • f := by
  let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  obtain ⟨𝔪, hdiv, χ₀, g, T, v₀, hg, -, hTv₀, hv₀_mem, hv₀U, -, hT_inj, -, hT_M, hT_surj⟩ := exists_local_newform_decomp P hk h𝔭 hf hf0 heig hU
  set r := (narrowRayModulus 𝔫).exponent 𝔭 - (narrowRayModulus 𝔪).exponent 𝔭; set 𝔫₀ := 𝔪 * primeIdeal0 𝔭 ^ r
  set M_𝔭 := Submodule.span ℂ (Set.range fun j : Fin (r + 1) ↦ levelRaise k (primeIdeal0 𝔭 ^ (j : ℕ)) g)
  set lam : ℂ := (α : ℂ) * (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)
  have hM_props := heckeU_M_props P (by omega) hg 𝔭 r (prime_dvd_mul_pow_sub h𝔭)
  have hlam0 : lam ≠ 0 := mul_ne_zero (Units.ne_zero α) (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (New.FinPlace.q_pos 𝔭)) _).ne')
  obtain ⟨w, hw_mem, hw_eq⟩ := hT_surj h hh_sub hh_char
  have hwU_eq : heckeU k 𝔫₀ (primeIdeal0 𝔭) w = lam • w := congrArg Subtype.val
    (hT_inj (show (T.domRestrict M_𝔭) ⟨heckeU k 𝔫₀ (primeIdeal0 𝔭) w, hM_props.1 w hw_mem⟩ = (T.domRestrict M_𝔭) ⟨lam • w, M_𝔭.smul_mem lam hw_mem⟩ from by
      change T (heckeU k 𝔫₀ (primeIdeal0 𝔭) w) = T (lam • w); rw [(hT_M w hw_mem).2, hw_eq, hhU, map_smul, hw_eq]))
  obtain ⟨c, hc⟩ := hM_props.2 lam hlam0 v₀ w hv₀_mem hw_mem hv₀U hwU_eq fun h0 ↦ hf0 (by rw [← hTv₀, h0, map_zero])
  exact ⟨c, by rw [← hw_eq, hc, map_smul, hTv₀]⟩

end Lib.HilbertModularForms