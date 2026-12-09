module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Curve Slicing & Primitive Fiber Separators (`ExtAffineCurve`)

Reduces a nonzero element vanishing at `χ₀ : A →ₐ[ℂ] ℂ` on a finite-type `ℂ`-domain `A` to a
1-dimensional curve quotient `B = A ⧸ 𝔮`, extracts a finite Noether parameter `φ : ℂ[X] ↪ B`
with `χ₀ (φ X) = 0`, and produces a fiber separator `h ∈ B` (`χ₀ h = 1`, `h ∈ 𝔐` for all
other `𝔐 ⊇ (φ X)`) such that every `b ∈ B` lies in `(ℂ[X])[h]` up to a nonzero denominator
`φ d ∈ φ(ℂ[X])`.
-/

@[expose] public section

noncomputable section
open Ideal Polynomial TauCeti
open scoped Classical
namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge
section AffineCurve

lemma exists_curve_prime_le_aux.{u} (n : ℕ) :
    ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A],
      ringKrullDim A = (n + 1 : ℕ) →
      ∀ (g : A), g ≠ 0 → ∀ (χ₀ : A →ₐ[ℂ] ℂ), χ₀ g = 0 →
        ∃ 𝔮 : Ideal A, 𝔮.IsPrime ∧ 𝔮 ≤ RingHom.ker χ₀ ∧ g ∉ 𝔮 ∧ ringKrullDim (A ⧸ 𝔮) = 1 := by
  induction n with
  | zero =>
    intro A _ _ _ _ hdim g hg χ₀ _
    refine ⟨⊥, Ideal.isPrime_bot, bot_le, ?_, ?_⟩
    · simpa [Ideal.mem_bot] using hg
    · rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)]; simpa using hdim
  | succ k ih =>
    intro A _ _ _ _ hdim g hg χ₀ hχg
    have hnoeth : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
    let 𝔪₀ : Ideal A := RingHom.ker χ₀
    have hmax : 𝔪₀.IsMaximal := RingHom.ker_isMaximal_of_surjective χ₀
      fun c ↦ ⟨algebraMap ℂ A c, χ₀.commutes c⟩
    let S : Set (Ideal A) := (Ideal.span {g}).minimalPrimes
    have hS_fin : S.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing A (Ideal.span {g})
    have hS_ne : S.Nonempty := Ideal.exists_minimalPrimes_le (Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr (show g ∈ 𝔪₀ from hχg))) |>.imp fun p hp ↦ hp.1
    have hg_min : ∀ q ∈ minimalPrimes A, g ∉ q := fun q hq ↦ by
      rw [IsDomain.minimalPrimes_eq_singleton_bot] at hq; rw [hq, Ideal.mem_bot]; exact hg
    have hnot_le : ¬ (𝔪₀ : Set A) ⊆ ⋃ p ∈ S, (p : Set A) := by
      intro hsub
      obtain ⟨p, hpS, hmp⟩ := (Ideal.subset_union_prime_finite hS_fin ⊥ ⊥
        fun p hp _ _ ↦ hp.1.1).mp hsub
      have hpeq : p = 𝔪₀ := (hmax.eq_of_le hpS.1.1.ne_top hmp).symm
      have hp_ht : p.height = 1 := Ideal.height_eq_one_of_mem_minimalPrimes_span_singleton hg_min hpS
      have hm_ht : (𝔪₀.height : WithBot ℕ∞) = (k + 2 : ℕ) := by rw [TauCeti.height_eq_ringKrullDim_of_isMaximal ℂ 𝔪₀, hdim]
      rw [← hpeq, hp_ht] at hm_ht; exact absurd (Nat.cast_injective (WithBot.coe_injective hm_ht)) (by omega)
    obtain ⟨y, hy_mem, hy_not⟩ := Set.not_subset.mp hnot_le
    simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop, not_exists, not_and] at hy_not
    have hy_ne : y ≠ 0 := by rintro rfl; obtain ⟨p, hp⟩ := hS_ne; exact hy_not p hp (Ideal.zero_mem p)
    have hy_min : ∀ q ∈ minimalPrimes A, y ∉ q := fun q hq ↦ by
      rw [IsDomain.minimalPrimes_eq_singleton_bot] at hq; rw [hq, Ideal.mem_bot]; exact hy_ne
    obtain ⟨p₀, hp₀_min, hp₀_le⟩ := Ideal.exists_minimalPrimes_le
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hy_mem))
    have hp₀_prime : p₀.IsPrime := hp₀_min.1.1
    have hp₀_ht : p₀.height = 1 := Ideal.height_eq_one_of_mem_minimalPrimes_span_singleton hy_min hp₀_min
    have hg_not : g ∉ p₀ := by
      intro hgp
      have hp₀_mem_S : p₀ ∈ S := ⟨⟨hp₀_prime, Ideal.span_le.mpr
        (Set.singleton_subset_iff.mpr hgp)⟩, fun q ⟨hq_prime, hqg⟩ hqp₀ ↦ by
        by_contra hlt
        have hq_ne : q ≠ ⊥ := fun h0 ↦ hg (by
          have : g ∈ q := hqg (Ideal.subset_span (Set.mem_singleton g)); rwa [h0, Ideal.mem_bot] at this)
        have hlt' : (⊥ : Ideal A) < q := bot_lt_iff_ne_bot.mpr hq_ne
        have hqp₀' : q < p₀ := lt_of_le_of_ne hqp₀ (fun h ↦ hlt h.ge)
        have h2 : (2 : ℕ∞) ≤ p₀.height := by
          let l : LTSeries (PrimeSpectrum A) :=
            { length := 2
              toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨q, hq_prime⟩, ⟨p₀, hp₀_prime⟩]
              step := fun i ↦ by fin_cases i <;> assumption }
          have hle := Order.length_le_height (p := l) le_rfl
          rw [PrimeSpectrum.height_eq_orderHeight ⟨p₀, hp₀_prime⟩]
          exact le_trans (by simp [l]) hle
        rw [hp₀_ht] at h2; exact absurd h2 (by decide)⟩
      exact hy_not p₀ hp₀_mem_S (hp₀_min.1.2 (Ideal.subset_span (Set.mem_singleton y)))
    have hdim_quot : ringKrullDim (A ⧸ p₀) = (k + 1 : ℕ) := by
      have hform := Ideal.height_add_ringKrullDim_quotient_of_finiteType ℂ p₀
      rw [hp₀_ht, hdim] at hform
      change (1 : WithBot ℕ∞) + ringKrullDim (A ⧸ p₀) = ((k + 1 + 1 : ℕ) : WithBot ℕ∞) at hform
      rw [Nat.cast_add, Nat.cast_one] at hform
      cases hq : ringKrullDim (A ⧸ p₀) with
      | bot => rw [hq] at hform; cases hform
      | coe v =>
        rw [hq] at hform
        have hv : (1 : ℕ∞) + v = ((k + 1 : ℕ) : ℕ∞) + 1 := WithBot.coe_injective hform
        have hv' : v = ((k + 1 : ℕ) : ℕ∞) := by
          rw [add_comm] at hv; exact WithTop.add_right_cancel (WithTop.coe_ne_top : (1 : ℕ∞) ≠ ⊤) hv
        rw [hv']; norm_cast
    let π := Ideal.Quotient.mk p₀
    let χ₁ : (A ⧸ p₀) →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ p₀ χ₀ fun _ hx ↦ hp₀_le hx
    have hgq_ne : π g ≠ 0 := by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨𝔮', _, h𝔮'_le, hgq_not, hdim_q'⟩ := ih (A ⧸ p₀) hdim_quot (π g) hgq_ne χ₁ hχg
    refine ⟨𝔮'.comap π, Ideal.IsPrime.comap π, ?_, hgq_not, ?_⟩
    · intro x hx; show χ₀ x = 0; change χ₁ (π x) = 0; exact h𝔮'_le hx
    · have hle : p₀ ≤ 𝔮'.comap π := fun x hx ↦ by show π x ∈ 𝔮'; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact 𝔮'.zero_mem
      have hmap : (𝔮'.comap π).map π = 𝔮' := Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective 𝔮'
      rw [← hmap] at hdim_q'; rwa [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hle).symm]

lemma exists_dim_one_noether_param (B : Type*) [CommRing B] [IsDomain B]
    [Algebra ℂ B] [Algebra.FiniteType ℂ B] (hdim : ringKrullDim B = 1) (χ₀ : B →ₐ[ℂ] ℂ) :
    ∃ φ : ℂ[X] →ₐ[ℂ] B, Function.Injective φ ∧ φ.toRingHom.Finite ∧ χ₀ (φ X) = 0 := by
  obtain ⟨s, φ₀, hinj₀, hfin₀⟩ := exists_finite_inj_algHom_of_fg ℂ B
  have hdim_s : ringKrullDim B = (s : WithBot ℕ∞) := by
    have := ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial φ₀.toRingHom hinj₀ hfin₀.to_isIntegral
    simpa only [Nat.card_fin] using this
  rw [hdim] at hdim_s
  have hs1 : s = 1 := by exact_mod_cast WithBot.coe_injective hdim_s.symm
  subst hs1
  let c₀ : ℂ := χ₀ (φ₀ (MvPolynomial.X 0))
  let σ : ℂ[X] ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ := AlgEquiv.ofAlgHom
    (Polynomial.aeval (MvPolynomial.X 0 - MvPolynomial.C c₀))
    (MvPolynomial.aeval fun _ ↦ Polynomial.X + Polynomial.C c₀)
    (by ext i; rw [Fin.eq_zero i]; simp) (by ext; simp)
  refine ⟨φ₀.comp σ.toAlgHom, hinj₀.comp σ.injective, ?_, ?_⟩
  · exact RingHom.Finite.comp hfin₀ (RingEquiv.finite σ.toRingEquiv)
  · simp [σ, c₀]

private lemma finite_maxIdeals_containing (B : Type*) [CommRing B] [IsDomain B]
    [Algebra ℂ B] (φ : ℂ[X] →ₐ[ℂ] B) (hfin : φ.toRingHom.Finite) :
    {𝔐 : Ideal B | 𝔐.IsMaximal ∧ φ X ∈ 𝔐}.Finite := by
  let t : B := φ X
  let I_t : Ideal B := Ideal.span {t}
  have hfin_quot : FiniteDimensional ℂ (B ⧸ I_t) := by
    let _ := φ.toRingHom.toAlgebra
    have : Module.Finite ℂ[X] B := hfin
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℂ[X]) (M := B)
    refine Module.finite_def.mpr ⟨S.image (Ideal.Quotient.mk I_t), ?_⟩
    rw [eq_top_iff]; intro q _; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hb : b ∈ Submodule.span ℂ[X] (S : Set B) := hS ▸ Submodule.mem_top
    refine Submodule.span_induction (fun x hx ↦ Submodule.subset_span (Finset.mem_image_of_mem _ hx))
      (Submodule.zero_mem _) (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb) ?_ hb
    intro p x _ hx
    have hp_sub : p - Polynomial.C (p.eval 0) ∈ Ideal.span {Polynomial.X} := by
      rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_sub,
        Polynomial.coeff_C_zero, Polynomial.coeff_zero_eq_eval_zero, sub_self]
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hp_sub
    have hdiff : Ideal.Quotient.mk I_t (p • x) = p.eval 0 • Ideal.Quotient.mk I_t x := by
      have h1 : p • x = algebraMap ℂ B (p.eval 0) * x + φ q * t * x := by
        have hp' : p = algebraMap ℂ ℂ[X] (p.eval 0) + Polynomial.X * q := by
          change p = Polynomial.C (p.eval 0) + Polynomial.X * q; linear_combination hq
        change φ p * x = _
        conv_lhs => rw [hp', map_add, map_mul, φ.commutes]
        simp only [t]; ring
      rw [h1, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (I_t.mul_mem_right x
        (I_t.mul_mem_left (φ q) (Ideal.subset_span (Set.mem_singleton t)))), add_zero, map_mul]
      change algebraMap ℂ (B ⧸ I_t) (p.eval 0) * Ideal.Quotient.mk I_t x = _
      rw [← Algebra.smul_def]
    change Ideal.Quotient.mk I_t (p • x) ∈ _; rw [hdiff]; exact Submodule.smul_mem _ _ hx
  let π := Ideal.Quotient.mk I_t
  have himg : Set.InjOn (fun 𝔐 : Ideal B ↦ 𝔐.map π) {𝔐 : Ideal B | 𝔐.IsMaximal ∧ t ∈ 𝔐} := by
    intro 𝔐₁ h₁ 𝔐₂ h₂ heq
    have hle₁ : I_t ≤ 𝔐₁ := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h₁.2)
    have hle₂ : I_t ≤ 𝔐₂ := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h₂.2)
    have h1 := Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective 𝔐₁
    have h2 := Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective 𝔐₂
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_of_le_left hle₁] at h1
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_of_le_left hle₂] at h2
    dsimp only at heq; rw [← h1, heq, h2]
  have hnoeth_q : IsNoetherianRing (B ⧸ I_t) :=
    isNoetherian_of_tower ℂ (inferInstance : IsNoetherian ℂ (B ⧸ I_t))
  have hmax_of_prime : ∀ Q : Ideal (B ⧸ I_t), Q.IsPrime → Q.IsMaximal := fun Q hQp ↦ by
    have : IsDomain ((B ⧸ I_t) ⧸ Q) := Ideal.Quotient.isDomain Q
    have : FiniteDimensional ℂ ((B ⧸ I_t) ⧸ Q) := Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ ℂ Q).toLinearMap Ideal.Quotient.mk_surjective
    have : Algebra.IsIntegral ℂ ((B ⧸ I_t) ⧸ Q) := Algebra.IsIntegral.of_finite ℂ _
    exact Ideal.Quotient.maximal_of_isField Q (isField_of_isIntegral_of_isField' (Field.toIsField ℂ))
  have hsub : (fun 𝔐 : Ideal B ↦ 𝔐.map π) '' {𝔐 : Ideal B | 𝔐.IsMaximal ∧ t ∈ 𝔐} ⊆
      (⊥ : Ideal (B ⧸ I_t)).minimalPrimes := by
    rintro _ ⟨𝔐, h𝔐, rfl⟩
    have hle : I_t ≤ 𝔐 := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h𝔐.2)
    have htop : 𝔐.map π ≠ ⊤ := fun ht ↦ h𝔐.1.ne_top <| by
      have := Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective 𝔐
      rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_of_le_left hle] at this
      rw [← this]; change Ideal.comap π (𝔐.map π) = ⊤; rw [ht]; exact Ideal.comap_top
    have : 𝔐.IsPrime := h𝔐.1.isPrime
    have hprime : (𝔐.map π).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hle
    refine ⟨⟨hprime, bot_le⟩, fun Q ⟨hQp, _⟩ hQle ↦ ?_⟩
    exact ((hmax_of_prime Q hQp).eq_of_le htop hQle).ge
  exact Set.Finite.of_finite_image ((Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).subset hsub) himg

lemma exists_denom_mul_eq_of_isIntegral {R B : Type*} [CommRing R] [CommRing B]
    [IsDomain R] [IsDomain B] [IsIntegrallyClosed R] [Algebra R B] [FaithfulSMul R B]
    {b : B} (hb : b ≠ 0) (hint : IsIntegral R b) :
    ∃ (c : R) (u : B), c ≠ 0 ∧ b * u = algebraMap R B c := by
  let F0 := FractionRing R; let K := FractionRing B
  let _ : Algebra F0 K := FractionRing.liftAlgebra R K
  have : IsScalarTower R F0 K := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change algebraMap R K x = IsLocalization.lift _ (algebraMap R F0 x)
    exact (IsLocalization.lift_eq _ x).symm
  have : IsScalarTower R B K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let bK : K := algebraMap B K b
  have hbK : bK ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr hb
  have hintF : IsIntegral F0 bK := (hint.map (IsScalarTower.toAlgHom R B K)).tower_top
  have hP0 : (minpoly R b).coeff 0 ≠ 0 := fun h0 ↦ by
    have heq := minpoly.isIntegrallyClosed_eq_field_fractions F0 K hint
    have h0' : (minpoly F0 bK).coeff 0 = 0 := by rw [heq, Polynomial.coeff_map, h0, map_zero]
    exact minpoly.coeff_zero_ne_zero hintF hbK h0'
  let u : B := - ∑ i ∈ Finset.range (minpoly R b).natDegree,
    algebraMap R B ((minpoly R b).coeff (i + 1)) * b ^ i
  refine ⟨(minpoly R b).coeff 0, u, hP0, ?_⟩
  have h0 : Polynomial.aeval b (minpoly R b) = 0 := minpoly.aeval R b
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ', pow_zero, Algebra.smul_def, mul_one] at h0
  simp only [Algebra.smul_def] at h0
  have h1 : b * u = - ∑ i ∈ Finset.range (minpoly R b).natDegree,
      algebraMap R B ((minpoly R b).coeff (i + 1)) * b ^ (i + 1) := by
    simp only [u, mul_neg, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm, ← pow_succ']
  rw [h1]; linear_combination -h0

lemma exists_fiber_separator_primitive (B : Type*) [CommRing B] [IsDomain B]
    [Algebra ℂ B] (χ₀ : B →ₐ[ℂ] ℂ)
    (φ : ℂ[X] →ₐ[ℂ] B) (hinj : Function.Injective φ) (hfin : φ.toRingHom.Finite)
    (hχt : χ₀ (φ X) = 0) :
    ∃ h : B, χ₀ h = 1 ∧
      (∀ 𝔐 : Ideal B, 𝔐.IsMaximal → φ X ∈ 𝔐 → 𝔐 ≠ RingHom.ker χ₀ → h ∈ 𝔐) ∧
      (∀ b : B, ∃ (d : ℂ[X]) (Q : (ℂ[X])[X]), d ≠ 0 ∧ φ d * b = Q.eval₂ φ h) := by
  let t : B := φ X
  have hZ0_fin := finite_maxIdeals_containing B φ hfin
  let 𝔪₀ : Ideal B := RingHom.ker χ₀
  have h𝔪₀_mem : 𝔪₀ ∈ {𝔐 : Ideal B | 𝔐.IsMaximal ∧ t ∈ 𝔐} :=
    ⟨RingHom.ker_isMaximal_of_surjective χ₀ (fun c ↦ ⟨algebraMap ℂ B c, χ₀.commutes c⟩),
      by simpa [𝔪₀] using hχt⟩
  let S_max : Finset (Ideal B) := hZ0_fin.toFinset
  have hpair : Pairwise (fun a b : S_max ↦ IsCoprime (a : Ideal B) (b : Ideal B)) := fun a b hab ↦
    Ideal.isCoprime_iff_sup_eq.mpr <|
      (hZ0_fin.mem_toFinset.mp a.2).1.coprime_of_ne (hZ0_fin.mem_toFinset.mp b.2).1
        (fun heq ↦ hab (Subtype.ext heq))
  obtain ⟨h₀, hh₀⟩ := Ideal.exists_forall_sub_mem_ideal hpair
    (fun 𝔐 : S_max ↦ if (𝔐 : Ideal B) = 𝔪₀ then 1 else 0)
  have hh₀_0 : h₀ - 1 ∈ 𝔪₀ := by simpa using hh₀ ⟨𝔪₀, hZ0_fin.mem_toFinset.mpr h𝔪₀_mem⟩
  have hh₀_other : ∀ 𝔐 : Ideal B, 𝔐.IsMaximal → t ∈ 𝔐 → 𝔐 ≠ 𝔪₀ → h₀ ∈ 𝔐 := fun 𝔐 hm ht hne ↦ by
    simpa [hne] using hh₀ ⟨𝔐, hZ0_fin.mem_toFinset.mpr ⟨hm, ht⟩⟩
  let _ := φ.toRingHom.toAlgebra
  have : FaithfulSMul ℂ[X] B := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Module.Finite ℂ[X] B := hfin
  let F0 := FractionRing ℂ[X]; let K := FractionRing B
  let _ : Algebra F0 K := FractionRing.liftAlgebra ℂ[X] K
  have : IsScalarTower ℂ[X] F0 K := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change algebraMap ℂ[X] K x = IsLocalization.lift _ (algebraMap ℂ[X] F0 x)
    exact (IsLocalization.lift_eq _ x).symm
  have : IsScalarTower ℂ[X] B K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower ℂ ℂ[X] B := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have : IsScalarTower ℂ B K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower ℂ F0 K := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] K, IsScalarTower.algebraMap_apply ℂ ℂ[X] F0,
      ← IsScalarTower.algebraMap_apply ℂ[X] F0 K]
  have : CharZero F0 := charZero_of_injective_algebraMap (RingHom.injective (algebraMap ℂ F0))
  have hfin_K : FiniteDimensional F0 K := by
    obtain ⟨S_sp, hS_sp⟩ := Module.Finite.fg_top (R := ℂ[X]) (M := B)
    let M_K : Submodule F0 K := Submodule.span F0 (algebraMap B K '' (S_sp : Set B))
    have hsub_M : ∀ u : B, algebraMap B K u ∈ M_K := fun u ↦ by
      have hu : u ∈ Submodule.span ℂ[X] (S_sp : Set B) := hS_sp ▸ Submodule.mem_top
      refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span ⟨y, hy, rfl⟩)
        (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact M_K.add_mem ha hb)
        (fun r y _ hy ↦ by
          rw [Algebra.smul_def, map_mul]
          change algebraMap ℂ[X] K r * algebraMap B K y ∈ M_K
          rw [IsScalarTower.algebraMap_apply ℂ[X] F0 K, ← Algebra.smul_def]
          exact M_K.smul_mem _ hy) hu
    have hM_top : M_K = ⊤ := by
      rw [eq_top_iff]; rintro x _
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) x
      obtain ⟨c, u, hc, hbu⟩ := exists_denom_mul_eq_of_isIntegral
        (nonZeroDivisors.ne_zero hb) (hfin.to_isIntegral b)
      have hcK : algebraMap ℂ[X] F0 c ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] F0)).mpr hc
      have hdiv : algebraMap B K a / algebraMap B K b =
          (algebraMap ℂ[X] F0 c)⁻¹ • algebraMap B K (a * u) := by
        have hbK : algebraMap B K b ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr (nonZeroDivisors.ne_zero hb)
        have hbuK : algebraMap B K b * algebraMap B K u = algebraMap ℂ[X] K c := by
          rw [← map_mul, hbu]; rfl
        have huK : algebraMap B K u ≠ 0 := right_ne_zero_of_mul <| by
          rw [hbuK, IsScalarTower.algebraMap_apply ℂ[X] F0 K]
          exact (map_ne_zero_iff (algebraMap F0 K) (RingHom.injective (algebraMap F0 K))).mpr hcK
        rw [Algebra.smul_def, map_inv₀, ← IsScalarTower.algebraMap_apply ℂ[X] F0 K]
        change algebraMap B K a / algebraMap B K b = (algebraMap ℂ[X] K c)⁻¹ * algebraMap B K (a * u)
        rw [← hbuK, map_mul]; field_simp [hbK, hcK, huK]
      rw [hdiv]; exact M_K.smul_mem _ (hsub_M (a * u))
    exact Module.finite_def.mpr ⟨S_sp.image (algebraMap B K), by simpa [M_K] using hM_top⟩
  have : Finite (IntermediateField F0 K) :=
    Field.finite_intermediateField_of_exists_primitive_element F0 K (Field.exists_primitive_element F0 K)
  obtain ⟨p_K, hp_K⟩ := Field.exists_primitive_element F0 K
  obtain ⟨a_p, b_p, hbp, rfl⟩ := IsFractionRing.div_surjective (A := B) p_K
  obtain ⟨c_p, u_p, hcp, hbu_p⟩ := exists_denom_mul_eq_of_isIntegral
    (nonZeroDivisors.ne_zero hbp) (hfin.to_isIntegral b_p)
  let p : B := a_p * u_p
  have hp_prim : IntermediateField.adjoin F0 {algebraMap B K p} = ⊤ := by
    have hcp0 : algebraMap ℂ[X] F0 c_p ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] F0)).mpr hcp
    have hbK : algebraMap B K b_p ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr (nonZeroDivisors.ne_zero hbp)
    have hpeq : algebraMap B K p = (algebraMap ℂ[X] F0 c_p) • (algebraMap B K a_p / algebraMap B K b_p) := by
      have hbuK : algebraMap B K b_p * algebraMap B K u_p = algebraMap ℂ[X] K c_p := by
        rw [← map_mul, hbu_p]; rfl
      rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply ℂ[X] F0 K]
      change algebraMap B K (a_p * u_p) = algebraMap ℂ[X] K c_p * (algebraMap B K a_p / algebraMap B K b_p)
      rw [← hbuK, map_mul]; field_simp [hbK]
    rw [eq_top_iff, ← hp_K, IntermediateField.adjoin_le_iff]
    rintro x (rfl : x = algebraMap B K a_p / algebraMap B K b_p)
    have hx_eq : algebraMap B K a_p / algebraMap B K b_p =
        algebraMap F0 K (algebraMap ℂ[X] F0 c_p)⁻¹ * algebraMap B K p := by
      rw [hpeq, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcp0, map_one, one_mul]
    rw [hx_eq]
    exact IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self F0 _)
  let badSet : Set ℂ := {c : ℂ | IntermediateField.adjoin F0 {algebraMap B K (h₀ + c • (t * p))} ≠ ⊤}
  have hbad_fin : badSet.Finite := by
    let f : badSet → {E : IntermediateField F0 K // E ≠ ⊤} :=
      fun c ↦ ⟨IntermediateField.adjoin F0 {algebraMap B K (h₀ + c.1 • (t * p))}, c.2⟩
    have hf_inj : Function.Injective f := fun c₁ c₂ heq ↦ Subtype.ext <| by
      by_contra hne
      let E := (f c₁).1
      have hmem1 : algebraMap B K (h₀ + c₁.1 • (t * p)) ∈ E :=
        IntermediateField.mem_adjoin_simple_self F0 _
      have hmem2 : algebraMap B K (h₀ + c₂.1 • (t * p)) ∈ E := by
        have hE : (f c₂).1 = E := congrArg Subtype.val heq.symm
        rw [← hE]; exact IntermediateField.mem_adjoin_simple_self F0 _
      have hdiff : algebraMap B K (h₀ + c₁.1 • (t * p)) - algebraMap B K (h₀ + c₂.1 • (t * p)) =
          algebraMap F0 K (algebraMap ℂ F0 (c₁.1 - c₂.1)) * algebraMap B K (t * p) := by
        simp only [map_add, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℂ B K,
          ← IsScalarTower.algebraMap_apply ℂ F0 K, map_sub]; ring
      have hsmul : algebraMap F0 K (algebraMap ℂ F0 (c₁.1 - c₂.1)) * algebraMap B K (t * p) ∈ E := by
        rw [← hdiff]; exact E.sub_mem hmem1 hmem2
      have hc0 : algebraMap ℂ F0 (c₁.1 - c₂.1) ≠ 0 := fun h0 ↦
        sub_ne_zero.mpr hne (RingHom.injective (algebraMap ℂ F0) (h0.trans (map_zero _).symm))
      have htp : algebraMap B K (t * p) ∈ E := by
        have := E.mul_mem (E.algebraMap_mem (algebraMap ℂ F0 (c₁.1 - c₂.1))⁻¹) hsmul
        rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul] at this
      have ht0 : algebraMap ℂ[X] F0 X ≠ 0 := fun h0 ↦
        Polynomial.X_ne_zero (IsFractionRing.injective ℂ[X] F0 (h0.trans (map_zero _).symm))
      have hp_mem : algebraMap B K p ∈ E := by
        have hteq : algebraMap B K t = algebraMap F0 K (algebraMap ℂ[X] F0 X) := by
          rw [← IsScalarTower.algebraMap_apply ℂ[X] F0 K]; rfl
        have htp' : algebraMap B K t * algebraMap B K p ∈ E := by rwa [← map_mul]
        rw [hteq] at htp'
        have := E.mul_mem (E.algebraMap_mem (algebraMap ℂ[X] F0 X)⁻¹) htp'
        rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ ht0, map_one, one_mul] at this
      have htop : (⊤ : IntermediateField F0 K) ≤ E := by
        rw [← hp_prim, IntermediateField.adjoin_le_iff]; rintro _ rfl; exact hp_mem
      exact c₁.2 (top_unique htop)
    have : Finite badSet := Finite.of_injective f hf_inj; exact Set.toFinite badSet
  obtain ⟨c, hc⟩ := (Set.Infinite.sdiff Set.infinite_univ hbad_fin).nonempty
  let h := h₀ + c • (t * p)
  have hh_prim : IntermediateField.adjoin F0 {algebraMap B K h} = ⊤ := by
    have hc' : c ∉ badSet := hc.2; simpa [badSet, h] using hc'
  refine ⟨h, ?_, fun 𝔐 hm ht hne ↦ 𝔐.add_mem (hh₀_other 𝔐 hm ht hne) ?_, fun b ↦ ?_⟩
  · have h0 : χ₀ h₀ = 1 := by
      have := RingHom.mem_ker.mp hh₀_0; rw [map_sub, map_one, sub_eq_zero] at this; exact this
    rw [map_add, map_smul, map_mul, hχt, zero_mul, smul_zero, add_zero, h0]
  · rw [Algebra.smul_def]; exact 𝔐.mul_mem_left _ (𝔐.mul_mem_right p ht)
  · have : Algebra.IsIntegral ℂ[X] B := ⟨hfin.to_isIntegral⟩
    have hh_int : IsIntegral F0 (algebraMap B K h) :=
      ((Algebra.IsIntegral.isIntegral (R := ℂ[X]) h).map (IsScalarTower.toAlgHom ℂ[X] B K)).tower_top
    have hb_mem : algebraMap B K b ∈ Algebra.adjoin F0 ({algebraMap B K h} : Set K) := by
      rw [Algebra.adjoin_eq_top_of_primitive_element hh_int.isAlgebraic hh_prim]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hb_mem
    obtain ⟨q, hq⟩ := hb_mem
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hq
    obtain ⟨d, hd_num⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℂ[X]) q.support q.coeff
    let num : ℕ → ℂ[X] := fun i ↦ if hi : i ∈ q.support then (hd_num i hi).choose else 0
    have hnum : ∀ i (hi : i ∈ q.support), algebraMap ℂ[X] F0 (num i) = (d : ℂ[X]) • q.coeff i :=
      fun i hi ↦ by simp only [num, hi, ↓reduceDIte]; exact (hd_num i hi).choose_spec
    let Q : (ℂ[X])[X] := ∑ i ∈ q.support, Polynomial.C (num i) * Polynomial.X ^ i
    refine ⟨d, Q, nonZeroDivisors.ne_zero d.2, IsFractionRing.injective B K ?_⟩
    rw [map_mul]
    have hlhs : algebraMap B K (φ d) * algebraMap B K b = (d : ℂ[X]) • Polynomial.aeval (algebraMap B K h) q := by
      rw [← hq]; change algebraMap ℂ[X] K (d : ℂ[X]) * _ = _
      rw [IsScalarTower.algebraMap_apply ℂ[X] F0 K, ← Algebra.smul_def]
      exact IsScalarTower.algebraMap_smul F0 (d : ℂ[X]) _
    have hrhs : algebraMap B K (Q.eval₂ φ h) =
        ∑ i ∈ q.support, algebraMap ℂ[X] K (num i) * (algebraMap B K h) ^ i := by
      change algebraMap B K (Polynomial.eval₂RingHom (φ : ℂ[X] →+* B) h Q) = _
      dsimp only [Q]; rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X, map_pow]; rfl
    rw [hlhs, hrhs, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← smul_mul_assoc]; congr 1
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ[X] F0 K, ← map_mul,
      ← Algebra.smul_def (d : ℂ[X]) (q.coeff i), ← hnum i hi, IsScalarTower.algebraMap_apply ℂ[X] F0 K]
end AffineCurve
end Lib.HilbertModularForms.Silliman.Rationality.Discharge
