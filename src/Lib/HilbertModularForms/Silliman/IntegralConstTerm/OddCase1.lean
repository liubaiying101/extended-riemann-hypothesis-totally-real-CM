module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
public import Lib.HilbertModularForms.Interface.OrdinaryCuspidality
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.OddCase1Engine
public import Lib.HilbertModularForms.Silliman.OddCase1Aux
import Lib.BrumerStark.GroupRingForms.OddRingProps
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.HilbertModularForms.Silliman.CuspHelper
import Lib.HilbertModularForms.Silliman.DVRRoots
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.OddCase1Complex
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.OddCase1Helpers
import Lib.HilbertModularForms.Silliman.Sil24Lifting
import Lib.HilbertModularForms.Silliman.W1PUnramHelper
import Lib.Speed
import Mathlib.Data.Nat.Log
import TauCeti.NumberTheory.Padics.PadicIntegers
import Lib.BrumerStark.ClassNumber.PadicDVR

/-!
# Pure-Algebra Characteristic-0 Proof of `EisCuspCongruenceCase1Prop` (`DK Thm 8.17`)

Proves `eisCuspCongruenceCase1_of_routeCpp_seams` from `EisensteinConstTermProp`,
`IntegralLatticeFullProp`, `RouteCppHasseLiftProp`, `RouteCppConstTermLiftProp`, and
`OrdinaryCuspidalityProp`, with `ω` private to `OddCase1Helpers`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.IntegralConstTerm

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark Lib.BrumerStark.ClassNumber Lib.DeligneRibet.PadicLFunction
  Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
open scoped Matrix MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors NumberField IsMulCommutative

section OddCase1Main

private theorem exists_pow_prime_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 0 < n → ∃ r d' : ℕ, 0 < d' ∧ ¬ p ∣ d' ∧ n = p ^ r * d' := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by subst hm0; simp at hn
      have hlt : m < p * m := lt_mul_of_one_lt_left hm hp.one_lt
      obtain ⟨r, d', hd'_pos, hd'_ndvd, hm_eq⟩ := ih m hlt hm
      refine ⟨r + 1, d', hd'_pos, hd'_ndvd, ?_⟩
      rw [hm_eq, pow_succ']; ring
    · exact ⟨0, n, hn, hd, by simp⟩

/-- **Route C++ Contract `#7(b1)` (`DK Theorem 8.17`)** restricted to an extension-closed
base-field class `C`. -/
theorem eisCuspCongruenceCase1_of_routeCpp_seamsFor (C : BaseFieldClass)
    (hEis : EisensteinConstTermProp)
    (hLat : IntegralLatticeFullFor C)
    (hHasse : RouteCppHasseLiftProp)
    (hConst : RouteCppConstTermLiftFor C)
    (hOrd : OrdinaryCuspidalityProp) :
    Lib.BrumerStark.EisCuspCongruenceCase1For C := by
  classical
  intro ℓ _ F H _ _ _ _ _ _ _ _ hC S hSram
  by_cases hsub : Subsingleton S.R
  · refine ⟨1, 0, one_pos, fun k _ _ ↦ ⟨1, Submonoid.one_mem _, 0, Submodule.zero_mem _, fun 𝔪 ↦ ?_⟩⟩
    rw [Subsingleton.elim ((0 : QExpansion F S.R).coeff 𝔪 - _) 0]; exact Ideal.zero_mem _
  have : Nontrivial S.R := not_subsingleton_iff_nontrivial.mp hsub
  have : Module.Finite ℤ_[ℓ] S.O := S.finiteO
  have hℓ : ℓ.Prime := Fact.out
  have h𝔠1 : S.𝔠 = 1 := oddHMFSetup_conductor_eq_one_of_Sram_eq_empty S hSram
  have h𝔠_p : ∀ v ∈ (narrowRayModulus S.𝔠).support, (ℓ : 𝓞 F) ∈ v.asIdeal := fun v hv ↦ by
    rw [h𝔠1, Modulus.mem_support_iff] at hv
    exact absurd (top_unique ((Ideal.one_eq_top (R := 𝓞 F)) ▸ Ideal.le_of_dvd hv)) v.isPrime.ne_top
  have hT_p : ∀ v ∈ S.D.T, (ℓ : 𝓞 F) ∉ v.asIdeal := S.D.hT_ℓ
  let 𝔫 := wkLevel S.𝔠 S.D.T ∅ .one
  have hpPart_𝔫 : pPartIdeal ℓ 𝔫 = S.𝔠 := (pPartIdeal_wkLevel_eq ℓ h𝔠_p hT_p).2
  have hdiv : S.𝔠.1 ∣ 𝔫.1 := dvd_mul_right S.𝔠.1 (prodIdeal S.D.T).1
  have h𝔫 : 𝔫 ≠ 1 := fun h1 ↦ by
    obtain ⟨v, hv⟩ := nonempty_of_noRootsOfUnityCongOne S.D.hT_cond1
    have hd : v.asIdeal ∣ 𝔫.1 := (prime_dvd_prodIdeal_iff.mpr hv).trans (dvd_mul_left _ _)
    rw [h1, Submonoid.coe_one, Ideal.one_eq_top] at hd
    exact v.isPrime.ne_top (top_unique (Ideal.le_of_dvd hd))
  have hPempty : pPrimesOfLevel ℓ 𝔫 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun 𝔭 h𝔭 ↦ by
    have hdv := pPrimesOfLevel_dvd ℓ 𝔫 𝔭 h𝔭
    rw [show 𝔫.1 = S.𝔠.1 * (prodIdeal S.D.T).1 from rfl, h𝔠1, Submonoid.coe_one, one_mul] at hdv
    exact S.D.hT_ℓ 𝔭 (prime_dvd_prodIdeal_iff.mp hdv) (Finset.mem_filter.mp h𝔭).2
  have hUnram : ∀ C : AdelicCusp F 𝔫, C ∈ CuspPUnram ℓ 𝔫 := mem_CuspPUnram_of_conductor_one hSram
  let R := S.R
  have : IsReduced R := isReduced_oddR S
  have : Module.Finite ℤ_[ℓ] R := moduleFinite_oddR_padicInt S
  have : IsNoetherianRing R := isNoetherianRing_of_finite_padicInt (p := ℓ) R
  have : Module.IsTorsionFree ℤ_[ℓ] R := Module.isTorsionFree_iff_smul_eq_zero.mpr fun c r hcr ↦ by
    rcases eq_or_ne c 0 with rfl | hc0
    · exact Or.inl rfl
    · right; refine (isTorsionFree_oddR_O S).isSMulRegular
        (IsRegular.of_ne_zero fun h0 ↦ hc0 (Ribet.algebraMap_padicInt_injective_of_dvr
          (h0.trans (map_zero _).symm))) ?_
      dsimp only; rw [smul_zero, algebraMap_smul]; exact hcr
  have hS0_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ (∅ : Finset (HeightOneSpectrum (𝓞 F))) →
      Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal := fun v _ ↦ by
    by_contra hnot; have := (S.hSram v).mpr hnot; rw [hSram] at this; exact Finset.notMem_empty v this
  obtain ⟨Θ_0, hΘ_0⟩ := exists_stickelbergerSharpAtOneSubT F H ∅ ∅ hS0_ram (Finset.disjoint_empty_right ∅) le_rfl
  obtain ⟨N_ratio, hN_ratio⟩ := exists_case1_inv_ratio_in_oddR S hSram hΘ_0
  let G := H ≃ₐ[F] H
  obtain ⟨d₀, z₀, hd₀_pos, hz₀⟩ := case1_denomClear Θ_0
  obtain ⟨r₀, d', hd'_pos, hd'_ndvd, hd₀_eq⟩ := exists_pow_prime_mul_not_dvd hℓ d₀ hd₀_pos
  have h2ndvd : ¬ ℓ ∣ 2 := fun h2 ↦ S.D.hℓ_odd ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h2)
  have h2_unit : IsUnit ((2 : R) ^ Module.finrank ℚ F) := by
    have hu : IsUnit (2 : ℤ_[ℓ]) := by simpa using PadicInt.isUnit_natCast_iff.mpr h2ndvd
    simpa only [map_ofNat] using (hu.map (algebraMap ℤ_[ℓ] R)).pow (Module.finrank ℚ F)
  have h2d'_ndvd : ¬ ℓ ∣ d' * 2 ^ Module.finrank ℚ F := fun h ↦
    (hℓ.dvd_mul.mp h).elim hd'_ndvd fun h2p ↦ h2ndvd (hℓ.dvd_of_dvd_pow h2p)
  have hu_d : IsUnit ((d' * 2 ^ Module.finrank ℚ F : ℕ) : ℤ_[ℓ]) :=
    PadicInt.isUnit_natCast_iff.mpr h2d'_ndvd
  let invZ : MonoidAlgebra ℤ G →+* MonoidAlgebra ℤ G :=
    (MonoidAlgebra.domCongr ℤ ℤ (MulEquiv.inv G)).toRingHom
  let u₀ : R := algebraMap ℤ_[ℓ] R (hu_d.unit⁻¹ : ℤ_[ℓ]ˣ) *
    algebraMap (MonoidAlgebra ℤ G) R (invZ z₀)
  have hu₀ : ∀ φ : R →+* ℂ,
      let ψφ : NarrowRayClassGroup S.𝔠 →* ℂˣ := (Units.map φ.toMonoidHom).comp S.ψ
      φ u₀ = (ℓ : ℂ) ^ r₀ * (rayCharLValue ψφ⁻¹ 0 / (2 : ℂ) ^ Module.finrank ℚ F) := fun φ ↦ by
    intro ψφ
    let χC : G →* ℂˣ :=
      (Units.map (φ.comp (algebraMap (MonoidAlgebra ℤ G) R)).toMonoidHom).comp
        (MonoidAlgebra.of ℤ G).toHomUnits
    have hψφ_eq : ψφ = χC.comp (rayClassArtinMap (narrowRayModulus S.𝔠) S.hadm) := by ext a; rfl
    have hinv_u : φ (algebraMap ℤ_[ℓ] R (hu_d.unit⁻¹ : ℤ_[ℓ]ˣ)) *
        ((d' : ℂ) * (2 : ℂ) ^ Module.finrank ℚ F) = 1 := by
      have h1 : φ (algebraMap ℤ_[ℓ] R (hu_d.unit⁻¹ : ℤ_[ℓ]ˣ)) *
          ((d' * 2 ^ Module.finrank ℚ F : ℕ) : ℂ) = 1 := by
        have h0 := congrArg (φ.comp (algebraMap ℤ_[ℓ] R)) hu_d.unit.inv_mul
        rw [RingHom.comp_apply, (algebraMap ℤ_[ℓ] R).map_mul, φ.map_mul, hu_d.unit_spec,
          map_natCast, map_natCast, (φ.comp (algebraMap ℤ_[ℓ] R)).map_one] at h0
        exact h0
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h1
    have hsum : z₀ = ∑ σ : G, MonoidAlgebra.single σ (z₀.coeff σ) := by
      ext σ; simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
    have ha0 : φ (algebraMap (MonoidAlgebra ℤ G) R (invZ z₀)) = (d₀ : ℂ) * rayCharLValue ψφ⁻¹ 0 := by
      have hL : smoothedLValueAtOneSubT F H ∅ ∅ 1 χC⁻¹ = rayCharLValue ψφ⁻¹ 0 := by
        have hψinv : ψφ⁻¹ = χC⁻¹.comp (rayClassArtinMap (narrowRayModulus S.𝔠) S.hadm) := by
          rw [hψφ_eq]; ext a; simp
        rw [hψinv, rayCharLValue_comp_artin S.hadm χC⁻¹]
        simp [smoothedLValueAtOneSubT, Iwasawa.sDepletedHeckeL]
      rw [← hL, ← hΘ_0 χC⁻¹]
      have hcoeff (σ : G) : (z₀.coeff σ : ℂ) = (d₀ : ℂ) * (Θ_0.coeff σ : ℂ) := by
        have hq := congrArg (fun w : MonoidAlgebra ℚ G ↦ Rat.castHom ℂ (w.coeff σ)) hz₀
        rw [MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_smul, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, map_mul, map_natCast, eq_intCast, map_intCast] at hq
        exact hq
      have hφ_sum (s : Finset G) (f : G → R) : φ (∑ σ ∈ s, f σ) = ∑ σ ∈ s, φ (f σ) := by
        induction s using Finset.induction with
        | empty => simp only [Finset.sum_empty, φ.map_zero]
        | @insert a s ha ih => simp only [Finset.sum_insert ha, φ.map_add, ih]
      have ha_lhs : φ (algebraMap (MonoidAlgebra ℤ G) R (invZ z₀)) =
          ∑ σ : G, φ (algebraMap (MonoidAlgebra ℤ G) R (invZ (MonoidAlgebra.single σ (z₀.coeff σ)))) := by
        conv_lhs => rw [hsum]
        rw [map_sum invZ, map_sum (algebraMap (MonoidAlgebra ℤ G) R), hφ_sum]
      rw [ha_lhs]
      have hterm : ∀ σ : G, φ (algebraMap (MonoidAlgebra ℤ G) R (invZ (MonoidAlgebra.single σ (z₀.coeff σ)))) =
          (d₀ : ℂ) * ((Θ_0.coeff σ : ℂ) * (χC⁻¹ σ : ℂ)) := fun σ ↦ by
        have h1 : invZ (MonoidAlgebra.single σ (z₀.coeff σ)) =
            MonoidAlgebra.single σ⁻¹ (z₀.coeff σ) := by simp [invZ, MonoidAlgebra.domCongr_single]
        have hsing : MonoidAlgebra.single σ⁻¹ (z₀.coeff σ) =
            algebraMap ℤ (MonoidAlgebra ℤ G) (z₀.coeff σ) * MonoidAlgebra.of ℤ G σ⁻¹ := by
          rw [← Algebra.smul_def]; ext τ; simp [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]
        have hzc : φ (algebraMap (MonoidAlgebra ℤ G) R (algebraMap ℤ (MonoidAlgebra ℤ G) (z₀.coeff σ))) =
            ((z₀.coeff σ : ℤ) : ℂ) := by
          rw [← IsScalarTower.algebraMap_apply ℤ (MonoidAlgebra ℤ G) R, eq_intCast, map_intCast φ]
        have hc : φ (algebraMap (MonoidAlgebra ℤ G) R (MonoidAlgebra.of ℤ G σ⁻¹)) = (χC⁻¹ σ : ℂ) := rfl
        rw [h1, hsing, (algebraMap (MonoidAlgebra ℤ G) R).map_mul, φ.map_mul, hzc, hc, hcoeff σ]; ring
      rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, ← Finset.mul_sum]
    have hd'_ne : (d' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd'_pos.ne'
    have h2g_ne : (2 : ℂ) ^ Module.finrank ℚ F ≠ 0 := pow_ne_zero _ (by norm_num)
    apply mul_left_cancel₀ (mul_ne_zero hd'_ne h2g_ne)
    calc ((d' : ℂ) * (2 : ℂ) ^ Module.finrank ℚ F) * φ u₀
        = (φ (algebraMap ℤ_[ℓ] R (hu_d.unit⁻¹ : ℤ_[ℓ]ˣ)) * ((d' : ℂ) * (2 : ℂ) ^ Module.finrank ℚ F)) *
            φ (algebraMap (MonoidAlgebra ℤ G) R (invZ z₀)) := by dsimp only [u₀]; rw [φ.map_mul]; ring
      _ = (d₀ : ℂ) * rayCharLValue ψφ⁻¹ 0 := by rw [hinv_u, one_mul, ha0]
      _ = ((d' : ℂ) * (2 : ℂ) ^ Module.finrank ℚ F) *
            ((ℓ : ℂ) ^ r₀ * (rayCharLValue ψφ⁻¹ 0 / (2 : ℂ) ^ Module.finrank ℚ F)) := by
          rw [hd₀_eq]; push_cast; field_simp [h2g_ne]
  have hΘ_nzd : S.Θ ∈ R⁰ := oddR_theta_mem_nonZeroDivisors_noOmega S
  obtain ⟨m_Θ, hm_Θ⟩ := exists_pow_p_mem_span_nzd (p := ℓ) hΘ_nzd
  obtain ⟨t_Θ, ht_Θ'⟩ := Ideal.mem_span_singleton.mp hm_Θ
  have ht_Θ : S.Θ * t_Θ = (ℓ : R) ^ m_Θ := by simpa using ht_Θ'.symm
  let M : ℕ := m_Θ + r₀
  obtain ⟨M₀, N_V, hM₀, -, hN_V⟩ := hHasse ℓ S.P M
  let ψ₀ : NarrowRayClassGroup (pPartIdeal ℓ 𝔫) →* Rˣ := castRayClassHom hpPart_𝔫 S.ψ
  obtain ⟨K₀, hK₀⟩ := hConst ℓ hC S.P 𝔫 (primeToPSquarefree_wkLevel ℓ S.D.T h𝔠_p) R ψ₀
  let N : ℕ := max (max N_ratio (max N_V M)) (Nat.log ℓ K₀ + 2)
  refine ⟨M₀, N, hM₀, fun k hk1 hdvd ↦ ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = 1 + k' := ⟨k - 1, by omega⟩
  have hk'_pos : 0 < k' := by omega
  have hdvd' : M₀ * (ℓ - 1) * ℓ ^ N ∣ k' := by simpa using hdvd
  have hdvd_base : (ℓ - 1) * ℓ ^ N ∣ k' :=
    dvd_trans (by rw [mul_assoc]; exact dvd_mul_left _ _) hdvd'
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; have := S.D.hℓ_odd; omega
  have hk'_geK₀ : K₀ ≤ 1 + k' := by
    have hlog : K₀ < ℓ ^ (Nat.log ℓ K₀ + 1) := Nat.lt_pow_succ_log_self hℓ.one_lt K₀
    have hpow : ℓ ^ (Nat.log ℓ K₀ + 1) ≤ ℓ ^ N :=
      Nat.pow_le_pow_right hℓ.pos (le_trans (by omega) (le_max_right _ _))
    have hle : ℓ ^ N ≤ k' := le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < ℓ - 1))
      (Nat.le_of_dvd hk'_pos hdvd_base)
    omega
  have hk'_even : Even k' := by
    have h2 : 2 ∣ ℓ - 1 := by obtain ⟨r, hr⟩ := hℓ.odd_of_ne_two S.D.hℓ_odd; exact ⟨r, by omega⟩
    exact even_iff_two_dvd.mpr (dvd_trans (dvd_mul_of_dvd_left h2 _) hdvd_base)
  have hk_odd : Odd (1 + k') := by rcases hk'_even with ⟨r, rfl⟩; exact ⟨r, by omega⟩
  have hk_par : (1 + k') % 2 = 1 := by rcases hk'_even with ⟨r, hr⟩; omega
  obtain ⟨Θ_k, hΘ_k⟩ := exists_stickelbergerSharpAtOneSubT F H ∅ ∅ hS0_ram
    (Finset.disjoint_empty_right ∅) (k := 1 + k') (by omega)
  obtain ⟨x', hx'_nzd, hx'_L⟩ := hN_ratio (1 + k') (by omega) hk_odd
    (by
      rw [Nat.add_sub_cancel_left]
      exact dvd_trans (Nat.mul_dvd_mul_left (ℓ - 1) (Nat.pow_dvd_pow ℓ
        (le_trans (le_max_left _ _) (le_max_left _ _)))) hdvd_base) Θ_k hΘ_k
  obtain ⟨m_xθ, hm_xθ⟩ := exists_pow_p_mem_span_nzd (p := ℓ) (mul_mem hx'_nzd hΘ_nzd)
  have hxθ_ne0 : ∀ φ : R →+* ℂ, φ (x' * S.Θ) ≠ 0 := fun φ h0 ↦ by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hm_xθ
    have h1 := congrArg φ ht
    rw [map_pow, map_natCast, map_mul, h0, zero_mul] at h1
    exact pow_ne_zero m_xθ (Nat.cast_ne_zero.mpr hℓ.ne_zero) h1
  obtain ⟨V, cV, hV_forms, hV_c, hV_0, hcV_Cpk, hcV_g, hcV_const⟩ := hN_V k' hk'_pos
    (dvd_trans (Nat.mul_dvd_mul_left (M₀ * (ℓ - 1)) (Nat.pow_dvd_pow ℓ
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)))) hdvd')
  have hJ_sub (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (v : HeightOneSpectrum (𝓞 F))
      (hv : v ∈ JSetCompl S.P 𝔫 (prodIdeal S.D.T) (cuspRepOfGL S.P 𝔫 g)) : (ℓ : 𝓞 F) ∉ v.asIdeal :=
    S.D.hT_ℓ v (prime_dvd_prodIdeal_iff.mp ((Modulus.mem_support_iff _ v).mp (Finset.mem_filter.mp hv).1))
  choose qg hqg using fun g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦
    euler_prod_cong_padicInt (hJ_sub g)
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hdvd_base
      (Ideal.mem_span_singleton.mp (hcV_g g))
  have hadmR : IsAdmissibleWeight ℓ (1 + k') 𝔫 R :=
    isAdmissibleWeight_of_isAdmissibleModulus ℓ (1 + k') S.hadm (by rw [hpPart_𝔫]) R
  let w0R : NarrowClassGroup F → R := fun c ↦
    case1C0Term S.P h𝔠1 S.D.T 1 R S.ψ u₀ (stdInftyCuspRep c) +
      (ℓ : R) ^ r₀ * ((h2_unit.unit⁻¹ : Rˣ) * S.Θ)
  obtain ⟨Fk, hFk_cusp, hFk_cong⟩ := case1_cuspForm_of_spec hOrd ℓ S.P S.𝔠 S.D.T
    h𝔠1 hpPart_𝔫 hdiv h𝔫 hPempty hUnram R (complex_separates_oddR S) S.ψ
    x' S.Θ u₀ (h2_unit.unit⁻¹ : Rˣ) r₀ m_Θ t_Θ ht_Θ hxθ_ne0 k' hk'_pos hk_par
    (hLat F hC S.P (1 + (k' : ℤ)) (by omega) 𝔫).1 hadmR
    K₀ hk'_geK₀ hK₀ V cV hV_forms hV_c hV_0 hcV_Cpk hcV_const qg hqg w0R fun φ ↦
      let ⟨hfW1_char, hW1c, hW10, hW1g⟩ :=
        case1_W1_complex_spec hEis S hSram h𝔠1 hdiv h𝔫 r₀ u₀ hu₀ h2_unit φ
      let ⟨hfWk_char, hWkc, hWkg⟩ :=
        case1_Wk_complex_spec hEis S h𝔠1 hSram (1 + k') (by omega) hk_odd r₀ u₀ hu₀ x' hx'_L φ
      ⟨_, _, hfW1_char, hfWk_char, hW1c, hW10, hWkc, hW1g, hWkg⟩
  exact ⟨x', hx'_nzd, Fk, hFk_cusp, hFk_cong⟩

/-- **Route C++ Contract `#7(b1)` (`DK Theorem 8.17`):** pure-algebra char-0 proof of
`EisCuspCongruenceCase1Prop` with zero `AlgHMFData`, zero `qexpAlg_descent`, zero
`flatBridge_to`, zero `diamondIntegralCuspStable`, and with `ω` private to
`exists_case1_inv_ratio_in_oddR`. -/
theorem eisCuspCongruenceCase1_of_routeCpp_seams
    (hEis : EisensteinConstTermProp)
    (hLat : IntegralLatticeFullProp)
    (hHasse : RouteCppHasseLiftProp)
    (hConst : RouteCppConstTermLiftProp)
    (hOrd : OrdinaryCuspidalityProp) :
    Lib.BrumerStark.EisCuspCongruenceCase1Prop :=
  eisCuspCongruenceCase1For_all_iff.mp <|
    eisCuspCongruenceCase1_of_routeCpp_seamsFor .all hEis
      (integralLatticeFullFor_all_iff.mpr hLat) hHasse
      (routeCppConstTermLiftFor_all_iff.mpr hConst) hOrd

end OddCase1Main

end Lib.HilbertModularForms.Silliman.IntegralConstTerm
