module

public import Lib.BrumerStark.Core.Defs
import Lib.BrumerStark.Core.LValueUnique
import Lib.BrumerStark.DeligneRibetPrime
import Lib.ClassField.Global.Chebotarev
import Lib.DeligneRibet.Bridge
import Lib.DeligneRibet.NotDvdAbsNorm
import Lib.DeligneRibet.PadicLFunction.StickelbergerCongruence
import Lib.DeligneRibet.RayClassPrime
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Integral Stickelberger Elements `Θ_{S,T}^# ∈ ℤ[Gal(H/F)]` and Subfield Restriction

Provides:
* `Lib.BrumerStark.ClassNumber.exists_stickelbergerSharpT`: unconditional Deligne–Ribet /
  Cassou-Noguès integrality (Dasgupta–Kakde (2023), eq. (2)) for any totally real `F`, finite
  abelian `H / F`, finite sets `S, T` with `S ⊇ S_ram(H/F)`, `Disjoint S T`, and
  `NoRootsOfUnityCongOne F H T`.
* `Lib.BrumerStark.ClassNumber.isStickelbergerSharpT_mapDomain_restrictNormal`: functorial
  restriction of `Θ_{S,T}^#` from `H` to any intermediate abelian subextension `F ⊆ K ⊆ H`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark Lib.Iwasawa Lib.DeligneRibet Lib.DeligneRibet.PadicLFunction
open scoped NumberField MonoidAlgebra BigOperators IsMulCommutative

namespace Lib.BrumerStark.ClassNumber

/-- Functorial restriction of a Stickelberger element `Θ_{S,T}^# ∈ ℤ[Gal(H/F)]` to an intermediate
abelian subextension `F ⊆ K ⊆ H` via `AlgEquiv.restrictNormalHom K`. -/
theorem isStickelbergerSharpT_mapDomain_restrictNormal
    (F K H : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Field H] [NumberField H] [Algebra F K] [Algebra K H] [Algebra F H]
    [IsScalarTower F K H] [Normal F K] [IsAbelianGalois F H] [IsAbelianGalois F K]
    (S T : Finset (HeightOneSpectrum (𝓞 F)))
    {Θ : MonoidAlgebra ℤ (H ≃ₐ[F] H)} (hΘ : IsStickelbergerSharpT F H S T Θ) :
    IsStickelbergerSharpT F K S T
      (MonoidAlgebra.mapDomainRingHom ℤ (AlgEquiv.restrictNormalHom (F := F) (K₁ := H) K) Θ) := by
  classical
  let π := AlgEquiv.restrictNormalHom (F := F) (K₁ := H) K
  intro ρ
  let ρH : (H ≃ₐ[F] H) →* ℂˣ := ρ.comp π
  have hhecke : galCharToHecke F K ρ = galCharToHecke F H ρH := by
    ext c
    change (ρ (ideleClassArtinMap F K c) : ℂ) = (ρ (π (ideleClassArtinMap F H c)) : ℂ)
    rw [TauCeti.ClassFieldTheory.algEquivRestrictNormalHom_ideleClassArtinMap]
  have hL : smoothedLValueT F K S T ρ = smoothedLValueT F H S T ρH := by
    unfold smoothedLValueT
    have key : ∀ (χ₁ χ₂ : NumberField.HeckeCharacter (𝓞 F) F)
        (h₁ : HeckeCharacterIsFiniteOrder χ₁) (h₂ : HeckeCharacterIsFiniteOrder χ₂),
        χ₁ = χ₂ →
        New.Tower.heckeLContinued χ₁ h₁ 0 *
          (∏ v ∈ S, ((1 : ℂ) - if χ₁.IsUnramifiedAt v then χ₁.localValue v else 0)) *
          (∏ v ∈ T, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) *
            if χ₁.IsUnramifiedAt v then χ₁.localValue v else 0)) =
        New.Tower.heckeLContinued χ₂ h₂ 0 *
          (∏ v ∈ S, ((1 : ℂ) - if χ₂.IsUnramifiedAt v then χ₂.localValue v else 0)) *
          (∏ v ∈ T, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) *
            if χ₂.IsUnramifiedAt v then χ₂.localValue v else 0)) := by
      rintro χ _ h₁ h₂ rfl; rfl
    exact key _ _ _ _ hhecke
  rw [hL, ← hΘ ρH, ← charEval_intCast_eq_sum, ← charEval_intCast_eq_sum]
  clear hΘ
  induction Θ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ n =>
    simp [π, ρH, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.mapRingHom_single, MonoidHom.charEval]

section Helpers

open Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
  GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.DegOneRay

private lemma not_mem_of_lt_absNorm_prime {F : Type} [Field F] [NumberField F]
    {l : ℕ} (hl : l.Prime) {a : Ideal (𝓞 F)} (ha_norm : (Ideal.absNorm a).Prime)
    (h_lt : l < Ideal.absNorm a) : (l : 𝓞 F) ∉ a := fun hmem ↦ by
  have hdv := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  rw [Ideal.absNorm_span_natCast] at hdv
  have := (Nat.prime_dvd_prime_iff_eq ha_norm hl).mp (ha_norm.dvd_of_dvd_pow hdv); omega

private lemma exists_admissible_fullRealModulus {F H : Type} [Field F] [NumberField F]
    [IsTotallyReal F] [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS_ram : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    ∃ 𝔪 : Modulus F, IsFullRealModulus 𝔪 ∧ 𝔪.support = S ∧ IsAdmissibleModulus F H 𝔪 := by
  classical
  let cond := abelianConductor F H; let 𝔣 : Ideal (𝓞 F) := ∏ v ∈ S, v.asIdeal ^ max 1 (cond.exponent v)
  have hbot : 𝔣 ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero _ v.ne_bot
  refine ⟨fullRealModulus 𝔣 hbot, isFullRealModulus_fullRealModulus 𝔣 hbot, ?_, ?_⟩
  · ext v; rw [Modulus.mem_support_iff]; change v.asIdeal ∣ 𝔣 ↔ v ∈ S
    refine ⟨fun hv ↦ ?_, fun hv ↦ dvd_trans (dvd_pow_self _ (by positivity))
      (Finset.dvd_prod_of_mem (fun u : HeightOneSpectrum (𝓞 F) ↦ u.asIdeal ^ max 1 (cond.exponent u)) hv)⟩
    obtain ⟨u, huS, hvu⟩ := ((HeightOneSpectrum.prime v).dvd_finsetProd_iff
      (fun u : HeightOneSpectrum (𝓞 F) ↦ u.asIdeal ^ max 1 (cond.exponent u))).mp hv
    exact (HeightOneSpectrum.ext (u.isMaximal.eq_of_le v.isPrime.ne_top fun x hx ↦
      v.isPrime.mem_of_pow_mem _ (Ideal.le_of_dvd hvu (Ideal.pow_mem_pow hx _)))) ▸ huS
  · rw [isAdmissibleModulus_iff_abelianConductor_dvd, Modulus.dvd_iff]
    refine ⟨?_, fun w _ ↦ (Set.Finite.mem_toFinset _).mpr (Set.mem_univ w)⟩
    rw [Ideal.dvd_iff_le]; change 𝔣 ≤ cond.finitePart; rw [← Ideal.iInf_maxPowDividing_eq cond.finitePart_ne_bot, le_iInf_iff]; intro v
    rw [HeightOneSpectrum.maxPowDividing, ← Modulus.exponent_def]
    by_cases hv : v ∈ cond.support
    · have hvS : v ∈ S := by
        by_contra hv_notS; obtain ⟨⟨Q₀, hQ₀p, hQ₀lo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 H)))
        let w : HeightOneSpectrum (𝓞 H) := ⟨Q₀, hQ₀p, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q₀⟩
        have : w.asIdeal.LiesOver v.asIdeal := hQ₀lo; have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
        have : Finite (𝓞 H ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot; have := HeightOneSpectrum.isAbelianGalois_adicCompletion v w
        open scoped AdicCompletionExtension in
        have hexp0 : cond.exponent v = 0 := by
          rw [exponent_abelianConductor v w, TauCeti.ClassFieldTheory.conductorExponent_eq_zero_iff, TauCeti.isUnramified_iff_ramificationIndex_eq_one,
            HeightOneSpectrum.ramificationIndex_adicCompletion, Ideal.ramificationIdx_eq_one_iff]; exact hS_ram v hv_notS Q₀ hQ₀p hQ₀lo
        exact (Modulus.exponent_pos_of_mem_support hv).ne' hexp0
      exact Ideal.le_of_dvd (dvd_trans (pow_dvd_pow _ (le_max_right 1 _))
        (Finset.dvd_prod_of_mem (fun u : HeightOneSpectrum (𝓞 F) ↦ u.asIdeal ^ max 1 (cond.exponent u)) hvS))
    · rw [not_not.mp fun hne ↦ hv ((Modulus.mem_support_iff_exponent_ne_zero cond v).mpr hne), pow_zero, Ideal.one_eq_top]; exact le_top

private lemma padic_norm_smoothed_le_one {F H : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H] (𝔪 : Modulus F) (hreal : IsFullRealModulus 𝔪)
    (hadm : IsAdmissibleModulus F H 𝔪) (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ 𝔪.support)
    {l : ℕ} [Fact l.Prime] (hl_not_q : (l : 𝓞 F) ∉ q.asIdeal) :
    letI := Fintype.ofFinite (RayClassGroup 𝔪)
    let Θ_S : MonoidAlgebra ℚ (H ≃ₐ[F] H) := ∑ c : RayClassGroup 𝔪, MonoidAlgebra.single (rayClassArtinMap 𝔪 hadm c) (rayZetaValMod 𝔪 c 1 le_rfl)
    let δ_q : MonoidAlgebra ℚ (H ≃ₐ[F] H) := 1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F q)) (Ideal.absNorm q.asIdeal : ℚ)
    ∀ σ : H ≃ₐ[F] H, ‖((δ_q * Θ_S).coeff σ : ℚ_[l])‖ ≤ 1 := by
  classical
  have hl : l.Prime := Fact.out; let : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite _; let 𝔣₀ := 𝔪.finitePart; have h𝔣₀ : 𝔣₀ ≠ ⊥ := 𝔪.finitePart_ne_bot
  let rep : RayClassGroup 𝔪 → integralIdealsPrimeTo 𝔪 := fun b ↦ (idealClass_surjective 𝔪 b).choose
  have hrep : ∀ b : RayClassGroup 𝔪, idealClass 𝔪 (rep b) = b := fun b ↦ (idealClass_surjective 𝔪 b).choose_spec
  let S_rep : Finset (Ideal (𝓞 F)) := Finset.univ.image (fun b : RayClassGroup 𝔪 ↦ (rep b).1)
  have hSc : ∀ x ∈ S_rep, CoprimeTo F 𝔣₀ x := fun x hx ↦ by obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hx; exact (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mpr (rep b).2
  have hSinj : ∀ x ∈ S_rep, ∀ y ∈ S_rep, RayRel F 𝔣₀ x y → x = y := fun x hx y hy hrel ↦ by
    obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b₂, -, rfl⟩ := Finset.mem_image.mp hy
    have heq := (idealClass_eq_iff_rayRel 𝔪 hreal).mpr hrel; rw [hrep b₁, hrep b₂] at heq; rw [heq]
  have hScov : ∀ I : Ideal (𝓞 F), CoprimeTo F 𝔣₀ I → ∃ x ∈ S_rep, RayRel F 𝔣₀ I x := fun I hI ↦ by
    let b := idealClass 𝔪 ⟨I, (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mp hI⟩
    exact ⟨(rep b).1, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩, (idealClass_eq_iff_rayRel 𝔪 hreal).mp (hrep b).symm⟩
  let e_rep : RayClassGroup 𝔪 ≃ S_rep := Equiv.ofBijective (fun b ↦ ⟨(rep b).1, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun b₁ b₂ h12 ↦ by have hs : rep b₁ = rep b₂ := Subtype.ext (congrArg (Subtype.val : S_rep → Ideal (𝓞 F)) h12); rw [← hrep b₁, ← hrep b₂, hs],
     fun ⟨x, hx⟩ ↦ by obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hx; exact ⟨b, rfl⟩⟩
  let z : S_rep → ℚ := fun c ↦ rayZetaVal F 𝔣₀ c.1 h𝔣₀ (hSc c.1 c.2) 1 le_rfl
  have hz_mod : ∀ b : RayClassGroup 𝔪, rayZetaValMod 𝔪 b 1 le_rfl = z (e_rep b) := fun b ↦ by (conv_lhs => rw [← hrep b]); exact rayZetaValMod_idealClass 𝔪 hreal (rep b) 1 le_rfl
  let m : ℕ := 1 + S_rep.attach.sup fun c ↦ (padicValRat l (z c)).natAbs; let 𝔣m : Ideal (𝓞 F) := powMod F l m * 𝔣₀
  have hq_cop : CoprimeTo F 𝔣₀ q.asIdeal := ⟨q.ne_bot, by by_contra hne; exact hq ((Modulus.mem_support_iff 𝔪 q).mpr (Ideal.dvd_iff_le.mpr ((q.isMaximal.eq_of_le hne le_sup_left) ▸ le_sup_right)))⟩
  have hq_l_cop : q.asIdeal ⊔ Ideal.span {(l : 𝓞 F)} = ⊤ := by by_contra hne; exact hl_not_q ((q.isMaximal.eq_of_le hne le_sup_left) ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hq_powm : q.asIdeal ⊔ powMod F l m = ⊤ := by rw [powMod, ← Ideal.span_singleton_pow, ← Ideal.isCoprime_iff_sup_eq]; exact (Ideal.isCoprime_iff_sup_eq.mpr hq_l_cop).pow_right
  have hq_m : CoprimeTo F 𝔣m q.asIdeal := ⟨q.ne_bot, Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_iff_sup_eq.mpr hq_powm).mul_right (Ideal.isCoprime_iff_sup_eq.mpr hq_cop.2))⟩
  obtain ⟨W, hW0, hW⟩ := exists_avoid_cong_prime_k_prime l 𝔣₀ h𝔣₀ 0 (by simp [powMod]) S_rep hSc hSinj hScov
  obtain ⟨𝔠', h𝔠'p, h𝔠'Np, h𝔠'lt, h𝔠'm, hrel_m, hav⟩ := exists_degOne_prime_in_rayClass F 𝔣m q.asIdeal (mul_ne_zero (powMod_ne_bot hl.ne_zero m) h𝔣₀) hq_m W l hW0
  have hrel_0 : RayRel F 𝔣₀ 𝔠' q.asIdeal := PositivityTheory.PfDRL.rayRel_mono Ideal.mul_le_right hrel_m
  obtain ⟨τ, hτ, hq_cong⟩ := hW 𝔠' h𝔠'p h𝔠'Np (Nat.ne_of_lt h𝔠'lt) ⟨h𝔠'm.1, top_le_iff.mp (h𝔠'm.2.ge.trans (sup_le_sup_left Ideal.mul_le_right _))⟩ hav
  obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp (PositivityTheory.PfDRL.absNorm_modEq F l m (PositivityTheory.PfDRL.rayRel_mono Ideal.mul_le_left hrel_m)).symm
  have hcast_t : (Ideal.absNorm 𝔠' : ℚ) - (Ideal.absNorm q.asIdeal : ℚ) = (l : ℚ) ^ m * (t : ℚ) := by have h := congrArg (fun u : ℤ ↦ (u : ℚ)) ht; push_cast at h; exact h
  have hterm_val : ∀ c : S_rep, 0 ≤ padicValRat l (z c - (Ideal.absNorm q.asIdeal : ℚ) * z (τ c)) := fun c ↦ by
    have hq1_val : 0 ≤ padicValRat l ((Ideal.absNorm 𝔠' : ℚ) * z (τ c) - z c) := by
      have h := (Padic.norm_le_one_iff_val_nonneg (p := l) (x := (((Ideal.absNorm 𝔠' : ℚ) * z (τ c) - z c : ℚ) : ℚ_[l]))).mp (hq_cong 1 le_rfl c).1
      rwa [Padic.valuation_ratCast] at h
    rw [show z c - (Ideal.absNorm q.asIdeal : ℚ) * z (τ c) = -((Ideal.absNorm 𝔠' : ℚ) * z (τ c) - z c) + ((Ideal.absNorm 𝔠' : ℚ) - (Ideal.absNorm q.asIdeal : ℚ)) * z (τ c) by ring]
    refine PositivityTheory.PfDRL.val_add_nonneg (by rwa [padicValRat.neg]) ?_
    rw [hcast_t]; by_cases ht0 : t = 0; · simp [ht0]
    by_cases hz0 : z (τ c) = 0; · simp [hz0]
    have hlm : padicValRat l ((l : ℚ) ^ m) = m := by rw [show ((l : ℚ) ^ m) = ((l ^ m : ℕ) : ℚ) by push_cast; rfl, padicValRat.of_nat, Nat.multiplicity_prime_pow]
    rw [mul_assoc, padicValRat.mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr hl.ne_zero)) (mul_ne_zero (Int.cast_ne_zero.mpr ht0) hz0), padicValRat.mul (Int.cast_ne_zero.mpr ht0) hz0, hlm]
    have hvt : 0 ≤ padicValRat l (t : ℚ) := by rw [padicValRat.of_int]; exact Nat.cast_nonneg _
    have key : -(padicValRat l (z (τ c))) ≤ (m : ℤ) := le_trans (by rw [← Int.natAbs_neg]; exact Int.le_natAbs)
      (Int.ofNat_le.mpr (le_trans (Finset.le_sup (f := fun c : S_rep ↦ (padicValRat l (z c)).natAbs) (Finset.mem_attach S_rep (τ c))) (Nat.le_add_left _ 1)))
    linarith
  intro Θ_S δ_q σ; let σ_q := ideleClassArtinMap F H (primeIdeleClass F q)
  let Iq : integralIdealsPrimeTo 𝔪 := ⟨q.asIdeal, (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mp hq_cop⟩
  have hσq_eq : rayClassArtinMap 𝔪 hadm (idealClass 𝔪 Iq) = σ_q := by
    rw [idealClass_apply, ← rayClassQuotient_primeIdeleClass (TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F 𝔪.support Iq)
      (TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support Iq), rayClassArtinMap_rayClassQuotient hadm]
  let τ' : Equiv.Perm (RayClassGroup 𝔪) := (e_rep.trans τ).trans e_rep.symm
  have hτ'_mul : ∀ b : RayClassGroup 𝔪, idealClass 𝔪 Iq * τ' b = b := fun b ↦ by
    have hτ'eq : (rep (τ' b)).1 = (τ (e_rep b)).1 := congrArg Subtype.val (e_rep.apply_symm_apply (τ (e_rep b)))
    have hrel' : RayRel F 𝔪.finitePart (Iq * rep (τ' b)).1 (rep b).1 := by
      change RayRel F 𝔣₀ (q.asIdeal * (rep (τ' b)).1) (rep b).1; rw [hτ'eq]
      exact rayRel_trans (by simpa only [mul_comm] using rayRel_mul_left (τ (e_rep b)).1 (rayRel_symm hrel_0)) (hτ (e_rep b))
    have heq := rayRel_idealClass_eq 𝔪 (I := Iq * rep (τ' b)) (J := rep b) hrel'; rwa [map_mul, hrep (τ' b), hrep b] at heq
  have hart_τ' : ∀ b, σ_q * rayClassArtinMap 𝔪 hadm (τ' b) = rayClassArtinMap 𝔪 hadm b := fun b ↦ by rw [← hσq_eq, ← map_mul, hτ'_mul b]
  have hΘ_eval : ∀ g, Θ_S.coeff g = ∑ b : RayClassGroup 𝔪, if rayClassArtinMap 𝔪 hadm b = g then z (e_rep b) else 0 := fun g ↦ by simp [Θ_S, MonoidAlgebra.coeff_sum, Finsupp.single_apply, hz_mod]
  have hcs : (MonoidAlgebra.single σ_q (Ideal.absNorm q.asIdeal : ℚ) * Θ_S).coeff σ = (Ideal.absNorm q.asIdeal : ℚ) * Θ_S.coeff (σ_q⁻¹ * σ) :=
    MonoidAlgebra.coeff_single_mul_eq_mul_coeff (σ_q⁻¹ * σ) fun _ _ ↦ ⟨fun h ↦ by rw [← h, inv_mul_cancel_left], fun h ↦ by rw [h, mul_inv_cancel_left]⟩
  have hcoeff : (δ_q * Θ_S).coeff σ = ∑ b : RayClassGroup 𝔪, if rayClassArtinMap 𝔪 hadm b = σ then z (e_rep b) - (Ideal.absNorm q.asIdeal : ℚ) * z (τ (e_rep b)) else 0 := by
    rw [show δ_q * Θ_S = Θ_S - MonoidAlgebra.single σ_q (Ideal.absNorm q.asIdeal : ℚ) * Θ_S by dsimp only [δ_q]; rw [sub_mul, one_mul],
      MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, hcs, hΘ_eval σ, hΘ_eval (σ_q⁻¹ * σ)]
    have hreind : (∑ b : RayClassGroup 𝔪, if rayClassArtinMap 𝔪 hadm b = σ_q⁻¹ * σ then z (e_rep b) else 0) =
        ∑ b : RayClassGroup 𝔪, if rayClassArtinMap 𝔪 hadm b = σ then z (τ (e_rep b)) else 0 := by
      refine (Fintype.sum_equiv τ' _ _ fun b ↦ ?_).symm
      have hcond : (rayClassArtinMap 𝔪 hadm (τ' b) = σ_q⁻¹ * σ) ↔ (rayClassArtinMap 𝔪 hadm b = σ) := by rw [← hart_τ' b]; exact ⟨fun h ↦ by rw [h, mul_inv_cancel_left], fun h ↦ by rw [← h, inv_mul_cancel_left]⟩
      have he : e_rep (τ' b) = τ (e_rep b) := e_rep.apply_symm_apply _; rw [hcond, he]
    rw [hreind, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
  rw [Padic.norm_le_one_iff_val_nonneg, Padic.valuation_ratCast, hcoeff]
  exact PositivityTheory.PfDRL.val_sum_nonneg _ _ fun b _ ↦ by split_ifs; exacts [hterm_val _, by simp]

private lemma norm_prod_one_sub_single_mul_le_one {l : ℕ} [Fact l.Prime]
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H]
    (s : Finset (HeightOneSpectrum (𝓞 F))) {A : MonoidAlgebra ℚ (H ≃ₐ[F] H)} (hA : ∀ σ, ‖(A.coeff σ : ℚ_[l])‖ ≤ 1) :
    ∀ σ, ‖(((∏ v ∈ s, (1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F v)) (Ideal.absNorm v.asIdeal : ℚ))) * A).coeff σ : ℚ_[l])‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hA
  | insert v t hvt ih =>
    intro σ; rw [Finset.prod_insert hvt, mul_assoc]
    set B := (∏ u ∈ t, (1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F u)) (Ideal.absNorm u.asIdeal : ℚ))) * A
    set σ_v := ideleClassArtinMap F H (primeIdeleClass F v)
    have hcs : (MonoidAlgebra.single σ_v (Ideal.absNorm v.asIdeal : ℚ) * B).coeff σ = (Ideal.absNorm v.asIdeal : ℚ) * B.coeff (σ_v⁻¹ * σ) :=
      MonoidAlgebra.coeff_single_mul_eq_mul_coeff (σ_v⁻¹ * σ) fun _ _ ↦ ⟨fun h ↦ by rw [← h, inv_mul_cancel_left], fun h ↦ by rw [h, mul_inv_cancel_left]⟩
    rw [sub_mul, one_mul, MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, hcs, Rat.cast_sub, Rat.cast_mul, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ih σ) ?_); rw [norm_neg, norm_mul]
    have hN : ‖((Ideal.absNorm v.asIdeal : ℚ) : ℚ_[l])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := l) (Ideal.absNorm v.asIdeal : ℤ)
    exact (mul_le_of_le_one_left (norm_nonneg _) hN).trans (ih _)

private lemma not_exists_isPrimitiveRoot_of_all_mem
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (T : Finset (HeightOneSpectrum (𝓞 F))) (hT_cond1 : NoRootsOfUnityCongOne F H T)
    {l : ℕ} (hl : l.Prime) (hl_mem : ∀ q ∈ T, (l : 𝓞 F) ∈ q.asIdeal) : ¬ ∃ η : H, IsPrimitiveRoot η l := by
  classical
  rintro ⟨η, hη⟩; have : Fact l.Prime := ⟨hl⟩; have : NeZero l := ⟨hl.ne_zero⟩
  let ζ₀ : 𝓞 H := ⟨η, hη.isIntegral hl.pos⟩
  have hζ₀ : IsPrimitiveRoot ζ₀ l := IsPrimitiveRoot.coe_submonoidClass_iff.mp hη
  let ζ : (𝓞 H)ˣ := ⟨ζ₀, ζ₀ ^ (l - 1), by rw [← pow_succ', Nat.sub_add_cancel hl.pos, hζ₀.pow_eq_one],
    by rw [← pow_succ, Nat.sub_add_cancel hl.pos, hζ₀.pow_eq_one]⟩
  have hζ_one : ζ = 1 := hT_cond1 ζ (isOfFinOrder_iff_pow_eq_one.mpr ⟨l, hl.pos, Units.ext (by simpa [ζ] using hζ₀.pow_eq_one)⟩) fun v hv w hw ↦ by
    have hl_w : (l : 𝓞 H) ∈ w.asIdeal := by have hv_mem := hl_mem v hv; rw [← hw] at hv_mem; simpa using hv_mem
    have hpoly := congrArg (Polynomial.eval (1 : 𝓞 H)) ((Polynomial.cyclotomic_prime (𝓞 H) l).symm.trans (Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ₀))
    have h1_eq : Polynomial.eval (1 : 𝓞 H) (∑ i ∈ Finset.range l, Polynomial.X ^ i) = (l : 𝓞 H) := by simp
    simp only [h1_eq, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hpoly; rw [hpoly] at hl_w
    have hex : ∀ s : Finset (𝓞 H), (∏ x ∈ s, (1 - x)) ∈ w.asIdeal → ∃ μ ∈ s, (1 : 𝓞 H) - μ ∈ w.asIdeal := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro h1; rw [Finset.prod_empty] at h1; exact absurd ((Ideal.eq_top_iff_one _).mpr h1) w.isMaximal.ne_top
      | insert μ s hμs ih =>
        intro h1; rw [Finset.prod_insert hμs] at h1
        exact (w.isPrime.mem_or_mem h1).elim (fun h ↦ ⟨μ, Finset.mem_insert_self μ s, h⟩)
          fun h ↦ let ⟨μ', hμ', hmem'⟩ := ih h; ⟨μ', Finset.mem_insert_of_mem hμ', hmem'⟩
    obtain ⟨μ, hμ_mem, h1μ⟩ := hex (primitiveRoots l (𝓞 H)) hl_w
    obtain ⟨i, -, hi⟩ := ((mem_primitiveRoots hl.pos).mp hμ_mem).eq_pow_of_pow_eq_one hζ₀.pow_eq_one
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (1 : 𝓞 H) μ i; rw [one_pow, hi] at hc
    have h1ζ : (1 : 𝓞 H) - ζ₀ ∈ w.asIdeal := by rw [hc]; exact w.asIdeal.mul_mem_right c h1μ
    simpa [ζ, neg_sub] using w.asIdeal.neg_mem h1ζ
  exact hη.ne_one hl.one_lt (congrArg (fun u : (𝓞 H)ˣ ↦ ((u : 𝓞 H) : H)) hζ_one)

private lemma exists_split_prime_not_one_mod_of_no_root
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS_ram : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    {l : ℕ} [Fact l.Prime] (hno_root : ¬ ∃ η : H, IsPrimitiveRoot η l) :
    ∃ q' : HeightOneSpectrum (𝓞 F), q' ∉ S ∧ (l : 𝓞 F) ∉ q'.asIdeal ∧
      ¬ (l : ℤ) ∣ (1 - (Ideal.absNorm q'.asIdeal : ℤ)) ∧ ideleClassArtinMap F H (primeIdeleClass F q') = 1 := by
  classical
  have hl : l.Prime := Fact.out; let : Algebra H New.Ω := (New.Ω.fieldEmb H).toAlgebra
  have : NeZero l := ⟨hl.ne_zero⟩; have : Fact (1 < l) := ⟨hl.one_lt⟩
  have hne1 : ∃ g₀ : Gal(New.Ω/H), New.cyclotomicCharMod New.Ω l g₀ ≠ 1 := by
    by_contra hall; push Not at hall; obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot New.Ω l
    have hfix : ∀ g : Gal(New.Ω/H), g • ζ = ζ := fun g ↦ by rw [New.smul_eq_pow_cyclotomicCharMod g hζ.pow_eq_one, hall g]; simp [ZMod.val_one]
    obtain ⟨η, hη⟩ := (inferInstance : New.IsProGalois Gal(New.Ω/H) H New.Ω).isInvariant.isInvariant ζ hfix
    exact hno_root ⟨η, (hη ▸ hζ).of_map_of_injective (algebraMap H New.Ω).injective⟩
  obtain ⟨g₀, hg₀⟩ := hne1
  let W : Set Gal(New.Ω/H) := {g : Gal(New.Ω/H) | New.cyclotomicCharMod New.Ω l g = New.cyclotomicCharMod New.Ω l g₀}
  have hW_open : IsOpen W := by
    have hker : IsOpen ((New.cyclotomicCharMod (Γ := Gal(New.Ω/H)) New.Ω l).ker : Set Gal(New.Ω/H)) := Fact.out
    have hEq : W = (fun g : Gal(New.Ω/H) ↦ g₀⁻¹ * g) ⁻¹' ((New.cyclotomicCharMod (Γ := Gal(New.Ω/H)) New.Ω l).ker : Set Gal(New.Ω/H)) := by
      ext g; simp only [W, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]; exact eq_comm
    rw [hEq]; exact hker.preimage (continuous_const.mul continuous_id)
  let B : ℕ := max l (S.sup fun v ↦ Ideal.absNorm v.asIdeal)
  obtain ⟨P, hP_not, hPq_prime, A, hAP, σ, hσW, hσ_frob, -⟩ := New.chebotarev hW_open ⟨g₀, rfl⟩
    (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 H) B)
  have hPq_gt : B < P.q := by by_contra hle; push Not at hle; exact hP_not hle
  let q' : HeightOneSpectrum (𝓞 F) := P.below F
  have hq'_norm : Ideal.absNorm q'.asIdeal = P.q := by
    have hpow : (Ideal.absNorm q'.asIdeal) ^ P.asIdeal.inertiaDeg (𝓞 F) = P.q := q'.asIdeal.absNorm_pow_inertiaDeg P.asIdeal
    rw [← hpow] at hPq_prime ⊢; rw [Nat.Prime.eq_one_of_pow hPq_prime, pow_one]
  have hq'_notS : q' ∉ S := fun hmem ↦ by
    have hle := (Finset.le_sup (f := fun v : HeightOneSpectrum (𝓞 F) ↦ Ideal.absNorm v.asIdeal) hmem).trans (le_max_right l _)
    change Ideal.absNorm q'.asIdeal ≤ B at hle; omega
  have hl_not_q' : (l : 𝓞 F) ∉ q'.asIdeal := not_mem_of_lt_absNorm_prime hl (hq'_norm ▸ hPq_prime) (hq'_norm ▸ lt_of_le_of_lt (le_max_left _ _) hPq_gt)
  have hAl : A.valuation (l : New.Ω) = 1 := by
    have hl_notP : (l : 𝓞 H) ∉ P.asIdeal := fun hm ↦ hl_not_q' (by change algebraMap (𝓞 F) (𝓞 H) (l : 𝓞 F) ∈ P.asIdeal; simpa using hm)
    exact le_antisymm ((ValuationSubring.valuation_le_one_iff A (l : New.Ω)).mpr (natCast_mem A l))
      (not_lt.mp fun hlt ↦ hl_notP ((hAP (l : 𝓞 H)).mp (by simpa using hlt)))
  have hndvd : ¬ (l : ℤ) ∣ (1 - (Ideal.absNorm q'.asIdeal : ℤ)) := by
    rw [hq'_norm]; intro ⟨t, ht⟩; apply hg₀; apply Units.ext
    rw [← hσW, hσ_frob.cyclotomicCharMod_eq hAl]
    have hZ : ((1 - (P.q : ℤ) : ℤ) : ZMod l) = 0 := by rw [ht, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    push_cast at hZ; exact (sub_eq_zero.mp hZ).symm
  have hP_lo : P.asIdeal.LiesOver q'.asIdeal := ⟨rfl⟩
  have : Algebra.IsUnramifiedAt (𝓞 F) P.asIdeal := hS_ram q' hq'_notS P.asIdeal P.isPrime hP_lo
  have hFrob_art := ideleClassArtinMap_isArithFrobAt H q' P.asIdeal
  have hFrob_one : IsArithFrobAt (𝓞 F) (1 : H ≃ₐ[F] H) P.asIdeal := fun y ↦ by
    have hcard_base : Nat.card (𝓞 F ⧸ P.asIdeal.under (𝓞 F)) = P.q := by rw [← hP_lo.over, ← Submodule.cardQuot_apply, ← Ideal.absNorm_of_ne_bot q'.ne_bot, hq'_norm]
    have hcard_top : Nat.card (𝓞 H ⧸ P.asIdeal) = P.q := by rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_of_ne_bot P.ne_bot]
    have : P.asIdeal.IsMaximal := P.isMaximal; let : Field (𝓞 H ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal; have : Fintype (𝓞 H ⧸ P.asIdeal) := Fintype.ofFinite _
    have hft : Fintype.card (𝓞 H ⧸ P.asIdeal) = P.q := by rw [← Nat.card_eq_fintype_card, hcard_top]
    rw [hcard_base]; change (1 : H ≃ₐ[F] H) • y - y ^ P.q ∈ P.asIdeal; rw [one_smul, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, ← hft, FiniteField.pow_card, sub_self]
  have : FaithfulSMul (H ≃ₐ[F] H) (𝓞 H) := ⟨fun {τ₁ τ₂} h ↦ AlgEquiv.ext fun y ↦ by
    obtain ⟨a, b', _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 H) y
    have ha : τ₁ (a : H) = τ₂ (a : H) := congrArg Subtype.val (h a); have hb' : τ₁ (b' : H) = τ₂ (b' : H) := congrArg Subtype.val (h b')
    change τ₁ ((a : H) / (b' : H)) = τ₂ ((a : H) / (b' : H)); rw [map_div₀, map_div₀, ha, hb']⟩
  have hP_nzd : P.asIdeal.primeCompl ≤ nonZeroDivisors (𝓞 H) := fun y hy ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hy (h0 ▸ P.asIdeal.zero_mem)
  exact ⟨q', hq'_notS, hl_not_q', hndvd, hFrob_art.eq_of_isUnramifiedAt hP_nzd hFrob_one⟩

end Helpers

/-- **Unconditional Deligne–Ribet / Cassou-Noguès Stickelberger integrality** (DK eq. (2),
`bs-refs/dk.txt` L151–153): for any totally real `F`, finite abelian extension `H / F`, finite
sets `S, T` of finite primes of `F` with `S ⊇ S_ram(H/F)`, `Disjoint S T`, and
`NoRootsOfUnityCongOne F H T`, there exists an integral Stickelberger element
`Θ_sharp ∈ ℤ[Gal(H/F)]` satisfying `IsStickelbergerSharpT F H S T Θ_sharp`. -/
theorem exists_stickelbergerSharpT
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H]
    (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (hST : Disjoint S T) (hT_cond1 : NoRootsOfUnityCongOne F H T) :
    ∃ Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H), IsStickelbergerSharpT F H S T Θ_sharp := by
  classical
  obtain ⟨Θ_Q, hΘ_Q⟩ := exists_stickelbergerSharpAtOneSubT F H S T hS_ram hST le_rfl
  obtain ⟨𝔪, hreal, hsupp, hadm⟩ := exists_admissible_fullRealModulus S hS_ram
  let : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite (RayClassGroup 𝔪)
  let Θ_S : MonoidAlgebra ℚ (H ≃ₐ[F] H) := ∑ c : RayClassGroup 𝔪, MonoidAlgebra.single (rayClassArtinMap 𝔪 hadm c) (rayZetaValMod 𝔪 c 1 le_rfl)
  have hchar_rat : ∀ (X : MonoidAlgebra ℚ (H ≃ₐ[F] H)) (χ : (H ≃ₐ[F] H) →* ℂˣ),
      χ.charEval (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Rat.castHom ℂ) X) = ∑ σ : H ≃ₐ[F] H, (X.coeff σ : ℂ) * (χ σ : ℂ) := fun X χ ↦ by
    have hsum : X = ∑ σ : H ≃ₐ[F] H, MonoidAlgebra.single σ (X.coeff σ) := by ext τ; simp [MonoidAlgebra.coeff_sum]
    nth_rw 1 [hsum]; simp only [map_sum, MonoidAlgebra.mapRingHom_single]; exact Finset.sum_congr rfl fun σ _ ↦ by simp [MonoidHom.charEval]
  have heval_ΘS : ∀ χ : (H ≃ₐ[F] H) →* ℂˣ, χ.charEval (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Rat.castHom ℂ) Θ_S) =
      sDepletedHeckeL S (galCharToHecke F H χ) (galCharToHecke_isFiniteOrder F H χ) 0 := fun χ ↦ by
    rw [hchar_rat]
    have hΘS : ∀ σ, (Θ_S.coeff σ : ℂ) = ∑ c : RayClassGroup 𝔪, if rayClassArtinMap 𝔪 hadm c = σ then (rayZetaValMod 𝔪 c 1 le_rfl : ℂ) else 0 :=
      fun σ ↦ by simp [Θ_S, MonoidAlgebra.coeff_sum, Finsupp.single_apply, Rat.cast_sum, apply_ite (Rat.cast : ℚ → ℂ)]
    simp_rw [hΘS, Finset.sum_mul]; have hL0 := sDepletedHeckeL_galCharToHecke_eq_rayZetaSum S χ 𝔪 hreal hsupp hadm (n := 1) le_rfl
    norm_num at hL0; rw [Finset.sum_comm, hL0]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [Finset.sum_eq_single (rayClassArtinMap 𝔪 hadm c)] <;> simp (config := {contextual := true}) [mul_comm, eq_comm]
  have heval_euler : ∀ (s : Finset (HeightOneSpectrum (𝓞 F))) (_ : Disjoint S s) (χ : (H ≃ₐ[F] H) →* ℂˣ),
      χ.charEval (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Rat.castHom ℂ) (∏ v ∈ s, (1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F v)) (Ideal.absNorm v.asIdeal : ℚ)))) =
        ∏ v ∈ s, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) * localEulerCoeff (galCharToHecke F H χ) v) := by
    intro s hs χ; rw [map_prod, map_prod]; refine Finset.prod_congr rfl fun v hv ↦ ?_
    rw [map_sub, map_one, map_sub, map_one, MonoidAlgebra.mapRingHom_single]
    have hloc : localEulerCoeff (galCharToHecke F H χ) v = (χ (ideleClassArtinMap F H (primeIdeleClass F v)) : ℂ) := by
      unfold localEulerCoeff; exact (New.Tower.alpogeCoeff_asIdeal_eq _ (galCharToHecke_isFiniteOrder F H χ) v).symm.trans
        (coeff_galCharToHecke_of_isUnramifiedIn χ v (hS_ram v (Finset.disjoint_right.mp hs hv)))
    rw [hloc]; simp [MonoidHom.charEval]
  have hlocal : ∀ (l : ℕ) [Fact l.Prime] (σ : H ≃ₐ[F] H), ‖(Θ_Q.coeff σ : ℚ_[l])‖ ≤ 1 := by
    intro l _ σ; have hl : l.Prime := Fact.out
    by_cases hcase : ∃ q ∈ T, (l : 𝓞 F) ∉ q.asIdeal
    · obtain ⟨q, hqT, hl_not_q⟩ := hcase; have hq_notS : q ∉ S := Finset.disjoint_right.mp hST hqT
      let δ_q := 1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F q)) (Ideal.absNorm q.asIdeal : ℚ)
      let Θ' := (∏ v ∈ T.erase q, (1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F v)) (Ideal.absNorm v.asIdeal : ℚ))) * (δ_q * Θ_S)
      have hΘ'_spec : IsStickelbergerSharpAtOneSubT F H S T 1 Θ' := fun χ ↦ by
        rw [← hchar_rat, map_mul, map_mul, map_mul, map_mul, heval_euler (T.erase q) (hST.mono_right (Finset.erase_subset q T)) χ,
          show δ_q = ∏ v ∈ ({q} : Finset _), (1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F v)) (Ideal.absNorm v.asIdeal : ℚ)) from (Finset.prod_singleton _ _).symm,
          heval_euler {q} (Finset.disjoint_singleton_right.mpr hq_notS) χ, heval_ΘS χ]
        simp only [smoothedLValueAtOneSubT, Finset.prod_singleton, Nat.cast_one, Int.cast_one, sub_self, pow_one]
        rw [← mul_assoc, Finset.prod_erase_mul T _ hqT, mul_comm]
      rw [isStickelbergerSharpAtOneSubT_unique F H S T 1 hΘ_Q hΘ'_spec]
      exact norm_prod_one_sub_single_mul_le_one (T.erase q) (padic_norm_smoothed_le_one 𝔪 hreal hadm q (hsupp ▸ hq_notS) hl_not_q) σ
    · push Not at hcase
      obtain ⟨q', hq'_notS, hl_not_q', hndvd, hσq'_eq1⟩ := exists_split_prime_not_one_mod_of_no_root S hS_ram (not_exists_isPrimitiveRoot_of_all_mem T hT_cond1 hl hcase)
      let δ_q' := 1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F q')) (Ideal.absNorm q'.asIdeal : ℚ)
      let Θ' := (∏ v ∈ T, (1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F v)) (Ideal.absNorm v.asIdeal : ℚ))) * (δ_q' * Θ_S)
      let c : ℤ := 1 - (Ideal.absNorm q'.asIdeal : ℤ)
      have hsmul_eq : (c : ℚ) • Θ_Q = Θ' := by
        let : NeZero (Monoid.exponent (H ≃ₐ[F] H)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
        have heq := TauCeti.eq_of_forall_charEval_eq (O := ℂ) (G := H ≃ₐ[F] H) (x := MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Rat.castHom ℂ) ((c : ℚ) • Θ_Q))
          (y := MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Rat.castHom ℂ) Θ') fun χ ↦ by
            rw [hchar_rat]; simp only [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_assoc]; rw [← Finset.mul_sum]
            rw [hΘ_Q χ, map_mul, map_mul, map_mul, map_mul, heval_euler T hST χ,
              show δ_q' = ∏ v ∈ ({q'} : Finset _), (1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F v)) (Ideal.absNorm v.asIdeal : ℚ)) from (Finset.prod_singleton _ _).symm,
              heval_euler {q'} (Finset.disjoint_singleton_right.mpr hq'_notS) χ, heval_ΘS χ]
            have hloc_q' : localEulerCoeff (galCharToHecke F H χ) q' = 1 := by
              unfold localEulerCoeff; rw [(New.Tower.alpogeCoeff_asIdeal_eq _ (galCharToHecke_isFiniteOrder F H χ) q').symm,
                coeff_galCharToHecke_of_isUnramifiedIn χ q' (hS_ram q' hq'_notS), hσq'_eq1, map_one, Units.val_one]
            simp only [smoothedLValueAtOneSubT, Finset.prod_singleton, hloc_q', mul_one, Nat.cast_one, Int.cast_one, sub_self, pow_one, c]; push_cast; ring
        ext τ; exact Rat.cast_injective (α := ℂ) (by simpa using congrArg (fun x : MonoidAlgebra ℂ (H ≃ₐ[F] H) ↦ x.coeff τ) heq)
      have hc_norm : ‖(c : ℚ_[l])‖ = 1 := by
        rw [Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr fun h0 ↦ hndvd (by dsimp only [c] at h0; rw [h0]; exact dvd_zero _))]
        have hv : (c : ℚ_[l]).valuation = 0 := by
          rw [show (c : ℚ_[l]) = ((c : ℚ) : ℚ_[l]) by simp, Padic.valuation_ratCast, padicValRat.of_int, padicValInt, multiplicity_eq_zero_of_not_dvd (by rwa [← Int.natCast_dvd])]; rfl
        simp [hv]
      have hmul_eq : (c : ℚ_[l]) * (Θ_Q.coeff σ : ℚ_[l]) = (Θ'.coeff σ : ℚ_[l]) := by
        simpa [MonoidAlgebra.coeff_smul] using congrArg (fun x : MonoidAlgebra ℚ (H ≃ₐ[F] H) ↦ (x.coeff σ : ℚ_[l])) hsmul_eq
      calc ‖(Θ_Q.coeff σ : ℚ_[l])‖ = ‖(c : ℚ_[l])‖ * ‖(Θ_Q.coeff σ : ℚ_[l])‖ := by rw [hc_norm, one_mul]
        _ = ‖(Θ'.coeff σ : ℚ_[l])‖ := by rw [← norm_mul, hmul_eq]
        _ ≤ 1 := norm_prod_one_sub_single_mul_le_one T (padic_norm_smoothed_le_one 𝔪 hreal hadm q' (hsupp ▸ hq'_notS) hl_not_q') σ
  choose coeffZ hcoeffZ using fun σ ↦ exists_intCast_eq_of_forall_prime_norm_padic_le_one (q := Θ_Q.coeff σ) (fun l _ ↦ hlocal l σ)
  let Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H) := ∑ σ : H ≃ₐ[F] H, MonoidAlgebra.single σ (coeffZ σ)
  refine ⟨Θ_sharp, fun χ ↦ ?_⟩; rw [← smoothedLValueAtOneSubT_one, ← hΘ_Q χ]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [show (Θ_sharp.coeff σ : ℂ) = (Θ_Q.coeff σ : ℂ) by have h1 : Θ_sharp.coeff σ = coeffZ σ := (by simp [Θ_sharp, MonoidAlgebra.coeff_sum, Finsupp.single_apply]); rw [h1, ← Rat.cast_intCast (α := ℂ) (coeffZ σ), hcoeffZ σ]]

end Lib.BrumerStark.ClassNumber
