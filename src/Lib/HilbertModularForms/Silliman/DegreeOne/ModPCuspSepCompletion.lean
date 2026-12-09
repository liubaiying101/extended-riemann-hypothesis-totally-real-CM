module

public import Lib.HilbertModularForms.Geometry.Engine.AnalyticallyNormalOfGRing
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartIso
public import Lib.HilbertModularForms.Silliman.DegreeOne.ModPCuspSepHelpers
public import Lib.HilbertModularForms.Silliman.DegreeOne.ModPCuspSepRing
public import TauCeti.RingTheory.KrullDimension.Basic
import Lib.Speed
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.PowerSeries.AdicComplete
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Analytical Normality Completion Proof for Mod-`𝔭` Cusp Separation (`g = 1`)

Proves `cuspEvalHom_eq_of_residue_eq`: for `N = pe * m` (`Nat.Coprime m pe`, `3 ≤ N`) and cusps
`A₁, A₂ ∈ SL(2, ℤ)` with `pe ∣ Aᵢ 1 0`, if `cuspEvalHom ... A₁` and `cuspEvalHom ... A₂` agree
modulo `maximalIdeal B.RLoc` on `infinityChart B.RLoc (jUnit hmN)`, then they are equal everywhere.
-/

@[expose] public section

noncomputable section

open CongruenceSubgroup IsLocalRing TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
  TauCeti.Ring Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups nonZeroDivisors
namespace Lib.HilbertModularForms.Silliman.DegreeOne
section CompletionSeparation

variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

private lemma adicCompletionLiftQuotHom_of_apply {A B : Type} [CommRing A] [CommRing B]
    (I : Ideal A) (J : Ideal B) (f : A →+* B) (hf : I.map f ≤ J) (a : A) :
    adicCompletionLiftQuotHom I J f hf (AdicCompletion.of I A a) = AdicCompletion.of J B (f a) :=
  AdicCompletion.ext fun n ↦ adicCompletionLiftQuotHom_val I J f hf (AdicCompletion.of I A a) n a rfl

omit [NeZero m] in
private lemma lift_ps_to_completion (B : RLocCyclotomicBridge p hm hcop E)
    {A_inf : Type} [CommRing A_inf] [IsNoetherianRing A_inf] [Algebra B.RLoc A_inf]
    (𝔪 : Ideal A_inf) [𝔪.IsMaximal]
    (ps : A_inf →ₐ[B.RLoc] PowerSeries B.RLoc)
    (hmem_m : ∀ x : A_inf,
      x ∈ 𝔪 ↔ PowerSeries.constantCoeff (ps x) ∈ maximalIdeal B.RLoc) :
    let R_𝔪 := Localization.AtPrime 𝔪
    let _ : IsNoetherianRing R_𝔪 := IsLocalization.isNoetherianRing 𝔪.primeCompl R_𝔪 inferInstance
    let R_𝔪_hat := AdicCompletion (maximalIdeal R_𝔪) R_𝔪
    let S_ps := PowerSeries (OUnr B)
    ∃ Ψ : R_𝔪_hat →+* S_ps,
      (∀ x : A_inf, Ψ (AdicCompletion.of (maximalIdeal R_𝔪) R_𝔪 (algebraMap A_inf R_𝔪 x)) =
        (ps x).map (algebraMap B.RLoc (OUnr B))) ∧
      (maximalIdeal R_𝔪_hat).map Ψ ≤ maximalIdeal S_ps := by
  intro R_𝔪 _ R_𝔪_hat S_ps
  let _ : IsAdicComplete (maximalIdeal S_ps) S_ps := PowerSeries.isAdicComplete_maximalIdeal
  let fi : A_inf →+* S_ps :=
    (PowerSeries.map (algebraMap B.RLoc (OUnr B))).comp ps.toRingHom
  have hconst_fi (x : A_inf) :
      PowerSeries.constantCoeff (fi x) =
        algebraMap B.RLoc (OUnr B) (PowerSeries.constantCoeff (ps x)) := rfl
  have hunit : ∀ s : 𝔪.primeCompl, IsUnit (fi s.1) := fun s ↦ by
    rw [PowerSeries.isUnit_iff_constantCoeff, hconst_fi]
    have hnu : PowerSeries.constantCoeff (ps s.1) ∉ maximalIdeal B.RLoc :=
      fun hm_mem ↦ s.2 ((hmem_m s.1).mpr hm_mem)
    exact (IsLocalRing.notMem_maximalIdeal.mp hnu).map (algebraMap B.RLoc (OUnr B))
  let gi : R_𝔪 →+* S_ps := IsLocalization.lift hunit
  have hgi_max : (maximalIdeal R_𝔪).map gi ≤ maximalIdeal S_ps := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    obtain ⟨⟨x, s⟩, hzs⟩ := IsLocalization.surj 𝔪.primeCompl z
    have hxs : algebraMap A_inf R_𝔪 x = z * algebraMap A_inf R_𝔪 s.1 := hzs.symm
    have hx_loc : algebraMap A_inf R_𝔪 x ∈ maximalIdeal R_𝔪 := hxs ▸ Ideal.mul_mem_right _ _ hz
    have hx_m : x ∈ 𝔪 := by
      rwa [← IsLocalization.AtPrime.under_maximalIdeal R_𝔪 𝔪, Ideal.mem_under]
    have hgz_eq : gi z * fi s.1 = fi x := by
      rw [← IsLocalization.lift_eq (M := 𝔪.primeCompl) (S := R_𝔪) hunit s.1, ← map_mul, ← hxs,
        IsLocalization.lift_eq (M := 𝔪.primeCompl) (S := R_𝔪) hunit x]
    have hfx_max : fi x ∈ maximalIdeal S_ps := by
      rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap, hconst_fi,
        AdicCompletion.maximalIdeal_eq_map (R := B.RLoc)]
      exact Ideal.mem_map_of_mem _ ((hmem_m x).mp hx_m)
    change gi z ∈ maximalIdeal S_ps
    rw [← Ideal.unit_mul_mem_iff_mem _ (hunit s), mul_comm, hgz_eq]
    exact hfx_max
  have hbij : Function.Bijective (algebraMap S_ps (AdicCompletion (maximalIdeal S_ps) S_ps)) :=
    (show (algebraMap S_ps (AdicCompletion (maximalIdeal S_ps) S_ps) : S_ps → _) =
        AdicCompletion.of (maximalIdeal S_ps) S_ps from
      funext (AdicCompletion.algebraMap_apply (I := maximalIdeal S_ps) (S := S_ps))) ▸
      AdicCompletion.of_bijective (maximalIdeal S_ps) S_ps
  let eComp : AdicCompletion (maximalIdeal S_ps) S_ps ≃+* S_ps :=
    (RingEquiv.ofBijective _ hbij).symm
  have heComp_of (w : S_ps) : eComp (AdicCompletion.of (maximalIdeal S_ps) S_ps w) = w :=
    (RingEquiv.ofBijective _ hbij).left_inv w
  let Ψ : R_𝔪_hat →+* S_ps :=
    eComp.toRingHom.comp (adicCompletionLiftQuotHom (maximalIdeal R_𝔪) (maximalIdeal S_ps) gi hgi_max)
  have _ : IsLocalRing R_𝔪_hat :=
    TauCeti.AdicCompletion.isLocalRing_of_le (R := R_𝔪) le_rfl (IsNoetherian.noetherian _)
  refine ⟨Ψ, fun x ↦ ?_, ?_⟩
  · change eComp (adicCompletionLiftQuotHom (maximalIdeal R_𝔪) (maximalIdeal S_ps) gi hgi_max
      (AdicCompletion.of (maximalIdeal R_𝔪) R_𝔪 (algebraMap A_inf R_𝔪 x))) = fi x
    rw [adicCompletionLiftQuotHom_of_apply, heComp_of]
    exact IsLocalization.lift_eq hunit x
  · rw [Ideal.map_le_iff_le_comap, TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le (R := R_𝔪)
      le_rfl (IsNoetherian.noetherian _), Ideal.map_le_iff_le_comap]
    intro z hz
    rw [Ideal.mem_comap, Ideal.mem_comap]
    change eComp (adicCompletionLiftQuotHom (maximalIdeal R_𝔪) (maximalIdeal S_ps) gi hgi_max
      (AdicCompletion.of (maximalIdeal R_𝔪) R_𝔪 z)) ∈ maximalIdeal S_ps
    rw [adicCompletionLiftQuotHom_of_apply, heComp_of]
    exact hgi_max (Ideal.mem_map_of_mem gi hz)

private lemma exists_div_eq_of_isIntegral {R S : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing S] [IsDomain S]
    (Ψ : R →+* S) (hΨ : Function.Injective Ψ)
    (hS_int : ∀ y : S, IsIntegral Ψ.range y)
    {a J : R} (hJ : J ≠ 0) {y : S} (hpow : Ψ a = Ψ J * y) :
    ∃ w : R, a = J * w := by
  obtain ⟨P, hP_mon, hP_eval⟩ := hS_int y
  let e : R ≃+* Ψ.range := RingEquiv.ofBijective Ψ.rangeRestrict
    ⟨fun r₁ r₂ h ↦ hΨ (congrArg Subtype.val h), Ψ.rangeRestrict_surjective⟩
  let Q : Polynomial R := P.map e.symm.toRingHom
  have hQ_mon : Q.Monic := hP_mon.map e.symm.toRingHom
  have hdeg : Q.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff e.symm.toRingHom
      (by rw [hP_mon.leadingCoeff]; exact isUnit_one)
  have hcoeff (i : ℕ) : Ψ (Q.coeff i) = (P.coeff i : S) := by
    rw [Polynomial.coeff_map]
    exact congrArg Subtype.val (e.apply_symm_apply (P.coeff i))
  let d := Q.natDegree
  have hS0 : ∑ i ∈ Finset.range (d + 1), Q.coeff i * J ^ (d - i) * a ^ i = 0 := by
    apply hΨ
    rw [map_sum, map_zero]
    have hterm : ∀ i ∈ Finset.range (d + 1),
        Ψ (Q.coeff i * J ^ (d - i) * a ^ i) = (Ψ J) ^ d * ((P.coeff i : S) * y ^ i) := fun i hi ↦ by
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [map_mul, map_mul, map_pow, map_pow, hcoeff, hpow, mul_pow]
      calc (P.coeff i : S) * Ψ J ^ (d - i) * (Ψ J ^ i * y ^ i)
          = (Ψ J ^ (d - i) * Ψ J ^ i) * ((P.coeff i : S) * y ^ i) := by ring
        _ = Ψ J ^ d * ((P.coeff i : S) * y ^ i) := by rw [← pow_add, Nat.sub_add_cancel hid]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    dsimp only [d]
    rw [hdeg, show ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : S) * y ^ i =
        Polynomial.eval₂ (algebraMap Ψ.range S) y P from
      (Polynomial.eval₂_eq_sum_range (algebraMap Ψ.range S) y).symm, hP_eval, mul_zero]
  let z_frac : FractionRing R := algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) J
  have hJ_nz' : algebraMap R (FractionRing R) J ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hJ
  have hz_eval : Polynomial.eval₂ (algebraMap R (FractionRing R)) z_frac Q = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero d hJ_nz')
    rw [mul_zero, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range (d + 1),
        algebraMap R (FractionRing R) J ^ d * (algebraMap R (FractionRing R) (Q.coeff i) * z_frac ^ i) =
          algebraMap R (FractionRing R) (Q.coeff i * J ^ (d - i) * a ^ i) := fun i hi ↦ by
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      dsimp only [z_frac]
      rw [div_pow, map_mul, map_mul, map_pow, map_pow,
        show algebraMap R (FractionRing R) J ^ d =
          algebraMap R (FractionRing R) J ^ (d - i) * algebraMap R (FractionRing R) J ^ i from by
            rw [← pow_add, Nat.sub_add_cancel hid]]
      field_simp [pow_ne_zero i hJ_nz']
    rw [Finset.sum_congr rfl hterm, ← map_sum, hS0, map_zero]
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp ⟨Q, hQ_mon, hz_eval⟩
  refine ⟨w, IsFractionRing.injective R (FractionRing R) ?_⟩
  rw [map_mul, hw]; dsimp only [z_frac]; rw [mul_div_cancel₀ _ hJ_nz']

omit [NeZero m] in
private lemma cuspEval_eq_of_residue_eq_abstract (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] {A_inf : Type} [CommRing A_inf] [IsDomain A_inf]
    [IsIntegrallyClosed A_inf] [IsNoetherianRing A_inf] [IsGRing A_inf] [Algebra B.RLoc A_inf]
    (hdimA : ringKrullDim A_inf = 2)
    (ps₁ ps₂ : A_inf →ₐ[B.RLoc] PowerSeries B.RLoc)
    (J : A_inf) (hJ₁ : ps₁ J = jInvPSN B.RLoc N) (hJ₂ : ps₂ J = jInvPSN B.RLoc N)
    (hres : ∀ x,
      IsLocalRing.residue B.RLoc (PowerSeries.constantCoeff (ps₁ x)) =
        IsLocalRing.residue B.RLoc (PowerSeries.constantCoeff (ps₂ x))) :
    ∀ x, PowerSeries.constantCoeff (ps₁ x) = PowerSeries.constantCoeff (ps₂ x) := by
  let ev₁ : A_inf →+* B.RLoc := PowerSeries.constantCoeff.comp ps₁.toRingHom
  let π : A_inf →+* ResidueField B.RLoc := (IsLocalRing.residue B.RLoc).comp ev₁
  have hπ_surj : Function.Surjective π := fun y ↦ by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
    refine ⟨algebraMap B.RLoc A_inf r, ?_⟩
    simp [π, ev₁, ps₁.commutes r, PowerSeries.algebraMap_eq]
  let 𝔪 : Ideal A_inf := RingHom.ker π
  have _ : 𝔪.IsMaximal := RingHom.ker_isMaximal_of_surjective π hπ_surj
  let R_𝔪 := Localization.AtPrime 𝔪
  have _ : IsNoetherianRing R_𝔪 := IsLocalization.isNoetherianRing 𝔪.primeCompl R_𝔪 inferInstance
  have _ : IsDomain R_𝔪 := IsLocalization.isDomain_localization 𝔪.primeCompl_le_nonZeroDivisors
  have _ : IsIntegrallyClosed R_𝔪 :=
    isIntegrallyClosed_of_isLocalization R_𝔪 𝔪.primeCompl 𝔪.primeCompl_le_nonZeroDivisors
  have _ : IsGRing R_𝔪 := IsGRing.of_isLocalization (R := A_inf) 𝔪.primeCompl
  let R_𝔪_hat := AdicCompletion (maximalIdeal R_𝔪) R_𝔪
  obtain ⟨hdom_hat, hic_hat⟩ := isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing (R := R_𝔪)
  have _ : IsLocalRing R_𝔪_hat :=
    TauCeti.AdicCompletion.isLocalRing_of_le (R := R_𝔪) le_rfl (IsNoetherian.noetherian _)
  have _ : IsAdicComplete (maximalIdeal R_𝔪_hat) R_𝔪_hat := by
    rw [TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le (R := R_𝔪) le_rfl
      (IsNoetherian.noetherian _)]
    exact AdicCompletion.isAdicComplete_self (maximalIdeal R_𝔪) (IsNoetherian.noetherian _)
  let S_ps := PowerSeries (OUnr B)
  have _ : IsAdicComplete (maximalIdeal S_ps) S_ps := PowerSeries.isAdicComplete_maximalIdeal
  have hdimS : ringKrullDim S_ps = 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  have hmem₁ : ∀ x : A_inf,
      x ∈ 𝔪 ↔ PowerSeries.constantCoeff (ps₁ x) ∈ maximalIdeal B.RLoc := fun x ↦ by
    rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff]; rfl
  have hmem₂ : ∀ x : A_inf,
      x ∈ 𝔪 ↔ PowerSeries.constantCoeff (ps₂ x) ∈ maximalIdeal B.RLoc := fun x ↦ by
    rw [hmem₁ x, ← IsLocalRing.residue_eq_zero_iff, ← IsLocalRing.residue_eq_zero_iff, hres x]
  obtain ⟨Ψ₁, hΨ₁_of, hΨ₁_max⟩ := lift_ps_to_completion B 𝔪 ps₁ hmem₁
  obtain ⟨Ψ₂, hΨ₂_of, hΨ₂_max⟩ := lift_ps_to_completion B 𝔪 ps₂ hmem₂
  have hB_max : (maximalIdeal B.RLoc).map ((algebraMap A_inf R_𝔪).comp (algebraMap B.RLoc A_inf)) ≤
      maximalIdeal R_𝔪 := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    have hb_m : algebraMap B.RLoc A_inf b ∈ 𝔪 :=
      (hmem₁ _).mpr (by simpa [ps₁.commutes b, PowerSeries.algebraMap_eq] using hb)
    exact (Ideal.ext_iff.mp (IsLocalization.AtPrime.under_maximalIdeal R_𝔪 𝔪) _).mpr hb_m
  let α₀ : OUnr B →+* R_𝔪_hat :=
    adicCompletionLiftQuotHom (maximalIdeal B.RLoc) (maximalIdeal R_𝔪)
      ((algebraMap A_inf R_𝔪).comp (algebraMap B.RLoc A_inf)) hB_max
  have hα₀_max : (maximalIdeal (OUnr B)).map α₀ ≤ maximalIdeal R_𝔪_hat := by
    rw [Ideal.map_le_iff_le_comap, AdicCompletion.maximalIdeal_eq_map (R := B.RLoc),
      Ideal.map_le_iff_le_comap]
    intro b hb
    change α₀ (AdicCompletion.of (maximalIdeal B.RLoc) B.RLoc b) ∈ maximalIdeal R_𝔪_hat
    rw [adicCompletionLiftQuotHom_of_apply, TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le
      (R := R_𝔪) le_rfl (IsNoetherian.noetherian _)]
    exact Ideal.mem_map_of_mem _ (hB_max (Ideal.mem_map_of_mem _ hb))
  have hΨα (Ψ : R_𝔪_hat →+* S_ps)
      (hΨ_max : (maximalIdeal R_𝔪_hat).map Ψ ≤ maximalIdeal S_ps)
      (hB_comm : ∀ b : B.RLoc,
        Ψ (AdicCompletion.of (maximalIdeal R_𝔪) R_𝔪
            (algebraMap A_inf R_𝔪 (algebraMap B.RLoc A_inf b))) =
          PowerSeries.C (AdicCompletion.of (maximalIdeal B.RLoc) B.RLoc b)) :
      Ψ.comp α₀ = PowerSeries.C := by
    refine eq_of_eq_on_of_adicCompletion (maximalIdeal B.RLoc) (IsNoetherian.noetherian _)
      (maximalIdeal S_ps) (Ψ.comp α₀) PowerSeries.C (fun b ↦ ?_) ?_ ?_
    · rw [RingHom.comp_apply, adicCompletionLiftQuotHom_of_apply]; exact hB_comm b
    · rw [← Ideal.map_map, ← AdicCompletion.maximalIdeal_eq_map (R := B.RLoc)]
      exact (Ideal.map_mono hα₀_max).trans hΨ_max
    · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro b hb
      rw [Ideal.mem_comap, Ideal.mem_comap, TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff,
        Ideal.mem_comap, PowerSeries.constantCoeff_C, AdicCompletion.maximalIdeal_eq_map (R := B.RLoc)]
      exact Ideal.mem_map_of_mem _ hb
  have hΨ₁α : Ψ₁.comp α₀ = PowerSeries.C := hΨα Ψ₁ hΨ₁_max fun b ↦ by
    rw [hΨ₁_of]; simp [ps₁.commutes b, PowerSeries.algebraMap_eq, AdicCompletion.algebraMap_apply]
  have hΨ₂α : Ψ₂.comp α₀ = PowerSeries.C := hΨα Ψ₂ hΨ₂_max fun b ↦ by
    rw [hΨ₂_of]; simp [ps₂.commutes b, PowerSeries.algebraMap_eq, AdicCompletion.algebraMap_apply]
  have hJ_m : J ∈ 𝔪 := by rw [hmem₁, hJ₁, jInvPSN_constantCoeff]; exact zero_mem _
  let Jhat : R_𝔪_hat := AdicCompletion.of (maximalIdeal R_𝔪) R_𝔪 (algebraMap A_inf R_𝔪 J)
  have hJhat_max : Jhat ∈ maximalIdeal R_𝔪_hat := by
    rw [TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le (R := R_𝔪) le_rfl (IsNoetherian.noetherian _)]
    have hJ_loc : algebraMap A_inf R_𝔪 J ∈ maximalIdeal R_𝔪 := by
      rwa [← IsLocalization.AtPrime.under_maximalIdeal R_𝔪 𝔪, Ideal.mem_under] at hJ_m
    exact Ideal.mem_map_of_mem _ hJ_loc
  have hΨ₁J : Ψ₁ Jhat = jInvPSN (OUnr B) N := by rw [hΨ₁_of J, hJ₁, jInvPSN_map]
  have hΨ₂J : Ψ₂ Jhat = jInvPSN (OUnr B) N := by rw [hΨ₂_of J, hJ₂, jInvPSN_map]
  let f : S_ps →+* R_𝔪_hat :=
    powerSeriesEvalCompleteRingHom (maximalIdeal R_𝔪_hat) α₀ Jhat hJhat_max
  have hΨ₁f : ∀ p : S_ps, Ψ₁ (f p) = p.subst (jInvPSN (OUnr B) N) := fun q ↦ by
    refine sub_eq_zero.mp <| IsHausdorff.haus (I := maximalIdeal S_ps) inferInstance
      (Ψ₁ (f q) - q.subst (jInvPSN (OUnr B) N)) fun n ↦ ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    have hrem1 : Ψ₁ (f q) -
          (∑ k ∈ Finset.range n, PowerSeries.C (q.coeff k) * (jInvPSN (OUnr B) N) ^ k) ∈
        (maximalIdeal S_ps) ^ n := by
      have hsub := powerSeriesEvalCompleteRingHom_sub_partial_mem
        (maximalIdeal R_𝔪_hat) α₀ Jhat hJhat_max q n
      have hmap := Ideal.pow_right_mono hΨ₁_max n
        (Ideal.map_pow Ψ₁ (maximalIdeal R_𝔪_hat) n ▸ Ideal.mem_map_of_mem Ψ₁ hsub)
      simpa only [map_sub, map_sum, map_mul, map_pow, ← RingHom.comp_apply Ψ₁ α₀, hΨ₁α, hΨ₁J]
        using hmap
    have hrem2 : q.subst (jInvPSN (OUnr B) N) -
        (∑ k ∈ Finset.range n, PowerSeries.C (q.coeff k) * (jInvPSN (OUnr B) N) ^ k) ∈
        (maximalIdeal S_ps) ^ n := by
      have hX_mem : (PowerSeries.X : S_ps) ∈ maximalIdeal S_ps := by
        rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap,
          PowerSeries.constantCoeff_X]
        exact zero_mem _
      exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow hX_mem n)
        (constantCoeff_subst_jInvPSN_sub N q n)
    have hdiff : Ψ₁ (f q) - q.subst (jInvPSN (OUnr B) N) =
        (Ψ₁ (f q) - ∑ k ∈ Finset.range n, PowerSeries.C (q.coeff k) * (jInvPSN (OUnr B) N) ^ k) -
        (q.subst (jInvPSN (OUnr B) N) -
          ∑ k ∈ Finset.range n, PowerSeries.C (q.coeff k) * (jInvPSN (OUnr B) N) ^ k) := by ring
    rw [hdiff]
    exact Ideal.sub_mem _ hrem1 hrem2
  have hS_int : ∀ h : S_ps, IsIntegral Ψ₁.range h := fun h ↦ by
    have hfin := moduleFinite_powerSeries_expand (OUnr B) N
    obtain ⟨P, hP_mon, hP_eval⟩ := Algebra.IsIntegral.isIntegral
      (R := (PowerSeries.expand (R := OUnr B) N (NeZero.ne N)).toRingHom.range) h
    have hle : (PowerSeries.expand (R := OUnr B) N (NeZero.ne N)).toRingHom.range ≤ Ψ₁.range := by
      rintro _ ⟨u, rfl⟩
      obtain ⟨q, hq⟩ := exists_subst_jInvPSOne_eq (OUnr B) u
      exact ⟨f q, by rw [hΨ₁f, subst_jInvPSN_eq_expand, hq]; rfl⟩
    refine ⟨P.map (Subring.inclusion hle), hP_mon.map (Subring.inclusion hle), ?_⟩
    rw [Polynomial.eval₂_map]; exact hP_eval
  have hΨ₁_inj : Function.Injective Ψ₁ := by
    let _ : Algebra Ψ₁.range S_ps := (Subring.subtype _).toAlgebra
    have _ : Algebra.IsIntegral Ψ₁.range S_ps := ⟨hS_int⟩
    have _ : FaithfulSMul Ψ₁.range S_ps :=
      (faithfulSMul_iff_algebraMap_injective Ψ₁.range S_ps).mpr Subtype.val_injective
    have hdim_range : ringKrullDim Ψ₁.range = 2 := by
      rw [← hdimS]
      exact (TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := Ψ₁.range) (S := S_ps)).symm
    have hdim_hat_le : ringKrullDim R_𝔪_hat ≤ 2 := by
      rw [TauCeti.AdicCompletion.ringKrullDim_eq (R := R_𝔪) le_rfl,
        IsLocalization.AtPrime.ringKrullDim_eq_height 𝔪 R_𝔪, ← hdimA]
      exact Ideal.height_le_ringKrullDim_of_isPrime
    have hsurj : Function.Surjective Ψ₁.rangeRestrict := Ψ₁.rangeRestrict_surjective
    have hdim_hat_ge : 2 ≤ ringKrullDim R_𝔪_hat :=
      hdim_range ▸ ringKrullDim_le_of_surjective Ψ₁.rangeRestrict hsurj
    have hdim_hat_eq : ringKrullDim R_𝔪_hat = (2 : ℕ) := le_antisymm hdim_hat_le hdim_hat_ge
    have _ : FiniteRingKrullDim R_𝔪_hat := FiniteRingKrullDim.of_ringKrullDim_eq_natCast hdim_hat_eq
    have hinj_res := (RingHom.injective_iff_ringKrullDim_le_of_surjective Ψ₁.rangeRestrict hsurj).mpr
      (by rw [hdim_hat_eq, hdim_range]; exact le_rfl)
    exact fun a b hab ↦ hinj_res (Subtype.ext hab)
  intro x
  let xhat : R_𝔪_hat := AdicCompletion.of (maximalIdeal R_𝔪) R_𝔪 (algebraMap A_inf R_𝔪 x)
  let c₁ : OUnr B := PowerSeries.constantCoeff (Ψ₁ xhat)
  have hdiff_c : PowerSeries.constantCoeff (Ψ₁ (xhat - α₀ c₁)) = 0 := by
    rw [map_sub, ← RingHom.comp_apply Ψ₁ α₀, hΨ₁α, map_sub, PowerSeries.constantCoeff_C, sub_self]
  let s : S_ps := PowerSeries.mk fun k ↦ (Ψ₁ (xhat - α₀ c₁)).coeff (k + 1)
  have hs_eq : Ψ₁ (xhat - α₀ c₁) = PowerSeries.X * s := by
    refine PowerSeries.ext fun k ↦ ?_
    cases k with
    | zero =>
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        PowerSeries.constantCoeff_X, zero_mul]
      exact hdiff_c
    | succ k =>
      rw [← pow_one (PowerSeries.X : S_ps), PowerSeries.coeff_X_pow_mul']
      simp [s]
  let u : S_psˣ := (isUnit_expand_qMulJIntPS_map (OUnr B) N).unit
  have hpow_eq : (Ψ₁ (xhat - α₀ c₁)) ^ N = jInvPSN (OUnr B) N * ((u : S_ps) * s ^ N) := by
    rw [hs_eq, mul_pow]; dsimp only [jInvPSN]
    calc PowerSeries.X ^ N * s ^ N
        = PowerSeries.X ^ N * ((u⁻¹ : S_psˣ).val * (u : S_ps)) * s ^ N := by rw [Units.inv_mul, mul_one]
      _ = (PowerSeries.X ^ N * (u⁻¹ : S_psˣ).val) * ((u : S_ps) * s ^ N) := by ring
  have hJhat_ne0 : Jhat ≠ 0 := by
    intro h0
    have hc := congrArg (fun ps : S_ps ↦ ps.coeff N) (hΨ₁J.symm.trans ((congrArg Ψ₁ h0).trans (map_zero Ψ₁)))
    have hcoeff_N : (jInvPSN (OUnr B) N).coeff N = 1 := by
      dsimp only [jInvPSN]
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun hnot ↦ absurd le_rfl hnot),
        Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      have hmul := congrArg PowerSeries.constantCoeff (Units.mul_inv u)
      rw [map_mul, map_one] at hmul
      have hu0 : PowerSeries.constantCoeff (u : S_ps) = 1 := by
        change PowerSeries.constantCoeff
          (PowerSeries.expand N (NeZero.ne N) (qMulJIntPS.map (Int.castRingHom (OUnr B)))) = 1
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_expand,
          ite_eq_left_iff.mpr (fun hnot ↦ absurd (dvd_zero N) hnot), Nat.zero_div,
          PowerSeries.coeff_map, qMulJIntPS_coeff_zero, map_one]
      rw [hu0, one_mul] at hmul; exact hmul
    rw [hcoeff_N, map_zero] at hc; exact one_ne_zero hc
  obtain ⟨w, hw_eq⟩ := exists_div_eq_of_isIntegral Ψ₁ hΨ₁_inj hS_int hJhat_ne0
    (by rw [map_pow, hpow_eq, hΨ₁J])
  have hΨ₂_pow := congrArg Ψ₂ hw_eq
  rw [map_pow, map_sub, ← RingHom.comp_apply Ψ₂ α₀, hΨ₂α, map_mul, hΨ₂J] at hΨ₂_pow
  have hc_pow := congrArg PowerSeries.constantCoeff hΨ₂_pow
  rw [map_pow, map_sub, PowerSeries.constantCoeff_C, map_mul, jInvPSN_constantCoeff, zero_mul] at hc_pow
  have hc_eq : PowerSeries.constantCoeff (Ψ₂ xhat) = c₁ := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hc_pow)
  have h1_ev : c₁ = algebraMap B.RLoc (OUnr B) (PowerSeries.constantCoeff (ps₁ x)) := by
    dsimp only [c₁, xhat]; rw [hΨ₁_of x]; rfl
  have h2_ev : PowerSeries.constantCoeff (Ψ₂ xhat) =
      algebraMap B.RLoc (OUnr B) (PowerSeries.constantCoeff (ps₂ x)) := by
    dsimp only [xhat]; rw [hΨ₂_of x]; rfl
  rw [h1_ev, h2_ev] at hc_eq
  exact (AdicCompletion.of_injective (maximalIdeal B.RLoc) B.RLoc hc_eq).symm
/-- If two cusps `A₁, A₂` with `pe ∣ Aᵢ 1 0` agree modulo `maximalIdeal B.RLoc` on
`infinityChart B.RLoc (jUnit hmN)`, then their evaluation homs agree everywhere. -/
theorem cuspEvalHom_eq_of_residue_eq (B : RLocCyclotomicBridge p hm hcop E)
    {pe : ℕ} [NeZero pe] (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (A₁ A₂ : SL(2, ℤ))
    (hA1 : (pe : ℤ) ∣ A₁ 1 0) (hA2 : (pe : ℤ) ∣ A₂ 1 0)
    (hres : ∀ x, IsLocalRing.residue B.RLoc (cuspEvalHom C hcop_pe A₁ hA1 x) =
      IsLocalRing.residue B.RLoc (cuspEvalHom C hcop_pe A₂ hA2 x)) :
    ∀ x, cuspEvalHom C hcop_pe A₁ hA1 x = cuspEvalHom C hcop_pe A₂ hA2 x := by
  let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) := (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
  have hmN : m ∣ pe * m := dvd_mul_left m pe
  let A_inf := projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)
  have _ : IsDomain A_inf :=
    Function.Injective.isDomain (algebraMap A_inf (LOneK (pe * m) m hmN)) Subtype.val_injective
  have _ : IsGRing A_inf := isGRing_infinityChart_aux B hmN rfl
  have _ : IsIntegrallyClosed A_inf := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
  have _ : IsNoetherianRing A_inf := by
    let _ : Algebra (Polynomial B.RLoc) A_inf := (polyToInf_aux B hmN).toRingHom.toAlgebra
    have _ : Module.Finite (Polynomial B.RLoc) A_inf := moduleFinite_infinityChart_poly B hmN rfl
    exact Algebra.FiniteType.isNoetherianRing (Polynomial B.RLoc) _
  exact cuspEval_eq_of_residue_eq_abstract B (N := pe * m) (ringKrullDim_infinityChart_eq_two_aux B hmN rfl)
    (cuspPowerSeriesHom C hcop_pe A₁ hA1) (cuspPowerSeriesHom C hcop_pe A₂ hA2) (polyToInf_aux B hmN Polynomial.X)
    (cuspPowerSeriesHom_jUnit_inv C hcop_pe A₁ hA1 rfl _ (Polynomial.aeval_X _))
    (cuspPowerSeriesHom_jUnit_inv C hcop_pe A₂ hA2 rfl _ (Polynomial.aeval_X _)) hres
end CompletionSeparation
end Lib.HilbertModularForms.Silliman.DegreeOne
