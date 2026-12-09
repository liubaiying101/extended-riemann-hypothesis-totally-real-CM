module

public import Lib.HilbertGalois.Carayol.CarayolArchRiemann
public import Lib.HilbertGalois.Carayol.CarayolDualLagrangian
public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeShimura
import Lib.General.NumberTheory.SUnitsAndClassNumber
import Lib.HilbertGalois.Carayol.CarayolPosSignNorm
import Lib.Shimura.GoodReduction.MultiplicativeNorm
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Valuation.Integral

/-!
# Good-reduction localization ring `R ⊆ E_d` & generic full-rank `HasGoodReduction`

Defines the predicate `CarayolGoodPlace` of split good places of `E_d`, constructs the localization
subalgebra `carayolGoodLocRing` (`Localization.subalgebra` inverting integers lying in no good
place), proves it is a Noetherian Dedekind domain whose maximal ideals contract precisely to good
places and which maps into every `New.ClosurePlace` over every good place, and generalizes
`carayol_hasGoodReduction` to any `[New.IsFullRankLattice L]` in `carayolTangentSpace F`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField nonZeroDivisors

namespace Lib.HilbertGalois.Carayol

section GoodLocalization

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- A finite place `w` of `E_d` is good for `(D, d, S_bad, r, N_T)` if its residue characteristic
`p` splits in `ℚ(√-d)` (`chiK d p = 1`), does not divide `r` or `N_T`, and `v = w.below F` lies
outside `S_bad`, splits `D`, and has a sibling place over `p`. -/
def CarayolGoodPlace (D : QuatAlg F) (d : ℕ) [New.PrimeSevenModEight d]
    (S_bad : Finset (New.FinPlace F)) (r N_T : ℕ) (w : New.FinPlace (cmCompositum F d)) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p : 𝓞 (cmCompositum F d)) ∈ w.asIdeal ∧ New.chiK d p = 1 ∧
    ¬ p ∣ r ∧ ¬ p ∣ N_T ∧ HasSiblingPlace (w.below F) ∧ w.below F ∉ S_bad ∧
    D.IsSplitAtFinPlace (w.below F)

/-- Submonoid of `𝓞 E_d` consisting of integers lying in no `CarayolGoodPlace`. -/
def carayolGoodSubmonoid (D : QuatAlg F) (d : ℕ) [New.PrimeSevenModEight d]
    (S_bad : Finset (New.FinPlace F)) (r N_T : ℕ) : Submonoid (𝓞 (cmCompositum F d)) :=
  ⨅ (w : New.FinPlace (cmCompositum F d)) (_ : CarayolGoodPlace D d S_bad r N_T w),
    w.asIdeal.primeCompl

theorem carayolGoodSubmonoid_le_nzd {D : QuatAlg F} {d : ℕ} [New.PrimeSevenModEight d]
    {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ}
    (hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w) :
    carayolGoodSubmonoid D d S_bad r N_T ≤ nonZeroDivisors (𝓞 (cmCompositum F d)) := by
  have _ := ‹NumberField.IsTotallyReal F›
  obtain ⟨w, hw'⟩ := hw
  exact (iInf₂_le w hw').trans w.asIdeal.primeCompl_le_nonZeroDivisors

/-- Good-reduction Dedekind localization subalgebra `R ⊆ E_d` preserving exactly the good places. -/
def carayolGoodLocRing (D : QuatAlg F) (d : ℕ) [New.PrimeSevenModEight d]
    (S_bad : Finset (New.FinPlace F)) (r N_T : ℕ)
    (hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w) :
    Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d) :=
  Localization.subalgebra (cmCompositum F d) (carayolGoodSubmonoid D d S_bad r N_T)
    (carayolGoodSubmonoid_le_nzd hw)

/-- `carayolGoodSubmonoid` is disjoint from `w.asIdeal` iff `w` is a `CarayolGoodPlace`. -/
theorem disjoint_carayolGoodSubmonoid_iff {D : QuatAlg F} {d : ℕ} [New.PrimeSevenModEight d]
    {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ} (w : New.FinPlace (cmCompositum F d)) :
    Disjoint (carayolGoodSubmonoid D d S_bad r N_T).carrier w.asIdeal ↔
      CarayolGoodPlace D d S_bad r N_T w := by
  constructor
  · intro hdisj
    have _ := ‹NumberField.IsTotallyReal F›
    by_contra hnot
    obtain ⟨n, hn, y, hy⟩ := New.exists_ideal_pow_eq_span_singleton w.asIdeal
    have hy_w : y ∈ w.asIdeal :=
      Ideal.pow_le_self hn (hy ▸ Ideal.subset_span (Set.mem_singleton y))
    have hy_sub : y ∈ carayolGoodSubmonoid D d S_bad r N_T := by
      simp only [carayolGoodSubmonoid, Submonoid.mem_iInf, Ideal.mem_primeCompl_iff]
      intro u hu hy_u
      have h_le : w.asIdeal ^ n ≤ u.asIdeal := by
        rw [hy, Ideal.span_le, Set.singleton_subset_iff]
        exact hy_u
      have h_le' : w.asIdeal ≤ u.asIdeal := u.isPrime.le_of_pow_le h_le
      have h_eq : w = u := w.ext (w.isMaximal.eq_of_le u.isPrime.ne_top h_le')
      exact hnot (h_eq ▸ hu)
    exact Set.disjoint_left.mp hdisj hy_sub hy_w
  · intro hw
    rw [Set.disjoint_left]
    intro x hx
    exact Submonoid.mem_iInf.mp (Submonoid.mem_iInf.mp hx w) hw

/-- `carayolGoodLocRing` is a Noetherian normal Dedekind domain whose maximal ideals contract
precisely to good places and which maps into every `New.ClosurePlace` over every good place. -/
theorem carayolGoodLocRing_properties {D : QuatAlg F} {d : ℕ} [New.PrimeSevenModEight d]
    {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ}
    (hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w) :
    let R := carayolGoodLocRing D d S_bad r N_T hw
    IsNoetherianRing R ∧ IsIntegrallyClosed R ∧ IsDedekindDomain R ∧
      (∀ m : Ideal R, m.IsMaximal → ∃ w : New.FinPlace (cmCompositum F d),
        CarayolGoodPlace D d S_bad r N_T w ∧ m.comap (algebraMap (𝓞 (cmCompositum F d)) R) = w.asIdeal) ∧
      (∀ w : New.FinPlace (cmCompositum F d), CarayolGoodPlace D d S_bad r N_T w →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A w →
          ∀ x : R, algebraMap R New.Ω x ∈ A) := by
  intro R
  let M := carayolGoodSubmonoid D d S_bad r N_T
  have hM_nzd : M ≤ nonZeroDivisors (𝓞 (cmCompositum F d)) := carayolGoodSubmonoid_le_nzd hw
  have : IsLocalization M R :=
    Localization.subalgebra.isLocalization_subalgebra (cmCompositum F d)
      (carayolGoodSubmonoid D d S_bad r N_T) (carayolGoodSubmonoid_le_nzd hw)
  have hDed : IsDedekindDomain R := IsLocalization.isDedekindDomain (𝓞 (cmCompositum F d)) hM_nzd R
  have hNoeth : IsNoetherianRing R := IsLocalization.isNoetherianRing M R inferInstance
  have hIC : IsIntegrallyClosed R := inferInstance
  refine ⟨hNoeth, hIC, hDed, fun m hm ↦ ?_, fun w hw_good A hA x ↦ ?_⟩
  · have hp_prime : (m.comap (algebraMap (𝓞 (cmCompositum F d)) R)).IsPrime := .comap _
    have hdisj : Disjoint M.carrier (m.comap (algebraMap (𝓞 (cmCompositum F d)) R)) :=
      ((IsLocalization.isPrime_iff_isPrime_disjoint M R m).mp hm.isPrime).2
    have hp_ne_bot : m.comap (algebraMap (𝓞 (cmCompositum F d)) R) ≠ ⊥ := by
      intro hbot
      have hinj := IsLocalization.injective R hM_nzd
      have hm_bot : m = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro z hz
        obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.surj M z
        have hc_mem : c ∈ m.comap (algebraMap (𝓞 (cmCompositum F d)) R) := by
          rw [Ideal.mem_comap, ← hcs]
          exact m.mul_mem_right _ hz
        rw [hbot, Ideal.mem_bot] at hc_mem
        rw [hc_mem, map_zero] at hcs
        have hs_ne : algebraMap (𝓞 (cmCompositum F d)) R (s : 𝓞 (cmCompositum F d)) ≠ 0 := by
          intro hs0
          have hs_zero : (s : 𝓞 (cmCompositum F d)) = 0 := hinj (hs0.trans (map_zero _).symm)
          exact nonZeroDivisors.coe_ne_zero ⟨s.1, hM_nzd s.2⟩ hs_zero
        exact (mul_eq_zero.mp hcs).resolve_right hs_ne
      obtain ⟨w₀, hw₀⟩ := hw
      obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w₀.ne_bot
      have hy_R_ne : algebraMap (𝓞 (cmCompositum F d)) R y ≠ 0 := by
        intro h0
        exact hy_ne (hinj (h0.trans (map_zero _).symm))
      have htop : Ideal.span {algebraMap (𝓞 (cmCompositum F d)) R y} = ⊤ := by
        by_contra hne
        have hm_eq := hm.eq_of_le hne (by simp [hm_bot])
        have hy_m : algebraMap (𝓞 (cmCompositum F d)) R y ∈ m := by
          rw [hm_eq]; exact Ideal.subset_span (Set.mem_singleton _)
        rw [hm_bot, Ideal.mem_bot] at hy_m
        exact hy_R_ne hy_m
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (by rw [htop]; trivial)
      obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.surj M z
      have h_eq : algebraMap (𝓞 (cmCompositum F d)) R (s : 𝓞 (cmCompositum F d)) =
          algebraMap (𝓞 (cmCompositum F d)) R (y * c) := by
        calc algebraMap (𝓞 (cmCompositum F d)) R (s : 𝓞 (cmCompositum F d))
            = (algebraMap (𝓞 (cmCompositum F d)) R y * z) *
                algebraMap (𝓞 (cmCompositum F d)) R (s : 𝓞 (cmCompositum F d)) := by
              rw [← hz, one_mul]
          _ = algebraMap (𝓞 (cmCompositum F d)) R y *
                (z * algebraMap (𝓞 (cmCompositum F d)) R (s : 𝓞 (cmCompositum F d))) := by
              ring
          _ = algebraMap (𝓞 (cmCompositum F d)) R (y * c) := by
              rw [hcs, map_mul]
      have hsc : (s : 𝓞 (cmCompositum F d)) = y * c := hinj h_eq
      have hs_mem : (s : 𝓞 (cmCompositum F d)) ∈ w₀.asIdeal := by
        rw [hsc]; exact w₀.asIdeal.mul_mem_right c hy_mem
      exact (Submonoid.mem_iInf.mp (Submonoid.mem_iInf.mp s.2 w₀) hw₀) hs_mem
    let w : New.FinPlace (cmCompositum F d) :=
      ⟨m.comap (algebraMap (𝓞 (cmCompositum F d)) R), hp_prime, hp_ne_bot⟩
    exact ⟨w, (disjoint_carayolGoodSubmonoid_iff w).mp hdisj, rfl⟩
  · exact hA.algebraMap_mem_of_isLocalization
      (show M ≤ w.asIdeal.primeCompl from iInf₂_le w hw_good) x

private lemma card_nsmul_dualLattice_mem' {V R : Type} [New.FinComplexSpace V] [CommRing R]
    [StarRing R] [IsDomain R] [Module.Finite ℤ R] {L : Submodule ℤ V} [New.IsFullRankLattice L]
    {B : New.ThetaTori.LatticeForm L} {F : R →+* V →L[ℂ] V} {β : R}
    (hact : New.ThetaTori.IsHermitianAction L B F β) :
    ∀ a ∈ B.dualLattice, Nat.card (CarayolDualTorsion B) • a ∈ L := fun a ha ↦ by
  have := hact.isAppellHumbert
  have := New.isPosRiemann_of_re_pos hact.pos
  have := hact.isAppellHumbert.finite_dualLattice_quotient
  obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard (QuotientAddGroup.mk ⟨a, ha⟩ : CarayolDualTorsion B)
  have h0 : Nat.card (CarayolDualTorsion B) •
      (QuotientAddGroup.mk ⟨a, ha⟩ : CarayolDualTorsion B) = 0 := by
    rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0

private lemma notMem_comap_maxIdeal_of_isCoprime' {R : Type*} [CommRing R]
    {v : Valuation ℂ NNReal} (ρ : R →+* v.valuationSubring) {x y : R}
    (hcop : IsCoprime x y) (hx : x ∈ Ideal.comap ρ (IsLocalRing.maximalIdeal v.valuationSubring)) :
    y ∉ Ideal.comap ρ (IsLocalRing.maximalIdeal v.valuationSubring) := fun hy ↦ by
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : (1 : R) ∈ Ideal.comap ρ (IsLocalRing.maximalIdeal v.valuationSubring) := by
    rw [← hab]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ a hx) (Ideal.mul_mem_left _ b hy)
  exact (Ideal.IsPrime.ne_top (inferInstance :
    (Ideal.comap ρ (IsLocalRing.maximalIdeal v.valuationSubring)).IsPrime))
    ((Ideal.eq_top_iff_one _).mpr h1)

private lemma val_eq_one_of_notMem' {E : Type} [Field E] {v : Valuation ℂ NNReal}
    {ρ : 𝓞 E →+* v.valuationSubring} {Φ₀ : E →+* ℂ}
    (hρ : ∀ c : 𝓞 E, (ρ c : ℂ) = Φ₀ (c : E)) {y : 𝓞 E}
    (hy : y ∉ Ideal.comap ρ (IsLocalRing.maximalIdeal v.valuationSubring)) :
    v (Φ₀ (y : E)) = 1 := by
  rw [← hρ]
  rw [Ideal.mem_comap, Valuation.mem_maximalIdeal_iff] at hy
  exact le_antisymm (ρ y).2 (not_lt.mp hy)

/-- Generic full-rank `HasGoodReduction`: generalizes `carayol_hasGoodReduction` to ANY full-rank
lattice `L ⊆ carayolTangentSpace F` carrying `carayolCMActionFun τ₀ (fun _ ↦ -1) d z`. -/
theorem carayol_hasGoodReduction_of_isFullRank {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (z : UpperHalfPlane)
    {L : Submodule ℤ (carayolTangentSpace F)} [New.IsFullRankLattice L]
    (B : New.ThetaTori.LatticeForm L)
    (Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
    (hFcm : ∀ c u, Fcm c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u)
    (hact : New.ThetaTori.IsHermitianAction L B Fcm (carayolHalfInt F d))
    {v : Valuation ℂ NNReal} {ρ : 𝓞 (cmCompositum F d) →+* v.valuationSubring}
    (hρ : ∀ c : 𝓞 (cmCompositum F d), (ρ c : ℂ) = cmEmbAt F d τ₀ (c : cmCompositum F d))
    {p r : ℕ} (hp : p.Prime) (hr : 1 < r) (hvr : v r = 1)
    {b : ℤ} {w' : New.FinPlace (cmCompositum F d)}
    (hp_mem : (p : 𝓞 (cmCompositum F d)) ∈ Ideal.comap ρ (IsLocalRing.maximalIdeal v.valuationSubring))
    (hb_mem : carayolHalfInt F d - b ∈ Ideal.comap ρ (IsLocalRing.maximalIdeal v.valuationSubring))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hw'_ne : w'.asIdeal ≠ Ideal.comap ρ (IsLocalRing.maximalIdeal v.valuationSubring))
    (hp_w' : (p : 𝓞 (cmCompositum F d)) ∈ w'.asIdeal)
    (hb_w' : carayolHalfInt F d - b ∈ w'.asIdeal)
    (hT_ndvd : ¬ p ∣ Nat.card (CarayolDualTorsion B)) :
    New.ThetaTori.HasGoodReduction B hact.multiplier v r ∧
      v (Nat.card (CarayolDualTorsion B)) = 1 := by
  let β := carayolHalfInt F d
  have hvp : v p < 1 := by
    rw [Ideal.mem_comap, Valuation.mem_maximalIdeal_iff] at hp_mem
    have hp_sub : (ρ (p : 𝓞 (cmCompositum F d)) : ℂ) = (p : ℂ) := by simp
    rwa [hp_sub] at hp_mem
  have hv_star_beta : v (star (cmEmbAt F d τ₀ ((β - (b : 𝓞 (cmCompositum F d)) :
      𝓞 (cmCompositum F d)) : cmCompositum F d))) = 1 := by
    have h1 := val_eq_one_of_notMem' hρ (notMem_comap_maxIdeal_of_isCoprime' ρ hcop hb_mem)
    have h2 : cmEmbAt F d τ₀ ((star β - (b : 𝓞 (cmCompositum F d)) :
        𝓞 (cmCompositum F d)) : cmCompositum F d) =
        star (cmEmbAt F d τ₀ ((β - (b : 𝓞 (cmCompositum F d)) :
          𝓞 (cmCompositum F d)) : cmCompositum F d)) := by
      change cmEmbAt F d τ₀ ((star β : cmCompositum F d) - (b : cmCompositum F d)) =
        star (cmEmbAt F d τ₀ ((β : cmCompositum F d) - (b : cmCompositum F d)))
      rw [_root_.map_sub, (cmEmbAt_spec d τ₀).2.2, _root_.map_sub, map_intCast, star_sub, star_intCast]
    rwa [← h2]
  obtain ⟨t, ht_w', ht_not⟩ :
      ∃ t ∈ w'.asIdeal, t ∉ Ideal.comap ρ (IsLocalRing.maximalIdeal v.valuationSubring) :=
    Set.not_subset.mp fun h_le ↦ hw'_ne (w'.isMaximal.eq_of_le (Ideal.IsPrime.ne_top inferInstance) h_le)
  have hmult : New.ThetaTori.HasMultiplicativeNorm v L := by
    refine New.ThetaTori.hasMultiplicativeNorm_of_expanding hact hT_ndvd
      (card_nsmul_dualLattice_mem' hact) hp hvp ?_
    let diagWeight (c : cmCompositum F d) (τ : InfinitePlace F) (j : Fin 2) : ℂ :=
      if τ = τ₀ then (if j = 0 then cmEmbAt F d τ₀ c else star (cmEmbAt F d τ₀ c))
      else star (cmEmbAt F d τ c)
    have hFcm_apply (c : 𝓞 (cmCompositum F d)) (u : carayolTangentSpace F) (τ : InfinitePlace F)
        (i j : Fin 2) : Fcm c u τ i j = diagWeight (c : cmCompositum F d) τ j * u τ i j := by
      rw [hFcm c u]
      have hsig := carayolTangentMap_cm_signature τ₀ (fun _ ↦ -1) d z (c : cmCompositum F d)
        (carayolTangentInvMap τ₀ (fun _ ↦ -1) z (fun τ'' ↦ Matrix.of (u τ'')))
      have hinv := (carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z).2.1
        (fun τ'' ↦ Matrix.of (u τ''))
      by_cases hτ : τ = τ₀
      · subst hτ; fin_cases j
        · simpa [carayolCMActionFun, diagWeight, hinv, show ¬((0 : ℝ) < -1) by norm_num] using hsig.1 i
        · simpa [carayolCMActionFun, diagWeight, hinv, show ¬((0 : ℝ) < -1) by norm_num] using hsig.2.1 i
      · simpa [carayolCMActionFun, diagWeight, hτ, hinv, show ¬((0 : ℝ) < -1) by norm_num] using
          hsig.2.2 τ hτ i j
    let diagCLM (w : InfinitePlace F → Fin 2 → ℂ) :
        carayolTangentSpace F →L[ℂ] carayolTangentSpace F :=
      LinearMap.toContinuousLinearMap
        { toFun := fun u τ i j ↦ w τ j * u τ i j
          map_add' := fun u₁ u₂ ↦ by ext τ i j; simp [mul_add]
          map_smul' := fun r u ↦ by ext τ i j; simp; ring }
    have h_cont : Continuous diagCLM := by
      simp only [continuous_clm_apply]; intro u
      refine continuous_pi fun τ ↦ continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      dsimp [diagCLM]; fun_prop
    refine (h_cont.tendsto' 0 _ (by ext u τ i j; simp [diagCLM])).frequently
      (Metric.nhds_basis_ball.frequently_iff.mpr fun r hr_pos ↦ ?_)
    obtain ⟨a, ⟨k, ha⟩, ha_unit, ha_large⟩ := New.ThetaTori.exists_pow_eq_span_inv_lt w'.one_lt_q hr_pos
    have dvd_pow {y : 𝓞 (cmCompositum F d)} (hy : y ∈ w'.asIdeal) : a ∣ y ^ k := by
      simpa [ha, Ideal.mem_span_singleton] using Ideal.pow_mem_pow hy k
    have unit_at (σ : cmCompositum F d →+* ℂ) {y : 𝓞 (cmCompositum F d)} (hy : y ∈ w'.asIdeal)
        (hvy : v (σ y) = 1) : v (σ a) = 1 := by
      obtain ⟨c', hc'⟩ := dvd_pow hy
      have v_le (z' : 𝓞 (cmCompositum F d)) : v (σ z') ≤ 1 :=
        (Valuation.valuationSubring.integers (v.comap σ)).mem_of_integral
          (RingOfIntegers.isIntegral_coe z').tower_top
      exact eq_one_of_one_le_mul_left (v_le a) (v_le c')
        (by simpa [hvy] using (congrArg (fun z' : 𝓞 (cmCompositum F d) ↦ v (σ z')) hc').le)
    have h_v₀ : v (cmEmbAt F d τ₀ (a : cmCompositum F d)) = 1 :=
      unit_at _ ht_w' (val_eq_one_of_notMem' hρ ht_not)
    have h_other (τ : InfinitePlace F) : v (star (cmEmbAt F d τ (a : cmCompositum F d))) = 1 := by
      have heq : cmEmbAt F d τ ((β - (b : 𝓞 (cmCompositum F d)) : 𝓞 (cmCompositum F d)) : cmCompositum F d) =
          cmEmbAt F d τ₀ ((β - (b : 𝓞 (cmCompositum F d)) : 𝓞 (cmCompositum F d)) : cmCompositum F d) := by
        change cmEmbAt F d τ ((1 + sqrtNegDGen F d) / 2 - (b : cmCompositum F d)) =
          cmEmbAt F d τ₀ ((1 + sqrtNegDGen F d) / 2 - (b : cmCompositum F d))
        simp only [_root_.map_sub, map_div₀, map_add, map_one, map_ofNat, map_intCast,
          (cmEmbAt_spec d τ).2.1, (cmEmbAt_spec d τ₀).2.1]
      exact unit_at ((starRingEnd ℂ).comp (cmEmbAt F d τ)) hb_w'
        (by change v (star (cmEmbAt F d τ _)) = 1; rwa [heq])
    have h_det : v (Fcm (star (star a))).det = 1 := by
      rw [star_star]
      change v (LinearMap.det ((Fcm a : carayolTangentSpace F →L[ℂ] carayolTangentSpace F) :
        carayolTangentSpace F →ₗ[ℂ] carayolTangentSpace F)) = 1
      rw [det_carayolCMAction z Fcm hFcm a, map_mul, map_mul, map_pow, map_pow, map_prod,
        h_v₀, h_other τ₀, Finset.prod_eq_one fun τ _ ↦ by rw [map_pow, h_other τ, one_pow]]
      norm_num
    let w_inv : InfinitePlace F → Fin 2 → ℂ := fun τ j ↦ (diagWeight (star (a : cmCompositum F d)) τ j)⁻¹
    have hw_ball : w_inv ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]; intro τ; rw [dist_pi_lt_iff hr_pos]; intro j
      have hnorm : ‖w_inv τ j‖ = ‖cmEmbAt F d τ (a : cmCompositum F d)‖⁻¹ := by
        dsimp [w_inv, diagWeight]; by_cases hτ : τ = τ₀ <;> [subst hτ; skip]
        · fin_cases j <;> simp [(cmEmbAt_spec d τ).2.2]
        · simp [hτ, (cmEmbAt_spec d τ).2.2]
      simpa [Complex.dist_eq, hnorm] using ha_large (cmEmbAt F d τ)
    refine ⟨w_inv, hw_ball, star a, k, fun x ↦ ?_, by simpa using ha_unit, ?_,
      by simpa using map_dvd starRingAut (dvd_pow hp_w'), h_det⟩
    · ext τ i j; rw [hFcm_apply]
      have ha_ne : a ≠ 0 := fun ha0 ↦ pow_ne_zero k w'.ne_bot (by simpa [ha0] using ha)
      have hne : diagWeight (star (a : cmCompositum F d)) τ j ≠ 0 := by
        dsimp [diagWeight]; split_ifs <;> simp [ha_ne]
      change diagWeight (star (a : cmCompositum F d)) τ j * (w_inv τ j * x τ i j) = x τ i j
      dsimp [w_inv]; rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    · have h_star : star a ∣ (star β - b) ^ k := by simpa using map_dvd starRingAut (dvd_pow hb_w')
      simpa using (hcop.pow.mono (dvd_pow hb_w') h_star).symm
  have hvT : v (Nat.card (CarayolDualTorsion B)) = 1 := by
    have hcop_pN : IsCoprime (p : 𝓞 (cmCompositum F d))
        ((Nat.card (CarayolDualTorsion B) : ℕ) : 𝓞 (cmCompositum F d)) := by
      simpa using (Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hT_ndvd)).map
        (Int.castRingHom (𝓞 (cmCompositum F d)))
    simpa using val_eq_one_of_notMem' hρ (notMem_comap_maxIdeal_of_isCoprime' ρ hcop_pN hp_mem)
  exact ⟨{ hact.isAmpleType with
    dual_torsion := ⟨Nat.card (CarayolDualTorsion B), hvT, card_nsmul_dualLattice_mem' hact⟩
    val_eq_one := hvr, one_lt := hr
    hasMultiplicativeNorm := hmult }, hvT⟩

end GoodLocalization

end Lib.HilbertGalois.Carayol
