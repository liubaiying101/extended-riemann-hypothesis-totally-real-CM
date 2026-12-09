module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.SetTheory.Cardinal.Continuum
import Lib.RingTheory.GenericArc.Completion
import Lib.RingTheory.GenericArc.HeightOneAvoid
import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.AdicCompletion.DiscreteValuationRing
import TauCeti.RingTheory.AdicCompletion.ResidueField
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.IntegralClosure.NormalizationFinite

/-!
# Embeddings into Complete Discrete Valuation Rings

Completes the construction of generic-arc discrete valuation rings for countable Noetherian local
domains of characteristic zero with finite residue field:
- `exists_dimOne_complete_local_domain`: inductively quotients a complete Noetherian local domain by
  height-one primes avoiding nonzero images of `A` until reaching Krull dimension `≤ 1`.
- `exists_complete_dvr_embedding`: normalizes the resulting 1-dimensional domain via Krull–Akizuki
  (`TauCeti.integralClosure.isDedekindDomain_fractionRing`), localizes at a maximal ideal lying over
  `maximalIdeal D₁`, and completes at its maximal ideal to obtain a complete DVR with finite residue
  field and cardinality at most `𝔠`.
-/

@[expose] public section

open IsLocalRing

namespace Lib.RingTheory.GenericArc

private theorem exists_dimOne_aux (d : ℕ)
    {A : Type} [CommRing A] [IsDomain A] [Countable A]
    (p : ℕ) [Fact p.Prime] (hpA : (p : A) ≠ 0) :
    ∀ (D : Type) [CommRing D] [IsNoetherianRing D] [IsLocalRing D]
      (_hDom : IsDomain D) [IsAdicComplete (maximalIdeal D) D] [Finite (ResidueField D)]
      (f : A →+* D), Function.Injective f → IsLocalHom f →
      (p : D) ∈ maximalIdeal D → (p : D) ≠ 0 →
      Cardinal.mk D ≤ Cardinal.continuum →
      ringKrullDim D ≤ (d : WithBot ℕ∞) →
    ∃ (D' : Type) (_ : CommRing D') (_ : IsDomain D') (_ : IsNoetherianRing D')
      (_ : IsLocalRing D') (_ : Ring.DimensionLEOne D')
      (_ : IsAdicComplete (maximalIdeal D') D') (_ : Finite (ResidueField D'))
      (f' : A →+* D'),
      Function.Injective f' ∧ IsLocalHom f' ∧
        (p : D') ∈ maximalIdeal D' ∧ (p : D') ≠ 0 ∧ Cardinal.mk D' ≤ Cardinal.continuum := by
  induction d with
  | zero =>
    intro D _ _ _ hDom _ _ f hf_inj hf_loc hp_mem hp_ne hcard hdim
    have hle1 : Ring.KrullDimLE 1 D :=
      Ring.krullDimLE_iff.mpr (hdim.trans (by simp))
    have hdim1 : Ring.DimensionLEOne D :=
      ⟨fun h0 hp ↦ Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hle1 _ h0 hp⟩
    exact ⟨D, inferInstance, hDom, inferInstance, inferInstance, hdim1,
      inferInstance, inferInstance, f, hf_inj, hf_loc, hp_mem, hp_ne, hcard⟩
  | succ n ih =>
    intro D _ _ _ hDom _ _ f hf_inj hf_loc hp_mem hp_ne hcard hdim
    by_cases h1 : Ring.KrullDimLE 1 D
    · have hdim1 : Ring.DimensionLEOne D :=
        ⟨fun h0 hp ↦ Ring.krullDimLE_one_iff_of_noZeroDivisors.mp h1 _ h0 hp⟩
      exact ⟨D, inferInstance, hDom, inferInstance, inferInstance, hdim1,
        inferInstance, inferInstance, f, hf_inj, hf_loc, hp_mem, hp_ne, hcard⟩
    · let S : Set D := f '' {a : A | a ≠ 0}
      have hS_count : S.Countable := (Set.to_countable _).image f
      have hS_zero : (0 : D) ∉ S := by
        rintro ⟨a, ha, ha0⟩
        exact ha (hf_inj (by simpa using ha0))
      have hp_S : (p : D) ∈ S := ⟨(p : A), hpA, map_natCast f p⟩
      obtain ⟨P, hP_prime, hP_ne_bot, _, hP_disj⟩ :=
        exists_heightOne_prime_disjoint hp_mem h1 hS_count hS_zero hp_S
      have : IsLocalRing (D ⧸ P) := TauCeti.isLocalRing_quotient hP_prime.ne_top
      have : IsAdicComplete (maximalIdeal (D ⧸ P)) (D ⧸ P) := isAdicComplete_quotient P
      have : Finite (ResidueField (D ⧸ P)) := finite_residueField_quotient P
      let f' : A →+* D ⧸ P := (Ideal.Quotient.mk P).comp f
      have hf'_inj : Function.Injective f' := by
        rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
        intro a ha
        rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at ha
        by_contra ha0
        exact Set.disjoint_left.mp hP_disj ha ⟨a, ha0, rfl⟩
      have : IsLocalHom (Ideal.Quotient.mk P) :=
        IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
      have hf'_loc : IsLocalHom f' := inferInstance
      have hp_mem' : (p : D ⧸ P) ∈ maximalIdeal (D ⧸ P) := by
        rw [← map_natCast (Ideal.Quotient.mk P) p, mem_maximalIdeal]
        exact fun hu ↦ (mem_maximalIdeal _).mp hp_mem (IsLocalHom.map_nonunit _ hu)
      have hp_ne' : (p : D ⧸ P) ≠ 0 := by
        rw [← map_natCast f' p]
        exact (map_ne_zero_iff f' hf'_inj).mpr hpA
      have hcard' : Cardinal.mk (D ⧸ P) ≤ Cardinal.continuum :=
        (Cardinal.mk_le_of_surjective Ideal.Quotient.mk_surjective).trans hcard
      have hdim' : ringKrullDim (D ⧸ P) ≤ (n : WithBot ℕ∞) := by
        have hlt : ringKrullDim (D ⧸ P) < ringKrullDim D :=
          ringKrullDim_quotient_lt_of_ne_bot hP_ne_bot
        obtain ⟨m, hm⟩ := ringKrullDim_ne_top_of_isNoetherian_local (D ⧸ P)
        have hlt' : (m : WithBot ℕ∞) < ((n + 1 : ℕ) : WithBot ℕ∞) :=
          (hm ▸ hlt).trans_le hdim
        have hm_lt : m < n + 1 := by exact_mod_cast hlt'
        rw [hm]
        exact_mod_cast Nat.lt_succ_iff.mp hm_lt
      exact ih (D ⧸ P) inferInstance f' hf'_inj hf'_loc hp_mem' hp_ne' hcard' hdim'

/-- Every countable Noetherian local domain of characteristic zero with finite residue field embeds
via an injective local homomorphism into a 1-dimensional complete Noetherian local domain with
finite residue field and cardinality at most `𝔠`, in which `p := ringChar (ResidueField A)` is a
nonzero element of the maximal ideal. -/
theorem exists_dimOne_complete_local_domain
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    [Countable A] [CharZero A] [Finite (ResidueField A)] :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsNoetherianRing D)
      (_ : IsLocalRing D) (_ : Ring.DimensionLEOne D)
      (_ : IsAdicComplete (maximalIdeal D) D) (_ : Finite (ResidueField D))
      (f : A →+* D),
      Function.Injective f ∧ IsLocalHom f ∧
        (ringChar (ResidueField A) : D) ∈ maximalIdeal D ∧
        (ringChar (ResidueField A) : D) ≠ 0 ∧
        Cardinal.mk D ≤ Cardinal.continuum := by
  let p := ringChar (ResidueField A)
  have hp : Fact p.Prime := ⟨CharP.char_is_prime (ResidueField A) p⟩
  have hpA : (p : A) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpA_mem : (p : A) ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff, map_natCast]
    exact CharP.cast_eq_zero (ResidueField A) p
  obtain ⟨D₀, _, hDom₀, _, _, _, _, f₀, hf₀_inj, hf₀_loc, hcard₀⟩ :=
    exists_complete_local_domain_of_local_domain A
  have hp₀_mem : (p : D₀) ∈ maximalIdeal D₀ := by
    rw [← map_natCast f₀ p, mem_maximalIdeal]
    exact fun hu ↦ (mem_maximalIdeal _).mp hpA_mem (IsLocalHom.map_nonunit _ hu)
  have hp₀_ne : (p : D₀) ≠ 0 := by
    rw [← map_natCast f₀ p]
    exact (map_ne_zero_iff f₀ hf₀_inj).mpr hpA
  obtain ⟨d, hd⟩ := ringKrullDim_ne_top_of_isNoetherian_local D₀
  exact exists_dimOne_aux d p hpA D₀ hDom₀ f₀ hf₀_inj hf₀_loc hp₀_mem hp₀_ne hcard₀ hd.le

private theorem complete_dvr_of_dvr
    (V₀ : Type) [CommRing V₀] [IsDomain V₀] [IsDiscreteValuationRing V₀]
    [Finite (ResidueField V₀)] :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
      (_ : Finite (ResidueField V)) (_ : IsAdicComplete (maximalIdeal V) V)
      (ι : V₀ →+* V),
      Function.Injective ι ∧ IsLocalHom ι ∧ Cardinal.mk V ≤ Cardinal.continuum := by
  let V := AdicCompletion (maximalIdeal V₀) V₀
  have : IsRegularLocalRing V₀ := inferInstance
  have : IsRegularLocalRing V := inferInstance
  have : IsDomain V := TauCeti.IsRegularLocalRing.isDomain
  have : IsDiscreteValuationRing V := inferInstance
  have : Finite (ResidueField V) :=
    Finite.of_equiv _ (TauCeti.AdicCompletion.residueFieldEquiv V₀).toEquiv
  have hι_inj : Function.Injective (algebraMap V₀ V) :=
    AdicCompletion.of_injective (maximalIdeal V₀) V₀
  have hι_loc : IsLocalHom (algebraMap V₀ V) := inferInstance
  have hcard : Cardinal.mk V ≤ Cardinal.continuum := cardinal_adicCompletion_le_continuum V₀
  exact ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    algebraMap V₀ V, hι_inj, hι_loc, hcard⟩

/-- Every countable Noetherian local domain of characteristic zero with finite residue field embeds
via an injective local homomorphism into a complete discrete valuation ring with finite residue
field and cardinality at most `𝔠`. -/
theorem exists_complete_dvr_embedding
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    [Countable A] [CharZero A] [Finite (ResidueField A)] :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
      (_ : Finite (IsLocalRing.ResidueField V))
      (_ : IsAdicComplete (IsLocalRing.maximalIdeal V) V)
      (f : A →+* V),
      Function.Injective f ∧ IsLocalHom f ∧ Cardinal.mk V ≤ Cardinal.continuum := by
  obtain ⟨D₁, _, _, _, _, _, _, _, f₁, hf₁_inj, hf₁_loc, hp_mem, hp_ne, _⟩ :=
    exists_dimOne_complete_local_domain A
  let p := ringChar (ResidueField A)
  let K₁ := FractionRing D₁
  let C₁ := integralClosure D₁ K₁
  have : IsDedekindDomain C₁ := TauCeti.integralClosure.isDedekindDomain_fractionRing
  have hDC_inj : Function.Injective (algebraMap D₁ C₁) := by
    refine Function.Injective.of_comp (f := algebraMap C₁ K₁) ?_
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq D₁ C₁ K₁]
    exact IsFractionRing.injective D₁ K₁
  have : FaithfulSMul D₁ C₁ := (faithfulSMul_iff_algebraMap_injective D₁ C₁).mpr hDC_inj
  have : Algebra.IsIntegral D₁ C₁ := IsIntegralClosure.isIntegral_algebra D₁ K₁
  obtain ⟨𝔪_C, h𝔪_max, h𝔪_over⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := C₁) (maximalIdeal D₁)
  have h𝔪_prime : 𝔪_C.IsPrime := h𝔪_max.isPrime
  have h𝔪_comap : 𝔪_C.comap (algebraMap D₁ C₁) = maximalIdeal D₁ := by
    rw [← Ideal.under_def, h𝔪_over.over]
  have h𝔪_ne_bot : 𝔪_C ≠ ⊥ := by
    intro hbot
    have hmem : (p : D₁) ∈ 𝔪_C.comap (algebraMap D₁ C₁) := h𝔪_comap ▸ hp_mem
    rw [hbot, Ideal.mem_comap, Submodule.mem_bot, map_natCast] at hmem
    exact hp_ne (hDC_inj (by simpa using hmem))
  let V₀ := Localization.AtPrime 𝔪_C
  have hV₀_dvr : IsDiscreteValuationRing V₀ :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C₁ h𝔪_ne_bot V₀
  have h_fin_quot : Finite (C₁ ⧸ 𝔪_C) := by
    have : Ring.KrullDimLE 1 D₁ := inferInstance
    let M : Submodule D₁ K₁ := C₁.toSubmodule
    have hfl : IsFiniteLength D₁ (↥M ⧸ LinearMap.range (LinearMap.lsmul D₁ ↥M (p : D₁))) :=
      TauCeti.isFiniteLength_quotient_lsmul (K := K₁) M (p : D₁) hp_ne
    have hnoeth_M : IsNoetherian D₁ (↥M ⧸ LinearMap.range (LinearMap.lsmul D₁ ↥M (p : D₁))) :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
    let Q : Ideal C₁ := Ideal.span {algebraMap D₁ C₁ (p : D₁)}
    have hPQ : LinearMap.range (LinearMap.lsmul D₁ C₁ (p : D₁)) = Q.restrictScalars D₁ := by
      ext y
      simp [Q, Ideal.mem_span_singleton', Algebra.smul_def, eq_comm, mul_comm]
    have hnoeth_Q : IsNoetherian D₁ (C₁ ⧸ Q.restrictScalars D₁) := by
      rw [← hPQ]
      exact hnoeth_M
    have hQ_le : Q.restrictScalars D₁ ≤ 𝔪_C.restrictScalars D₁ := by
      intro x hx
      change x ∈ 𝔪_C
      have hle : Q ≤ 𝔪_C := by
        rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.mem_comap.mp (h𝔪_comap ▸ hp_mem)
      exact hle hx
    have hnoeth_C : IsNoetherian D₁ (C₁ ⧸ 𝔪_C.restrictScalars D₁) :=
      isNoetherian_of_surjective (Submodule.factor hQ_le)
        (LinearMap.range_eq_top.mpr (Submodule.factor_surjective hQ_le))
    have : IsNoetherian D₁ (C₁ ⧸ 𝔪_C) :=
      isNoetherian_of_linearEquiv (Submodule.Quotient.restrictScalarsEquiv D₁ 𝔪_C)
    have : Module.Finite D₁ (C₁ ⧸ 𝔪_C) := Module.IsNoetherian.finite D₁ (C₁ ⧸ 𝔪_C)
    let _ : Algebra (ResidueField D₁) (C₁ ⧸ 𝔪_C) :=
      Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq h𝔪_comap.symm)
    have _ : IsScalarTower D₁ (ResidueField D₁) (C₁ ⧸ 𝔪_C) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Module.Finite (ResidueField D₁) (C₁ ⧸ 𝔪_C) :=
      Module.Finite.of_restrictScalars_finite D₁ (ResidueField D₁) (C₁ ⧸ 𝔪_C)
    exact Module.finite_iff_finite.mp this
  have hV₀_fin : Finite (ResidueField V₀) :=
    Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔪_C V₀).toEquiv
  let g : D₁ →+* V₀ := (algebraMap C₁ V₀).comp (algebraMap D₁ C₁)
  have hg_inj : Function.Injective g :=
    (IsLocalization.injective V₀ 𝔪_C.primeCompl_le_nonZeroDivisors).comp hDC_inj
  have hg_loc : IsLocalHom g := by
    refine ⟨fun x hx ↦ ?_⟩
    by_contra hxnu
    have hx_mem : algebraMap D₁ C₁ x ∈ 𝔪_C :=
      Ideal.mem_comap.mp (h𝔪_comap ▸ (mem_maximalIdeal _).mpr hxnu)
    have hgx_mem : g x ∈ maximalIdeal V₀ :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff V₀ 𝔪_C _).mpr hx_mem
    exact ((mem_maximalIdeal _).mp hgx_mem) hx
  obtain ⟨V, _, _, _, _, _, ι, hι_inj, hι_loc, hcard⟩ := complete_dvr_of_dvr V₀
  exact ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ι.comp (g.comp f₁), hι_inj.comp (hg_inj.comp hf₁_inj), inferInstance, hcard⟩

end Lib.RingTheory.GenericArc
