module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.Tactic.TypeStar

/-!
# Local Quotient Finiteness from Artinian Fibers (`M2b`)

Two general commutative-algebra tools for `isIntegral_adicCompletion_of_finite_quotient`:
1. `moduleFinite_quotient_localization_of_quotient_finite`: if `B ⧸ c.map φ` is `A`-finite for a
   maximal ideal `c ⊆ A` and prime `p ⊆ B` lying over `c`, then `B_p ⧸ 𝔪_{A_c} B_p` is
   `A_c`-finite.
2. `moduleFinite_of_finiteType_field_finite_maximal`: any finite-type algebra `Q` over a field `k`
   with only finitely many maximal ideals is `k`-finite.
-/

@[expose] public section

noncomputable section

open IsLocalRing

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section LocalQuotient

/-- If `B ⧸ c.map φ` is `A`-finite for a maximal ideal `c` of `A` and prime `p` of `B` lying over
`c`, then `B_p ⧸ 𝔪_{A_c} B_p` is `A_c`-finite. -/
theorem moduleFinite_quotient_localization_of_quotient_finite
    {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (c : Ideal A) [c.IsMaximal] (p : Ideal B) [p.IsPrime] (hover : p.comap φ = c)
    (hfinQ : let _ : Algebra A B := φ.toAlgebra; Module.Finite A (B ⧸ c.map φ)) :
    let R := Localization.AtPrime c
    let S := Localization.AtPrime p
    let ψ : R →+* S := Localization.localRingHom c p φ hover.symm
    let _ : Algebra R S := ψ.toAlgebra
    Module.Finite R (S ⧸ (maximalIdeal R).map ψ) := by
  intro R S ψ _
  let _ : Algebra A B := φ.toAlgebra
  let Q₀ := B ⧸ c.map φ
  let _ : Algebra (A ⧸ c) Q₀ := (Ideal.quotientMap (c.map φ) φ Ideal.le_comap_map).toAlgebra
  have _ : IsScalarTower A (A ⧸ c) Q₀ := .of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Finite (A ⧸ c) Q₀ := Module.Finite.of_restrictScalars_finite A _ _
  have _ : IsArtinianRing (A ⧸ c) := let _ := Ideal.Quotient.field c; inferInstance
  have _ : IsArtinianRing Q₀ := IsArtinianRing.of_finite (A ⧸ c) Q₀
  have hAR : IsScalarTower A R S := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A B S]
    exact (Localization.localRingHom_to_map c p φ hover.symm a).symm
  have hcR : (c.map φ).map (algebraMap B S) ≤ (maximalIdeal R).map ψ := by
    rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
    intro z hz
    rw [Ideal.mem_comap, RingHom.comp_apply, ← Localization.localRingHom_to_map c p φ hover.symm z]
    exact Ideal.mem_map_of_mem ψ (by
      change algebraMap A R z ∈ maximalIdeal R
      rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ hz)
  have hsurj : Function.Surjective ((Ideal.Quotient.mk ((maximalIdeal R).map ψ)).comp (algebraMap B S)) := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨b, s⟩, hmk⟩ := IsLocalization.mk'_surjective p.primeCompl y
    dsimp only at hmk
    have hsp : y * algebraMap B S s.1 = algebraMap B S b := by
      have := IsLocalization.mk'_spec (S := S) b s; rwa [hmk] at this
    let sbar : Q₀ := Ideal.Quotient.mk _ s.1
    let chain : ℕ →o (Ideal Q₀)ᵒᵈ :=
      { toFun n := OrderDual.toDual (Ideal.span {sbar ^ n})
        monotone' m n hmn := by
          change Ideal.span {sbar ^ n} ≤ Ideal.span {sbar ^ m}
          rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
          exact pow_dvd_pow sbar hmn }
    obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition chain
    have hmem : sbar ^ n ∈ Ideal.span {sbar ^ (n + 1)} := by
      have hn' : Ideal.span {sbar ^ n} = Ideal.span {sbar ^ (n + 1)} := hn (n + 1) (Nat.le_succ n)
      rw [← hn']; exact Ideal.subset_span rfl
    obtain ⟨abar, habar⟩ := Ideal.mem_span_singleton.mp hmem
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective abar
    have hdiff : s.1 ^ n * (1 - a * s.1) ∈ c.map φ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have h0 : Ideal.Quotient.mk (c.map φ) (s.1 ^ n) = Ideal.Quotient.mk (c.map φ) (s.1 ^ (n + 1) * a) := habar
      rw [map_mul, map_sub, map_one, map_mul, map_pow]
      have h1 : sbar ^ n - sbar ^ (n + 1) * Ideal.Quotient.mk _ a = 0 := sub_eq_zero.mpr h0
      calc sbar ^ n * (1 - Ideal.Quotient.mk _ a * sbar)
          = sbar ^ n - (sbar ^ n * sbar) * Ideal.Quotient.mk _ a := by ring
        _ = sbar ^ n - sbar ^ (n + 1) * Ideal.Quotient.mk _ a := by rw [pow_succ]
        _ = 0 := h1
    have hmap : (algebraMap B S s.1) ^ n * (1 - algebraMap B S a * algebraMap B S s.1) ∈ (maximalIdeal R).map ψ := by
      simpa [map_mul, map_pow, map_sub, map_one] using hcR (Ideal.mem_map_of_mem _ hdiff)
    obtain ⟨u, hu⟩ := IsLocalization.map_units S s
    have hunit : (↑u⁻¹ : S) * algebraMap B S s.1 = 1 := by rw [← hu, Units.inv_mul]
    have hinv : 1 - algebraMap B S a * algebraMap B S s.1 ∈ (maximalIdeal R).map ψ := by
      have hm := Ideal.mul_mem_left ((maximalIdeal R).map ψ) ((↑u⁻¹ : S) ^ n) hmap
      rwa [← mul_assoc, ← mul_pow, hunit, one_pow, one_mul] at hm
    refine ⟨b * a, ?_⟩; symm
    change Ideal.Quotient.mk ((maximalIdeal R).map ψ) y =
      Ideal.Quotient.mk ((maximalIdeal R).map ψ) (algebraMap B S (b * a))
    rw [Ideal.Quotient.eq]
    have heq : y - algebraMap B S (b * a) = y * (1 - algebraMap B S a * algebraMap B S s.1) := by
      calc y - algebraMap B S (b * a) = y - algebraMap B S b * algebraMap B S a := by rw [map_mul]
        _ = y - (y * algebraMap B S s.1) * algebraMap B S a := by rw [hsp]
        _ = y * (1 - algebraMap B S a * algebraMap B S s.1) := by ring
    rw [heq]; exact Ideal.mul_mem_left _ y hinv
  let gRing : Q₀ →+* (S ⧸ (maximalIdeal R).map ψ) :=
    Ideal.Quotient.lift (c.map φ) ((Ideal.Quotient.mk ((maximalIdeal R).map ψ)).comp (algebraMap B S))
      fun b hb ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hcR (Ideal.mem_map_of_mem _ hb))
  let gQ : Q₀ →ₗ[A] (S ⧸ (maximalIdeal R).map ψ) :=
    { toFun := gRing
      map_add' := map_add gRing
      map_smul' := fun a x ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        change gRing (Ideal.Quotient.mk (c.map φ) (φ a * b)) = _
        change Ideal.Quotient.mk _ (algebraMap B S (φ a * b)) = _
        rw [map_mul, map_mul, RingHom.id_apply, ← Localization.localRingHom_to_map c p φ hover.symm a]
        change (Ideal.Quotient.mk ((maximalIdeal R).map ψ)) (algebraMap R S (algebraMap A R a)) *
          gRing (Ideal.Quotient.mk (c.map φ) b) = _
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A R (S ⧸ (maximalIdeal R).map ψ)]
        rfl }
  have _ : Module.Finite A (S ⧸ (maximalIdeal R).map ψ) :=
    Module.Finite.of_surjective gQ fun z ↦ let ⟨b, hb⟩ := hsurj z; ⟨Ideal.Quotient.mk _ b, hb⟩
  exact Module.Finite.of_restrictScalars_finite A R _

/-- Any finite-type algebra `Q` over a field `k` with only finitely many maximal ideals is
`k`-finite. -/
theorem moduleFinite_of_finiteType_field_finite_maximal
    {k Q : Type*} [Field k] [CommRing Q] [Algebra k Q] [Algebra.FiniteType k Q]
    (hfin : {m : Ideal Q | m.IsMaximal}.Finite) : Module.Finite k Q := by
  have hj : IsJacobsonRing Q := isJacobsonRing_of_finiteType (A := k) (B := Q)
  rw [Module.finite_iff_krullDimLE_zero, Ring.krullDimLE_zero_iff]
  intro P hP
  have hjac : P.jacobson = P := hj.out hP.isRadical
  let S : Set (Ideal Q) := {m : Ideal Q | P ≤ m ∧ m.IsMaximal}
  have hS_fin : S.Finite := hfin.subset fun _ h ↦ h.2
  have hP_eq : P = sInf S := by rw [← hjac]; rfl
  have hprod_le : ∏ m ∈ hS_fin.toFinset, m ≤ P := by
    rw [hP_eq, le_sInf_iff]
    intro m hm
    exact Ideal.prod_le_inf.trans (Finset.inf_le (hS_fin.mem_toFinset.mpr hm))
  have hex : ∀ (t : Finset (Ideal Q)), (∏ m ∈ t, m) ≤ P → ∃ m ∈ t, m ≤ P := fun t ↦ by
    induction t using Finset.induction_on with
    | empty =>
      intro h1; rw [Finset.prod_empty, Ideal.one_eq_top] at h1
      exact absurd (top_le_iff.mp h1) hP.ne_top
    | insert a s ha ih =>
      intro hmul; rw [Finset.prod_insert ha] at hmul
      rcases hP.mul_le.mp hmul with haP | hsP
      · exact ⟨a, Finset.mem_insert_self a s, haP⟩
      · obtain ⟨m, hm, hmP⟩ := ih hsP; exact ⟨m, Finset.mem_insert_of_mem hm, hmP⟩
  obtain ⟨m, hm_mem, hm_le⟩ := hex hS_fin.toFinset hprod_le
  have hmS : m ∈ S := hS_fin.mem_toFinset.mp hm_mem
  exact (le_antisymm hmS.1 hm_le) ▸ hmS.2

end LocalQuotient

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
