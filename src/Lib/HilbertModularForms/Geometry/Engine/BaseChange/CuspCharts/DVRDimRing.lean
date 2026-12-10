module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.RegularLocalRing.Catenary
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Ring-Level DVR Dimension Formula

Proves `succ_le_height_of_isMaximal_over_dvr`: for a finite-type domain `S` over a DVR `O`
(`FaithfulSMul O S`) whose generic fiber `S_K` has Krull dimension `≥ d`, every maximal ideal `P`
of `S` lying over `maximalIdeal O` satisfies `d + 1 ≤ P.height` (via catenarity of `O[X₁,…,Xₙ]`).
-/

@[expose] public section

noncomputable section

open IsLocalRing TauCeti TauCeti.Excellence
open scoped nonZeroDivisors

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

private lemma ker_mvPolynomial_map_residue {O : Type*} [CommRing O] [IsLocalRing O] (n : ℕ) :
    RingHom.ker (MvPolynomial.map (IsLocalRing.residue O) :
        MvPolynomial (Fin n) O →+* MvPolynomial (Fin n) (ResidueField O)) =
      (maximalIdeal O).map (algebraMap O (MvPolynomial (Fin n) O)) := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_)
  · intro f hf
    rw [RingHom.mem_ker, MvPolynomial.ext_iff] at hf
    rw [f.as_sum]
    refine Ideal.sum_mem _ fun s _ ↦ ?_
    have hcoeff : f.coeff s ∈ maximalIdeal O := by
      have h0 := hf s
      rw [MvPolynomial.coeff_map] at h0
      have hz : (0 : MvPolynomial (Fin n) (ResidueField O)).coeff s = 0 := by simp
      rw [hz] at h0
      rwa [← IsLocalRing.ker_residue, RingHom.mem_ker]
    rw [MvPolynomial.monomial_eq, ← MvPolynomial.algebraMap_eq]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hcoeff)
  · rw [Ideal.mem_comap, RingHom.mem_ker, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
    have h0 : IsLocalRing.residue O a = 0 :=
      RingHom.mem_ker.mp (IsLocalRing.ker_residue (R := O) ▸ ha)
    rw [h0, map_zero]

private theorem ringKrullDim_mvPolyLocQuot {O S : Type*} [CommRing O] [IsDomain O]
    [CommRing S] [Algebra O S] (n : ℕ) (φ : MvPolynomial (Fin n) O →ₐ[O] S)
    (hφ : Function.Surjective φ) :
    ringKrullDim (MvPolynomial (Fin n) (FractionRing O) ⧸
      (RingHom.ker φ.toRingHom).map (MvPolynomial.map (algebraMap O (FractionRing O)))) =
      ringKrullDim (Localization ((nonZeroDivisors O).map (algebraMap O S))) := by
  let _ := MvPolynomial.algebraMvPolynomial (σ := Fin n) (R := O) (S := FractionRing O)
  let M_A : Submonoid (MvPolynomial (Fin n) O) :=
    (nonZeroDivisors O).map (algebraMap O (MvPolynomial (Fin n) O))
  let M_S : Submonoid S := (nonZeroDivisors O).map (algebraMap O S)
  have hlocA : IsLocalization M_A (MvPolynomial (Fin n) (FractionRing O)) :=
    MvPolynomial.isLocalization (nonZeroDivisors O) (FractionRing O)
  let f : MvPolynomial (Fin n) (FractionRing O) →+* Localization M_S :=
    IsLocalization.lift (M := M_A) (g := (algebraMap S (Localization M_S)).comp φ.toRingHom)
      fun m ↦ by
        obtain ⟨a, ha, hm⟩ := m.2
        have hEq : φ.toRingHom m.1 = algebraMap O S a := by
          rw [← hm]; exact φ.commutes a
        rw [RingHom.comp_apply, hEq]
        exact IsLocalization.map_units (Localization M_S) (⟨algebraMap O S a, a, ha, rfl⟩ : M_S)
  have hf_surj : Function.Surjective f := by
    intro y
    obtain ⟨s, ⟨_, a, ha, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq M_S y
    obtain ⟨g, rfl⟩ := hφ s
    refine ⟨IsLocalization.mk' (MvPolynomial (Fin n) (FractionRing O)) g
      (⟨algebraMap O _ a, a, ha, rfl⟩ : M_A), ?_⟩
    apply (IsLocalization.map_units (Localization M_S)
      (⟨algebraMap O S a, a, ha, rfl⟩ : M_S)).mul_right_cancel
    have hfa : f (algebraMap (MvPolynomial (Fin n) O) (MvPolynomial (Fin n) (FractionRing O))
        (algebraMap O _ a)) = algebraMap S (Localization M_S) (algebraMap O S a) := by
      have hl := IsLocalization.lift_eq (M := M_A) (S := MvPolynomial (Fin n) (FractionRing O))
        (g := (algebraMap S (Localization M_S)).comp φ.toRingHom)
        (fun m ↦ by
          obtain ⟨b, hb, hm⟩ := m.2
          have hEq : φ.toRingHom m.1 = algebraMap O S b := by rw [← hm]; exact φ.commutes b
          rw [RingHom.comp_apply, hEq]
          exact IsLocalization.map_units (Localization M_S) (⟨algebraMap O S b, b, hb, rfl⟩ : M_S))
        (algebraMap O (MvPolynomial (Fin n) O) a)
      exact hl.trans (by simp)
    rw [IsLocalization.mk'_spec, ← hfa, ← map_mul, IsLocalization.mk'_spec]
    exact IsLocalization.lift_eq (M := M_A) _ g
  have hf_ker : RingHom.ker f =
      (RingHom.ker φ.toRingHom).map (MvPolynomial.map (algebraMap O (FractionRing O))) := by
    change RingHom.ker f = (RingHom.ker φ.toRingHom).map
      (algebraMap (MvPolynomial (Fin n) O) (MvPolynomial (Fin n) (FractionRing O)))
    refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr fun g hg ↦ ?_)
    · intro x hx
      rw [RingHom.mem_ker] at hx
      obtain ⟨g, m, rfl⟩ := IsLocalization.exists_mk'_eq M_A x
      have hgm : f (algebraMap (MvPolynomial (Fin n) O) _ g) = 0 := by
        have hm0 := congrArg (· * f (algebraMap (MvPolynomial (Fin n) O) _ m.1)) hx
        rw [zero_mul, ← map_mul, IsLocalization.mk'_spec] at hm0
        exact hm0
      rw [show f (algebraMap (MvPolynomial (Fin n) O) _ g) =
          algebraMap S (Localization M_S) (φ g) from IsLocalization.lift_eq (M := M_A) _ g] at hgm
      obtain ⟨⟨_, a, ha, rfl⟩, hzero⟩ := (IsLocalization.map_eq_zero_iff M_S _ _).mp hgm
      have hker_ag : algebraMap O (MvPolynomial (Fin n) O) a * g ∈ RingHom.ker φ.toRingHom := by
        rw [RingHom.mem_ker, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ.commutes]
        exact hzero
      have hmem : algebraMap (MvPolynomial (Fin n) O) (MvPolynomial (Fin n) (FractionRing O))
          (algebraMap O _ a * g) ∈ (RingHom.ker φ.toRingHom).map
            (algebraMap (MvPolynomial (Fin n) O) _) :=
        Ideal.mem_map_of_mem _ hker_ag
      rw [map_mul] at hmem
      obtain ⟨ua, hua⟩ := IsLocalization.map_units (MvPolynomial (Fin n) (FractionRing O))
        (⟨algebraMap O _ a, a, ha, rfl⟩ : M_A)
      obtain ⟨um, hum⟩ := IsLocalization.map_units (MvPolynomial (Fin n) (FractionRing O)) m
      have h1 : algebraMap (MvPolynomial (Fin n) O) (MvPolynomial (Fin n) (FractionRing O)) g ∈
          (RingHom.ker φ.toRingHom).map (algebraMap (MvPolynomial (Fin n) O) _) := by
        have hm' := Ideal.mul_mem_left _ (↑ua⁻¹ : MvPolynomial (Fin n) (FractionRing O)) hmem
        rwa [← mul_assoc, ← hua, Units.inv_mul, one_mul] at hm'
      have hx_eq : IsLocalization.mk' (MvPolynomial (Fin n) (FractionRing O)) g m =
          (↑um⁻¹ : MvPolynomial (Fin n) (FractionRing O)) *
            algebraMap (MvPolynomial (Fin n) O) _ g := by
        apply um.isUnit.mul_left_cancel
        rw [← mul_assoc, Units.mul_inv, one_mul, hum, mul_comm, IsLocalization.mk'_spec]
      rw [hx_eq]
      exact Ideal.mul_mem_left _ _ h1
    · rw [Ideal.mem_comap, RingHom.mem_ker,
        show f (algebraMap (MvPolynomial (Fin n) O) _ g) =
          algebraMap S (Localization M_S) (φ g) from IsLocalization.lift_eq (M := M_A) _ g,
        show φ g = 0 from RingHom.mem_ker.mp hg, map_zero]
  exact ringKrullDim_eq_of_ringEquiv
    ((Ideal.quotEquivOfEq hf_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hf_surj))

private lemma height_maximal_mvPoly_over_dvr {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (n : ℕ) (Q : Ideal (MvPolynomial (Fin n) O)) [Q.IsMaximal]
    [Q.LiesOver (maximalIdeal O)] :
    Q.height = 1 + (n : ℕ∞) := by
  have : Module.Flat O (MvPolynomial (Fin n) O) := Module.Flat.of_free
  have : Algebra.HasGoingDown O (MvPolynomial (Fin n) O) := inferInstance
  have hQ_gd := Ideal.height_eq_height_add_height_map_quotientMk_of_hasGoingDown (maximalIdeal O) Q
  have hO_ht : (maximalIdeal O).height = 1 := by
    have h1 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := O)
    rw [IsDiscreteValuationRing.ringKrullDim_eq_one O] at h1
    exact WithBot.coe_inj.mp h1
  let πk : MvPolynomial (Fin n) O →+* MvPolynomial (Fin n) (ResidueField O) :=
    MvPolynomial.map (IsLocalRing.residue O)
  have hπk_surj : Function.Surjective πk :=
    MvPolynomial.map_surjective _ IsLocalRing.residue_surjective
  let ek : MvPolynomial (Fin n) O ⧸
      (maximalIdeal O).map (algebraMap O (MvPolynomial (Fin n) O)) ≃+*
      MvPolynomial (Fin n) (ResidueField O) :=
    (Ideal.quotEquivOfEq (ker_mvPolynomial_map_residue n).symm).trans
      (RingHom.quotientKerEquivOfSurjective hπk_surj)
  have hle_Q : (maximalIdeal O).map (algebraMap O (MvPolynomial (Fin n) O)) ≤ Q :=
    Ideal.map_le_iff_le_comap.mpr (Ideal.LiesOver.over (p := maximalIdeal O) (P := Q)).le
  have : (Q.map (Ideal.Quotient.mk
      ((maximalIdeal O).map (algebraMap O (MvPolynomial (Fin n) O))))).IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact (DoubleQuot.quotQuotEquivQuotOfLE hle_Q).toMulEquiv.isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient Q).mp inferInstance)
  have hQ_fib : (Q.map (Ideal.Quotient.mk
      ((maximalIdeal O).map (algebraMap O (MvPolynomial (Fin n) O))))).height = n := by
    have : ((Q.map (Ideal.Quotient.mk
        ((maximalIdeal O).map (algebraMap O (MvPolynomial (Fin n) O))))).map ek).IsMaximal :=
      Ideal.map_isMaximal_of_equiv ek
    rw [← ek.height_map, MvPolynomial.height_eq_natCard_of_isMaximal, Nat.card_fin]
  rw [hQ_gd, hO_ht, hQ_fib]

private lemma height_add_ringKrullDim_quotient_mvPoly (K : Type) [Field K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime] :
    (I.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin n) K ⧸ I) = (n : WithBot ℕ∞) := by
  have hdim_AK : ringKrullDim (MvPolynomial (Fin n) K) = n := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
  have hI_dim := Ideal.height_add_ringKrullDim_quotient_of_finiteType K I
  rwa [hdim_AK] at hI_dim

private lemma height_ker_eq_map_mvPoly {O S : Type} [CommRing O] [IsDomain O]
    [CommRing S] [IsDomain S] [Algebra O S] [FaithfulSMul O S]
    (n : ℕ) (φ : MvPolynomial (Fin n) O →ₐ[O] S) :
    ((RingHom.ker φ.toRingHom).map (MvPolynomial.map (algebraMap O (FractionRing O)))).IsPrime ∧
      (RingHom.ker φ.toRingHom).height =
        ((RingHom.ker φ.toRingHom).map (MvPolynomial.map (algebraMap O (FractionRing O)))).height := by
  let _ := MvPolynomial.algebraMvPolynomial (σ := Fin n) (R := O) (S := FractionRing O)
  let M_A : Submonoid (MvPolynomial (Fin n) O) :=
    (nonZeroDivisors O).map (algebraMap O (MvPolynomial (Fin n) O))
  have hlocA : IsLocalization M_A (MvPolynomial (Fin n) (FractionRing O)) :=
    MvPolynomial.isLocalization (nonZeroDivisors O) (FractionRing O)
  have : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime φ.toRingHom
  have hdisj : Disjoint (M_A : Set (MvPolynomial (Fin n) O)) (RingHom.ker φ.toRingHom) := by
    rw [Set.disjoint_iff]
    rintro _ ⟨⟨a, ha, rfl⟩, haI⟩
    have h0 : algebraMap O S a = 0 := by
      rw [← φ.commutes a]; exact RingHom.mem_ker.mp haI
    exact (mem_nonZeroDivisors_iff_ne_zero.mp ha)
      ((FaithfulSMul.algebraMap_injective O S) (h0.trans (map_zero _).symm))
  let I_K : Ideal (MvPolynomial (Fin n) (FractionRing O)) :=
    (RingHom.ker φ.toRingHom).map
      (algebraMap (MvPolynomial (Fin n) O) (MvPolynomial (Fin n) (FractionRing O)))
  have hI_K_prime : I_K.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M_A _ _ inferInstance hdisj
  have hcomap : I_K.comap
      (algebraMap (MvPolynomial (Fin n) O) (MvPolynomial (Fin n) (FractionRing O))) =
      RingHom.ker φ.toRingHom :=
    IsLocalization.under_map_of_isPrime_disjoint M_A _ inferInstance hdisj
  refine ⟨hI_K_prime, ?_⟩
  have hunder : (I_K.under (MvPolynomial (Fin n) O)).height = I_K.height :=
    IsLocalization.height_under M_A I_K
  rw [Ideal.under_def, hcomap] at hunder
  exact hunder

private lemma height_ker_eq_mvPoly_over_dvr {O S : Type} [CommRing O] [IsDomain O]
    [CommRing S] [IsDomain S] [Algebra O S] [FaithfulSMul O S]
    (n : ℕ) (φ : MvPolynomial (Fin n) O →ₐ[O] S) (hφ : Function.Surjective φ) :
    ((RingHom.ker φ.toRingHom).height : WithBot ℕ∞) +
        ringKrullDim (Localization ((nonZeroDivisors O).map (algebraMap O S))) = (n : WithBot ℕ∞) := by
  let I_K := (RingHom.ker φ.toRingHom).map (MvPolynomial.map (algebraMap O (FractionRing O)))
  have ⟨_, hI_ht⟩ := height_ker_eq_map_mvPoly n φ
  have hI_dim := height_add_ringKrullDim_quotient_mvPoly (FractionRing O) n I_K
  rw [hI_ht, ← hI_dim, ringKrullDim_mvPolyLocQuot n φ hφ]

private lemma height_map_quotientMk_bot {R : Type*} [CommRing R] (J : Ideal R) :
    (J.map (Ideal.Quotient.mk (⊥ : Ideal R))).height = J.height := by
  let e := RingEquiv.quotientBot R
  rw [← e.height_map (J.map (Ideal.Quotient.mk ⊥))]
  congr 1; ext x; constructor
  · intro hx
    rw [Ideal.mem_map_iff_of_surjective _ e.surjective] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
    obtain ⟨a, ha, rfl⟩ := hy; exact ha
  · intro hx; exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx)

private lemma height_map_quotientMk_ker {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (P : Ideal S) :
    ((P.comap f).map (Ideal.Quotient.mk (RingHom.ker f))).height = P.height := by
  let e := RingHom.quotientKerEquivOfSurjective hf
  rw [← e.height_map ((P.comap f).map (Ideal.Quotient.mk (RingHom.ker f)))]
  congr 1; ext s; constructor
  · intro hs
    rw [Ideal.mem_map_iff_of_surjective _ e.surjective] at hs
    obtain ⟨y, hy, rfl⟩ := hs
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
    obtain ⟨a, ha, rfl⟩ := hy; simpa [e] using ha
  · intro hs
    obtain ⟨a, rfl⟩ := hf s
    have hmem : Ideal.Quotient.mk (RingHom.ker f) a ∈
        (P.comap f).map (Ideal.Quotient.mk (RingHom.ker f)) := Ideal.mem_map_of_mem _ hs
    simpa [e] using Ideal.mem_map_of_mem e hmem

private lemma height_maximal_eq_dim_loc_add_one {O S : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CommRing S] [IsDomain S] [Algebra O S] [FaithfulSMul O S]
    (n : ℕ) (φ : MvPolynomial (Fin n) O →ₐ[O] S) (hφ_surj : Function.Surjective φ)
    (P : Ideal S) [P.IsMaximal] [P.LiesOver (maximalIdeal O)] :
    (P.height : WithBot ℕ∞) =
      ringKrullDim (Localization ((nonZeroDivisors O).map (algebraMap O S))) + 1 := by
  classical
  let I : Ideal (MvPolynomial (Fin n) O) := RingHom.ker φ.toRingHom
  let Q : Ideal (MvPolynomial (Fin n) O) := P.comap φ.toRingHom
  have : I.IsPrime := RingHom.ker_isPrime φ.toRingHom
  have : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective φ.toRingHom hφ_surj
  have hIQ : I ≤ Q := fun a ha ↦ by
    change φ.toRingHom a ∈ P; rw [RingHom.mem_ker.mp ha]; exact P.zero_mem
  have : Q.LiesOver (maximalIdeal O) := ⟨by
    change maximalIdeal O = (P.comap φ.toRingHom).comap (algebraMap O (MvPolynomial (Fin n) O))
    rw [Ideal.comap_comap]
    have hcomp : φ.toRingHom.comp (algebraMap O (MvPolynomial (Fin n) O)) = algebraMap O S :=
      φ.comp_algebraMap
    rw [hcomp]; exact Ideal.LiesOver.over⟩
  have : IsRegularRing O := TauCeti.isRegularRing_of_isRegularLocalRing
  have : IsRegularRing (MvPolynomial (Fin n) O) := MvPolynomial.isRegularRing_of_isRegularRing O
  have : IsCatenary (MvPolynomial (Fin n) O) := IsRegularRing.isCatenary
  have hcat := (TauCeti.Excellence.isCatenary_iff_height_add_of_isNoetherianRing.mp inferInstance)
    ⟨⊥, Ideal.isPrime_bot⟩ ⟨I, inferInstance⟩ ⟨Q, inferInstance⟩ bot_le hIQ
  have hsum : Q.height = I.height + P.height := by
    change (Q.map (Ideal.Quotient.mk ⊥)).height =
      (I.map (Ideal.Quotient.mk ⊥)).height + (Q.map (Ideal.Quotient.mk I)).height at hcat
    rwa [height_map_quotientMk_bot Q, height_map_quotientMk_bot I,
      height_map_quotientMk_ker φ.toRingHom hφ_surj P] at hcat
  have hQ_eq : Q.height = 1 + (n : ℕ∞) := height_maximal_mvPoly_over_dvr n Q
  have hI_eq : (I.height : WithBot ℕ∞) +
      ringKrullDim (Localization ((nonZeroDivisors O).map (algebraMap O S))) = (n : WithBot ℕ∞) :=
    height_ker_eq_mvPoly_over_dvr n φ hφ_surj
  have : IsNoetherianRing S := isNoetherianRing_of_surjective _ _ φ.toRingHom hφ_surj
  obtain ⟨kI, hkI⟩ := ENat.ne_top_iff_exists.mp (I.height_ne_top Ideal.IsPrime.ne_top')
  obtain ⟨kP, hkP⟩ := ENat.ne_top_iff_exists.mp (P.height_ne_top Ideal.IsPrime.ne_top')
  rw [← hkI, ← hkP, hQ_eq] at hsum
  have hsum_nat : 1 + n = kI + kP := by exact_mod_cast hsum
  have _ : IsDomain (Localization ((nonZeroDivisors O).map (algebraMap O S))) :=
    IsLocalization.isDomain_localization fun _ ⟨a, ha, ha_eq⟩ ↦
      ha_eq ▸ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
        nonZeroDivisors.ne_zero ha (FaithfulSMul.algebraMap_injective O S (h0.trans (map_zero _).symm))
  have hloc_le : (kI : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
    rw [← hI_eq, ← hkI]
    exact le_add_of_nonneg_right ringKrullDim_nonneg_of_nontrivial
  have hkI_le : kI ≤ n := by exact_mod_cast hloc_le
  have hdim_eq : ringKrullDim (Localization ((nonZeroDivisors O).map (algebraMap O S))) =
      ((n - kI : ℕ) : WithBot ℕ∞) := by
    rw [← hkI] at hI_eq
    cases hx : ringKrullDim (Localization ((nonZeroDivisors O).map (algebraMap O S))) using WithBot.recBotCoe with
    | bot => rw [hx, WithBot.add_bot] at hI_eq; exact absurd hI_eq WithBot.bot_ne_coe
    | coe x => cases x with
      | top => rw [hx] at hI_eq; simp at hI_eq; exact absurd (WithBot.coe_inj.mp hI_eq) (ENat.top_ne_natCast n)
      | coe x =>
        rw [hx] at hI_eq
        have hxn : kI + x = n := by exact_mod_cast hI_eq
        exact congrArg ((↑) : ℕ∞ → WithBot ℕ∞) (congrArg ((↑) : ℕ → ℕ∞) (by omega : x = n - kI))
  rw [hdim_eq, ← hkP]
  exact congrArg ((↑) : ℕ∞ → WithBot ℕ∞) (congrArg ((↑) : ℕ → ℕ∞) (by omega : kP = (n - kI) + 1))

/-- **Ring-level DVR dimension formula:** if `S` is a finite-type domain over a DVR `O`
(`FaithfulSMul O S`) whose generic fiber `S_K` has Krull dimension `≥ d`, then every maximal ideal
`P` of `S` lying over `maximalIdeal O` satisfies `d + 1 ≤ P.height`. -/
theorem succ_le_height_of_isMaximal_over_dvr {O S : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CommRing S] [IsDomain S] [Algebra O S] [FaithfulSMul O S]
    [Algebra.FiniteType O S] {d : ℕ}
    (hdim : (d : WithBot ℕ∞) ≤ ringKrullDim (Localization ((nonZeroDivisors O).map (algebraMap O S))))
    (P : Ideal S) [P.IsMaximal] [P.LiesOver (maximalIdeal O)] :
    ((d + 1 : ℕ) : ℕ∞) ≤ P.height := by
  classical
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := O) (A := S)
  let e_t : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let φ : MvPolynomial (Fin t.card) O →ₐ[O] S := MvPolynomial.aeval fun i ↦ (e_t i : S)
  have hφ_surj : Function.Surjective φ := fun s ↦ by
    have hs : s ∈ φ.range := by
      rw [MvPolynomial.aeval_range, show Set.range (fun i : Fin t.card ↦ (e_t i : S)) = (t : Set S) by
        ext x; exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e_t i).2, fun hx ↦ ⟨e_t.symm ⟨x, hx⟩, by simp⟩⟩, ht]
      exact Algebra.mem_top
    exact hs
  have heq := height_maximal_eq_dim_loc_add_one t.card φ hφ_surj P
  have hle : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ (P.height : WithBot ℕ∞) := by
    rw [heq]; push_cast; exact add_le_add hdim le_rfl
  exact WithBot.coe_le_coe.mp hle

/-- **Ring-level upper DVR dimension formula:** if `S` is a finite-type domain over a DVR `O`
(`FaithfulSMul O S`) whose generic fiber `S_K` has Krull dimension `≤ d`, then `dim S ≤ d + 1`. -/
theorem ringKrullDim_le_succ_of_finiteType_over_dvr {O S : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CommRing S] [IsDomain S] [Algebra O S] [FaithfulSMul O S]
    [Algebra.FiniteType O S] {d : ℕ}
    (hdim : ringKrullDim (Localization ((nonZeroDivisors O).map (algebraMap O S))) ≤ (d : WithBot ℕ∞)) :
    ringKrullDim S ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
  classical
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := O) (A := S)
  let e_t : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let φ : MvPolynomial (Fin t.card) O →ₐ[O] S := MvPolynomial.aeval fun i ↦ (e_t i : S)
  have hφ_surj : Function.Surjective φ := fun s ↦ by
    have hs : s ∈ φ.range := by
      rw [MvPolynomial.aeval_range, show Set.range (fun i : Fin t.card ↦ (e_t i : S)) = (t : Set S) by
        ext x; exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e_t i).2, fun hx ↦ ⟨e_t.symm ⟨x, hx⟩, by simp⟩⟩, ht]
      exact Algebra.mem_top
    exact hs
  refine iSup_le fun l ↦ ?_
  obtain ⟨M, hM, hlast⟩ := Ideal.exists_le_maximal l.last.asIdeal l.last.isPrime.ne_top
  have hM_le : (M.height : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
    let q := M.comap (algebraMap O S)
    have hq_prime : q.IsPrime := Ideal.IsPrime.comap (algebraMap O S)
    by_cases hbot : q = ⊥
    · let M_S : Submonoid S := (nonZeroDivisors O).map (algebraMap O S)
      have hdisj : Disjoint (M_S : Set S) M := Set.disjoint_iff.mpr fun _ ⟨⟨a, ha, ha_eq⟩, haM⟩ ↦
        (mem_nonZeroDivisors_iff_ne_zero.mp ha)
          (by have : a ∈ q := show algebraMap O S a ∈ M from ha_eq ▸ haM; rwa [hbot, Ideal.mem_bot] at this)
      have : M.IsPrime := inferInstance
      have hP : (M.map (algebraMap S (Localization M_S))).IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint M_S (Localization M_S) M inferInstance hdisj
      have hht : M.height = (M.map (algebraMap S (Localization M_S))).height := by
        have hunder := IsLocalization.height_under M_S (M.map (algebraMap S (Localization M_S)))
        rw [IsLocalization.under_map_of_isPrime_disjoint M_S (Localization M_S) inferInstance hdisj] at hunder
        exact hunder
      rw [hht]
      exact (Ideal.height_le_ringKrullDim_of_ne_top hP.ne_top).trans
        (hdim.trans (by push_cast; exact le_add_of_nonneg_right zero_le_one))
    · have : q.IsMaximal := hq_prime.isMaximal hbot
      have : M.LiesOver (maximalIdeal O) := ⟨(IsLocalRing.eq_maximalIdeal ‹_›).symm⟩
      rw [height_maximal_eq_dim_loc_add_one t.card φ hφ_surj M]
      exact add_le_add hdim le_rfl
  have hl_le : (l.length : WithBot ℕ∞) ≤ (M.height : WithBot ℕ∞) := WithBot.coe_le_coe.mpr <|
    (Order.length_le_height_last (p := l)).trans <|
      (PrimeSpectrum.height_eq_orderHeight l.last).symm.trans_le (Ideal.height_mono hlast)
  exact hl_le.trans hM_le

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
