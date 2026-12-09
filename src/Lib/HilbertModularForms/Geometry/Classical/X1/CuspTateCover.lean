module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic
import Lib.HilbertModularForms.Geometry.Classical.X1.CuspTatePurity
import Lib.HilbertModularForms.Geometry.Classical.X1.CuspTateTorsion
import Lib.HilbertModularForms.Geometry.Classical.X1.CuspTateUnramified
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.AdicCompletion.DiscreteValuationRing
import TauCeti.RingTheory.AdicCompletion.ResidueField
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.RegularLocalRing.Purity
import TauCeti.RingTheory.Unramified.LocalRing

/-! # Kummer Splitting at Cusp Points via Local Purity and Standard Tame Covers -/

@[expose] public section

namespace Lib.HilbertModularForms.Geometry.Classical.X1

open TauCeti IsLocalRing Polynomial
open scoped TensorProduct AddSubgroup

private lemma isRegularLocalRing_of_isRegularRing_of_isLocalRing {R : Type} [CommRing R]
    [IsRegularRing R] [IsLocalRing R] : IsRegularLocalRing R := by
  let e := IsLocalization.atUnits R (maximalIdeal R).primeCompl (S := Localization.AtPrime (maximalIdeal R))
    fun _ hx ↦ IsLocalRing.notMem_maximalIdeal.mp hx
  have _ : IsRegularLocalRing (Localization.AtPrime (maximalIdeal R)) := IsRegularRing.isRegularLocalRing_localization (maximalIdeal R)
  exact IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv

private lemma isFractionRing_of_isLocalization_away {A' A'f : Type} [CommRing A'] [IsDomain A']
    [CommRing A'f] [Algebra A' A'f] {g : A'} (hg0 : g ≠ 0) [IsLocalization.Away g A'f] :
    IsFractionRing A' (FractionRing A'f) := by
  have hg_nzd : Submonoid.powers g ≤ nonZeroDivisors A' :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg0)
  have _ : IsDomain A'f := IsLocalization.isDomain_of_le_nonZeroDivisors A'f hg_nzd
  have _ : FaithfulSMul A' (FractionRing A'f) :=
    (faithfulSMul_iff_algebraMap_injective A' (FractionRing A'f)).mpr <| by
      rw [IsScalarTower.algebraMap_eq A' A'f (FractionRing A'f)]
      exact (IsFractionRing.injective A'f (FractionRing A'f)).comp (IsLocalization.injective A'f hg_nzd)
  refine IsFractionRing.of_field A' (FractionRing A'f) fun z ↦ ?_
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hzab⟩ := IsLocalization.surj (nonZeroDivisors A'f) z
  obtain ⟨⟨x₁, y₁, n₁, hn₁⟩, ha1⟩ := IsLocalization.surj (Submonoid.powers g) a
  obtain ⟨⟨x₂, y₂, n₂, hn₂⟩, hb1⟩ := IsLocalization.surj (Submonoid.powers g) b
  have hx₂_ne : x₂ ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hb
    ((IsLocalization.map_units A'f (⟨y₂, ⟨n₂, hn₂⟩⟩ : Submonoid.powers g)).mul_left_eq_zero.mp (by simpa [h0] using hb1))
  refine ⟨x₁ * g ^ n₂, x₂ * g ^ n₁, eq_div_iff ((map_ne_zero_iff _
    (FaithfulSMul.algebraMap_injective A' (FractionRing A'f))).mpr (mul_ne_zero hx₂_ne (pow_ne_zero _ hg0))) |>.mpr ?_⟩
  have h1 := congrArg (algebraMap A'f (FractionRing A'f)) ha1
  have h2 := congrArg (algebraMap A'f (FractionRing A'f)) hb1
  simp only [← hn₁, ← hn₂, map_mul, ← IsScalarTower.algebraMap_apply] at h1 h2
  calc z * algebraMap A' (FractionRing A'f) (x₂ * g ^ n₁)
      = z * (algebraMap A' (FractionRing A'f) x₂ * algebraMap A' (FractionRing A'f) (g ^ n₁)) := by rw [map_mul]
    _ = (z * algebraMap A'f (FractionRing A'f) b) *
          (algebraMap A' (FractionRing A'f) (g ^ n₂) * algebraMap A' (FractionRing A'f) (g ^ n₁)) := by
          rw [← h2]; ring
    _ = (algebraMap A'f (FractionRing A'f) a * algebraMap A' (FractionRing A'f) (g ^ n₁)) *
          algebraMap A' (FractionRing A'f) (g ^ n₂) := by rw [hzab]; ring
    _ = algebraMap A' (FractionRing A'f) (x₁ * g ^ n₂) := by rw [h1, map_mul]

private lemma module_finite_localization_of_finite {A' T_L V₁ B₁ : Type} [CommRing A'] [CommRing T_L]
    [Algebra A' T_L] [Module.Finite A' T_L] (𝔭 : Ideal A') [𝔭.IsPrime]
    [CommRing V₁] [Algebra A' V₁] [IsLocalization.AtPrime V₁ 𝔭]
    [CommRing B₁] [Algebra T_L B₁] [Algebra A' B₁] [Algebra V₁ B₁]
    [IsScalarTower A' T_L B₁] [IsScalarTower A' V₁ B₁]
    [IsLocalization (Algebra.algebraMapSubmonoid T_L 𝔭.primeCompl) B₁] :
    Module.Finite V₁ B₁ := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A') (M := T_L)
  refine Module.finite_def.mpr ⟨S.image (algebraMap T_L B₁), eq_top_iff.mpr fun b _ ↦ ?_⟩
  obtain ⟨⟨t, _, a, ha, rfl⟩, hb⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid T_L 𝔭.primeCompl) b
  let v_inv := IsLocalization.mk' V₁ (1 : A') ⟨a, ha⟩
  have hbv : b = v_inv • algebraMap T_L B₁ t := by
    rw [Algebra.smul_def]
    apply (IsLocalization.map_units B₁
      (⟨algebraMap A' T_L a, ⟨a, ha, rfl⟩⟩ : Algebra.algebraMapSubmonoid T_L 𝔭.primeCompl)).mul_right_cancel
    rw [hb, mul_assoc, mul_comm (algebraMap T_L B₁ t), ← mul_assoc,
      ← IsScalarTower.algebraMap_apply A' T_L B₁, IsScalarTower.algebraMap_apply A' V₁ B₁,
      ← map_mul, IsLocalization.mk'_spec V₁ (1 : A') ⟨a, ha⟩, map_one, map_one, one_mul]
  rw [hbv]; refine Submodule.smul_mem _ _ ?_
  refine Submodule.span_induction
    (p := fun z _ ↦ algebraMap T_L B₁ z ∈ Submodule.span V₁ (S.image (algebraMap T_L B₁) : Set B₁))
    (fun _ hx ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)))
    (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun r _ _ hx ↦ by
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A' T_L B₁,
        IsScalarTower.algebraMap_apply A' V₁ B₁, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hx)
    (hS.symm ▸ Submodule.mem_top)

private lemma dvr_unramified_at_root (A Af Sf A' A'f L' : Type) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (ResidueField A)] [IsRegularLocalRing A]
    {f : A} (hf_mem : f ∈ maximalIdeal A) (_hf₀ : f ∈ nonZeroDivisors A)
    [IsRegularRing (A ⧸ Ideal.span {f})] (hchar_quot : CharZero (A ⧸ Ideal.span {f}))
    (M' : ℕ) (hM' : 5 ≤ M') (E : WeierstrassCurve A) (hc4 : IsUnit E.c₄) (hc6 : IsUnit E.c₆)
    (u_Δ : Aˣ) {w : ℕ} (hw : 1 ≤ w) (hΔ : E.Δ = (u_Δ : A) * f ^ w)
    [CommRing Af] [Algebra A Af] [IsLocalization.Away f Af]
    [CommRing Sf] [Algebra Af Sf] [Algebra A Sf] [IsScalarTower A Af Sf]
    (hmod : ∀ (K : Type) [Field K] [Algebra A K] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra A Ω]
      [IsScalarTower A K Ω] (g : Sf →ₐ[A] Ω), (letI := Classical.decEq K; letI := Classical.decEq Ω;
        ∀ P : (E.baseChange Ω).toAffine.Point[(M' : ℤ)], ∃ Q : (E.baseChange K).toAffine.Point[(M' : ℤ)],
          WeierstrassCurve.Affine.Point.map (Algebra.ofId K Ω) Q.1 = P.1) → ∀ s : Sf, g s ∈ Set.range (algebraMap K Ω))
    [CommRing A'] [IsRegularLocalRing A'] [Algebra A A']
    (_hA_inj : Function.Injective (algebraMap A A'))
    {f_root : A'} (hf_root0 : f_root ≠ 0) (hf_pow : f_root ^ M' = algebraMap A A' f)
    [CommRing A'f] [Algebra A' A'f] [Algebra Af A'f] [Algebra A A'f]
    [IsScalarTower A A' A'f] [IsScalarTower A Af A'f] [IsLocalization.Away (f_root ^ M') A'f]
    [IsFractionRing A' (FractionRing A'f)]
    [Field L'] [Algebra (FractionRing A'f) L'] [Algebra A'f L'] [Algebra A' L']
    [IsScalarTower A' A'f L'] [IsScalarTower A'f (FractionRing A'f) L'] [IsScalarTower A' (FractionRing A'f) L']
    [FaithfulSMul A' L']
    (χ : (FractionRing A'f ⊗[A'f] (A'f ⊗[Af] Sf)) →ₐ[FractionRing A'f] L') (hχ : Function.Surjective χ)
    [Module.Finite (FractionRing A'f) L']
    [Module.Finite A' ↥(integralClosure A' L')]
    {q : Ideal ↥(integralClosure A' L')} [q.IsPrime] (hq_ht : q.height = 1)
    (hxq : f_root ∈ q.under A') (h_eq : (A' ⧸ Ideal.span {f_root}) ≃ₐ[A] (A ⧸ Ideal.span {f})) :
    Algebra.IsUnramifiedAt A' q := by
  let T_L := ↥(integralClosure A' L')
  have _ : IsNoetherianRing T_L := isNoetherian_of_tower A' inferInstance
  have _ : IsDomain A' := IsRegularLocalRing.isDomain
  have _ : IsDomain A'f := IsLocalization.isDomain_of_le_nonZeroDivisors A'f
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero M' hf_root0)))
  have _ : IsIntegrallyClosed T_L := integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing A'f)
  have _ : IsDomain T_L := inferInstance
  have _ : IsLocalRing (A ⧸ Ideal.span {f}) :=
    have : Nontrivial (A ⧸ Ideal.span {f}) := Ideal.Quotient.nontrivial_iff.mpr fun h ↦
      (maximalIdeal.isMaximal A).ne_top (top_le_iff.mp (h ▸ (Ideal.span_singleton_le_iff_mem _).mpr hf_mem))
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have _ : IsRegularLocalRing (A ⧸ Ideal.span {f}) := isRegularLocalRing_of_isRegularRing_of_isLocalRing
  have _ : IsDomain (A' ⧸ Ideal.span {f_root}) := h_eq.toMulEquiv.isDomain _
  have h𝔭₀_prime : (Ideal.span {f_root}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  have _ : Module.IsTorsionFree A' T_L := inferInstance; have _ : Algebra.HasGoingDown A' T_L := inferInstance
  have hunder : q.under A' = Ideal.span {f_root} := by
    by_contra hne
    obtain ⟨P, hPq, _, hPl⟩ := Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt (S := T_L) q
      (lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr hxq) (Ne.symm hne))
    have hP_ne_bot : P ≠ ⊥ := fun h0 ↦ hf_root0 <| FaithfulSMul.algebraMap_injective A' T_L <| by
      have hfP : algebraMap A' T_L f_root ∈ P := by
        have := hPl.over; rw [← Ideal.mem_comap, ← Ideal.under_def, ← this]; exact Ideal.mem_span_singleton_self f_root
      rw [h0, Ideal.mem_bot] at hfP; exact hfP.trans (map_zero _).symm
    have hP_ht : P.height < (1 : ℕ) := Ideal.height_le_iff.mp (by rw [hq_ht]; rfl) P inferInstance
      (lt_of_le_of_ne hPq fun hpeq ↦ by have := hPl.over; rw [hpeq] at this; exact hne this.symm)
    have hP_min : P ∈ minimalPrimes T_L := Ideal.height_eq_zero_iff.mp (Order.lt_one_iff.mp (by simpa using hP_ht))
    exact hP_ne_bot (le_antisymm (hP_min.2 ⟨inferInstance, bot_le⟩ bot_le) bot_le)
  let 𝔭 := q.under A'
  let V₁ := Localization.AtPrime 𝔭
  have _ : IsNoetherianRing V₁ := inferInstance
  have _ : IsDomain V₁ := IsLocalization.isDomain_localization 𝔭.primeCompl_le_nonZeroDivisors
  have _ : IsIntegrallyClosed V₁ := isIntegrallyClosed_of_isLocalization V₁ 𝔭.primeCompl
    𝔭.primeCompl_le_nonZeroDivisors
  let x : V₁ := algebraMap A' V₁ f_root
  have hV₁_inj : Function.Injective (algebraMap A' V₁) :=
    IsLocalization.injective V₁ 𝔭.primeCompl_le_nonZeroDivisors
  have hx0 : x ≠ 0 := (map_ne_zero_iff _ hV₁_inj).mpr hf_root0
  have hmaxV₁ : maximalIdeal V₁ = Ideal.span {x} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭 V₁,
      congrArg (Ideal.map (algebraMap A' V₁)) hunder, Ideal.map_span, Set.image_singleton]
  have _ : IsPrincipalIdealRing V₁ :=
    have hp : Submodule.IsPrincipal (maximalIdeal V₁) := ⟨⟨x, hmaxV₁⟩⟩
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain V₁).out 1 5).mpr hp
  have _ : IsDiscreteValuationRing V₁ :=
    { not_a_field' := fun hf ↦ hx0 (Ideal.span_singleton_eq_bot.mp (hmaxV₁.symm.trans hf)) }
  have hx_irr : Irreducible x :=
    (Ideal.span_singleton_prime hx0 |>.mp (hmaxV₁ ▸ (maximalIdeal.isMaximal V₁).isPrime)).irreducible
  have _ : CharZero (A' ⧸ Ideal.span {f_root}) := ⟨fun m n h ↦
    Nat.cast_injective (R := A ⧸ Ideal.span {f}) (by simpa [map_natCast] using congrArg h_eq h)⟩
  have _ : CharZero (ResidueField V₁) := ⟨fun m n h ↦ by
    suffices ∀ a b : ℕ, b ≤ a → (a : ResidueField V₁) = (b : ResidueField V₁) → a = b from
      (le_total n m).elim (fun hle ↦ this m n hle h) (fun hle ↦ (this n m hle h.symm).symm)
    intro a b hba hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hba
    have hk_res : residue V₁ (k : V₁) = 0 := by
      have h' : (k : ResidueField V₁) + (b : ResidueField V₁) = 0 + (b : ResidueField V₁) := by
        simpa [Nat.cast_add] using hab
      simpa [map_natCast] using add_right_cancel h'
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hmaxV₁ ▸ (Ideal.Quotient.eq_zero_iff_mem.mp hk_res))
    obtain ⟨⟨c, ⟨s, hs⟩⟩, hcu⟩ := IsLocalization.surj 𝔭.primeCompl u
    have hmul_eq : algebraMap A' V₁ (s * (k : A')) = algebraMap A' V₁ (f_root * c) := by
      rw [map_mul, map_natCast, hu, mul_left_comm, mul_comm (algebraMap A' V₁ s), hcu, ← map_mul]
    have hsc : s * (k : A') ∈ Ideal.span {f_root} :=
      (hV₁_inj hmul_eq).symm ▸ Ideal.mem_span_singleton.mpr ⟨c, rfl⟩
    have hmem : (k : A') ∈ Ideal.span {f_root} :=
      (h𝔭₀_prime.mem_or_mem hsc).resolve_left (by rwa [← hunder])
    have hk0 : k = 0 := by simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [hk0, zero_add]⟩
  let MT := Algebra.algebraMapSubmonoid T_L 𝔭.primeCompl
  let B₁ := Localization MT
  have hMT_nzd : MT ≤ nonZeroDivisors T_L := by
    rintro _ ⟨s, hs, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A' T_L)).mpr
      (ne_of_mem_of_not_mem (zero_mem 𝔭) hs |>.symm))
  have _ : IsDomain B₁ := IsLocalization.isDomain_localization hMT_nzd
  have hunit_𝔭 : ∀ s : 𝔭.primeCompl, IsUnit (algebraMap A' B₁ s) := fun s ↦ by
    rw [IsScalarTower.algebraMap_apply A' T_L B₁]
    exact IsLocalization.map_units B₁ (⟨algebraMap A' T_L s.1, ⟨s.1, s.2, rfl⟩⟩ : MT)
  let _ : Algebra V₁ B₁ := (IsLocalization.lift (M := 𝔭.primeCompl) (S := V₁) hunit_𝔭).toAlgebra
  have _ : IsScalarTower A' V₁ B₁ := .of_algebraMap_eq fun r ↦ (IsLocalization.lift_eq _ r).symm
  have _ : FaithfulSMul V₁ B₁ := (faithfulSMul_iff_algebraMap_injective V₁ B₁).mpr fun v₁ v₂ h ↦ by
    obtain ⟨⟨a₁, s₁⟩, h₁⟩ := IsLocalization.surj 𝔭.primeCompl v₁; obtain ⟨⟨a₂, s₂⟩, h₂⟩ := IsLocalization.surj 𝔭.primeCompl v₂
    have ha : a₁ * s₂.1 = a₂ * s₁.1 := FaithfulSMul.algebraMap_injective A' T_L <| IsLocalization.injective B₁ hMT_nzd <| by
      rw [← IsScalarTower.algebraMap_apply A' T_L B₁, ← IsScalarTower.algebraMap_apply A' T_L B₁, map_mul, map_mul]
      simp only [IsScalarTower.algebraMap_apply A' V₁ B₁]; rw [← h₁, ← h₂, map_mul, map_mul, h]; ring
    apply (IsLocalization.map_units V₁ s₁).mul_right_cancel; apply (IsLocalization.map_units V₁ s₂).mul_right_cancel
    rw [h₁, mul_assoc v₂, mul_comm ((algebraMap A' V₁) ↑s₁), ← mul_assoc v₂, h₂, ← map_mul, ← map_mul, ha]
  have _ : Module.IsTorsionFree V₁ B₁ := ⟨fun v hv _ _ h ↦ by
    dsimp only at h; rw [Algebra.smul_def, Algebra.smul_def] at h
    exact mul_left_cancel₀ (fun h0 ↦ hv.ne_zero
      (FaithfulSMul.algebraMap_injective V₁ B₁ (h0.trans (map_zero _).symm))) h⟩
  have _ : Module.Finite V₁ B₁ := module_finite_localization_of_finite (T_L := T_L) 𝔭
  have _ : IsFractionRing T_L L' := IsIntegralClosure.isFractionRing_of_finite_extension A' (FractionRing A'f) L' T_L
  let _ : Algebra B₁ L' := (IsLocalization.lift (M := MT) (S := B₁) (fun ⟨_, ht⟩ ↦ IsUnit.mk0 _
    ((map_ne_zero_iff _ (IsFractionRing.injective T_L L')).mpr (nonZeroDivisors.ne_zero (hMT_nzd ht))))).toAlgebra
  have _ : IsScalarTower T_L B₁ L' := .of_algebraMap_eq fun _ ↦ (IsLocalization.lift_eq _ _).symm
  have _ : IsScalarTower A' B₁ L' := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply A' T_L L', IsScalarTower.algebraMap_apply A' T_L B₁, ← IsScalarTower.algebraMap_apply T_L B₁ L']
  have _ : IsFractionRing B₁ L' := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization MT B₁ L'
  have hdisj_q : Disjoint (MT : Set T_L) q := Set.disjoint_left.mpr fun _ ⟨s, hs, hst⟩ hqt ↦
    hs (by change s ∈ q.under A'; rw [Ideal.under_def, Ideal.mem_comap, hst]; exact hqt)
  let q₁ := q.map (algebraMap T_L B₁)
  have _ : q₁.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint MT B₁ q inferInstance hdisj_q
  have hq₁_under_T : q₁.under T_L = q := IsLocalization.under_map_of_isPrime_disjoint MT B₁ inferInstance hdisj_q
  have hq₁_under_V₁ : q₁.under V₁ = maximalIdeal V₁ := by
    have _ : (q₁.under V₁).IsPrime := inferInstance
    refine ((maximalIdeal.isMaximal V₁).eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
    rw [hmaxV₁, Ideal.span_singleton_le_iff_mem, Ideal.under_def, Ideal.mem_comap]
    show algebraMap V₁ B₁ (algebraMap A' V₁ f_root) ∈ q₁
    rw [← IsScalarTower.algebraMap_apply A' V₁ B₁, IsScalarTower.algebraMap_apply A' T_L B₁]
    exact Ideal.mem_map_of_mem _ (by rwa [← Ideal.mem_comap, ← Ideal.under_def])
  have _ : q₁.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap V₁ B₁)
    (Algebra.IsIntegral.isIntegral (R := V₁)) q₁ (by rw [← Ideal.under_def, hq₁_under_V₁]; exact maximalIdeal.isMaximal V₁)
  let D := Localization.AtPrime q₁
  have _ : IsDomain D := IsLocalization.isDomain_localization q₁.primeCompl_le_nonZeroDivisors
  have _ : IsLocalization.AtPrime D q :=
    have hP : (q₁.comap (algebraMap T_L B₁)).primeCompl = q.primeCompl := by
      ext z; change z ∉ q₁.under T_L ↔ z ∉ q; rw [hq₁_under_T]
    (congrArg (fun M : Submonoid T_L ↦ IsLocalization M D) hP).mp
      (IsLocalization.isLocalization_isLocalization_atPrime_isLocalization MT D q₁)
  have _ : IsDiscreteValuationRing D := IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hq_ht D
  have _ : IsLocalHom (algebraMap V₁ D) := ⟨fun v hv ↦ by_contra fun hnv ↦
    (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp (by
      rw [IsScalarTower.algebraMap_apply V₁ B₁ D, IsLocalization.AtPrime.to_map_mem_maximal_iff D q₁,
        ← Ideal.mem_comap, ← Ideal.under_def, hq₁_under_V₁]; exact (mem_maximalIdeal v).mpr (mem_nonunits_iff.mpr hnv)))) hv⟩
  let V := AdicCompletion (maximalIdeal V₁) V₁
  have _ : IsLocalRing V := TauCeti.AdicCompletion.isLocalRing_of_le (le_rfl : maximalIdeal V₁ ≤ _) (IsNoetherian.noetherian _)
  have _ : IsDiscreteValuationRing V := inferInstance
  have _ : CharZero (ResidueField V) := ⟨fun m n h ↦ Nat.cast_injective (R := ResidueField V₁)
    (by simpa [map_natCast] using congrArg (TauCeti.AdicCompletion.residueFieldEquiv V₁).symm h)⟩
  let _ : Algebra A V := ((algebraMap V₁ V).comp ((algebraMap A' V₁).comp (algebraMap A A'))).toAlgebra
  have hΔ_V : (E.baseChange V).Δ =
      ((Units.map (algebraMap A V).toMonoidHom u_Δ : Vˣ) : V) * (algebraMap V₁ V x) ^ (w * M') := by
    change (E.map (algebraMap A V)).Δ = _; rw [WeierstrassCurve.map_Δ, hΔ, map_mul, map_pow, Units.coe_map, mul_comm w M', pow_mul]
    congr 2; change algebraMap V₁ V (algebraMap A' V₁ (algebraMap A A' f)) = (algebraMap V₁ V x) ^ M'; rw [← hf_pow, map_pow, map_pow]
  have hc4V : IsUnit (E.baseChange V).c₄ := by change IsUnit (E.map _).c₄; rw [WeierstrassCurve.map_c₄]; exact hc4.map _
  have hc6V : IsUnit (E.baseChange V).c₆ := by change IsUnit (E.map _).c₆; rw [WeierstrassCurve.map_c₆]; exact hc6.map _
  obtain ⟨W, _, _, _, _, _, _, hxW, _, htorW⟩ := exists_torsion_split_of_tate_div V
    (adicCompletion_irreducible_map V₁ hx_irr) hM' (E.baseChange V) hc4V hc6V
    (Units.map (algebraMap A V).toMonoidHom u_Δ) hw hΔ_V
  have hV_W_inj : Function.Injective (algebraMap V W) := dvr_inj_of_irreducible_map (algebraMap V W) (adicCompletion_irreducible_map V₁ hx_irr) hxW.ne_zero
  have hunit_VW : ∀ r : nonZeroDivisors V, IsUnit (((algebraMap W (FractionRing W)).comp (algebraMap V W)) r) := fun r ↦
    IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective W (FractionRing W))).mpr ((map_ne_zero_iff _ hV_W_inj).mpr (nonZeroDivisors.ne_zero r.2)))
  let _ : Algebra (FractionRing V) (FractionRing W) := (IsLocalization.lift (M := nonZeroDivisors V) (S := FractionRing V) (g := (algebraMap W (FractionRing W)).comp (algebraMap V W)) hunit_VW).toAlgebra
  have _ : IsScalarTower V (FractionRing V) (FractionRing W) := .of_algebraMap_eq fun v ↦ (IsLocalization.lift_eq (M := nonZeroDivisors V) (S := FractionRing V) (g := (algebraMap W (FractionRing W)).comp (algebraMap V W)) hunit_VW v).symm
  let _ : Algebra A (FractionRing W) := ((algebraMap V (FractionRing W)).comp (algebraMap A V)).toAlgebra
  have hEW_eq : (E.baseChange V).baseChange (FractionRing W) = E.baseChange (FractionRing W) :=
    (E.map_map (algebraMap A V) (algebraMap V (FractionRing W))).symm
  have hEΩ_eq : (E.baseChange V).baseChange (AlgebraicClosure (FractionRing W)) = E.baseChange (AlgebraicClosure (FractionRing W)) :=
    (E.map_map (algebraMap A V) (algebraMap V (AlgebraicClosure (FractionRing W)))).trans <| congrArg E.map <| RingHom.ext fun a ↦ by
      rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply V (FractionRing W) (AlgebraicClosure (FractionRing W))]
      change algebraMap (FractionRing W) _ (algebraMap A (FractionRing W) a) = _
      rw [← IsScalarTower.algebraMap_apply A (FractionRing W) (AlgebraicClosure (FractionRing W))]
  have hx_irr_D : Irreducible (algebraMap V₁ D x) := by
    refine dvr_ramification_one_of_splits V₁ hx_irr B₁ q₁ hq₁_under_V₁ D W hxW fun D_V _ _ _ _ _ _ _ _ πV hπ_surj hπ_B₁ 𝔪L _ ↦
      exists_algHom_fractionRing_W (f_root := f_root) hx_irr hV₁_inj χ hχ E hmod πV hπ_surj hπ_B₁ (fun _ ↦ rfl) (fun P ↦ ?_) 𝔪L
    have hΔ_W : (E.baseChange (FractionRing W)).Δ ≠ 0 := by
      rw [← hEW_eq]; change ((E.baseChange V).map (algebraMap V (FractionRing W))).Δ ≠ 0; rw [WeierstrassCurve.map_Δ, hΔ_V, map_mul, map_pow]
      exact mul_ne_zero (Units.map (algebraMap V (FractionRing W)).toMonoidHom (Units.map (algebraMap A V).toMonoidHom u_Δ)).ne_zero
        (pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective W (FractionRing W))).mpr hxW.ne_zero))
    have hE_W : ((E.baseChange V).baseChange (FractionRing W)).IsElliptic := by rw [hEW_eq]; exact ⟨IsUnit.mk0 _ hΔ_W⟩
    have hE_Ω : ((E.baseChange V).baseChange (AlgebraicClosure (FractionRing W))).IsElliptic := by
      rw [hEΩ_eq]; change (E.map (algebraMap A (AlgebraicClosure (FractionRing W)))).IsElliptic
      rw [IsScalarTower.algebraMap_eq A (FractionRing W) (AlgebraicClosure (FractionRing W)), ← WeierstrassCurve.map_map]
      exact ⟨by rw [WeierstrassCurve.map_Δ]; exact (IsUnit.mk0 _ hΔ_W).map _⟩
    let _ := Classical.decEq (FractionRing W); let _ := Classical.decEq (AlgebraicClosure (FractionRing W))
    let ptEquiv : ∀ {F : Type} [Field F] [DecidableEq F] {C₁ C₂ : WeierstrassCurve F}, C₁ = C₂ → C₁.toAffine.Point ≃+ C₂.toAffine.Point := fun {F} _ _ C₁ C₂ h ↦ by subst h; exact AddEquiv.refl _
    have hpt_some : ∀ {F : Type} [Field F] [DecidableEq F] {C₁ C₂ : WeierstrassCurve F} (h : C₁ = C₂) {x y : F} (hx : C₁.toAffine.Nonsingular x y), ptEquiv h (.some x y hx) = .some x y (h ▸ hx) := by rintro F _ _ C₁ C₂ rfl x y hx; rfl
    have hpt_cancel : ∀ {F : Type} [Field F] [DecidableEq F] {C₁ C₂ : WeierstrassCurve F} (h : C₁ = C₂) z, ptEquiv h (ptEquiv h.symm z) = z := by rintro F _ _ C₁ C₂ rfl z; rfl
    have hpt_comm (Q : ((E.baseChange V).baseChange (FractionRing W)).toAffine.Point) :
        ptEquiv hEΩ_eq (WeierstrassCurve.Affine.Point.map (IsScalarTower.toAlgHom W (FractionRing W) (AlgebraicClosure (FractionRing W))) Q) =
          WeierstrassCurve.Affine.Point.map (Algebra.ofId (FractionRing W) (AlgebraicClosure (FractionRing W))) (ptEquiv hEW_eq Q) := by
      cases Q with
      | zero =>
        change ptEquiv hEΩ_eq (WeierstrassCurve.Affine.Point.map _ 0) = WeierstrassCurve.Affine.Point.map _ (ptEquiv hEW_eq 0)
        rw [WeierstrassCurve.Affine.Point.map_zero, map_zero, map_zero, WeierstrassCurve.Affine.Point.map_zero]
      | some x y hx =>
        rw [WeierstrassCurve.Affine.Point.map_some, hpt_some hEW_eq, WeierstrassCurve.Affine.Point.map_some]; erw [hpt_some hEΩ_eq]; rfl
    obtain ⟨Q', hQ'⟩ := htorW hE_W hE_Ω ⟨ptEquiv hEΩ_eq.symm P.1,
      (Submodule.mem_torsionBy_iff _ _).mpr (by rw [← map_zsmul, (Submodule.mem_torsionBy_iff _ _).mp P.2, map_zero])⟩
    exact ⟨⟨ptEquiv hEW_eq Q'.1,
      (Submodule.mem_torsionBy_iff _ _).mpr (by rw [← map_zsmul, (Submodule.mem_torsionBy_iff _ _).mp Q'.2, map_zero])⟩,
      by rw [← hpt_comm Q'.1, hQ']; exact hpt_cancel hEΩ_eq P.1⟩
  have hmaxD : Ideal.map (algebraMap V₁ D) (maximalIdeal V₁) = maximalIdeal D := by
    rw [hmaxV₁, Ideal.map_span, Set.image_singleton, Irreducible.maximalIdeal_eq hx_irr_D]
  have _ : Algebra.EssFiniteType V₁ D :=
    let _ : Algebra.FiniteType V₁ B₁ := inferInstance; let _ : Algebra.EssFiniteType V₁ B₁ := inferInstance
    let _ : Algebra.EssFiniteType B₁ D := Algebra.EssFiniteType.of_isLocalization D q₁.primeCompl; Algebra.EssFiniteType.comp V₁ B₁ D
  have _ : Algebra.IsSeparable (ResidueField V₁) (ResidueField D) := isSeparable_residueField_of_finite V₁ B₁ D q₁
  let e : D ≃ₐ[T_L] Localization.AtPrime q := IsLocalization.algEquiv q.primeCompl D (Localization.AtPrime q)
  have heq : (e.toRingEquiv.toRingHom.comp (algebraMap V₁ D)) = Localization.localRingHom 𝔭 q (algebraMap A' T_L) rfl :=
    IsLocalization.ringHom_ext 𝔭.primeCompl <| RingHom.ext fun a ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, IsScalarTower.algebraMap_apply V₁ B₁ D, ← IsScalarTower.algebraMap_apply A' V₁ B₁,
        IsScalarTower.algebraMap_apply A' T_L B₁, ← IsScalarTower.algebraMap_apply T_L B₁ D]
      change e (algebraMap T_L D (algebraMap A' T_L a)) = _; rw [e.commutes, RingHom.comp_apply, Localization.localRingHom_to_map]
  exact (Localization.formallyUnramified_localRingHom_iff 𝔭 q rfl).mp <| heq ▸ RingHom.FormallyUnramified.comp
    (RingHom.formallyUnramified_algebraMap.mpr (Algebra.FormallyUnramified.of_map_maximalIdeal (R := V₁) (S := D) hmaxD))
    (RingHom.FormallyUnramified.of_surjective (f := e.toRingEquiv.toRingHom) e.surjective)

/-- Every connected component of the integral closure of `A' = standardTameCover A f M'` in
`Frac(A') ⊗ Sf'` is étale over `A'`. -/
theorem component_etale_of_moduli (A : Type) [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    [IsRegularLocalRing A] (hdim1 : 1 ≤ ringKrullDim A) (hdim2 : ringKrullDim A ≤ 2) {f : A} (hf_mem : f ∈ maximalIdeal A)
    (hf₀ : f ∈ nonZeroDivisors A) [IsRegularRing (A ⧸ Ideal.span {f})] (hchar_quot : CharZero (A ⧸ Ideal.span {f}))
    (M' : ℕ) (hM' : 5 ≤ M') (_hM'_unit : IsUnit (M' : A)) (E : WeierstrassCurve A) (hc4 : IsUnit E.c₄) (hc6 : IsUnit E.c₆)
    (u_Δ : Aˣ) {w : ℕ} (hw : 1 ≤ w) (hΔ : E.Δ = (u_Δ : A) * f ^ w) (Af Sf : Type) [CommRing Af] [Algebra A Af]
    [IsLocalization.Away f Af] [CommRing Sf] [Algebra Af Sf] [Algebra A Sf] [IsScalarTower A Af Sf]
    [Algebra.Etale Af Sf] [Module.Finite Af Sf]
    (hmod : ∀ (K : Type) [Field K] [Algebra A K] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra A Ω]
      [IsScalarTower A K Ω] (g : Sf →ₐ[A] Ω), (letI := Classical.decEq K; letI := Classical.decEq Ω;
        ∀ P : (E.baseChange Ω).toAffine.Point[(M' : ℤ)], ∃ Q : (E.baseChange K).toAffine.Point[(M' : ℤ)],
          WeierstrassCurve.Affine.Point.map (Algebra.ofId K Ω) Q.1 = P.1) → ∀ s : Sf, g s ∈ Set.range (algebraMap K Ω))
    (A'f L' : Type) [CommRing A'f] [Algebra A A'f] [Algebra Af A'f] [IsScalarTower A Af A'f]
    [Algebra (standardTameCover A f M') A'f] [IsScalarTower A (standardTameCover A f M') A'f]
    [IsLocalization.Away (algebraMap A (standardTameCover A f M') f) A'f]
    [Field L'] [Algebra (FractionRing A'f) L'] [Algebra A'f L'] [Algebra (standardTameCover A f M') L']
    [IsScalarTower (standardTameCover A f M') A'f L'] [IsScalarTower A'f (FractionRing A'f) L']
    [IsScalarTower (standardTameCover A f M') (FractionRing A'f) L']
    (χ : (FractionRing A'f ⊗[A'f] (A'f ⊗[Af] Sf)) →ₐ[FractionRing A'f] L') (hχ : Function.Surjective χ) :
    Algebra.Etale (standardTameCover A f M') ↥(integralClosure (standardTameCover A f M') L') := by
  classical
  let A' := standardTameCover A f M'; have hM'0 : M' ≠ 0 := by have := hM'; omega
  have _ : IsLocalRing A' := standardTameCover_isLocalRing hf_mem hM'0
  have _ : IsRegularLocalRing A' := standardTameCover_isRegularLocalRing hf_mem hf₀ hM'0
  have _ : IsDomain A' := IsRegularLocalRing.isDomain; have _ : IsIntegrallyClosed A' := IsRegularRing.isIntegrallyClosed A'
  let f_root : A' := AdjoinRoot.root (Polynomial.X ^ M' - Polynomial.C f)
  have hf_pow : f_root ^ M' = algebraMap A A' f := by
    change AdjoinRoot.root _ ^ M' = AdjoinRoot.of _ f
    have hr := AdjoinRoot.eval₂_root (Polynomial.X ^ M' - Polynomial.C f)
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at hr; exact hr
  have pb := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow_sub_C f hM'0)
  have _ : Module.Free A (AdjoinRoot (Polynomial.X ^ M' - Polynomial.C f)) := Module.Free.of_basis pb.basis
  have _ : Module.Finite A A' := pb.finite
  have _ : IsLocalHom (algebraMap A A') := ⟨fun a ha ↦ by
    by_contra hna
    have hmax : (maximalIdeal A').comap (algebraMap A A') = maximalIdeal A :=
      ((Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap A A')
        (Algebra.IsIntegral.isIntegral (R := A)) (maximalIdeal A')).eq_of_le (maximalIdeal.isMaximal A).ne_top
        fun x hx ↦ by_contra fun hx' ↦ (maximalIdeal.isMaximal A').ne_top <|
          Ideal.eq_top_of_isUnit_mem _ hx (RingHom.isUnit_map _ (notMem_maximalIdeal.mp hx')))
    exact (notMem_maximalIdeal.mpr ha) (by rw [← Ideal.mem_comap, hmax]; exact (mem_maximalIdeal _).mpr hna)⟩
  have hf_root_mem : f_root ∈ maximalIdeal A' := (maximalIdeal.isMaximal A').isPrime.mem_of_pow_mem M'
    (hf_pow ▸ (mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr fun hu ↦
      (mem_nonunits_iff.mp ((mem_maximalIdeal f).mp hf_mem)) (IsLocalHom.map_nonunit _ hu)))
  have hA_inj : Function.Injective (algebraMap A A') := FaithfulSMul.algebraMap_injective A (AdjoinRoot (Polynomial.X ^ M' - Polynomial.C f))
  have hf_root0 : f_root ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hf₀ (hA_inj (by rw [← hf_pow, h0, zero_pow hM'0, map_zero]))
  have h_eq : (A' ⧸ Ideal.span {f_root}) ≃ₐ[A] (A ⧸ Ideal.span {f}) := TauCeti.standardTameCoverQuotientSpanRootAlgEquiv f hM'0
  have hA'_dim : ringKrullDim A' = ringKrullDim A := by
    have _ : Nontrivial (A ⧸ Ideal.span {f}) := Ideal.Quotient.nontrivial_iff.mpr fun h ↦
      (maximalIdeal.isMaximal A).ne_top (top_le_iff.mp (h ▸ (Ideal.span_singleton_le_iff_mem _).mpr hf_mem))
    have _ : IsLocalRing (A ⧸ Ideal.span {f}) := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have _ : IsLocalRing (A' ⧸ Ideal.span {f_root}) := h_eq.toRingEquiv.symm.isLocalRing
    have h1 := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hf₀ hf_mem
    have h2 := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hf_root0) hf_root_mem
    rw [ringKrullDim_eq_of_ringEquiv h_eq.toRingEquiv, h1] at h2; exact h2.symm
  have _ : IsLocalization.Away (f_root ^ M') A'f := by
    simpa [hf_pow] using ‹IsLocalization.Away (algebraMap A A' f) A'f›
  have _ : IsDomain A'f := IsLocalization.isDomain_of_le_nonZeroDivisors A'f (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero M' hf_root0)))
  have _ : IsFractionRing A' (FractionRing A'f) := isFractionRing_of_isLocalization_away (pow_ne_zero M' hf_root0)
  have _ : CharZero A := ⟨fun m n h ↦ Nat.cast_injective (R := A ⧸ Ideal.span {f}) (by simpa only [map_natCast] using congrArg (Ideal.Quotient.mk (Ideal.span {f})) h)⟩
  have _ : CharZero A' := ⟨fun m n h ↦ Nat.cast_injective (R := A) (hA_inj (by simpa using h))⟩
  have _ : CharZero (FractionRing A'f) := ⟨fun m n h ↦ Nat.cast_injective (R := A') (IsFractionRing.injective A' (FractionRing A'f) (by simpa using h))⟩
  have _ : Module.Finite (FractionRing A'f) L' := Module.Finite.of_surjective χ.toLinearMap hχ
  have _ : IsIntegrallyClosed ↥(integralClosure A' L') := integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing A'f)
  have _ : Algebra.IsSeparable (FractionRing A'f) L' := inferInstance; have _ : Module.Finite A' ↥(integralClosure A' L') := IsIntegralClosure.finite A' (FractionRing A'f) L' _
  have _ : FaithfulSMul A' L' := (faithfulSMul_iff_algebraMap_injective A' L').mpr <| by
    rw [IsScalarTower.algebraMap_eq A' (FractionRing A'f) L']; exact (RingHom.injective (algebraMap (FractionRing A'f) L')).comp (IsFractionRing.injective A' (FractionRing A'f))
  refine TauCeti.Algebra.etale_of_isUnramifiedAt_height_eq_one_of_ringKrullDim_le_two (hA'_dim ▸ hdim1) (hA'_dim ▸ hdim2)
    (fun 𝔮 _ ↦ TauCeti.forall_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed _ 𝔮) fun q _ hq_ht ↦
    if hxq : f_root ∈ q.under A' then dvr_unramified_at_root A Af Sf A' A'f L' hf_mem hf₀ hchar_quot M' hM' E hc4 hc6 u_Δ hw hΔ hmod hA_inj hf_root0 hf_pow χ hχ hq_ht hxq h_eq
    else unramifiedAt_of_surjective_away (M' := M') hf_root0 χ hχ hxq

end Lib.HilbertModularForms.Geometry.Classical.X1