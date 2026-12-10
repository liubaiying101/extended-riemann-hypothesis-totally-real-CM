module

public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Depth.Flat
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.Localization.TensorProduct
import TauCeti.RingTheory.Normal.TranscendentalSeparable
import TauCeti.RingTheory.RegularLocalRing.Flat
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# Regular Base Change Normality Glue (`(R₁) + (S₂)`)

Ring-level normality transfer and localization base-change normality:
1. `isNormalScheme_pullback_localization`: base change along `O → Localization M`.
2. `genericFiber_normal_of_charZero_dvr`: generic-fiber normality over `Frac(S) / Frac(R)`.
3. `local_serre_transfer_of_flat_of_map_maximalIdeal_eq`: local `(R₁) + (S₂)` transfer along flat
   local homs with `𝔪_A C = 𝔪_C`.
4. `map_maximalIdeal_localization_tensorProduct` and
   `forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_dvr_baseChange`: full `(R₁) + (S₂)`
   normality of `S ⊗[R] B` when `R → S` is a char-0 DVR-to-DVR flat map with `𝔪_R S = 𝔪_S` and
   surjective residue map `R →+* S / 𝔪_S`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits
open TauCeti TauCeti.AlgebraicGeometry
open scoped nonZeroDivisors TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange

section LocalizationNormality

/-- Step 1 of `O_glob → O_unr`: base change of any normal scheme over `Spec O` along any
localization `O → Localization M` is normal. -/
theorem isNormalScheme_pullback_localization {O : Type} [CommRing O] (M : Submonoid O)
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of O)) [IsNormalScheme Y] :
    IsNormalScheme (pullback f (Spec.map (CommRingCat.ofHom (algebraMap O (Localization M))))) :=
  isNormalScheme_pullback_of_forall_tensorProduct (k := O) (K := Localization M)
    (fun B _ _ hB q _ ↦ by
      have hOB : ∀ (p : Ideal (O ⊗[O] B)) [p.IsPrime],
          IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) :=
        fun p _ ↦ RingEquiv.forall_isDomain_and_isIntegrallyClosed
          (Algebra.TensorProduct.lid O B).symm.toRingEquiv hB p
      exact TauCeti.forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_isLocalization
        M (Localization M) hOB q)
    f

end LocalizationNormality

section SerreTransfer

/-- Generic-fiber normality for char-0 base change `R → S` (`Frac(S) / Frac(R)` is
`IsTranscendentalSeparable`). -/
theorem genericFiber_normal_of_charZero_dvr {R S B : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing S] [IsDomain S] [Algebra R S] [Algebra (FractionRing R) (FractionRing S)]
    [CommRing B] [Algebra R B]
    (hB : ∀ (p : Ideal B) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal (FractionRing S ⊗[FractionRing R] (FractionRing R ⊗[R] B))) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  have : CharZero (FractionRing R) := IsFractionRing.charZero R
  have : Algebra.IsTranscendentalSeparable (FractionRing R) (FractionRing S) := inferInstance
  have hFB : ∀ (p : Ideal (FractionRing R ⊗[R] B)) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
    intro p _
    have hOB : ∀ (r : Ideal (R ⊗[R] B)) [r.IsPrime],
        IsDomain (Localization.AtPrime r) ∧ IsIntegrallyClosed (Localization.AtPrime r) :=
      fun r _ ↦ RingEquiv.forall_isDomain_and_isIntegrallyClosed
        (Algebra.TensorProduct.lid R B).symm.toRingEquiv hB r
    exact TauCeti.forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_isLocalization
      (R⁰) (FractionRing R) hOB p
  exact TauCeti.forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_isTranscendentalSeparable
    hFB q

/-- Local `(R₁) + (S₂)` transfer along any flat local hom `A →+* C` of Noetherian local rings
with `𝔪_A C = 𝔪_C`. -/
theorem local_serre_transfer_of_flat_of_map_maximalIdeal_eq
    {A C : Type} [CommRing A] [CommRing C] [Algebra A C]
    [IsLocalRing A] [IsLocalRing C] [IsNoetherianRing A] [IsNoetherianRing C]
    [Module.Flat A C]
    (hmax : (maximalIdeal A).map (algebraMap A C) = maximalIdeal C) :
    ringKrullDim C = ringKrullDim A ∧
      (_root_.IsRegularLocalRing A → _root_.IsRegularLocalRing C) ∧
      depth (ModuleCat.of C C) = depth (ModuleCat.of A A) := by
  have : IsLocalHom (algebraMap A C) := ((local_hom_tfae (algebraMap A C)).out 1 3).mpr hmax.le
  refine ⟨ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq hmax,
    fun _ ↦ IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq hmax, ?_⟩
  have hdep := IsLocalRing.depth_eq_add_of_flat (R := A) (S := C)
  have hfib_zero : depth (ModuleCat.of C (C ⧸ (maximalIdeal A).map (algebraMap A C))) = 0 := by
    rw [depth_eq_zero_iff_nontrivial_linearMap]
    let f : C ⧸ maximalIdeal C →ₗ[C] C ⧸ (maximalIdeal A).map (algebraMap A C) :=
      (Submodule.quotEquivOfEq (maximalIdeal C : Submodule C C)
        ((maximalIdeal A).map (algebraMap A C) : Submodule C C)
        (congrArg (fun I : Ideal C ↦ (I : Submodule C C)) hmax.symm)).toLinearMap
    have : Nontrivial (C ⧸ (maximalIdeal A).map (algebraMap A C)) :=
      Ideal.Quotient.nontrivial_iff.mpr (hmax ▸ (maximalIdeal.isMaximal C).ne_top)
    refine nontrivial_of_ne f 0 fun h0 ↦ ?_
    have h1 := LinearMap.congr_fun h0 1
    exact one_ne_zero (α := C ⧸ (maximalIdeal A).map (algebraMap A C)) (by simp [f] at h1)
  rw [hdep, hfib_zero, add_zero]

private lemma dvr_prime_eq_bot_or_maximalIdeal {S : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] (P : Ideal S) [hP : P.IsPrime] :
    P = ⊥ ∨ P = maximalIdeal S := by
  by_cases h0 : P = ⊥
  · exact Or.inl h0
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible S
    obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨k, hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx0 hϖ
    obtain ⟨u, hu⟩ := hk.symm
    have hpow : ϖ ^ k ∈ P := by
      have hmem : (ϖ ^ k * (u : S)) ∈ P := hu.symm ▸ hxP
      exact (hP.mem_or_mem hmem).resolve_right fun huP ↦
        hP.ne_top (Ideal.eq_top_of_isUnit_mem P huP u.isUnit)
    have hmax_le : maximalIdeal S ≤ P := by
      rw [hϖ.maximalIdeal_eq, Ideal.span_le, Set.singleton_subset_iff]
      exact hP.mem_of_pow_mem k hpow
    exact Or.inr ((maximalIdeal.isMaximal S).eq_of_le hP.ne_top hmax_le).symm

/-- For a closed-fiber prime `q` of `S ⊗[R] B` (`q.under S = 𝔪_S`), when `𝔪_R S = 𝔪_S` and
`R → S / 𝔪_S` is surjective, the local map `B_{q ∩ B} → (S ⊗[R] B)_q` expands the maximal ideal
exactly: `𝔪_A C = 𝔪_C`. -/
theorem map_maximalIdeal_localization_tensorProduct
    {R S B : Type} [CommRing R] [CommRing S] [CommRing B]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [Algebra R B]
    (hmaxRS : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (hsurj : Function.Surjective ((residue S).comp (algebraMap R S)))
    (q : Ideal (S ⊗[R] B)) [q.IsPrime] (hqS : q.under S = maximalIdeal S) :
    let incR : B →+* S ⊗[R] B := Algebra.TensorProduct.includeRight.toRingHom
    let p : Ideal B := q.comap incR
    haveI : p.IsPrime := inferInstance
    let _ : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
      (Localization.localRingHom p q incR rfl).toAlgebra
    (maximalIdeal (Localization.AtPrime p)).map
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) =
      maximalIdeal (Localization.AtPrime q) := by
  let incR : B →+* S ⊗[R] B := Algebra.TensorProduct.includeRight.toRingHom
  let p : Ideal B := q.comap incR
  have hp : p.IsPrime := inferInstance
  let _ : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    (Localization.localRingHom p q incR rfl).toAlgebra
  let incL : S →+* S ⊗[R] B := Algebra.TensorProduct.includeLeftRingHom
  have hloc : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) :=
    Localization.isLocalHom_localRingHom p q incR rfl
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu ↦ (mem_maximalIdeal x).mp hx (isUnit_of_map_unit _ x hu)
  · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro x hx
    have hsplit : ∀ y : S ⊗[R] B, ∃ b : B, y - incR b ∈ (maximalIdeal S).map incL := by
      intro y
      induction y using TensorProduct.inductionOn with
      | tmul s b =>
        obtain ⟨r, hr⟩ := hsurj (residue S s)
        have hsub : s - algebraMap R S r ∈ maximalIdeal S := by
          rw [← residue_eq_zero_iff, map_sub]
          exact sub_eq_zero.mpr hr.symm
        refine ⟨r • b, ?_⟩
        have htmul : s ⊗ₜ[R] b - incR (r • b) = incL (s - algebraMap R S r) * incR b := by
          change s ⊗ₜ[R] b - (1 : S) ⊗ₜ[R] (r • b) =
            ((s - algebraMap R S r) ⊗ₜ[R] (1 : B)) * ((1 : S) ⊗ₜ[R] b)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.sub_tmul,
            TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
        rw [htmul]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem incL hsub)
      | add y₁ y₂ ih₁ ih₂ =>
        obtain ⟨b₁, hb₁⟩ := ih₁; obtain ⟨b₂, hb₂⟩ := ih₂
        refine ⟨b₁ + b₂, ?_⟩
        rw [map_add, show (y₁ + y₂) - (incR b₁ + incR b₂) = (y₁ - incR b₁) + (y₂ - incR b₂) by ring]
        exact Ideal.add_mem _ hb₁ hb₂
    obtain ⟨b, hb⟩ := hsplit x
    have hmaxS_le_q : (maximalIdeal S).map incL ≤ q := by
      rw [Ideal.map_le_iff_le_comap]; exact le_of_eq hqS.symm
    have hb_mem_p : b ∈ p := show incR b ∈ q from by simpa using q.sub_mem hx (hmaxS_le_q hb)
    have toAC (b₀ : B) (hb₀ : b₀ ∈ p) :
        algebraMap (S ⊗[R] B) (Localization.AtPrime q) (incR b₀) ∈
          (maximalIdeal (Localization.AtPrime p)).map
            (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) := by
      have hbA : algebraMap B (Localization.AtPrime p) b₀ ∈ maximalIdeal (Localization.AtPrime p) :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p b₀).mpr hb₀
      rw [← Localization.localRingHom_to_map p q incR rfl b₀]
      exact Ideal.mem_map_of_mem _ hbA
    have hmax_map_incR : (maximalIdeal S).map incL ≤
        Ideal.comap (algebraMap (S ⊗[R] B) (Localization.AtPrime q))
          ((maximalIdeal (Localization.AtPrime p)).map
            (algebraMap (Localization.AtPrime p) (Localization.AtPrime q))) := by
      rw [← hmaxRS, Ideal.map_map, Ideal.map_le_iff_le_comap]
      intro r hr
      have hcomp : incL (algebraMap R S r) = incR (algebraMap R B r) := by
        change algebraMap R S r ⊗ₜ[R] (1 : B) = (1 : S) ⊗ₜ[R] algebraMap R B r
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      have hrp : algebraMap R B r ∈ p := by
        change incR (algebraMap R B r) ∈ q
        rw [← hcomp]
        exact hmaxS_le_q (Ideal.mem_map_of_mem incL (hmaxRS ▸ Ideal.mem_map_of_mem _ hr))
      rw [Ideal.mem_comap, RingHom.comp_apply, hcomp]
      exact toAC (algebraMap R B r) hrp
    have hadd := Ideal.add_mem _ (hmax_map_incR hb) (toAC b hb_mem_p)
    rwa [sub_add_cancel] at hadd

end SerreTransfer

section DVRBaseChangeNormality

/-- Ring-level DVR-to-DVR base change of normality (`(R₁) + (S₂)` glue): if `R` is a char-0
DVR, `S` is a flat DVR over `R` with `Frac(R) ↪ Frac(S)`, `𝔪_R S = 𝔪_S`, and `R →+* S / 𝔪_S`
surjective, and `B` is a finite-type normal `R`-algebra, then `S ⊗[R] B` is normal. -/
theorem forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_dvr_baseChange
    {R S B : Type} [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S]
    [Module.Flat R S] [Algebra (FractionRing R) (FractionRing S)]
    [IsScalarTower R (FractionRing R) (FractionRing S)]
    (hmaxRS : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (hsurj : Function.Surjective ((residue S).comp (algebraMap R S)))
    [CommRing B] [Algebra R B] [Algebra.FiniteType R B]
    (hB : ∀ (p : Ideal B) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)) :
    ∀ (q : Ideal (S ⊗[R] B)) [q.IsPrime],
      IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  have : IsNoetherianRing R := inferInstance
  have : IsNoetherianRing S := inferInstance
  have hnoethB : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  have hnoethSB : IsNoetherianRing (S ⊗[R] B) := Algebra.FiniteType.isNoetherianRing S (S ⊗[R] B)
  have hBR1 : Ring.SatisfiesSerreR 1 B :=
    TauCeti.satisfiesSerreR_one_of_forall_isIntegrallyClosed hB
  have hBS2 : Module.SatisfiesSerreS 2 B B :=
    TauCeti.satisfiesSerreS_two_of_forall_isIntegrallyClosed hB
  rw [TauCeti.forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two]
  have hCase : ∀ (q : Ideal (S ⊗[R] B)) [q.IsPrime],
      (q.height ≤ 1 → _root_.IsRegularLocalRing (Localization.AtPrime q)) ∧
      (min (2 : WithBot ℕ∞) (ringKrullDim (Localization.AtPrime q)) ≤
        (depth (ModuleCat.of (Localization.AtPrime q) (Localization.AtPrime q)) : WithBot ℕ∞)) := by
    intro q _
    have hS_prime : (q.under S).IsPrime := inferInstance
    rcases dvr_prime_eq_bot_or_maximalIdeal (q.under S) with hbot | hmax
    · let KS := FractionRing S; let KR := FractionRing R
      let M := Algebra.algebraMapSubmonoid (S ⊗[R] B) (S⁰)
      have hdisj : Disjoint (M : Set (S ⊗[R] B)) q := by
        rw [Set.disjoint_iff]
        rintro _ ⟨⟨s, hs, rfl⟩, hsq⟩
        have hs' : s ∈ q.under S := hsq
        rw [hbot, Ideal.mem_bot] at hs'
        exact mem_nonZeroDivisors_iff_ne_zero.mp hs hs'
      let _ : Algebra (S ⊗[R] B) (KS ⊗[R] B) :=
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R S KS) (AlgHom.id R B)).toRingHom.toAlgebra
      have : IsLocalization M (KS ⊗[R] B) :=
        TauCeti.IsLocalization.tensorProduct_tensorProduct_of_algebraMap_eq R B (S⁰) KS rfl
      let q' := (IsLocalization.orderIsoOfPrime M (KS ⊗[R] B)).symm ⟨q, ‹_›, hdisj⟩
      have : q'.1.IsPrime := q'.2
      have hq'com : q'.1.comap (algebraMap (S ⊗[R] B) (KS ⊗[R] B)) = q :=
        congrArg Subtype.val ((IsLocalization.orderIsoOfPrime M (KS ⊗[R] B)).apply_symm_apply ⟨q, ‹_›, hdisj⟩)
      have hLoc_com : IsLocalization.AtPrime (Localization.AtPrime q'.1)
          (q'.1.comap (algebraMap (S ⊗[R] B) (KS ⊗[R] B))) :=
        IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
          (Localization.AtPrime q'.1) q'.1
      have : IsLocalization q.primeCompl (Localization.AtPrime q'.1) :=
        (Submonoid.ext fun x ↦ by simp [Ideal.primeCompl, hq'com] :
          (q'.1.comap (algebraMap (S ⊗[R] B) (KS ⊗[R] B))).primeCompl = q.primeCompl) ▸ hLoc_com
      let eLoc : Localization.AtPrime q'.1 ≃+* Localization.AtPrime q :=
        (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q'.1)
          (Localization.AtPrime q)).toRingEquiv
      let eTens : KS ⊗[R] B ≃+* KS ⊗[KR] (KR ⊗[R] B) :=
        (Algebra.TensorProduct.cancelBaseChange R KR KS KS B).symm.toRingEquiv
      have hKS_norm : ∀ (r : Ideal (KS ⊗[R] B)) [r.IsPrime],
          IsDomain (Localization.AtPrime r) ∧ IsIntegrallyClosed (Localization.AtPrime r) :=
        fun r _ ↦ RingEquiv.forall_isDomain_and_isIntegrallyClosed eTens.symm
          (fun t _ ↦ genericFiber_normal_of_charZero_dvr hB t) r
      have hq'_norm := hKS_norm q'.1
      let _ := hq'_norm.1; let _ := hq'_norm.2
      have hq_norm : IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) :=
        ⟨eLoc.symm.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv eLoc⟩
      let _ := hq_norm.1; let _ := hq_norm.2
      have : IsNoetherianRing (Localization.AtPrime q) :=
        IsLocalization.isNoetherianRing q.primeCompl (Localization.AtPrime q) hnoethSB
      refine ⟨fun hht ↦ ?_, ?_⟩
      · have hdim : ringKrullDim (Localization.AtPrime q) ≤ 1 := by
          rw [IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q)]
          exact_mod_cast hht
        suffices IsPrincipalIdealRing (Localization.AtPrime q) from inferInstance
        rcases hdim.lt_or_eq with hlt | heq
        · have : Ring.KrullDimLE 0 (Localization.AtPrime q) :=
            Ring.krullDimLE_iff.mpr (ENat.WithBot.lt_add_one_iff.mp (by simpa using hlt))
          exact (Ring.KrullDimLE.isField_of_isReduced (R := Localization.AtPrime q)).isPrincipalIdealRing
        · have := IsDiscreteValuationRing.of_ringKrullDim_eq_one heq; infer_instance
      · by_cases h2 : 2 ≤ ringKrullDim (Localization.AtPrime q)
        · refine (min_le_left _ _).trans ?_
          exact WithBot.coe_le_coe.mpr (IsLocalRing.two_le_depth_of_isIntegrallyClosed h2)
        · have : Ring.KrullDimLE 1 (Localization.AtPrime q) := Ring.krullDimLE_iff.mpr
            (ENat.WithBot.lt_add_one_iff.mp (by simpa [one_add_one_eq_two] using not_le.mp h2))
          refine (min_le_right _ _).trans ?_
          rw [← Module.supportDim_self_eq_ringKrullDim]
          exact Module.isCohenMacaulay_self_of_isDomain_of_krullDimLE_one.depth_eq.ge
    · let incR : B →+* S ⊗[R] B := Algebra.TensorProduct.includeRight.toRingHom
      let p : Ideal B := q.comap incR
      have : p.IsPrime := inferInstance
      let A := Localization.AtPrime p; let C := Localization.AtPrime q
      let _ : Algebra B (S ⊗[R] B) := incR.toAlgebra
      have : Module.Flat B (S ⊗[R] B) := by
        let e : (S ⊗[R] B) ≃ₗ[B] (B ⊗[R] S) :=
          { (Algebra.TensorProduct.comm R S B).toAddEquiv with
            map_smul' := fun b x ↦ by
              change (Algebra.TensorProduct.comm R S B) (incR b * x) =
                b • (Algebra.TensorProduct.comm R S B) x
              rw [map_mul]
              change ((b ⊗ₜ[R] (1 : S)) * (Algebra.TensorProduct.comm R S B) x) = _
              rw [Algebra.smul_def]
              rfl }
        have hflatB : Module.Flat B (B ⊗[R] S) := inferInstance
        exact Module.Flat.of_linearEquiv e
      let _ : Algebra A C := (Localization.localRingHom p q incR rfl).toAlgebra
      have : IsScalarTower B A C := .of_algebraMap_eq fun b ↦
        (Localization.localRingHom_to_map p q incR rfl b).symm
      have : Module.Flat A C := inferInstance
      have : IsNoetherianRing A := IsLocalization.isNoetherianRing p.primeCompl A hnoethB
      have : IsNoetherianRing C := IsLocalization.isNoetherianRing q.primeCompl C hnoethSB
      have hmaxAC : (maximalIdeal A).map (algebraMap A C) = maximalIdeal C :=
        map_maximalIdeal_localization_tensorProduct hmaxRS hsurj q hmax
      obtain ⟨hdim_eq, hreg, hdep_eq⟩ := local_serre_transfer_of_flat_of_map_maximalIdeal_eq hmaxAC
      refine ⟨fun hht ↦ ?_, ?_⟩
      · have hdimC : ringKrullDim C ≤ 1 := by
          rw [IsLocalization.AtPrime.ringKrullDim_eq_height q C]
          exact_mod_cast hht
        have hdimA : ringKrullDim A ≤ 1 := hdim_eq ▸ hdimC
        rw [IsLocalization.AtPrime.ringKrullDim_eq_height p A] at hdimA
        exact hreg ((Ring.satisfiesSerreR_iff.mp hBR1) p (by exact_mod_cast hdimA))
      · rw [hdim_eq, hdep_eq]
        exact Module.satisfiesSerreS_self_iff.mp hBS2 p
  refine ⟨Ring.satisfiesSerreR_iff.mpr fun q _ hht ↦ (hCase q).1 hht,
    Module.satisfiesSerreS_self_iff.mpr fun q _ ↦ (hCase q).2⟩

end DVRBaseChangeNormality

end Lib.HilbertModularForms.Geometry.Engine.BaseChange
