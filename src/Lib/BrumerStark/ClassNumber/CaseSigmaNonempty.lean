module

public import Lib.BrumerStark.ClassNumber.Lemma55
public import Lib.BrumerStark.ClassNumber.Lemma56Main
public import Lib.BrumerStark.Core.EulerFactorDepletion
public import Lib.BrumerStark.Selmer.Basic
public import Lib.BrumerStark.Selmer.Finite
import Lib.BrumerStark.ClassNumber.CaseSigmaEmpty
import Lib.BrumerStark.ClassNumber.PadicDVR
import Lib.BrumerStark.ClassNumber.StickelbergerIntegral
import Lib.BrumerStark.Core.FittingBridge
import Lib.BrumerStark.Core.IndexProduct
import Lib.BrumerStark.Ribet.RingBridge
import Lib.BrumerStark.Selmer.DepletionShift
import Lib.BrumerStark.Selmer.Presentation
import Lib.ClassField.Places.ProfiniteGalois
import Lib.ClassField.Places.ValuationSubrings
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Card
import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Local
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Basic
import TauCeti.RingTheory.RamificationInertia.Unramified

/-!
# Dasgupta–Kakde Lemma 5.7 and Theorem 5.1 (Full Faithful-`χ` Equality)

Completes Section 5 of Dasgupta–Kakde (2023):

* `fittingIdeal_chiComponentModNorm_eq` (DK Lemma 5.7): when `Σ_ℓ ≠ ∅` and `I ≠ ⊥` is an
  `ℓ`-subgroup contained in every inertia group above `Σ_ℓ`,
  `Fitt_{R_I}(R_I ⊗ Sel_{Sram}^T(H)) = (Θ_{Sram,T}^#)`.
* `chiComponent_fittingIdeal_eq` (Full DK Theorem 5.1): assuming `FittingInclusionProp`, for
  every `DKSData ℓ F H`, finite `ℤ_[ℓ]`-DVR `O` with enough `exponent G`-th roots of unity,
  prime-to-`ℓ` subgroup `G' ≤ Gal(H/F)`, and faithful odd character `χ : G' →* Oˣ`,
  `Fitt_R(R ⊗ Sel_{Sram}^T(H)) = (Θ_{Sram,T}^#)`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct nonZeroDivisors
  IsMulCommutative

namespace Lib.BrumerStark.ClassNumber

section Helpers

open scoped Pointwise

private theorem isUnit_natCast_of_coprime {ℓ : ℕ} [Fact ℓ.Prime] (O : Type*) [CommRing O] [Algebra ℤ_[ℓ] O]
    {n : ℕ} (hcop : Nat.Coprime n ℓ) : IsUnit (n : O) := by
  have hu : IsUnit (n : ℤ_[ℓ]) := by
    by_contra hnu; obtain ⟨a, ha⟩ := (PadicInt.norm_lt_one_iff_dvd (n : ℤ_[ℓ])).mp (PadicInt.not_isUnit_iff.mp hnu)
    have hv := congrArg PadicInt.toZMod ha
    rw [map_natCast, map_mul, show (PadicInt.toZMod (ℓ : ℤ_[ℓ]) : ZMod ℓ) = 0 by rw [map_natCast, ZMod.natCast_self], zero_mul] at hv
    exact (Fact.out : ℓ.Prime).not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff n ℓ).mp hv) dvd_rfl)
  simpa only [map_natCast] using hu.map (algebraMap ℤ_[ℓ] O)

private theorem finite_of_moduleFinite_annihilated {ℓ : ℕ} [Fact ℓ.Prime] (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] (M : Type*) [AddCommGroup M] [Module O M]
    [Module.Finite O M] {N : ℕ} (hN : N ≠ 0) (hann : ∀ m : M, (N : O) • m = 0) : Finite M := by
  have _ := finite_quotient_span_natCast_of_isDVR_padicInt ℓ O hN; obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' O M
  refine Finite.of_surjective (fun q : Fin k → O ⧸ Ideal.span {(N : O)} ↦ f (fun i ↦ Quotient.out (q i))) fun m ↦ ?_
  obtain ⟨v, rfl⟩ := hf m; refine ⟨fun i ↦ Ideal.Quotient.mk _ (v i), ?_⟩
  choose a ha using fun i ↦ Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp (Quotient.out_eq (Ideal.Quotient.mk (Ideal.span {(N : O)}) (v i))))
  rw [← sub_eq_zero, ← map_sub, show (fun i ↦ Quotient.out (Ideal.Quotient.mk (Ideal.span {(N : O)}) (v i))) - v =
    ∑ i : Fin k, (a i * (N : O)) • Pi.single i (1 : O) by ext j; simp [Finset.sum_apply, Pi.single_apply, ← ha], map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, mul_comm, ← smul_smul, hann]

private theorem mem_nonZeroDivisors_charGroupRing_of_finite_module {O G : Type} [CommRing O] [IsDomain O]
    [CharZero O] [CommGroup G] [Finite G] (Ψ : Set (G →* Oˣ)) (M : Type*) [AddCommGroup M] [Module Ψ.charGroupRing M]
    [Module.Finite Ψ.charGroupRing M] [Finite M] {f : Ψ.charGroupRing}
    (hfitt : TauCeti.fittingIdeal Ψ.charGroupRing M 0 = Ideal.span {f}) : f ∈ nonZeroDivisors Ψ.charGroupRing := by
  rw [Set.charGroupRing.mem_nonZeroDivisors_iff Ψ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]; intro ψ
  let _ : Algebra Ψ.charGroupRing O := (Set.charGroupRing.evalAlgHom ψ.2).toRingHom.toAlgebra
  have _ : Finite (O ⊗[Ψ.charGroupRing] M) := Finite.of_surjective (fun m : M ↦ (1 : O) ⊗ₜ[Ψ.charGroupRing] m) fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul o m => obtain ⟨r, rfl⟩ := Set.charGroupRing.evalAlgHom_surjective ψ.2 o; exact ⟨r • m, by
        change (1 : O) ⊗ₜ[Ψ.charGroupRing] (r • m) = (algebraMap Ψ.charGroupRing O r) ⊗ₜ m; rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]⟩
    | add _ _ hx hy => obtain ⟨mx, rfl⟩ := hx; obtain ⟨my, rfl⟩ := hy; exact ⟨mx + my, by simp [TensorProduct.tmul_add]⟩
  have htors : Module.IsTorsion O (O ⊗[Ψ.charGroupRing] M) := fun x ↦ by
    have hnot : ¬ Function.Injective (fun n : ℕ ↦ (n : O) • x) := not_injective_infinite_finite _
    rw [Function.Injective] at hnot; push Not at hnot; obtain ⟨n₁, n₂, heq, hne⟩ := hnot
    refine ⟨⟨((n₁ : ℤ) - (n₂ : ℤ) : O), mem_nonZeroDivisors_of_ne_zero (by rw [← Int.cast_sub, Int.cast_ne_zero]; omega)⟩, ?_⟩
    change ((n₁ : ℤ) - (n₂ : ℤ) : O) • x = 0; rw [sub_smul, Int.cast_natCast, Int.cast_natCast, heq, sub_self]
  have hne := TauCeti.fittingIdeal_zero_ne_bot_iff_isTorsion.mpr htors
  rw [TauCeti.fittingIdeal_baseChange, hfitt, Ideal.map_span, Set.image_singleton] at hne
  intro h0; apply hne; change Ideal.span {Set.charGroupRing.evalAlgHom ψ.2 f} = ⊥; rw [Set.charGroupRing.evalAlgHom_apply, h0, Ideal.span_singleton_eq_bot]

private theorem isUnit_of_natCard_quotient_mul_eq {O : Type} [CommRing O] [IsDomain O] {a b : O} (ha : a ≠ 0)
    (hpos : 0 < Nat.card (O ⧸ Ideal.span {b})) (heq : Nat.card (O ⧸ Ideal.span {a * b}) = Nat.card (O ⧸ Ideal.span {b})) : IsUnit a := by
  rw [Ideal.natCard_quotient_span_singleton_mul (mem_nonZeroDivisors_of_ne_zero ha) b] at heq
  have _ : Subsingleton (O ⧸ Ideal.span {a}) := (Nat.card_eq_one_iff_unique.mp (Nat.mul_right_cancel hpos (by simpa using heq))).1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim (Ideal.Quotient.mk (Ideal.span {a}) 1) 0))
  exact isUnit_iff_exists_inv.mpr ⟨c, hc.symm⟩

private theorem fittingIdeal_baseChange_cancel {A R S M : Type*} [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra R S]
    [Algebra A S] [IsScalarTower A R S] [AddCommGroup M] [Module A M] [Module.Finite R (R ⊗[A] M)] [Module.Finite S (S ⊗[A] M)] :
    TauCeti.fittingIdeal S (S ⊗[A] M) 0 = (TauCeti.fittingIdeal R (R ⊗[A] M) 0).map (algebraMap R S) := by
  rw [← TauCeti.fittingIdeal_congr (TensorProduct.AlgebraTensorModule.cancelBaseChange A R S S M) 0, TauCeti.fittingIdeal_baseChange]

private theorem fittingIdeal_of_ringEquiv {A B M : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    [AddCommGroup M] [Module A M] [Module B M] [Module.Finite A M] [Module.Finite B M] (hsm : ∀ (r : A) (m : M), r • m = e r • m) :
    TauCeti.fittingIdeal A M 0 = Ideal.map e.symm.toRingHom (TauCeti.fittingIdeal B M 0) := by
  let _ : Algebra B A := e.symm.toRingHom.toAlgebra
  let f : (A ⊗[B] M) →ₗ[B] M := TensorProduct.lift (LinearMap.mk₂ B (fun r m ↦ r • m) (fun _ _ _ ↦ add_smul _ _ _)
    (fun c r m ↦ by change (e.symm c * r) • m = c • (r • m); rw [hsm, map_mul, e.apply_symm_apply, mul_smul, ← hsm])
    (fun _ _ _ ↦ smul_add _ _ _) (fun c r m ↦ by rw [hsm, hsm, ← mul_smul, mul_comm (e r), mul_smul]))
  let e_self : (A ⊗[B] M) ≃ₗ[A] M := {
    toFun := f, invFun := fun m ↦ TensorProduct.tmul B (1 : A) m, map_add' := f.map_add, right_inv := fun m ↦ by simp only [f, TensorProduct.lift.tmul, LinearMap.mk₂_apply, one_smul],
    left_inv := fun z ↦ by induction z using TensorProduct.inductionOn with
      | add _ _ hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
      | tmul r m => change TensorProduct.tmul B (1 : A) (f (TensorProduct.tmul B r m)) = _; simp only [f, TensorProduct.lift.tmul, LinearMap.mk₂_apply]; rw [hsm r m, ← TensorProduct.smul_tmul]; change TensorProduct.tmul B (e.symm (e r) * 1) m = _; rw [e.symm_apply_apply, mul_one]
    map_smul' := fun r z ↦ by induction z using TensorProduct.inductionOn with
      | add _ _ hx hy => simp only [smul_add, map_add, hx, hy]
      | tmul s m => change f (TensorProduct.tmul B (r * s) m) = r • f (TensorProduct.tmul B s m); simp only [f, TensorProduct.lift.tmul, LinearMap.mk₂_apply, mul_smul] }
  rw [← TauCeti.fittingIdeal_congr e_self 0, TauCeti.fittingIdeal_baseChange]; rfl

private theorem charEval_subgroupCharSum_eq_zero {O G : Type} [CommRing O] [IsDomain O] [CommGroup G] [Finite G]
    {I : Subgroup G} (hI : I ≠ ⊥) {ψ : G →* Oˣ} (hψ : Function.Injective ψ) :
    letI : Fintype I := Fintype.ofFinite I
    ψ.charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) (TauCeti.subgroupCharSum (1 : G →* ℤ) I)) = 0 := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  have hmap : MonoidAlgebra.mapRingHom G (algebraMap ℤ O) (TauCeti.subgroupCharSum (1 : G →* ℤ) I) = TauCeti.subgroupCharSum (1 : G →* O) I := by
    ext g; simp only [MonoidAlgebra.coeff_mapRingHom, TauCeti.subgroupCharSum_coeff]; split_ifs <;> simp
  obtain ⟨⟨σ₀, hσ₀⟩, hσ₀_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hI
  have hsum : ψ.charEval (TauCeti.subgroupCharSum (1 : G →* O) I) = ∑ σ : I, (ψ σ.1 : O) := by
    rw [TauCeti.subgroupCharSum_def]; simp [map_sum, MonoidHom.charEval, TauCeti.DiagonalizableGroup.point_single]
  have hmul : (ψ σ₀ : O) * ∑ σ : I, (ψ σ.1 : O) = ∑ σ : I, (ψ σ.1 : O) := by
    rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.mulLeft ⟨σ₀, hσ₀⟩) _ _ fun σ ↦ ?_; simp [map_mul]
  rw [hmap, hsum]; exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hmul, sub_self] : ((ψ σ₀ : O) - 1) * ∑ σ : I, (ψ σ.1 : O) = 0)).resolve_left <|
    sub_ne_zero.mpr fun h ↦ hσ₀_ne <| Subtype.ext <| hψ (Units.ext (by simpa using h))

private theorem exists_ell_subgroup_le_inertia_of_cyclic {ℓ : ℕ} [Fact ℓ.Prime] (F K : Type) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] [IsAbelianGalois F K] (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (hSram : IsRamifiedPrimeSet F K Sram) (G' : Subgroup (K ≃ₐ[F] K)) (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hcyc : IsCyclic (K ≃ₐ[F] K)) (hSig_ne : (sigmaEll F K Sram G').Nonempty) :
    ∃ I : Subgroup (K ≃ₐ[F] K), I ≠ ⊥ ∧ IsPGroup ℓ I ∧ ∀ v ∈ sigmaEll F K Sram G', ∀ w : HeightOneSpectrum (𝓞 K),
      w.asIdeal.LiesOver v.asIdeal → I ≤ w.asIdeal.inertia (K ≃ₐ[F] K) := by
  classical
  have _ : Algebra.IsIntegral (𝓞 F) (𝓞 K) := Algebra.IsIntegral.tower_top ℤ; have _ := FaithfulSMul.of_field_isFractionRing (𝓞 F) (𝓞 K) F K
  have h_inert : ∀ v ∈ sigmaEll F K Sram G', ∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal.LiesOver v.asIdeal → ∃ y ∈ w.asIdeal.inertia (K ≃ₐ[F] K), orderOf y = ℓ := fun v hv w hlo ↦ by
    have hle : w.asIdeal.inertia (K ≃ₐ[F] K) ≤ decompSubgroup F K w := fun σ hσ ↦ by
      apply HeightOneSpectrum.ext; rw [asIdeal_actPlace]
      have hmap : Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom w.asIdeal = σ • w.asIdeal := by
        ext x; rw [Ideal.mem_map_iff_of_surjective (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom (RingOfIntegers.mapRingEquiv σ.toRingEquiv).surjective]
        exact ⟨fun ⟨y, hy, he⟩ ↦ he ▸ Ideal.smul_mem_pointwise_smul σ y w.asIdeal hy, fun hx ↦ ⟨σ⁻¹ • x, inv_smul_smul σ w.asIdeal ▸
          Ideal.smul_mem_pointwise_smul σ⁻¹ x _ hx, by rw [show (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom (σ⁻¹ • x) = σ • (σ⁻¹ • x) from Subtype.ext rfl, smul_inv_smul]⟩⟩
      rw [hmap, MulAction.mem_stabilizer_iff.mp (Ideal.inertia_le_stabilizer w.asIdeal hσ)]
    have hdisj : w.asIdeal.inertia (K ≃ₐ[F] K) ⊓ G' = ⊥ := eq_bot_iff.mpr ((inf_le_inf_right G' hle).trans ((Finset.mem_filter.mp hv).2 w hlo).le)
    let q : w.asIdeal.inertia (K ≃ₐ[F] K) →* (K ≃ₐ[F] K) ⧸ G' := (QuotientGroup.mk' G').comp (w.asIdeal.inertia (K ≃ₐ[F] K)).subtype
    have hI_ell := (isPGroup_quotient_of_index_pow hG'_index).of_injective q (by
      rw [injective_iff_map_eq_one]; intro a ha; exact Subtype.ext (Subgroup.mem_bot.mp (hdisj ▸ (⟨a.2, (QuotientGroup.eq_one_iff _).mp ha⟩ : (a : K ≃ₐ[F] K) ∈ w.asIdeal.inertia _ ⊓ G'))))
    have hI_ne : w.asIdeal.inertia (K ≃ₐ[F] K) ≠ ⊥ := fun hbot ↦ by
      have _ : v.asIdeal.IsMaximal := v.isMaximal; have _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
      have _ : Finite v.asIdeal.ResidueField := Finite.of_equiv (𝓞 F ⧸ v.asIdeal) (RingEquiv.ofBijective _ v.asIdeal.bijective_algebraMap_quotient_residueField).toEquiv
      have _ : PerfectField v.asIdeal.ResidueField := PerfectField.ofFinite; have _ : w.asIdeal.IsPrime := w.isPrime
      have hcard : Nat.card (w.asIdeal.inertia (K ≃ₐ[F] K)) = v.asIdeal.ramificationIdxIn (𝓞 K) := Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal w.asIdeal
      rw [hbot, Subgroup.card_bot] at hcard; exact (hSram v).mp (Finset.mem_filter.mp hv).1 fun Q hQp hQl ↦
        Ideal.ramificationIdx_eq_one_iff.mp (by rw [← Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q (K ≃ₐ[F] K), ← hcard])
    obtain ⟨⟨z, hz⟩, hzne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hI_ne; obtain ⟨m, hm⟩ := (IsPGroup.iff_orderOf.mp hI_ell) ⟨z, hz⟩
    have hordz : orderOf z = ℓ ^ m := by rwa [← Subgroup.orderOf_coe (⟨z, hz⟩ : w.asIdeal.inertia (K ≃ₐ[F] K))] at hm
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ hzne <| Subtype.ext <| orderOf_eq_one_iff.mp (by simpa [hm0] using hordz)
    refine ⟨z ^ ℓ ^ (m - 1), Subgroup.pow_mem _ hz _, ?_⟩
    rw [orderOf_pow, hordz, Nat.gcd_eq_right (Nat.pow_dvd_pow ℓ (by omega)),
      show ℓ ^ m = ℓ ^ (m - 1) * ℓ by rw [← pow_succ, Nat.sub_add_cancel hm_pos], Nat.mul_div_cancel_left _ (Nat.pow_pos (Fact.out : ℓ.Prime).pos)]
  obtain ⟨v₀, hv₀⟩ := hSig_ne; obtain ⟨⟨W₀, hW₀p, hW₀l⟩⟩ := (inferInstance : Nonempty (v₀.asIdeal.primesOver (𝓞 K)))
  let w₀ : HeightOneSpectrum (𝓞 K) := ⟨W₀, hW₀p, fun h0 ↦ v₀.ne_bot (by rw [hW₀l.over, Ideal.under_def, h0, Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)])⟩
  obtain ⟨y₀, _, hy₀_ord⟩ := h_inert v₀ hv₀ w₀ hW₀l
  refine ⟨Subgroup.zpowers y₀, Subgroup.zpowers_ne_bot.mpr (fun h1 ↦ (Fact.out : ℓ.Prime).ne_one (by rw [h1, orderOf_one] at hy₀_ord; exact hy₀_ord.symm)),
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hy₀_ord, pow_one]), fun v hv w hlo ↦ ?_⟩
  obtain ⟨y, hy_mem, hy_ord⟩ := h_inert v hv w hlo; obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := K ≃ₐ[F] K)
  obtain ⟨i₀, hi₀⟩ := hg y₀; obtain ⟨i, hi⟩ := hg y; change g ^ i₀ = y₀ at hi₀; change g ^ i = y at hi
  have heq : Subgroup.zpowers y₀ = Subgroup.zpowers y := by
    rw [← hi₀, ← hi, Subgroup.zpowers_eq_zpowers_iff']
    have h1 : (orderOf g).gcd i₀.natAbs * ℓ = orderOf g := by have h := orderOf_zpow g i₀; rw [hi₀, hy₀_ord] at h; rw [h, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    have h2 : (orderOf g).gcd i.natAbs * ℓ = orderOf g := by have h := orderOf_zpow g i; rw [hi, hy_ord] at h; rw [h, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    simpa [Int.gcd, Nat.gcd_comm] using Nat.mul_right_cancel (Fact.out : ℓ.Prime).pos (h1.trans h2.symm)
  exact heq ▸ Subgroup.zpowers_le.mpr hy_mem

end Helpers

section SigmaNonempty

variable {ℓ : ℕ} [Fact ℓ.Prime] (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- **Dasgupta–Kakde Lemma 5.7** (Dasgupta–Kakde (2023)): assuming `FittingInclusionProp`,
when `Σ_ℓ ≠ ∅` and `I ≠ ⊥` is an `ℓ`-subgroup contained in every inertia group above `Σ_ℓ`,
we have `Fitt_{R_I}(R_I ⊗ Sel_{Sram}^T(H)) = (Θ_{Sram,T}^#)`. -/
theorem fittingIdeal_chiComponentModNorm_eq
    {C : BaseFieldClass} (hfit : FittingInclusionFor C) (hC : C.pred F) (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F))) (hSram : IsRamifiedPrimeSet F H Sram)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    [HasEnoughRootsOfUnity O (Monoid.exponent (H ≃ₐ[F] H))]
    (G' : Subgroup (H ≃ₐ[F] H)) (hG'_coprime : Nat.Coprime (Nat.card G') ℓ) (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (χ : G' →* Oˣ) (hχ_faithful : Function.Injective χ) (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (I : Subgroup (H ≃ₐ[F] H)) (hI_ne : I ≠ ⊥) (hI_ell : IsPGroup ℓ I) (hSig_nonempty : (sigmaEll F H Sram G').Nonempty)
    (hI_inertia : ∀ v ∈ sigmaEll F H Sram G', ∀ w : HeightOneSpectrum (𝓞 H), w.asIdeal.LiesOver v.asIdeal → I ≤ w.asIdeal.inertia (H ≃ₐ[F] H))
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)) (hΘ : IsStickelbergerSharpT F H Sram D.T Θ_sharp) :
    let R_I := chiComponentModNorm O (H ≃ₐ[F] H) G' χ I
    TauCeti.fittingIdeal R_I (R_I ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H Sram D.T) 0 =
      Ideal.span {algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R_I Θ_sharp} := by
  let G := H ≃ₐ[F] H; let R := chiComponent O G G' χ; let R_I := chiComponentModNorm O G G' χ I; let Ψ_I := componentNormCharSet O G G' I χ
  let _ : Fintype Ψ_I := Fintype.ofFinite Ψ_I; let _ : Fintype I := Fintype.ofFinite I; let _ := charZero_of_isDVR_padicInt ℓ O
  have hG'_unit : IsUnit (Nat.card G' : O) := isUnit_natCast_of_coprime O hG'_coprime; have _ : IsScalarTower (MonoidAlgebra ℤ G) R R_I := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨hqp_R, hinc_R⟩ := hfit ℓ F H hC D Sram hSram O G' hG'_coprime hG'_index χ hχ_faithful hχ_odd Θ_sharp hΘ
  have hqp_RI : QuadraticallyPresented R_I (R_I ⊗[MonoidAlgebra ℤ G] SelmerModule F H Sram D.T) :=
    (hqp_R.baseChange R_I).of_equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R R_I R_I _)
  have hfit_RI_le : TauCeti.fittingIdeal R_I (R_I ⊗[MonoidAlgebra ℤ G] SelmerModule F H Sram D.T) 0 ≤ Ideal.span {algebraMap (MonoidAlgebra ℤ G) R_I Θ_sharp} := by
    rw [fittingIdeal_baseChange_cancel (A := MonoidAlgebra ℤ G) (R := R) (S := R_I)]
    have hm := Ideal.map_mono (f := algebraMap R R_I) (fun x hx ↦ hinc_R x (memFittingIdealZero_of_mem_fittingIdeal hx) :
      TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ G] SelmerModule F H Sram D.T) 0 ≤ Ideal.span {algebraMap (MonoidAlgebra ℤ G) R Θ_sharp})
    rwa [Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G) R R_I] at hm
  let eI : R_I ≃ₐ[O] Ψ_I.charGroupRing := chiComponentModNormEquivCharGroupRing G' I hG'_unit χ; let _ : Algebra R_I Ψ_I.charGroupRing := eI.toRingHom.toAlgebra
  let _ : Algebra (MonoidAlgebra ℤ G) Ψ_I.charGroupRing := ((Set.charGroupRing.proj Ψ_I).toRingHom.comp (MonoidAlgebra.mapRingHom G (algebraMap ℤ O))).toAlgebra
  have heI_map : ∀ z : MonoidAlgebra ℤ G, eI (algebraMap (MonoidAlgebra ℤ G) R_I z) = Set.charGroupRing.proj Ψ_I (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) z) := fun z ↦ by
    dsimp only [eI, chiComponentModNormEquivCharGroupRing, AlgEquiv.trans_apply]; let eχ := chiComponentEquivCharGroupRing G' hG'_unit χ
    let s := Set.charGroupRing.proj (componentCharSet O G G' χ) (TauCeti.subgroupCharSum (1 : G →* O) I)
    have hmap : Ideal.map eχ.toRingHom (chiComponentNormIdeal O G G' χ I) = Ideal.span {s} := by
      classical
      rw [chiComponentNormIdeal, Ideal.map_span, Set.image_singleton]
      have hZ : MonoidAlgebra.mapRingHom G (algebraMap ℤ O) (TauCeti.subgroupCharSum (1 : G →* ℤ) I) = TauCeti.subgroupCharSum (1 : G →* O) I := by
        ext g; simp only [MonoidAlgebra.coeff_mapRingHom, TauCeti.subgroupCharSum_coeff]; split_ifs <;> simp
      dsimp only [s]; rw [← hZ]; rfl
    have hq : ∀ y : R, (Ideal.quotientEquivAlg (chiComponentNormIdeal O G G' χ I) (Ideal.span {s}) eχ hmap.symm) (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (eχ y) := fun _ ↦ rfl
    change (Set.charGroupRing.componentQuotientSpanNormAlgEquiv G' I hG'_unit χ) ((Ideal.quotientEquivAlg (chiComponentNormIdeal O G G' χ I) (Ideal.span {s}) eχ hmap.symm) (Ideal.Quotient.mk _ (algebraMap (MonoidAlgebra ℤ G) R z))) = _
    rw [hq]; erw [Set.charGroupRing.componentQuotientSpanNormAlgEquiv_mk]; exact Set.charGroupRing.restrictAlgHom_proj _ _
  have _ : IsScalarTower (MonoidAlgebra ℤ G) R_I Ψ_I.charGroupRing := IsScalarTower.of_algebraMap_eq fun z ↦ (heI_map z).symm
  let M_Ψ := Ψ_I.charGroupRing ⊗[MonoidAlgebra ℤ G] SelmerModule F H Sram D.T
  have hqp_Ψ : QuadraticallyPresented Ψ_I.charGroupRing M_Ψ := (hqp_RI.baseChange Ψ_I.charGroupRing).of_equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R_I Ψ_I.charGroupRing Ψ_I.charGroupRing _)
  let θ_Ψ : Ψ_I.charGroupRing := Set.charGroupRing.proj Ψ_I (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) Θ_sharp)
  have hfit_Ψ_le : TauCeti.fittingIdeal Ψ_I.charGroupRing M_Ψ 0 ≤ Ideal.span {θ_Ψ} := by
    rw [fittingIdeal_baseChange_cancel (A := MonoidAlgebra ℤ G) (R := R_I) (S := Ψ_I.charGroupRing)]
    calc (TauCeti.fittingIdeal R_I _ 0).map (algebraMap R_I Ψ_I.charGroupRing)
        ≤ (Ideal.span {algebraMap (MonoidAlgebra ℤ G) R_I Θ_sharp}).map (algebraMap R_I Ψ_I.charGroupRing) := Ideal.map_mono hfit_RI_le
      _ = Ideal.span {θ_Ψ} := by rw [Ideal.map_span, Set.image_singleton]; congr 2; exact heI_map Θ_sharp
  obtain ⟨f_Ψ, hfitt_eq_det⟩ := hqp_Ψ.isPrincipal_fittingIdeal.principal
  have hbij_sel := selmerToRayDualT_chiComponentModNorm_bijective F H D Sram hSram O G' hG'_coprime hG'_index χ hχ_faithful hχ_odd I hI_ne hI_ell hI_inertia
  have _ : Finite (R_I ⊗[MonoidAlgebra ℤ G] tauCetiRayDualModuleT F H D.T) := by
    let N := Nat.card (tauCetiRayDualModuleT F H D.T); have _ : Module.Finite ℤ (tauCetiRayDualModuleT F H D.T) := Module.Finite.of_finite
    have _ := moduleFinite_tensor_of_moduleFinite_int (R := R_I) (G := G) (M := tauCetiRayDualModuleT F H D.T) inferInstance
    have _ : Module.Finite O R_I := Module.Finite.equiv eI.symm.toLinearEquiv; have _ : Module.Finite O (R_I ⊗[MonoidAlgebra ℤ G] tauCetiRayDualModuleT F H D.T) := Module.Finite.trans R_I _
    refine finite_of_moduleFinite_annihilated (ℓ := ℓ) O (R_I ⊗[MonoidAlgebra ℤ G] tauCetiRayDualModuleT F H D.T) (Nat.card_pos (α := tauCetiRayDualModuleT F H D.T)).ne' fun m ↦ ?_
    induction m using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [smul_add, hx, hy, add_zero]
    | tmul r x => rw [show (N : O) • (r ⊗ₜ[MonoidAlgebra ℤ G] x) = r ⊗ₜ[MonoidAlgebra ℤ G] ((N : ℤ) • x) by
        rw [TensorProduct.smul_tmul', Nat.cast_smul_eq_nsmul O N r, ← natCast_zsmul, ← Int.cast_smul_eq_zsmul (MonoidAlgebra ℤ G) N, TensorProduct.smul_tmul, Int.cast_smul_eq_zsmul], show (N : ℤ) • x = 0 by simp [N], TensorProduct.tmul_zero]
  let e_alg : R_I ≃ₐ[MonoidAlgebra ℤ G] Ψ_I.charGroupRing := AlgEquiv.ofRingEquiv (f := eI.toRingEquiv) fun z ↦ heI_map z
  let e0 := TensorProduct.congr e_alg.symm.toLinearEquiv (LinearEquiv.refl (MonoidAlgebra ℤ G) (SelmerModule F H Sram D.T))
  let eM_RI : M_Ψ ≃ₗ[R_I] (R_I ⊗[MonoidAlgebra ℤ G] SelmerModule F H Sram D.T) := { toEquiv := e0.toEquiv, map_add' := e0.map_add, map_smul' := fun r z ↦ (by
    induction z using TensorProduct.inductionOn with
    | tmul s m => change eI.symm (eI r * s) ⊗ₜ m = r • (eI.symm s ⊗ₜ m); rw [map_mul, eI.symm_apply_apply, TensorProduct.smul_tmul', smul_eq_mul]
    | add x y hx hy => change e0 (r • (x + y)) = r • e0 (x + y); rw [smul_add, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) hx hy) }
  have _ : Finite M_Ψ := Finite.of_equiv _ (eM_RI.toEquiv.trans (Equiv.ofBijective _ hbij_sel)).symm; have hdet_nzd := mem_nonZeroDivisors_charGroupRing_of_finite_module Ψ_I M_Ψ hfitt_eq_det
  have hG_ne0 : (Nat.card G : O) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'; have _ := finite_quotient_span_natCast_of_isDVR_padicInt ℓ O (Nat.card_pos (α := G)).ne'
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp (hfitt_eq_det ▸ hfit_Ψ_le <| Ideal.subset_span rfl)
  obtain ⟨_, hcard_ray⟩ := card_rayDual_chiComponentModNorm_eq F H hfit hC D Sram hSram O G' hG'_coprime hG'_index χ hχ_faithful hχ_odd I hI_ne hI_ell hSig_nonempty hI_inertia Θ_sharp hΘ
  let a : O := ∏ α : Ψ_I, (x : Ψ_I → O) α; let b : O := ∏ α : Ψ_I, (θ_Ψ : Ψ_I → O) α
  have hdet_prod : (∏ α : Ψ_I, (f_Ψ : Ψ_I → O) α) = a * b := by rw [← hx, ← Finset.prod_mul_distrib]; rfl
  have ha_ne : a ≠ 0 := fun ha0 ↦ by obtain ⟨α, _, hα0⟩ := Finset.prod_eq_zero_iff.mp (by rw [hdet_prod, ha0, zero_mul] : (∏ α : Ψ_I, (f_Ψ : Ψ_I → O) α) = 0); exact (Set.charGroupRing.mem_nonZeroDivisors_iff Ψ_I hG_ne0 f_Ψ).mp hdet_nzd α hα0
  have hcard_eq : Nat.card M_Ψ = Nat.card (O ⧸ Ideal.span {a * b}) := by rw [← hdet_prod]; exact Set.charGroupRing.card_module_of_fittingIdeal_eq_span hG_ne0 hqp_Ψ hdet_nzd hfitt_eq_det
  have hcard_M_ray : Nat.card M_Ψ = Nat.card (O ⧸ Ideal.span {b}) := by
    have hb : b = ∏ α : Ψ_I, (α : G →* Oˣ).charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) Θ_sharp) := Finset.prod_congr rfl fun α _ ↦ by
      rw [← Set.charGroupRing.evalAlgHom_apply α.2 θ_Ψ]; change (Set.charGroupRing.evalAlgHom α.2) (Set.charGroupRing.proj Ψ_I _) = _; rw [← AlgHom.comp_apply, Set.charGroupRing.evalAlgHom_comp_proj]
    exact (Nat.card_congr eM_RI.toEquiv).trans ((Nat.card_congr (Equiv.ofBijective _ hbij_sel)).trans (hb ▸ hcard_ray))
  have hfit_Ψ_eq : TauCeti.fittingIdeal Ψ_I.charGroupRing M_Ψ 0 = Ideal.span {θ_Ψ} := by
    rw [hfitt_eq_det, ← hx]; exact Ideal.span_singleton_mul_left_unit (Set.charGroupRing.isUnit_iff_isUnit_prod.mpr
      (isUnit_of_natCard_quotient_mul_eq ha_ne (hcard_M_ray ▸ Nat.card_pos) (hcard_eq.symm.trans hcard_M_ray))) θ_Ψ
  have _ : Module.Finite R_I M_Ψ := Module.Finite.equiv eM_RI.symm
  have hmap_back := fittingIdeal_of_ringEquiv eI.toRingEquiv (M := M_Ψ) (fun r m ↦ (IsScalarTower.algebraMap_smul Ψ_I.charGroupRing r m).symm)
  dsimp only; rw [← TauCeti.fittingIdeal_congr eM_RI 0, hmap_back, hfit_Ψ_eq, Ideal.map_span, Set.image_singleton]; congr 2; exact eI.symm_apply_eq.mpr (heI_map Θ_sharp).symm

/-- **Dasgupta–Kakde Theorem 5.1** (Dasgupta–Kakde (2023)): assuming
`FittingInclusionProp`, for every `DKSData ℓ F H`, finite `ℤ_[ℓ]`-DVR `O` with enough
`exponent G`-th roots of unity, prime-to-`ℓ` subgroup `G' ≤ Gal(H/F)`, and faithful odd character
`χ : G' →* Oˣ`, we have `Fitt_R(R ⊗ Sel_{Sram}^T(H)) = (Θ_{Sram,T}^#)`. -/
theorem chiComponent_fittingIdeal_eq
    {C : BaseFieldClass} (hfit : FittingInclusionFor C) (hC : C.pred F) (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F))) (hSram : IsRamifiedPrimeSet F H Sram)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    [HasEnoughRootsOfUnity O (Monoid.exponent (H ≃ₐ[F] H))]
    (G' : Subgroup (H ≃ₐ[F] H)) (hG'_coprime : Nat.Coprime (Nat.card G') ℓ) (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (χ : G' →* Oˣ) (hχ_faithful : Function.Injective χ) (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)) (hΘ : IsStickelbergerSharpT F H Sram D.T Θ_sharp) :
    let R := chiComponent O (H ≃ₐ[F] H) G' χ
    TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H Sram D.T) 0 =
      Ideal.span {algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R Θ_sharp} := by
  classical
  by_cases hSig : sigmaEll F H Sram G' = ∅
  · exact chiComponent_fittingIdeal_eq_of_sigmaEll_empty F H hfit hC D Sram hSram O G' hG'_coprime hG'_index χ hχ_faithful hχ_odd hSig Θ_sharp hΘ
  let G := H ≃ₐ[F] H; let R := chiComponent O G G' χ; let Ψ := componentCharSet O G G' χ
  let _ : Fintype Ψ := Fintype.ofFinite Ψ; let _ := charZero_of_isDVR_padicInt ℓ O
  have hG'_unit : IsUnit (Nat.card G' : O) := isUnit_natCast_of_coprime O hG'_coprime
  let eR : R ≃ₐ[O] Ψ.charGroupRing := chiComponentEquivCharGroupRing G' hG'_unit χ; let θ_R : R := algebraMap (MonoidAlgebra ℤ G) R Θ_sharp
  obtain ⟨hqp_R, hinc_R⟩ := hfit ℓ F H hC D Sram hSram O G' hG'_coprime hG'_index χ hχ_faithful hχ_odd Θ_sharp hΘ
  have hfit_R_le : TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ G] SelmerModule F H Sram D.T) 0 ≤ Ideal.span {θ_R} := fun x hx ↦ hinc_R x (memFittingIdealZero_of_mem_fittingIdeal hx)
  by_cases hθ0 : θ_R = 0
  · exact le_antisymm hfit_R_le (by change Ideal.span {θ_R} ≤ _; rw [hθ0, Ideal.span_singleton_eq_bot.mpr rfl]; exact bot_le)
  have heR_map : ∀ z : MonoidAlgebra ℤ G, eR (algebraMap (MonoidAlgebra ℤ G) R z) = Set.charGroupRing.proj Ψ (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) z) := fun _ ↦ rfl
  obtain ⟨⟨ψ, hψ⟩, hψ_nz⟩ := show ∃ ψ : Ψ, (eR θ_R : Ψ → O) ψ ≠ 0 by by_contra h_all; push Not at h_all; exact hθ0 (eR.injective (map_zero eR ▸ Set.charGroupRing.ext h_all))
  let N := ψ.ker; have hcG' : cmConjAut F H ∈ G' := Ribet.cmConjAut_mem_G' D.hℓ_odd hG'_index
  have hψc : ψ (cmConjAut F H) = -1 := (show ψ (cmConjAut F H) = χ ⟨cmConjAut F H, hcG'⟩ by rw [← hψ]; rfl).trans (hχ_odd ⟨cmConjAut F H, hcG'⟩ rfl)
  have hcN : cmConjAut F H ∉ N := fun hc ↦ by
    rw [MonoidHom.mem_ker, hψc] at hc; have h1 : (-1 : O) = 1 := congrArg Units.val hc
    exact (Ribet.isUnit_two_of_padicIntAlgebra D.hℓ_odd O).ne_zero (by linear_combination -h1)
  let H_ψ := IntermediateField.fixedField N; let _ : NumberField H_ψ := NumberField.of_intermediateField _
  let _ : IsAbelianGalois F H_ψ := IsAbelianGalois.tower_bot F _ H; let _ : NumberField.IsCMField H_ψ := isCMField_fixedField N hcN
  let G_ψ := H_ψ ≃ₐ[F] H_ψ; let π : G →* G_ψ := AlgEquiv.restrictNormalHom (F := F) (K₁ := H) H_ψ
  have hπ_surj : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective H; have hπ_ker : π.ker = N := by rw [IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
  let ψ_bar : G_ψ →* Oˣ := (QuotientGroup.lift π.ker ψ fun _ h ↦ hπ_ker.le h).comp (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).symm.toMonoidHom
  have hψ_bar_apply : ∀ g : G, ψ_bar (π g) = ψ g := fun g ↦ by
    change QuotientGroup.lift π.ker ψ (fun _ h ↦ hπ_ker.le h) ((QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).symm (π g)) = ψ g
    rw [show (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).symm (π g) = QuotientGroup.mk g from (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).symm_apply_eq.mpr rfl]; exact QuotientGroup.lift_mk' _ _ g
  have hψ_bar_inj : Function.Injective ψ_bar := by rw [injective_iff_map_eq_one]; intro x hx; obtain ⟨g, rfl⟩ := hπ_surj x; rw [hψ_bar_apply] at hx; exact MonoidHom.mem_ker.mp (hπ_ker.symm ▸ hx : g ∈ π.ker)
  let D_ψ := dksData_fixedField D N hcN; let Sram_ψ := ramifiedPrimeSet_fixedField Sram N; have hSram_ψ := isRamifiedPrimeSet_fixedField hSram N; let G'_ψ : Subgroup G_ψ := G'.map π
  have hG'ψ_cop : Nat.Coprime (Nat.card G'_ψ) ℓ := hG'_coprime.coprime_dvd_left <| by
    have hsurj : Function.Surjective (π.subgroupMap G') := fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv]; exact ⟨Nat.card (π.subgroupMap G').ker, (Subgroup.card_mul_index _).symm.trans (mul_comm _ _)⟩
  have hG'ψ_idx : ∃ k : ℕ, G'_ψ.index = ℓ ^ k := by
    let q : G ⧸ G' →* G_ψ ⧸ G'_ψ := QuotientGroup.map G' G'_ψ π (Subgroup.le_comap_map π G')
    have hq_surj : Function.Surjective q := fun y ↦ by obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y; obtain ⟨g, rfl⟩ := hπ_surj x; exact ⟨QuotientGroup.mk g, rfl⟩
    have hdvd : G'_ψ.index ∣ G'.index := by rw [Subgroup.index_eq_card, Subgroup.index_eq_card, ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hq_surj).toEquiv]; exact ⟨Nat.card q.ker, (Subgroup.card_mul_index q.ker).symm.trans (mul_comm _ _)⟩
    obtain ⟨k, hk⟩ := hG'_index; obtain ⟨k', _, hk'⟩ := (Nat.dvd_prime_pow (Fact.out : ℓ.Prime)).mp (hk ▸ hdvd); exact ⟨k', hk'⟩
  have _ : HasEnoughRootsOfUnity O (Monoid.exponent G_ψ) := HasEnoughRootsOfUnity.of_dvd O <| Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun x ↦ by obtain ⟨g, rfl⟩ := hπ_surj x; rw [← map_pow, Monoid.pow_exponent_eq_one, map_one]
  let χ_ψ : G'_ψ →* Oˣ := ψ_bar.comp G'_ψ.subtype; have hχψ_faithful : Function.Injective χ_ψ := hψ_bar_inj.comp G'_ψ.subtype_injective
  have hcG'ψ : cmConjAut F H_ψ ∈ G'_ψ := ⟨cmConjAut F H, hcG', restrictNormal_cmConjAut_fixedField N hcN⟩
  have hχψ_odd : ∀ g : G'_ψ, (g : G_ψ) = cmConjAut F H_ψ → χ_ψ g = -1 := fun g hg ↦ by change ψ_bar (g : G_ψ) = -1; rw [hg, ← restrictNormal_cmConjAut_fixedField N hcN]; exact (hψ_bar_apply (cmConjAut F H)).trans hψc
  have hdisj : Disjoint Sram D.T := Finset.disjoint_left.mpr fun v hvS hvT ↦ (hSram v).mp hvS (D.hram v (D.hT_ℓ v hvT))
  have hunram_ψ : ∀ v ∈ Sram \ Sram_ψ, Algebra.IsUnramifiedIn (𝓞 H_ψ) v.asIdeal := fun v hv ↦ by obtain ⟨hvS, hvN⟩ := Finset.mem_sdiff.mp hv; simpa only [Sram_ψ, ramifiedPrimeSet_fixedField, Finset.mem_filter, hvS, true_and, not_not] using hvN
  let Θ_Hψ_Sram : MonoidAlgebra ℤ G_ψ := MonoidAlgebra.mapDomainRingHom ℤ π Θ_sharp; have hΘ_Hψ_Sram := isStickelbergerSharpT_mapDomain_restrictNormal F H_ψ H Sram D.T hΘ
  obtain ⟨Θ_ψ, hΘ_ψ⟩ := exists_stickelbergerSharpT F H_ψ Sram_ψ D.T (fun v hv ↦ not_not.mp ((hSram_ψ v).not.mp hv)) (Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hdisj) D_ψ.hT_cond1
  have hΘ_rel : Θ_ψ * ∏ v ∈ Sram \ {v ∈ Sram | ¬Algebra.IsUnramifiedIn (𝓞 H_ψ) v.asIdeal}, frobEulerFactor F H_ψ v = Θ_Hψ_Sram := by
    simpa only [eulerDepletionFactor, arithFrob, frobEulerFactor, Sram_ψ, ramifiedPrimeSet_fixedField] using (stickelbergerSharpT_eq_mul_eulerDepletionFactor (Finset.filter_subset _ _) hunram_ψ hΘ_ψ hΘ_Hψ_Sram).symm
  let R_ψ := chiComponent O G_ψ G'_ψ χ_ψ; have h2O : IsUnit (2 : O) := Ribet.isUnit_two_of_padicIntAlgebra D.hℓ_odd O; have hG'ψ_unit : IsUnit (Nat.card G'_ψ : O) := isUnit_natCast_of_coprime O hG'ψ_cop
  let _ : Algebra (minusGroupRing O G_ψ (cmConjAut F H_ψ)) R_ψ := (minusGroupRingToChi hcG'ψ χ_ψ hχψ_odd).toRingHom.toAlgebra
  have _ : IsScalarTower (MonoidAlgebra ℤ G_ψ) (minusGroupRing O G_ψ (cmConjAut F H_ψ)) R_ψ := IsScalarTower.of_algebraMap_eq fun z ↦ by
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | single _ _ => simp only [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G_ψ) (MonoidAlgebra O G_ψ) _, MonoidAlgebra.algebraMap_def, MonoidAlgebra.mapRingHom_single, Ideal.Quotient.algebraMap_eq]; rfl
  have _ := moduleFlat_chiComponent_over_minusGroupRing (cmConjAut_mul_self F H_ψ) (cmConjAut_ne_one F H_ψ) h2O hcG'ψ hG'ψ_unit χ_ψ hχψ_odd
  have _ := moduleFlat_int_of_isDVR_padicInt ℓ O
  obtain ⟨hqp_Rψ, _⟩ := hfit ℓ F H_ψ hC D_ψ Sram_ψ hSram_ψ O G'_ψ hG'ψ_cop hG'ψ_idx χ_ψ hχψ_faithful hχψ_odd Θ_ψ hΘ_ψ
  have hdep := (quadraticallyPresented_selmer_depletionShift F H_ψ (Finset.filter_subset _ _) hdisj D_ψ.hT_cond1 hunram_ψ O R_ψ h2O hqp_Rψ).2
  let _ : Algebra (MonoidAlgebra ℤ G_ψ) O := ((ψ_bar.charEval.toRingHom).comp (MonoidAlgebra.mapRingHom G_ψ (algebraMap ℤ O))).toAlgebra
  let eRψ : R_ψ ≃ₐ[O] (componentCharSet O G_ψ G'_ψ χ_ψ).charGroupRing := chiComponentEquivCharGroupRing G'_ψ hG'ψ_unit χ_ψ
  have hψbar_mem : ψ_bar ∈ componentCharSet O G_ψ G'_ψ χ_ψ := rfl
  let ev_Rψ : R_ψ →ₐ[O] O := (Set.charGroupRing.evalAlgHom hψbar_mem).comp eRψ.toAlgHom; let _ : Algebra R_ψ O := ev_Rψ.toRingHom.toAlgebra
  have _ : IsScalarTower (MonoidAlgebra ℤ G_ψ) R_ψ O := IsScalarTower.of_algebraMap_eq fun z ↦ by
    change ψ_bar.charEval (MonoidAlgebra.mapRingHom G_ψ (algebraMap ℤ O) z) = (Set.charGroupRing.evalAlgHom hψbar_mem) (eRψ (algebraMap (MonoidAlgebra ℤ G_ψ) R_ψ z))
    rw [show eRψ (algebraMap (MonoidAlgebra ℤ G_ψ) R_ψ z) = Set.charGroupRing.proj _ (MonoidAlgebra.mapRingHom G_ψ (algebraMap ℤ O) z) from rfl, ← AlgHom.comp_apply, Set.charGroupRing.evalAlgHom_comp_proj]
  have hfitt_Hψ : TauCeti.fittingIdeal O (O ⊗[MonoidAlgebra ℤ G_ψ] SelmerModule F H_ψ Sram D.T) 0 = Ideal.span {algebraMap (MonoidAlgebra ℤ G_ψ) O Θ_Hψ_Sram} := by
    by_cases hSigψ : sigmaEll F H_ψ Sram_ψ G'_ψ = ∅
    · have hSramψ_eq := chiComponent_fittingIdeal_eq_of_sigmaEll_empty F H_ψ hfit hC D_ψ Sram_ψ hSram_ψ O G'_ψ hG'ψ_cop hG'ψ_idx χ_ψ hχψ_faithful hχψ_odd hSigψ Θ_ψ hΘ_ψ
      have hRψ_eq : TauCeti.fittingIdeal R_ψ (R_ψ ⊗[MonoidAlgebra ℤ G_ψ] SelmerModule F H_ψ Sram D.T) 0 = Ideal.span {algebraMap (MonoidAlgebra ℤ G_ψ) R_ψ Θ_Hψ_Sram} := by
        rw [hdep]; erw [hSramψ_eq]; rw [Ideal.span_singleton_mul_span_singleton, ← map_prod, ← map_mul, hΘ_rel]
      rw [fittingIdeal_baseChange_cancel (A := MonoidAlgebra ℤ G_ψ) (R := R_ψ) (S := O), hRψ_eq, Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply]
    · have hcyc := isCyclic_of_injective_ringHom ((Units.coeHom O).comp ψ_bar) (Units.val_injective.comp hψ_bar_inj)
      obtain ⟨I, hI_ne, hI_ell, hI_inertia⟩ := exists_ell_subgroup_le_inertia_of_cyclic F H_ψ Sram_ψ hSram_ψ G'_ψ hG'ψ_idx hcyc (Finset.ne_empty_iff_nonempty.mp hSigψ)
      have hRI_eq := fittingIdeal_chiComponentModNorm_eq F H_ψ hfit hC D_ψ Sram_ψ hSram_ψ O G'_ψ hG'ψ_cop hG'ψ_idx χ_ψ hχψ_faithful hχψ_odd I hI_ne hI_ell (Finset.ne_empty_iff_nonempty.mp hSigψ) hI_inertia Θ_ψ hΘ_ψ
      let R_ψI := chiComponentModNorm O G_ψ G'_ψ χ_ψ I; have _ : IsScalarTower (MonoidAlgebra ℤ G_ψ) R_ψ R_ψI := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have hRI_Sram : TauCeti.fittingIdeal R_ψI (R_ψI ⊗[MonoidAlgebra ℤ G_ψ] SelmerModule F H_ψ Sram D.T) 0 = Ideal.span {algebraMap (MonoidAlgebra ℤ G_ψ) R_ψI Θ_Hψ_Sram} := by
        rw [fittingIdeal_baseChange_cancel (A := MonoidAlgebra ℤ G_ψ) (R := R_ψ) (S := R_ψI), hdep, Ideal.map_mul, ← fittingIdeal_baseChange_cancel (A := MonoidAlgebra ℤ G_ψ) (R := R_ψ) (S := R_ψI)]
        erw [hRI_eq]; rw [Ideal.map_span, Set.image_singleton, ← map_prod, ← IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G_ψ) R_ψ R_ψI, Ideal.span_singleton_mul_span_singleton, ← map_mul, hΘ_rel]
      have hker_norm : chiComponentNormIdeal O G_ψ G'_ψ χ_ψ I ≤ RingHom.ker ev_Rψ.toRingHom := by
        rw [chiComponentNormIdeal, Ideal.span_le]; rintro _ rfl; let _ : Fintype I := Fintype.ofFinite I
        change (algebraMap R_ψ O) (algebraMap (MonoidAlgebra ℤ G_ψ) R_ψ _) = 0
        rw [← IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G_ψ) R_ψ O]; exact charEval_subgroupCharSum_eq_zero hI_ne hψ_bar_inj
      let _ : Algebra R_ψI O := (Ideal.Quotient.liftₐ _ ev_Rψ hker_norm).toRingHom.toAlgebra
      have _ : IsScalarTower (MonoidAlgebra ℤ G_ψ) R_ψI O := IsScalarTower.of_algebraMap_eq fun z ↦ by rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G_ψ) R_ψ O]; rfl
      rw [fittingIdeal_baseChange_cancel (A := MonoidAlgebra ℤ G_ψ) (R := R_ψI) (S := O), hRI_Sram, Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply]
  have hψ_map : ∀ z : MonoidAlgebra ℤ G, ψ_bar.charEval (MonoidAlgebra.mapRingHom G_ψ (algebraMap ℤ O) (MonoidAlgebra.mapDomainRingHom ℤ π z)) =
      ψ.charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) z) := fun z ↦ by
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | single g n => simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapRingHom_single, MonoidHom.charEval, hψ_bar_apply]
  let _ : Algebra (MonoidAlgebra ℤ G) O := restrictGroupRingAlgebra F H_ψ H O
  have hst_G_Gψ : ∀ z : MonoidAlgebra ℤ G, algebraMap (MonoidAlgebra ℤ G) O z = ψ.charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) z) :=
    fun z ↦ hψ_map z
  let e_54 := LinearEquiv.ofBijective (selmerSubfieldRestrictBaseChange F H_ψ H Sram D.T O)
    (selmerSubfieldRestrict_baseChange_bijective F H_ψ H Sram D.T hdisj D.hT_cond1 (fun v hv ↦ not_not.mp ((hSram v).not.mp hv)) O)
  have hfitt_O_H : TauCeti.fittingIdeal O (O ⊗[MonoidAlgebra ℤ G] SelmerModule F H Sram D.T) 0 = Ideal.span {ψ.charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) Θ_sharp)} := by
    rw [TauCeti.fittingIdeal_congr e_54 0, hfitt_Hψ]; congr 2; exact hψ_map Θ_sharp
  let ev_R : R →ₐ[O] O := (Set.charGroupRing.evalAlgHom hψ).comp eR.toAlgHom; let _ : Algebra R O := ev_R.toRingHom.toAlgebra
  have _ : IsScalarTower (MonoidAlgebra ℤ G) R O := IsScalarTower.of_algebraMap_eq fun z ↦ by
    rw [hst_G_Gψ z]; change ψ.charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) z) = (Set.charGroupRing.evalAlgHom hψ) (eR (algebraMap (MonoidAlgebra ℤ G) R z))
    rw [heR_map, ← AlgHom.comp_apply, Set.charGroupRing.evalAlgHom_comp_proj]
  obtain ⟨f_R, hfitt_R_det⟩ := hqp_R.isPrincipal_fittingIdeal.principal; change TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ G] SelmerModule F H Sram D.T) 0 = Ideal.span {f_R} at hfitt_R_det
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp (hfitt_R_det ▸ hfit_R_le <| Ideal.subset_span rfl)
  have hev_θ : ev_R θ_R = ψ.charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) Θ_sharp) := by
    change (Set.charGroupRing.evalAlgHom hψ) (eR (algebraMap (MonoidAlgebra ℤ G) R Θ_sharp)) = _; rw [heR_map, ← AlgHom.comp_apply, Set.charGroupRing.evalAlgHom_comp_proj]
  have hO_eq : Ideal.span {ev_R x * ev_R θ_R} = Ideal.span {ev_R θ_R} := by
    have h1 := fittingIdeal_baseChange_cancel (A := MonoidAlgebra ℤ G) (R := R) (S := O) (M := SelmerModule F H Sram D.T)
    rw [hfitt_O_H, hfitt_R_det, ← hx, Ideal.map_span, Set.image_singleton, map_mul] at h1; exact hev_θ ▸ h1.symm
  have hevx_unit : IsUnit (ev_R x) := by
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hO_eq.ge (Ideal.subset_span rfl))
    have hu1 : ev_R θ_R * (1 - ev_R x * u) = 0 := by linear_combination hu
    have hev_θ_nz : ev_R θ_R ≠ 0 := by change (Set.charGroupRing.evalAlgHom hψ) (eR θ_R) ≠ 0; rw [Set.charGroupRing.evalAlgHom_apply]; exact hψ_nz
    exact isUnit_iff_exists_inv.mpr ⟨u, by have h0 := (mul_eq_zero.mp hu1).resolve_left hev_θ_nz; linear_combination -h0⟩
  have _ : IsLocalRing Ψ.charGroupRing := by let _ : IsLocalRing R := isLocalRing_chiComponent hG'_coprime hG'_index χ; exact eR.toRingEquiv.isLocalRing
  have _ : IsLocalHom (Set.charGroupRing.evalAlgHom hψ) := Set.charGroupRing.isLocalHom_evalAlgHom_of_isLocalRing hψ; dsimp only; rw [hfitt_R_det, ← hx]
  exact Ideal.span_singleton_mul_left_unit (eR.symm_apply_apply x ▸ (isUnit_of_map_unit (Set.charGroupRing.evalAlgHom hψ) (eR x) hevx_unit).map eR.symm.toRingHom) θ_R
end SigmaNonempty
end Lib.BrumerStark.ClassNumber
