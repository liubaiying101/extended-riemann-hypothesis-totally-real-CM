module

public import Lib.BrumerStark.Selmer.DepletionShiftMap
public import Lib.BrumerStark.Selmer.ToRayDualMap
public import Lib.BrumerStark.Statement.OddTarget
import Lib.BrumerStark.ClassNumber.ChiComponent
import Lib.BrumerStark.ClassNumber.PadicDVR
import Lib.BrumerStark.Ribet.RingBridge
import Lib.BrumerStark.Selmer.ToRayDual
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.TypeStar

/-!
# `Σ_ℓ` and the Selmer/ray-dual isomorphism on faithful `χ`-components (DK eq. (62))

* `sigmaEll F H Sram G'`: DK's `Σ_ℓ = {v ∈ Sram | D_v ∩ G' = 1}` (DK eq. (58)).
* `placeLattice_chiComponent_subsingleton`: `(Y_{H,U})_R = 0` for `U ⊆ Sram` disjoint from `Σ_ℓ`.
* `selmerToRayDualT_chiComponent_bijective_of_sigmaEll_empty`: `Sel_{Sram}^T(H)_R ≃ Cl^T(H)_R^∨`
  when `Σ_ℓ = ∅` (DK eq. (62)).
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct nonZeroDivisors
  IsMulCommutative Pointwise

namespace Lib.BrumerStark.ClassNumber

/-- Dasgupta–Kakde's set `Σ_ℓ = {v ∈ Sram | G_v ∩ G' = 1}` (DK eq. (58), `bs-refs/dk.txt`
L1658–1662) for a faithful character `χ` on the prime-to-`ℓ` subgroup `G' ≤ Gal(H/F)`. -/
def sigmaEll (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (G' : Subgroup (H ≃ₐ[F] H)) : Finset (HeightOneSpectrum (𝓞 F)) :=
  open Classical in
  Sram.filter fun v ↦
    ∀ w : HeightOneSpectrum (𝓞 H), w.asIdeal.LiesOver v.asIdeal → decompSubgroup F H w ⊓ G' = ⊥

section Helpers

theorem isUnit_natCast_of_coprime_padicInt {ℓ : ℕ} [Fact ℓ.Prime] {O : Type}
    [CommRing O] [Algebra ℤ_[ℓ] O] {n : ℕ} (hcop : Nat.Coprime n ℓ) : IsUnit (n : O) := by
  have hu : IsUnit (n : ℤ_[ℓ]) := by
    by_contra hnu; obtain ⟨a, ha⟩ := (PadicInt.norm_lt_one_iff_dvd (n : ℤ_[ℓ])).mp (PadicInt.not_isUnit_iff.mp hnu)
    have hval := congrArg PadicInt.toZMod ha
    rw [map_natCast, map_mul, show (PadicInt.toZMod (ℓ : ℤ_[ℓ]) : ZMod ℓ) = 0 from by rw [map_natCast, ZMod.natCast_self], zero_mul] at hval
    exact (Fact.out : ℓ.Prime).not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff n ℓ).mp hval) dvd_rfl)
  simpa only [map_natCast] using hu.map (algebraMap ℤ_[ℓ] O)

theorem smul_card_eq_zero_tensor {A R N : Type*} [CommRing A] [CommRing R] [Algebra R A]
    [AddCommGroup N] [Module R N] [Finite N] (z : A ⊗[R] N) : (Nat.card N : A) • z = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul a m =>
    let _ := Fintype.ofFinite N; have hm : Nat.card N • m = 0 := by rw [Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero
    rw [TensorProduct.smul_tmul', Nat.cast_smul_eq_nsmul, ← natCast_zsmul a (Nat.card N),
      ← Int.cast_smul_eq_zsmul R, TensorProduct.smul_tmul, Int.cast_smul_eq_zsmul, natCast_zsmul, hm, TensorProduct.tmul_zero]
  | add _ _ h₁ h₂ => rw [smul_add, h₁, h₂, add_zero]

theorem finite_chiComponent_tensor_of_finite {ℓ : ℕ} [Fact ℓ.Prime] (O : Type)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    {G : Type} [CommGroup G] [Finite G] (G' : Subgroup G) (χ : G' →* Oˣ)
    {M : Type} [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M] [Finite M] :
    Finite (chiComponent O G G' χ ⊗[MonoidAlgebra ℤ G] M) := by
  let R := chiComponent O G G' χ; let n := Nat.card M; let I : Ideal O := Ideal.span {(n : O)}
  have : Finite (O ⧸ I) := finite_quotient_span_natCast_of_isDVR_padicInt ℓ O Nat.card_pos.ne'
  have : Module.Finite ℤ M := Module.Finite.of_finite
  have : Module.Finite O R := Module.Finite.of_surjective ((Ideal.Quotient.mkₐ O (chiComponentIdeal O G G' χ)).toLinearMap) Ideal.Quotient.mk_surjective
  have : Module.Finite R (R ⊗[MonoidAlgebra ℤ G] M) := moduleFinite_tensor_of_moduleFinite_int (G := G) (R := R) Module.Finite.of_finite
  have : Module.Finite O (R ⊗[MonoidAlgebra ℤ G] M) := Module.Finite.trans R _
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' O (R ⊗[MonoidAlgebra ℤ G] M)
  refine Finite.of_surjective (fun u : Fin k → O ⧸ I ↦ f fun i ↦ (Ideal.Quotient.mk_surjective (u i)).choose) fun y ↦ ?_
  obtain ⟨v, rfl⟩ := hf y; refine ⟨fun i ↦ Ideal.Quotient.mk I (v i), ?_⟩
  choose c hc using fun i ↦ Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk I (v i))).choose_spec)
  have hdiff : (fun i ↦ (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk I (v i))).choose) - v = (n : O) • c := by
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [hc i, mul_comm]
  rw [← sub_eq_zero, ← map_sub, hdiff, map_smul, show (n : O) • f c = (n : R) • f c from by rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul], smul_card_eq_zero_tensor]

end Helpers

section SigmaEmpty

variable {ℓ : ℕ} [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- If every `v ∈ U` has `D_v ∩ G' ≠ ⊥` (i.e. `U ⊆ Sram` is disjoint from `sigmaEll`) and `χ` is
faithful on `G'` (`Nat.Coprime (#G') ℓ`), then `R ⊗ Y_{H, U} = 0`. -/
theorem placeLattice_chiComponent_subsingleton
    (Sram U : Finset (HeightOneSpectrum (𝓞 F))) (hU : U ⊆ Sram)
    (G' : Subgroup (H ≃ₐ[F] H)) (hdisj : Disjoint U (sigmaEll F H Sram G'))
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (χ : G' →* Oˣ) (hχ_faithful : Function.Injective χ) :
    let R := chiComponent O (H ≃ₐ[F] H) G' χ
    Subsingleton (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] placeLatticeModule F H ∅ U) := by
  classical
  let _ := ‹NumberField.IsTotallyReal F›; let _ := ‹NumberField.IsCMField H›
  let R := chiComponent O (H ≃ₐ[F] H) G' χ; let eY := (Representation.ofMulAction ℤ (H ≃ₐ[F] H) (PlacesAbove F H ∅ U)).asModuleEquiv
  have hsingle : ∀ w : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (U : Set _)),
      (1 : R) ⊗ₜ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] (eY.symm (MonoidAlgebra.single (Sum.inr w) 1)) = 0 := fun w ↦ by
    have hvU : w.1.under (𝓞 F) ∈ U := by simpa only [HeightOneSpectrum.mem_primesAbove_iff, Finset.mem_coe] using w.2
    have hnot : w.1.under (𝓞 F) ∉ sigmaEll F H Sram G' := Finset.disjoint_left.mp hdisj hvU
    simp only [sigmaEll, Finset.mem_filter, hU hvU, true_and, not_forall] at hnot
    obtain ⟨w₀, hw₀_lo, hne⟩ := hnot; obtain ⟨⟨τ, hτmem⟩, hτ1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
    have hlo_w : w.1.asIdeal.LiesOver (w.1.under (𝓞 F)).asIdeal := ⟨rfl⟩
    obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (w.1.under (𝓞 F)).asIdeal w₀.asIdeal w.1.asIdeal (H ≃ₐ[F] H)
    have hτ_act : actPlace τ w.1 = w.1 := by
      have hσ_act : actPlace σ w₀ = w.1 := HeightOneSpectrum.ext (by rw [asIdeal_actPlace]; exact hσ)
      rw [← hσ_act, ← actPlace_mul, mul_comm, actPlace_mul, show actPlace τ w₀ = w₀ from hτmem.1]
    have hfix : (MonoidAlgebra.of ℤ (H ≃ₐ[F] H) τ) • eY.symm (MonoidAlgebra.single (Sum.inr w) 1) = eY.symm (MonoidAlgebra.single (Sum.inr w) 1) := by
      apply eY.injective; rw [Representation.asModuleEquiv_map_smul, MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul,
        eY.apply_symm_apply, Representation.ofMulAction_single, show τ • (Sum.inr w : PlacesAbove F H ∅ U) = Sum.inr (τ • w) from rfl,
        congrArg Sum.inr (Subtype.ext ((val_smul_primesAbove F H U τ w).trans hτ_act))]
    let τ' : G' := ⟨τ, hτmem.2⟩
    have hχ_ne1 : χ τ' ≠ 1 := fun h ↦ hτ1 (Subtype.ext (congrArg (Subtype.val : G' → H ≃ₐ[F] H) (hχ_faithful (h.trans (map_one χ).symm))))
    have hpow : (χ τ') ^ Nat.card G' = 1 := by let _ : Fintype G' := Fintype.ofFinite _; rw [← map_pow, Nat.card_eq_fintype_card, pow_card_eq_one, map_one]
    obtain ⟨u, hu⟩ := isUnit_one_sub_of_coprime_order hpow hG'_coprime hχ_ne1
    have hRτ : algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R (MonoidAlgebra.of ℤ (H ≃ₐ[F] H) τ) = algebraMap O R (χ τ' : O) := by
      rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (MonoidAlgebra O (H ≃ₐ[F] H)) R,
        MonoidAlgebra.algebraMap_def, MonoidAlgebra.of_apply, MonoidAlgebra.mapRingHom_single, map_one]; exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨τ', rfl⟩)
    have hkill : algebraMap O R ((1 : O) - (χ τ' : O)) • ((1 : R) ⊗ₜ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] eY.symm (MonoidAlgebra.single (Sum.inr w) 1)) = 0 := by
      rw [map_sub, map_one, sub_smul, one_smul, sub_eq_zero, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← hRτ,
        ← mul_one (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R _), ← Algebra.smul_def, TensorProduct.smul_tmul, hfix]
    have h1 := congrArg (algebraMap O R (u⁻¹ : Oˣ) • ·) hkill; rwa [smul_zero, smul_smul, ← map_mul, ← hu, Units.inv_mul, map_one, one_smul] at h1
  refine ⟨fun a b ↦ ?_⟩; suffices h0 : ∀ x : R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] placeLatticeModule F H ∅ U, x = 0 by rw [h0 a, h0 b]
  intro x; induction x using TensorProduct.inductionOn with
  | tmul r m =>
    rw [show r ⊗ₜ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] m = r • ((1 : R) ⊗ₜ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] m) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    suffices hm : (1 : R) ⊗ₜ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] m = 0 by rw [hm, smul_zero]
    rw [← eY.symm_apply_apply m]; induction eY m using MonoidAlgebra.induction_linear with
    | zero => simp | add y₁ y₂ h₁ h₂ => rw [map_add, TensorProduct.tmul_add, h₁, h₂, add_zero]
    | single p k =>
      rcases p with ⟨_, hw⟩ | w; · simp [infPlacesAbove] at hw
      rw [show eY.symm (MonoidAlgebra.single (Sum.inr w) k) = k • eY.symm (MonoidAlgebra.single (Sum.inr w) 1) from eY.injective (by simp [MonoidAlgebra.smul_single]), TensorProduct.tmul_smul, hsingle w, smul_zero]
  | add x₁ x₂ h₁ h₂ => rw [h₁, h₂, add_zero]

/-- **DK eq. (62):** when `Σ_ℓ = ∅`, `selmerToRayDualT` induces an `R`-linear isomorphism
`R ⊗ Sel_{Sram}^T(H) ≃ R ⊗ Cl^T(H)^∨`. -/
theorem selmerToRayDualT_chiComponent_bijective_of_sigmaEll_empty
    (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (hSram : IsRamifiedPrimeSet F H Sram)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    [HasEnoughRootsOfUnity O (Monoid.exponent (H ≃ₐ[F] H))]
    (G' : Subgroup (H ≃ₐ[F] H)) (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (χ : G' →* Oˣ) (hχ_faithful : Function.Injective χ)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hSig_empty : sigmaEll F H Sram G' = ∅) :
    let R := chiComponent O (H ≃ₐ[F] H) G' χ
    Function.Bijective ((selmerToRayDualT F H Sram D.T D.hT_cond1).baseChange R) := by
  let G := H ≃ₐ[F] H; let R₀ := minusGroupRing O G (cmConjAut F H); let R := chiComponent O G G' χ
  have hcG' : cmConjAut F H ∈ G' := Ribet.cmConjAut_mem_G' D.hℓ_odd hG'_index; have h2O : IsUnit (2 : O) := Ribet.isUnit_two_of_padicIntAlgebra D.hℓ_odd O
  let _ : Algebra R₀ R := (minusGroupRingToChi hcG' χ hχ_odd).toRingHom.toAlgebra
  have _ : IsScalarTower (MonoidAlgebra ℤ G) R₀ R := IsScalarTower.of_algebraMap_eq fun z ↦ by
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp | add a b ha hb => simp only [map_add, ha, hb]
    | single g n => simp only [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G) (MonoidAlgebra O G) R₀, IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G) (MonoidAlgebra O G) R, MonoidAlgebra.algebraMap_def, MonoidAlgebra.mapRingHom_single]; rfl
  have hST : Disjoint Sram D.T := Finset.disjoint_left.mpr fun v hvS hvT ↦ (hSram v).mp hvS (D.hram v (D.hT_ℓ v hvT))
  have hsurj_R₀ := selmerToRayDualT_baseChange_surjective F H Sram D.T D.hT_cond1 O h2O; have hex_R₀ := exact_placeLatticeToSelmer_selmerToRayDualT F H Sram D.T hST D.hT_cond1 O h2O
  have hcancel : ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module (MonoidAlgebra ℤ G) M] [Module (MonoidAlgebra ℤ G) N] (f : M →ₗ[MonoidAlgebra ℤ G] N) (t : R ⊗[R₀] (R₀ ⊗[MonoidAlgebra ℤ G] M)),
      TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R₀ R R N (((f.baseChange R₀).lTensor R) t) = f.baseChange R (TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R₀ R R M t) := fun f t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul _ u => induction u using TensorProduct.inductionOn with
      | tmul _ _ => rw [LinearMap.lTensor_tmul, LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.baseChange_tmul]
      | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  let eY := TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R₀ R R (placeLatticeModule F H ∅ Sram)
  let eS := TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R₀ R R (SelmerModule F H Sram D.T); let eV := TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R₀ R R (tauCetiRayDualModuleT F H D.T)
  have _ : Subsingleton (R ⊗[MonoidAlgebra ℤ G] placeLatticeModule F H ∅ Sram) :=
    placeLattice_chiComponent_subsingleton F H Sram Sram Finset.Subset.rfl G' (by rw [hSig_empty]; exact Finset.disjoint_empty_right Sram) O hG'_coprime χ hχ_faithful
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
  · have hx' : ((selmerToRayDualT F H Sram D.T D.hT_cond1).baseChange R₀).lTensor R (eS.symm x) = 0 :=
      eV.toEquiv.injective (by change eV _ = eV 0; rw [hcancel, eS.apply_symm_apply, hx, eV.map_zero])
    obtain ⟨y, hy⟩ := (lTensor_exact R hex_R₀ hsurj_R₀ (eS.symm x)).mp hx'
    rw [← eS.apply_symm_apply x, ← hy, hcancel, show eY y = 0 from Subsingleton.elim _ 0, map_zero]
  · obtain ⟨x, hx⟩ := (LinearMap.lTensor_surjective R hsurj_R₀) (eV.symm y); exact ⟨eS x, by rw [← hcancel, hx, eV.apply_symm_apply]⟩

end SigmaEmpty

end Lib.BrumerStark.ClassNumber
