module

public import Lib.BrumerStark.Statement.OddTarget
import Lib.Adelic.Adeles.Basic
import Lib.BrumerStark.RitterWeiss.MinusRing
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Field Localizations and Base-Change Helpers for the Minus Rank (DK Lemma A.4)

Auxiliary results for `MinusRank`: `R = ℤ_ℓ[G]⁻` is reduced, its localizations at minimal primes
are characteristic-zero fields, minus-part vanishing criteria for `K ⊗_{ℤ[G]} M`, and base-change
equivalences along maps with torsion (co)kernels.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.RitterWeiss

variable (ℓ : ℕ) [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

private theorem isReduced_monoidAlgebra_padicInt (G : Type) [CommGroup G] [Finite G] :
    IsReduced (MonoidAlgebra ℤ_[ℓ] G) := by
  let K := FractionRing ℤ_[ℓ]
  let Kbar := AlgebraicClosure K
  have hOK : Function.Injective (algebraMap ℤ_[ℓ] K) := IsFractionRing.injective ℤ_[ℓ] K
  have hOKbar : Function.Injective ((algebraMap K Kbar).comp (algebraMap ℤ_[ℓ] K)) :=
    (algebraMap K Kbar).injective.comp hOK
  have : CharZero Kbar :=
    ⟨fun m n h ↦ CharZero.cast_injective <| hOKbar <| by simpa using h⟩
  let := Fintype.ofFinite G
  have hexp : Monoid.exponent G ∣ Fintype.card G :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun _ ↦ pow_card_eq_one
  have hne0 : Monoid.exponent G ≠ 0 := fun h0 ↦ Fintype.card_ne_zero (zero_dvd_iff.mp (h0 ▸ hexp))
  have : NeZero ((Monoid.exponent G : ℕ) : Kbar) := ⟨Nat.cast_ne_zero.mpr hne0⟩
  have : HasEnoughRootsOfUnity Kbar (Monoid.exponent G) := inferInstance
  let j := MonoidAlgebra.mapRingHom G ((algebraMap K Kbar).comp (algebraMap ℤ_[ℓ] K))
  have hj : Function.Injective j := by
    intro a b hab
    refine MonoidAlgebra.ext (Finsupp.ext fun g ↦ hOKbar ?_)
    simpa [j] using congrArg (fun z : MonoidAlgebra Kbar G ↦ z.coeff g) hab
  refine ⟨fun x ⟨k, hk⟩ ↦ ?_⟩
  have h1 : (Set.jointEval (Set.univ : Set (G →* Kbarˣ)) (j x)) ^ k = 0 := by
    rw [← map_pow, ← map_pow, hk, map_zero, map_zero]
  exact hj (Set.jointEval_injective (by simpa using IsReduced.eq_zero _ ⟨k, h1⟩))

private theorem isReduced_ellMinusGroupRing (hℓ_odd : ℓ ≠ 2) :
    IsReduced (ellMinusGroupRing F H ℓ) := by
  let c := cmConjAut F H
  let I : Ideal (MonoidAlgebra ℤ_[ℓ] (H ≃ₐ[F] H)) :=
    Ideal.span {MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ_[ℓ]) + MonoidAlgebra.single c 1}
  have hred : IsReduced (MonoidAlgebra ℤ_[ℓ] (H ≃ₐ[F] H)) := isReduced_monoidAlgebra_padicInt ℓ _
  refine ⟨fun x ⟨k, hk⟩ ↦ ?_⟩
  rcases k with _ | k
  · rw [pow_zero] at hk
    have : Subsingleton (ellMinusGroupRing F H ℓ) := subsingleton_of_zero_eq_one hk.symm
    exact Subsingleton.elim x 0
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hk
    obtain ⟨a, ha⟩ := hk
    let m : MonoidAlgebra ℤ_[ℓ] (H ≃ₐ[F] H) :=
      MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ_[ℓ]) - MonoidAlgebra.single c 1
    have hm_mul : m * (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ_[ℓ]) +
        MonoidAlgebra.single c 1) = 0 := by
      have hc2 : c * c = 1 := cmConjAut_mul_self F H
      have h : m * (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ_[ℓ]) +
          MonoidAlgebra.single c 1) =
          MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ_[ℓ]) -
            MonoidAlgebra.single (c * c) 1 := by
        simp only [m, mul_add, sub_mul, MonoidAlgebra.single_mul_single, one_mul, mul_one]
        abel
      rw [h, hc2, sub_self]
    have hmy_pow : (m * y) ^ (k + 1) = 0 := by
      rw [mul_pow, ha, pow_succ, mul_assoc, ← mul_assoc m, hm_mul, zero_mul, mul_zero]
    have hmy : m * y = 0 := IsReduced.eq_zero _ ⟨k + 1, hmy_pow⟩
    have hmk : Ideal.Quotient.mk I m = (2 : ellMinusGroupRing F H ℓ) := by
      have hadd : Ideal.Quotient.mk I (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ_[ℓ]) +
          MonoidAlgebra.single c 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      have h1 : Ideal.Quotient.mk I (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ_[ℓ])) = 1 :=
        map_one (Ideal.Quotient.mk I)
      have hc_eq : Ideal.Quotient.mk I (MonoidAlgebra.single c (1 : ℤ_[ℓ])) = -1 := by
        rw [map_add, h1] at hadd; exact eq_neg_of_add_eq_zero_right hadd
      change Ideal.Quotient.mk I (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ_[ℓ]) -
        MonoidAlgebra.single c 1) = 2
      rw [map_sub, h1, hc_eq, sub_neg_eq_add, one_add_one_eq_two]
    have h2x : (2 : ellMinusGroupRing F H ℓ) * Ideal.Quotient.mk I y = 0 := by
      rw [← hmk, ← map_mul, hmy, map_zero]
    exact (isUnit_two_ellMinusGroupRing ℓ F H hℓ_odd).mul_right_eq_zero.mp h2x

/-- Every minimal prime localization of `R = ℤ_ℓ[G]⁻` (`ℓ ≠ 2`) is a field of characteristic zero. -/
theorem isField_charZero_localization_minimalPrime (hℓ_odd : ℓ ≠ 2)
    (𝔭 : PrimeSpectrum (ellMinusGroupRing F H ℓ))
    (hmin : 𝔭.asIdeal ∈ minimalPrimes (ellMinusGroupRing F H ℓ)) :
    IsField (Localization.AtPrime 𝔭.asIdeal) ∧ CharZero (Localization.AtPrime 𝔭.asIdeal) := by
  have : 𝔭.asIdeal.IsPrime := 𝔭.isPrime
  have : IsReduced (ellMinusGroupRing F H ℓ) := isReduced_ellMinusGroupRing ℓ F H hℓ_odd
  have : Ring.KrullDimLE 0 (Localization.AtPrime 𝔭.asIdeal) :=
    .of_isLocalization 𝔭.asIdeal hmin _
  refine ⟨Ring.KrullDimLE.isField_of_isReduced, ⟨fun m n hmn ↦ ?_⟩⟩
  have : Module.Free ℤ_[ℓ] (ellMinusGroupRing F H ℓ) :=
    free_padicInt_ellMinusGroupRing ℓ F H hℓ_odd
  have hdiff : ((m : ℤ) - (n : ℤ) : Localization.AtPrime 𝔭.asIdeal) = 0 :=
    sub_eq_zero.mpr (by simpa using hmn)
  have hmap : algebraMap (ellMinusGroupRing F H ℓ) (Localization.AtPrime 𝔭.asIdeal)
      (((m : ℤ) - (n : ℤ) : ℤ) : ellMinusGroupRing F H ℓ) = 0 := by simpa using hdiff
  rw [IsLocalization.map_eq_zero_iff 𝔭.asIdeal.primeCompl] at hmap
  obtain ⟨s, hs⟩ := hmap
  have hs0 : (s : ellMinusGroupRing F H ℓ) ≠ 0 := fun h0 ↦ s.2 (h0 ▸ 𝔭.asIdeal.zero_mem)
  have hsmul : (((m : ℤ) - (n : ℤ) : ℤ) : ℤ_[ℓ]) • (s : ellMinusGroupRing F H ℓ) = 0 := by
    rw [Algebra.smul_def, mul_comm]; simpa using hs
  rcases smul_eq_zero.mp hsmul with hzero | hs0'
  · exact Int.ofNat.inj (sub_eq_zero.mp (Int.cast_injective hzero))
  · exact absurd hs0' hs0

lemma subsingleton_tensor_of_cmConjAut_torsion
    (K : Type) [Field K] [CharZero K] [Algebra (ellMinusGroupRing F H ℓ) K]
    [Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) K]
    [IsScalarTower (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ) K]
    {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) M]
    (hM : ∀ m : M, ∃ n : ℕ, n ≠ 0 ∧
      n • (m - MonoidAlgebra.single (cmConjAut F H) (1 : ℤ) • m) = 0) :
    Subsingleton (K ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] M) := by
  have hcK : algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) K
      (MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) = -1 := by
    rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H))
      (ellMinusGroupRing F H ℓ) K, algebraMap_cmConjAut_ellMinusGroupRing, map_neg, map_one]
  refine ⟨fun x y ↦ ?_⟩
  suffices h0 : ∀ z : K ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] M, z = 0 by rw [h0 x, h0 y]
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul k m =>
    obtain ⟨n, hn, hnm⟩ := hM m
    have hcm : k ⊗ₜ[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
        (MonoidAlgebra.single (cmConjAut F H) (1 : ℤ) • m) =
        -(k ⊗ₜ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] m) := by
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, hcK, neg_one_mul, TensorProduct.neg_tmul]
    have hsub : (2 : ℕ) • (k ⊗ₜ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] m) =
        k ⊗ₜ[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
          (m - MonoidAlgebra.single (cmConjAut F H) (1 : ℤ) • m) := by
      rw [TensorProduct.tmul_sub, hcm, sub_neg_eq_add, two_nsmul]
    have hkill : ((n * 2 : ℕ) : K) • (k ⊗ₜ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] m) = 0 := by
      rw [Nat.cast_smul_eq_nsmul, mul_smul, hsub, ← TensorProduct.tmul_smul, hnm,
        TensorProduct.tmul_zero]
    exact (smul_eq_zero.mp hkill).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hn two_ne_zero))
  | add a b ha hb => rw [ha, hb, add_zero]

noncomputable def linearEquiv_baseChange_of_finiteCokernel
    (K : Type) [Field K] [CharZero K] {R A B : Type*} [CommRing R] [Algebra R K]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (hf : Function.Injective f)
    {m : ℕ} (hm0 : m ≠ 0) (hm : ∀ b : B, m • b ∈ LinearMap.range f) :
    (K ⊗[R] A) ≃ₗ[K] (K ⊗[R] B) := by
  let gFun : B → A := fun b ↦ (hm b).choose
  let g : B →ₗ[R] A :=
    { toFun := gFun
      map_add' := fun b₁ b₂ ↦ hf (by
        rw [map_add, (hm (b₁ + b₂)).choose_spec, (hm b₁).choose_spec, (hm b₂).choose_spec,
          smul_add])
      map_smul' := fun r b ↦ hf (by
        rw [map_smul, (hm (r • b)).choose_spec, (hm b).choose_spec, smul_comm]; rfl) }
  have hfg : ∀ b, f (g b) = m • b := fun b ↦ (hm b).choose_spec
  have hgf : ∀ a, g (f a) = m • a := fun a ↦ hf (by rw [hfg, map_nsmul])
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  refine LinearEquiv.ofLinearMap (f.baseChange K) ((m : K)⁻¹ • g.baseChange K) ?_ ?_
  · apply LinearMap.restrictScalars_injective R
    apply TensorProduct.ext
    apply LinearMap.ext₂
    intro k b
    change (f.baseChange K) (((m : K)⁻¹ • g.baseChange K) (k ⊗ₜ[R] b)) = k ⊗ₜ[R] b
    simp only [LinearMap.smul_apply, LinearMap.baseChange_tmul, map_smul, hfg,
      TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hmK,
      one_smul]
  · apply LinearMap.restrictScalars_injective R
    apply TensorProduct.ext
    apply LinearMap.ext₂
    intro k a
    change ((m : K)⁻¹ • g.baseChange K) ((f.baseChange K) (k ⊗ₜ[R] a)) = k ⊗ₜ[R] a
    simp only [LinearMap.smul_apply, LinearMap.baseChange_tmul, hgf,
      TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hmK,
      one_smul]

noncomputable def linearEquiv_baseChange_of_exact_subsingleton
    {R A B C : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (K : Type*) [CommRing K] [Algebra R K]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hA : Subsingleton (K ⊗[R] A)) :
    (K ⊗[R] B) ≃ₗ[K] (K ⊗[R] C) := by
  have hex := lTensor_exact K hfg hg
  refine LinearEquiv.ofBijective (g.baseChange K) ⟨?_, LinearMap.lTensor_surjective K hg⟩
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := (hex x).mp hx
  rw [Subsingleton.elim y 0, map_zero]
  exact Submodule.zero_mem ⊥

lemma finrank_exact4 {K A B C D : Type*} [Field K]
    [AddCommGroup A] [Module K A] [Module.Finite K A]
    [AddCommGroup B] [Module K B] [Module.Finite K B]
    [AddCommGroup C] [Module K C] [Module.Finite K C]
    [AddCommGroup D] [Module K D] [Module.Finite K D]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C) (h : C →ₗ[K] D)
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hgh : Function.Exact g h) (hh : Function.Surjective h) :
    Module.finrank K B + Module.finrank K D = Module.finrank K A + Module.finrank K C := by
  have h1 := (LinearMap.ker g).finrank_quotient_add_finrank
  have h2 := (LinearMap.ker h).finrank_quotient_add_finrank
  have hkf : LinearMap.ker g = LinearMap.range f := Submodule.ext hfg
  have hkg : LinearMap.ker h = LinearMap.range g := Submodule.ext hgh
  rw [LinearEquiv.finrank_eq g.quotKerEquivRange, hkf, f.finrank_range_of_inj hf] at h1
  rw [LinearEquiv.finrank_eq h.quotKerEquivRange, LinearMap.range_eq_top.mpr hh,
    finrank_top, hkg] at h2
  omega

lemma finite_asModule_of_V {G : Type} [Group G] (M : Rep ℤ G) [h : Module.Finite ℤ M.V] :
    Module.Finite (MonoidAlgebra ℤ G) M.ρ.asModule := by
  have hfg : AddGroup.FG M.V := by
    convert (@Module.Finite.iff_addGroup_fg M.V _).mp (by convert h; exact Subsingleton.elim _ _)
  have : Module.Finite ℤ M.ρ.asModule := Module.Finite.iff_addGroup_fg.mpr
    (AddGroup.fg_of_surjective (f := M.ρ.asModuleEquiv.symm.toAddMonoidHom)
      M.ρ.asModuleEquiv.symm.surjective)
  exact Module.Finite.of_restrictScalars_finite ℤ (MonoidAlgebra ℤ G) M.ρ.asModule

/-- `R ⊗_{ℤ[G]} ℤ` vanishes for `R = ℤ_ℓ[G]⁻` and the trivial `G`-module `ℤ`: complex conjugation
acts by `1` on `ℤ` and by `-1` on `R`, and `2` is a unit of `R`. -/
lemma subsingleton_ellMinusGroupRing_tensor_trivial (hℓ_odd : ℓ ≠ 2) :
    Subsingleton (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
      (Rep.trivial ℤ (H ≃ₐ[F] H) ℤ).ρ.asModule) := by
  let G := H ≃ₐ[F] H
  let ZG := MonoidAlgebra ℤ G
  let R := ellMinusGroupRing F H ℓ
  refine ⟨fun x y ↦ ?_⟩
  suffices h0 : ∀ z : R ⊗[ZG] (Rep.trivial ℤ G ℤ).ρ.asModule, z = 0 by rw [h0 x, h0 y]
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul r m =>
    have hcm : MonoidAlgebra.single (cmConjAut F H) (1 : ℤ) • m = m := by
      apply (Rep.trivial ℤ G ℤ).ρ.asModuleEquiv.injective
      rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one]; rfl
    have hsm : r ⊗ₜ[ZG] m = -(r ⊗ₜ[ZG] m) := by
      conv_lhs => rw [← hcm, ← TensorProduct.smul_tmul, Algebra.smul_def,
        algebraMap_cmConjAut_ellMinusGroupRing, neg_one_mul, TensorProduct.neg_tmul]
    have h2r : (2 : R) • (r ⊗ₜ[ZG] m) = 0 := by
      rw [← Nat.cast_ofNat (R := R), Nat.cast_smul_eq_nsmul, two_nsmul]
      nth_rw 2 [hsm]; exact add_neg_cancel _
    have hu := isUnit_two_ellMinusGroupRing ℓ F H hℓ_odd
    calc r ⊗ₜ[ZG] m = (hu.unit⁻¹ * hu.unit : R) • (r ⊗ₜ[ZG] m) := by simp
      _ = hu.unit⁻¹ • ((2 : R) • (r ⊗ₜ[ZG] m)) := by rw [← smul_smul]; rfl
      _ = 0 := by rw [h2r, smul_zero]
  | add a b ha hb => rw [ha, hb, add_zero]

/-- `K ⊗_{ℤ[G]} ℤ[S_∞(H)]` vanishes for a characteristic-zero field `K` over `R = ℤ_ℓ[G]⁻`: complex
conjugation fixes every infinite place of the CM field `H`. -/
lemma subsingleton_tensor_ofMulAction_infPlacesAbove
    (K : Type) [Field K] [CharZero K] [Algebra (ellMinusGroupRing F H ℓ) K]
    [Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) K]
    [IsScalarTower (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ) K] :
    Subsingleton (K ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
      (Rep.ofMulAction ℤ (H ≃ₐ[F] H) ↥(infPlacesAbove F H Finset.univ)).ρ.asModule) := by
  let G := H ≃ₐ[F] H
  let InfH := ↥(infPlacesAbove F H Finset.univ)
  let PermInf := Rep.ofMulAction ℤ G InfH
  refine subsingleton_tensor_of_cmConjAut_torsion ℓ F H K fun m ↦ ⟨1, one_ne_zero, ?_⟩
  rw [one_smul, sub_eq_zero, eq_comm]
  apply PermInf.ρ.asModuleEquiv.injective
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one]
  change PermInf.ρ (cmConjAut F H) (PermInf.ρ.asModuleEquiv m) = PermInf.ρ.asModuleEquiv m
  generalize PermInf.ρ.asModuleEquiv m = y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]
  | single w r =>
    rw [Representation.ofMulAction_single]
    congr 1; apply Subtype.ext; apply InfinitePlace.ext; intro x
    have hinv : (cmConjAut F H)⁻¹ = cmConjAut F H :=
      inv_eq_iff_mul_eq_one.mpr (cmConjAut_mul_self F H)
    change w.1 ((cmConjAut F H)⁻¹ x) = w.1 x
    rw [hinv]
    exact NumberField.IsCMField.infinitePlace_complexConj H w.1 x

end Lib.BrumerStark.RitterWeiss
