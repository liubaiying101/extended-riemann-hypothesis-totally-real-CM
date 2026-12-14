module

public import Lib.BrumerStark.Statement.DyadicTarget
import Lib.BrumerStark.DyadicEq.Coinvariants
import Lib.BrumerStark.DyadicEq.EqualityRam
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.TypeStar

/-!
# Annihilation Lift and Deduction of `DyadicEqualityProp` (BS2 Lemma 1.3, Lemma 2.4(1), Thm 1.4)

Lifts the Fitting equality `Fitt_{R_hi}(R_hi ⊗ ∇) = (θ)` from `EqualityRam.lean` to annihilation of
the `2`-primary part of `Cl_S^T(H)` (`DyadicAnnihilationProp`):

1. **BS2 Lemma 1.3** (`annihilates_of_mem_fittingIdeal_hi`): if `θ ∈ Fitt_{R_hi}(R_hi ⊗_{R_2} N)`
   and `θ̃ ∈ R_2` lifts `θ`, then `(τ - 1) · θ̃` annihilates `N`.
2. **BS2 Thm 1.4 + Lemma 2.4(1)** (`annihilates_twoMinus_rayClassSModule`): since
   `(τ - 1) Θ_{S,T} = 2^g (τ - 1) θ̃ = 2^{g-1} · 2(τ - 1) θ̃` in `R_2` (`1 < g` by `D.hF`) and `2`
   kills `ker(Cl_S^T(H)_{2,-} → ∇_{2,-})`, `(τ - 1) Θ_{S,T}` annihilates `Cl_S^T(H)_{2,-}`.
3. Multiplying by `1 - c` kills `Cl_S^T(H)[2^∞]` and matches the explicit product formula of
   `DyadicAnnihilationProp`, proving `Lib.BrumerStark.dyadicEquality : DyadicEqualityProp`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark

namespace DyadicEq

section LiftAnnihilation

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- **BS2 Lemma 1.3** (`L125–130`): for any finite `R_2`-module `N`, if
`θ ∈ Fitt_{R_hi}(R_hi ⊗_{R_2} N)` and `θLift : R_2` maps to `θ` in `R_hi = R_2 / Ann(τ - 1)`, then
`(τ - 1) * θLift` annihilates `N`. -/
theorem annihilates_of_mem_fittingIdeal_hi (D : DyadicData F H)
    {N : Type*} [AddCommGroup N] [Module (twoMinusGroupRing F H) N]
    [Module.Finite (twoMinusGroupRing F H) N]
    {θLift : twoMinusGroupRing F H}
    (hmem : Ideal.Quotient.mk
        (annihilatorIdeal (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (twoMinusGroupRing F H)
          (MonoidAlgebra.single D.τ (1 : ℤ) - 1))) θLift ∈
      TauCeti.fittingIdeal (dyadicHiRing F H D.τ)
        (dyadicHiRing F H D.τ ⊗[twoMinusGroupRing F H] N) 0) :
    ∀ z : N,
      (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (twoMinusGroupRing F H)
        (MonoidAlgebra.single D.τ (1 : ℤ) - 1) * θLift) • z = 0 := by
  intro z
  let R₂ := twoMinusGroupRing F H
  let t : R₂ := algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R₂ (MonoidAlgebra.single D.τ (1 : ℤ) - 1)
  let I : Ideal R₂ := annihilatorIdeal t
  let Rhi := dyadicHiRing F H D.τ
  have hθ_ann : Ideal.Quotient.mk I θLift ∈ Module.annihilator Rhi (Rhi ⊗[R₂] N) :=
    TauCeti.fittingIdeal_zero_le_annihilator hmem
  have htmul : Ideal.Quotient.mk I θLift ⊗ₜ[R₂] z = (0 : Rhi ⊗[R₂] N) := by
    have h0 := Module.mem_annihilator.mp hθ_ann ((1 : Rhi) ⊗ₜ[R₂] z)
    simpa [TensorProduct.smul_tmul'] using h0
  let φ : R₂ →ₗ[R₂] (N →ₗ[R₂] N) :=
    { toFun := fun r ↦ (t * r) • LinearMap.id
      map_add' := fun r₁ r₂ ↦ by simp [mul_add, add_smul]
      map_smul' := fun c r ↦ by
        ext n
        simp [mul_left_comm, smul_smul] }
  have hker : I ≤ LinearMap.ker φ := by
    intro r hr
    rw [LinearMap.mem_ker]
    have htr : t * r = 0 := hr
    simp [φ, htr]
  let Φ : Rhi ⊗[R₂] N →ₗ[R₂] N := TensorProduct.lift (I.liftQ φ hker)
  have hΦ := congrArg Φ htmul
  rw [TensorProduct.lift.tmul] at hΦ
  change (I.liftQ φ hker (Submodule.Quotient.mk θLift)) z = Φ 0 at hΦ
  rw [Submodule.liftQ_apply] at hΦ
  simpa [Φ, φ, t] using hΦ

/-- **BS2 Thm 1.4 (`L136–139`)**: `(τ - 1) Θ_{S,T}` annihilates `Cl_S^T(H)_{2,-}`. -/
theorem annihilates_twoMinus_rayClassSModule (D : DyadicData F H)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (hΘ : IsStickelbergerSharpT F H D.S D.T Θ_sharp)
    (RW : RitterWeissDatum₂ F H D.S D.T)
    (θ : dyadicHiRing F H D.τ)
    (hθ_eq : (2 : dyadicHiRing F H D.τ) ^ Module.finrank ℚ F * θ =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ)
        (groupRingInvolution ℤ (H ≃ₐ[F] H) Θ_sharp))
    (hθ_le : ∀ x : dyadicHiRing F H D.τ,
      MemFittingIdealZero (dyadicHiRing F H D.τ)
        (dyadicHiRing F H D.τ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla) x →
      x ∈ Ideal.span {θ}) :
    ∀ x : twoMinusGroupRing F H ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] rayClassSModule F H D.S D.T,
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (twoMinusGroupRing F H)
        ((MonoidAlgebra.single D.τ (1 : ℤ) - 1) *
          groupRingInvolution ℤ (H ≃ₐ[F] H) Θ_sharp) • x = 0 := by
  intro x
  let ZG := MonoidAlgebra ℤ (H ≃ₐ[F] H)
  let R₂ := twoMinusGroupRing F H
  let Rhi := dyadicHiRing F H D.τ
  let t : R₂ := algebraMap ZG R₂ (MonoidAlgebra.single D.τ (1 : ℤ) - 1)
  let I : Ideal R₂ := annihilatorIdeal t
  let Θ : ZG := groupRingInvolution ℤ (H ≃ₐ[F] H) Θ_sharp
  have : Module.Finite ZG RW.Nabla := RW.finite
  have hfit_eq := fittingIdeal_hi_eq_span_theta D Θ_sharp hΘ RW θ hθ_eq hθ_le
  have hθ_fit : θ ∈ TauCeti.fittingIdeal Rhi (Rhi ⊗[ZG] RW.Nabla) 0 := by
    rw [hfit_eq]
    exact Ideal.subset_span rfl
  let e : Rhi ⊗[R₂] (R₂ ⊗[ZG] RW.Nabla) ≃ₗ[Rhi] Rhi ⊗[ZG] RW.Nabla :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange ZG R₂ Rhi Rhi RW.Nabla
  have hθ_fit' : θ ∈ TauCeti.fittingIdeal Rhi (Rhi ⊗[R₂] (R₂ ⊗[ZG] RW.Nabla)) 0 := by
    rwa [TauCeti.fittingIdeal_congr e 0]
  obtain ⟨θLift, hθLift⟩ := Ideal.Quotient.mk_surjective θ
  have hθ_ann : ∀ z : R₂ ⊗[ZG] RW.Nabla, (t * θLift) • z = 0 :=
    annihilates_of_mem_fittingIdeal_hi D (hθLift.symm ▸ hθ_fit')
  have hker : (RW.incl.baseChange R₂) ((t * θLift) • x) = 0 := by
    rw [LinearMap.map_smul, hθ_ann]
  have htwo : (2 : R₂) • ((t * θLift) • x) = 0 :=
    two_smul_ker_baseChange_twoMinus D.S_nonempty RW.incl_injective RW.proj_surjective RW.exact hker
  have hdiff_mk : Ideal.Quotient.mk I
      ((2 : R₂) ^ Module.finrank ℚ F * θLift - algebraMap ZG R₂ Θ) = 0 := by
    change algebraMap R₂ Rhi _ = 0
    rw [map_sub, map_mul, map_pow, map_ofNat, ← IsScalarTower.algebraMap_apply ZG R₂ Rhi]
    change (2 : Rhi) ^ Module.finrank ℚ F * Ideal.Quotient.mk I θLift - algebraMap ZG Rhi Θ = 0
    rw [hθLift, hθ_eq, sub_self]
  have hdiff_mem : (2 : R₂) ^ Module.finrank ℚ F * θLift - algebraMap ZG R₂ Θ ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp hdiff_mk
  have ht_eq : t * algebraMap ZG R₂ Θ = t * ((2 : R₂) ^ Module.finrank ℚ F * θLift) := by
    have h0 : t * ((2 : R₂) ^ Module.finrank ℚ F * θLift - algebraMap ZG R₂ Θ) = 0 := hdiff_mem
    rw [mul_sub, sub_eq_zero] at h0
    exact h0.symm
  have hg : 1 ≤ Module.finrank ℚ F := Nat.le_of_lt D.hF
  have hpow : (2 : R₂) ^ Module.finrank ℚ F = (2 : R₂) ^ (Module.finrank ℚ F - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hg, pow_succ]
  rw [map_mul]
  change (t * algebraMap ZG R₂ Θ) • x = 0
  rw [ht_eq, hpow]
  calc
    (t * ((2 : R₂) ^ (Module.finrank ℚ F - 1) * 2 * θLift)) • x
        = ((2 : R₂) ^ (Module.finrank ℚ F - 1) * ((2 : R₂) * (t * θLift))) • x := by ring_nf
    _ = (2 : R₂) ^ (Module.finrank ℚ F - 1) • (((2 : R₂) * (t * θLift)) • x) := mul_smul _ _ _
    _ = (2 : R₂) ^ (Module.finrank ℚ F - 1) • ((2 : R₂) • ((t * θLift) • x)) := by
        rw [mul_smul]
    _ = 0 := by rw [htwo, smul_zero]

/-- Explicit coefficient expansion of `(1 - c)(τ - 1) Θ_{S,T}` in `ℤ[Gal(H/F)]`. -/
theorem oneSubConj_mul_tauSubOne_mul_involution (D : DyadicData F H)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)) :
    (1 - MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) *
        (MonoidAlgebra.single D.τ (1 : ℤ) - 1) *
        groupRingInvolution ℤ (H ≃ₐ[F] H) Θ_sharp =
      ∑ σ : H ≃ₐ[F] H, MonoidAlgebra.single σ⁻¹
        (Θ_sharp.coeff (σ * D.τ) - Θ_sharp.coeff σ -
          Θ_sharp.coeff (σ * (D.τ * cmConjAut F H)) +
          Θ_sharp.coeff (σ * cmConjAut F H)) := by
  let c := cmConjAut F H
  have hΘ : groupRingInvolution ℤ (H ≃ₐ[F] H) Θ_sharp =
      ∑ g : H ≃ₐ[F] H, MonoidAlgebra.single g⁻¹ (Θ_sharp.coeff g) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single Θ_sharp]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), map_sum]
    simp [groupRingInvolution_single]
  have hmul : ∀ a : H ≃ₐ[F] H,
      MonoidAlgebra.single a (1 : ℤ) * groupRingInvolution ℤ (H ≃ₐ[F] H) Θ_sharp =
        ∑ σ : H ≃ₐ[F] H, MonoidAlgebra.single σ⁻¹ (Θ_sharp.coeff (σ * a)) := by
    intro a
    rw [hΘ, Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.mulRight a) _ _ fun σ ↦ ?_).symm
    simp [MonoidAlgebra.single_mul_single, mul_inv_rev]
  have h1 : (1 - MonoidAlgebra.single c (1 : ℤ)) * (MonoidAlgebra.single D.τ (1 : ℤ) - 1) =
      MonoidAlgebra.single D.τ (1 : ℤ) - MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ) -
        MonoidAlgebra.single (D.τ * c) (1 : ℤ) + MonoidAlgebra.single c (1 : ℤ) := by
    simp only [MonoidAlgebra.one_def, mul_sub, sub_mul, one_mul, mul_one,
      MonoidAlgebra.single_mul_single, mul_comm c D.τ]
    abel
  rw [h1, add_mul, sub_mul, sub_mul, hmul D.τ, hmul 1, hmul (D.τ * c), hmul c]
  simp only [mul_one, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [MonoidAlgebra.single_add, MonoidAlgebra.single_sub]
  rfl

/-- Translating `MonoidAlgebra ℤ G` action on `rayClassSModule` to a finite product of `rayClassAutS`
powers in `RayClassGroupS`. -/
theorem smul_rayClassSModule_eq_ofMul_prod (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (e : (H ≃ₐ[F] H) → ℤ) (y : RayClassGroupS F H S T) :
    ((rayClassSRep F H S T).asModuleEquiv
        ((∑ σ : H ≃ₐ[F] H, MonoidAlgebra.single σ⁻¹ (e σ)) •
          (rayClassSRep F H S T).asModuleEquiv.symm (Additive.ofMul y))).toMul =
      ∏ σ : H ≃ₐ[F] H, rayClassAutS F H S T σ⁻¹ y ^ e σ := by
  let _ := ‹NumberField.IsTotallyReal F›
  let _ := ‹NumberField.IsCMField H›
  rw [Finset.sum_smul, map_sum, toMul_sum]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply,
    Representation.asAlgebraHom_single, LinearMap.smul_apply]
  rfl

end LiftAnnihilation

end DyadicEq

/-- **Main `T-DYEQ` theorem (`DyadicEqualityFor`)**: given dyadic Ritter–Weiss data
(`RitterWeissProp₂`), the Fitting inclusion on `R_hi` (`DyadicFittingHiFor C`) implies dyadic
annihilation of `Cl_S^T(H)[2^∞]` (`DyadicAnnihilationFor C`). -/
theorem dyadicEqualityFor (C : BaseFieldClass) : DyadicEqualityFor C := by
  intro hRW hFit F H _ _ _ _ _ _ _ _ hC D Θ_sharp hΘ y hy
  obtain ⟨RW⟩ := hRW F H D.S D.T D.hST (fun v hvS _ ↦ D.hS_ram v hvS)
    (fun v hvT ↦ D.hS_ram v (Finset.disjoint_right.mp D.hST hvT)) D.hT_cond1 D.S_nonempty
  obtain ⟨θ, hθ_eq, hθ_le⟩ := hFit F H hC D Θ_sharp hΘ RW
  have hann := DyadicEq.annihilates_twoMinus_rayClassSModule D Θ_sharp hΘ RW θ hθ_eq hθ_le
  let ZG := MonoidAlgebra ℤ (H ≃ₐ[F] H)
  let R₂ := twoMinusGroupRing F H
  let yMod : rayClassSModule F H D.S D.T :=
    (rayClassSRep F H D.S D.T).asModuleEquiv.symm (Additive.ofMul y)
  let a : ZG := (MonoidAlgebra.single D.τ (1 : ℤ) - 1) * groupRingInvolution ℤ (H ≃ₐ[F] H) Θ_sharp
  let z : rayClassSModule F H D.S D.T := a • yMod
  have htmul : (1 : R₂) ⊗ₜ[ZG] z = 0 := by
    have h0 := hann ((1 : R₂) ⊗ₜ[ZG] yMod)
    change algebraMap ZG R₂ a • ((1 : R₂) ⊗ₜ[ZG] yMod) = 0 at h0
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← mul_one (algebraMap ZG R₂ a),
      ← Algebra.smul_def, TensorProduct.smul_tmul] at h0
    exact h0
  let y' : RayClassGroupS F H D.S D.T := ((rayClassSRep F H D.S D.T).asModuleEquiv z).toMul
  have hy' : ∃ k : ℕ, y' ^ (2 ^ k) = 1 := by
    obtain ⟨k, hk⟩ := hy
    refine ⟨k, ?_⟩
    have hyMod : (2 ^ k) • yMod = 0 := by
      apply (rayClassSRep F H D.S D.T).asModuleEquiv.injective
      rw [map_nsmul, map_zero]
      change (2 ^ k) • Additive.ofMul y = 0
      rw [← ofMul_pow, hk, ofMul_one]
    have hz : (2 ^ k) • z = 0 := by
      dsimp [z]
      rw [smul_comm, hyMod, smul_zero]
    have h0 := congrArg (fun u ↦ ((rayClassSRep F H D.S D.T).asModuleEquiv u).toMul) hz
    rw [map_nsmul, toMul_nsmul, map_zero, toMul_zero] at h0
    exact h0
  have hz_eq : (rayClassSRep F H D.S D.T).asModuleEquiv.symm (Additive.ofMul y') = z :=
    (rayClassSRep F H D.S D.T).asModuleEquiv.symm_apply_apply z
  obtain ⟨w, hw⟩ := DyadicEq.mem_range_one_add_conj_of_tmul_eq_zero D.S D.T hy' (hz_eq.symm ▸ htmul)
  let wMod : rayClassSModule F H D.S D.T :=
    (rayClassSRep F H D.S D.T).asModuleEquiv.symm (Additive.ofMul w)
  have hz_w : z = (1 + MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) • wMod := by
    apply (rayClassSRep F H D.S D.T).asModuleEquiv.injective
    apply Additive.toMul.injective
    change y' = _
    rw [← hw, add_smul, one_smul, map_add, toMul_add, LinearEquiv.apply_symm_apply,
      Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, LinearMap.smul_apply,
      one_smul, LinearEquiv.apply_symm_apply]
    rfl
  have hkill : (1 - MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) • z = 0 := by
    rw [hz_w, ← mul_smul]
    have hsq : (1 - MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) *
        (1 + MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) = 0 := by
      rw [mul_add, sub_mul, sub_mul, one_mul, mul_one, MonoidAlgebra.single_mul_single,
        cmConjAut_mul_self]
      simp [MonoidAlgebra.one_def]
    rw [hsq, zero_smul]
  have hprod_smul :
      (∑ σ : H ≃ₐ[F] H, MonoidAlgebra.single σ⁻¹
        (Θ_sharp.coeff (σ * D.τ) - Θ_sharp.coeff σ -
          Θ_sharp.coeff (σ * (D.τ * cmConjAut F H)) +
          Θ_sharp.coeff (σ * cmConjAut F H))) • yMod = 0 := by
    rw [← DyadicEq.oneSubConj_mul_tauSubOne_mul_involution D Θ_sharp, mul_assoc, mul_smul]
    exact hkill
  have hres := congrArg (fun u ↦ ((rayClassSRep F H D.S D.T).asModuleEquiv u).toMul) hprod_smul
  rw [DyadicEq.smul_rayClassSModule_eq_ofMul_prod, map_zero, toMul_zero] at hres
  exact hres

/-- **Main `T-DYEQ` theorem (`DyadicEqualityProp`)**: given dyadic Ritter–Weiss data
(`RitterWeissProp₂`), the Fitting inclusion on `R_hi` (`DyadicFittingHiProp`) implies dyadic
annihilation of `Cl_S^T(H)[2^∞]` (`DyadicAnnihilationProp`). -/
theorem dyadicEquality : DyadicEqualityProp :=
  dyadicEqualityFor_all_iff.mp (dyadicEqualityFor .all)

end Lib.BrumerStark
