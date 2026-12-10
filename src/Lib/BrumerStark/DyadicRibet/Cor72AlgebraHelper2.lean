module

public import Lib.BrumerStark.DyadicRibet.Cor72AlgebraHelper1
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# Helper part 2 for `Cor72Algebra`
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.DyadicRibet

namespace Cor72AlgebraHelper

section BaseChangeAndDescent

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

lemma exists_padic_retraction (O₀ : Type) [CommRing O₀] [IsDomain O₀]
    [IsDiscreteValuationRing O₀] [Algebra ℤ_[2] O₀] [Module.Finite ℤ_[2] O₀] :
    ∃ ret₀ : O₀ →ₗ[ℤ_[2]] ℤ_[2], ∀ a : ℤ_[2], ret₀ (algebraMap ℤ_[2] O₀ a) = a := by
  have := charZero_of_finite_dvr_padic O₀
  let i : ℤ_[2] →ₗ[ℤ_[2]] O₀ := Algebra.linearMap ℤ_[2] O₀
  have hi : Function.Injective i := algebraMap_padic_injective O₀
  let Q := O₀ ⧸ LinearMap.range i
  have htwo_mem : ∀ x : O₀, (2 : ℤ_[2]) • x ∈ LinearMap.range i → x ∈ LinearMap.range i := by
    rintro x ⟨c, hc⟩
    have hcx : (2 : O₀) * x = i c := by
      simpa [i, Algebra.smul_def, map_ofNat] using hc.symm
    rcases padicInt_two_dvd_or_sub_one c with ⟨d, rfl⟩ | ⟨d, hd⟩
    · refine ⟨d, ?_⟩
      have hdiff : (2 : O₀) * (x - i d) = 0 := by
        rw [mul_sub, hcx]; simp only [i, Algebra.linearMap_apply, map_mul, map_ofNat]; ring
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (by norm_num))).symm
    · exfalso
      have h1 : (2 : O₀) * (x - i d) = 1 := by
        rw [mul_sub, hcx, eq_add_of_sub_eq' hd]
        simp only [i, Algebra.linearMap_apply, map_add, map_one, map_mul, map_ofNat]; ring
      exact two_not_isUnit_dvr_padic O₀ ⟨⟨2, x - i d, h1, by rw [mul_comm, h1]⟩, rfl⟩
  have hpow_mem : ∀ (n : ℕ) (x : O₀), (2 : ℤ_[2]) ^ n • x ∈ LinearMap.range i →
      x ∈ LinearMap.range i := by
    intro n; induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih => intro x hx; rw [pow_succ', mul_smul] at hx; exact ih x (htwo_mem _ hx)
  have : Module.IsTorsionFree ℤ_[2] Q := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun a q hq ↦ ?_
    by_cases ha : a = 0
    · exact .inl ha
    · right
      induction q using Submodule.Quotient.induction_on with | _ x =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
      rw [PadicInt.unitCoeff_spec ha, mul_smul] at hq
      have hpow : (2 : ℤ_[2]) ^ a.valuation • x ∈ LinearMap.range i := by
        have hinv := (LinearMap.range i).smul_mem ((PadicInt.unitCoeff ha)⁻¹ : ℤ_[2]ˣ).val hq
        simpa [← mul_smul] using hinv
      exact (Submodule.Quotient.mk_eq_zero _).mpr (hpow_mem a.valuation x hpow)
  have : Module.Free ℤ_[2] Q := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (LinearMap.range i).mkQ LinearMap.id
    (Submodule.mkQ_surjective _)
  let e := LinearEquiv.ofInjective i hi
  let p : O₀ →ₗ[ℤ_[2]] LinearMap.range i :=
    { toFun := fun x ↦ ⟨x - s ((LinearMap.range i).mkQ x),
        (Submodule.Quotient.mk_eq_zero _).mp <| by
          change (LinearMap.range i).mkQ (x - s ((LinearMap.range i).mkQ x)) = 0
          rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]⟩
      map_add' := fun x y ↦ Subtype.ext (by simp [map_add]; abel)
      map_smul' := fun r x ↦ Subtype.ext (by simp [map_smul, smul_sub]) }
  refine ⟨e.symm.toLinearMap.comp p, fun a ↦ ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  apply e.injective; rw [e.apply_symm_apply]; apply Subtype.ext
  change i a - s ((LinearMap.range i).mkQ (i a)) = i a
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (LinearMap.range i)).mpr ⟨a, rfl⟩,
    map_zero, sub_zero]

/-- For finite `ℤ_2`-DVR `O₀` and `D : DyadicData F H`, `R_hi → R_hi(O₀)` admits an
`R_hi`-linear retraction (splitting of `ℤ_[2] ↪ O₀` tensored with `R_hi`, `BS2` L369). -/
theorem dyadicHiRing_exists_retraction (D : DyadicData F H) (O₀ : Type) [CommRing O₀]
    [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra ℤ_[2] O₀] [Module.Finite ℤ_[2] O₀] :
    letI : Algebra (dyadicHiRing F H D.τ) (dyadicHiRingOver F H O₀ D.τ) :=
      (dyadicHiRingBaseChangeHom (F := F) (H := H) O₀ D.τ).toAlgebra
    ∃ ret : dyadicHiRingOver F H O₀ D.τ →ₗ[dyadicHiRing F H D.τ] dyadicHiRing F H D.τ,
      ∀ r : dyadicHiRing F H D.τ,
        ret (dyadicHiRingBaseChangeHom (F := F) (H := H) O₀ D.τ r) = r := by
  let _ : Algebra (dyadicHiRing F H D.τ) (dyadicHiRingOver F H O₀ D.τ) :=
    (dyadicHiRingBaseChangeHom (F := F) (H := H) O₀ D.τ).toAlgebra
  obtain ⟨ret₀, hret₀⟩ := exists_padic_retraction O₀
  let G := H ≃ₐ[F] H
  let c := cmConjAut F H
  classical
  let _ : Algebra (MonoidAlgebra ℤ_[2] G) (MonoidAlgebra O₀ G) :=
    (monoidAlgebraBaseChangeHom (F := F) (H := H) O₀).toAlgebra
  let r₁Fun : MonoidAlgebra O₀ G →+ MonoidAlgebra ℤ_[2] G :=
    { toFun := fun x ↦ MonoidAlgebra.ofCoeff (Finsupp.mapRange ret₀ (map_zero ret₀) x.coeff)
      map_zero' := MonoidAlgebra.coeff_injective (Finsupp.ext fun _ ↦ by simp)
      map_add' := fun x y ↦ MonoidAlgebra.coeff_injective (Finsupp.ext fun _ ↦ by simp) }
  have hr₁_coeff : ∀ (x : MonoidAlgebra O₀ G) (g : G), (r₁Fun x).coeff g = ret₀ (x.coeff g) :=
    fun _ _ ↦ rfl
  have alg_single : ∀ {R : Type} [CommRing R] (x : R),
      algebraMap R (MonoidAlgebra R G) x = MonoidAlgebra.single 1 x := fun x ↦ by
    rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]
  have hbc_alg : ∀ r : ℤ_[2], monoidAlgebraBaseChangeHom (F := F) (H := H) O₀
      (algebraMap ℤ_[2] (MonoidAlgebra ℤ_[2] G) r) =
      algebraMap O₀ (MonoidAlgebra O₀ G) (algebraMap ℤ_[2] O₀ r) := fun r ↦ by
    rw [alg_single, alg_single, monoidAlgebraBaseChangeHom_single]
  have hmr : ∀ (r : ℤ_[2]) (y : MonoidAlgebra O₀ G),
      r₁Fun (algebraMap O₀ (MonoidAlgebra O₀ G) (algebraMap ℤ_[2] O₀ r) * y) =
        algebraMap ℤ_[2] (MonoidAlgebra ℤ_[2] G) r * r₁Fun y := fun r y ↦ by
    apply MonoidAlgebra.coeff_injective; refine Finsupp.ext fun k ↦ ?_
    rw [hr₁_coeff, alg_single, alg_single, MonoidAlgebra.coeff_single_mul_apply, inv_one, one_mul,
      MonoidAlgebra.coeff_single_mul_apply, inv_one, one_mul, hr₁_coeff, ← Algebra.smul_def,
      map_smul, smul_eq_mul]
  let r₁ : MonoidAlgebra O₀ G →ₗ[MonoidAlgebra ℤ_[2] G] MonoidAlgebra ℤ_[2] G :=
    { toFun := r₁Fun
      map_add' := r₁Fun.map_add'
      map_smul' := fun b x ↦ by
        change r₁Fun (monoidAlgebraBaseChangeHom (F := F) (H := H) O₀ b * x) = b * r₁Fun x
        induction b using MonoidAlgebra.induction_on with
        | of g =>
          apply MonoidAlgebra.coeff_injective; refine Finsupp.ext fun k ↦ ?_
          rw [MonoidAlgebra.of_apply, hr₁_coeff, monoidAlgebraBaseChangeHom_single, map_one,
            MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_single_mul_apply, hr₁_coeff,
            one_mul, one_mul]
        | add b₁ b₂ ih₁ ih₂ => simp only [map_add, add_mul, ih₁, ih₂]
        | smul r b ih =>
          simp only [Algebra.smul_def, map_mul] at ih ⊢
          rw [hbc_alg, mul_assoc, hmr, ih, mul_assoc] }
  have hr₁_sec : ∀ x : MonoidAlgebra ℤ_[2] G,
      r₁ (monoidAlgebraBaseChangeHom (F := F) (H := H) O₀ x) = x := fun x ↦ by
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      apply MonoidAlgebra.coeff_injective; refine Finsupp.ext fun k ↦ ?_
      rw [MonoidAlgebra.of_apply]
      change ret₀ ((monoidAlgebraBaseChangeHom (F := F) (H := H) O₀
        (MonoidAlgebra.single g (1 : ℤ_[2]))).coeff k) = (MonoidAlgebra.single g (1 : ℤ_[2])).coeff k
      rw [monoidAlgebraBaseChangeHom_single, map_one, MonoidAlgebra.coeff_single,
        MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
      have hret1 : ret₀ 1 = 1 := by simpa using hret₀ 1
      split_ifs <;> simp [hret1]
    | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | smul r x ih =>
      simp only [Algebra.smul_def, map_mul]
      change r₁Fun (monoidAlgebraBaseChangeHom (F := F) (H := H) O₀ (algebraMap ℤ_[2] _ r) *
        monoidAlgebraBaseChangeHom (F := F) (H := H) O₀ x) = algebraMap ℤ_[2] _ r * x
      rw [hbc_alg, hmr]
      exact congrArg (algebraMap ℤ_[2] (MonoidAlgebra ℤ_[2] G) r * ·) ih
  let I₂ := Ideal.span {MonoidAlgebra.single (1 : G) (1 : ℤ_[2]) + MonoidAlgebra.single c (1 : ℤ_[2])}
  let IO := Ideal.span {MonoidAlgebra.single (1 : G) (1 : O₀) + MonoidAlgebra.single c (1 : O₀)}
  let _ : Algebra (minusGroupRing ℤ_[2] G c) (minusGroupRing O₀ G c) :=
    (minusGroupRingBaseChangeHom (F := F) (H := H) O₀).toAlgebra
  have hI_ker : ∀ y ∈ IO.toAddSubgroup, I₂.mkQ (r₁ y) = 0 := by
    intro y hy
    change y ∈ IO at hy
    rw [Ideal.mem_span_singleton] at hy
    rcases hy with ⟨q, rfl⟩
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hsm : (MonoidAlgebra.single (1 : G) (1 : O₀) + MonoidAlgebra.single c (1 : O₀)) * q =
        (MonoidAlgebra.single (1 : G) (1 : ℤ_[2]) + MonoidAlgebra.single c (1 : ℤ_[2])) • q := by
      change _ = monoidAlgebraBaseChangeHom (F := F) (H := H) O₀
        (MonoidAlgebra.single (1 : G) (1 : ℤ_[2]) + MonoidAlgebra.single c (1 : ℤ_[2])) * q
      rw [map_add, monoidAlgebraBaseChangeHom_single, monoidAlgebraBaseChangeHom_single, map_one]
    rw [hsm, r₁.map_smul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  let r₂Fun : minusGroupRing O₀ G c →+ minusGroupRing ℤ_[2] G c :=
    QuotientAddGroup.lift IO.toAddSubgroup (I₂.mkQ.toAddMonoidHom.comp r₁.toAddMonoidHom) hI_ker
  let r₂ : minusGroupRing O₀ G c →ₗ[minusGroupRing ℤ_[2] G c] minusGroupRing ℤ_[2] G c :=
    { toFun := r₂Fun
      map_add' := r₂Fun.map_add'
      map_smul' := fun b y ↦ by
        induction b using Submodule.Quotient.induction_on with | _ b =>
        induction y using Submodule.Quotient.induction_on with | _ y =>
        change I₂.mkQ (r₁ (b • y)) = Ideal.Quotient.mk _ b * I₂.mkQ (r₁ y)
        rw [r₁.map_smul]
        rfl }
  have hr₂_sec : ∀ x : minusGroupRing ℤ_[2] G c,
      r₂ (minusGroupRingBaseChangeHom (F := F) (H := H) O₀ x) = x := fun x ↦ by
    induction x using Submodule.Quotient.induction_on with | _ x =>
    change I₂.mkQ (r₁ (monoidAlgebraBaseChangeHom (F := F) (H := H) O₀ x)) = I₂.mkQ x
    rw [hr₁_sec]
  let t₂ := algebraMap (MonoidAlgebra ℤ G) (minusGroupRing ℤ_[2] G c)
    (MonoidAlgebra.single D.τ (1 : ℤ) - 1)
  let tO := algebraMap (MonoidAlgebra ℤ G) (minusGroupRing O₀ G c)
    (MonoidAlgebra.single D.τ (1 : ℤ) - 1)
  have hAnn_ker : ∀ y ∈ (annihilatorIdeal tO).toAddSubgroup, (annihilatorIdeal t₂).mkQ (r₂ y) = 0 := by
    intro y hy
    change y ∈ annihilatorIdeal tO at hy
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change t₂ * r₂ y = 0
    have hsm : t₂ • y = tO * y := by
      change minusGroupRingBaseChangeHom (F := F) (H := H) O₀ t₂ * y = tO * y
      rw [minusGroupRingBaseChangeHom_algebraMap]
    have h0 : tO * y = 0 := hy
    rw [← smul_eq_mul t₂ (r₂ y), ← r₂.map_smul, hsm, h0, map_zero]
  let retFun : dyadicHiRingOver F H O₀ D.τ →+ dyadicHiRing F H D.τ :=
    QuotientAddGroup.lift (annihilatorIdeal tO).toAddSubgroup
      ((annihilatorIdeal t₂).mkQ.toAddMonoidHom.comp r₂.toAddMonoidHom) hAnn_ker
  refine ⟨{ toFun := retFun
            map_add' := retFun.map_add'
            map_smul' := fun r y ↦ by
              induction r using Submodule.Quotient.induction_on with | _ r =>
              induction y using Submodule.Quotient.induction_on with | _ y =>
              change (annihilatorIdeal t₂).mkQ (r₂ (r • y)) =
                Ideal.Quotient.mk _ r * (annihilatorIdeal t₂).mkQ (r₂ y)
              rw [r₂.map_smul]
              rfl }, fun r ↦ ?_⟩
  induction r using Submodule.Quotient.induction_on with | _ r =>
  change (annihilatorIdeal t₂).mkQ (r₂ (minusGroupRingBaseChangeHom (F := F) (H := H) O₀ r)) =
    (annihilatorIdeal t₂).mkQ r
  rw [hr₂_sec]

end BaseChangeAndDescent

end Cor72AlgebraHelper

end Lib.BrumerStark.DyadicRibet
