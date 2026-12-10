module

public import Lib.BrumerStark.ClassNumber.ChiProj
public import Lib.BrumerStark.ClassNumber.ChiTensor
public import Lib.BrumerStark.ClassNumber.Lemma55
public import Lib.BrumerStark.ClassNumber.RayClassExtTower
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Norm
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.Ideal.Over
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.AddCircle
import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Card
import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Component
import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.RingTheory.Ideal.Quotient.Regular

/-!
# Norm ranges on `χ`-components and ray-class extension (DK Lemma 5.6 helpers)

* `card_quot_chiComponent_mul_range_norm`: `#(R_I ⊗ M) · #(N_I · (R ⊗ M)) = #(R ⊗ M)`.

-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct nonZeroDivisors
  IsMulCommutative

namespace Lib.BrumerStark.ClassNumber

section Lemma56

variable {ℓ : ℕ} [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

section AlgebraicHelpers

open scoped TensorProduct

lemma chiProj_lTensor_comm (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    {G₁ G₂ : Type} [CommGroup G₁] [Fintype G₁] [CommGroup G₂] [Fintype G₂]
    (π : G₁ →* G₂) (G₁' : Subgroup G₁) [Fintype G₁'] (hG₁' : Nat.Coprime (Nat.card G₁') ℓ)
    (G₂' : Subgroup G₂) [Fintype G₂'] (hG₂' : Nat.Coprime (Nat.card G₂') ℓ)
    (eG' : G₁' ≃* G₂') (heG' : ∀ g : G₁', (eG' g : G₂) = π (g : G₁))
    (χ₁ : G₁' →* Oˣ) (M₁ M₂ : Type*) [AddCommGroup M₁] [AddCommGroup M₂]
    [Module (MonoidAlgebra ℤ G₁) M₁] [Module (MonoidAlgebra ℤ G₂) M₂]
    (f : M₁ →+ M₂) (hf : ∀ (g : G₁) (m : M₁), f (MonoidAlgebra.of ℤ G₁ g • m) = MonoidAlgebra.of ℤ G₂ (π g) • f m)
    (x : O ⊗[ℤ] M₁) :
    f.toIntLinearMap.lTensor O (chiProj (ℓ := ℓ) O G₁' hG₁' χ₁ M₁ x) =
      chiProj (ℓ := ℓ) O G₂' hG₂' (χ₁.comp eG'.symm.toMonoidHom) M₂ (f.toIntLinearMap.lTensor O x) := by
  induction x using TensorProduct.inductionOn with
  | tmul o m =>
    rw [chiProj_tmul, map_sum, LinearMap.lTensor_tmul, chiProj_tmul]
    refine Fintype.sum_equiv eG' _ _ fun g => ?_
    rw [LinearMap.lTensor_tmul, AddMonoidHom.coe_toIntLinearMap, hf (g : G₁) m, ← heG' g]
    have hinv : invCardG' (ℓ := ℓ) O G₁' hG₁' = invCardG' (ℓ := ℓ) O G₂' hG₂' := by
      unfold invCardG'; congr 1; apply Units.ext
      simp [Fintype.card_congr eG'.toEquiv]
    simp [hinv, eG'.symm_apply_apply]
  | add _ _ ha hb => simp [map_add, ha, hb]

lemma chiProj_range_injective (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Flat ℤ O]
    {G₁ G₂ : Type} [CommGroup G₁] [Fintype G₁] [CommGroup G₂] [Fintype G₂]
    (π : G₁ →* G₂) (G₁' : Subgroup G₁) [Fintype G₁'] (hG₁' : Nat.Coprime (Nat.card G₁') ℓ)
    (G₂' : Subgroup G₂) [Fintype G₂'] (hG₂' : Nat.Coprime (Nat.card G₂') ℓ)
    (eG' : G₁' ≃* G₂') (heG' : ∀ g : G₁', (eG' g : G₂) = π (g : G₁))
    (χ₁ : G₁' →* Oˣ) (M₁ M₂ : Type*) [AddCommGroup M₁] [AddCommGroup M₂]
    [Module (MonoidAlgebra ℤ G₁) M₁] [Module (MonoidAlgebra ℤ G₂) M₂]
    (f : M₁ →+ M₂) (hf_inj : Function.Injective f)
    (hf : ∀ (g : G₁) (m : M₁),
      f (MonoidAlgebra.of ℤ G₁ g • m) = MonoidAlgebra.of ℤ G₂ (π g) • f m) :
    Function.Injective (fun x : LinearMap.range (chiProj (ℓ := ℓ) O G₁' hG₁' χ₁ M₁) =>
      (⟨f.toIntLinearMap.lTensor O x.1, by
        obtain ⟨y, hy⟩ := x.2
        exact ⟨f.toIntLinearMap.lTensor O y, by
          rw [← chiProj_lTensor_comm (ℓ := ℓ) O π G₁' hG₁' G₂' hG₂' eG' heG' χ₁ M₁ M₂ f hf y, hy]⟩⟩ :
        LinearMap.range (chiProj (ℓ := ℓ) O G₂' hG₂' (χ₁.comp eG'.symm.toMonoidHom) M₂))) := by
  have hlt : Function.Injective (f.toIntLinearMap.lTensor O) :=
    Module.Flat.lTensor_preserves_injective_linearMap f.toIntLinearMap hf_inj
  intro x y hxy
  ext1
  exact hlt (congrArg Subtype.val hxy)

lemma chiProj_range_surjective_of_exact (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    [Module.Flat ℤ O]
    {G₁ G₂ G₃ : Type} [CommGroup G₁] [Fintype G₁] [CommGroup G₂] [Fintype G₂]
    [CommGroup G₃] [Fintype G₃]
    (π₁ : G₁ →* G₂) (π₂ : G₂ →* G₃)
    (G₁' : Subgroup G₁) [Fintype G₁'] (hG₁' : Nat.Coprime (Nat.card G₁') ℓ)
    (G₂' : Subgroup G₂) [Fintype G₂'] (hG₂' : Nat.Coprime (Nat.card G₂') ℓ)
    (G₃' : Subgroup G₃) [Fintype G₃'] (hG₃' : Nat.Coprime (Nat.card G₃') ℓ)
    (e₁₂ : G₁' ≃* G₂') (he₁₂ : ∀ g : G₁', (e₁₂ g : G₂) = π₁ (g : G₁))
    (e₂₃ : G₂' ≃* G₃') (he₂₃ : ∀ g : G₂', (e₂₃ g : G₃) = π₂ (g : G₂))
    (χ₁ : G₁' →* Oˣ)
    (M₁ M₂ M₃ : Type*) [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module (MonoidAlgebra ℤ G₁) M₁] [Module (MonoidAlgebra ℤ G₂) M₂]
    [Module (MonoidAlgebra ℤ G₃) M₃]
    (f : M₁ →+ M₂) (g : M₂ →+ M₃)
    (hf : ∀ (σ : G₁) (m : M₁),
      f (MonoidAlgebra.of ℤ G₁ σ • m) = MonoidAlgebra.of ℤ G₂ (π₁ σ) • f m)
    (hg : ∀ (σ : G₂) (m : M₂),
      g (MonoidAlgebra.of ℤ G₂ σ • m) = MonoidAlgebra.of ℤ G₃ (π₂ σ) • g m)
    (hex : Function.Exact f g)
    (hchi3 : ∀ z : O ⊗[ℤ] M₃,
      chiProj (ℓ := ℓ) O G₃' hG₃' ((χ₁.comp e₁₂.symm.toMonoidHom).comp e₂₃.symm.toMonoidHom) M₃ z = 0) :
    Function.Surjective (fun x : LinearMap.range (chiProj (ℓ := ℓ) O G₁' hG₁' χ₁ M₁) =>
      (⟨f.toIntLinearMap.lTensor O x.1, by
        obtain ⟨y, hy⟩ := x.2
        exact ⟨f.toIntLinearMap.lTensor O y, by
          rw [← chiProj_lTensor_comm (ℓ := ℓ) O π₁ G₁' hG₁' G₂' hG₂' e₁₂ he₁₂ χ₁ M₁ M₂ f hf y, hy]⟩⟩ :
        LinearMap.range (chiProj (ℓ := ℓ) O G₂' hG₂' (χ₁.comp e₁₂.symm.toMonoidHom) M₂))) := by
  have hexL : Function.Exact (f.toIntLinearMap.lTensor O) (g.toIntLinearMap.lTensor O) :=
    Module.Flat.lTensor_exact O (f := f.toIntLinearMap) (g := g.toIntLinearMap) hex
  intro ⟨y, hy⟩
  obtain ⟨z, hz⟩ := hy
  subst hz
  have hgy : g.toIntLinearMap.lTensor O (chiProj (ℓ := ℓ) O G₂' hG₂' (χ₁.comp e₁₂.symm.toMonoidHom) M₂ z) = 0 := by
    rw [chiProj_lTensor_comm (ℓ := ℓ) O π₂ G₂' hG₂' G₃' hG₃' e₂₃ he₂₃ _ M₂ M₃ g hg z, hchi3]
  obtain ⟨x, hx⟩ := (hexL _).mp hgy
  refine ⟨⟨chiProj (ℓ := ℓ) O G₁' hG₁' χ₁ M₁ x, ⟨x, rfl⟩⟩, ?_⟩
  ext1
  dsimp only
  rw [chiProj_lTensor_comm (ℓ := ℓ) O π₁ G₁' hG₁' G₂' hG₂' e₁₂ he₁₂ χ₁ M₁ M₂ f hf x, hx,
    chiProj_comp_chiProj]

lemma chiProj_baseChange_gSMul (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    {G : Type} [CommGroup G] [Fintype G]
    (G' : Subgroup G) [Fintype G'] (hG' : Nat.Coprime (Nat.card G') ℓ)
    (χ : G' →* Oˣ) (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    (g₀ : G) (z : O ⊗[ℤ] M) :
    chiProj (ℓ := ℓ) O G' hG' χ M (LinearMap.baseChange O (gSMul M g₀) z) =
      LinearMap.baseChange O (gSMul M g₀) (chiProj (ℓ := ℓ) O G' hG' χ M z) := by
  induction z using TensorProduct.inductionOn with
  | tmul o m =>
    rw [LinearMap.baseChange_tmul, gSMul_apply, chiProj_tmul, chiProj_tmul, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [LinearMap.baseChange_tmul, gSMul_apply, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul,
      mul_comm (g : G) g₀]
  | add _ _ ha hb => simp only [map_add, ha, hb]

lemma card_quot_chiComponent_mul_range_norm (O : Type) [CommRing O] [IsDomain O]
    [Algebra ℤ_[ℓ] O] {G : Type} [CommGroup G] [Fintype G]
    (G' : Subgroup G) [Fintype G'] (hG' : Nat.Coprime (Nat.card G') ℓ) (χ : G' →* Oˣ)
    (I : Subgroup G)
    (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    (normP : LinearMap.range (chiProj (ℓ := ℓ) O G' hG' χ M) →+
      LinearMap.range (chiProj (ℓ := ℓ) O G' hG' χ M))
    (hnormP : letI : Fintype I := Fintype.ofFinite I
      ∀ (x : LinearMap.range (chiProj (ℓ := ℓ) O G' hG' χ M)),
      (normP x : O ⊗[ℤ] M) = ∑ σ : I, LinearMap.baseChange O (gSMul M σ.1) x.1) :
    Nat.card (chiComponentModNorm O G G' χ I ⊗[MonoidAlgebra ℤ G] M) *
      Nat.card (AddMonoidHom.range normP) =
      Nat.card (chiComponent O G G' χ ⊗[MonoidAlgebra ℤ G] M) := by
  let _ : Fintype I := Fintype.ofFinite I
  let normℤ : MonoidAlgebra ℤ G := TauCeti.subgroupCharSum (1 : G →* ℤ) I
  let normR : chiComponent O G G' χ := algebraMap (MonoidAlgebra ℤ G) (chiComponent O G G' χ) normℤ
  let f := LinearMap.rTensor (R := MonoidAlgebra ℤ G) M
    (LinearMap.mulLeft (MonoidAlgebra ℤ G) normR)
  let e := chiComponentTensorEquiv (ℓ := ℓ) O G' hG' χ M
  let qE := quotSpanTensorEquiv (A := MonoidAlgebra ℤ G) normR M
  have hnorm_sum : MonoidAlgebra.mapRingHom G (algebraMap ℤ O) normℤ =
      ∑ σ : I, MonoidAlgebra.single (σ : G) (1 : O) := by
    rw [show normℤ = TauCeti.subgroupCharSum (1 : G →* ℤ) I from rfl, TauCeti.subgroupCharSum_def,
      map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [MonoidAlgebra.of_apply, MonoidAlgebra.mapRingHom_single]
  have hef (z : chiComponent O G G' χ ⊗[MonoidAlgebra ℤ G] M) :
      e (f z) = normP (e z) := by
    induction z using TensorProduct.inductionOn with
    | tmul r m =>
      obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective r
      ext1
      rw [hnormP]
      change (e ((normR * Ideal.Quotient.mk (chiComponentIdeal O G G' χ) r₀) ⊗ₜ[MonoidAlgebra ℤ G] m) :
        O ⊗[ℤ] M) = _
      have hnr : normR * Ideal.Quotient.mk (chiComponentIdeal O G G' χ) r₀ =
          Ideal.Quotient.mk (chiComponentIdeal O G G' χ)
            (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) normℤ * r₀) := rfl
      rw [hnr, chiComponentTensorEquiv_mk_tmul, chiComponentTensorEquiv_mk_tmul, map_mul,
        mul_apply_eq_comp, hnorm_sum, map_sum]
      simp only [LinearMap.sum_apply]
      rw [map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [chiAct, MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk, one_smul,
        chiProj_baseChange_gSMul]
    | add _ _ ha hb => simp only [map_add, ha, hb]
  let eSub : (LinearMap.range f).toAddSubgroup ≃+ AddMonoidHom.range normP :=
    { toFun := fun y => ⟨e y.1, by obtain ⟨x, hx⟩ := y.2; exact ⟨e x, by rw [← hef x, hx]⟩⟩
      invFun := fun w => ⟨e.symm w.1, by
        obtain ⟨u, hu⟩ := w.2
        exact ⟨e.symm u, by apply e.injective; rw [hef, e.apply_symm_apply, e.apply_symm_apply, hu]⟩⟩
      left_inv := fun y => by ext1; exact e.symm_apply_apply y.1
      right_inv := fun w => by ext1; exact e.apply_symm_apply w.1
      map_add' := fun a b => by ext1; exact e.map_add a.1 b.1 }
  let eQ : ((chiComponent O G G' χ ⊗[MonoidAlgebra ℤ G] M) ⧸ LinearMap.range f) ≃
      ((chiComponent O G G' χ ⊗[MonoidAlgebra ℤ G] M) ⧸ (LinearMap.range f).toAddSubgroup) :=
    { toFun := Quotient.lift QuotientAddGroup.mk fun a b h =>
        QuotientAddGroup.eq.mpr (by
          change -a + b ∈ LinearMap.range f
          rw [neg_add_eq_sub, ← neg_sub, neg_mem_iff]
          exact (Submodule.quotientRel_def _).mp h)
      invFun := QuotientAddGroup.lift _ (LinearMap.range f).mkQ.toAddMonoidHom fun a ha =>
        (Submodule.Quotient.mk_eq_zero _).mpr ha
      left_inv := fun q => by
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rfl
      right_inv := fun q => by
        obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
        rfl }
  have hlag := AddSubgroup.index_mul_card (LinearMap.range f).toAddSubgroup
  rw [AddSubgroup.index_eq_card] at hlag
  change Nat.card ((chiComponent O G G' χ ⧸ Ideal.span {normR}) ⊗[MonoidAlgebra ℤ G] M) *
      Nat.card (AddMonoidHom.range normP) =
      Nat.card (chiComponent O G G' χ ⊗[MonoidAlgebra ℤ G] M)
  rw [Nat.card_congr (qE.toEquiv.trans eQ), Nat.card_congr eSub.symm.toEquiv]
  exact hlag

end AlgebraicHelpers

end Lemma56

end Lib.BrumerStark.ClassNumber
