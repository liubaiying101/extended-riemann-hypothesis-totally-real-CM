module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import TauCeti.RingTheory.AdicCompletion.Extended
import Mathlib.Tactic.Lemma

/-!
# Adic Completion Ring Tensor and Kernel Helpers

1. `ofTensorProductExtendedRingEquiv` & `ofTensorProductExtendedRingEquiv_tmul`: ring isomorphism
   `AdicCompletion I R ⊗[R] S ≃+* AdicCompletion (I.map (algebraMap R S)) S` for finite `R →+* S`
   over Noetherian `R`.
2. `evalₐ_eq_zero_mem_map_pow`: elements in `ker (AdicCompletion.evalₐ I n)` over a Noetherian
   ring `R` lie in `(I ^ n).map (algebraMap R (AdicCompletion I R))`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

/-- Ring isomorphism `AdicCompletion I R ⊗[R] S ≃+* AdicCompletion (I.map (algebraMap R S)) S`
for finite `R →+* S` with Noetherian `R`. -/
def ofTensorProductExtendedRingEquiv {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) [IsNoetherianRing R] [Module.Finite R S] :
    AdicCompletion I R ⊗[R] S ≃+* AdicCompletion (I.map (algebraMap R S)) S := by
  let I₀ := I.map (algebraMap R S)
  let Rhat := AdicCompletion I R
  let φ : Rhat →ₐ[R] AdicCompletion I₀ S := AdicCompletion.mapₐ (Algebra.ofId R S) Ideal.le_comap_map
  let f : Rhat ⊗[R] S →ₐ[R] AdicCompletion I₀ S :=
    Algebra.TensorProduct.productMap φ ((Algebra.ofId S (AdicCompletion I₀ S)).restrictScalars R)
  let e₁ := AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I S
  let e₂ := AdicCompletion.mapAlgebraMapLinearEquiv I S S
  have hf_eq : (f : Rhat ⊗[R] S → AdicCompletion I₀ S) = fun x ↦ e₂ (e₁ x) := by
    have hlin : f.toLinearMap = e₂.toLinearMap ∘ₗ e₁.toLinearMap.restrictScalars R := by
      apply TensorProduct.AlgebraTensorModule.ext; intro r s; apply AdicCompletion.ext_evalₐ; intro n
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective (I ^ n • (⊤ : Submodule R R)) (r.val n)
      have heva : AdicCompletion.evalₐ I n r = Ideal.Quotient.mk (I ^ n) a := by
        change Ideal.Quotient.factor (by rw [smul_eq_mul, Ideal.mul_top]) (r.val n) = _; rw [← ha]; rfl
      have he1 : (e₁ (r ⊗ₜ[R] s)).val n = Submodule.Quotient.mk (a • s) := by
        change r.val n • (AdicCompletion.of I S s).val n = _; rw [← ha]; rfl
      have he2 : (e₂ (e₁ (r ⊗ₜ[R] s))).val n = Submodule.Quotient.mk (algebraMap R S a * s) := by
        rw [AdicCompletion.val_mapAlgebraMapLinearEquiv, he1, Submodule.quotEquivOfEqRestrictScalars_mk]
        exact congrArg Submodule.Quotient.mk (Algebra.smul_def a s)
      have hφ : AdicCompletion.evalₐ I₀ n (φ r) = Ideal.Quotient.mk (I₀ ^ n) (algebraMap R S a) := by
        rw [show AdicCompletion.evalₐ I₀ n (φ r) = Ideal.quotientMap (I₀ ^ n) (Algebra.ofId R S).toRingHom
            ((Ideal.pow_right_mono Ideal.le_comap_map n).trans (Ideal.le_comap_pow _ n))
            (AdicCompletion.evalₐ I n r) from AdicCompletion.evalₐ_mapₐ _ _ n r,
          heva, Ideal.quotientMap_mk]; rfl
      have hrhs : AdicCompletion.evalₐ I₀ n (e₂ (e₁ (r ⊗ₜ[R] s))) =
          Ideal.Quotient.mk (I₀ ^ n) (algebraMap R S a * s) := by
        change Ideal.Quotient.factor (by rw [smul_eq_mul, Ideal.mul_top])
          ((e₂ (e₁ (r ⊗ₜ[R] s))).val n) = _; rw [he2]; rfl
      change AdicCompletion.evalₐ I₀ n (φ r * AdicCompletion.of I₀ S s) =
        AdicCompletion.evalₐ I₀ n (e₂ (e₁ (r ⊗ₜ[R] s)))
      rw [map_mul, hφ, AdicCompletion.evalₐ_of, hrhs, ← map_mul]
    exact funext (LinearMap.congr_fun hlin)
  exact RingEquiv.ofBijective f.toRingHom (hf_eq ▸ e₂.bijective.comp e₁.bijective)

lemma ofTensorProductExtendedRingEquiv_tmul {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] (I : Ideal R) [IsNoetherianRing R] [Module.Finite R S]
    (r : AdicCompletion I R) (s : S) :
    (ofTensorProductExtendedRingEquiv (S := S) I (r ⊗ₜ[R] s)) =
      AdicCompletion.mapₐ (Algebra.ofId R S) (show I ≤ (I.map (algebraMap R S)).comap
          (Algebra.ofId R S) from Ideal.le_comap_map) r *
        AdicCompletion.of (I.map (algebraMap R S)) S s := by
  dsimp only [ofTensorProductExtendedRingEquiv]
  erw [RingEquiv.ofBijective_apply, AlgHom.coe_toRingHom, Algebra.TensorProduct.productMap_apply_tmul]
  rfl

lemma evalₐ_eq_zero_mem_map_pow {R : Type} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (n : ℕ) {d : AdicCompletion I R} (hd : AdicCompletion.evalₐ I n d = 0) :
    d ∈ ((I ^ n : Ideal R).map (algebraMap R (AdicCompletion I R))) := by
  let J : Ideal R := I ^ n
  have hex0 : Function.Exact J.subtype J.mkQ := fun x ↦ by
    simp only [Set.mem_range, Submodule.coe_subtype, Subtype.exists, exists_prop, exists_eq_right]
    exact Submodule.Quotient.mk_eq_zero J
  have hex : Function.Exact (AdicCompletion.map I J.subtype) (AdicCompletion.map I J.mkQ) :=
    AdicCompletion.map_exact (Submodule.injective_subtype J) hex0 (Submodule.Quotient.mk_surjective J)
  have hker : AdicCompletion.map I J.mkQ d = 0 := by
    ext m
    rw [← AdicCompletion.transitionMap_comp_eval_apply I (R ⧸ J) (le_max_left m n)]
    suffices h : (AdicCompletion.map I J.mkQ d).val (max m n) = 0 by simp [h]
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective (I ^ max m n • (⊤ : Submodule R R))
      (d.val (max m n))
    have hcJ : c ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← hd, ← AdicCompletion.factor_evalₐ (le_max_right m n)]
      have hev : AdicCompletion.evalₐ I (max m n) d = Ideal.Quotient.mk (I ^ max m n) c := by
        change Ideal.Quotient.factor (by rw [smul_eq_mul, Ideal.mul_top]) (d.val (max m n)) = _
        rw [← hc]; rfl
      rw [hev, Ideal.Quotient.factor_mk]
    have hcomap_le : I ^ max m n • (⊤ : Submodule R R) ≤
        (I ^ max m n • (⊤ : Submodule R (R ⧸ J))).comap J.mkQ :=
      Submodule.smul_le.mpr fun r hr _ _ ↦ by
        rw [Submodule.mem_comap, LinearMap.map_smul]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
    change Submodule.mapQ _ _ J.mkQ hcomap_le (d.val (max m n)) = 0
    rw [← hc, Submodule.mapQ_apply]
    change Submodule.Quotient.mk (Submodule.Quotient.mk c) = 0
    rw [(Submodule.Quotient.mk_eq_zero J).mpr hcJ]; rfl
  obtain ⟨z, rfl⟩ := (hex d).mp hker
  obtain ⟨w, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I J z
  change (AdicCompletion.map I J.subtype ∘ₗ AdicCompletion.ofTensorProduct I J) w ∈ _
  rw [AdicCompletion.ofTensorProduct_naturality]
  refine TensorProduct.inductionOn w (fun r x ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by simp only [LinearMap.map_add, Ideal.add_mem _ h₁ h₂])
  simp only [LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_coe,
    id_eq, AdicCompletion.ofTensorProduct_tmul]
  exact Ideal.mul_mem_left _ r (Ideal.mem_map_of_mem _ x.2)

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
