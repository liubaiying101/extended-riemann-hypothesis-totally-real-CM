module

public import Lib.BrumerStark.DyadicEq.CompField
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.Padics.TensorPrimaryComponent

/-!
# Coinvariants and Minus-Part Exactness (BS2 Lemma 2.2, Lemma 2.4(1)–(2))

Establishes the elementary minus-part exactness properties of Ritter–Weiss sequences at `p = 2`
without requiring homological `Tor` machinery:

1. **BS2 Lemma 2.4(1)** (`two_smul_ker_baseChange_twoMinus`): for any short exact sequence
   `0 → A → B → X_{H, S} → 0` of `ℤ[G]`-modules with `S.Nonempty`, `2` kills the kernel of
   `A_{2,-} → B_{2,-}` (where `M_{2,-} = ℤ_2[G]⁻ ⊗_{ℤ[G]} M`).
2. **BS2 Lemma 2.4(2)** (`injective_baseChange_twoMinus_of_fixed`): if `cmConjAut F H` fixes at
   least one place in `PlacesAbove F H ∅ S`, then `A_{2,-} → B_{2,-}` is injective.
3. Exact `2`-adic orders of `(X_{K, S})_{2,-}` (when `c_K` fixes all places above `S`) and of
   `Cl_S^T(K)_{2,-}` via `TauCeti.AddCommGroup.primaryComponentEquivPadicIntTensor`.
4. Combining with `RW.coinvariants` at `K_j = D.compField j` (`j ∈ D.hiRange`) gives the exact
   order of `R_{Φ_j} ⊗_{R_hi} (R_hi ⊗_{ℤ[G]} RW.Nabla)`.
5. `ker_one_tmul_twoMinus_rayClassSModule`: any `2`-primary class `y ∈ Cl_S^T(H)` mapping to `0`
   in `Cl_S^T(H)_{2,-}` lies in `(1 + c) Cl_S^T(H)`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.DyadicEq

/-! ### Elementary minus-part exactness (BS2 Lemma 2.4(1)–(2)) -/

section MinusExactness

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

private def oneAddConj (M : Type*) [AddCommGroup M] [Module ℤ[H ≃ₐ[F] H] M] : M →ₗ[ℤ[H ≃ₐ[F] H]] M :=
  LinearMap.id + Algebra.lsmul ℤ ℤ[H ≃ₐ[F] H] M (MonoidAlgebra.single (cmConjAut F H) (1 : ℤ))

private abbrev minusQuot (M : Type*) [AddCommGroup M] [Module ℤ[H ≃ₐ[F] H] M] : Type _ :=
  M ⧸ LinearMap.range (oneAddConj (F := F) (H := H) M)

private def minusQuotMap {A B : Type*} [AddCommGroup A] [Module ℤ[H ≃ₐ[F] H] A] [AddCommGroup B] [Module ℤ[H ≃ₐ[F] H] B] (f : A →ₗ[ℤ[H ≃ₐ[F] H]] B) :
    minusQuot (F := F) (H := H) A →ₗ[ℤ[H ≃ₐ[F] H]] minusQuot (F := F) (H := H) B :=
  Submodule.mapQ _ _ f fun _ ⟨a, ha⟩ ↦ ⟨f a, by rw [← ha]; simp [oneAddConj]⟩

private def twoMinusLiftNC (M : Type*) [AddCommGroup M] [Module ℤ[H ≃ₐ[F] H] M] :
    ℤ_[2][H ≃ₐ[F] H] →+* Module.End ℤ (ℤ_[2] ⊗[ℤ] minusQuot (F := F) (H := H) M) :=
  let fA : ℤ_[2] →+* Module.End ℤ (ℤ_[2] ⊗[ℤ] minusQuot (F := F) (H := H) M) :=
    { toFun := fun a ↦ ((LinearMap.lsmul ℤ_[2] ℤ_[2] a).restrictScalars ℤ).rTensor _, map_one' := TensorProduct.ext' fun b x ↦ (by change ((1 : ℤ_[2]) * b) ⊗ₜ x = b ⊗ₜ x; rw [one_mul]), map_mul' := fun a₁ a₂ ↦ TensorProduct.ext' fun b x ↦ (by change ((a₁ * a₂) * b) ⊗ₜ x = (a₁ * (a₂ * b)) ⊗ₜ x; rw [mul_assoc]), map_zero' := TensorProduct.ext' fun b x ↦ (by change ((0 : ℤ_[2]) * b) ⊗ₜ x = 0; rw [zero_mul, TensorProduct.zero_tmul]), map_add' := fun a₁ a₂ ↦ TensorProduct.ext' fun b x ↦ (by change ((a₁ + a₂) * b) ⊗ₜ x = (a₁ * b) ⊗ₜ x + (a₂ * b) ⊗ₜ x; rw [add_mul, TensorProduct.add_tmul]) }
  let ψ : (H ≃ₐ[F] H) →* Module.End ℤ (ℤ_[2] ⊗[ℤ] minusQuot (F := F) (H := H) M) :=
    { toFun := fun g ↦ ((Algebra.lsmul ℤ ℤ[H ≃ₐ[F] H] (minusQuot (F := F) (H := H) M) (MonoidAlgebra.single g (1 : ℤ))).restrictScalars ℤ).lTensor ℤ_[2], map_one' := TensorProduct.ext' fun b x ↦ (by change b ⊗ₜ (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ) • x) = b ⊗ₜ x; rw [← MonoidAlgebra.one_def, one_smul]), map_mul' := fun g₁ g₂ ↦ TensorProduct.ext' fun b x ↦ (by change b ⊗ₜ (MonoidAlgebra.single (g₁ * g₂) (1 : ℤ) • x) = b ⊗ₜ (MonoidAlgebra.single g₁ (1 : ℤ) • (MonoidAlgebra.single g₂ (1 : ℤ) • x)); rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]) }
  MonoidAlgebra.liftNCRingHom fA ψ fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ rfl

private lemma twoMinusLiftNC_single (M : Type*) [AddCommGroup M] [Module ℤ[H ≃ₐ[F] H] M] (g : H ≃ₐ[F] H) (a b : ℤ_[2]) (x : minusQuot (F := F) (H := H) M) :
    twoMinusLiftNC (F := F) (H := H) M (MonoidAlgebra.single g a) (b ⊗ₜ x) = (a * b) ⊗ₜ (MonoidAlgebra.single g (1 : ℤ) • x) := by
  dsimp only [twoMinusLiftNC]; erw [MonoidAlgebra.liftNCRingHom_single]; rfl

private def twoMinusAct (M : Type*) [AddCommGroup M] [Module ℤ[H ≃ₐ[F] H] M] : twoMinusGroupRing F H →+* Module.End ℤ (ℤ_[2] ⊗[ℤ] minusQuot (F := F) (H := H) M) :=
  Ideal.Quotient.lift _ (twoMinusLiftNC (F := F) (H := H) M) fun r hr ↦ by
    rw [Ideal.mem_span_singleton] at hr; obtain ⟨s, rfl⟩ := hr; rw [map_mul, map_add]
    have h0 : twoMinusLiftNC (F := F) (H := H) M 1 + twoMinusLiftNC (F := F) (H := H) M (MonoidAlgebra.single (cmConjAut F H) 1) = 0 := by
      refine TensorProduct.ext' fun b x ↦ ?_; obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have hz : Submodule.Quotient.mk (p := LinearMap.range (oneAddConj (F := F) (H := H) M)) (m + MonoidAlgebra.single (cmConjAut F H) (1 : ℤ) • m) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, rfl⟩
      change (twoMinusLiftNC (F := F) (H := H) M 1) (b ⊗ₜ Submodule.Quotient.mk m) + (twoMinusLiftNC (F := F) (H := H) M (MonoidAlgebra.single (cmConjAut F H) 1)) (b ⊗ₜ Submodule.Quotient.mk m) = (0 : Module.End ℤ _) (b ⊗ₜ Submodule.Quotient.mk m)
      rw [LinearMap.zero_apply, map_one, one_apply_eq_self, twoMinusLiftNC_single, one_mul, ← TensorProduct.tmul_add, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add, hz, TensorProduct.tmul_zero]
    rw [← MonoidAlgebra.one_def, h0, zero_mul]

private def twoMinusTensorEquiv (M : Type*) [AddCommGroup M] [Module ℤ[H ≃ₐ[F] H] M] : twoMinusGroupRing F H ⊗[ℤ[H ≃ₐ[F] H]] M ≃+ ℤ_[2] ⊗[ℤ] minusQuot (F := F) (H := H) M :=
  let N := ℤ_[2] ⊗[ℤ] minusQuot (F := F) (H := H) M; let q : Submodule ℤ M := (LinearMap.range (oneAddConj (F := F) (H := H) M)).restrictScalars ℤ
  let mkL (a : ℤ_[2]) : M →ₗ[ℤ] twoMinusGroupRing F H ⊗[ℤ[H ≃ₐ[F] H]] M := (TensorProduct.mk ℤ[H ≃ₐ[F] H] (twoMinusGroupRing F H) M (algebraMap ℤ_[2] (twoMinusGroupRing F H) a)).restrictScalars ℤ
  have hk (a : ℤ_[2]) : q ≤ LinearMap.ker (mkL a) := fun m ⟨y, hy⟩ ↦ by
    change algebraMap ℤ_[2] (twoMinusGroupRing F H) a ⊗ₜ[ℤ[H ≃ₐ[F] H]] m = 0
    have h0 : algebraMap ℤ[H ≃ₐ[F] H] (twoMinusGroupRing F H) (MonoidAlgebra.single 1 (1 : ℤ) + MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) = 0 := (by change Ideal.Quotient.mk _ (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (algebraMap ℤ ℤ_[2]) _) = 0; rw [map_add, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapRingHom_single, map_one]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
    have h1 : m = (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ) + MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) • y := (by rw [← hy, oneAddConj]; simp [add_smul, ← MonoidAlgebra.one_def]); rw [h1, ← TensorProduct.smul_tmul, Algebra.smul_def, h0, zero_mul, TensorProduct.zero_tmul]
  let inv : N →ₗ[ℤ] twoMinusGroupRing F H ⊗[ℤ[H ≃ₐ[F] H]] M := TensorProduct.lift
    { toFun := fun a ↦ Submodule.liftQ q (mkL a) (hk a)
      map_add' := fun a b ↦ LinearMap.ext fun x ↦ (by obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x; change algebraMap ℤ_[2] (twoMinusGroupRing F H) (a + b) ⊗ₜ[ℤ[H ≃ₐ[F] H]] m = _; rw [map_add, TensorProduct.add_tmul]; rfl)
      map_smul' := fun n a ↦ LinearMap.ext fun x ↦ (by obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x; change algebraMap ℤ_[2] (twoMinusGroupRing F H) (n • a) ⊗ₜ[ℤ[H ≃ₐ[F] H]] m = n • (algebraMap ℤ_[2] (twoMinusGroupRing F H) a ⊗ₜ[ℤ[H ≃ₐ[F] H]] m); rw [map_zsmul]; exact (map_zsmul ((TensorProduct.mk ℤ[H ≃ₐ[F] H] (twoMinusGroupRing F H) M).flip m |>.restrictScalars ℤ) n _).symm) }
  let act := twoMinusAct (F := F) (H := H) M
  have hact (g : H ≃ₐ[F] H) (a b : ℤ_[2]) (x : minusQuot (F := F) (H := H) M) : act (Ideal.Quotient.mk _ (MonoidAlgebra.single g a)) (b ⊗ₜ x) = (a * b) ⊗ₜ (MonoidAlgebra.single g (1 : ℤ) • x) := (by dsimp only [act, twoMinusAct]; rw [Ideal.Quotient.lift_mk, twoMinusLiftNC_single])
  letI : Module ℤ[H ≃ₐ[F] H] N := Module.compHom N (act.comp (algebraMap ℤ[H ≃ₐ[F] H] (twoMinusGroupRing F H)))
  let η : M →ₗ[ℤ[H ≃ₐ[F] H]] N :=
    { toFun := fun m ↦ (1 : ℤ_[2]) ⊗ₜ Submodule.Quotient.mk m, map_add' := fun _ _ ↦ (by simp [TensorProduct.tmul_add])
      map_smul' := fun r m ↦ (by simp only [RingHom.id_apply]; induction r using MonoidAlgebra.induction_on with
        | of g =>
          have ha : algebraMap ℤ[H ≃ₐ[F] H] (twoMinusGroupRing F H) (MonoidAlgebra.single g (1 : ℤ)) = Ideal.Quotient.mk _ (MonoidAlgebra.single g (1 : ℤ_[2])) := (by change Ideal.Quotient.mk _ (MonoidAlgebra.mapRingHom _ (algebraMap ℤ ℤ_[2]) _) = _; rw [MonoidAlgebra.mapRingHom_single, map_one])
          change (1 : ℤ_[2]) ⊗ₜ Submodule.Quotient.mk (MonoidAlgebra.of ℤ _ g • m) = act (algebraMap _ _ (MonoidAlgebra.of ℤ _ g)) ((1 : ℤ_[2]) ⊗ₜ Submodule.Quotient.mk m); rw [MonoidAlgebra.of_apply, ha, hact, mul_one, Submodule.Quotient.mk_smul]
        | add _ _ ih₁ ih₂ => simp only [add_smul, Submodule.Quotient.mk_add, TensorProduct.tmul_add, ih₁, ih₂]
        | smul n r ih =>
          rw [smul_assoc, Submodule.Quotient.mk_smul]; have hmk : (1 : ℤ_[2]) ⊗ₜ[ℤ] (n • Submodule.Quotient.mk (r • m)) = n • ((1 : ℤ_[2]) ⊗ₜ[ℤ] Submodule.Quotient.mk (r • m)) := map_zsmul (TensorProduct.mk ℤ ℤ_[2] (minusQuot (F := F) (H := H) M) (1 : ℤ_[2])) n (Submodule.Quotient.mk (r • m))
          have ha : algebraMap ℤ[H ≃ₐ[F] H] (twoMinusGroupRing F H) (n • r) = n • algebraMap ℤ[H ≃ₐ[F] H] (twoMinusGroupRing F H) r := map_zsmul (algebraMap ℤ[H ≃ₐ[F] H] (twoMinusGroupRing F H)).toAddMonoidHom n r
          have hactz : ∀ y : twoMinusGroupRing F H, act (n • y) = n • act y := fun y ↦ map_zsmul act.toAddMonoidHom n y
          change (1 : ℤ_[2]) ⊗ₜ[ℤ] (n • Submodule.Quotient.mk (r • m)) = act (algebraMap _ _ (n • r)) _; rw [hmk, ih, ha, hactz]; rfl) }
  let fwd : twoMinusGroupRing F H ⊗[ℤ[H ≃ₐ[F] H]] M →ₗ[ℤ] N := (TensorProduct.lift
    { toFun := fun x ↦ { toFun := fun m ↦ act x (η m), map_add' := fun _ _ ↦ (by simp [map_add]), map_smul' := fun r m ↦ (by simp only [RingHom.id_apply, map_smul]; change act x (act _ (η m)) = act _ (act x (η m)); rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp]) }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ (by simp [map_add]), map_smul' := fun r x ↦ LinearMap.ext fun m ↦ (by simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]; change act (algebraMap _ _ r * x) (η m) = act _ (act x (η m)); rw [map_mul, mul_apply_eq_comp]) }).restrictScalars ℤ
  (LinearEquiv.ofLinearMap fwd inv
    (TensorProduct.ext' fun a x ↦ by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have ha : algebraMap ℤ_[2] (twoMinusGroupRing F H) a = Ideal.Quotient.mk _ (MonoidAlgebra.single (1 : H ≃ₐ[F] H) a) := (by change Ideal.Quotient.mk _ (algebraMap ℤ_[2] _ a) = _; rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one])
      change act (algebraMap ℤ_[2] (twoMinusGroupRing F H) a) ((1 : ℤ_[2]) ⊗ₜ Submodule.Quotient.mk m) = a ⊗ₜ Submodule.Quotient.mk m; rw [ha, hact, mul_one, ← MonoidAlgebra.one_def, one_smul])
    (LinearMap.ext fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.comp_apply, LinearMap.id_apply] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
      | tmul x m =>
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        induction f using MonoidAlgebra.induction_linear with
        | zero => simp [TensorProduct.zero_tmul]
        | add f₁ f₂ ih₁ ih₂ => simp only [LinearMap.comp_apply, LinearMap.id_apply] at ih₁ ih₂ ⊢; rw [map_add, TensorProduct.add_tmul, map_add, map_add, ih₁, ih₂]
        | single g a =>
          simp only [LinearMap.comp_apply, LinearMap.id_apply]
          have hs : Ideal.Quotient.mk _ (MonoidAlgebra.single g a) = algebraMap ℤ[H ≃ₐ[F] H] (twoMinusGroupRing F H) (MonoidAlgebra.single g (1 : ℤ)) * algebraMap ℤ_[2] (twoMinusGroupRing F H) a := (by change _ = Ideal.Quotient.mk _ (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (algebraMap ℤ ℤ_[2]) (MonoidAlgebra.single g 1) * MonoidAlgebra.single 1 a); rw [MonoidAlgebra.mapRingHom_single, map_one, MonoidAlgebra.single_mul_single, one_mul, mul_one])
          have hfwd : fwd (Ideal.Quotient.mk _ (MonoidAlgebra.single g a) ⊗ₜ m) = a ⊗ₜ Submodule.Quotient.mk (MonoidAlgebra.single g (1 : ℤ) • m) := (by change act _ ((1 : ℤ_[2]) ⊗ₜ Submodule.Quotient.mk m) = _; rw [hact, mul_one, Submodule.Quotient.mk_smul])
          rw [hfwd]; change algebraMap ℤ_[2] (twoMinusGroupRing F H) a ⊗ₜ[ℤ[H ≃ₐ[F] H]] (MonoidAlgebra.single g 1 • m) = _; rw [← TensorProduct.smul_tmul, Algebra.smul_def, ← hs])).toAddEquiv

private lemma twoMinusTensorEquiv_symm_tmul (M : Type*) [AddCommGroup M] [Module ℤ[H ≃ₐ[F] H] M] (a : ℤ_[2]) (m : M) :
    (twoMinusTensorEquiv (F := F) (H := H) M).symm (a ⊗ₜ Submodule.Quotient.mk m) = algebraMap ℤ_[2] (twoMinusGroupRing F H) a ⊗ₜ[ℤ[H ≃ₐ[F] H]] m := by
  refine (AddEquiv.symm_apply_eq _).mpr ?_; symm
  have ha : algebraMap ℤ_[2] (twoMinusGroupRing F H) a = Ideal.Quotient.mk _ (MonoidAlgebra.single (1 : H ≃ₐ[F] H) a) := (by change Ideal.Quotient.mk _ (algebraMap ℤ_[2] _ a) = _; rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one])
  change (twoMinusAct (F := F) (H := H) M) (algebraMap ℤ_[2] (twoMinusGroupRing F H) a) ((1 : ℤ_[2]) ⊗ₜ Submodule.Quotient.mk m) = _
  rw [ha]; dsimp only [twoMinusAct]; rw [Ideal.Quotient.lift_mk, twoMinusLiftNC_single, mul_one, ← MonoidAlgebra.one_def, one_smul]

private lemma twoMinusTensorEquiv_baseChange {A B : Type*} [AddCommGroup A] [Module ℤ[H ≃ₐ[F] H] A] [AddCommGroup B] [Module ℤ[H ≃ₐ[F] H] B] (f : A →ₗ[ℤ[H ≃ₐ[F] H]] B)
    (x : twoMinusGroupRing F H ⊗[ℤ[H ≃ₐ[F] H]] A) : twoMinusTensorEquiv B (f.baseChange (twoMinusGroupRing F H) x) = ((minusQuotMap (F := F) (H := H) f).restrictScalars ℤ).lTensor ℤ_[2] (twoMinusTensorEquiv A x) := by
  obtain ⟨y, rfl⟩ := (twoMinusTensorEquiv A).symm.surjective x; rw [AddEquiv.apply_symm_apply]; refine (AddEquiv.eq_symm_apply (twoMinusTensorEquiv B)).mp ?_
  induction y using TensorProduct.inductionOn with
  | tmul _ q => obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q; simp [twoMinusTensorEquiv_symm_tmul, minusQuotMap]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

omit [NumberField F] [NumberField.IsTotallyReal F] [NumberField.IsCMField H] [IsAbelianGalois F H] in
private lemma placesAbove_empty_finite (S : Finset (HeightOneSpectrum (𝓞 F))) : Finite (PlacesAbove F H ∅ S) := by
  have : IsEmpty ↥(infPlacesAbove F H ∅) := ⟨fun ⟨_, hw⟩ ↦ by simp [infPlacesAbove] at hw⟩; have := (HeightOneSpectrum.primesAbove_finite (𝓞 F) (𝓞 H) S.finite_toSet).to_subtype; infer_instance

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] [IsAbelianGalois F H] in
private lemma card_placesAbove_empty (S : Finset (HeightOneSpectrum (𝓞 F))) : Nat.card (PlacesAbove F H ∅ S) = (ClassNumber.primesAboveFinset F H S).card := by
  have := placesAbove_empty_finite (F := F) (H := H) S; have : IsEmpty ↥(infPlacesAbove F H ∅) := ⟨fun ⟨_, hw⟩ ↦ by simp [infPlacesAbove] at hw⟩
  let e : PlacesAbove F H ∅ S ≃ ClassNumber.primesAboveFinset F H S := (Equiv.emptySum _ _).trans (Equiv.subtypeEquivRight fun w ↦ by rw [HeightOneSpectrum.mem_primesAbove_iff, Finset.mem_coe, ClassNumber.mem_primesAboveFinset_iff]; exact ⟨fun hw ↦ ⟨w.under (𝓞 F), hw, (ClassNumber.under_eq_iff_liesOver F H _ w).mp rfl⟩, fun ⟨v, hv, hlo⟩ ↦ (ClassNumber.under_eq_iff_liesOver F H v w).mpr hlo ▸ hv⟩)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] [IsAbelianGalois F H] in
private lemma exists_placesAbove_empty (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : S.Nonempty) : Nonempty (PlacesAbove F H ∅ S) := by
  obtain ⟨v, hv⟩ := hS; obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 H)))
  exact ⟨Sum.inr ⟨⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, by rw [HeightOneSpectrum.mem_primesAbove_iff, Finset.mem_coe]; rwa [(ClassNumber.under_eq_iff_liesOver F H v _).mpr hQlo]⟩⟩

omit [IsAbelianGalois F H] in
private lemma coeff_ofMulAction_cmConjAut (S : Finset (HeightOneSpectrum (𝓞 F))) (f : MonoidAlgebra ℤ (PlacesAbove F H ∅ S)) (u : PlacesAbove F H ∅ S) :
    (Representation.ofMulAction ℤ (H ≃ₐ[F] H) (PlacesAbove F H ∅ S) (cmConjAut F H) f).coeff u = f.coeff (cmConjAut F H • u) := by
  have hcoeff : (Representation.ofMulAction ℤ (H ≃ₐ[F] H) (PlacesAbove F H ∅ S) (cmConjAut F H) f).coeff = Finsupp.mapDomain (cmConjAut F H • ·) f.coeff := (by simp [Representation.ofMulAction_def])
  have hinj : Function.Injective (fun w : PlacesAbove F H ∅ S ↦ cmConjAut F H • w) := fun _ _ h ↦ by simpa [← mul_smul, cmConjAut_mul_self] using congrArg (cmConjAut F H • ·) h
  have hu : u = cmConjAut F H • (cmConjAut F H • u) := (by rw [← mul_smul, cmConjAut_mul_self, one_smul]); rw [hcoeff]; conv_lhs => rw [hu]; exact Finsupp.mapDomain_apply_of_injective hinj f.coeff (cmConjAut F H • u)

omit [NumberField F] [NumberField.IsTotallyReal F] [NumberField H] [NumberField.IsCMField H] [IsAbelianGalois F H] in
private lemma coeff_finset_sum {α : Type*} (S : Finset (HeightOneSpectrum (𝓞 F))) (s : Finset α) (f : α → MonoidAlgebra ℤ (PlacesAbove F H ∅ S)) (u : PlacesAbove F H ∅ S) :
    (∑ i ∈ s, f i).coeff u = ∑ i ∈ s, (f i).coeff u :=
  map_sum (AddMonoidHom.mk (ZeroHom.mk (fun x : MonoidAlgebra ℤ _ ↦ x.coeff u) (by simp)) (fun x y ↦ by simp [MonoidAlgebra.coeff_add])) f s

omit [IsAbelianGalois F H] in
private lemma exists_one_sub_conj_eq_of_fixed {S : Finset (HeightOneSpectrum (𝓞 F))} (w₀ : PlacesAbove F H ∅ S) (hw₀ : cmConjAut F H • w₀ = w₀) (x : degreeZeroPlacesModule F H ∅ S)
    (hx : x + MonoidAlgebra.single (cmConjAut F H) (1 : ℤ) • x = 0) : ∃ x' : degreeZeroPlacesModule F H ∅ S, x' - MonoidAlgebra.single (cmConjAut F H) (1 : ℤ) • x' = x := by
  classical
  have := placesAbove_empty_finite (F := F) (H := H) S; let _ : Fintype (PlacesAbove F H ∅ S) := Fintype.ofFinite _; let ρ := (TauCeti.augmentationSubrepresentation ℤ (H ≃ₐ[F] H) (PlacesAbove F H ∅ S)).toRepresentation; let v := ρ.asModuleEquiv x
  have hv_act (u : PlacesAbove F H ∅ S) : v.1.coeff (cmConjAut F H • u) = -v.1.coeff u := by
    have h0 := congrArg (fun z ↦ (ρ.asModuleEquiv z).1.coeff u) hx; rw [map_add, map_zero, Submodule.coe_zero, MonoidAlgebra.coeff_zero, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul] at h0
    change v.1.coeff u + (Representation.ofMulAction ℤ _ _ (cmConjAut F H) v.1).coeff u = 0 at h0; rw [coeff_ofMulAction_cmConjAut] at h0; omega
  let y₀ : MonoidAlgebra ℤ (PlacesAbove F H ∅ S) := ∑ w : PlacesAbove F H ∅ S, if WellOrderingRel w (cmConjAut F H • w) then MonoidAlgebra.single w (v.1.coeff w) else 0
  have h1 : ∀ u, (y₀.coeff u = if WellOrderingRel u (cmConjAut F H • u) then v.1.coeff u else 0) := fun u ↦ by dsimp only [y₀]; rw [coeff_finset_sum, Finset.sum_eq_single u (fun w _ hwu ↦ by by_cases h : WellOrderingRel w (cmConjAut F H • w) <;> simp [h, hwu]) (fun hu ↦ False.elim (hu (Finset.mem_univ u)))]; by_cases h : WellOrderingRel u (cmConjAut F H • u) <;> simp [h, MonoidAlgebra.coeff_single]
  rename' h1 => hy₀
  let y := y₀ - ((MonoidAlgebra.basis (PlacesAbove F H ∅ S) ℤ).sumCoords y₀) • MonoidAlgebra.single w₀ (1 : ℤ)
  have hy_mem : y ∈ TauCeti.augmentationSubrepresentation ℤ (H ≃ₐ[F] H) (PlacesAbove F H ∅ S) := (by rw [TauCeti.mem_augmentationSubrepresentation_iff, map_sub, map_zsmul]; simp)
  refine ⟨ρ.asModuleEquiv.symm ⟨y, hy_mem⟩, ρ.asModuleEquiv.injective <| Subtype.ext ?_⟩
  rw [map_sub, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul, LinearEquiv.apply_symm_apply]
  ext u; change y.coeff u - (Representation.ofMulAction ℤ _ _ (cmConjAut F H) y).coeff u = v.1.coeff u; rw [coeff_ofMulAction_cmConjAut]
  have hy_sub : y.coeff u - y.coeff (cmConjAut F H • u) = y₀.coeff u - y₀.coeff (cmConjAut F H • u) := by
    simp only [y, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_smul]
    have hc : cmConjAut F H • u = w₀ ↔ u = w₀ := ⟨fun h ↦ by simpa [hw₀, ← mul_smul, cmConjAut_mul_self] using congrArg (cmConjAut F H • ·) h, fun h ↦ by rw [h, hw₀]⟩
    by_cases h1 : u = w₀; · rw [hc.mpr h1, h1]; simp
    have h1' : cmConjAut F H • u ≠ w₀ := fun h ↦ h1 (hc.mp h); simp [Ne.symm h1, Ne.symm h1']
  rw [hy_sub, hy₀ u, hy₀ (cmConjAut F H • u), ← mul_smul, cmConjAut_mul_self, one_smul, hv_act u]
  rcases trichotomous_of WellOrderingRel u (cmConjAut F H • u) with h1 | h1 | h1
  · simp [h1, asymm h1]
  · have h3 : v.1.coeff u = 0 := (by have := hv_act u; rw [← h1] at this; omega); simp [← h1, irrefl u, h3]
  · simp [h1, asymm h1]

private lemma ker_minusQuotMap_aux {S : Finset (HeightOneSpectrum (𝓞 F))} {A B : Type*} [AddCommGroup A] [Module ℤ[H ≃ₐ[F] H] A] [AddCommGroup B] [Module ℤ[H ≃ₐ[F] H] B] {i : A →ₗ[ℤ[H ≃ₐ[F] H]] B}
    {p : B →ₗ[ℤ[H ≃ₐ[F] H]] degreeZeroPlacesModule F H ∅ S} (hex : Function.Exact i p) {a : A} (ha : (minusQuotMap (F := F) (H := H) i).restrictScalars ℤ (Submodule.Quotient.mk a) = 0) :
    ∃ b : B, oneAddConj (F := F) (H := H) B b = i a ∧ p b + MonoidAlgebra.single (cmConjAut F H) (1 : ℤ) • p b = 0 := by
  rw [LinearMap.coe_restrictScalars, minusQuotMap, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at ha; obtain ⟨b, hb⟩ := ha
  exact ⟨b, hb, by have h : p (oneAddConj (F := F) (H := H) B b) = 0 := hb ▸ (hex (i a)).mpr ⟨a, rfl⟩; simpa [oneAddConj] using h⟩

/-- **BS2 Lemma 2.4(1)** (`L224`): for any short exact sequence `0 → A → B → X_{H, S} → 0` of
`ℤ[G]`-modules with `S.Nonempty`, multiplication by `2` kills `ker(A_{2,-} → B_{2,-})`. -/
theorem two_smul_ker_baseChange_twoMinus {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hS : S.Nonempty)
    {A B : Type*} [AddCommGroup A] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) A]
    [AddCommGroup B] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) B]
    {i : A →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] B}
    {p : B →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] degreeZeroPlacesModule F H ∅ S}
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : Function.Exact i p)
    {x : twoMinusGroupRing F H ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] A}
    (hx : i.baseChange (twoMinusGroupRing F H) x = 0) :
    (2 : twoMinusGroupRing F H) • x = 0 := by
  let _ := hS; let _ := hp; let f := (minusQuotMap (F := F) (H := H) i).restrictScalars ℤ
  have hker2 : ∀ k ∈ LinearMap.ker f, (2 : ℤ) • k = 0 := fun k hk ↦ by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ k; obtain ⟨b, hb, hp0⟩ := ker_minusQuotMap_aux hex hk; let b₂ : B := b - MonoidAlgebra.single (cmConjAut F H) (1 : ℤ) • b
    have hb₂_act : oneAddConj (F := F) (H := H) B b₂ = 0 := (by simp only [b₂, oneAddConj, LinearMap.add_apply, LinearMap.id_apply, Algebra.lsmul_coe, smul_sub, ← mul_smul, MonoidAlgebra.single_mul_single, cmConjAut_mul_self, mul_one, ← MonoidAlgebra.one_def, one_smul]; abel)
    have hpb₂ : p b₂ = (2 : ℤ) • p b := (by simp only [b₂, map_sub, map_smul, eq_neg_of_add_eq_zero_right hp0, sub_neg_eq_add, two_zsmul])
    obtain ⟨a', ha'⟩ := (hex ((2 : ℤ) • b - b₂)).mp (by simp [hpb₂])
    have hi2 : i (oneAddConj (F := F) (H := H) A a') = i ((2 : ℤ) • a) := (by have h1 : i (oneAddConj (F := F) (H := H) A a') = oneAddConj (F := F) (H := H) B (i a') := (by simp [oneAddConj]); rw [h1, ha', map_sub, map_zsmul, hb, hb₂_act, sub_zero, map_zsmul])
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact ⟨a', hi hi2⟩
  let y := twoMinusTensorEquiv (F := F) (H := H) A x; have hy : f.lTensor ℤ_[2] y = 0 := (by rw [← twoMinusTensorEquiv_baseChange, hx, map_zero])
  obtain ⟨z, hz⟩ := (Module.Flat.lTensor_exact ℤ_[2] (LinearMap.exact_subtype_ker_map f) y).mp hy
  have hz2 : ∀ w : ℤ_[2] ⊗[ℤ] LinearMap.ker f, (2 : ℤ) • w = 0 := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul a k => have hk0 : (2 : ℤ) • k = 0 := Subtype.ext (hker2 k.1 k.2); change (2 : ℤ) • ((TensorProduct.mk ℤ ℤ_[2] _ a) k) = 0; rw [← map_zsmul, hk0, map_zero]
    | add _ _ ih₁ ih₂ => rw [smul_add, ih₁, ih₂, add_zero]
  have hy2 : (2 : ℕ) • y = 0 := (by change (2 : ℤ) • y = 0; rw [← hz, ← map_zsmul, hz2 z, map_zero])
  apply (twoMinusTensorEquiv (F := F) (H := H) A).injective; rw [two_smul, ← two_nsmul, map_nsmul, hy2, map_zero]

/-- **BS2 Lemma 2.4(2)** (`L225–227`): if `cmConjAut F H` fixes at least one place above `S`,
then `A_{2,-} → B_{2,-}` is injective. -/
theorem injective_baseChange_twoMinus_of_fixed {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hfix : ∃ w : PlacesAbove F H ∅ S, cmConjAut F H • w = w)
    {A B : Type*} [AddCommGroup A] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) A]
    [AddCommGroup B] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) B]
    {i : A →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] B}
    {p : B →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] degreeZeroPlacesModule F H ∅ S}
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : Function.Exact i p) :
    Function.Injective (i.baseChange (twoMinusGroupRing F H)) := by
  obtain ⟨w₀, hw₀⟩ := hfix; let f := (minusQuotMap (F := F) (H := H) i).restrictScalars ℤ
  have hf_inj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun q hq ↦ by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q; obtain ⟨b, hb, hp0⟩ := ker_minusQuotMap_aux hex hq
    obtain ⟨x', hx'⟩ := exists_one_sub_conj_eq_of_fixed w₀ hw₀ (p b) hp0; obtain ⟨b₀, hb₀⟩ := hp x'; let b₂ : B := b₀ - MonoidAlgebra.single (cmConjAut F H) (1 : ℤ) • b₀
    have hb₂_act : oneAddConj (F := F) (H := H) B b₂ = 0 := (by simp only [b₂, oneAddConj, LinearMap.add_apply, LinearMap.id_apply, Algebra.lsmul_coe, smul_sub, ← mul_smul, MonoidAlgebra.single_mul_single, cmConjAut_mul_self, mul_one, ← MonoidAlgebra.one_def, one_smul]; abel)
    obtain ⟨a', ha'⟩ := (hex (b - b₂)).mp (by simp only [b₂, map_sub, map_smul, hb₀, hx', sub_self])
    have hia : i (oneAddConj (F := F) (H := H) A a') = i a := (by have h1 : i (oneAddConj (F := F) (H := H) A a') = oneAddConj (F := F) (H := H) B (i a') := (by simp [oneAddConj]); rw [h1, ha', map_sub, hb₂_act, sub_zero, hb])
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a', hi hia⟩
  intro x₁ x₂ h; apply (twoMinusTensorEquiv (F := F) (H := H) A).injective; apply Module.Flat.lTensor_preserves_injective_linearMap f hf_inj; rw [← twoMinusTensorEquiv_baseChange, ← twoMinusTensorEquiv_baseChange, h]

/-- Exact order of `(X_{H, S})_{2,-}` when `S.Nonempty` and `cmConjAut F H` fixes every place
above `S`: `Finite` and `Nat.card = 2 ^ (#S_H - 1)` (BS2 `L356, L361`). -/
theorem finite_and_card_twoMinus_degreeZeroPlaces {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hS : S.Nonempty) (hfix : ∀ w : PlacesAbove F H ∅ S, cmConjAut F H • w = w) :
    Finite (twoMinusGroupRing F H ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
        degreeZeroPlacesModule F H ∅ S) ∧
      Nat.card (twoMinusGroupRing F H ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
          degreeZeroPlacesModule F H ∅ S) =
        2 ^ (Finset.card (ClassNumber.primesAboveFinset F H S) - 1) := by
  classical
  have := placesAbove_empty_finite (F := F) (H := H) S; let _ : Fintype (PlacesAbove F H ∅ S) := Fintype.ofFinite _; obtain ⟨w₀⟩ := exists_placesAbove_empty (F := F) (H := H) S hS; let W' := { w : PlacesAbove F H ∅ S // w ≠ w₀ }
  let ρ := (TauCeti.augmentationSubrepresentation ℤ (H ≃ₐ[F] H) (PlacesAbove F H ∅ S)).toRepresentation; let X := degreeZeroPlacesModule F H ∅ S
  have htriv (x : X) : MonoidAlgebra.single (cmConjAut F H) (1 : ℤ) • x = x := (by apply ρ.asModuleEquiv.injective; apply Subtype.ext; ext u; rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul]; change (Representation.ofMulAction ℤ _ _ (cmConjAut F H) (ρ.asModuleEquiv x).1).coeff u = _; rw [coeff_ofMulAction_cmConjAut, hfix u])
  let φ : X →+ (W' → ZMod 2) := { toFun := fun x w ↦ ((ρ.asModuleEquiv x).1.coeff w.1 : ZMod 2), map_zero' := (by ext w; simp only [map_zero, Submodule.coe_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply, Int.cast_zero, Pi.zero_apply]), map_add' := fun _ _ ↦ (by ext w; simp only [map_add, Submodule.coe_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add, Pi.add_apply]) }
  have hsurj : Function.Surjective φ := fun g ↦ by
    let y : MonoidAlgebra ℤ (PlacesAbove F H ∅ S) := ∑ w : W', (MonoidAlgebra.single w.1 ((g w).val : ℤ) - MonoidAlgebra.single w₀ ((g w).val : ℤ))
    have hy : y ∈ TauCeti.augmentationSubrepresentation ℤ (H ≃ₐ[F] H) (PlacesAbove F H ∅ S) := (by rw [TauCeti.mem_augmentationSubrepresentation_iff, map_sum]; simp [map_sub])
    refine ⟨ρ.asModuleEquiv.symm ⟨y, hy⟩, funext fun w ↦ ?_⟩; simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearEquiv.apply_symm_apply]; dsimp only [y]
    rw [coeff_finset_sum, Finset.sum_eq_single w (fun w' _ hne ↦ by simp [MonoidAlgebra.coeff_sub, Subtype.coe_ne_coe.mpr hne.symm, w.2.symm]) (fun hw ↦ False.elim (hw (Finset.mem_univ w)))]; simp [MonoidAlgebra.coeff_sub, w.2.symm]
  have hker : φ.ker = (LinearMap.range (oneAddConj (F := F) (H := H) X)).toAddSubgroup := by
    ext x; simp only [AddMonoidHom.mem_ker, funext_iff, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, Submodule.mem_toAddSubgroup, LinearMap.mem_range, oneAddConj, LinearMap.add_apply, LinearMap.id_apply, Algebra.lsmul_coe]
    refine ⟨fun hdvd ↦ ?_, fun ⟨y, hy⟩ w ↦ by rw [← hy, htriv, map_add, Submodule.coe_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, ← two_mul]; exact dvd_mul_right 2 _⟩
    have hsum0 : ∑ u : PlacesAbove F H ∅ S, (ρ.asModuleEquiv x).1.coeff u = 0 := (by have h := TauCeti.mem_augmentationSubrepresentation_iff.mp (ρ.asModuleEquiv x).2; simp only [Module.Basis.coe_sumCoords, MonoidAlgebra.basis_repr] at h; rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h)
    have hdvdAll (u : PlacesAbove F H ∅ S) : (2 : ℤ) ∣ (ρ.asModuleEquiv x).1.coeff u := by
      by_cases hu : u = w₀; swap; exact hdvd ⟨u, hu⟩
      rw [hu]; have hsum' : (ρ.asModuleEquiv x).1.coeff w₀ = - ∑ u ∈ Finset.univ.erase w₀, (ρ.asModuleEquiv x).1.coeff u := (by have := Finset.add_sum_erase Finset.univ (fun u ↦ (ρ.asModuleEquiv x).1.coeff u) (Finset.mem_univ w₀); omega); rw [hsum']; exact dvd_neg.mpr (Finset.dvd_sum fun u hu ↦ hdvd ⟨u, (Finset.mem_erase.mp hu).1⟩)
    let k : PlacesAbove F H ∅ S → ℤ := fun u ↦ (ρ.asModuleEquiv x).1.coeff u / 2; have hk (u) : (ρ.asModuleEquiv x).1.coeff u = 2 * k u := (Int.mul_ediv_cancel' (hdvdAll u)).symm
    let y : MonoidAlgebra ℤ (PlacesAbove F H ∅ S) := ∑ u, MonoidAlgebra.single u (k u); have hyc (u) : y.coeff u = k u := (by rw [coeff_finset_sum]; simp [Finsupp.single_apply])
    have hsumk : ∑ u, k u = 0 := (by have h2 : 2 * ∑ u, k u = 0 := (Finset.mul_sum _ _ _).trans ((Finset.sum_congr rfl fun u _ ↦ (hk u).symm).trans hsum0); omega)
    have hy_mem : y ∈ TauCeti.augmentationSubrepresentation ℤ (H ≃ₐ[F] H) (PlacesAbove F H ∅ S) := (by rw [TauCeti.mem_augmentationSubrepresentation_iff, map_sum]; simp [hsumk])
    refine ⟨ρ.asModuleEquiv.symm ⟨y, hy_mem⟩, ρ.asModuleEquiv.injective <| Subtype.ext <| by ext u; rw [htriv, map_add, LinearEquiv.apply_symm_apply, Submodule.coe_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hyc, hk]; ring⟩
  let eQuot : minusQuot (F := F) (H := H) X ≃+ (W' → ZMod 2) := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
  have : Finite (minusQuot (F := F) (H := H) X) := eQuot.symm.toEquiv.finite_iff.mp inferInstance; have hexp : AddMonoid.ExponentExists (minusQuot (F := F) (H := H) X) := AddMonoid.ExponentExists.of_finite
  have htop : AddCommGroup.primaryComponent (minusQuot (F := F) (H := H) X) 2 = ⊤ := by ext q; simp only [AddSubgroup.mem_top, iff_true, AddCommGroup.mem_primaryComponent]; refine ⟨1, eQuot.injective ?_⟩; ext w; rw [pow_one, map_nsmul, map_zero]; change 2 • eQuot q w = 0; rw [nsmul_eq_mul]; exact mul_eq_zero_of_left (by decide : (2 : ZMod 2) = 0) _
  let eAll := (twoMinusTensorEquiv (F := F) (H := H) X).trans ((TauCeti.AddCommGroup.primaryComponentEquivPadicIntTensor 2 _ hexp).symm.trans ((AddEquiv.addSubgroupCongr htop).trans (AddSubgroup.topEquiv.trans eQuot)))
  refine ⟨eAll.symm.toEquiv.finite_iff.mp inferInstance, ?_⟩; rw [Nat.card_congr eAll.toEquiv, Nat.card_fun, Nat.card_zmod]
  have hcardW' : Nat.card W' = Nat.card (PlacesAbove F H ∅ S) - 1 := (by simp only [W', Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]); rw [hcardW', card_placesAbove_empty]

private def minusQuotRayEquiv (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    minusQuot (F := F) (H := H) (rayClassSModule F H S T) ≃+ Additive (RayClassGroupS F H S T ⧸ (MonoidHom.id (RayClassGroupS F H S T) * rayClassAutS F H S T (cmConjAut F H)).range) :=
  let f : RayClassGroupS F H S T →* RayClassGroupS F H S T := MonoidHom.id (RayClassGroupS F H S T) * rayClassAutS F H S T (cmConjAut F H); let ρ := rayClassSRep F H S T
  let ψ : rayClassSModule F H S T →+ Additive (RayClassGroupS F H S T ⧸ f.range) := { toFun := fun m ↦ Additive.ofMul (QuotientGroup.mk (Additive.toMul (ρ.asModuleEquiv m))), map_zero' := (by rw [map_zero]; rfl), map_add' := fun _ _ ↦ (by rw [map_add, toMul_add, QuotientGroup.mk_mul]; rfl) }
  have hsurj : Function.Surjective ψ := fun q ↦ by obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul q); exact ⟨ρ.asModuleEquiv.symm (Additive.ofMul y), Additive.toMul.injective (by dsimp [ψ]; rw [LinearEquiv.apply_symm_apply, toMul_ofMul, hy])⟩
  have hact (n : rayClassSModule F H S T) : f (Additive.toMul (ρ.asModuleEquiv n)) = Additive.toMul (ρ.asModuleEquiv (oneAddConj (F := F) (H := H) (rayClassSModule F H S T) n)) := (by simp only [oneAddConj, LinearMap.add_apply, LinearMap.id_apply, Algebra.lsmul_coe, map_add, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul]; rfl)
  have hker : ψ.ker = (LinearMap.range (oneAddConj (F := F) (H := H) (rayClassSModule F H S T))).toAddSubgroup := by
    ext m; simp only [AddMonoidHom.mem_ker, ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ofMul_eq_zero, QuotientGroup.eq_one_iff, MonoidHom.mem_range, Submodule.mem_toAddSubgroup, LinearMap.mem_range]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨ρ.asModuleEquiv.symm (Additive.ofMul y), ρ.asModuleEquiv.injective <| Additive.toMul.injective (by rw [← hact, LinearEquiv.apply_symm_apply]; exact hy)⟩, fun ⟨n, hn⟩ ↦ ⟨Additive.toMul (ρ.asModuleEquiv n), hn ▸ hact n⟩⟩
  (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)

private def twoMinusRayEquiv (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    twoMinusGroupRing F H ⊗[ℤ[H ≃ₐ[F] H]] rayClassSModule F H S T ≃+ AddCommGroup.primaryComponent (Additive (RayClassGroupS F H S T ⧸ (MonoidHom.id (RayClassGroupS F H S T) * rayClassAutS F H S T (cmConjAut F H)).range)) 2 :=
  let Q := RayClassGroupS F H S T ⧸ (MonoidHom.id (RayClassGroupS F H S T) * rayClassAutS F H S T (cmConjAut F H)).range; have hexp : AddMonoid.ExponentExists (Additive Q) := AddMonoid.ExponentExists.of_finite
  ((twoMinusTensorEquiv (F := F) (H := H) (rayClassSModule F H S T)).trans (LinearEquiv.lTensor ℤ_[2] (minusQuotRayEquiv S T).toIntLinearEquiv).toAddEquiv).trans (TauCeti.AddCommGroup.primaryComponentEquivPadicIntTensor 2 (Additive Q) hexp).symm

/-- Exact order of `Cl_S^T(H)_{2,-}`: `Finite` and
`Nat.card = 2 ^ v_2(#(Cl_S^T(H) / (1 + c) Cl_S^T(H)))`. -/
theorem finite_and_card_twoMinus_rayClassSModule (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    Finite (twoMinusGroupRing F H ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] rayClassSModule F H S T) ∧
      Nat.card (twoMinusGroupRing F H ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] rayClassSModule F H S T) =
        2 ^ padicValNat 2 (Nat.card (RayClassGroupS F H S T ⧸
          (MonoidHom.id (RayClassGroupS F H S T) *
            rayClassAutS F H S T (cmConjAut F H)).range)) := by
  let Q := RayClassGroupS F H S T ⧸ (MonoidHom.id (RayClassGroupS F H S T) * rayClassAutS F H S T (cmConjAut F H)).range; let e := twoMinusRayEquiv (F := F) (H := H) S T
  let e3 : AddCommGroup.primaryComponent (Additive Q) 2 ≃ CommGroup.primaryComponent Q 2 := ⟨fun ⟨x, hx⟩ ↦ ⟨Additive.toMul x, hx⟩, fun ⟨y, hy⟩ ↦ ⟨Additive.ofMul y, hy⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨e.symm.toEquiv.finite_iff.mp inferInstance, ?_⟩; rw [Nat.card_congr (e.toEquiv.trans e3)]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := Q)
  have hdvd1 : Nat.card P ∣ Nat.card (CommGroup.primaryComponent Q 2) := Subgroup.card_dvd_of_le fun g hg ↦ CommGroup.mem_primaryComponent.mpr (by obtain ⟨k, hk⟩ := P.isPGroup ⟨g, hg⟩; exact ⟨k, congrArg Subtype.val hk⟩)
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (CommGroup.primaryComponent.isPGroup (G := Q) (p := 2))
  have hk_le : k ≤ padicValNat 2 (Nat.card Q) := (by rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_two]; exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two Nat.card_pos.ne').mp (hk ▸ (CommGroup.primaryComponent Q 2).card_subgroup_dvd_card))
  have hP : Nat.card P = 2 ^ padicValNat 2 (Nat.card Q) := (by rw [Sylow.card_eq_multiplicity, Nat.factorization_def _ Nat.prime_two, Nat.padicValNat_def]); exact Nat.dvd_antisymm (hk ▸ Nat.pow_dvd_pow 2 hk_le) (hP ▸ hdvd1)

/-- A `2`-primary element of `Cl_S^T(H)` that vanishes in `Cl_S^T(H)_{2,-}` lies in
`(1 + c) Cl_S^T(H)`. -/
theorem mem_range_one_add_conj_of_tmul_eq_zero (S T : Finset (HeightOneSpectrum (𝓞 F)))
    {y : RayClassGroupS F H S T} (hy : ∃ k : ℕ, y ^ (2 ^ k) = 1)
    (h0 : (1 : twoMinusGroupRing F H) ⊗ₜ[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
        ((rayClassSRep F H S T).asModuleEquiv.symm (Additive.ofMul y)) = 0) :
    y ∈ (MonoidHom.id (RayClassGroupS F H S T) *
      rayClassAutS F H S T (cmConjAut F H)).range := by
  let Q := RayClassGroupS F H S T ⧸ (MonoidHom.id (RayClassGroupS F H S T) * rayClassAutS F H S T (cmConjAut F H)).range; let q : Additive Q := Additive.ofMul (QuotientGroup.mk y)
  have hq_mem : q ∈ AddCommGroup.primaryComponent (Additive Q) 2 := (by obtain ⟨k, hk⟩ := hy; refine AddCommGroup.mem_primaryComponent.mpr ⟨k, Additive.toMul.injective ?_⟩; change (QuotientGroup.mk y : Q) ^ 2 ^ k = 1; rw [← QuotientGroup.mk_pow, hk]; rfl)
  let e := twoMinusRayEquiv (F := F) (H := H) S T
  have himg : e.symm ⟨q, hq_mem⟩ = (1 : twoMinusGroupRing F H) ⊗ₜ[ℤ[H ≃ₐ[F] H]] ((rayClassSRep F H S T).asModuleEquiv.symm (Additive.ofMul y)) := by
    change (twoMinusTensorEquiv _).symm ((LinearEquiv.lTensor ℤ_[2] (minusQuotRayEquiv S T).symm.toIntLinearEquiv) (TauCeti.AddCommGroup.primaryComponentEquivPadicIntTensor 2 (Additive Q) _ ⟨q, hq_mem⟩)) = _; rw [TauCeti.AddCommGroup.primaryComponentEquivPadicIntTensor_apply]
    have hq_eq : (minusQuotRayEquiv S T).symm q = Submodule.Quotient.mk ((rayClassSRep F H S T).asModuleEquiv.symm (Additive.ofMul y)) := (by apply (minusQuotRayEquiv S T).injective; rw [AddEquiv.apply_symm_apply]; rfl)
    change (twoMinusTensorEquiv _).symm ((1 : ℤ_[2]) ⊗ₜ (minusQuotRayEquiv S T).symm q) = _; rw [hq_eq, twoMinusTensorEquiv_symm_tmul, map_one]
  rw [h0] at himg; exact (QuotientGroup.eq_one_iff y).mp (Additive.ofMul.injective (congrArg Subtype.val (e.symm.injective (himg.trans (map_zero e.symm).symm))))

end MinusExactness

/-! ### Component coinvariants for `RW : RitterWeissDatum₂` at `K_j = D.compField j` -/

section CompCoinvariants

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- **Component coinvariants order** (BS2 Lemma 2.2 + Prop. 4.1 `L352–356`): for `j ∈ D.hiRange`
and `K := D.compField j`, the module `R_{Φ_j} ⊗_{R_hi} (R_hi ⊗_{ℤ[G]} RW.Nabla)` is finite of
order `2 ^ ((#S_K - 1) + v_2(#(Cl_S^T(K) / (1 + c_K) Cl_S^T(K))))`. -/
theorem finite_and_card_comp_tensor_nabla (D : DyadicData F H)
    (RW : RitterWeissDatum₂ F H D.S D.T) {j : ℕ} (hj : j ∈ D.hiRange) :
    letI : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
    letI : Algebra (dyadicHiRing F H D.τ) (dyadicCompRing j) :=
      (D.dyadicHiRingToComp j hj).toRingHom.toAlgebra
    Finite (dyadicCompRing j ⊗[dyadicHiRing F H D.τ]
        (dyadicHiRing F H D.τ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla)) ∧
      Nat.card (dyadicCompRing j ⊗[dyadicHiRing F H D.τ]
          (dyadicHiRing F H D.τ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla)) =
        2 ^ (Finset.card (ClassNumber.primesAboveFinset F (D.compField j) D.S) - 1 +
          padicValNat 2 (Nat.card (RayClassGroupS F (D.compField j) D.S D.T ⧸
            (MonoidHom.id (RayClassGroupS F (D.compField j) D.S D.T) *
              rayClassAutS F (D.compField j) D.S D.T
                (cmConjAut F (D.compField j))).range))) := by
  let K := D.compField j; have : NumberField.IsCMField K := D.isCMField_compField hj; let _algHiComp : Algebra (dyadicHiRing F H D.τ) (dyadicCompRing j) := (D.dyadicHiRingToComp j hj).toRingHom.toAlgebra
  let _algGComp : Algebra ℤ[H ≃ₐ[F] H] (dyadicCompRing j) := ((D.dyadicHiRingToComp j hj).toRingHom.comp (algebraMap ℤ[H ≃ₐ[F] H] (dyadicHiRing F H D.τ))).toAlgebra; have : IsScalarTower ℤ[H ≃ₐ[F] H] (dyadicHiRing F H D.τ) (dyadicCompRing j) := IsScalarTower.of_algebraMap_eq' rfl
  let e1 := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ[H ≃ₐ[F] H] (dyadicHiRing F H D.τ) (dyadicCompRing j) (dyadicCompRing j) RW.Nabla; let _algGK : Algebra ℤ[H ≃ₐ[F] H] ℤ[K ≃ₐ[F] K] := (groupRingRestrict F H K).toAlgebra
  let _algGMinus : Algebra ℤ[H ≃ₐ[F] H] (twoMinusGroupRing F K) := ((algebraMap ℤ[K ≃ₐ[F] K] (twoMinusGroupRing F K)).comp (groupRingRestrict F H K)).toAlgebra; have : IsScalarTower ℤ[H ≃ₐ[F] H] ℤ[K ≃ₐ[F] K] (twoMinusGroupRing F K) := IsScalarTower.of_algebraMap_eq' rfl
  let eAlg : twoMinusGroupRing F K ≃ₐ[ℤ[H ≃ₐ[F] H]] dyadicCompRing j := { (D.compMinusEquiv hj).toRingEquiv with commutes' := fun x ↦ D.compMinusEquiv_algebraMap_restrict hj x }
  let e2 := TensorProduct.congr eAlg.toLinearEquiv (LinearEquiv.refl ℤ[H ≃ₐ[F] H] RW.Nabla); let e3 := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ[H ≃ₐ[F] H] ℤ[K ≃ₐ[F] K] (twoMinusGroupRing F K) (twoMinusGroupRing F K) RW.Nabla
  let eTotal := e1.toAddEquiv.trans (e2.symm.toAddEquiv.trans e3.symm.toAddEquiv); obtain ⟨i, p, hi, hp, hex⟩ := RW.coinvariants K
  have hfix : ∀ w : PlacesAbove F K ∅ D.S, cmConjAut F K • w = w := by
    rintro (⟨w, hw⟩ | ⟨w, hw⟩); · simp [infPlacesAbove] at hw
    refine congrArg Sum.inr (Subtype.ext (HeightOneSpectrum.ext ?_))
    have hlo : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := (ClassNumber.under_eq_iff_liesOver F K _ w).mp rfl; have hwS : w.under (𝓞 F) ∈ D.S := (by rw [HeightOneSpectrum.mem_primesAbove_iff, Finset.mem_coe] at hw; exact hw)
    have hin := D.cmConjAut_mem_inertia_compField hj (w.under (𝓞 F)) hwS w.asIdeal w.isPrime hlo; have hca (x : 𝓞 K) : cmConjAut F K • x = RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv x := Subtype.ext rfl
    rw [TauCeti.asIdeal_smul_primesAbove_ringOfIntegers, Ideal.pointwise_smul_def]
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by have hmem := w.asIdeal.add_mem (hin a) ha; change cmConjAut F K • a ∈ w.asIdeal; rw [hca]; simpa [sub_add_cancel] using hmem) fun a ha ↦ ?_
    let σ := RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv; have hσ2 : σ (σ a) = a := Subtype.ext (by change (cmConjAut F K) ((cmConjAut F K) (a : K)) = a; rw [← AlgEquiv.mul_apply, cmConjAut_mul_self, AlgEquiv.one_apply]); have hmem : σ a ∈ w.asIdeal := (by simpa [σ, sub_add_cancel] using w.asIdeal.add_mem (hin a) ha); rw [← hσ2]; exact Ideal.mem_map_of_mem _ hmem
  obtain ⟨w₀⟩ := exists_placesAbove_empty (F := F) (H := K) D.S D.S_nonempty; have hi' := injective_baseChange_twoMinus_of_fixed ⟨w₀, hfix w₀⟩ hi hp hex
  have hp' : Function.Surjective (p.baseChange (twoMinusGroupRing F K)) := LinearMap.lTensor_surjective _ hp; have hex' : Function.Exact (i.baseChange (twoMinusGroupRing F K)) (p.baseChange (twoMinusGroupRing F K)) := _root_.lTensor_exact (twoMinusGroupRing F K) hex hp
  let G := twoMinusGroupRing F K ⊗[ℤ[K ≃ₐ[F] K]] (ℤ[K ≃ₐ[F] K] ⊗[ℤ[H ≃ₐ[F] H]] RW.Nabla); let M₀ : AddSubgroup G := (i.baseChange (twoMinusGroupRing F K)).range.toAddSubgroup
  let eSub : twoMinusGroupRing F K ⊗[ℤ[K ≃ₐ[F] K]] rayClassSModule F K D.S D.T ≃+ M₀ := (LinearEquiv.ofInjective (i.baseChange (twoMinusGroupRing F K)) hi').toAddEquiv
  let eQuot : G ⧸ M₀ ≃+ twoMinusGroupRing F K ⊗[ℤ[K ≃ₐ[F] K]] degreeZeroPlacesModule F K ∅ D.S := (QuotientAddGroup.quotientAddEquivOfEq (congrArg Submodule.toAddSubgroup hex'.linearMap_ker_eq.symm)).trans (QuotientAddGroup.quotientKerEquivOfSurjective (p.baseChange (twoMinusGroupRing F K)).toAddMonoidHom hp')
  obtain ⟨hfinR, hcardR⟩ := finite_and_card_twoMinus_rayClassSModule (F := F) (H := K) D.S D.T; obtain ⟨hfinX, hcardX⟩ := finite_and_card_twoMinus_degreeZeroPlaces (F := F) (H := K) D.S_nonempty hfix
  have hfinM₀ : Finite M₀ := eSub.toEquiv.finite_iff.mp hfinR; have hfinQ₀ : Finite (G ⧸ M₀) := eQuot.symm.toEquiv.finite_iff.mp hfinX
  let eSplit : G ≃ (G ⧸ M₀) × M₀ :=
    { toFun := fun g ↦ (QuotientAddGroup.mk g, ⟨g - (QuotientAddGroup.mk g).out, (QuotientAddGroup.eq_zero_iff _).mp (by rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', sub_self])⟩), invFun := fun ⟨q, h⟩ ↦ q.out + h.1, left_inv := fun g ↦ (by dsimp; abel)
      right_inv := fun ⟨q, ⟨h, hh⟩⟩ ↦ (by have hq : QuotientAddGroup.mk (q.out + h) = q := (by rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr hh, add_zero, QuotientAddGroup.out_eq']); ext; exact hq; dsimp; change q.out + h - (QuotientAddGroup.mk (q.out + h)).out = h; rw [hq]; abel) }
  have hfinG : Finite G := eSplit.symm.finite_iff.mp inferInstance; refine ⟨eTotal.symm.toEquiv.finite_iff.mp hfinG, ?_⟩
  rw [Nat.card_congr (eTotal.toEquiv.trans eSplit), Nat.card_prod, Nat.card_congr eQuot.toEquiv, Nat.card_congr eSub.symm.toEquiv, hcardX, hcardR, ← pow_add]

end CompCoinvariants

end Lib.BrumerStark.DyadicEq
