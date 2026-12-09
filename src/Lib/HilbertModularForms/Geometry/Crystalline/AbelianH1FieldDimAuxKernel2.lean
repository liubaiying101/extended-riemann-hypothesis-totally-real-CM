module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.LocalProperties.Fiber

@[expose] public section

noncomputable section

open CategoryTheory TensorProduct

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

private lemma residueField_tensor_subsingleton_of_sqZero_triv {R R₀ : Type u} [CommRing R] [CommRing R₀]
    [Algebra R R₀] (mkR₀ : R →ₐ[R] R₀)
    {M : Type u} [AddCommGroup M] [Module R M] (m₀ : M) (p : PrimeSpectrum R₀)
    (htriv : ∀ α : M →ₗ[R] TrivSqZeroExt (p.asIdeal.comap mkR₀.toRingHom).ResidueField
      ((p.asIdeal.comap mkR₀.toRingHom).ResidueField ⊗[R] (M ⧸ Submodule.span R {m₀})), α m₀ = 0 → α = 0) :
    Subsingleton (p.asIdeal.ResidueField ⊗[R₀] (R₀ ⊗[R] (M ⧸ Submodule.span R {m₀}))) := by
  let p' : PrimeSpectrum R := ⟨p.asIdeal.comap mkR₀.toRingHom, inferInstance⟩
  let κ' := p'.asIdeal.ResidueField; let κ := p.asIdeal.ResidueField
  let φres : κ' →ₐ[R] κ := Ideal.ResidueField.mapₐ p'.asIdeal p.asIdeal mkR₀ rfl
  let _ : Algebra κ' κ := φres.toRingHom.toAlgebra
  let C := M ⧸ Submodule.span R {m₀}
  let δ : M →ₗ[R] TrivSqZeroExt κ' (κ' ⊗[R] C) :=
    { toFun m := TrivSqZeroExt.inr ((1 : κ') ⊗ₜ[R] (Submodule.span R {m₀}).mkQ m)
      map_add' _ _ := by simp [TensorProduct.tmul_add, TrivSqZeroExt.inr_add]
      map_smul' r m := by
        simp only [RingHom.id_apply, _root_.map_smul, TensorProduct.tmul_smul,
          ← TrivSqZeroExt.inr_smul, TensorProduct.smul_tmul'] }
  have hδ := htriv δ (by
    simp only [δ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_singleton _)),
      TensorProduct.tmul_zero, TrivSqZeroExt.inr_zero])
  have h10 (m : M) : (1 : κ') ⊗ₜ[R] (Submodule.span R {m₀}).mkQ m = 0 :=
    congrArg TrivSqZeroExt.snd (LinearMap.congr_fun hδ m)
  have h_tens_0 (c : κ) (x : C) : c ⊗ₜ[R₀] ((1 : R₀) ⊗ₜ[R] x) = 0 := by
    obtain ⟨m, rfl⟩ := (Submodule.span R {m₀}).mkQ_surjective x
    let liftK : κ' ⊗[R] C →ₗ[κ'] κ ⊗[R₀] (R₀ ⊗[R] C) := TensorProduct.AlgebraTensorModule.lift
      { toFun k' :=
          { toFun y := (φres k') ⊗ₜ[R₀] ((1 : R₀) ⊗ₜ[R] y)
            map_add' := fun _ _ ↦ by simp [TensorProduct.tmul_add]
            map_smul' r y := by
              rw [RingHom.id_apply, TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul R₀,
                ← TensorProduct.smul_tmul (algebraMap R R₀ r) (φres k'), IsScalarTower.algebraMap_smul R₀,
                TensorProduct.smul_tmul'] }
        map_add' _ _ := LinearMap.ext fun _ ↦ by simp [map_add, TensorProduct.add_tmul]
        map_smul' _ _ := LinearMap.ext fun _ ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, map_mul, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.smul_apply, TensorProduct.smul_tmul']; rfl }
    have h_eq : (1 : κ) ⊗ₜ[R₀] ((1 : R₀) ⊗ₜ[R] (Submodule.span R {m₀}).mkQ m) = 0 := by
      simpa [liftK] using congrArg liftK (h10 m)
    rw [← mul_one c, ← smul_eq_mul, ← TensorProduct.smul_tmul', h_eq, smul_zero]
  refine ⟨fun a b ↦ ?_⟩
  suffices ∀ z : κ ⊗[R₀] (R₀ ⊗[R] C), z = 0 from (this a).trans (this b).symm
  intro z; induction z using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | tmul c rc =>
    induction rc using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, h₁, h₂]
    | tmul r₀ x =>
      rw [← mul_one r₀, ← smul_eq_mul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        h_tens_0, smul_zero]

private lemma tensor_mem_span_singleton_of_subsingleton {R R₀ : Type u} [CommRing R] [CommRing R₀] [Algebra R R₀]
    {M : Type u} [AddCommGroup M] [Module R M] (m₀ : M)
    (hsub : Subsingleton (R₀ ⊗[R] (M ⧸ Submodule.span R {m₀}))) (m : M) :
    ∃ r₀ : R₀, (1 : R₀) ⊗ₜ[R] m = r₀ ⊗ₜ[R] m₀ := by
  let Q := (R₀ ⊗[R] M) ⧸ Submodule.span R₀ {(1 : R₀) ⊗ₜ[R] m₀}
  let liftQ : R₀ ⊗[R] (M ⧸ Submodule.span R {m₀}) →ₗ[R₀] Q := TensorProduct.AlgebraTensorModule.lift
    { toFun r₀ := (Submodule.span R {m₀}).liftQ
        { toFun x := Submodule.Quotient.mk (r₀ ⊗ₜ[R] x)
          map_add' _ _ := by rw [TensorProduct.tmul_add, Submodule.Quotient.mk_add]
          map_smul' r x := by rw [RingHom.id_apply, TensorProduct.tmul_smul]; rfl }
        (fun x hx ↦ by
          rw [Submodule.mem_span_singleton] at hx; obtain ⟨r, rfl⟩ := hx
          change Submodule.Quotient.mk (r₀ ⊗ₜ[R] (r • m₀)) = (0 : Q)
          rw [Submodule.Quotient.mk_eq_zero, TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul R₀]
          refine Submodule.smul_mem _ _ ?_
          rw [← mul_one r₀, ← smul_eq_mul, ← TensorProduct.smul_tmul']
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
      map_add' _ _ := LinearMap.ext fun c ↦ by
        induction c using Submodule.Quotient.induction_on with | H x =>
        simp [TensorProduct.add_tmul, Submodule.Quotient.mk_add]
      map_smul' s r₀ := LinearMap.ext fun c ↦ by
        induction c using Submodule.Quotient.induction_on with | H x =>
        change (Submodule.Quotient.mk ((s • r₀) ⊗ₜ[R] x) : Q) =
          s • (Submodule.Quotient.mk (r₀ ⊗ₜ[R] x) : Q)
        rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul'] }
  have h0 : liftQ ((1 : R₀) ⊗ₜ[R] (Submodule.span R {m₀}).mkQ m) = 0 := by
    rw [Subsingleton.elim ((1 : R₀) ⊗ₜ[R] (Submodule.span R {m₀}).mkQ m) 0, map_zero]
  change Submodule.Quotient.mk ((1 : R₀) ⊗ₜ[R] m) = (0 : Q) at h0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h0
  obtain ⟨r₀, hr₀⟩ := h0
  exact ⟨r₀, by simpa [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using hr₀.symm⟩

/-- Closedness of the triviality locus of two finite modules with distinguished elements under triviality on
square-zero thickenings along specializations. -/
lemma exists_ideal_of_symAlg_triv {R : Type u} [CommRing R]
    (M_P M_Q : Type u) [AddCommGroup M_P] [Module R M_P] [Module.Finite R M_P]
    [AddCommGroup M_Q] [Module R M_Q] [Module.Finite R M_Q] (qbar : M_P) (rbar : M_Q)
    (h_fiber_triv : ∀ (p₀ p : PrimeSpectrum R), p₀ ≤ p →
      (∃ α : M_P →ₗ[R] p₀.asIdeal.ResidueField, α qbar = 1) →
      (∃ β : M_Q →ₗ[R] p₀.asIdeal.ResidueField, β rbar = 1) →
      (∀ α : M_P →ₗ[R] TrivSqZeroExt p.asIdeal.ResidueField
          (p.asIdeal.ResidueField ⊗[R] (M_P ⧸ Submodule.span R {qbar})), α qbar = 0 → α = 0) ∧
      (∀ β : M_Q →ₗ[R] TrivSqZeroExt p.asIdeal.ResidueField
          (p.asIdeal.ResidueField ⊗[R] (M_Q ⧸ Submodule.span R {rbar})), β rbar = 0 → β = 0)) :
    ∃ I_V : Ideal R, ∀ (S' : Type u) [CommRing S'] [Algebra R S'],
      I_V ≤ RingHom.ker (algebraMap R S') ↔
        (∃ α : M_P →ₗ[R] S', α qbar = 1) ∧ (∃ β : M_Q →ₗ[R] S', β rbar = 1) := by
  let A₁ := SymmetricAlgebra R M_P ⧸ Ideal.span {SymmetricAlgebra.ι R M_P qbar - 1}
  let A₂ := SymmetricAlgebra R M_Q ⧸ Ideal.span {SymmetricAlgebra.ι R M_Q rbar - 1}
  let A := A₁ ⊗[R] A₂
  let I_V : Ideal R := RingHom.ker (algebraMap R A)
  let R₀ := R ⧸ I_V
  let mkR₀ : R →ₐ[R] R₀ := Ideal.Quotient.mkₐ R I_V
  let liftR₀ : R₀ →+* A := Ideal.Quotient.lift I_V (algebraMap R A) fun _ h ↦ h
  have h_inj : Function.Injective liftR₀ :=
    (RingHom.injective_iff_ker_eq_bot _).mpr (eq_bot_iff.mpr fun x hx ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hx)
  let _ : Algebra R₀ A := liftR₀.toAlgebra
  have h_tower : IsScalarTower R R₀ A := IsScalarTower.of_algebraMap_eq' rfl
  let mk₁ : SymmetricAlgebra R M_P →ₐ[R] A₁ := Ideal.Quotient.mkₐ R _
  let mk₂ : SymmetricAlgebra R M_Q →ₐ[R] A₂ := Ideal.Quotient.mkₐ R _
  have h_alg_iff (S' : Type u) [CommRing S'] [Algebra R S'] :
      Nonempty (A →ₐ[R] S') ↔ (∃ α : M_P →ₗ[R] S', α qbar = 1) ∧ (∃ β : M_Q →ₗ[R] S', β rbar = 1) := by
    have h_part {M : Type u} [AddCommGroup M] [Module R M] (m₀ : M) :
        Nonempty ((SymmetricAlgebra R M ⧸ Ideal.span {SymmetricAlgebra.ι R M m₀ - 1}) →ₐ[R] S') ↔
          ∃ α : M →ₗ[R] S', α m₀ = 1 := ⟨fun ⟨ψ⟩ ↦ ⟨ψ.toLinearMap.comp ((Ideal.Quotient.mkₐ R _).toLinearMap.comp
            (SymmetricAlgebra.ι R M)), by
            change ψ (Ideal.Quotient.mk _ (SymmetricAlgebra.ι R M m₀)) = 1
            rw [← sub_eq_zero, ← map_one ψ, ← map_sub ψ, ← map_one (Ideal.Quotient.mk _),
              ← map_sub (Ideal.Quotient.mk _),
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]⟩,
          fun ⟨α, hα⟩ ↦ ⟨Ideal.Quotient.liftₐ _ (SymmetricAlgebra.lift α) fun x hx ↦ by
            rw [Ideal.mem_span_singleton] at hx; obtain ⟨c, rfl⟩ := hx
            simp [map_mul, SymmetricAlgebra.lift_ι_apply, hα]⟩⟩
    rw [← h_part qbar, ← h_part rbar]
    exact ⟨fun ⟨ψ⟩ ↦ ⟨⟨ψ.comp Algebra.TensorProduct.includeLeft⟩, ⟨ψ.comp Algebra.TensorProduct.includeRight⟩⟩,
      fun ⟨⟨ψ₁⟩, ⟨ψ₂⟩⟩ ↦ ⟨Algebra.TensorProduct.lift ψ₁ ψ₂ fun _ _ ↦ Commute.all _ _⟩⟩
  let C_P := M_P ⧸ Submodule.span R {qbar}; let C_Q := M_Q ⧸ Submodule.span R {rbar}
  have h_min_triv : ∀ p : PrimeSpectrum R₀,
      Subsingleton (p.asIdeal.ResidueField ⊗[R₀] (R₀ ⊗[R] C_P)) ∧
      Subsingleton (p.asIdeal.ResidueField ⊗[R₀] (R₀ ⊗[R] C_Q)) := fun p ↦ by
    obtain ⟨p₀, hp₀_min, hp₀_le⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ p.asIdeal)
    have _ := hp₀_min.isPrime
    obtain ⟨P₀, hP₀_min, hP₀_comap⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective h_inj p₀ hp₀_min
    let _ := hP₀_min
    let p₀' : PrimeSpectrum R := ⟨p₀.comap mkR₀.toRingHom, inferInstance⟩
    let p' : PrimeSpectrum R := ⟨p.asIdeal.comap mkR₀.toRingHom, inferInstance⟩
    let φA : A →ₐ[R] P₀.ResidueField :=
      { toFun := algebraMap A P₀.ResidueField, map_one' := map_one _, map_mul' := map_mul _,
        map_zero' := map_zero _, map_add' := map_add _, commutes' _ := rfl }
    obtain ⟨⟨αA, hαA⟩, ⟨βA, hβA⟩⟩ := (h_alg_iff P₀.ResidueField).mp ⟨φA⟩
    let φ₀A := Ideal.ResidueField.mapₐ p₀ P₀ (Algebra.ofId R₀ A) hP₀_comap.symm
    let φ'₀ : p₀'.asIdeal.ResidueField →ₐ[R] p₀.ResidueField := Ideal.ResidueField.mapₐ p₀'.asIdeal p₀ mkR₀ rfl
    let _ : Algebra p₀'.asIdeal.ResidueField P₀.ResidueField := (φ₀A.toRingHom.comp φ'₀.toRingHom).toAlgebra
    have _ : IsScalarTower R p₀'.asIdeal.ResidueField P₀.ResidueField :=
      IsScalarTower.of_algebraMap_eq fun r ↦ by
        rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
        change algebraMap R P₀.ResidueField r = φ₀A (φ'₀ (algebraMap R p₀'.asIdeal.ResidueField r))
        rw [φ'₀.commutes, IsScalarTower.algebraMap_apply R R₀ p₀.ResidueField r, φ₀A.commutes]
        exact (IsScalarTower.algebraMap_apply R R₀ P₀.ResidueField r).symm
    have h_nz {M : Type u} [AddCommGroup M] [Module R M] (m₀ : M) (α_A : M →ₗ[R] P₀.ResidueField)
        (hm₀ : α_A m₀ = 1) : ∃ α₀ : M →ₗ[R] p₀'.asIdeal.ResidueField, α₀ m₀ = 1 := by
      let κ₀ := p₀'.asIdeal.ResidueField
      have hw : (1 : κ₀) ⊗ₜ[R] m₀ ≠ 0 := fun hz ↦ by
        let f : κ₀ ⊗[R] M →ₗ[κ₀] P₀.ResidueField := TensorProduct.AlgebraTensorModule.lift
          { toFun c :=
              { toFun m := c • α_A m
                map_add' x y := by rw [map_add, smul_add]
                map_smul' r m := by
                  rw [RingHom.id_apply, map_smul, Algebra.smul_def, Algebra.smul_def,
                    Algebra.smul_def, Algebra.smul_def, ← mul_assoc,
                    mul_comm (algebraMap κ₀ P₀.ResidueField c) _, mul_assoc] }
            map_add' c₁ c₂ := LinearMap.ext fun m ↦ by dsimp; rw [add_smul]
            map_smul' c₁ c₂ := LinearMap.ext fun m ↦ by dsimp; rw [mul_smul] }
        have hf0 := congrArg f hz
        change f ((1 : κ₀) ⊗ₜ[R] m₀) = 0 at hf0
        rw [TensorProduct.AlgebraTensorModule.lift_tmul] at hf0
        dsimp [f] at hf0
        rw [one_smul, hm₀] at hf0
        exact one_ne_zero hf0
      obtain ⟨f, hf⟩ := (LinearMap.toSpanSingleton κ₀ (κ₀ ⊗[R] M) ((1 : κ₀) ⊗ₜ[R] m₀)).exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot'.mpr fun a ha ↦ (smul_eq_zero.mp ha).resolve_right hw)
      refine ⟨{
        toFun m := f ((1 : κ₀) ⊗ₜ[R] m)
        map_add' x y := by rw [TensorProduct.tmul_add, map_add]
        map_smul' r m := by
          rw [RingHom.id_apply, TensorProduct.tmul_smul,
            ← IsScalarTower.algebraMap_smul κ₀ r ((1 : κ₀) ⊗ₜ[R] m), map_smul,
            IsScalarTower.algebraMap_smul] }, ?_⟩
      have h1 := LinearMap.congr_fun hf 1
      rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul, LinearMap.id_apply] at h1
      exact h1
    obtain ⟨hP_triv, hQ_triv⟩ := h_fiber_triv p₀' p' (Ideal.comap_mono hp₀_le) (h_nz qbar αA hαA) (h_nz rbar βA hβA)
    exact ⟨residueField_tensor_subsingleton_of_sqZero_triv mkR₀ qbar p hP_triv,
      residueField_tensor_subsingleton_of_sqZero_triv mkR₀ rbar p hQ_triv⟩
  have h_sub_R₀_P : Subsingleton (R₀ ⊗[R] C_P) :=
    (Module.subsingleton_iff_forall_subsingleton_residueField_tensorProduct (R := R₀)).mpr fun p ↦ (h_min_triv p).1
  have h_sub_R₀_Q : Subsingleton (R₀ ⊗[R] C_Q) :=
    (Module.subsingleton_iff_forall_subsingleton_residueField_tensorProduct (R := R₀)).mpr fun p ↦ (h_min_triv p).2
  have h_surj : Function.Surjective liftR₀ := by
    have h_rng {M : Type u} [AddCommGroup M] [Module R M] (m₀ : M)
        (hsub : Subsingleton (R₀ ⊗[R] (M ⧸ Submodule.span R {m₀})))
        (mkM : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R M ⧸ Ideal.span {SymmetricAlgebra.ι R M m₀ - 1})
        (hmkM : mkM = Ideal.Quotient.mkₐ R _)
        (inc : (SymmetricAlgebra R M ⧸ Ideal.span {SymmetricAlgebra.ι R M m₀ - 1}) →ₐ[R] A)
        (a : SymmetricAlgebra R M) : inc (mkM a) ∈ Set.range liftR₀ := by
      subst hmkM
      induction a using SymmetricAlgebra.induction with
      | algebraMap r =>
        refine ⟨mkR₀ r, ?_⟩
        rw [AlgHom.commutes, AlgHom.commutes]
        exact (IsScalarTower.algebraMap_apply R R₀ A r).symm
      | ι m =>
        obtain ⟨r₀, hr₀⟩ := tensor_mem_span_singleton_of_subsingleton m₀ hsub m
        let g : R₀ ⊗[R] M →ₗ[R] A := TensorProduct.AlgebraTensorModule.lift
          { toFun s₀ :=
              { toFun x := liftR₀ s₀ * inc (Ideal.Quotient.mkₐ R _ (SymmetricAlgebra.ι R M x))
                map_add' x y := by rw [map_add, map_add, map_add, mul_add]
                map_smul' r x := by
                  rw [RingHom.id_apply, map_smul, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def,
                    ← mul_assoc, mul_comm (liftR₀ s₀) _, mul_assoc] }
            map_add' s₁ s₂ := LinearMap.ext fun x ↦ by
              change liftR₀ (s₁ + s₂) * inc (Ideal.Quotient.mkₐ R _ (SymmetricAlgebra.ι R M x)) =
                liftR₀ s₁ * inc (Ideal.Quotient.mkₐ R _ (SymmetricAlgebra.ι R M x)) +
                liftR₀ s₂ * inc (Ideal.Quotient.mkₐ R _ (SymmetricAlgebra.ι R M x))
              rw [map_add, add_mul]
            map_smul' r s₀ := LinearMap.ext fun x ↦ by
              change liftR₀ (r • s₀) * inc (Ideal.Quotient.mkₐ R _ (SymmetricAlgebra.ι R M x)) =
                r • (liftR₀ s₀ * inc (Ideal.Quotient.mkₐ R _ (SymmetricAlgebra.ι R M x)))
              rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]; rfl }
        have h1 : inc (Ideal.Quotient.mkₐ R _ (SymmetricAlgebra.ι R M m₀)) = 1 := by
          rw [← sub_eq_zero, ← map_one inc, ← map_sub inc]
          change inc (Ideal.Quotient.mk (Ideal.span {SymmetricAlgebra.ι R M m₀ - 1})
            (SymmetricAlgebra.ι R M m₀ - 1)) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
        have hg := congrArg g hr₀
        change g ((1 : R₀) ⊗ₜ[R] m) = g (r₀ ⊗ₜ[R] m₀) at hg
        rw [TensorProduct.AlgebraTensorModule.lift_tmul, TensorProduct.AlgebraTensorModule.lift_tmul] at hg
        change liftR₀ 1 * inc (Ideal.Quotient.mkₐ R _ (SymmetricAlgebra.ι R M m)) =
          liftR₀ r₀ * inc (Ideal.Quotient.mkₐ R _ (SymmetricAlgebra.ι R M m₀)) at hg
        rw [liftR₀.map_one, one_mul, h1, mul_one] at hg
        exact ⟨r₀, hg.symm⟩
      | mul a b ha hb => obtain ⟨ra, hra⟩ := ha; obtain ⟨rb, hrb⟩ := hb; exact ⟨ra * rb, by rw [map_mul, map_mul, map_mul, hra, hrb]⟩
      | add a b ha hb => obtain ⟨ra, hra⟩ := ha; obtain ⟨rb, hrb⟩ := hb; exact ⟨ra + rb, by rw [map_add, map_add, map_add, hra, hrb]⟩
    intro x; induction x using TensorProduct.inductionOn with
    | add a b ha hb => obtain ⟨ra, rfl⟩ := ha; obtain ⟨rb, rfl⟩ := hb; exact ⟨ra + rb, map_add _ _ _⟩
    | tmul a₁ a₂ =>
      obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective a₁; obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective a₂
      obtain ⟨r₁, hr₁⟩ := h_rng qbar h_sub_R₀_P mk₁ rfl Algebra.TensorProduct.includeLeft x₁
      obtain ⟨r₂, hr₂⟩ := h_rng rbar h_sub_R₀_Q mk₂ rfl Algebra.TensorProduct.includeRight x₂
      refine ⟨r₁ * r₂, ?_⟩
      rw [map_mul, hr₁, hr₂, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one]; rfl
  let eR₀A := RingEquiv.ofBijective liftR₀ ⟨h_inj, h_surj⟩
  refine ⟨I_V, fun S' _ _ ↦ ?_⟩
  rw [← h_alg_iff S']
  refine ⟨fun hI ↦ ⟨{
    toFun a := Ideal.Quotient.lift I_V (algebraMap R S') hI (eR₀A.symm a)
    map_one' := by rw [map_one, map_one]
    map_mul' _ _ := by rw [map_mul, map_mul]
    map_zero' := by rw [map_zero, map_zero]
    map_add' _ _ := by rw [map_add, map_add]
    commutes' r := by
      have hr : eR₀A.symm (algebraMap R A r) = mkR₀ r := eR₀A.injective (by
        rw [eR₀A.apply_symm_apply]; rfl)
      rw [hr]; rfl }⟩, fun ⟨ψ⟩ r hr ↦ ?_⟩
  rw [RingHom.mem_ker, (ψ.commutes r).symm, RingHom.mem_ker.mp hr, map_zero]

end Lib.HilbertModularForms.Geometry.Crystalline
