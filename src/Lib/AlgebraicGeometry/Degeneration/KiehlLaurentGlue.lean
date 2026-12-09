module

public import Lib.AlgebraicGeometry.Degeneration.KiehlLaurentGen
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Rigid.Affinoid.LaurentCover.Module
import TauCeti.RingTheory.Affinoid.Subdomain.Flat

/-!
# Kiehl Gluing of Finite and Rank-One Projective Modules on a Two-Piece Laurent Cover

Proves Bosch, *Lectures on Formal and Rigid Geometry*, §6.1 Thm. 4 and descent of projectivity and
rank-one local freeness on a two-piece Laurent cover (`A⟨f⟩`, `A⟨f⁻¹⟩`, `A⟨f, f⁻¹⟩`):

* `moduleFinite_laurentGluedModule`, `laurentGluedModule_baseChangeLe`, `laurentGluedModule_baseChangeGe`
* `projective_laurentGluedModule`, `rankAtStalk_laurentGluedModule_eq_one`,
  `rankOne_laurentGluedModule`, `rankOne_laurentGluedModule_of_free`, `rankOne_laurentGluedModule_of_fiber`
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

open TensorProduct TauCeti TauCeti.LaurentCover

local notation "L(" f ")" => LaurentFraction (fun _ : Fin 1 ↦ f) (Fin.elim0 : Fin 0 → _)
local notation "G(" f ")" => LaurentFraction (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 ↦ f)
local notation "O(" f ")" => LaurentFraction (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f)

section Helpers

private def tensorPiEquiv (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ) :
    (S ⊗[R] (Fin n → R)) ≃ₗ[S] (Fin n → S) :=
  LinearEquiv.ofLinearMap
    (AlgebraTensorModule.lift
      { toFun := fun s ↦
          { toFun := fun v i ↦ s * algebraMap R S (v i)
            map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add]
            map_smul' := fun r _ ↦ funext fun _ ↦ by simp [Algebra.smul_def]; ring }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ add_mul _ _ _
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ mul_assoc _ _ _ })
    (Fintype.linearCombination S fun i : Fin n ↦ (1 : S) ⊗ₜ[R] Pi.single i (1 : R))
    (LinearMap.ext fun v ↦ funext fun i ↦ by classical simp [Fintype.linearCombination_apply, Pi.single_apply])
    (LinearMap.restrictScalars_injective R <| TensorProduct.ext' fun s v ↦ by
      classical
      change (∑ i : Fin n, (s * algebraMap R S (v i)) • ((1 : S) ⊗ₜ[R] Pi.single i (1 : R))) = s ⊗ₜ[R] v
      conv_rhs => rw [show v = ∑ i : Fin n, v i • Pi.single i (1 : R) by ext j; simp [Pi.single_apply]]
      rw [TensorProduct.tmul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']; simp [Algebra.smul_def, mul_comm])

private lemma tensorKernel_inj_and_range {R S N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [AddCommGroup N] [Module R N] {n : ℕ} (g : Fin n → N) :
    let p := Fintype.linearCombination R g
    let ι : (S ⊗[R] LinearMap.ker p) →ₗ[S] (Fin n → S) :=
      (tensorPiEquiv R S n).toLinearMap.comp ((LinearMap.ker p).subtype.baseChange S)
    Function.Injective ι ∧
      LinearMap.range ι = LinearMap.ker (Fintype.linearCombination S fun i ↦ (1 : S) ⊗ₜ[R] g i) := by
  intro p ι
  let pS : (Fin n → S) →ₗ[S] (S ⊗[R] N) := Fintype.linearCombination S fun i ↦ (1 : S) ⊗ₜ[R] g i
  have hpS : pS.comp (tensorPiEquiv R S n).toLinearMap = p.baseChange S :=
    LinearMap.restrictScalars_injective R <| TensorProduct.ext' fun s v ↦ by
      change ∑ i : Fin n, (s * algebraMap R S (v i)) • ((1 : S) ⊗ₜ[R] g i) = s ⊗ₜ[R] (∑ i, v i • g i)
      rw [TensorProduct.tmul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']; simp [Algebra.smul_def, mul_comm]
  refine ⟨(tensorPiEquiv R S n).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (LinearMap.ker p).subtype Subtype.val_injective), ?_⟩
  have hex := Module.Flat.lTensor_exact S (LinearMap.exact_subtype_ker_map p)
  ext v; constructor
  · rintro ⟨z, rfl⟩; rw [LinearMap.mem_ker]
    change (pS.comp (tensorPiEquiv R S n).toLinearMap) ((LinearMap.ker p).subtype.baseChange S z) = 0
    rw [hpS]; exact hex.apply_apply_eq_zero z
  · intro hv
    obtain ⟨z, hz⟩ := (hex _).mp (by
      change (p.baseChange S) ((tensorPiEquiv R S n).symm v) = 0
      rw [← hpS, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]; exact hv)
    exact ⟨z, by change tensorPiEquiv R S n ((LinearMap.ker p).subtype.lTensor S z) = v; rw [hz, LinearEquiv.apply_symm_apply]⟩

private lemma sum_mul_smul_eq_zero {A R N : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower A R N] {n m : ℕ}
    (c : Fin m → A) (rvec : Fin m → Fin n → A) (g' : Fin n → N)
    (h' : Fin m → LinearMap.ker (Fintype.linearCombination R g'))
    (hr' : ∀ j i, algebraMap A R (rvec j i) = (h' j).1 i) :
    ∑ i : Fin n, (∑ j : Fin m, c j * rvec j i) • g' i = 0 := by
  have hsm (a : A) (x : N) : a • x = algebraMap A R a • x := (algebraMap_smul R a x).symm
  simp_rw [hsm, map_sum, map_mul, Finset.sum_smul, mul_smul]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [← Finset.smul_sum]; simp_rw [hr' j]
    rw [← Fintype.linearCombination_apply, LinearMap.mem_ker.mp (h' j).2, smul_zero]

private def baseChangePresentationEquiv {A R N : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower A R N] {n m : ℕ}
    (g : Fin n → N) (hg : Submodule.span R (Set.range g) = ⊤) (rvec : Fin m → Fin n → A)
    (h : Fin m → LinearMap.ker (Fintype.linearCombination R g))
    (hh : Submodule.span R (Set.range h) = ⊤) (hr : ∀ j i, algebraMap A R (rvec j i) = (h j).1 i)
    (toHom : (R ⊗[A] ((Fin n → A) ⧸ LinearMap.range (Fintype.linearCombination A rvec))) →ₗ[R] N)
    (hto : ∀ i, toHom (1 ⊗ₜ[A] Submodule.Quotient.mk (Pi.single i 1)) = g i) :
    (R ⊗[A] ((Fin n → A) ⧸ LinearMap.range (Fintype.linearCombination A rvec))) ≃ₗ[R] N := by
  classical
  let Rmap := Fintype.linearCombination A rvec; let M₀ := (Fin n → A) ⧸ LinearMap.range Rmap
  let p := Fintype.linearCombination R g
  have hp_surj : Function.Surjective p := (span_range_eq_top_iff_surjective_fintypeLinearCombination _ _).mp hg
  let s : (Fin n → R) →ₗ[R] (R ⊗[A] M₀) :=
    Fintype.linearCombination R fun i ↦ (1 : R) ⊗ₜ[A] Submodule.Quotient.mk (Pi.single i (1 : A))
  have hs_ker : LinearMap.ker p ≤ LinearMap.ker s := fun v hv ↦ by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp (hh ▸ Submodule.mem_top (x := (⟨v, hv⟩ : LinearMap.ker p)))
    rw [LinearMap.mem_ker, show v = ∑ j, c j • (h j).1 by simpa using congrArg Subtype.val hc.symm, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ by
      rw [map_smul]; suffices s (h j).1 = 0 by rw [this, smul_zero]
      simp only [s, Fintype.linearCombination_apply, ← hr j, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hsmul (i : Fin n) : algebraMap A R (rvec j i) ⊗ₜ[A] Submodule.Quotient.mk (p := LinearMap.range Rmap) (Pi.single i (1 : A)) =
          (1 : R) ⊗ₜ[A] (rvec j i • Submodule.Quotient.mk (p := LinearMap.range Rmap) (Pi.single i (1 : A))) := by
        rw [← TensorProduct.smul_tmul]; simp [Algebra.smul_def]
      simp_rw [hsmul, ← TensorProduct.tmul_sum]
      have hmem : (∑ i : Fin n, rvec j i • Pi.single i (1 : A)) ∈ LinearMap.range Rmap :=
        ⟨Pi.single j 1, by ext i; simp [Rmap, Fintype.linearCombination_apply, Pi.single_apply, Finset.sum_apply,
          apply_ite (fun w : Fin n → A ↦ w i)]⟩
      have hq : (∑ i : Fin n, rvec j i • (LinearMap.range Rmap).mkQ (Pi.single i (1 : A))) = 0 := by
        simp_rw [← map_smul, ← map_sum]; exact (Submodule.Quotient.mk_eq_zero _).mpr hmem
      rw [show (∑ i : Fin n, rvec j i • Submodule.Quotient.mk (p := LinearMap.range Rmap) (Pi.single i (1 : A))) = 0 from hq, tmul_zero]
  let invHom : N →ₗ[R] (R ⊗[A] M₀) :=
    (Submodule.liftQ (LinearMap.ker p) s hs_ker).comp (p.quotKerEquivOfSurjective hp_surj).symm.toLinearMap
  have hinv_g (i : Fin n) : invHom (g i) = 1 ⊗ₜ[A] Submodule.Quotient.mk (Pi.single i (1 : A)) := by
    have hq : (p.quotKerEquivOfSurjective hp_surj).symm (g i) = Submodule.Quotient.mk (Pi.single i 1) :=
      (p.quotKerEquivOfSurjective hp_surj).injective (by simp [p, Fintype.linearCombination_apply, Pi.single_apply])
    simp [invHom, hq, s, Fintype.linearCombination_apply, Pi.single_apply]
  refine LinearEquiv.ofLinearMap toHom invHom (LinearMap.ext fun y ↦ ?_)
    (LinearMap.restrictScalars_injective A <| TensorProduct.ext' fun r x ↦ ?_)
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp (hg ▸ Submodule.mem_top (x := y))
    rw [← hc, map_sum, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [hinv_g, hto]
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range Rmap) x
    change invHom (toHom (r ⊗ₜ[A] (LinearMap.range Rmap).mkQ v)) = r ⊗ₜ[A] (LinearMap.range Rmap).mkQ v
    rw [show v = ∑ i : Fin n, v i • Pi.single i (1 : A) by ext j; simp [Pi.single_apply],
      map_sum, TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, ← TensorProduct.smul_tmul]
    change invHom (toHom ((v i • r) ⊗ₜ[A] Submodule.Quotient.mk (Pi.single i (1 : A)))) =
      (v i • r) ⊗ₜ[A] Submodule.Quotient.mk (Pi.single i (1 : A))
    rw [show (v i • r) ⊗ₜ[A] Submodule.Quotient.mk (p := LinearMap.range Rmap) (Pi.single i (1 : A)) =
        (v i • r) • ((1 : R) ⊗ₜ[A] Submodule.Quotient.mk (Pi.single i (1 : A))) by
        simp [TensorProduct.smul_tmul'], map_smul, hto, map_smul, hinv_g]

private lemma rankAtStalk_eq_finrank_quotient {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module.Projective R N] (p : MaximalSpectrum R) :
    letI := Ideal.Quotient.field p.asIdeal
    Module.rankAtStalk N p.toPrimeSpectrum = Module.finrank (R ⧸ p.asIdeal) ((R ⧸ p.asIdeal) ⊗[R] N) := by
  have := p.isMaximal; let _ := Ideal.Quotient.field p.asIdeal
  change Module.rankAtStalk N ⟨p.asIdeal, p.isMaximal.isPrime⟩ = _
  rw [← p.asIdeal.finrank_fiber_eq_rankAtStalk,
    ← (AlgebraTensorModule.cancelBaseChange R (R ⧸ p.asIdeal) p.asIdeal.ResidueField p.asIdeal.ResidueField N).finrank_eq,
    Module.finrank_baseChange]

end Helpers

section KiehlTheorem

variable {K A : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  (hA : IsAffinoidAlgebra K A) (f : A)
  {M₁ : Type*} [AddCommGroup M₁] [Module A M₁] [Module (L(f)) M₁] [IsScalarTower A (L(f)) M₁]
  {M₂ : Type*} [AddCommGroup M₂] [Module A M₂] [Module (G(f)) M₂] [IsScalarTower A (G(f)) M₂]
include hA

/-- **Core Kiehl gluing theorem** on a two-piece Laurent cover (Bosch §6.1 Thm. 4):
`LaurentGluedModule f M₁ M₂ φ` is finite over `A` and both canonical base-change maps
`L(f) ⊗[A] M → M₁` and `G(f) ⊗[A] M → M₂` are bijective. -/
theorem laurentGluedModule_finite_and_baseChange_bijective [Module.Finite (L(f)) M₁] [Module.Finite (G(f)) M₂]
    (φ : (O(f) ⊗[L(f)] M₁) ≃ₗ[O(f)] (O(f) ⊗[G(f)] M₂)) :
    Module.Finite A (LaurentGluedModule f M₁ M₂ φ) ∧
      Function.Bijective (laurentGluedModuleBaseChangeLeHom f φ) ∧
      Function.Bijective (laurentGluedModuleBaseChangeGeHom f φ) := by
  classical
  have hsubL := LaurentFraction.isAffinoidSubdomainMap hA (f := fun _ : Fin 1 ↦ f) (g := (Fin.elim0 : Fin 0 → A))
  have hsubG := LaurentFraction.isAffinoidSubdomainMap hA (f := (Fin.elim0 : Fin 0 → A)) (g := fun _ : Fin 1 ↦ f)
  have hsubO := LaurentFraction.isAffinoidSubdomainMap hA (f := fun _ : Fin 1 ↦ f) (g := fun _ : Fin 1 ↦ f)
  have := hsubL.isAffinoidAlgebra.isNoetherianRing; have := hsubG.isAffinoidAlgebra.isNoetherianRing
  have hcL : ((leToOverlap f).restrictScalars K).comp (IsScalarTower.toAlgHom K A (L(f))) = IsScalarTower.toAlgHom K A (O(f)) :=
    AlgHom.ext (leToOverlap f).commutes
  have hcG : ((geToOverlap f).restrictScalars K).comp (IsScalarTower.toAlgHom K A (G(f))) = IsScalarTower.toAlgHom K A (O(f)) :=
    AlgHom.ext (geToOverlap f).commutes
  have : Module.Flat (L(f)) (O(f)) := RingHom.flat_algebraMap_iff.mp ((hsubL.of_comp (hcL.symm ▸ hsubO)).flat hsubL.isAffinoidAlgebra)
  have : Module.Flat (G(f)) (O(f)) := RingHom.flat_algebraMap_iff.mp ((hsubG.of_comp (hcG.symm ▸ hsubO)).flat hsubG.isAffinoidAlgebra)
  obtain ⟨n, g, hg₁, hg₂⟩ := exists_generating_glued_sections hA f φ
  let K₁ := LinearMap.ker (Fintype.linearCombination (L(f)) fun i ↦ (g i).1.1)
  let K₂ := LinearMap.ker (Fintype.linearCombination (G(f)) fun i ↦ (g i).1.2)
  let ι₁ := (tensorPiEquiv (L(f)) (O(f)) n).toLinearMap.comp (K₁.subtype.baseChange (O(f)))
  let ι₂ := (tensorPiEquiv (G(f)) (O(f)) n).toLinearMap.comp (K₂.subtype.baseChange (O(f)))
  obtain ⟨hι₁_inj, hrange₁⟩ := tensorKernel_inj_and_range (R := L(f)) (S := O(f)) (fun i ↦ (g i).1.1)
  obtain ⟨hι₂_inj, hrange₂⟩ := tensorKernel_inj_and_range (R := G(f)) (S := O(f)) (fun i ↦ (g i).1.2)
  have hker_eq : LinearMap.ker (Fintype.linearCombination (O(f)) fun i ↦ (1 : O(f)) ⊗ₜ[L(f)] (g i).1.1) =
      LinearMap.ker (Fintype.linearCombination (O(f)) fun i ↦ (1 : O(f)) ⊗ₜ[G(f)] (g i).1.2) := by
    have hcomp : φ.toLinearMap.comp (Fintype.linearCombination (O(f)) fun i ↦ (1 : O(f)) ⊗ₜ[L(f)] (g i).1.1) =
        Fintype.linearCombination (O(f)) fun i ↦ (1 : O(f)) ⊗ₜ[G(f)] (g i).1.2 := LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Fintype.linearCombination_apply, map_sum, map_smul]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (v i • ·) (g i).2
    rw [← hcomp, LinearMap.ker_comp_of_ker_eq_bot _ (LinearEquiv.ker φ)]
  let ψ : (O(f) ⊗[L(f)] K₁) ≃ₗ[O(f)] (O(f) ⊗[G(f)] K₂) := (LinearEquiv.ofInjective ι₁ hι₁_inj).trans
    ((LinearEquiv.ofEq _ _ (hrange₁.trans (hker_eq.trans hrange₂.symm))).trans (LinearEquiv.ofInjective ι₂ hι₂_inj).symm)
  obtain ⟨m, h, hh₁, hh₂⟩ := exists_generating_glued_sections hA f ψ
  have hcompat (j : Fin m) (i : Fin n) : leToOverlap f ((h j).1.1.1 i) = geToOverlap f ((h j).1.2.1 i) := by
    have hι := congrArg (fun z ↦ ι₂ z i) (h j).2
    have h1 : ι₂ (ψ (1 ⊗ₜ[L(f)] (h j).1.1)) = ι₁ (1 ⊗ₜ[L(f)] (h j).1.1) := by simp [ψ, LinearEquiv.ofInjective_symm_apply]
    rw [h1] at hι
    change algebraMap (L(f)) (O(f)) ((h j).1.1.1 i) = algebraMap (G(f)) (O(f)) ((h j).1.2.1 i)
    simpa [ι₁, ι₂, tensorPiEquiv] using hι
  choose rvec hrL hrG using fun j i ↦ (existsUnique_gluing hA f _ _ (hcompat j i)).exists
  let Rmap := Fintype.linearCombination A rvec; let M₀ := (Fin n → A) ⧸ LinearMap.range Rmap
  have hR_vanish (v : Fin n → A) (hv : v ∈ LinearMap.range Rmap) : Fintype.linearCombination A g v = 0 := by
    obtain ⟨c, rfl⟩ := hv
    have hval (i : Fin n) : Rmap c i = ∑ j : Fin m, c j * rvec j i := by
      simp [Rmap, Fintype.linearCombination_apply, Finset.sum_apply]
    exact Subtype.ext (Prod.ext
      (by simpa [Fintype.linearCombination_apply, hval, Prod.fst_sum] using
        sum_mul_smul_eq_zero c rvec (fun i ↦ (g i).1.1) (fun j ↦ (h j).1.1) hrL)
      (by simpa [Fintype.linearCombination_apply, hval, Prod.snd_sum] using
        sum_mul_smul_eq_zero c rvec (fun i ↦ (g i).1.2) (fun j ↦ (h j).1.2) hrG))
  let θ : M₀ →ₗ[A] LaurentGluedModule f M₁ M₂ φ := Submodule.liftQ (LinearMap.range Rmap)
    (Fintype.linearCombination A g) fun v hv ↦ by rw [LinearMap.mem_ker]; exact hR_vanish v hv
  have hθ_single (i : Fin n) : θ (Submodule.Quotient.mk (Pi.single i (1 : A))) = g i := by
    change Fintype.linearCombination A g (Pi.single i (1 : A)) = g i
    simp [Fintype.linearCombination_apply, Pi.single_apply]
  let e₁ := baseChangePresentationEquiv (fun i ↦ (g i).1.1) hg₁ rvec (fun j ↦ (h j).1.1) hh₁ hrL
    ((laurentGluedModuleBaseChangeLeHom f φ).comp (θ.baseChange (L(f)))) fun i ↦ by simp [hθ_single]
  let e₂ := baseChangePresentationEquiv (fun i ↦ (g i).1.2) hg₂ rvec (fun j ↦ (h j).1.2) hh₂ hrG
    ((laurentGluedModuleBaseChangeGeHom f φ).comp (θ.baseChange (G(f)))) fun i ↦ by simp [hθ_single]
  let eO : (O(f) ⊗[A] M₀) ≃ₗ[O(f)] (O(f) ⊗[G(f)] M₂) :=
    (AlgebraTensorModule.cancelBaseChange A (G(f)) (O(f)) (O(f)) M₀).symm.trans (e₂.baseChange (G(f)) (O(f)) _ _)
  have heO_diff (u : L(f) ⊗[A] M₀) (v : G(f) ⊗[A] M₀) :
      eO (moduleDiff M₀ f (u, v)) = ((1 : O(f)) ⊗ₜ[G(f)] e₂ v) - φ ((1 : O(f)) ⊗ₜ[L(f)] e₁ u) := by
    rw [moduleDiff_apply, map_sub]; congr 1
    · induction v using TensorProduct.inductionOn with
      | tmul g' x =>
        change eO (geToOverlap f g' ⊗ₜ[A] x) = (1 : O(f)) ⊗ₜ[G(f)] (e₂ (g' ⊗ₜ[A] x))
        rw [show g' ⊗ₜ[A] x = g' • ((1 : G(f)) ⊗ₜ[A] x) by simp [TensorProduct.smul_tmul'],
          show geToOverlap f g' ⊗ₜ[A] x = algebraMap (G(f)) (O(f)) g' • ((1 : O(f)) ⊗ₜ[A] x) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl,
          map_smul, map_smul, TensorProduct.tmul_smul, ← algebraMap_smul (O(f))]; congr 1
      | add _ _ h₁ h₂ => simp only [map_add, tmul_add, h₁, h₂]
    · induction u using TensorProduct.inductionOn with
      | tmul l' x =>
        change eO (leToOverlap f l' ⊗ₜ[A] x) = φ ((1 : O(f)) ⊗ₜ[L(f)] (e₁ (l' ⊗ₜ[A] x)))
        have h1 : eO (leToOverlap f l' ⊗ₜ[A] x) = leToOverlap f l' • ((1 : O(f)) ⊗ₜ[G(f)] (θ x).1.2) := by
          rw [show leToOverlap f l' ⊗ₜ[A] x = leToOverlap f l' • ((1 : O(f)) ⊗ₜ[A] x) by
            simp [TensorProduct.smul_tmul'], map_smul]; congr 1; simp [eO, e₂, baseChangePresentationEquiv]
        rw [h1, ← (θ x).2, ← map_smul]; change φ (algebraMap (L(f)) (O(f)) l' • ((1 : O(f)) ⊗ₜ[L(f)] (θ x).1.1)) = _
        rw [algebraMap_smul, ← TensorProduct.tmul_smul]; simp [e₁, baseChangePresentationEquiv]
      | add _ _ h₁ h₂ => simp only [map_add, tmul_add, h₁, h₂]
  have hθ_bij : Function.Bijective θ := by
    refine ⟨fun x₁ x₂ hx ↦ moduleAugmentation_injective M₀ hA f (Prod.ext (e₁.injective ?_) (e₂.injective ?_)), fun m ↦ ?_⟩
    · simpa [e₁, baseChangePresentationEquiv] using congrArg (fun p : LaurentGluedModule f M₁ M₂ φ ↦ p.1.1) hx
    · simpa [e₂, baseChangePresentationEquiv] using congrArg (fun p : LaurentGluedModule f M₁ M₂ φ ↦ p.1.2) hx
    · have h0 : moduleDiff M₀ f (e₁.symm m.1.1, e₂.symm m.1.2) = 0 :=
        eO.injective (by rw [heO_diff, map_zero, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, m.2, sub_self])
      obtain ⟨x, hx⟩ := (exact_moduleAugmentation_moduleDiff M₀ f _).mp h0
      exact ⟨x, Subtype.ext (Prod.ext
        (by have h1 := congrArg (fun p ↦ e₁ p.1) hx; rw [e₁.apply_symm_apply] at h1; simpa [e₁, baseChangePresentationEquiv] using h1)
        (by have h2 := congrArg (fun p ↦ e₂ p.2) hx; rw [e₂.apply_symm_apply] at h2; simpa [e₂, baseChangePresentationEquiv] using h2))⟩
  let θe : M₀ ≃ₗ[A] LaurentGluedModule f M₁ M₂ φ := LinearEquiv.ofBijective θ hθ_bij
  refine ⟨Module.Finite.equiv θe, ?_, ?_⟩
  · have hcomp : e₁.toLinearMap.comp (θe.symm.baseChange A (L(f)) _ _).toLinearMap = laurentGluedModuleBaseChangeLeHom f φ :=
      LinearMap.restrictScalars_injective A <| TensorProduct.ext' fun l m ↦ by simp [e₁, baseChangePresentationEquiv, θe]
    rw [← hcomp]; exact e₁.bijective.comp (θe.symm.baseChange A (L(f)) _ _).bijective
  · have hcomp : e₂.toLinearMap.comp (θe.symm.baseChange A (G(f)) _ _).toLinearMap = laurentGluedModuleBaseChangeGeHom f φ :=
      LinearMap.restrictScalars_injective A <| TensorProduct.ext' fun g' m ↦ by simp [e₂, baseChangePresentationEquiv, θe]
    rw [← hcomp]; exact e₂.bijective.comp (θe.symm.baseChange A (G(f)) _ _).bijective

/-- **Finiteness of the glued module** (Bosch §6.1 Thm. 4). -/
theorem moduleFinite_laurentGluedModule [Module.Finite (L(f)) M₁] [Module.Finite (G(f)) M₂]
    (φ : (O(f) ⊗[L(f)] M₁) ≃ₗ[O(f)] (O(f) ⊗[G(f)] M₂)) : Module.Finite A (LaurentGluedModule f M₁ M₂ φ) :=
  (laurentGluedModule_finite_and_baseChange_bijective hA f φ).1

/-- **Base-change isomorphism on `|f| ≤ 1`**: `A⟨f⟩ ⊗[A] M ≃ₗ[A⟨f⟩] M₁`. -/
def laurentGluedModule_baseChangeLe [Module.Finite (L(f)) M₁] [Module.Finite (G(f)) M₂]
    (φ : (O(f) ⊗[L(f)] M₁) ≃ₗ[O(f)] (O(f) ⊗[G(f)] M₂)) : (L(f) ⊗[A] LaurentGluedModule f M₁ M₂ φ) ≃ₗ[L(f)] M₁ :=
  LinearEquiv.ofBijective _ (laurentGluedModule_finite_and_baseChange_bijective hA f φ).2.1

/-- **Base-change isomorphism on `|f| ≥ 1`**: `A⟨f⁻¹⟩ ⊗[A] M ≃ₗ[A⟨f⁻¹⟩] M₂`. -/
def laurentGluedModule_baseChangeGe [Module.Finite (L(f)) M₁] [Module.Finite (G(f)) M₂]
    (φ : (O(f) ⊗[L(f)] M₁) ≃ₗ[O(f)] (O(f) ⊗[G(f)] M₂)) : (G(f) ⊗[A] LaurentGluedModule f M₁ M₂ φ) ≃ₗ[G(f)] M₂ :=
  LinearEquiv.ofBijective _ (laurentGluedModule_finite_and_baseChange_bijective hA f φ).2.2

/-- **Descent of projectivity** on a two-piece Laurent cover. -/
theorem projective_laurentGluedModule [Module.Finite (L(f)) M₁] [Module.Projective (L(f)) M₁]
    [Module.Finite (G(f)) M₂] [Module.Projective (G(f)) M₂]
    (φ : (O(f) ⊗[L(f)] M₁) ≃ₗ[O(f)] (O(f) ⊗[G(f)] M₂)) :
    Module.Projective A (LaurentGluedModule f M₁ M₂ φ) := by
  let M := LaurentGluedModule f M₁ M₂ φ
  have := moduleFinite_laurentGluedModule hA f φ; have := hA.isNoetherianRing
  have := Module.finitePresentation_of_finite A M
  have : Module.Flat A (L(f)) := RingHom.flat_algebraMap_iff.mp
    ((LaurentFraction.isAffinoidSubdomainMap hA (f := fun _ : Fin 1 ↦ f) (g := (Fin.elim0 : Fin 0 → A))).flat hA)
  have : Module.Flat A (G(f)) := RingHom.flat_algebraMap_iff.mp
    ((LaurentFraction.isAffinoidSubdomainMap hA (f := (Fin.elim0 : Fin 0 → A)) (g := fun _ : Fin 1 ↦ f)).flat hA)
  have := Module.Flat.of_linearEquiv (laurentGluedModule_baseChangeLe hA f φ)
  have := Module.Flat.of_linearEquiv (laurentGluedModule_baseChangeGe hA f φ)
  have : Module.Flat A M := Module.Flat.iff_rTensor_injective.mpr fun I _ ↦ by
    have hinj (S : Type _) [CommRing S] [Algebra A S] [Module.Flat A S] [Module.Flat S (S ⊗[A] M)] :
        Function.Injective ((I.subtype.rTensor M).lTensor S) := by
      have h2 := Module.Flat.rTensor_preserves_injective_linearMap (M := S ⊗[A] M) (I.subtype.baseChange S)
        (Module.Flat.lTensor_preserves_injective_linearMap I.subtype Subtype.val_injective)
      let eqI : (S ⊗[A] (I ⊗[A] M)) ≃ₗ[A] ((S ⊗[A] I) ⊗[S] (S ⊗[A] M)) := (TensorProduct.assoc A S I M).symm.trans
        ((AlgebraTensorModule.cancelBaseChange A S S (S ⊗[A] I) M).symm.restrictScalars A)
      let eqA : (S ⊗[A] (A ⊗[A] M)) ≃ₗ[A] ((S ⊗[A] A) ⊗[S] (S ⊗[A] M)) := (TensorProduct.assoc A S A M).symm.trans
        ((AlgebraTensorModule.cancelBaseChange A S S (S ⊗[A] A) M).symm.restrictScalars A)
      have hcomm (x : S ⊗[A] (I ⊗[A] M)) : eqA ((I.subtype.rTensor M).lTensor S x) =
          (I.subtype.baseChange S).rTensor (S ⊗[A] M) (eqI x) := by
        induction x using TensorProduct.inductionOn with
        | tmul s y =>
          induction y using TensorProduct.inductionOn with
          | tmul a m => simp [eqI, eqA]
          | add _ _ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      exact fun x y hxy ↦ eqI.injective (h2 (by rw [← hcomm, ← hcomm, hxy]))
    intro x y hxy; apply moduleAugmentation_injective (I ⊗[A] M) hA f
    have hnat := (moduleAugmentation_natural (I ⊗[A] M) f (I.subtype.rTensor M) x).trans
      ((congrArg (moduleAugmentation (A ⊗[A] M) f) hxy).trans
        (moduleAugmentation_natural (I ⊗[A] M) f (I.subtype.rTensor M) y).symm)
    exact Prod.ext (hinj (L(f)) (congrArg Prod.fst hnat)) (hinj (G(f)) (congrArg Prod.snd hnat))
  exact Module.freeLocus_eq_univ_iff.mp Module.freeLocus_eq_univ

/-- **Constant stalk rank 1** descends along a two-piece Laurent cover. -/
theorem rankAtStalk_laurentGluedModule_eq_one [Module.Finite (L(f)) M₁] [Module.Projective (L(f)) M₁]
    [Module.Finite (G(f)) M₂] [Module.Projective (G(f)) M₂]
    (φ : (O(f) ⊗[L(f)] M₁) ≃ₗ[O(f)] (O(f) ⊗[G(f)] M₂))
    (h₁ : ∀ p : MaximalSpectrum (L(f)), Module.rankAtStalk M₁ p.toPrimeSpectrum = 1)
    (h₂ : ∀ p : MaximalSpectrum (G(f)), Module.rankAtStalk M₂ p.toPrimeSpectrum = 1)
    (p : PrimeSpectrum A) : Module.rankAtStalk (LaurentGluedModule f M₁ M₂ φ) p = 1 := by
  let M := LaurentGluedModule f M₁ M₂ φ
  have := moduleFinite_laurentGluedModule hA f φ; have := projective_laurentGluedModule hA f φ
  obtain ⟨𝔪, h𝔪, hp𝔪⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
  rw [Module.rankAtStalk_eq_of_le_of_finite_of_flat' M hp𝔪]
  rcases le_total (pointNorm K ⟨𝔪, h𝔪⟩ f) 1 with hle | hge
  · have hsub := LaurentFraction.isAffinoidSubdomainMap hA (f := fun _ : Fin 1 ↦ f) (g := (Fin.elim0 : Fin 0 → A))
    have hmem : (⟨𝔪, h𝔪⟩ : MaximalSpectrum A) ∈ laurentDomain K (fun _ : Fin 1 ↦ f) (Fin.elim0 : Fin 0 → A) := by
      simpa [mem_laurentDomain] using hle
    let 𝔫 : MaximalSpectrum (L(f)) := ⟨𝔪.map (algebraMap A (L(f))), hsub.isMaximal_map hA hmem⟩
    have hcomap : 𝔫.toPrimeSpectrum.comap (algebraMap A (L(f))) = ⟨𝔪, h𝔪.isPrime⟩ := PrimeSpectrum.ext (hsub.comap_map_of_mem hA hmem)
    rw [← hcomap, ← Module.rankAtStalk_baseChange (p := 𝔫.toPrimeSpectrum),
      Module.rankAtStalk_eq_of_equiv (laurentGluedModule_baseChangeLe hA f φ)]; exact h₁ 𝔫
  · have hsub := LaurentFraction.isAffinoidSubdomainMap hA (f := (Fin.elim0 : Fin 0 → A)) (g := fun _ : Fin 1 ↦ f)
    have hmem : (⟨𝔪, h𝔪⟩ : MaximalSpectrum A) ∈ laurentDomain K (Fin.elim0 : Fin 0 → A) (fun _ : Fin 1 ↦ f) := by
      simpa [mem_laurentDomain] using hge
    let 𝔫 : MaximalSpectrum (G(f)) := ⟨𝔪.map (algebraMap A (G(f))), hsub.isMaximal_map hA hmem⟩
    have hcomap : 𝔫.toPrimeSpectrum.comap (algebraMap A (G(f))) = ⟨𝔪, h𝔪.isPrime⟩ := PrimeSpectrum.ext (hsub.comap_map_of_mem hA hmem)
    rw [← hcomap, ← Module.rankAtStalk_baseChange (p := 𝔫.toPrimeSpectrum),
      Module.rankAtStalk_eq_of_equiv (laurentGluedModule_baseChangeGe hA f φ)]; exact h₂ 𝔫

/-- **Generic rank 1** over an affinoid domain `A` from stalk rank 1 on both Laurent pieces. -/
theorem rankOne_laurentGluedModule [IsDomain A] [Module.Finite (L(f)) M₁] [Module.Projective (L(f)) M₁]
    [Module.Finite (G(f)) M₂] [Module.Projective (G(f)) M₂]
    (φ : (O(f) ⊗[L(f)] M₁) ≃ₗ[O(f)] (O(f) ⊗[G(f)] M₂))
    (h₁ : ∀ p : MaximalSpectrum (L(f)), Module.rankAtStalk M₁ p.toPrimeSpectrum = 1)
    (h₂ : ∀ p : MaximalSpectrum (G(f)), Module.rankAtStalk M₂ p.toPrimeSpectrum = 1) :
    Nonempty (FractionRing A ⊗[A] LaurentGluedModule f M₁ M₂ φ ≃ₗ[FractionRing A] FractionRing A) := by
  let M := LaurentGluedModule f M₁ M₂ φ
  have := moduleFinite_laurentGluedModule hA f φ; have := projective_laurentGluedModule hA f φ
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal A
  have hfr : Module.finrank (FractionRing A) (FractionRing A ⊗[A] M) = 1 := by
    rw [(TensorProduct.isBaseChange A M (FractionRing A)).finrank_eq, ← 𝔪.finrank_fiber_eq_finrank,
      𝔪.finrank_fiber_eq_rankAtStalk, rankAtStalk_laurentGluedModule_eq_one hA f φ h₁ h₂ ⟨𝔪, h𝔪.isPrime⟩]
  exact ⟨(Module.finBasisOfFinrankEq (FractionRing A) (FractionRing A ⊗[A] M) hfr).equivFun.trans
    (LinearEquiv.funUnique (Fin 1) (FractionRing A) (FractionRing A))⟩

/-- **Generic rank 1** when `M₁ ≃ L(f)` and `M₂ ≃ G(f)` are free of rank 1. -/
theorem rankOne_laurentGluedModule_of_free [IsDomain A] (φ : (O(f) ⊗[L(f)] M₁) ≃ₗ[O(f)] (O(f) ⊗[G(f)] M₂))
    (e₁ : Nonempty (M₁ ≃ₗ[L(f)] L(f))) (e₂ : Nonempty (M₂ ≃ₗ[G(f)] G(f))) :
    Nonempty (FractionRing A ⊗[A] LaurentGluedModule f M₁ M₂ φ ≃ₗ[FractionRing A] FractionRing A) := by
  obtain ⟨e₁⟩ := e₁; obtain ⟨e₂⟩ := e₂
  have := Module.Finite.equiv e₁.symm; have := Module.Projective.of_equiv e₁.symm
  have := Module.Finite.equiv e₂.symm; have := Module.Projective.of_equiv e₂.symm
  refine rankOne_laurentGluedModule hA f φ (fun p ↦ ?_) (fun p ↦ ?_)
  · have := p.toPrimeSpectrum.nontrivial; rw [Module.rankAtStalk_eq_of_equiv e₁, Module.rankAtStalk_self, Pi.one_apply]
  · have := p.toPrimeSpectrum.nontrivial; rw [Module.rankAtStalk_eq_of_equiv e₂, Module.rankAtStalk_self, Pi.one_apply]

/-- **Generic rank 1** from maximal-ideal quotient fiber dimensions on both Laurent pieces. -/
theorem rankOne_laurentGluedModule_of_fiber [IsDomain A] [Module.Finite (L(f)) M₁] [Module.Projective (L(f)) M₁]
    [Module.Finite (G(f)) M₂] [Module.Projective (G(f)) M₂]
    (φ : (O(f) ⊗[L(f)] M₁) ≃ₗ[O(f)] (O(f) ⊗[G(f)] M₂))
    (h₁ : ∀ (𝔫 : Ideal (L(f))) [𝔫.IsMaximal],
      letI := Ideal.Quotient.field 𝔫; Module.finrank (L(f) ⧸ 𝔫) ((L(f) ⧸ 𝔫) ⊗[L(f)] M₁) = 1)
    (h₂ : ∀ (𝔫 : Ideal (G(f))) [𝔫.IsMaximal],
      letI := Ideal.Quotient.field 𝔫; Module.finrank (G(f) ⧸ 𝔫) ((G(f) ⧸ 𝔫) ⊗[G(f)] M₂) = 1) :
    Nonempty (FractionRing A ⊗[A] LaurentGluedModule f M₁ M₂ φ ≃ₗ[FractionRing A] FractionRing A) :=
  rankOne_laurentGluedModule hA f φ
    (fun p ↦ have := p.isMaximal; (rankAtStalk_eq_finrank_quotient p).trans (h₁ p.asIdeal))
    (fun p ↦ have := p.isMaximal; (rankAtStalk_eq_finrank_quotient p).trans (h₂ p.asIdeal))

end KiehlTheorem

end Lib.AlgebraicGeometry.Degeneration
