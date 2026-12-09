module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.TwistedField
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1AlgConst
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Algebraic-Constants Reduction for `OrbitTwistedField` (`Constants/AlgReduction`)

Pure field-theory descent theorem: for a finite Galois extension `E / k`, an arbitrary field
extension `K / k`, and an action `ρ : Gal(E / k) →* (K ≃ₐ[k] K)` fixing every element of `K`
algebraic over `k`, any `k`-integral element `z ∈ (K ⊗[k] E)^{diag Gal(E/k)}` has the form
`y ⊗ₜ 1` for some `y ∈ K` algebraic over `k`.

Specialized to `OrbitTwistedField M 𝔫 c₀`, this reduces `OrbitK1ConstantsPropμ M 𝔫 c₀` to
algebraic closedness of `M.KGlob` inside `K(U'_{c₀, muLine})`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Polynomial
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
open scoped Classical nonZeroDivisors NumberField TensorProduct IntermediateField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section AlgReduction

/-- Every `k`-integral element of the diagonal Galois fixed subalgebra of `K ⊗[k] E` lies in
`K_alg ⊗ 1`, provided `ρ : Gal(E / k) →* (K ≃ₐ[k] K)` fixes all elements of `K` algebraic over `k`. -/
theorem exists_tmul_one_of_isIntegral_of_forall_congr_eq
    {k K E : Type*} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
    [FiniteDimensional k E] [IsGalois k E]
    (ρ : (E ≃ₐ[k] E) →* (K ≃ₐ[k] K))
    (hρ_alg : ∀ (σ : E ≃ₐ[k] E) (x : K), IsAlgebraic k x → ρ σ x = x)
    {z : K ⊗[k] E} (hz_int : IsIntegral k z)
    (hz_inv : ∀ σ : E ≃ₐ[k] E, Algebra.TensorProduct.congr (ρ σ) σ z = z) :
    ∃ y : K, IsAlgebraic k y ∧ z = y ⊗ₜ[k] (1 : E) := by
  classical
  have : Algebra.IsSeparable k E := IsGalois.to_isSeparable
  have : Algebra.IsAlgebraic k E := Algebra.IsAlgebraic.of_finite k E
  let b : Module.Basis (Fin (Module.finrank k E)) k E := Module.finBasis k E
  -- Express `z = ∑ i, x i ⊗ₜ b i` via the `K`-basis `1 ⊗ₜ b i` of `K ⊗[k] E`.
  let bK : Module.Basis (Fin (Module.finrank k E)) K (K ⊗[k] E) := b.baseChange K
  let x : Fin (Module.finrank k E) → K := fun i ↦ bK.repr z i
  have hz_sum : z = ∑ i, x i ⊗ₜ[k] b i := by
    have h := (bK.sum_repr z).symm
    refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  -- Dual basis of `b` for `Algebra.traceForm k E`.
  have hnd : (Algebra.traceForm k E).Nondegenerate := traceForm_nondegenerate k E
  have hdual_ex (j : Fin (Module.finrank k E)) :
      ∃ d : E, ∀ i, Algebra.trace k E (d * b i) = if i = j then 1 else 0 := by
    obtain ⟨d, hd⟩ := (LinearMap.BilinForm.toDual _ hnd).surjective (b.coord j)
    refine ⟨d, fun i ↦ ?_⟩
    have hi := LinearMap.congr_fun hd (b i)
    simpa [LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply] using hi
  choose d hd using hdual_ex
  -- Embed `K` and `E` into `Ω := AlgebraicClosure K` to show each coordinate `x j` is algebraic.
  let Ω := AlgebraicClosure K
  let ιE : E →ₐ[k] Ω := IsAlgClosed.lift
  let Φ (σ : E ≃ₐ[k] E) : K ⊗[k] E →ₐ[k] Ω :=
    Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k K Ω) (ιE.comp σ.toAlgHom)
      fun _ _ ↦ Commute.all _ _
  have hΦ_alg (σ : E ≃ₐ[k] E) : IsAlgebraic k (Φ σ z) := by
    obtain ⟨P, hP_monic, hPz⟩ := hz_int
    refine ⟨P, hP_monic.ne_zero, ?_⟩
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_def, hPz, map_zero]
  have hΦ_eval (σ : E ≃ₐ[k] E) : Φ σ z = ∑ i, algebraMap K Ω (x i) * ιE (σ (b i)) := by
    conv_lhs => rw [hz_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Φ]
  have hx_alg (j : Fin (Module.finrank k E)) : IsAlgebraic k (x j) := by
    have hsum_eq : ∑ σ : E ≃ₐ[k] E, ιE (σ (d j)) * Φ σ z = algebraMap K Ω (x j) := by
      simp_rw [hΦ_eval, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm (i : Fin (Module.finrank k E)) :
          ∑ σ : E ≃ₐ[k] E, ιE (σ (d j)) * (algebraMap K Ω (x i) * ιE (σ (b i))) =
            algebraMap K Ω (x i) * algebraMap k Ω (Algebra.trace k E (d j * b i)) := by
        have h1 : ∀ σ : E ≃ₐ[k] E,
            ιE (σ (d j)) * (algebraMap K Ω (x i) * ιE (σ (b i))) =
              algebraMap K Ω (x i) * ιE (σ (d j * b i)) := fun σ ↦ by
          rw [map_mul, map_mul]; ring
        rw [Finset.sum_congr rfl fun σ _ ↦ h1 σ, ← Finset.mul_sum, ← map_sum,
          ← trace_eq_sum_automorphisms, AlgHom.commutes]
      simp only [hterm, hd, apply_ite (algebraMap k Ω), map_one, map_zero, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hΩ_alg : IsAlgebraic k (algebraMap K Ω (x j)) := by
      rw [← hsum_eq]
      refine Finset.sum_induction (p := IsAlgebraic k) _ (fun _ _ ha hb ↦ ha.add hb)
        isAlgebraic_zero fun σ _ ↦ ?_
      have hd_alg : IsAlgebraic k (ιE (σ (d j))) :=
        (Algebra.IsAlgebraic.isAlgebraic (R := k) (σ (d j))).algHom ιE
      exact hd_alg.mul (hΦ_alg σ)
    exact (isAlgebraic_algebraMap_iff (algebraMap K Ω).injective).mp hΩ_alg
  -- Therefore `ρ σ` fixes every `x i`, so `(id ⊗ σ) z = z` for every `σ : Gal(E / k)`.
  have hz_id_sigma (σ : E ≃ₐ[k] E) :
      TensorProduct.map (LinearMap.id : K →ₗ[k] K) σ.toLinearMap z = z := by
    have hinv := hz_inv σ
    conv_lhs => rw [hz_sum]
    conv_rhs => rw [← hinv, hz_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, AlgEquiv.toLinearMap_apply,
      Algebra.TensorProduct.congr, AlgEquiv.ofAlgHom_apply, Algebra.TensorProduct.map_tmul]
    exact congrArg (· ⊗ₜ[k] σ (b i)) (hρ_alg σ (x i) (hx_alg i)).symm
  -- Expand in a `k`-basis `a` of `K` and use `IsGalois.fixedField_top` on the `E`-coefficients.
  let a := Module.Basis.ofVectorSpace k K
  let coordE (m : Module.Basis.ofVectorSpaceIndex k K) : E :=
    (TensorProduct.lid k E) ((a.coord m).rTensor E z)
  have hcoord_mem (m : Module.Basis.ofVectorSpaceIndex k K) :
      ∃ c : k, algebraMap k E c = coordE m := by
    have hfix : coordE m ∈ IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[k] E)) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro σ _
      change σ ((TensorProduct.lid k E) ((a.coord m).rTensor E z)) =
        (TensorProduct.lid k E) ((a.coord m).rTensor E z)
      have hcomm : ∀ w : K ⊗[k] E,
          σ ((TensorProduct.lid k E) ((a.coord m).rTensor E w)) =
            (TensorProduct.lid k E) ((a.coord m).rTensor E
              (TensorProduct.map (LinearMap.id : K →ₗ[k] K) σ.toLinearMap w)) := fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul u v => simp [Algebra.smul_def]
        | add w₁ w₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      rw [hcomm z, hz_id_sigma σ]
    rw [IsGalois.fixedField_top] at hfix
    exact IntermediateField.mem_bot.mp hfix
  choose c hc using hcoord_mem
  -- Reconstruct `z = (∑ m ∈ supp, c m • a m) ⊗ₜ 1`.
  have ha_repr (u : K) : u = ∑ m ∈ (a.repr u).support, (a.repr u m) • a m := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (a.linearCombination_repr u).symm
  let S : Finset (Module.Basis.ofVectorSpaceIndex k K) :=
    Finset.univ.biUnion fun i : Fin (Module.finrank k E) ↦ (a.repr (x i)).support
  have hz_a : z = ∑ m ∈ S, a m ⊗ₜ[k] coordE m := by
    have hcoord_sum (m : Module.Basis.ofVectorSpaceIndex k K) :
        coordE m = ∑ i : Fin (Module.finrank k E), (a.repr (x i) m) • b i := by
      dsimp only [coordE]
      conv_lhs => rw [hz_sum]
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Module.Basis.coord_apply]
    have hxi_S (i : Fin (Module.finrank k E)) : x i = ∑ m ∈ S, (a.repr (x i) m) • a m := by
      conv_lhs => rw [ha_repr (x i)]
      refine Finset.sum_subset
        (Finset.subset_biUnion_of_mem (fun j ↦ (a.repr (x j)).support) (Finset.mem_univ i))
        fun m _ hm ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hm, zero_smul]
    calc z = ∑ i, (∑ m ∈ S, (a.repr (x i) m) • a m) ⊗ₜ[k] b i := by
            conv_lhs => rw [hz_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [← hxi_S i]
      _ = ∑ i, ∑ m ∈ S, a m ⊗ₜ[k] ((a.repr (x i) m) • b i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [TensorProduct.sum_tmul]
            exact Finset.sum_congr rfl fun m _ ↦ TensorProduct.smul_tmul _ _ _
      _ = ∑ m ∈ S, a m ⊗ₜ[k] (∑ i, (a.repr (x i) m) • b i) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun m _ ↦ (TensorProduct.tmul_sum _ _ _).symm
      _ = ∑ m ∈ S, a m ⊗ₜ[k] coordE m :=
            Finset.sum_congr rfl fun m _ ↦ by rw [hcoord_sum m]
  let y : K := ∑ m ∈ S, c m • a m
  have hzy : z = y ⊗ₜ[k] (1 : E) := by
    rw [hz_a]
    simp only [y, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← hc m, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have hy_alg : IsAlgebraic k y := by
    have hΦ1 : Φ 1 z = algebraMap K Ω y := by
      rw [hzy]; simp [Φ]
    exact (isAlgebraic_algebraMap_iff (algebraMap K Ω).injective).mp (hΦ1 ▸ hΦ_alg 1)
  exact ⟨y, hy_alg, hzy⟩

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Reduction of `OrbitK1ConstantsPropμ M 𝔫 c₀` to algebraic closedness of `M.KGlob` in
`K(U'_{c₀, muLine})`. -/
theorem orbitK1ConstantsPropμ_of_algClosed_orbitK1
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (hK1 :
      letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
        isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
      letI : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
        kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
      ∀ y : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField,
        IsAlgebraic M.KGlob y →
        y ∈ Set.range (orbitK1ConstHom M 𝔫 c₀ (muLine P 𝔫))) :
    OrbitK1ConstantsPropμ M 𝔫 c₀ := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : IsDominant (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left :=
    isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  let : FiniteDimensional M.KGlob (OrbitEcyc M 𝔫) := finiteDimensional_orbitEcyc M 𝔫
  let : IsGalois M.KGlob (OrbitEcyc M 𝔫) := isGalois_orbitEcyc M 𝔫
  let : Algebra M.KGlob (OrbitTwistedField M 𝔫 c₀) := (kGlobToTwistedField M 𝔫 c₀).toAlgebra
  intro x hx
  -- Push `IsIntegral M.KGlob x` from `OrbitTwistedField` into `OrbitCompositumRing`.
  have hval_algHom : ∃ ι : OrbitTwistedField M 𝔫 c₀ →ₐ[M.KGlob] OrbitCompositumRing M 𝔫 c₀,
      ∀ w, ι w = w.val.1 := by
    refine ⟨{ toFun := fun w ↦ w.val.1
              map_one' := OrbitTwistedField.val_one M 𝔫 c₀
              map_mul' := fun a b ↦ OrbitTwistedField.val_mul M 𝔫 c₀ a b
              map_zero' := OrbitTwistedField.val_zero M 𝔫 c₀
              map_add' := fun a b ↦ OrbitTwistedField.val_add M 𝔫 c₀ a b
              commutes' := fun k ↦ by
                change (kGlobToTwistedField M 𝔫 c₀ k).val.1 =
                  algebraMap M.KGlob (OrbitCompositumRing M 𝔫 c₀) k
                change (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left
                  (orbitBaseConstHom M 𝔫 c₀ k)) ⊗ₜ[M.KGlob] (1 : OrbitEcyc M 𝔫) = _
                have hconst : dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left
                    (orbitBaseConstHom M 𝔫 c₀ k) = orbitK1ConstHom M 𝔫 c₀ (muLine P 𝔫) k :=
                  RingHom.congr_fun (orbitK1ToBase_comp_constHom M 𝔫 c₀ (muLine P 𝔫)) k
                rw [hconst, Algebra.TensorProduct.algebraMap_apply]
                rfl }, fun _ ↦ rfl⟩
  obtain ⟨ι, hι⟩ := hval_algHom
  have hx_int_comp : IsIntegral M.KGlob x.val.1 := by
    rw [← hι x]
    exact hx.map ι
  let ρ : (OrbitEcyc M 𝔫 ≃ₐ[M.KGlob] OrbitEcyc M 𝔫) →*
      ((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField ≃ₐ[M.KGlob]
        (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField) :=
    (orbitK1ScaleAut M 𝔫 c₀).comp (orbitCycChar M 𝔫)
  have hρ_alg : ∀ (σ : OrbitEcyc M 𝔫 ≃ₐ[M.KGlob] OrbitEcyc M 𝔫)
      (y : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField),
      IsAlgebraic M.KGlob y → ρ σ y = y := fun σ y hy ↦
    dominantFunctionFieldMap_orbitK1ScaleAct_eq_of_isAlgebraic M 𝔫 c₀ (orbitCycChar M 𝔫 σ) y hy
  obtain ⟨y, hy_alg, hxy⟩ := exists_tmul_one_of_isIntegral_of_forall_congr_eq ρ hρ_alg hx_int_comp
    x.val.2
  obtain ⟨c, hc⟩ := hK1 y hy_alg
  refine ⟨c, OrbitTwistedField.ext ?_⟩
  rw [← hι, hι, ← hι (algebraMap M.KGlob _ c), AlgHom.commutes, hxy, ← hc,
    Algebra.TensorProduct.algebraMap_apply]
  rfl

end AlgReduction

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
