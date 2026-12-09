module

public import Lib.HilbertModularForms.Geometry.Engine.GaloisDescentQExp
public import Lib.HilbertModularForms.Geometry.Engine.RMFlatBridgeAndShimura
public import Lib.HilbertModularForms.Newforms.GaloisDescentSpan
public import Lib.HilbertModularForms.Silliman.Rationality.Descent.InvarianceInterface
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalQExp
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Coherent.Basic

/-!
# Galois Descent for `q`-Expansions (`ℂ → K_glob → ℚ → ℤ`) (`GaloisDescentQExp`)

1. `one_tmul_injective` & `autTensorAction_span_descent`: `Aut(ℂ / K)`-descent on `ℂ ⊗[K] M` for
   finite-dimensional spaces over countable fields `K ↪ ℂ` (wrapping `galois_descent_span`).
2. `galois_descent_qExpansion_rat` & `galois_descent_formalQSeries_rat`: Hilbert 90 / Speiser
   Galois descent from a Galois number field `K / ℚ` down to `ℚ` on `Gal(K/ℚ)`-stable subspaces of
   `QExpansion F K` and `FormalQSeries F M K` via the `ℚ`-trace-dual basis.
3. `qLFull_K_injOn_modSubspace` & `exists_K_point_of_qExp_in_K`: descends any `z ∈ V ≤ modSubspace`
   with `qLFull_ℂ z` defined over `K_glob` to a unique `K_glob`-rational point `m ∈ V_K`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Cardinal Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.Descent

section TensorAndAutDescent

/-- Over any field `K` with `Algebra K ℂ`, `m ↦ (1 : ℂ) ⊗ₜ[K] m` is injective. -/
theorem one_tmul_injective {K M : Type*} [Field K] [Algebra K ℂ] [AddCommGroup M] [Module K M] :
    Function.Injective (fun m : M ↦ (1 : ℂ) ⊗ₜ[K] m) := by
  obtain ⟨r, hr⟩ := (Algebra.linearMap K ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K ℂ).injective)
  have hr1 : r (1 : ℂ) = 1 := by
    have h := LinearMap.congr_fun hr (1 : K)
    simpa [Algebra.linearMap_apply] using h
  intro m₁ m₂ h
  have h' := congrArg (fun z : ℂ ⊗[K] M ↦ TensorProduct.lid K M (LinearMap.rTensor M r z)) h
  simpa [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hr1] using h'

/-- Semilinear inclusion `m ↦ (1 : ℂ) ⊗ₜ[K] m`. -/
def oneTmulSemilinear (K M : Type*) [Field K] [Algebra K ℂ] [AddCommGroup M] [Module K M] :
    M →ₛₗ[algebraMap K ℂ] (ℂ ⊗[K] M) where
  toFun m := (1 : ℂ) ⊗ₜ[K] m
  map_add' _ _ := TensorProduct.tmul_add _ _ _
  map_smul' k m := by
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]

/-- **`Aut(ℂ / K)`-descent on finite-dimensional `ℂ ⊗[K] M`:**
for any countable field `K ↪ ℂ` and finite-dimensional `K`-vector space `M`, every
`Aut(ℂ / K)`-stable `ℂ`-subspace `U ≤ ℂ ⊗[K] M` is spanned over `ℂ` by its `K`-rational points
`{(1 : ℂ) ⊗ₜ[K] m | (1 : ℂ) ⊗ₜ[K] m ∈ U}`. -/
theorem autTensorAction_span_descent {K M : Type} [Field K] [Algebra K ℂ] (hK : #K ≤ ℵ₀)
    [AddCommGroup M] [Module K M] [Module.Finite K M] (U : Submodule ℂ (ℂ ⊗[K] M))
    (hU : ∀ (σ : ℂ ≃ₐ[K] ℂ) (z : ℂ ⊗[K] M), z ∈ U → autTensorAction σ z ∈ U) :
    U = Submodule.span ℂ ((fun m : M ↦ (1 : ℂ) ⊗ₜ[K] m) '' {m : M | (1 : ℂ) ⊗ₜ[K] m ∈ U}) := by
  let n := Module.finrank K M
  let B : Module.Basis (Fin n) K M := Module.finBasis K M
  let toF : (ℂ ⊗[K] M) →ₗ[ℂ] (Fin n → ℂ) :=
    AlgebraTensorModule.lift
      { toFun := fun c ↦
          { toFun := fun m i ↦ c * algebraMap K ℂ (B.repr m i)
            map_add' := fun m₁ m₂ ↦ funext fun i ↦ by simp [map_add, mul_add]
            map_smul' := fun k m ↦ funext fun i ↦ by
              simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply,
                Pi.smul_apply, Algebra.smul_def]
              ring }
        map_add' := fun c₁ c₂ ↦ LinearMap.ext fun m ↦ funext fun i ↦ by simp [add_mul]
        map_smul' := fun c₁ c₂ ↦ LinearMap.ext fun m ↦ funext fun i ↦ by simp [mul_assoc] }
  let invF : (Fin n → ℂ) →ₗ[ℂ] (ℂ ⊗[K] M) :=
    { toFun := fun v ↦ ∑ i : Fin n, v i ⊗ₜ[K] B i
      map_add' := fun v₁ v₂ ↦ by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun i _ ↦ (TensorProduct.smul_tmul' c (v i) (B i)).symm }
  let e : (ℂ ⊗[K] M) ≃ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := toF
      invFun := invF
      left_inv := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul c m =>
          change ∑ i : Fin n, (c * algebraMap K ℂ (B.repr m i)) ⊗ₜ[K] B i = c ⊗ₜ[K] m
          have hm : ∑ i : Fin n, (c * algebraMap K ℂ (B.repr m i)) ⊗ₜ[K] B i =
              c ⊗ₜ[K] (∑ i : Fin n, B.repr m i • B i) := by
            rw [TensorProduct.tmul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
          rw [hm, B.sum_repr]
        | add u v hu hv => rw [map_add, map_add, hu, hv]
      right_inv := fun v ↦ funext fun j ↦ by
        change (toF (∑ i : Fin n, v i ⊗ₜ[K] B i)) j = v j
        rw [map_sum, Finset.sum_apply]
        have hterm (i : Fin n) : (toF (v i ⊗ₜ[K] B i)) j = if i = j then v i else 0 := by
          change v i * algebraMap K ℂ (B.repr (B i) j) = _
          rw [B.repr_self, Finsupp.single_apply]
          split_ifs <;> simp
        simp_rw [hterm]; simp
      map_add' := toF.map_add
      map_smul' := toF.map_smul }
  have he_tmul (c : ℂ) (m : M) (i : Fin n) :
      e (c ⊗ₜ[K] m) i = c * algebraMap K ℂ (B.repr m i) := rfl
  have he_aut (σ : ℂ ≃ₐ[K] ℂ) (z : ℂ ⊗[K] M) :
      e (autTensorAction σ z) = fun i ↦ σ (e z i) := by
    induction z using TensorProduct.inductionOn with
    | tmul c m =>
      funext i; rw [autTensorAction_tmul, he_tmul, he_tmul, map_mul, σ.commutes]
    | add u v hu hv =>
      funext i; simp [map_add, hu, hv]
  let U_fin : Submodule ℂ (Fin n → ℂ) := U.map e.toLinearMap
  have hU_fin : ∀ (σ : ℂ ≃ₐ[K] ℂ), ∀ u ∈ U_fin, (fun i ↦ σ (u i)) ∈ U_fin := by
    rintro σ _ ⟨z, hz, rfl⟩
    exact ⟨autTensorAction σ z, hU σ z hz, he_aut σ z⟩
  have hdesc := galois_descent_span hK U_fin hU_fin
  refine le_antisymm ?_ (Submodule.span_le.mpr (by rintro _ ⟨m, hm, rfl⟩; exact hm))
  intro z hz
  have hz_fin : e z ∈ U_fin := Submodule.mem_map_of_mem hz
  rw [hdesc] at hz_fin
  rw [← e.symm_apply_apply z]
  suffices hgen : ∀ y ∈ Submodule.span ℂ _,
      e.symm y ∈ Submodule.span ℂ
        ((fun m : M ↦ (1 : ℂ) ⊗ₜ[K] m) '' {m : M | (1 : ℂ) ⊗ₜ[K] m ∈ U}) from hgen (e z) hz_fin
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨v, hv, rfl⟩
    let m : M := B.equivFun.symm v
    have hm_eq : e ((1 : ℂ) ⊗ₜ[K] m) = fun i ↦ algebraMap K ℂ (v i) := by
      funext i; rw [he_tmul, one_mul]
      have hrep : B.repr m i = v i := congrFun (B.equivFun.apply_symm_apply v) i
      rw [hrep]
    have hm_mem : (1 : ℂ) ⊗ₜ[K] m ∈ U := by
      have hv' : (fun i ↦ algebraMap K ℂ (v i)) ∈ U_fin := hv
      rw [← hm_eq] at hv'
      rcases hv' with ⟨z', hz', hzeq⟩
      exact (e.injective hzeq) ▸ hz'
    have hsymm : e.symm (fun i ↦ algebraMap K ℂ (v i)) = (1 : ℂ) ⊗ₜ[K] m := by
      rw [← hm_eq, e.symm_apply_apply]
    change e.symm (fun i ↦ algebraMap K ℂ (v i)) ∈ _
    rw [hsymm]
    exact Submodule.subset_span ⟨m, hm_mem, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

lemma card_le_aleph0_of_numberField (K : Type) [Field K] [NumberField K] : #K ≤ ℵ₀ := by
  have : Countable K := Function.Injective.countable (Module.finBasis ℚ K).equivFun.injective
  exact Cardinal.mk_le_aleph0

end TensorAndAutDescent

section Hilbert90QExpDescent

variable {F : Type} [Field F] [NumberField F]

/-- **Hilbert 90 / Speiser Galois descent (`K → ℚ`) on `QExpansion F K`:**
any `K`-subspace `W ≤ QExpansion F K` stabilized by `Gal(K/ℚ)` is spanned over `K` by its
`ℚ`-rational points. -/
theorem galois_descent_qExpansion_rat {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (W : Submodule K (QExpansion F K))
    (hgal : ∀ (σ : Gal(K/ℚ)) (q : QExpansion F K), q ∈ W → QExpansion.map σ.toRingHom q ∈ W) :
    W = Submodule.span K (QExpansion.map (algebraMap ℚ K) ''
      {q : QExpansion F ℚ | QExpansion.map (algebraMap ℚ K) q ∈ W}) := by
  obtain ⟨n, b, bStar, hrecon⟩ := exists_rat_traceDual_intBasis K
  refine le_antisymm (fun q hq ↦ ?_) (Submodule.span_le.mpr (by rintro _ ⟨q, hq, rfl⟩; exact hq))
  let q_i : Fin n → QExpansion F ℚ := fun i ↦
    (fun 𝔪 ↦ Algebra.trace ℚ K ((b i : K) * q.1 𝔪),
     fun cl ↦ Algebra.trace ℚ K ((b i : K) * q.2 cl))
  have hq_i_W (i : Fin n) : QExpansion.map (algebraMap ℚ K) (q_i i) ∈ W := by
    have hsum : QExpansion.map (algebraMap ℚ K) (q_i i) =
        ∑ σ : Gal(K/ℚ), σ (b i : K) • QExpansion.map σ.toRingHom q := by
      have htr (x : K) : algebraMap ℚ K (Algebra.trace ℚ K x) = ∑ σ : Gal(K/ℚ), σ x :=
        trace_eq_sum_automorphisms (K := ℚ) (L := K) x
      ext 𝔪
      · change algebraMap ℚ K (Algebra.trace ℚ K ((b i : K) * q.1 𝔪)) = _
        rw [htr]
        simp only [Prod.fst_sum, Prod.smul_fst, QExpansion.map, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        rfl
      · change algebraMap ℚ K (Algebra.trace ℚ K ((b i : K) * q.2 𝔪)) = _
        rw [htr]
        simp only [Prod.snd_sum, Prod.smul_snd, QExpansion.map, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        rfl
    rw [hsum]
    exact W.sum_mem fun σ _ ↦ W.smul_mem _ (hgal σ q hq)
  have hq_eq : q = ∑ i : Fin n, bStar i • QExpansion.map (algebraMap ℚ K) (q_i i) := by
    have hcoord (x : K) : x = ∑ i : Fin n, bStar i * algebraMap ℚ K (Algebra.trace ℚ K ((b i : K) * x)) := by
      conv_lhs => rw [hrecon x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, mul_comm]
    ext 𝔪
    · rw [Prod.fst_sum, Finset.sum_apply]; exact hcoord (q.1 𝔪)
    · rw [Prod.snd_sum, Finset.sum_apply]; exact hcoord (q.2 𝔪)
  rw [hq_eq]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ (bStar i) (Submodule.subset_span ⟨q_i i, hq_i_W i, rfl⟩)

/-- **Hilbert 90 / Speiser Galois descent (`K → ℚ`) on `FormalQSeries F M K`:**
any `K`-subspace `W ≤ FormalQSeries F M K` stabilized by `Gal(K/ℚ)` is spanned over `K` by its
`ℚ`-rational points. -/
theorem galois_descent_formalQSeries_rat [NumberField.IsTotallyReal F]
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (W : Submodule K (FormalQSeries F M K))
    (hgal : ∀ (σ : Gal(K/ℚ)) (f : FormalQSeries F M K),
      f ∈ W → TateCuspData.mapFormalQSeries σ.toRingHom f ∈ W) :
    W = Submodule.span K (TateCuspData.mapFormalQSeries (algebraMap ℚ K) ''
      {f : FormalQSeries F M ℚ | TateCuspData.mapFormalQSeries (algebraMap ℚ K) f ∈ W}) := by
  obtain ⟨n, b, bStar, hrecon⟩ := exists_rat_traceDual_intBasis K
  refine le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.mpr (by rintro _ ⟨f, hf, rfl⟩; exact hf))
  let f_i : Fin n → FormalQSeries F M ℚ := fun i ↦
    ⟨fun ν ↦ Algebra.trace ℚ K ((b i : K) * f.coeff ν)⟩
  have hsmul_coeff (c : K) (g : FormalQSeries F M K) (ν : PosSupport M) :
      (c • g).coeff ν = c * g.coeff ν := by
    rw [Algebra.smul_def]
    have hmem : (PosSupport.zero M, ν) ∈ posPairs M ν := FormalQSeries.mem_posPairs.mpr (zero_add _)
    change (∑ p ∈ posPairs M ν, (if p.1 = PosSupport.zero M then c else 0) * g.coeff p.2) = c * g.coeff ν
    rw [Finset.sum_eq_single (PosSupport.zero M, ν) (fun p hp hne ↦ by
      split_ifs with h0
      · exfalso; apply hne; refine Prod.ext h0 (Subtype.ext ?_)
        have hp' := FormalQSeries.mem_posPairs.mp hp
        have h0' : p.1.1 = 0 := congrArg Subtype.val h0
        change p.2.1 = ν.1; rw [h0', zero_add] at hp'; exact hp'
      · exact zero_mul _) (fun h ↦ absurd hmem h)]; simp
  have hsum_coeff {ι : Type} (s : Finset ι) (g : ι → FormalQSeries F M K) (ν : PosSupport M) :
      (∑ i ∈ s, g i).coeff ν = ∑ i ∈ s, (g i).coeff ν := by
    induction s using Finset.induction with
    | empty => simp; rfl
    | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih
  have hf_i_W (i : Fin n) : TateCuspData.mapFormalQSeries (algebraMap ℚ K) (f_i i) ∈ W := by
    have hsum : TateCuspData.mapFormalQSeries (algebraMap ℚ K) (f_i i) =
        ∑ σ : Gal(K/ℚ), σ (b i : K) • TateCuspData.mapFormalQSeries σ.toRingHom f := by
      ext ν
      rw [hsum_coeff Finset.univ]
      change algebraMap ℚ K (Algebra.trace ℚ K ((b i : K) * f.coeff ν)) = _
      rw [trace_eq_sum_automorphisms (K := ℚ) (L := K)]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [hsmul_coeff, map_mul]; rfl
    rw [hsum]
    exact W.sum_mem fun σ _ ↦ W.smul_mem _ (hgal σ f hf)
  have hf_eq : f = ∑ i : Fin n, bStar i • TateCuspData.mapFormalQSeries (algebraMap ℚ K) (f_i i) := by
    ext ν; rw [hsum_coeff Finset.univ]
    conv_lhs => rw [hrecon (f.coeff ν)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsmul_coeff, Algebra.smul_def, mul_comm]; rfl
  rw [hf_eq]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ (bStar i) (Submodule.subset_span ⟨f_i i, hf_i_W i, rfl⟩)

end Hilbert90QExpDescent

section KGlobPointDescent

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Injectivity of `qLFull_K` on `K_glob`-rational points of `modSubspace`. -/
theorem qLFull_K_injOn_modSubspace (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    Set.InjOn (qLFull_K P 𝔫 d_glob)
      {m : MFull P 𝔫 d_glob | (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ modSubspace hF P 𝔫 hd} := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  rintro m₁ ⟨f₁, hf₁, h₁⟩ m₂ ⟨f₂, hf₂, h₂⟩ hq
  have hq1 := qExp_eq_of_anFullEquiv_eq_modularForms hF P 𝔫 𝔫 hd hf₁ h₁
  have hq2 := qExp_eq_of_anFullEquiv_eq_modularForms hF P 𝔫 𝔫 hd hf₂ h₂
  rw [qLFull_ℂ_tmul, one_smul] at hq1 hq2
  have hf_eq : f₁ = f₂ := qExp_injOn P _ 𝔫 hf₁ hf₂ (by rw [hq1, hq2, hq])
  have han : anFullEquiv hF P 𝔫 hd ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] m₁) =
      anFullEquiv hF P 𝔫 hd ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] m₂) :=
    funext fun cl ↦ Subtype.ext ((h₁ cl).trans (by rw [hf_eq, ← h₂ cl]))
  exact one_tmul_injective ((anFullEquiv hF P 𝔫 hd).injective han)

/-- Descends any `z ∈ V ≤ modSubspace` (spanned by its `K_glob`-points) whose `q`-expansion lies
in `QExpansion F (K_glob P 𝔫)` to a unique `K_glob`-point `m` with `(1 : ℂ) ⊗ₜ m = z`. -/
theorem exists_K_point_of_qExp_in_K (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob)
    (V : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      Submodule ℂ (ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d_glob))
    (hV_le : V ≤ modSubspace hF P 𝔫 hd)
    (hV_span : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ∀ z ∈ V, z ∈ Submodule.span ℂ
        ((fun m : MFull P 𝔫 d_glob ↦ (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m) ''
          {m | (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ V}))
    {z : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d_glob}
    (hzV : z ∈ V) {q : QExpansion F (K_glob P 𝔫)}
    (hzq : qLFull_ℂ P 𝔫 d_glob z = QExpansion.map (ιK_glob P 𝔫) q) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    ∃ m : MFull P 𝔫 d_glob,
      (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m = z ∧
      (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ V ∧
      qLFull_K P 𝔫 d_glob m = q := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  let V_K : Submodule (K_glob P 𝔫) (MFull P 𝔫 d_glob) :=
    V.comap (oneTmulSemilinear (K_glob P 𝔫) (MFull P 𝔫 d_glob))
  let incC : (ℂ ⊗[K_glob P 𝔫] V_K) →ₗ[ℂ] (ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d_glob) :=
    LinearMap.baseChange ℂ V_K.subtype
  have hlift : ∃ w : ℂ ⊗[K_glob P 𝔫] V_K, incC w = z := by
    have hz' := hV_span z hzV
    clear hzV hzq
    induction hz' using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨m, hm, rfl⟩
      exact ⟨(1 : ℂ) ⊗ₜ[K_glob P 𝔫] ⟨m, hm⟩, LinearMap.baseChange_tmul V_K.subtype 1 ⟨m, hm⟩⟩
    | zero => exact ⟨0, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨w₁, rfl⟩ := hx; obtain ⟨w₂, rfl⟩ := hy
      exact ⟨w₁ + w₂, map_add _ _ _⟩
    | smul c x _ hx =>
      obtain ⟨w, rfl⟩ := hx
      exact ⟨c • w, map_smul _ _ _⟩
  obtain ⟨w, rfl⟩ := hlift
  let qM : V_K →ₗ[K_glob P 𝔫] QExpansion F (K_glob P 𝔫) :=
    (qLFull_K P 𝔫 d_glob).comp V_K.subtype
  have hqM_inj : Function.Injective qM := fun x y hxy ↦
    Subtype.ext (qLFull_K_injOn_modSubspace hF P 𝔫 hd
      (hV_le (show (1 : ℂ) ⊗ₜ[K_glob P 𝔫] x.1 ∈ V from x.2))
      (hV_le (show (1 : ℂ) ⊗ₜ[K_glob P 𝔫] y.1 ∈ V from y.2)) hxy)
  let qC : (ℂ ⊗[K_glob P 𝔫] V_K) →ₗ[ℂ] QExpansion F ℂ := (qLFull_ℂ P 𝔫 d_glob).comp incC
  have hqC_tmul (c : ℂ) (m : V_K) :
      qC (c ⊗ₜ[K_glob P 𝔫] m) = c • QExpansion.map (algebraMap (K_glob P 𝔫) ℂ) (qM m) := by
    change qLFull_ℂ P 𝔫 d_glob (incC (c ⊗ₜ[K_glob P 𝔫] m)) = _
    rw [LinearMap.baseChange_tmul]; exact qLFull_ℂ_tmul P 𝔫 d_glob c m.1
  obtain ⟨m, ⟨hm_eq, hm_q⟩, -⟩ := exists_descent_of_qExp_in_field qM hqM_inj qC hqC_tmul hzq
  refine ⟨m.1, ?_, m.2, hm_q⟩
  have h := congrArg incC hm_eq
  simpa [incC, LinearMap.baseChange_tmul] using h

end KGlobPointDescent

end Lib.HilbertModularForms.Silliman.Rationality.Descent
