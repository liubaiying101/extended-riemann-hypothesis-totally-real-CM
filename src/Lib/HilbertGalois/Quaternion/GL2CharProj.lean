module

public import Lib.HilbertGalois.Quaternion.AdelicSplitting
import Lib.HilbertModularForms.FiniteDim.FiniteDimensional
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact

/-!
# `GL₂` test-function convolution, `charProjTestFn`, and `CuspFormsChar` trace reduction

Round-3 skeleton split from `GL2PeterssonTrace.lean`:
* `gl2ConvOp_mem_cuspForms`: `gl2ConvOp (K1 𝔫) φ` preserves `CuspForms k (K1 𝔫)`.
* `isGL2TestFn_charProjTestFn` & `isGL2TestFn_gl2Conv`: public closure properties of `IsGL2TestFn`.
* `trace_cuspFormsChar_eq_trace_cuspForms_charProj`: trace of `φ` on `S_k(𝔫, ψ)` equals trace of
  `e_ψ ⋆ φ` on `S_k(K₁(𝔫))`.
-/

@[expose] public section
noncomputable section

open NumberField Lib.HilbertModularForms IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Convolution with any `K₁(𝔫)`-bi-invariant test function preserves `CuspForms (k : ℤ) (K1 𝔫)`. -/
theorem gl2ConvOp_mem_cuspForms {k : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    {f : AdelicFn F} (hf : f ∈ CuspForms (k : ℤ) (K1 𝔫)) :
    gl2ConvOp (K1 𝔫) φ f ∈ CuspForms (k : ℤ) (K1 𝔫) := by
  have hsum : gl2ConvOp (K1 𝔫) φ f = ∑ q ∈ hφ.2.2.toFinset, φ q.out • rightTranslate q.out f := by
    ext z g
    rw [gl2ConvOp, tsum_eq_sum (s := hφ.2.2.toFinset) fun q hq ↦ by
      simp [show φ q.out = 0 by simpa [Set.Finite.mem_toFinset] using hq]]
    simp [Finset.sum_apply, rightTranslate]
  have hmem (S : Submodule ℂ (AdelicFn F)) (hS : ∀ q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫, rightTranslate q.out f ∈ S) :
      gl2ConvOp (K1 𝔫) φ f ∈ S := by rw [hsum]; exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (hS q)
  have haut : gl2ConvOp (K1 𝔫) φ f ∈ automorphicSubmodule (k : ℤ) := hmem _ fun q ↦ by
    rw [mem_automorphicSubmodule_iff]; intro γ hγ x
    simpa [rightTranslate, mul_assoc] using mem_automorphicSubmodule_iff.mp hf.1.1.1.1 γ hγ (x * q.out)
  have hinv : gl2ConvOp (K1 𝔫) φ f ∈ invariantSubmodule (K1 𝔫) := by
    rw [mem_invariantSubmodule_iff]; intro u hu z g; simp only [gl2ConvOp]
    refine (tsum_congr fun q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫 ↦ ?_).trans (Equiv.tsum_eq (MulAction.toPerm (⟨u, hu⟩ : K1 𝔫)) _)
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) (u * q.out)
    have hmk : (QuotientGroup.mk (s := K1 𝔫) (u * q.out) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫) = (⟨u, hu⟩ : K1 𝔫) • q := by
      change (⟨u, hu⟩ : K1 𝔫) • (QuotientGroup.mk (s := K1 𝔫) q.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫) = _; rw [QuotientGroup.out_eq']
    have hout : ((MulAction.toPerm (⟨u, hu⟩ : K1 𝔫) q).out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) = u * q.out * k₀ := by simpa [MulAction.toPerm_apply, hmk] using hk₀
    rw [hout, hφ.2.1 k₀ k₀.2, hφ.1 u hu, show g * (u * q.out * k₀) = (g * u * q.out) * k₀ by group, mem_invariantSubmodule_iff.mp hf.1.1.1.2 k₀ k₀.2]
  exact ⟨⟨⟨⟨haut, hinv⟩, hmem _ fun q g ↦ hf.1.1.2 _⟩, hmem _ fun q g ↦ hf.1.2 _⟩, hmem _ fun q g ↦ hf.2 _⟩

omit [IsTotallyReal F] in
private lemma finite_narrowRayClassGroup (𝔫 : (Ideal (𝓞 F))⁰) : Finite (NarrowRayClassGroup 𝔫) := by
  let K := (rayClassToClassGroup (narrowRayModulus 𝔫)).ker
  have : Finite K := Finite.of_surjective
    (fun x ↦ (⟨residueSignRayClass (narrowRayModulus 𝔫) x,
      (range_residueSignRayClass (narrowRayModulus 𝔫)).le ⟨x, rfl⟩⟩ : K))
    fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := (range_residueSignRayClass (narrowRayModulus 𝔫)).symm.le hy; ⟨x, Subtype.ext hx⟩
  have : Finite (NarrowRayClassGroup 𝔫 ⧸ K) := Finite.of_injective _
    (QuotientGroup.quotientKerEquivRange (rayClassToClassGroup (narrowRayModulus 𝔫))).injective
  refine Finite.of_injective (fun c : NarrowRayClassGroup 𝔫 ↦
    ((QuotientGroup.mk c : NarrowRayClassGroup 𝔫 ⧸ K),
      (⟨(QuotientGroup.mk (s := K) c).out⁻¹ * c,
        QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk (s := K) c))⟩ : K))) fun c₁ c₂ h ↦ ?_
  have hq := congrArg Prod.fst h; dsimp only at hq
  have hv := congrArg (fun p ↦ (p.2 : NarrowRayClassGroup 𝔫)) h; dsimp only at hv
  rw [hq] at hv; exact mul_left_cancel hv

omit [IsTotallyReal F] in
private lemma scalarGL_mul_comm (z : 𝔸ᶠ[𝓞 F, F]ˣ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    scalarGL z * g = g * scalarGL z := by
  ext i j; simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]

omit [IsTotallyReal F] in
private lemma charProjTestFn_eq_zero_of_not_mem_range (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (rep : NarrowRayClassGroup 𝔫 → idealsPrimeTo (narrowRayModulus 𝔫))
    {q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫}
    (hq : q ∉ Set.range (fun c : NarrowRayClassGroup 𝔫 ↦
      (QuotientGroup.mk (scalarGL (primeToIdele 𝔫 (rep c))) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫))) :
    charProjTestFn 𝔫 ψ rep q.out = 0 := by
  have h0 (c : NarrowRayClassGroup 𝔫) :
      (if q.out ∈ (fun u ↦ scalarGL (primeToIdele 𝔫 (rep c)) * u) '' (K1 𝔫 : Set _) then (1 : ℂ) else 0) = 0 := by
    split_ifs with h
    · obtain ⟨u, hu, huq⟩ := h
      have hc : QuotientGroup.mk (scalarGL (primeToIdele 𝔫 (rep c))) = q := by
        rw [← QuotientGroup.out_eq' q, ← huq]; exact QuotientGroup.eq.mpr (by simpa using (K1 𝔫).inv_mem hu)
      exact absurd ⟨c, hc⟩ hq
    · rfl
  simp only [charProjTestFn]; simp_rw [h0]; simp

/-- The central-character projector `charProjTestFn 𝔫 ψ rep` is a `K₁(𝔫)`-bi-invariant test function. -/
theorem isGL2TestFn_charProjTestFn (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep : NarrowRayClassGroup 𝔫 → idealsPrimeTo (narrowRayModulus 𝔫)) :
    IsGL2TestFn (K1 𝔫) (charProjTestFn 𝔫 ψ rep) := by
  let _ := ‹NumberField.IsTotallyReal F›
  have hS_right (c) {u} (hu : u ∈ K1 𝔫) (g) :
      g * u ∈ (fun v ↦ scalarGL (primeToIdele 𝔫 (rep c)) * v) '' (K1 𝔫 : Set _) ↔
        g ∈ (fun v ↦ scalarGL (primeToIdele 𝔫 (rep c)) * v) '' (K1 𝔫 : Set _) :=
    ⟨fun ⟨v, hv, h⟩ ↦ ⟨v * u⁻¹, (K1 𝔫).mul_mem hv ((K1 𝔫).inv_mem hu), by dsimp only at h ⊢; rw [← mul_assoc, h, mul_inv_cancel_right]⟩,
     fun ⟨v, hv, h⟩ ↦ ⟨v * u, (K1 𝔫).mul_mem hv hu, by dsimp only at h ⊢; rw [← mul_assoc, h]⟩⟩
  have hS_left (c) {u} (hu : u ∈ K1 𝔫) (g) :
      u * g ∈ (fun v ↦ scalarGL (primeToIdele 𝔫 (rep c)) * v) '' (K1 𝔫 : Set _) ↔
        g ∈ (fun v ↦ scalarGL (primeToIdele 𝔫 (rep c)) * v) '' (K1 𝔫 : Set _) :=
    ⟨fun ⟨v, hv, h⟩ ↦ ⟨u⁻¹ * v, (K1 𝔫).mul_mem ((K1 𝔫).inv_mem hu) hv, by dsimp only at h ⊢; rw [← mul_assoc, scalarGL_mul_comm, mul_assoc, h, inv_mul_cancel_left]⟩,
     fun ⟨v, hv, h⟩ ↦ ⟨u * v, (K1 𝔫).mul_mem hu hv, by dsimp only at h ⊢; rw [← mul_assoc, scalarGL_mul_comm, mul_assoc, h]⟩⟩
  have : Finite (NarrowRayClassGroup 𝔫) := finite_narrowRayClassGroup 𝔫
  refine ⟨fun u hu g ↦ by simp only [charProjTestFn, hS_left _ hu],
    fun u hu g ↦ by simp only [charProjTestFn, hS_right _ hu],
    (Set.finite_range (fun c : NarrowRayClassGroup 𝔫 ↦
      (QuotientGroup.mk (scalarGL (primeToIdele 𝔫 (rep c))) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫))).subset
      fun q hq ↦ by_contra fun hn ↦ hq (charProjTestFn_eq_zero_of_not_mem_range 𝔫 ψ rep hn)⟩

/-- Convolution of two `K`-bi-invariant test functions is again a `K`-bi-invariant test function. -/
theorem isGL2TestFn_gl2Conv {K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    {φ₁ φ₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ₁ : IsGL2TestFn K φ₁) (hφ₂ : IsGL2TestFn K φ₂) :
    IsGL2TestFn K (gl2Conv K φ₁ φ₂) := by
  let _ := ‹NumberField.IsTotallyReal F›
  refine ⟨fun u hu g ↦ ?_, fun u hu g ↦ by simp only [gl2Conv]; exact tsum_congr fun q ↦ by rw [← mul_assoc, hφ₂.2.1 u hu], ?_⟩
  · simp only [gl2Conv]
    refine (Equiv.tsum_eq (MulAction.toPerm (⟨u, hu⟩ : K))
      (fun q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K ↦ φ₁ q.out * φ₂ (q.out⁻¹ * (u * g)))).symm.trans (tsum_congr fun q ↦ ?_)
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul K (u * q.out)
    have hmk : (QuotientGroup.mk (s := K) (u * q.out) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K) = (⟨u, hu⟩ : K) • q := by
      change (⟨u, hu⟩ : K) • (QuotientGroup.mk (s := K) q.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K) = _; rw [QuotientGroup.out_eq']
    have hout : ((MulAction.toPerm (⟨u, hu⟩ : K) q).out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) = u * q.out * k₀ := by simpa [MulAction.toPerm_apply, hmk] using hk₀
    rw [hout, hφ₁.2.1 k₀ k₀.2, hφ₁.1 u hu, show (u * q.out * k₀)⁻¹ * (u * g) = (k₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])⁻¹ * (q.out⁻¹ * g) by group, hφ₂.1 _ (K.inv_mem k₀.2)]
  · refine ((hφ₁.2.2.prod hφ₂.2.2).image (fun p : (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K) × (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K) ↦
        QuotientGroup.mk (s := K) (p.1.out * p.2.out))).subset fun q hq ↦ ?_
    by_contra hnone; apply hq
    have hzero (q₁ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K) : φ₁ q₁.out * φ₂ (q₁.out⁻¹ * q.out) = 0 := by
      by_cases h1 : φ₁ q₁.out = 0; · simp [h1]
      let q₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K := QuotientGroup.mk (q₁.out⁻¹ * q.out)
      obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul K (q₁.out⁻¹ * q.out)
      by_contra h2; apply hnone
      refine ⟨(q₁, q₂), ⟨h1, by change φ₂ q₂.out ≠ 0; rw [hk₀, hφ₂.2.1 k₀ k₀.2]; exact (mul_ne_zero_iff.mp h2).2⟩, ?_⟩
      change QuotientGroup.mk (s := K) (q₁.out * q₂.out) = q; rw [← QuotientGroup.out_eq' q]
      exact QuotientGroup.eq.mpr (by rw [hk₀, show (q₁.out * (q₁.out⁻¹ * q.out * k₀))⁻¹ * q.out = (k₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])⁻¹ by group]; exact K.inv_mem k₀.2)
    simp [gl2Conv, hzero]

private lemma diamond_eq_of_rayClassMk_eq {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫))
    {𝔞 𝔟 : idealsPrimeTo (narrowRayModulus 𝔫)}
    (h : rayClassMk (narrowRayModulus 𝔫) 𝔞 = rayClassMk (narrowRayModulus 𝔫) 𝔟) :
    diamond 𝔫 𝔞 f = diamond 𝔫 𝔟 f := by
  obtain ⟨α, hα_cong, hα_id⟩ := mem_ray_iff.mp
    (by rw [← rayClassMk_eq_one_iff, map_mul, map_inv, h, mul_inv_cancel] : 𝔞 * 𝔟⁻¹ ∈ ray (narrowRayModulus 𝔫))
  let uα := unitEmbedding (𝓞 F) F α; let x₁ := primeToIdele 𝔫 𝔞; let x₂ := primeToIdele 𝔫 𝔟
  let y := uα⁻¹ * (x₁ * x₂⁻¹)
  have hy_unit : y ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker]
    exact Units.ext (by rw [map_mul, map_inv, map_mul, map_inv, toFractionalIdeal_unitEmbedding, hα_id,
      toFractionalIdeal_primeToIdele, toFractionalIdeal_primeToIdele]; simp [Subgroup.coe_mul])
  have h𝔫 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have hy_mem : (⟨(y : 𝔸ᶠ[𝓞 F, F]), (mem_integralUnits_iff_val_mem_and_inv_mem.mp hy_unit).1⟩ - 1 :
      integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1 := by
    rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫]
    obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫)
    rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]; intro v; rw [FiniteAdeleRing.mul_apply]
    by_cases hv : v.asIdeal ∣ 𝔫.1
    · have hval (x : F) : Valued.v (algebraMap F (v.adicCompletion F) x) = v.valuation F x :=
        v.valuedAdicCompletion_eq_valuation' x
      have hx1 : (x₁ : 𝔸ᶠ[𝓞 F, F]) v = 1 := primeToIdele_apply_eq_one 𝔫 𝔞 hv
      have hx2 : (x₂ : 𝔸ᶠ[𝓞 F, F]) v = 1 := primeToIdele_apply_eq_one 𝔫 𝔟 hv
      have hy_eq : ((y : 𝔸ᶠ[𝓞 F, F]) v - 1) =
          algebraMap F (v.adicCompletion F) (-(α⁻¹ : F) * ((α : F) - 1)) := by
        have hval_uα : (uα : 𝔸ᶠ[𝓞 F, F]) v = algebraMap F (v.adicCompletion F) (α : F) :=
          FiniteAdeleRing.algebraMap_apply (𝓞 F) F (α : F) v
        simp only [y, Units.val_mul, FiniteAdeleRing.mul_apply, coe_units_inv_apply, hx1, hx2,
          inv_one, mul_one, hval_uα, map_mul, map_neg, map_inv₀, map_sub, map_one]
        field_simp [(map_ne_zero (algebraMap F (v.adicCompletion F))).mpr α.ne_zero]; ring
      have hα_v : Valued.v (algebraMap F (v.adicCompletion F) (-(α⁻¹ : F))) = 1 := by
        rw [map_neg, Valuation.map_neg, hval, map_inv₀, hα_cong.valuation_eq_one hv, inv_one]
      have hsub_v : Valued.v (algebraMap F (v.adicCompletion F) ((α : F) - 1)) ≤
          WithZero.exp (-FractionalIdeal.count F v (FractionalIdeal.mk0 F 𝔫)) := by
        have hle := hα_cong.valuation_sub_one_le hv; rw [Modulus.exponent_def, narrowRayModulus_finitePart] at hle
        rwa [hval, FractionalIdeal.coe_mk0, FractionalIdeal.count_coeIdeal F v (nonZeroDivisors.ne_zero 𝔫.2)]
      have ht_v : Valued.v (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) =
          WithZero.exp (FractionalIdeal.count F v (FractionalIdeal.mk0 F 𝔫)) := by
        have htv' : Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v) = WithZero.exp (-FractionalIdeal.count F v (FractionalIdeal.mk0 F 𝔫)) := by
          conv_lhs => rw [← WithZero.exp_log (valued_coe_units_apply_ne_zero t v)]
          rw [← neg_neg (WithZero.log (Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v))), ← adicOrd_def, ← count_coe_toFractionalIdeal t v, ht]
        rw [valued_coe_units_inv_apply, htv', WithZero.exp_neg, inv_inv]
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, Subalgebra.coe_sub, Subalgebra.coe_one,
        FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply, hy_eq, map_mul, RingHom.map_mul,
        map_mul (Valued.v : Valuation _ _), hα_v, one_mul, ht_v]
      exact (mul_le_mul_of_nonneg_left hsub_v zero_le).trans_eq (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])
    · have hord : adicOrd t v = 0 := by
        rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]
        exact (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero 𝔫.2)).mpr hv
      exact mul_mem ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr
        (by rw [valued_coe_units_inv_apply, adicOrd_eq_zero_iff.mp hord, inv_one])) (mem_integralAdeles.mp (Subtype.prop _) v)
  have hα_pos : NumberField.IsTotallyPositive (α : F) :=
    isTotallyPositive_iff.mpr fun w hw ↦ hα_cong.pos (w := ⟨w, hw⟩) (mem_narrowModulus_infinitePart ⟨w, hw⟩)
  have hγ_mem : Matrix.GeneralLinearGroup.scalar (Fin 2) α ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff]; simp only [Matrix.GeneralLinearGroup.det_scalar]; exact NumberField.isTotallyPositive_sq α.ne_zero
  have hnorm_pos : 0 < Algebra.norm ℚ (α : F) := NumberField.norm_pos_of_isTotallyPositive α.ne_zero hα_pos
  have hdiag : diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α) = scalarGL uα := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagEmb, scalarGL, uα, unitEmbedding]
  have huα_f (z g) : f z (g * scalarGL uα) = f z g := by
    have haut := congr_fun (mem_automorphicSubmodule_iff.mp hf.1.1.1 _ hγ_mem g) z
    have hsmul : Matrix.GeneralLinearGroup.scalar (Fin 2) α • z = z := by
      ext w
      have hto : toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) α) =
          Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (realEmb w).toMonoidHom α) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, Matrix.scalar_apply]
      rw [HilbertModularForms.smul_apply, UpperHalfPlane.coe_smul_of_det_pos (by rw [hto]; simp [sq_pos_iff]), hto]
      simp [UpperHalfPlane.num, UpperHalfPlane.denom]
    simp only [slash, automorphyFactor_scalar, hnorm_pos, ↓reduceIte, one_mul, hsmul, hdiag, scalarGL_mul_comm] at haut
    exact haut
  ext z g; change f z (g * scalarGL x₁) = f z (g * scalarGL x₂)
  have hx1_eq : scalarGL x₁ = scalarGL x₂ * scalarGL y * scalarGL uα := by
    rw [← map_mul, ← map_mul]; congr 1; simp [y, mul_assoc, mul_left_comm]
  rw [hx1_eq, ← mul_assoc, ← mul_assoc, huα_f,
    mem_invariantSubmodule_iff.mp hf.1.1.2 _ (scalarGL_mem_K1_of_sub_one_mem 𝔫 hy_unit hy_mem)]

private lemma diamond_mul {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) (𝔞 𝔟 : idealsPrimeTo (narrowRayModulus 𝔫)) :
    diamond 𝔫 (𝔞 * 𝔟) f = diamond 𝔫 𝔞 (diamond 𝔫 𝔟 f) := by
  let x := primeToIdele 𝔫 𝔞 * primeToIdele 𝔫 𝔟
  rw [← diamond_eq_rightTranslate_scalarGL (𝔞 * 𝔟) (x := x)
    (by simp [x, map_mul, toFractionalIdeal_primeToIdele])
    (fun v hv ↦ by simp [x, primeToIdele_apply_eq_one 𝔫 _ hv]) hf]
  ext z g; simp [diamond, rightTranslate, x, map_mul, mul_assoc]

omit [IsTotallyReal F] in
private lemma scalarGL_primeToIdele_coset_inj (𝔫 : (Ideal (𝓞 F))⁰)
    (rep : NarrowRayClassGroup 𝔫 → idealsPrimeTo (narrowRayModulus 𝔫))
    (hrep : ∀ c, rayClassMk (narrowRayModulus 𝔫) (rep c) = c)
    {c₁ c₂ : NarrowRayClassGroup 𝔫}
    (h : (QuotientGroup.mk (scalarGL (primeToIdele 𝔫 (rep c₁))) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫) =
      QuotientGroup.mk (scalarGL (primeToIdele 𝔫 (rep c₂)))) :
    c₁ = c₂ := by
  let y := (primeToIdele 𝔫 (rep c₁))⁻¹ * primeToIdele 𝔫 (rep c₂)
  have hmem : scalarGL y ∈ K1 𝔫 := by simpa [y, map_mul, map_inv] using QuotientGroup.eq.mp h
  have hmem_inv : scalarGL y⁻¹ ∈ K1 𝔫 := (map_inv (scalarGL (F := F)) y) ▸ (K1 𝔫).inv_mem hmem
  rw [K1, mem_level1_iff] at hmem hmem_inv
  have hy_unit : y ∈ integralUnits (𝓞 F) F := mem_integralUnits_iff_val_mem_and_inv_mem.mpr
    ⟨by convert hmem.1 0 0; simp only [scalarGL, Matrix.GeneralLinearGroup.coe_scalar]; rfl,
     by convert hmem_inv.1 0 0; simp only [scalarGL, Matrix.GeneralLinearGroup.coe_scalar]; rfl⟩
  rw [← ker_toFractionalIdeal (R := 𝓞 F) (K := F), MonoidHom.mem_ker, map_mul, map_inv,
    toFractionalIdeal_primeToIdele, toFractionalIdeal_primeToIdele] at hy_unit
  rw [← hrep c₁, ← hrep c₂]
  exact congrArg (rayClassMk (narrowRayModulus 𝔫)) (Subtype.ext (eq_of_inv_mul_eq_one hy_unit))

private lemma gl2ConvOp_charProjTestFn_eq {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep : NarrowRayClassGroup 𝔫 → idealsPrimeTo (narrowRayModulus 𝔫))
    (hrep : ∀ c, rayClassMk (narrowRayModulus 𝔫) (rep c) = c)
    {f : AdelicFn F} (hf : f ∈ invariantSubmodule (K1 𝔫)) :
    gl2ConvOp (K1 𝔫) (charProjTestFn 𝔫 ψ rep) f =
      ((Nat.card (NarrowRayClassGroup 𝔫) : ℂ)⁻¹) •
        ∑' c : NarrowRayClassGroup 𝔫, ((ψ c)⁻¹ : ℂ) • diamond 𝔫 (rep c) f := by
  have : Finite (NarrowRayClassGroup 𝔫) := finite_narrowRayClassGroup 𝔫
  let _ : Fintype (NarrowRayClassGroup 𝔫) := Fintype.ofFinite _
  let q_of (c : NarrowRayClassGroup 𝔫) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫 :=
    QuotientGroup.mk (scalarGL (primeToIdele 𝔫 (rep c)))
  have hinj : Function.Injective q_of := fun _ _ h ↦ scalarGL_primeToIdele_coset_inj 𝔫 rep hrep h
  have hin (c c' : NarrowRayClassGroup 𝔫) :
      (q_of c).out ∈ (fun u ↦ scalarGL (primeToIdele 𝔫 (rep c')) * u) '' (K1 𝔫 : Set _) ↔ c' = c :=
    ⟨fun ⟨u, hu, huq⟩ ↦ hinj (by
      change QuotientGroup.mk (scalarGL (primeToIdele 𝔫 (rep c'))) = q_of c
      rw [← QuotientGroup.out_eq' (q_of c), ← huq]; exact QuotientGroup.eq.mpr (by simpa using (K1 𝔫).inv_mem hu)),
     fun h ↦ by subst h; obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) _; exact ⟨k₀, k₀.2, hk₀.symm⟩⟩
  have hchar_eval (c : NarrowRayClassGroup 𝔫) :
      charProjTestFn 𝔫 ψ rep (q_of c).out = ((Nat.card (NarrowRayClassGroup 𝔫) : ℂ)⁻¹) * ((ψ c)⁻¹ : ℂ) := by
    simp only [charProjTestFn, hin]; rw [tsum_eq_single c (fun c' hc' ↦ by simp [hc'])]; simp
  ext z g; conv_rhs => rw [tsum_fintype]
  simp only [gl2ConvOp, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [tsum_eq_sum (s := Finset.univ.image q_of) fun q hq ↦ by
        rw [Finset.mem_image] at hq
        simp [charProjTestFn_eq_zero_of_not_mem_range 𝔫 ψ rep fun ⟨c, hc⟩ ↦ hq ⟨c, Finset.mem_univ c, hc⟩],
      Finset.sum_image (fun x _ y _ h ↦ hinj h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) (scalarGL (primeToIdele 𝔫 (rep c)))
  have hf_eq : f z (g * (q_of c).out) = (diamond 𝔫 (rep c) f) z g := by
    change f z (g * (q_of c).out) = f z (g * scalarGL (primeToIdele 𝔫 (rep c)))
    rw [hk₀, ← mul_assoc, mem_invariantSubmodule_iff.mp hf k₀ k₀.2]
  rw [hchar_eval, hf_eq, mul_assoc]

private lemma gl2ConvOp_gl2Conv {K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    {φ₁ φ₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ₁ : IsGL2TestFn K φ₁) (hφ₂ : IsGL2TestFn K φ₂)
    {f : AdelicFn F} (hf : f ∈ invariantSubmodule K) :
    gl2ConvOp K (gl2Conv K φ₁ φ₂) f = gl2ConvOp K φ₁ (gl2ConvOp K φ₂ f) := by
  let S₁ := hφ₁.2.2.toFinset; let S₂ := hφ₂.2.2.toFinset
  let U := S₁.biUnion fun p ↦ S₂.image fun r ↦ QuotientGroup.mk (s := K) (p.out * r.out)
  have hinj (p : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K) :
      Function.Injective (fun r : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K ↦ QuotientGroup.mk (s := K) (p.out * r.out)) :=
    fun r₁ r₂ h ↦ by
      have hm : r₁.out⁻¹ * r₂.out ∈ K := by simpa [mul_assoc] using QuotientGroup.eq.mp h
      simpa [QuotientGroup.out_eq'] using (QuotientGroup.eq.mpr hm :
        (QuotientGroup.mk r₁.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K) = QuotientGroup.mk r₂.out)
  have hφ1_zero {p : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K} (hp : p ∉ S₁) : φ₁ p.out = 0 :=
    not_not.mp fun h0 ↦ hp ((Set.Finite.mem_toFinset _).mpr h0)
  have hφ2_r0 {r : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K} (hr : r ∉ S₂) : φ₂ r.out = 0 :=
    not_not.mp fun h0 ↦ hr ((Set.Finite.mem_toFinset _).mpr h0)
  have hφ2_zero {p q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K}
      (hq : QuotientGroup.mk (s := K) (p.out⁻¹ * q.out) ∉ S₂) : φ₂ (p.out⁻¹ * q.out) = 0 := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (p.out⁻¹ * q.out)
    have h0 := hφ2_r0 hq; rwa [hk, hφ₂.2.1 k k.2] at h0
  have hq_mem {p q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K} (hm : QuotientGroup.mk (s := K) (p.out⁻¹ * q.out) ∈ S₂) :
      q ∈ S₂.image (fun r : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K ↦ QuotientGroup.mk (s := K) (p.out * r.out)) := by
    refine Finset.mem_image.mpr ⟨QuotientGroup.mk (p.out⁻¹ * q.out), hm, ?_⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (p.out⁻¹ * q.out)
    have hmk : QuotientGroup.mk (s := K) (p.out * (p.out⁻¹ * q.out * k)) = QuotientGroup.mk q.out :=
      QuotientGroup.eq.mpr (by rw [show (p.out * (p.out⁻¹ * q.out * k))⁻¹ * q.out =
        (k : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])⁻¹ by group]; exact K.inv_mem k.2)
    simpa [hk, QuotientGroup.out_eq'] using hmk
  have hconv_sum (q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K) :
      gl2Conv K φ₁ φ₂ q.out = ∑ p ∈ S₁, φ₁ p.out * φ₂ (p.out⁻¹ * q.out) :=
    by rw [gl2Conv, tsum_eq_sum (s := S₁) fun p hp ↦ by simp [hφ1_zero hp]]
  ext z g
  rw [gl2ConvOp, tsum_eq_sum (s := U) (fun q hq ↦ by
        have hg : gl2Conv K φ₁ φ₂ q.out = 0 := by
          rw [hconv_sum]; exact Finset.sum_eq_zero fun p hp ↦ by simp [hφ2_zero fun hm ↦ hq (Finset.mem_biUnion.mpr ⟨p, hp, hq_mem hm⟩)]
        simp [hg]),
      gl2ConvOp, tsum_eq_sum (s := S₁) (fun p hp ↦ by simp [hφ1_zero hp])]
  simp_rw [hconv_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem _ hp)
        (fun q _ hq ↦ by simp [hφ2_zero fun hm ↦ hq (hq_mem hm)]),
      Finset.sum_image (fun x _ y _ h ↦ hinj p h),
      gl2ConvOp, tsum_eq_sum (s := S₂) (fun r hr ↦ by rw [hφ2_r0 hr, zero_mul]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (p.out * r.out)
  rw [hk, show p.out⁻¹ * (p.out * r.out * k) = r.out * k by group, hφ₂.2.1 k k.2,
    show g * (p.out * r.out * k) = (g * p.out * r.out) * k by group, mem_invariantSubmodule_iff.mp hf k k.2, mul_assoc]

/-- Trace of `φ` on `CuspFormsChar (k : ℤ) 𝔫 ψ` equals trace of `e_ψ ⋆ φ` on `CuspForms k (K1 𝔫)`. -/
theorem trace_cuspFormsChar_eq_trace_cuspForms_charProj {k : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep : NarrowRayClassGroup 𝔫 → idealsPrimeTo (narrowRayModulus 𝔫))
    (hrep : ∀ c, rayClassMk (narrowRayModulus 𝔫) (rep c) = c)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (hconv : IsGL2TestFn (K1 𝔫) (gl2Conv (K1 𝔫) (charProjTestFn 𝔫 ψ rep) φ)) :
    LinearMap.trace ℂ (CuspFormsChar (k : ℤ) 𝔫 ψ)
      ((gl2ConvLin (K1 𝔫) hφ).restrict (fun _ hf ↦ gl2ConvOp_mem_cuspFormsChar hφ hf)) =
    LinearMap.trace ℂ (CuspForms (k : ℤ) (K1 𝔫))
      ((gl2ConvLin (K1 𝔫) hconv).restrict (fun _ hf ↦ gl2ConvOp_mem_cuspForms hconv hf)) := by
  have hfin : Finite (NarrowRayClassGroup 𝔫) := finite_narrowRayClassGroup 𝔫
  let _ : Fintype (NarrowRayClassGroup 𝔫) := Fintype.ofFinite _
  have heψ := isGL2TestFn_charProjTestFn 𝔫 ψ rep
  have hP_mem {f : AdelicFn F} (hf : f ∈ CuspForms (k : ℤ) (K1 𝔫)) :
      gl2ConvOp (K1 𝔫) (charProjTestFn 𝔫 ψ rep) f ∈ CuspFormsChar (k : ℤ) 𝔫 ψ := by
    have hcusp := gl2ConvOp_mem_cuspForms heψ hf
    refine ⟨⟨hcusp.1, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩, hcusp.2⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero,
      gl2ConvOp_charProjTestFn_eq ψ rep hrep hf.1.1.1.2, tsum_fintype,
      map_smul, map_sum, smul_comm ((ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ))]
    congr 1; rw [Finset.smul_sum]
    let c₀ := rayClassMk (narrowRayModulus 𝔫) 𝔞
    have hterm (c : NarrowRayClassGroup 𝔫) :
        diamond 𝔫 𝔞 (((ψ c)⁻¹ : ℂ) • diamond 𝔫 (rep c) f) = ((ψ c)⁻¹ : ℂ) • diamond 𝔫 (rep (c₀ * c)) f := by
      rw [map_smul, ← diamond_mul hf.1]
      exact congrArg (((ψ c)⁻¹ : ℂ) • ·) (diamond_eq_of_rayClassMk_eq hf.1 (by rw [map_mul, hrep, hrep]))
    simp_rw [hterm]
    refine Fintype.sum_equiv (Equiv.mulLeft c₀) _ _ fun c ↦ ?_
    dsimp only [Equiv.coe_mulLeft, c₀]
    rw [smul_smul, map_mul, Units.val_mul, mul_inv, mul_inv_cancel_left₀ (Units.ne_zero _)]
  have hP_id {f : AdelicFn F} (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) :
      gl2ConvOp (K1 𝔫) (charProjTestFn 𝔫 ψ rep) f = f := by
    rw [gl2ConvOp_charProjTestFn_eq ψ rep hrep hf.1.1.1.1.2, tsum_fintype]
    have hterm (c : NarrowRayClassGroup 𝔫) : ((ψ c)⁻¹ : ℂ) • diamond 𝔫 (rep c) f = f := by
      have hfa := (Submodule.mem_iInf _).1 hf.1.2 (rep c)
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero, hrep c] at hfa
      rw [hfa, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]
    rw [Finset.sum_congr rfl (fun c _ ↦ hterm c), Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← Nat.card_eq_fintype_card,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, hfin⟩)), one_smul]
  let i := Submodule.inclusion (CuspFormsChar_le_CuspForms (k : ℤ) 𝔫 ψ)
  let P : CuspForms (k : ℤ) (K1 𝔫) →ₗ[ℂ] CuspFormsChar (k : ℤ) 𝔫 ψ :=
    { toFun := fun f ↦ ⟨gl2ConvOp (K1 𝔫) (charProjTestFn 𝔫 ψ rep) f.1, hP_mem f.2⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext ((gl2ConvLin (K1 𝔫) heψ).map_add f₁.1 f₂.1)
      map_smul' := fun c f ↦ Subtype.ext ((gl2ConvLin (K1 𝔫) heψ).map_smul c f.1) }
  let T : CuspForms (k : ℤ) (K1 𝔫) →ₗ[ℂ] CuspForms (k : ℤ) (K1 𝔫) :=
    (gl2ConvLin (K1 𝔫) hφ).restrict (fun _ hf ↦ gl2ConvOp_mem_cuspForms hφ hf)
  have hconv_eq : (gl2ConvLin (K1 𝔫) hconv).restrict (fun _ hf ↦ gl2ConvOp_mem_cuspForms hconv hf) = i.comp (P.comp T) := by
    ext f z g; exact congrFun (congrFun (gl2ConvOp_gl2Conv heψ hφ f.2.1.1.1.2) z) g
  have hchar_eq : (gl2ConvLin (K1 𝔫) hφ).restrict (fun _ hf ↦ gl2ConvOp_mem_cuspFormsChar hφ hf) = (P.comp T).comp i := by
    ext f z g; exact congrFun (congrFun (hP_id (gl2ConvOp_mem_cuspFormsChar hφ f.2)).symm z) g
  rw [hconv_eq, hchar_eq, LinearMap.trace_comp_comm']

end Lib.HilbertGalois
