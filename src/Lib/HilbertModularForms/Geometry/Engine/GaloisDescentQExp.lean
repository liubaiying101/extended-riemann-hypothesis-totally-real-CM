module

public import Lib.HilbertModularForms.Eisenstein.GroupRingW
import Mathlib.Tactic.TypeStar

/-!
# Trace-Dual Galois Descent for Integral `q`-Expansion Lattices (`IntegralLatticeFull` / `(a1)`)

Uses nondegeneracy of `Algebra.traceForm ℚ K` and `Algebra.trace_eq_sum_automorphisms` on a finite
Galois number field `K / ℚ` (e.g. `ℚ(ζ_m)` arising from the minimal compactification `Y_ζ` over
`ℤ[1/N, ζ_m]`) to descend `Gal(K/ℚ)`-stable bounded-denominator `K`-rational spans of Hilbert
modular forms and cusp forms to `ℤ`-integral spans, discharging `IntegralLatticeFull` and
`cuspFormsOver`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section TraceDual

theorem exists_rat_traceDual_intBasis (K : Type*) [Field K] [NumberField K] :
    ∃ (n : ℕ) (b : Fin n → 𝓞 K) (bStar : Fin n → K),
      ∀ x : K, x = ∑ i : Fin n, Algebra.trace ℚ K ((b i : K) * x) • bStar i := by
  classical
  let _ : Fintype (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) := Fintype.ofFinite _
  let e := Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ (𝓞 K))
  let n := Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K))
  let B₀ : Module.Basis (Fin n) ℤ (𝓞 K) := (RingOfIntegers.basis K).reindex e
  let B : Module.Basis (Fin n) ℚ K := (NumberField.integralBasis K).reindex e
  refine ⟨n, B₀, B.traceDual, fun x ↦ ?_⟩
  conv_lhs => rw [← B.traceDual.sum_repr x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [B.traceDual_repr_apply, Algebra.traceForm_apply, mul_comm x (B i)]
  congr 1
  simp [B, B₀, NumberField.integralBasis_apply]

theorem exists_int_eq_trace_ringOfIntegers {K : Type*} [Field K] [NumberField K] (x : 𝓞 K) :
    ∃ m : ℤ, (m : ℚ) = Algebra.trace ℚ K (x : K) :=
  IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) x.isIntegral_coe)

end TraceDual

section QExpGaloisDescent

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem mem_intSpan_of_galoisStable_bddDenom {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (ι : K →+* ℂ) (V : Submodule ℂ (QExpansion F ℂ)) (q : QExpansion F K)
    (hgal : ∀ σ : K ≃ₐ[ℚ] K, QExpansion.map (ι.comp σ.toRingHom) q ∈ V)
    (d : ℤ) (hd : d ≠ 0)
    (hcoeff : ∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : 𝓞 K, (a : K) = (d : K) * q.1 𝔪)
    (hconst : ∀ cl : NarrowClassGroup F, ∃ a : 𝓞 K, (a : K) = (d : K) * q.2 cl) :
    QExpansion.map ι q ∈ Submodule.span ℂ ((QExpansion.map (Int.castRingHom ℂ)) ''
      (AddSubgroup.comap (QExpansion.map (Int.castRingHom ℂ)) V.toAddSubgroup :
        Set (QExpansion F ℤ))) := by
  classical
  let _ := ‹NumberField.IsTotallyReal F›
  obtain ⟨n, b, bStar, hrecon⟩ := exists_rat_traceDual_intBasis K
  let q_i : Fin n → QExpansion F ℚ := fun i ↦
    (fun 𝔪 ↦ Algebra.trace ℚ K ((b i : K) * q.1 𝔪),
     fun cl ↦ Algebra.trace ℚ K ((b i : K) * q.2 cl))
  have hι_rat : ι.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := RingHom.ext_rat _ _
  have hq_i_V : ∀ i : Fin n, QExpansion.map (algebraMap ℚ ℂ) (q_i i) ∈ V := by
    intro i
    have hsum : QExpansion.map (algebraMap ℚ ℂ) (q_i i) =
        ∑ σ : K ≃ₐ[ℚ] K, ι (σ (b i : K)) • QExpansion.map (ι.comp σ.toRingHom) q := by
      have htr (x : K) : algebraMap ℚ ℂ (Algebra.trace ℚ K x) =
          ∑ σ : K ≃ₐ[ℚ] K, ι (σ x) := by
        rw [← hι_rat, RingHom.comp_apply, trace_eq_sum_automorphisms, map_sum]
      ext 𝔪
      · change algebraMap ℚ ℂ (Algebra.trace ℚ K ((b i : K) * q.1 𝔪)) = _
        rw [htr]
        simp only [Prod.fst_sum, Prod.smul_fst, QExpansion.map, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.comp_apply,
          map_mul]
        rfl
      · change algebraMap ℚ ℂ (Algebra.trace ℚ K ((b i : K) * q.2 𝔪)) = _
        rw [htr]
        simp only [Prod.snd_sum, Prod.smul_snd, QExpansion.map, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.comp_apply,
          map_mul]
        rfl
    rw [hsum]
    exact V.sum_mem fun σ _ ↦ V.smul_mem _ (hgal σ)
  let L_int : Submodule ℂ (QExpansion F ℂ) :=
    Submodule.span ℂ ((QExpansion.map (Int.castRingHom ℂ)) ''
      (AddSubgroup.comap (QExpansion.map (Int.castRingHom ℂ)) V.toAddSubgroup :
        Set (QExpansion F ℤ)))
  have hq_i_L : ∀ i : Fin n, QExpansion.map (algebraMap ℚ ℂ) (q_i i) ∈ L_int := by
    intro i
    have htr_int (x : K) (hx : ∃ a : 𝓞 K, (a : K) = (d : K) * x) :
        ∃ m : ℤ, (m : ℚ) = (d : ℚ) * Algebra.trace ℚ K ((b i : K) * x) := by
      obtain ⟨a, ha⟩ := hx
      obtain ⟨m, hm⟩ := exists_int_eq_trace_ringOfIntegers (b i * a)
      refine ⟨m, hm.trans ?_⟩
      have hcoe : ((b i * a : 𝓞 K) : K) = (d : ℚ) • ((b i : K) * x) := by
        push_cast [ha]
        rw [Algebra.smul_def, eq_ratCast]
        push_cast
        ring
      rw [hcoe, map_smul, smul_eq_mul]
    choose f1 hf1 using fun 𝔪 ↦ htr_int (q.1 𝔪) (hcoeff 𝔪)
    choose f2 hf2 using fun cl ↦ htr_int (q.2 cl) (hconst cl)
    let z_i : QExpansion F ℤ := (f1, f2)
    have hz_q : QExpansion.map (Int.castRingHom ℚ) z_i = d • q_i i := by
      ext 𝔪
      · exact hf1 𝔪
      · exact hf2 𝔪
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    have hz_C : QExpansion.map (Int.castRingHom ℂ) z_i =
        (d : ℂ) • QExpansion.map (algebraMap ℚ ℂ) (q_i i) := by
      calc QExpansion.map (Int.castRingHom ℂ) z_i
          = QExpansion.map (algebraMap ℚ ℂ) (QExpansion.map (Int.castRingHom ℚ) z_i) := by
            rw [← QExpansion.map_comp, hcomp]
        _ = QExpansion.map (algebraMap ℚ ℂ) (d • q_i i) := by rw [hz_q]
        _ = d • QExpansion.map (algebraMap ℚ ℂ) (q_i i) := map_zsmul _ d (q_i i)
        _ = (d : ℂ) • QExpansion.map (algebraMap ℚ ℂ) (q_i i) := (Int.cast_smul_eq_zsmul ℂ d _).symm
    have hz_mem : z_i ∈ AddSubgroup.comap (QExpansion.map (Int.castRingHom ℂ)) V.toAddSubgroup := by
      change QExpansion.map (Int.castRingHom ℂ) z_i ∈ V
      rw [hz_C]
      exact V.smul_mem (d : ℂ) (hq_i_V i)
    have hdC : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
    have hspan_mem : (d : ℂ) • QExpansion.map (algebraMap ℚ ℂ) (q_i i) ∈ L_int := by
      rw [← hz_C]
      exact Submodule.subset_span ⟨z_i, hz_mem, rfl⟩
    simpa [smul_smul, hdC] using L_int.smul_mem (d : ℂ)⁻¹ hspan_mem
  have hq_recon : QExpansion.map ι q =
      ∑ i : Fin n, ι (bStar i) • QExpansion.map (algebraMap ℚ ℂ) (q_i i) := by
    have hcoord (x : K) : ι x =
        ∑ i : Fin n, ι (bStar i) * algebraMap ℚ ℂ (Algebra.trace ℚ K ((b i : K) * x)) := by
      have hx := congrArg ι (hrecon x)
      rw [map_sum] at hx
      refine hx.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [Algebra.smul_def, map_mul, ← hι_rat, RingHom.comp_apply, mul_comm]
    ext 𝔪
    · change ι (q.1 𝔪) = (∑ i : Fin n, ι (bStar i) • QExpansion.map (algebraMap ℚ ℂ) (q_i i)).1 𝔪
      rw [Prod.fst_sum, Finset.sum_apply]
      exact hcoord (q.1 𝔪)
    · change ι (q.2 𝔪) = (∑ i : Fin n, ι (bStar i) • QExpansion.map (algebraMap ℚ ℂ) (q_i i)).2 𝔪
      rw [Prod.snd_sum, Finset.sum_apply]
      exact hcoord (q.2 𝔪)
  rw [hq_recon]
  exact L_int.sum_mem fun i _ ↦ L_int.smul_mem _ (hq_i_L i)

theorem integralLatticeFull_of_galoisStable_integralSpan (P : PolarizationData F) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] (ι : K →+* ℂ)
    (S : Set (QExpansion F K))
    (hspan : qExpImage P k (ModularForms k (K1 𝔫)) ≤
      Submodule.span ℂ (QExpansion.map ι '' S))
    (hgal : ∀ q ∈ S, ∀ σ : K ≃ₐ[ℚ] K,
      QExpansion.map (ι.comp σ.toRingHom) q ∈ qExpImage P k (ModularForms k (K1 𝔫)))
    (hbdd : ∀ q ∈ S, ∃ d : ℤ, d ≠ 0 ∧
      (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : 𝓞 K, (a : K) = (d : K) * q.1 𝔪) ∧
      (∀ cl : NarrowClassGroup F, ∃ a : 𝓞 K, (a : K) = (d : K) * q.2 cl)) :
    IntegralLatticeFull P k 𝔫 := by
  refine hspan.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨d, hd, hcoeff, hconst⟩ := hbdd q hq
  exact mem_intSpan_of_galoisStable_bddDenom ι (qExpImage P k (ModularForms k (K1 𝔫))) q
    (hgal q hq) d hd hcoeff hconst

theorem cuspFormsOver_ge_of_galoisStable_integralSpan (P : PolarizationData F) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] (ι : K →+* ℂ)
    (S : Set (QExpansion F K))
    (hspan : qExpImage P k (CuspForms k (K1 𝔫)) ≤
      Submodule.span ℂ (QExpansion.map ι '' S))
    (hgal : ∀ q ∈ S, ∀ σ : K ≃ₐ[ℚ] K,
      QExpansion.map (ι.comp σ.toRingHom) q ∈ qExpImage P k (CuspForms k (K1 𝔫)))
    (hbdd : ∀ q ∈ S, ∃ d : ℤ, d ≠ 0 ∧
      (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : 𝓞 K, (a : K) = (d : K) * q.1 𝔪) ∧
      (∀ cl : NarrowClassGroup F, ∃ a : 𝓞 K, (a : K) = (d : K) * q.2 cl)) :
    qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ := by
  refine hspan.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨d, hd, hcoeff, hconst⟩ := hbdd q hq
  exact mem_intSpan_of_galoisStable_bddDenom ι (qExpImage P k (CuspForms k (K1 𝔫))) q
    (hgal q hq) d hd hcoeff hconst

end QExpGaloisDescent

end Lib.HilbertModularForms.Geometry.Engine
