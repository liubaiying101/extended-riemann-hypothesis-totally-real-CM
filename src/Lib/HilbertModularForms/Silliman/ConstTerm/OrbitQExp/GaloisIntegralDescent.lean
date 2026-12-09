module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpFrac
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpGen
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitQExpDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpHelpers
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Integral Galois Descent of Formal `q`-Series (`GaloisIntegralDescent`)

Proves `exists_pos_nat_mul_isIntegral_int` and `galois_integral_descent_to_oGlob`: any
`Gal(CyclotomicField D ℚ / M.KGlob)`-invariant fraction `N / D_s` in
`Frac(FormalQSeries F M_lat (CyclotomicField D ℚ))` whose numerator and denominator have
coefficients integral over `M.OGlob` descends directly to
`Frac(FormalQSeries F M_lat M.OGlob)` (ZERO `p`-denominators).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField TauCeti TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section IntegralGaloisDescent

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Ring-level functoriality of `FractionRing (FormalQSeries F M ·)` for any injective
homomorphism of integral domains. -/
def mapFracFormalQSeriesRing (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    {f : A →+* B} (hf : Function.Injective f) :
    letI : IsDomain (FormalQSeries F M A) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M B) := isDomain_formalQSeries
    FractionRing (FormalQSeries F M A) →+* FractionRing (FormalQSeries F M B) :=
  letI : IsDomain (FormalQSeries F M A) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F M B) := isDomain_formalQSeries
  IsFractionRing.lift
    (g := (algebraMap (FormalQSeries F M B) _).comp (TateCuspData.mapFormalQSeries f))
    ((IsFractionRing.injective (FormalQSeries F M B) _).comp fun _ _ hab ↦
      FormalQSeries.ext (funext fun ν ↦ hf (congrArg (fun q : FormalQSeries F M B ↦ q.coeff ν) hab)))

lemma mapFracFormalQSeriesRing_algebraMap (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    {f : A →+* B} (hf : Function.Injective f) (s : FormalQSeries F M A) :
    letI : IsDomain (FormalQSeries F M A) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M B) := isDomain_formalQSeries
    mapFracFormalQSeriesRing M hf (algebraMap (FormalQSeries F M A) _ s) =
      algebraMap (FormalQSeries F M B) _ (TateCuspData.mapFormalQSeries f s) := by
  let : IsDomain (FormalQSeries F M A) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M B) := isDomain_formalQSeries
  dsimp only [mapFracFormalQSeriesRing]
  exact IsFractionRing.lift_algebraMap _ s

lemma mapFracFormalQSeriesRing_comp (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {A B C : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [CommRing C] [IsDomain C]
    {f : A →+* B} (hf : Function.Injective f) {g : B →+* C} (hg : Function.Injective g) :
    letI : IsDomain (FormalQSeries F M A) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M B) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M C) := isDomain_formalQSeries
    (mapFracFormalQSeriesRing M hg).comp (mapFracFormalQSeriesRing M hf) =
      mapFracFormalQSeriesRing (f := g.comp f) M (hg.comp hf) := by
  let _ : IsDomain (FormalQSeries F M A) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M B) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M C) := isDomain_formalQSeries
  refine IsFractionRing.ringHom_ext (A := FormalQSeries F M A) fun s ↦ ?_
  change mapFracFormalQSeriesRing M hg (mapFracFormalQSeriesRing M hf (algebraMap _ _ s)) =
    mapFracFormalQSeriesRing (f := g.comp f) M (hg.comp hf) (algebraMap _ _ s)
  rw [mapFracFormalQSeriesRing_algebraMap, mapFracFormalQSeriesRing_algebraMap,
    mapFracFormalQSeriesRing_algebraMap]; rfl

lemma mapFracFormalQSeriesRing_comm_smulUnitFrac (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    {f : A →+* B} (hf : Function.Injective f)
    (u : (𝓞 F)ˣ) (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) :
    letI : IsDomain (FormalQSeries F M A) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M B) := isDomain_formalQSeries
    (mapFracFormalQSeriesRing M hf).comp (smulUnitFrac M u hu) =
      (smulUnitFrac M u hu).comp (mapFracFormalQSeriesRing M hf) := by
  let _ : IsDomain (FormalQSeries F M A) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M B) := isDomain_formalQSeries
  refine IsFractionRing.ringHom_ext (A := FormalQSeries F M A) fun s ↦ ?_
  change mapFracFormalQSeriesRing M hf (smulUnitFrac M u hu (algebraMap _ _ s)) =
    smulUnitFrac M u hu (mapFracFormalQSeriesRing M hf (algebraMap _ _ s))
  rw [smulUnitFrac_algebraMap, mapFracFormalQSeriesRing_algebraMap,
    mapFracFormalQSeriesRing_algebraMap, smulUnitFrac_algebraMap, mapFormalQSeries_smulUnit]

/-- Any element of `CyclotomicField N ℚ` admits a positive natural multiple integral over `ℤ`. -/
theorem exists_pos_nat_mul_isIntegral_int {N : ℕ} [NeZero N] (b : CyclotomicField N ℚ) :
    ∃ m : ℕ, 0 < m ∧ IsIntegral ℤ ((m : CyclotomicField N ℚ) * b) := by
  have : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    CyclotomicField.isCyclotomicExtension N ℚ
  have : FiniteDimensional ℚ (CyclotomicField N ℚ) :=
    IsCyclotomicExtension.finiteDimensional {N} ℚ (CyclotomicField N ℚ)
  have hintQ : IsIntegral ℚ b := Algebra.IsIntegral.isIntegral (R := ℚ) b
  obtain ⟨q, hq_monic, hq_eval⟩ := hintQ
  let d : ℕ := ∏ i ∈ q.support, (q.coeff i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ ↦ (q.coeff i).pos
  refine ⟨d, hd_pos, ?_⟩
  let q_int : Polynomial ℤ :=
    Polynomial.X ^ q.natDegree +
      ∑ i ∈ Finset.range q.natDegree,
        Polynomial.C ((q.coeff i * (d : ℚ) ^ (q.natDegree - i)).num) * Polynomial.X ^ i
  have hden1 (i : ℕ) (hi : i < q.natDegree) :
      ((q.coeff i * (d : ℚ) ^ (q.natDegree - i)).num : ℚ) =
        q.coeff i * (d : ℚ) ^ (q.natDegree - i) := by
    by_cases h0 : q.coeff i = 0
    · simp [h0]
    · have hi_supp : i ∈ q.support := Polynomial.mem_support_iff.mpr h0
      have hdvd : (q.coeff i).den ∣ d := Finset.dvd_prod_of_mem (fun j ↦ (q.coeff j).den) hi_supp
      obtain ⟨k, hk⟩ := hdvd
      have hsub : 1 ≤ q.natDegree - i := Nat.sub_pos_of_lt hi
      have hrat : q.coeff i * (d : ℚ) ^ (q.natDegree - i) =
          (((q.coeff i).num * (k : ℤ) * (d : ℤ) ^ (q.natDegree - i - 1) : ℤ) : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den (q.coeff i), ← Nat.sub_add_cancel hsub, pow_succ', hk]
        have hden0 : ((q.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q.coeff i).pos.ne'
        rw [hk]; push_cast; field_simp [hden0]
      rw [hrat, Rat.num_intCast]
  have hdeg_lt : (∑ i ∈ Finset.range q.natDegree,
      Polynomial.C ((q.coeff i * (d : ℚ) ^ (q.natDegree - i)).num) * Polynomial.X ^ i).natDegree <
      q.natDegree ∨ q.natDegree = 0 := by
    by_cases h0 : q.natDegree = 0
    · exact Or.inr h0
    · left
      have hle : (∑ i ∈ Finset.range q.natDegree,
          Polynomial.C ((q.coeff i * (d : ℚ) ^ (q.natDegree - i)).num) * Polynomial.X ^ i).natDegree ≤
          q.natDegree - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦
          (Polynomial.natDegree_C_mul_X_pow_le _ i).trans (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
      exact Nat.lt_of_le_of_lt hle (Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos)
  have hmonic : q_int.Monic := by
    rcases hdeg_lt with hlt | h0
    · refine (Polynomial.monic_X_pow q.natDegree).add_of_left ?_
      have hlt' : (∑ i ∈ Finset.range q.natDegree,
          Polynomial.C ((q.coeff i * (d : ℚ) ^ (q.natDegree - i)).num) * Polynomial.X ^ i).natDegree <
          (Polynomial.X ^ q.natDegree : Polynomial ℤ).natDegree := by
        simpa [Polynomial.natDegree_X_pow] using hlt
      exact Polynomial.degree_lt_degree hlt'
    · simp [q_int, h0]
  refine ⟨q_int, hmonic, ?_⟩
  have hQ0 : Polynomial.eval₂ (algebraMap ℚ (CyclotomicField N ℚ)) b q = 0 := hq_eval
  have hev : Polynomial.eval₂ (algebraMap ℤ (CyclotomicField N ℚ)) ((d : CyclotomicField N ℚ) * b) q_int =
      (d : CyclotomicField N ℚ) ^ q.natDegree *
        Polynomial.eval₂ (algebraMap ℚ (CyclotomicField N ℚ)) b q := by
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, ← Polynomial.coe_eval₂RingHom, map_sum]
    simp only [Polynomial.coe_eval₂RingHom]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
      hq_monic.coeff_natDegree, map_one, one_mul, mul_add]
    rw [add_comm ((d : CyclotomicField N ℚ) ^ q.natDegree * _)]
    congr 1
    · rw [mul_pow]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hilt : i < q.natDegree := Finset.mem_range.mp hi
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
        show (algebraMap ℤ (CyclotomicField N ℚ)) _ =
          algebraMap ℚ (CyclotomicField N ℚ) ((q.coeff i * (d : ℚ) ^ (q.natDegree - i)).num : ℚ) by
          simp, hden1 i hilt, map_mul, map_pow, map_natCast, mul_pow]
      have hexp : (d : CyclotomicField N ℚ) ^ q.natDegree =
          (d : CyclotomicField N ℚ) ^ (q.natDegree - i) * (d : CyclotomicField N ℚ) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hilt.le]
      rw [hexp]; ring
  rw [hev, hQ0, mul_zero]

/-- Integral Galois descent: any `Gal(K_D / M.KGlob)`-invariant fraction `N / D_s` whose numerator
and denominator have coefficients integral over `M.OGlob` descends directly to
`FractionRing (FormalQSeries F M_lat M.OGlob)` (ZERO `p`-denominators). -/
theorem galois_integral_descent_to_oGlob (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D)
    (M_lat : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.OGlob (CyclotomicField D ℚ) := (oGlobToBigCyc M 𝔫 D hdiv).toAlgebra
    letI : Algebra M.KGlob (CyclotomicField D ℚ) := (kGlobToBigCyc M 𝔫 D hdiv).toAlgebra
    letI : IsDomain (FormalQSeries F M_lat M.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M_lat (CyclotomicField D ℚ)) := isDomain_formalQSeries
    ∀ x : FractionRing (FormalQSeries F M_lat (CyclotomicField D ℚ)),
      (∃ N D_s : FormalQSeries F M_lat (CyclotomicField D ℚ),
        D_s ≠ 0 ∧ (∀ ν, IsIntegral M.OGlob (N.coeff ν)) ∧ (∀ ν, IsIntegral M.OGlob (D_s.coeff ν)) ∧
        x = algebraMap _ _ N / algebraMap _ _ D_s) →
      (∀ σ : CyclotomicField D ℚ ≃ₐ[M.KGlob] CyclotomicField D ℚ,
        mapFracFormalQSeries M_lat σ.toRingHom.injective x = x) →
      x ∈ Set.range (mapFracFormalQSeriesRing (f := oGlobToBigCyc M 𝔫 D hdiv) M_lat
        (show Function.Injective (oGlobToBigCyc M 𝔫 D hdiv) from
          (kGlobToBigCyc M 𝔫 D hdiv).injective.comp (IsFractionRing.injective M.OGlob M.KGlob))) := by
  classical
  let : IsDomain M.OGlob := M.isDomain_OGlob
  have : IsDedekindDomain M.OGlob := M.isDedekindDomain_OGlob
  have : IsIntegrallyClosed M.OGlob := inferInstance
  let K_D := CyclotomicField D ℚ
  let : Algebra M.OGlob K_D := (oGlobToBigCyc M 𝔫 D hdiv).toAlgebra
  let : Algebra M.KGlob K_D := (kGlobToBigCyc M 𝔫 D hdiv).toAlgebra
  have : IsScalarTower M.OGlob M.KGlob K_D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsGalois M.KGlob K_D := isGalois_bigCyc M 𝔫 D hdiv
  have : FiniteDimensional M.KGlob K_D := finiteDimensional_bigCyc M 𝔫 D hdiv
  let : Fintype (K_D ≃ₐ[M.KGlob] K_D) := Fintype.ofFinite _
  let Q_O := FormalQSeries F M_lat M.OGlob
  let Q_D := FormalQSeries F M_lat K_D
  let : IsDomain Q_O := isDomain_formalQSeries
  let : IsDomain Q_D := isDomain_formalQSeries
  let FQ_O := FractionRing Q_O
  let FQ_D := FractionRing Q_D
  let S_int : Subring Q_D := coeffInSubring (integralClosure M.OGlob K_D).toSubring
  intro x ⟨N, D_s, hD_ne0, hN_int, hD_int, hx⟩ hx_inv
  have hσ_int (σ : K_D ≃ₐ[M.KGlob] K_D) {y : K_D} (hy : IsIntegral M.OGlob y) :
      IsIntegral M.OGlob (σ y) := by
    let σO : K_D →ₐ[M.OGlob] K_D :=
      { σ.toRingHom with commutes' := fun o ↦ σ.commutes (algebraMap M.OGlob M.KGlob o) }
    exact hy.map σO
  let P_other : Q_D := ∏ σ ∈ Finset.univ.erase (1 : K_D ≃ₐ[M.KGlob] K_D),
    TateCuspData.mapFormalQSeries σ.toRingHom D_s
  let D_norm : Q_D := D_s * P_other
  let N_norm : Q_D := N * P_other
  have hD_norm_prod : D_norm = ∏ σ : K_D ≃ₐ[M.KGlob] K_D,
      TateCuspData.mapFormalQSeries σ.toRingHom D_s := by
    have h1 : TateCuspData.mapFormalQSeries (1 : K_D ≃ₐ[M.KGlob] K_D).toRingHom D_s = D_s :=
      FormalQSeries.ext (funext fun _ ↦ rfl)
    calc D_s * P_other
        = TateCuspData.mapFormalQSeries (1 : K_D ≃ₐ[M.KGlob] K_D).toRingHom D_s * P_other := by rw [h1]
      _ = _ := Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : K_D ≃ₐ[M.KGlob] K_D))
  have hP_ne0 : P_other ≠ 0 := Finset.prod_ne_zero_iff.mpr fun σ _ h0 ↦
    hD_ne0 (FormalQSeries.ext (funext fun ν ↦
      σ.injective ((congrArg (fun q : Q_D ↦ q.coeff ν) h0).trans (map_zero σ).symm)))
  have hD_norm_ne0 : D_norm ≠ 0 := mul_ne_zero hD_ne0 hP_ne0
  have hP_int : P_other ∈ S_int := S_int.prod_mem fun σ _ ν ↦ hσ_int σ (hD_int ν)
  have hD_norm_int : D_norm ∈ S_int := S_int.mul_mem hD_int hP_int
  have hN_norm_int : N_norm ∈ S_int := S_int.mul_mem hN_int hP_int
  have hD_norm_inv (τ : K_D ≃ₐ[M.KGlob] K_D) :
      TateCuspData.mapFormalQSeries τ.toRingHom D_norm = D_norm := by
    rw [hD_norm_prod, map_prod]
    refine Fintype.prod_bijective (τ * ·) (Equiv.mulLeft τ).bijective _ _ fun σ ↦ ?_
    exact FormalQSeries.ext (funext fun _ ↦ rfl)
  have hD_FQ_ne0 : algebraMap Q_D FQ_D D_norm ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Q_D FQ_D)).mpr hD_norm_ne0
  have hP_FQ_ne0 : algebraMap Q_D FQ_D P_other ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Q_D FQ_D)).mpr hP_ne0
  have hx_norm : x = algebraMap Q_D FQ_D N_norm / algebraMap Q_D FQ_D D_norm := by
    rw [hx]; simp only [N_norm, D_norm, map_mul]; rw [mul_div_mul_right _ _ hP_FQ_ne0]
  have hN_norm_inv (τ : K_D ≃ₐ[M.KGlob] K_D) :
      TateCuspData.mapFormalQSeries τ.toRingHom N_norm = N_norm := by
    refine IsFractionRing.injective Q_D FQ_D ?_
    rw [← mapFracFormalQSeries_algebraMap (M := M_lat) τ.toRingHom.injective,
      show algebraMap Q_D FQ_D N_norm = x * algebraMap Q_D FQ_D D_norm from
        ((eq_div_iff hD_FQ_ne0).mp hx_norm).symm,
      map_mul, hx_inv τ, mapFracFormalQSeries_algebraMap (M := M_lat) τ.toRingHom.injective,
      hD_norm_inv τ]
  have hmem_oGlob (S : Q_D) (hS_int : S ∈ S_int)
      (hS_inv : ∀ τ : K_D ≃ₐ[M.KGlob] K_D, TateCuspData.mapFormalQSeries τ.toRingHom S = S) :
      ∃ S₀ : Q_O, TateCuspData.mapFormalQSeries (oGlobToBigCyc M 𝔫 D hdiv) S₀ = S := by
    have hc : ∀ ν : PosSupport M_lat, S.coeff ν ∈ Set.range (oGlobToBigCyc M 𝔫 D hdiv) := fun ν ↦ by
      have hfix : S.coeff ν ∈ IntermediateField.fixedField
          ((⊥ : IntermediateField M.KGlob K_D).fixingSubgroup) := by
        rw [IntermediateField.mem_fixedField_iff]
        intro τ _
        exact congrArg (fun q : Q_D ↦ q.coeff ν) (hS_inv (τ : K_D ≃ₐ[M.KGlob] K_D))
      rw [IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField M.KGlob K_D),
        IntermediateField.mem_bot] at hfix
      obtain ⟨k, hk⟩ := hfix
      have hk_int : IsIntegral M.OGlob k := by
        have h1 : IsIntegral M.OGlob (kGlobToBigCyc M 𝔫 D hdiv k) := hk.symm ▸ hS_int ν
        obtain ⟨q, hq_monic, hq_eval⟩ := h1
        refine ⟨q, hq_monic, (kGlobToBigCyc M 𝔫 D hdiv).injective ?_⟩
        rw [map_zero, ← hq_eval, Polynomial.hom_eval₂]
        rfl
      obtain ⟨o, ho⟩ := IsIntegrallyClosed.isIntegral_iff.mp hk_int
      exact ⟨o, by change kGlobToBigCyc M 𝔫 D hdiv (algebraMap M.OGlob M.KGlob o) = _; rw [ho]; exact hk⟩
    refine ⟨FormalQSeries.mk (fun ν ↦ (hc ν).choose), FormalQSeries.ext (funext fun ν ↦ ?_)⟩
    exact (hc ν).choose_spec
  obtain ⟨D₀, hD₀⟩ := hmem_oGlob D_norm hD_norm_int hD_norm_inv
  obtain ⟨N₀, hN₀⟩ := hmem_oGlob N_norm hN_norm_int hN_norm_inv
  refine ⟨algebraMap Q_O FQ_O N₀ / algebraMap Q_O FQ_O D₀, ?_⟩
  rw [map_div₀, mapFracFormalQSeriesRing_algebraMap, mapFracFormalQSeriesRing_algebraMap, hN₀, hD₀]
  exact hx_norm.symm

end IntegralGaloisDescent

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
