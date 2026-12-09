module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.DisjointCompositumField
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitQExpDescent
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.HaveI

/-!
# Galois Descent on `Frac(FormalQSeries F M_lev (E_cyc M))` (`GaloisQSeriesDescent`)

Proves `galois_invariant_mem_qExpGlobToEcyc`: any `Gal(E_cyc M / M.KGlob)`-invariant element
of `Frac(FormalQSeries F M_lev (E_cyc M))` lies in `qExpGlobToEcyc(Frac(FormalQSeries F M_lev M.KGlob))`
via the norm trick on denominators.
-/

@[expose] public section

noncomputable section

open NumberField TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section GaloisQSeriesDescent

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- Galois-invariant elements of `Frac(FormalQSeries F M_lev (E_cyc M))` descend to
`qExpGlobToEcyc(Frac(FormalQSeries F M_lev M.KGlob))` via the norm trick on denominators. -/
theorem galois_invariant_mem_qExpGlobToEcyc
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
    letI : IsDomain (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) M.KGlob) :=
      isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) (E_cyc M)) :=
      isDomain_formalQSeries
    ∀ x : FractionRing (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) (E_cyc M)),
      (∀ σ : E_cyc M ≃ₐ[M.KGlob] E_cyc M,
        mapFracFormalQSeries (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c))
          σ.toRingEquiv.toRingHom.injective x = x) →
      x ∈ Set.range (qExpGlobToEcyc M c) := by
  classical
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
  have : IsGalois M.KGlob (E_cyc M) := isGalois_E_cyc M
  have : FiniteDimensional M.KGlob (E_cyc M) := finiteDimensional_E_cyc M
  let : Fintype (E_cyc M ≃ₐ[M.KGlob] E_cyc M) := Fintype.ofFinite _
  let : IsDomain (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) M.KGlob) :=
    isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) (E_cyc M)) :=
    isDomain_formalQSeries
  intro x hx_inv
  obtain ⟨N, D, hD, hx⟩ :=
    IsFractionRing.div_surjective
      (A := FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) (E_cyc M)) x
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let Q_E := FormalQSeries F M_lev (E_cyc M)
  let FQ_E := FractionRing Q_E
  have hD_ne0 : D ≠ 0 := nonZeroDivisors.ne_zero hD
  let P_other : Q_E := ∏ σ ∈ Finset.univ.erase (1 : E_cyc M ≃ₐ[M.KGlob] E_cyc M),
    TateCuspData.mapFormalQSeries σ.toRingEquiv.toRingHom D
  let D_norm : Q_E := D * P_other
  let N_norm : Q_E := N * P_other
  have hD_norm_prod : D_norm = ∏ σ : E_cyc M ≃ₐ[M.KGlob] E_cyc M,
      TateCuspData.mapFormalQSeries σ.toRingEquiv.toRingHom D := by
    have h1 : TateCuspData.mapFormalQSeries (1 : E_cyc M ≃ₐ[M.KGlob] E_cyc M).toRingEquiv.toRingHom D = D :=
      FormalQSeries.ext (funext fun ν ↦ rfl)
    calc D * P_other
      _ = TateCuspData.mapFormalQSeries (1 : E_cyc M ≃ₐ[M.KGlob] E_cyc M).toRingEquiv.toRingHom D * P_other := by
            rw [h1]
      _ = _ := Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : E_cyc M ≃ₐ[M.KGlob] E_cyc M))
  have hP_ne0 : P_other ≠ 0 := Finset.prod_ne_zero_iff.mpr fun σ _ h0 ↦
    hD_ne0 (FormalQSeries.ext (funext fun ν ↦
      σ.injective ((congrArg (fun q : Q_E ↦ q.coeff ν) h0).trans (map_zero σ).symm)))
  have hD_norm_ne0 : D_norm ≠ 0 := mul_ne_zero hD_ne0 hP_ne0
  have hD_norm_inv (τ : E_cyc M ≃ₐ[M.KGlob] E_cyc M) :
      TateCuspData.mapFormalQSeries τ.toRingEquiv.toRingHom D_norm = D_norm := by
    rw [hD_norm_prod, map_prod]
    refine Fintype.prod_bijective (τ * ·) (Equiv.mulLeft τ).bijective _ _ fun σ ↦ ?_
    exact FormalQSeries.ext (funext fun ν ↦ rfl)
  have hD_FQ_ne0 : algebraMap Q_E FQ_E D_norm ≠ 0 := fun h0 ↦
    hD_norm_ne0 (IsFractionRing.injective Q_E FQ_E (h0.trans (map_zero _).symm))
  have hP_FQ_ne0 : algebraMap Q_E FQ_E P_other ≠ 0 := fun h0 ↦
    hP_ne0 (IsFractionRing.injective Q_E FQ_E (h0.trans (map_zero _).symm))
  have hx_norm : x = algebraMap Q_E FQ_E N_norm / algebraMap Q_E FQ_E D_norm := by
    rw [← hx]
    simp only [N_norm, D_norm, map_mul]
    rw [mul_div_mul_right _ _ hP_FQ_ne0]
  have hN_norm_inv (τ : E_cyc M ≃ₐ[M.KGlob] E_cyc M) :
      TateCuspData.mapFormalQSeries τ.toRingEquiv.toRingHom N_norm = N_norm := by
    refine IsFractionRing.injective Q_E FQ_E ?_
    rw [← mapFracFormalQSeries_algebraMap (M := M_lev) τ.toRingEquiv.toRingHom.injective,
      show algebraMap Q_E FQ_E N_norm = x * algebraMap Q_E FQ_E D_norm from
        ((eq_div_iff hD_FQ_ne0).mp hx_norm).symm,
      map_mul, hx_inv τ,
      mapFracFormalQSeries_algebraMap (M := M_lev) τ.toRingEquiv.toRingHom.injective,
      hD_norm_inv τ]
  have hmem_kGlob (S : Q_E) (hS : ∀ τ : E_cyc M ≃ₐ[M.KGlob] E_cyc M,
      TateCuspData.mapFormalQSeries τ.toRingEquiv.toRingHom S = S) :
      ∃ S₀ : FormalQSeries F M_lev M.KGlob,
        TateCuspData.mapFormalQSeries (kGlobToEcyc M) S₀ = S := by
    have hc : ∀ ν : PosSupport M_lev, S.coeff ν ∈ Set.range (kGlobToEcyc M) := fun ν ↦ by
      have hfix : S.coeff ν ∈ IntermediateField.fixedField
          ((⊥ : IntermediateField M.KGlob (E_cyc M)).fixingSubgroup) := by
        rw [IntermediateField.mem_fixedField_iff]
        intro τ _
        exact congrArg (fun q : Q_E ↦ q.coeff ν) (hS (τ : E_cyc M ≃ₐ[M.KGlob] E_cyc M))
      rw [IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField M.KGlob (E_cyc M)),
        IntermediateField.mem_bot] at hfix
      exact hfix
    refine ⟨FormalQSeries.mk (fun ν ↦ (hc ν).choose), FormalQSeries.ext (funext fun ν ↦ ?_)⟩
    exact (hc ν).choose_spec
  obtain ⟨D₀, hD₀⟩ := hmem_kGlob D_norm hD_norm_inv
  obtain ⟨N₀, hN₀⟩ := hmem_kGlob N_norm hN_norm_inv
  refine ⟨algebraMap (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) M.KGlob) _ N₀ /
      algebraMap (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) M.KGlob) _ D₀, ?_⟩
  rw [map_div₀]
  change mapFracFormalQSeries (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c))
        (kGlobToEcyc M).injective (algebraMap _ _ N₀) /
      mapFracFormalQSeries (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c))
        (kGlobToEcyc M).injective (algebraMap _ _ D₀) = x
  rw [mapFracFormalQSeries_algebraMap, mapFracFormalQSeries_algebraMap, hN₀, hD₀]
  exact hx_norm.symm

end GaloisQSeriesDescent

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
