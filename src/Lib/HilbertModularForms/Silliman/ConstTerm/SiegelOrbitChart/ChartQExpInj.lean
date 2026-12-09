module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexChartRingHom
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Ring

/-!
# Injectivity of `chartQExpℂ` (`ChartQExpInj`)

Proves `chartQExpℂ_injective`: injectivity of `chartQExpℂ D φ` on `ℂ ⊗[O'] Γ(Y, D.W)` whenever
`D.genericChartHom` is injective.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsLocalRing NumberField
  TauCeti TauCeti.GlobalNumberFields
  Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section ChartQExpInj

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Injectivity of `chartQExpℂ D φ` from injectivity of `D.genericChartHom`. -/
theorem chartQExpℂ_injective {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}
    (D : FormalCuspChartData (F := F) O' toBase) (φ : FractionRing O' →+* ℂ)
    (hD_inj : Function.Injective D.genericChartHom) :
    Function.Injective (chartQExpℂ D φ) := by
  let _ : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
  let _ : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
  let _ : Algebra O' (FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL ℂ) :=
    ((FormalRingQ0Lat.constHom ℂ).comp (complexBaseHom O' φ)).toAlgebra
  let K' := FractionRing O'
  let _ : Algebra K' ℂ := φ.toAlgebra
  have hsum_all : ∀ x : ℂ ⊗[O'] Γ(Y, D.W),
      ∃ (n : ℕ) (c : Fin n → ℂ) (a : Fin n → Γ(Y, D.W)), x = ∑ i : Fin n, c i ⊗ₜ[O'] a i := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c a => exact ⟨1, fun _ ↦ c, fun _ ↦ a, by simp⟩
    | add u v hu hv =>
      rcases hu with ⟨n₁, c₁, a₁, rfl⟩; rcases hv with ⟨n₂, c₂, a₂, rfl⟩
      refine ⟨n₁ + n₂, Fin.append c₁ c₂, Fin.append a₁ a₂, ?_⟩
      simp [Fin.sum_univ_add]
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, c, a, rfl⟩ := hsum_all x
  let V : Submodule K' ℂ := Submodule.span K' (Set.range c)
  have _ : FiniteDimensional K' V := FiniteDimensional.span_of_finite K' (Set.finite_range c)
  let bV := Module.finBasis K' V
  let e : Fin (Module.finrank K' V) → ℂ := fun k ↦ (bV k).1
  have he_li : LinearIndependent K' e :=
    bV.linearIndependent.map' (Submodule.subtype V) (Submodule.ker_subtype V)
  have hc_mem (i : Fin n) : c i ∈ V := Submodule.subset_span ⟨i, rfl⟩
  let f (i : Fin n) (k : Fin (Module.finrank K' V)) : K' := bV.repr ⟨c i, hc_mem i⟩ k
  have hc_eq (i : Fin n) : c i = ∑ k : Fin (Module.finrank K' V), f i k • e k := by
    have h1 := congrArg Subtype.val (bV.sum_repr ⟨c i, hc_mem i⟩)
    simpa only [Submodule.coe_sum, SetLike.val_smul] using h1.symm
  choose d g_int hg_int using fun p : Fin n × Fin (Module.finrank K' V) ↦
    IsLocalization.exists_integer_multiple (O')⁰ (f p.1 p.2)
  let r : O' := ∏ p : Fin n × Fin (Module.finrank K' V), (d p : O')
  have hr_ne : r ≠ 0 := nonZeroDivisors.ne_zero (Submonoid.prod_mem (O')⁰ fun p _ ↦ (d p).2)
  have hmul_f (i : Fin n) (k : Fin (Module.finrank K' V)) : ∃ r_ik : O',
      algebraMap O' K' r * f i k = algebraMap O' K' r_ik := by
    let r_rest : O' := ∏ p ∈ Finset.univ.erase (i, k), (d p : O')
    refine ⟨g_int (i, k) * r_rest, ?_⟩
    have hr_fac : r = (d (i, k) : O') * r_rest :=
      (Finset.mul_prod_erase Finset.univ (fun p : Fin n × Fin (Module.finrank K' V) ↦ (d p : O'))
        (Finset.mem_univ (i, k))).symm
    have h1 : algebraMap O' K' (g_int (i, k)) = algebraMap O' K' (d (i, k) : O') * f i k := by
      simpa only [Algebra.smul_def] using hg_int (i, k)
    rw [map_mul, h1, hr_fac, map_mul]; ring
  choose r_ik hr_ik using hmul_f
  let b_sum (k : Fin (Module.finrank K' V)) : Γ(Y, D.W) := ∑ i : Fin n, r_ik i k • a i
  have hrc_eq (i : Fin n) : complexBaseHom O' φ r * c i =
      ∑ k : Fin (Module.finrank K' V), complexBaseHom O' φ (r_ik i k) * e k := by
    rw [hc_eq i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change φ (algebraMap O' K' r) * (φ (f i k) * e k) = φ (algebraMap O' K' (r_ik i k)) * e k
    rw [← mul_assoc, ← map_mul, hr_ik i k]
  have hmul_x : algebraMap ℂ (ℂ ⊗[O'] Γ(Y, D.W)) (complexBaseHom O' φ r) *
        (∑ i : Fin n, c i ⊗ₜ[O'] a i) =
      ∑ k : Fin (Module.finrank K' V), e k ⊗ₜ[O'] b_sum k := by
    rw [Finset.mul_sum]
    have hterm (i : Fin n) : algebraMap ℂ (ℂ ⊗[O'] Γ(Y, D.W)) (complexBaseHom O' φ r) *
        (c i ⊗ₜ[O'] a i) = ∑ k : Fin (Module.finrank K' V), e k ⊗ₜ[O'] (r_ik i k • a i) := by
      change (complexBaseHom O' φ r ⊗ₜ[O'] (1 : Γ(Y, D.W))) * (c i ⊗ₜ[O'] a i) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hrc_eq i, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hs1 : complexBaseHom O' φ (r_ik i k) * e k = r_ik i k • e k :=
        (Algebra.smul_def (r_ik i k) (e k)).symm
      rw [hs1, TensorProduct.smul_tmul]
    simp_rw [hterm, b_sum, TensorProduct.tmul_sum]
    exact Finset.sum_comm
  have hq0 : chartQExpℂ D φ (∑ k : Fin (Module.finrank K' V), e k ⊗ₜ[O'] b_sum k) = 0 := by
    rw [← hmul_x, (chartQExpℂ D φ).map_mul, hx, mul_zero]
  have hcoeff (k : Fin (Module.finrank K' V)) (ν : PosSupport D.M_hi) :
      ((D.genericChartHom (b_sum k)).1.1.coeff ν) = 0 := by
    have hev := congrArg (fun t : FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL ℂ ↦ t.1.1.coeff ν) hq0
    have hterm_q (k' : Fin (Module.finrank K' V)) :
        chartQExpℂ D φ (e k' ⊗ₜ[O'] b_sum k') =
          FormalRingQ0Lat.constHom ℂ (e k') *
            formalRingQ0LatMap D.L D.M_hi D.hL D.U D.hU D.hUL φ (D.genericChartHom (b_sum k')) := by
      have h1 : e k' ⊗ₜ[O'] b_sum k' =
          algebraMap ℂ (ℂ ⊗[O'] Γ(Y, D.W)) (e k') * chartToB D φ (b_sum k') := by
        change e k' ⊗ₜ[O'] b_sum k' = (e k' ⊗ₜ[O'] (1 : Γ(Y, D.W))) * ((1 : ℂ) ⊗ₜ[O'] b_sum k')
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h1, (chartQExpℂ D φ).map_mul, chartQExpℂ_algebraMap, chartQExpℂ_compat]
    have hcoeff_const_mul (c' : ℂ) (f' : FormalQSeries F D.M_hi ℂ) :
        (FormalQSeries.constHom c' * f').coeff ν = c' * f'.coeff ν := by
      change ∑ p ∈ posPairs D.M_hi ν,
        (if p.1 = PosSupport.zero D.M_hi then c' else 0) * f'.coeff p.2 = c' * f'.coeff ν
      rw [Finset.sum_eq_single (PosSupport.zero D.M_hi, ν)]
      · simp
      · intro p hp_mem hp
        by_cases h1 : p.1 = PosSupport.zero D.M_hi
        · exfalso; apply hp; ext
          · exact congrArg Subtype.val h1
          · have hs := FormalQSeries.mem_posPairs.mp hp_mem
            rw [h1] at hs; change (0 : F) + p.2.1 = ν.1 at hs; simpa using hs
        · simp [h1]
      · intro hnot; exfalso; apply hnot
        exact FormalQSeries.mem_posPairs.mpr (by change (0 : F) + ν.1 = ν.1; simp)
    have hfin (s : Finset (Fin (Module.finrank K' V))) :
        (∑ k' ∈ s, chartQExpℂ D φ (e k' ⊗ₜ[O'] b_sum k')).1.1.coeff ν =
          ∑ k' ∈ s, ((D.genericChartHom (b_sum k')).1.1.coeff ν) • e k' := by
      induction s using Finset.induction_on with
      | empty => simp; rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hadd : ∀ u v : FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL ℂ,
            (u + v).1.1.coeff ν = u.1.1.coeff ν + v.1.1.coeff ν := fun _ _ ↦ rfl
        rw [hadd, ih]; congr 1; rw [hterm_q a]
        change (FormalQSeries.constHom (e a) *
          TateCuspData.mapFormalQSeries φ (D.genericChartHom (b_sum a)).1.1).coeff ν = _
        rw [hcoeff_const_mul]
        exact mul_comm (e a) (φ ((D.genericChartHom (b_sum a)).1.1.coeff ν))
    rw [map_sum] at hev; rw [hfin Finset.univ] at hev
    have h0 := (linearIndependent_iff.mp he_li) (Finsupp.onFinset Finset.univ
      (fun k' ↦ (D.genericChartHom (b_sum k')).1.1.coeff ν) fun _ _ ↦ Finset.mem_univ _)
      (by simpa [Finsupp.linearCombination_apply] using
        hev.trans (show (0 : FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL ℂ).1.1.coeff ν = 0 from rfl))
    exact congrArg (fun f : Fin (Module.finrank K' V) →₀ K' ↦ f k) h0
  have hb0 (k : Fin (Module.finrank K' V)) : b_sum k = 0 := by
    apply hD_inj; apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
    exact (hcoeff k ν).trans
      (congrArg (fun t : FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL K' ↦ t.1.1.coeff ν)
        (map_zero D.genericChartHom)).symm
  have hzero : algebraMap ℂ (ℂ ⊗[O'] Γ(Y, D.W)) (complexBaseHom O' φ r) *
      (∑ i : Fin n, c i ⊗ₜ[O'] a i) = 0 := by
    rw [hmul_x]; exact Finset.sum_eq_zero fun k _ ↦ by rw [hb0 k, TensorProduct.tmul_zero]
  have hrC_ne : complexBaseHom O' φ r ≠ 0 :=
    (map_ne_zero_iff φ φ.injective).mpr
      ((map_ne_zero_iff (algebraMap O' K') (IsFractionRing.injective O' K')).mpr hr_ne)
  have hinv := congrArg (algebraMap ℂ (ℂ ⊗[O'] Γ(Y, D.W)) (complexBaseHom O' φ r)⁻¹ * ·) hzero
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hrC_ne, map_one, one_mul, mul_zero] at hinv

end ChartQExpInj

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
