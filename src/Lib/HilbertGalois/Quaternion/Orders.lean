module

public import Lib.HilbertGalois.Interface.QuaternionDefs
import Lib.HilbertGalois.Quaternion.MaximalLocalOrders
import Lib.HilbertGalois.Quaternion.MaximalOrders
import Lib.HilbertGalois.Quaternion.OrderPatching
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DedekindDomain.Factorization

/-!
# Eichler orders in global quaternion algebras

Re-exports `QuatAlg.exists_maximalOrder` (via `LocalGlobalOrders` → `MaximalOrders`) and proves
`QuatAlg.exists_eichlerOrder`: existence of Eichler orders of level `𝔫` whenever `D` is split at
all primes dividing `𝔫`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F]

private lemma mem_idealMap_LocInt_iff (𝔫 : (Ideal (𝓞 F))⁰) (v : New.FinPlace F)
    (c : New.LocInt v) :
    c ∈ Ideal.map (algebraMap (𝓞 F) (New.LocInt v)) 𝔫.1 ↔
      Valued.v (c : New.LocField v) ≤
        WithZero.exp (-((Associates.mk v.asIdeal).count (Associates.mk 𝔫.1).factors : ℤ)) := by
  have h𝔫 : 𝔫.1 ≠ ⊥ := nonZeroDivisors.coe_ne_zero 𝔫
  set e : ℕ := (Associates.mk v.asIdeal).count (Associates.mk 𝔫.1).factors
  have hle_pow : 𝔫.1 ≤ v.asIdeal ^ e :=
    (HeightOneSpectrum.le_count_associates_iff_le_pow v h𝔫 e).mp le_rfl
  have hval_coe (r : 𝓞 F) :
      Valued.v ((algebraMap (𝓞 F) (New.LocInt v) r : New.LocInt v) : New.LocField v) =
        v.intValuation r := by
    rw [show ((algebraMap (𝓞 F) (New.LocInt v) r : New.LocInt v) : New.LocField v) =
        algebraMap F (New.LocField v) (r : F) from
        IsScalarTower.algebraMap_apply (𝓞 F) F (New.LocField v) r]
    exact New.v_algebraMap_eq_intValuation r
  constructor
  · intro hc
    let J : Ideal (New.LocInt v) :=
      { carrier := {y | Valued.v (y : New.LocField v) ≤ WithZero.exp (-(e : ℤ))}
        add_mem' := fun {a b} ha hb ↦ by
          simpa using (Valuation.map_add _ (a : New.LocField v) (b : New.LocField v)).trans (max_le ha hb)
        zero_mem' := by simp
        smul_mem' := fun a y hy ↦ by
          have ha : Valued.v (a : New.LocField v) ≤ 1 := New.mem_LocInt.mp a.property
          simpa only [Set.mem_ofPred_eq, smul_eq_mul, MulMemClass.coe_mul, Valuation.map_mul] using
            (mul_le_of_le_one_left' ha).trans hy }
    have hsub : Ideal.map (algebraMap (𝓞 F) (New.LocInt v)) 𝔫.1 ≤ J :=
      Ideal.map_le_iff_le_comap.mpr fun r hr ↦ by
        change Valued.v ((algebraMap (𝓞 F) (New.LocInt v) r : New.LocInt v) : New.LocField v) ≤ _
        rw [hval_coe]
        exact (v.intValuation_le_pow_iff_mem r e).mpr (hle_pow hr)
    exact hsub hc
  · intro hc
    have hnot_le : ¬ 𝔫.1 ≤ v.asIdeal ^ (e + 1) := by
      rw [← HeightOneSpectrum.le_count_associates_iff_le_pow v h𝔫 (e + 1)]
      omega
    obtain ⟨r, hr𝔫, hr_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
    have hr1 : v.intValuation r ≤ WithZero.exp (-(e : ℤ)) :=
      (v.intValuation_le_pow_iff_mem r e).mpr (hle_pow hr𝔫)
    have hr2 : ¬ v.intValuation r ≤ WithZero.exp (-((e + 1 : ℕ) : ℤ)) :=
      (v.intValuation_le_pow_iff_mem r (e + 1)).not.mpr hr_not
    have hr0 : v.intValuation r ≠ 0 := fun h0 ↦ hr2 (by rw [h0]; exact bot_le)
    have hr_val : v.intValuation r = WithZero.exp (-(e : ℤ)) := by
      rw [← WithZero.exp_log hr0] at hr1 hr2 ⊢
      rw [WithZero.exp_le_exp] at hr1 hr2
      congr 1; omega
    let r₀ : New.LocInt v := algebraMap (𝓞 F) (New.LocInt v) r
    have hr₀_val : Valued.v (r₀ : New.LocField v) = WithZero.exp (-(e : ℤ)) := by
      rw [hval_coe, hr_val]
    have hr₀_ne : (r₀ : New.LocField v) ≠ 0 := fun h0 ↦
      WithZero.exp_ne_zero (by rw [← hr₀_val, h0, map_zero])
    have hu_le : Valued.v ((c : New.LocField v) / (r₀ : New.LocField v)) ≤ 1 := by
      rw [map_div₀, hr₀_val]
      exact div_le_one_of_le₀ hc bot_le
    let u : New.LocInt v := ⟨(c : New.LocField v) / (r₀ : New.LocField v), New.mem_LocInt.mpr hu_le⟩
    have hcu : c = u * r₀ := Subtype.ext (by simp [u, div_mul_cancel₀ _ hr₀_ne])
    rw [hcu]
    exact Ideal.mul_mem_left _ u (Ideal.mem_map_of_mem _ hr𝔫)

/-- Every global quaternion algebra `D/F` split at all primes dividing `𝔫` admits an Eichler order
of level `𝔫`. -/
theorem QuatAlg.exists_eichlerOrder (D : QuatAlg F) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 → D.IsSplitAtFinPlace v) :
    ∃ 𝒪 : D.QuatOrder, D.IsEichlerOrder 𝔫 𝒪 := by
  classical
  have h𝔫 : 𝔫.1 ≠ ⊥ := nonZeroDivisors.coe_ne_zero 𝔫
  obtain ⟨𝒪₁, hmax₁⟩ := D.exists_maximalOrder
  let S : Finset (New.FinPlace F) := (Ideal.finite_factors h𝔫).toFinset
  have hv_mem_S (v : New.FinPlace F) : v ∈ S ↔ v.asIdeal ∣ 𝔫.1 :=
    (Ideal.finite_factors h𝔫).mem_toFinset
  let e (v : New.FinPlace F) : ℕ :=
    (Associates.mk v.asIdeal).count (Associates.mk 𝔫.1).factors
  let φS (v : New.FinPlace F) (hv : v ∈ S) :
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v) :=
    (D.localOrder_maximal_eq_matrixInt hmax₁ v (hsplit v ((hv_mem_S v).mp hv))).choose
  have hφS (v : New.FinPlace F) (hv : v ∈ S) :
      D.localOrder 𝒪₁ v = D.localConjOrder v (φS v hv) 1 :=
    (D.localOrder_maximal_eq_matrixInt hmax₁ v (hsplit v ((hv_mem_S v).mp hv))).choose_spec
  let gS (v : New.FinPlace F) (_ : v ∈ S) : GL (Fin 2) (New.LocField v) :=
    TauCeti.diagGL ![1, New.uniformizer v ^ e v]
  obtain ⟨𝒪₂, h𝒪₂_in, h𝒪₂_out⟩ := D.exists_patchedOrder 𝒪₁ S φS gS
  have hmax₂ : D.IsMaximalOrder 𝒪₂ :=
    D.isMaximalOrder_of_localConj hmax₁ S (fun v hv ↦ ⟨φS v hv, gS v hv, h𝒪₂_in v hv⟩) h𝒪₂_out
  obtain ⟨𝒪, h𝒪_car, h𝒪_loc⟩ := D.exists_quatOrderInf 𝒪₁ 𝒪₂
  refine ⟨𝒪, 𝒪₁, 𝒪₂, hmax₁, hmax₂, h𝒪_car, fun v hv_split ↦ ?_⟩
  by_cases hv : v ∈ S
  · refine ⟨φS v hv, fun x ↦ ?_⟩
    rw [h𝒪_loc v, Subring.mem_inf, hφS v hv, h𝒪₂_in v hv]
    set u : (New.LocField v)ˣ := New.uniformizer v ^ e v
    have hu_val : Valued.v (u : New.LocField v) = WithZero.exp (-(e v : ℤ)) := by
      simp [u, New.v_uniformizer, ← WithZero.exp_nsmul]
    have hu_int : (u : New.LocField v) ∈ New.LocInt v := by
      rw [New.mem_LocInt, hu_val, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
    constructor
    · rintro ⟨⟨M, hM⟩, ⟨M₂, hM₂⟩⟩
      refine ⟨M, ?_, ?_⟩
      · simpa using hM.symm
      · rw [mem_idealMap_LocInt_iff]
        have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) (New.LocField v) ↦ A 1 0) (hM.symm.trans hM₂)
        simp only [Units.val_one, one_mul, Units.inv_eq_val_inv, inv_one, mul_one,
          Matrix.map_apply, gS] at h10
        have h10' : ((M 1 0 : New.LocInt v) : New.LocField v) =
            (u : New.LocField v) * ((M₂ 1 0 : New.LocInt v) : New.LocField v) := by
          simpa [TauCeti.diagGL_coe, Matrix.mul_apply, Fin.sum_univ_two, ← map_inv, u] using h10
        rw [h10', Valuation.map_mul, hu_val]
        exact mul_le_of_le_one_right bot_le (New.mem_LocInt.mp (M₂ 1 0).property)
    · rintro ⟨M, hM, hM10⟩
      refine ⟨⟨M, by simpa using hM.symm⟩, ?_⟩
      have hM10_val : Valued.v ((M 1 0 : New.LocInt v) : New.LocField v) ≤ WithZero.exp (-(e v : ℤ)) :=
        (mem_idealMap_LocInt_iff 𝔫 v (M 1 0)).mp hM10
      let N : Matrix (Fin 2) (Fin 2) (New.LocField v) :=
        (gS v hv)⁻¹.val * M.map (algebraMap (New.LocInt v) (New.LocField v)) * (gS v hv).val
      have hN_int (i j : Fin 2) : N i j ∈ New.LocInt v := by
        have hN_entry : N i j =
            ((![(1 : (New.LocField v)ˣ), u]⁻¹ i : (New.LocField v)ˣ) : New.LocField v) *
              ((M i j : New.LocInt v) : New.LocField v) *
              ((![(1 : (New.LocField v)ˣ), u] j : (New.LocField v)ˣ) : New.LocField v) := by
          simp [N, gS, u, ← map_inv, TauCeti.diagGL_coe]
        rw [hN_entry]
        fin_cases i <;> fin_cases j
        · simp [(M 0 0).property]
        · rw [New.mem_LocInt]
          simpa [Valuation.map_mul] using
            mul_le_one' (New.mem_LocInt.mp (M 0 1).property) (New.mem_LocInt.mp hu_int)
        · rw [New.mem_LocInt]
          simpa [Valuation.map_mul, hu_val, ← WithZero.exp_neg, neg_neg] using
            (mul_le_mul' le_rfl hM10_val).trans_eq (by rw [← WithZero.exp_add]; simp)
        · rw [mul_assoc, mul_left_comm, ← Units.val_mul, Pi.inv_apply, inv_mul_cancel,
            Units.val_one, mul_one]
          exact (M _ _).property
      refine ⟨Matrix.of fun i j ↦ ⟨N i j, hN_int i j⟩, ?_⟩
      have hN_map : (Matrix.of fun i j ↦ (⟨N i j, hN_int i j⟩ : New.LocInt v)).map
          (algebraMap (New.LocInt v) (New.LocField v)) = N := by
        ext i j; rfl
      rw [hN_map, ← hM]
      simp [N, mul_assoc, Units.inv_eq_val_inv]
  · obtain ⟨φ, hφ⟩ := D.localOrder_maximal_eq_matrixInt hmax₁ v hv_split
    refine ⟨φ, fun x ↦ ?_⟩
    rw [h𝒪_loc v, h𝒪₂_out v hv, inf_idem, hφ]
    have he0 : e v = 0 := by
      by_contra hne
      exact hv ((hv_mem_S v).mpr ((Associates.count_ne_zero_iff_dvd h𝔫 v.irreducible).mp hne))
    constructor
    · rintro ⟨M, hM⟩
      refine ⟨M, by simpa using hM.symm, ?_⟩
      rw [mem_idealMap_LocInt_iff, show (Associates.mk v.asIdeal).count (Associates.mk 𝔫.1).factors = 0 from he0]
      simpa using New.mem_LocInt.mp (M 1 0).property
    · rintro ⟨M, hM, _⟩
      exact ⟨M, by simpa using hM.symm⟩

end Lib.HilbertGalois
