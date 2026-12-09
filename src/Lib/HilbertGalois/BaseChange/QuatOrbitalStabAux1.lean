module

public import Lib.Adelic.Adeles.IdeleModulus
public import Lib.HilbertGalois.Interface.QuaternionDefs
import Lib.HilbertGalois.BaseChange.QuatAdelicTopology
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Auxiliary compactness and Dirichlet unit bounds for `QuatOrbitalStab`

Provides `stabAux_exists_compact_superset_adelicOrderUnits`,
`stabAux_finIdeleAbs_le_one_of_mem_Ô`, and `stabAux_exists_sq_unit_mul_infPlace_le`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section QuatOrbitalStabAux1

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma stabAux_exists_compact_superset_adelicOrderUnits (D : QuatAlg F) (𝒪 : D.QuatOrder) :
    ∃ C : Set D.QuatAdelic, IsCompact C ∧ (D.adelicOrderUnits 𝒪 : Set D.QuatAdelic) ⊆ C := by
  classical
  let : ContinuousSMul (New.𝔸f F) D.AdelicRing := continuousSMul_quatAdelicRing D
  obtain ⟨s, hs_mem, hs_gen⟩ := 𝒪.exists_fg
  let coord : s × Fin 4 → New.𝔸f F := fun ⟨y, i⟩ ↦ match i with
    | 0 => algebraMap F (New.𝔸f F) y.1.re | 1 => algebraMap F (New.𝔸f F) y.1.imI
    | 2 => algebraMap F (New.𝔸f F) y.1.imJ | 3 => algebraMap F (New.𝔸f F) y.1.imK
  obtain ⟨M, hM, hM_mem⟩ := New.exists_forall_mul_mem_Ô coord
  have hM_local (v : New.FinPlace F) (z : D.atFinPlace v) (hz : z ∈ D.localOrder 𝒪 v) :
      Valued.v ((M : New.LocField v) * z.re) ≤ 1 ∧ Valued.v ((M : New.LocField v) * z.imI) ≤ 1 ∧
      Valued.v ((M : New.LocField v) * z.imJ) ≤ 1 ∧ Valued.v ((M : New.LocField v) * z.imK) ≤ 1 := by
    let φ := algebraMap F (New.LocField v)
    let Av : AddSubgroup (D.atFinPlace v) :=
      { carrier := {x | ∃ c : s → New.LocInt v, x = ∑ y : s, (c y : New.LocField v) • quatMap φ y.1}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩
        neg_mem' := by rintro _ ⟨c, rfl⟩; exact ⟨-c, by simp [Finset.sum_neg_distrib]⟩ }
    have hsmul (r : New.LocInt v) {x : D.atFinPlace v} : x ∈ Av → (r : New.LocField v) • x ∈ Av := by
      rintro ⟨c, rfl⟩; exact ⟨fun y ↦ r * c y, by rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Subring.coe_mul, smul_smul]⟩
    have hq_mem (q : D.Carrier) (hq : q ∈ 𝒪.carrier) : quatMap φ q ∈ Av := by
      obtain ⟨c, hc⟩ := hs_gen q hq
      refine ⟨fun y ↦ ⟨φ (c y : F), New.mem_LocInt.mpr (by rw [New.v_algebraMap_eq_intValuation]; exact intValuation_le_one v (c y))⟩, ?_⟩
      conv_lhs => rw [hc]
      rw [map_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_; ext <;> simp [φ, quatMap, Algebra.smul_def]
    let Sv : Subring (D.atFinPlace v) :=
      { Av with
        one_mem' := by simpa using hq_mem 1 𝒪.carrier.one_mem
        mul_mem' := by
          rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; rw [Finset.sum_mul]; refine Av.sum_mem fun y₁ _ ↦ ?_; rw [Finset.mul_sum]; refine Av.sum_mem fun y₂ _ ↦ ?_
          rw [show ((c₁ y₁ : New.LocField v) • quatMap φ y₁.1) * ((c₂ y₂ : New.LocField v) • quatMap φ y₂.1) =
            ((c₁ y₁ * c₂ y₂ : New.LocInt v) : New.LocField v) • quatMap φ (y₁.1 * y₂.1) by rw [smul_mul_assoc, mul_smul_comm, smul_smul, Subring.coe_mul, map_mul]]
          exact hsmul _ (hq_mem _ (𝒪.carrier.mul_mem (hs_mem y₁.1 y₁.2) (hs_mem y₂.1 y₂.2))) }
    have hle : D.localOrder 𝒪 v ≤ Sv := Subring.closure_le.mpr (Set.union_subset
      (by rintro _ ⟨r, rfl⟩
          have hr1 : algebraMap (New.LocField v) (D.atFinPlace v) (r : New.LocField v) = (r : New.LocField v) • (1 : D.atFinPlace v) :=
            Algebra.algebraMap_eq_smul_one _
          change algebraMap (New.LocField v) (D.atFinPlace v) (r : New.LocField v) ∈ Av
          rw [hr1]; exact hsmul r (by simpa using hq_mem 1 𝒪.carrier.one_mem))
      (by rintro _ ⟨q, hq, rfl⟩; exact hq_mem q hq))
    obtain ⟨c, hc⟩ := hle hz
    have hcoord_mem (f : s → New.LocField v) (hf : ∀ y : s, (M : New.LocField v) * f y ∈ New.LocInt v) :
        Valued.v ((M : New.LocField v) * ∑ y : s, (c y : New.LocField v) * f y) ≤ 1 := by
      rw [Finset.mul_sum]; refine New.mem_LocInt.mp ((New.LocInt v).sum_mem fun y _ ↦ ?_)
      rw [show (M : New.LocField v) * ((c y : New.LocField v) * f y) = (c y : New.LocField v) * ((M : New.LocField v) * f y) by ring]
      exact mul_mem (c y).prop (hf y)
    have hsum_re (f : s → D.atFinPlace v) : (∑ y : s, f y).re = ∑ y : s, (f y).re :=
      Finset.univ.induction_on (by simp) fun a t ha ih ↦ by simp [ha, ih]
    have hsum_imI (f : s → D.atFinPlace v) : (∑ y : s, f y).imI = ∑ y : s, (f y).imI :=
      Finset.univ.induction_on (by simp) fun a t ha ih ↦ by simp [ha, ih]
    have hsum_imJ (f : s → D.atFinPlace v) : (∑ y : s, f y).imJ = ∑ y : s, (f y).imJ :=
      Finset.univ.induction_on (by simp) fun a t ha ih ↦ by simp [ha, ih]
    have hsum_imK (f : s → D.atFinPlace v) : (∑ y : s, f y).imK = ∑ y : s, (f y).imK :=
      Finset.univ.induction_on (by simp) fun a t ha ih ↦ by simp [ha, ih]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hc, hsum_re]; exact hcoord_mem _ fun y ↦ New.mem_LocInt.mpr (New.mem_Ô.mp (hM_mem (y, 0)) v)
    · rw [hc, hsum_imI]; exact hcoord_mem _ fun y ↦ New.mem_LocInt.mpr (New.mem_Ô.mp (hM_mem (y, 1)) v)
    · rw [hc, hsum_imJ]; exact hcoord_mem _ fun y ↦ New.mem_LocInt.mpr (New.mem_Ô.mp (hM_mem (y, 2)) v)
    · rw [hc, hsum_imK]; exact hcoord_mem _ fun y ↦ New.mem_LocInt.mpr (New.mem_Ô.mp (hM_mem (y, 3)) v)
  let e := QuaternionAlgebra.equivTuple (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b)
  let Λ₀ : Set D.AdelicRing := e.symm '' (Set.univ.pi fun _ ↦ (New.Ô F : Set (New.𝔸f F)))
  have he_symm : Continuous e.symm := continuous_induced_rng.mpr (by
    change Continuous fun x : Fin 4 → New.𝔸f F ↦ e (e.symm x); simp only [Equiv.apply_symm_apply]; exact continuous_id)
  let c : (New.𝔸f F)ˣ := (New.isUnit_natCast_finAdele hM).unit
  let T : Set D.AdelicRing := (fun x : D.AdelicRing ↦ ((c⁻¹ : (New.𝔸f F)ˣ) : New.𝔸f F) • x) '' Λ₀
  have hT : IsCompact T := ((isCompact_univ_pi fun _ ↦ New.isCompact_Ô).image he_symm).image (continuous_const_smul _)
  refine ⟨_, isCompact_quatAdelic_setOf D hT hT one_ne_zero, fun u hu ↦ ?_⟩
  have hmem (x : D.AdelicRing) (hx : ∀ v, quatMap (New.evalAt v) x ∈ D.localOrder 𝒪 v) : x ∈ T := by
    refine ⟨(c : New.𝔸f F) • x, ⟨e ((c : New.𝔸f F) • x), ?_, e.symm_apply_apply _⟩, ?_⟩
    · intro i _; fin_cases i <;> simp only [e, QuaternionAlgebra.equivTuple_apply, QuaternionAlgebra.re_smul,
        QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, SetLike.mem_coe, New.mem_Ô] <;> intro v
      · exact (hM_local v _ (hx v)).1
      · exact (hM_local v _ (hx v)).2.1
      · exact (hM_local v _ (hx v)).2.2.1
      · exact (hM_local v _ (hx v)).2.2.2
    · change ((c⁻¹ : (New.𝔸f F)ˣ) : New.𝔸f F) • ((c : (New.𝔸f F)ˣ) : New.𝔸f F) • x = x
      rw [← smul_assoc, smul_eq_mul, Units.inv_mul, one_smul]
  exact ⟨by simpa using hmem u fun v ↦ (hu v).1, hmem (u⁻¹ : D.QuatAdelic) fun v ↦ (hu v).2⟩

omit [NumberField.IsTotallyReal F] in
lemma stabAux_finIdeleAbs_le_one_of_mem_Ô {x : (New.𝔸f F)ˣ} (hx : x.val ∈ New.Ô F) :
    New.finIdeleAbs x ≤ 1 := by
  rw [New.finIdeleAbs_apply]
  have hnorm_le (w : New.FinPlace F) : ‖x.val w‖ ≤ 1 := by
    have hne : x.val w ≠ 0 := (New.idele_inv_apply_and_ne_zero w x).2
    rw [New.norm_locField_eq_q_zpow hne]
    have hv : Valued.v (x.val w) ≤ 1 := New.mem_Ô.mp hx w
    have hlog : (Valued.v (x.val w)).log ≤ 0 := by
      have hv0 : Valued.v (x.val w) ≠ 0 := by simp [hne]
      rwa [← WithZero.exp_log hv0, ← WithZero.exp_zero, WithZero.exp_le_exp] at hv
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast w.one_le_q) hlog
  have hsupp : (Function.mulSupport fun w : New.FinPlace F ↦ ‖x.val w‖).Finite := by
    refine (New.finite_setOf_valued_val_ne_one x).subset fun w hw ↦ ?_
    simp only [Set.mem_ofPred_eq, ne_eq]
    intro hv1
    apply hw
    simp [New.norm_locField_eq_q_zpow (New.idele_inv_apply_and_ne_zero w x).2, hv1]
  rw [finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦ hsupp.mem_toFinset.mpr hw]
  simpa using Finset.prod_le_prod₀ (fun w _ ↦ norm_nonneg _) (fun w _ ↦ hnorm_le w)

lemma stabAux_exists_sq_unit_mul_infPlace_le (C : ℝ) (_hC : 0 < C) :
    ∃ R : ℝ, 0 < R ∧ ∀ y : Fˣ, |((Algebra.norm ℚ (y : F) : ℚ) : ℝ)| ≤ C →
      ∃ u : (𝓞 F)ˣ, ∀ w : InfinitePlace F, w ((u : F) ^ 2 * (y : F)) ≤ R := by
  open NumberField.Units in
  let w₀ := dirichletUnitTheorem.w₀ (K := F)
  let b : Fin (Units.rank F) → dirichletUnitTheorem.logSpace F :=
    fun i ↦ logEmbedding F (Additive.ofMul (fundSystem F i))
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range b) := by
    rw [← dirichletUnitTheorem.unitLattice_span_eq_top F, Submodule.span_le]
    rintro z hz
    have hz_mem : (⟨z, hz⟩ : unitLattice F) ∈ Submodule.span ℤ (Set.range (basisUnitLattice F)) := by
      rw [(basisUnitLattice F).span_eq]; trivial
    have hmap := Submodule.mem_map_of_mem (f := (unitLattice F).subtype.restrictScalars ℤ) hz_mem
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    have hrng : (unitLattice F).subtype ∘ basisUnitLattice F = b := by
      funext i; exact (logEmbedding_fundSystem F i).symm
    have hle : Submodule.span ℤ (Set.range b) ≤ (Submodule.span ℝ (Set.range b)).restrictScalars ℤ :=
      Submodule.span_le.mpr fun x hx ↦ Submodule.subset_span hx
    exact hle (hrng ▸ hmap)
  let B_log := basisOfTopLeSpanOfCardEqFinrank b hspan (by rw [Fintype.card_fin, Units.finrank_eq_rank])
  let B₀ : ℝ := ∑ i : Fin (Units.rank F), 2 * ‖b i‖
  let R_log : ℝ := max B₀ (Real.log C + Fintype.card (InfinitePlace F) * B₀)
  refine ⟨Real.exp R_log, Real.exp_pos R_log, fun y hy_norm ↦ ?_⟩
  let v : dirichletUnitTheorem.logSpace F := fun w ↦ Real.log (w.1 (y : F))
  let m : Fin (Units.rank F) → ℤ := fun i ↦ Int.floor (-B_log.repr v i / 2)
  let u : (𝓞 F)ˣ := ∏ i : Fin (Units.rank F), (fundSystem F i) ^ (m i)
  refine ⟨u, fun w ↦ ?_⟩
  have h_diff_bound (w' : {w' : InfinitePlace F // w' ≠ w₀}) :
      |Real.log (w'.1 ((u : F) ^ 2 * (y : F)))| ≤ B₀ := by
    have h_u2 : logEmbedding F (Additive.ofMul (u ^ 2)) = ∑ i, (2 * (m i : ℝ)) • b i := by
      rw [sq, ofMul_mul, map_add, ← two_smul ℝ]
      simp only [u, ofMul_prod, ofMul_zpow, map_sum, map_zsmul, b, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, mul_comm]
    have h_eq : Real.log (w'.1 ((u : F) ^ 2 * (y : F))) =
        (v + logEmbedding F (Additive.ofMul (u ^ 2))) w' := by
      rw [Pi.add_apply, dirichletUnitTheorem.logEmbedding_component, IsTotallyReal.mult_eq,
        Nat.cast_one, one_mul, add_comm, map_mul,
        Real.log_mul (InfinitePlace.pos_iff.mpr (by simp)).ne' (InfinitePlace.pos_iff.mpr y.ne_zero).ne']
      rfl
    have hv_sum : v = ∑ i, (B_log.repr v i) • b i := by
      simpa [B_log, coe_basisOfTopLeSpanOfCardEqFinrank] using (B_log.sum_repr v).symm
    have hsum_add : v + logEmbedding F (Additive.ofMul (u ^ 2)) =
        ∑ i, (B_log.repr v i + 2 * (m i : ℝ)) • b i := by
      conv_lhs => rw [hv_sum, h_u2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (add_smul _ _ _).symm
    have hnorm : ‖∑ i, (B_log.repr v i + 2 * (m i : ℝ)) • b i‖ ≤ B₀ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hm1 : (m i : ℝ) ≤ -B_log.repr v i / 2 := Int.floor_le _
      have hm2 : -B_log.repr v i / 2 < (m i : ℝ) + 1 := Int.lt_floor_add_one _
      rw [abs_le]; constructor <;> linarith
    rw [h_eq, hsum_add]
    exact (norm_le_pi_norm _ w').trans hnorm
  have hlog_le : Real.log (w ((u : F) ^ 2 * (y : F))) ≤ R_log := by
    by_cases hw : w = w₀
    · subst hw
      have hprod : ∏ w' : InfinitePlace F, w' ((u : F) ^ 2 * (y : F)) =
          |((Algebra.norm ℚ ((u : F) ^ 2 * (y : F)) : ℚ) : ℝ)| := by
        rw [← Rat.cast_abs]
        simpa only [IsTotallyReal.mult_eq, pow_one] using
          InfinitePlace.prod_eq_abs_norm ((u : F) ^ 2 * (y : F))
      have hsum : ∑ w' : InfinitePlace F, Real.log (w' ((u : F) ^ 2 * (y : F))) =
          Real.log |((Algebra.norm ℚ ((u : F) ^ 2 * (y : F)) : ℚ) : ℝ)| := by
        rw [← Real.log_prod (fun w' _ ↦ (InfinitePlace.pos_iff.mpr (by simp [y.ne_zero])).ne'), hprod]
      have hu_norm : (Algebra.norm ℚ ((u : F) ^ 2) : ℚ) = 1 := by
        have hu1 : IsUnit (Algebra.norm ℤ (u : 𝓞 F)) := u.isUnit.map (Algebra.norm ℤ)
        have hsq : Algebra.norm ℤ (u : 𝓞 F) ^ 2 = 1 := by
          rcases Int.isUnit_iff.mp hu1 with h | h <;> simp [h]
        have hq : (Algebra.norm ℚ ((u : F) ^ 2) : ℚ) = ((Algebra.norm ℤ (u : 𝓞 F) : ℚ) ^ 2) := by
          rw [map_pow, Algebra.coe_norm_int]
        rw [hq, ← Int.cast_pow, hsq, Int.cast_one]
      have hnorm_eq : |((Algebra.norm ℚ ((u : F) ^ 2 * (y : F)) : ℚ) : ℝ)| =
          |((Algebra.norm ℚ (y : F) : ℚ) : ℝ)| := by rw [map_mul, hu_norm, one_mul]
      rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hsum
      have hlog_norm : Real.log |((Algebra.norm ℚ (y : F) : ℚ) : ℝ)| ≤ Real.log C :=
        Real.log_le_log (abs_pos.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr y.ne_zero))) hy_norm
      have hsum_neg : -∑ w' : {w' : InfinitePlace F // w' ≠ w₀}, Real.log (w'.1 ((u : F) ^ 2 * (y : F))) ≤
          Fintype.card (InfinitePlace F) * B₀ := by
        rw [← Finset.sum_neg_distrib]
        refine (Finset.sum_le_sum fun w' _ ↦ neg_le_abs _ |>.trans (h_diff_bound w')).trans ?_
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Fintype.card_subtype_le _)
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg two_pos.le (norm_nonneg _))
      have h_eq0 : Real.log (w₀ ((u : F) ^ 2 * (y : F))) =
          Real.log |((Algebra.norm ℚ (y : F) : ℚ) : ℝ)| +
          (-∑ w' : {w' : InfinitePlace F // w' ≠ w₀}, Real.log (w'.1 ((u : F) ^ 2 * (y : F)))) := by
        rw [← hnorm_eq, ← hsum]; ring
      rw [h_eq0]
      exact (add_le_add hlog_norm hsum_neg).trans (le_max_right _ _)
    · exact ((le_abs_self _).trans (h_diff_bound ⟨w, hw⟩)).trans (le_max_left _ _)
  exact (Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr (by simp [y.ne_zero]))).mp hlog_le

end QuatOrbitalStabAux1
end Lib.HilbertGalois.BaseChange
