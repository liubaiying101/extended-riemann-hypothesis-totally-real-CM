module

public import Lib.HilbertGalois.Carayol.CarayolAdelicOrder
public import Lib.HilbertGalois.Carayol.CarayolSplitMatIso
public import Lib.HilbertGalois.Interface.QuaternionJL
import Lib.HilbertGalois.Carayol.CarayolBergmanWoodsHoleEllipticDual
import Lib.HilbertGalois.Carayol.CarayolQuatFundSetAux
import Mathlib.Algebra.Order.Star.Int
import TauCeti.RingTheory.Valuation.Basic

/-!
# Carayol CM Realization Helpers (Part 3): Maximal Orders & Split Matrix Iso

`localOrder_eq_mat_of_isMaximalCompactAt` and `carayolSplitMatIso_localOrder_iff`:
from `K ≤ D.adelicOrderUnits 𝒪` and `IsMaximalCompactAt D K v φ`, deduces
`D.localOrder 𝒪 v = φ⁻¹(M₂(LocInt v))` and `localCarayolOrder 𝒪 d w = (carayolSplitMatIso)⁻¹(M₂(LocInt w))`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix
open scoped NumberField Matrix Quaternion

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section MaximalOrderAndMatIso

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma elemMat_mem_localOrder_of_isMaximalCompactAt {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {K : Subgroup D.QuatAdelic} (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    {v : New.FinPlace F} {φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)}
    (hmax : IsMaximalCompactAt D K v φ) (p q : Fin 2) :
    φ.symm (Matrix.of fun r c : Fin 2 ↦ if r = p ∧ c = q then (1 : New.LocField v) else 0) ∈
      D.localOrder 𝒪 v := by
  have hev_self (x : (D.atFinPlace v)ˣ) : (D.evalAt v (D.singleQuatUnit v x)).val = x.val :=
    QuaternionAlgebra.ext (by change (1 + New.singleAdele v (x.val.re - 1)) v = x.val.re; simp)
      (by change New.singleAdele v x.val.imI v = x.val.imI; simp)
      (by change New.singleAdele v x.val.imJ v = x.val.imJ; simp)
      (by change New.singleAdele v x.val.imK v = x.val.imK; simp)
  have hGL (M : GL (Fin 2) (New.LocInt v)) :
      φ.symm (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype M).val ∈ D.localOrder 𝒪 v := by
    have hmem : D.singleQuatUnit v (Units.map φ.symm.toMonoidHom
        (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype M)) ∈ D.adelicOrderUnits 𝒪 :=
      hK_le (hmax.1 M)
    have hv := (hmem v).1
    rwa [show ((D.evalAt v _ : (D.atFinPlace v)ˣ) : D.atFinPlace v) = _ from hev_self _] at hv
  have h1 : (1 : D.atFinPlace v) ∈ D.localOrder 𝒪 v := (D.localOrder 𝒪 v).one_mem
  let M_01 : GL (Fin 2) (New.LocInt v) :=
    ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  let M_10 : GL (Fin 2) (New.LocInt v) :=
    ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  let M_swap : GL (Fin 2) (New.LocInt v) :=
    ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  let M_fib : GL (Fin 2) (New.LocInt v) :=
    ⟨!![1, 1; 1, 0], !![0, 1; 1, -1], by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have h01 : φ.symm (Matrix.of fun r c : Fin 2 ↦ if r = 0 ∧ c = 1 then (1 : New.LocField v) else 0) ∈
      D.localOrder 𝒪 v := by
    have heq : (Matrix.of fun r c : Fin 2 ↦ if r = 0 ∧ c = 1 then (1 : New.LocField v) else 0) =
        (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype M_01).val - 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M_01]
    rw [heq, map_sub, map_one]
    exact (D.localOrder 𝒪 v).sub_mem (hGL M_01) h1
  have h10 : φ.symm (Matrix.of fun r c : Fin 2 ↦ if r = 1 ∧ c = 0 then (1 : New.LocField v) else 0) ∈
      D.localOrder 𝒪 v := by
    have heq : (Matrix.of fun r c : Fin 2 ↦ if r = 1 ∧ c = 0 then (1 : New.LocField v) else 0) =
        (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype M_10).val - 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M_10]
    rw [heq, map_sub, map_one]
    exact (D.localOrder 𝒪 v).sub_mem (hGL M_10) h1
  have h00 : φ.symm (Matrix.of fun r c : Fin 2 ↦ if r = 0 ∧ c = 0 then (1 : New.LocField v) else 0) ∈
      D.localOrder 𝒪 v := by
    have heq : (Matrix.of fun r c : Fin 2 ↦ if r = 0 ∧ c = 0 then (1 : New.LocField v) else 0) =
        (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype M_fib).val -
          (Matrix.GeneralLinearGroup.map (New.LocInt v).subtype M_swap).val := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M_fib, M_swap]
    rw [heq, map_sub]
    exact (D.localOrder 𝒪 v).sub_mem (hGL M_fib) (hGL M_swap)
  have h11 : φ.symm (Matrix.of fun r c : Fin 2 ↦ if r = 1 ∧ c = 1 then (1 : New.LocField v) else 0) ∈
      D.localOrder 𝒪 v := by
    have heq : (Matrix.of fun r c : Fin 2 ↦ if r = 1 ∧ c = 1 then (1 : New.LocField v) else 0) =
        1 - (Matrix.of fun r c : Fin 2 ↦ if r = 0 ∧ c = 0 then (1 : New.LocField v) else 0) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [heq, map_sub, map_one]
    exact (D.localOrder 𝒪 v).sub_mem h1 h00
  fin_cases p <;> fin_cases q <;> assumption

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma quatTrd_symm_eq_trace {D : QuatAlg F} {v : New.FinPlace F}
    (φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (M : Matrix (Fin 2) (Fin 2) (New.LocField v)) :
    quatTrd (φ.symm M) = M.trace := by
  have htr : quatTrd (φ.symm M) = quatNrd (1 + φ.symm M) - quatNrd (φ.symm M) - 1 := by
    rcases φ.symm M with ⟨a, b, c, d⟩; simp [quatTrd, quatNrd]; ring
  have hn1 : quatNrd (1 + φ.symm M) = (1 + M).det := by
    rw [← map_one φ.symm, ← map_add]
    exact (quatNrd_algEquiv_mat_gen φ (φ.symm (1 + M))).trans
      (congrArg Matrix.det (φ.apply_symm_apply (1 + M)))
  have hn0 : quatNrd (φ.symm M) = M.det :=
    (quatNrd_algEquiv_mat_gen φ (φ.symm M)).trans
      (congrArg Matrix.det (φ.apply_symm_apply M))
  rw [htr, hn1, hn0, Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp; ring

omit [IsTotallyReal F] [Algebra F New.Ω] in
/-- Under `K ≤ D.adelicOrderUnits 𝒪` and `IsMaximalCompactAt D K v φ`, `D.localOrder 𝒪 v` coincides
with `φ⁻¹(M₂(LocInt v))`. -/
theorem localOrder_eq_mat_of_isMaximalCompactAt {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {K : Subgroup D.QuatAdelic} (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    {v : New.FinPlace F} {φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)}
    (hmax : IsMaximalCompactAt D K v φ) (x : D.atFinPlace v) :
    x ∈ D.localOrder 𝒪 v ↔
      ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt v),
        M.map (algebraMap (New.LocInt v) (New.LocField v)) = φ x := by
  let E_mat (p q : Fin 2) : Matrix (Fin 2) (Fin 2) (New.LocField v) :=
    Matrix.of fun r c ↦ if r = p ∧ c = q then 1 else 0
  have hE (p q : Fin 2) : φ.symm (E_mat p q) ∈ D.localOrder 𝒪 v :=
    elemMat_mem_localOrder_of_isMaximalCompactAt hK_le hmax p q
  constructor
  · intro hx
    obtain ⟨_, M₂, hM₂_pos, hM₂_nrd⟩ := exists_localOrder_bounds 𝒪
    have hent (i j : Fin 2) : φ x i j ∈ New.LocInt v := by
      rw [New.mem_LocInt]
      by_contra! hgt
      have hvM_ne : Valued.v (M₂ : New.LocField v) ≠ 0 :=
        (Valuation.ne_zero_iff Valued.v).mpr (Nat.cast_ne_zero.mpr hM₂_pos.ne')
      have hvx_ne : Valued.v (φ x i j) ≠ 0 := (lt_trans zero_lt_one hgt).ne'
      obtain ⟨b, hb⟩ := WithZero.ne_zero_iff_exists.mp hvM_ne
      obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp hvx_ne
      have ha_pos : (0 : ℤ) < Multiplicative.toAdd a := by
        have : (1 : Multiplicative ℤ) < a := by
          rw [← WithZero.coe_one, ← ha] at hgt; exact WithZero.coe_lt_coe.mp hgt
        simpa using Multiplicative.toAdd_lt.mpr this
      let n : ℕ := (Multiplicative.toAdd b).natAbs + 1
      let z₀ : D.atFinPlace v := φ.symm (E_mat 0 i) * x * φ.symm (E_mat j 0)
      have hz₀ : z₀ ∈ D.localOrder 𝒪 v :=
        (D.localOrder 𝒪 v).mul_mem ((D.localOrder 𝒪 v).mul_mem (hE 0 i) hx) (hE j 0)
      have hzn : z₀ ^ n ∈ D.localOrder 𝒪 v := (D.localOrder 𝒪 v).pow_mem hz₀ n
      have hzn_tr : (M₂ : New.LocField v) * quatTrd (z₀ ^ n) ∈ New.LocInt v := by
        have htr_eq : quatTrd (z₀ ^ n) = quatNrd (1 + z₀ ^ n) - quatNrd (z₀ ^ n) - 1 := by
          rcases z₀ ^ n with ⟨_, _, _, _⟩; simp [quatTrd, quatNrd]; ring
        rw [htr_eq, mul_sub, mul_sub, mul_one]
        exact (New.LocInt v).sub_mem ((New.LocInt v).sub_mem
          (hM₂_nrd v (1 + z₀ ^ n) ((D.localOrder 𝒪 v).add_mem (D.localOrder 𝒪 v).one_mem hzn))
          (hM₂_nrd v (z₀ ^ n) hzn))
          (New.mem_LocInt.mpr (Valuation.map_natCast_le_one Valued.v M₂))
      have hφ_z₀ : φ z₀ = (φ x i j) • E_mat 0 0 := by
        simp only [z₀, map_mul, AlgEquiv.apply_symm_apply]
        ext p q; fin_cases p <;> fin_cases q <;>
          simp [E_mat, Matrix.mul_apply]
      have hφ_zn : φ (z₀ ^ n) = (φ x i j ^ n) • E_mat 0 0 := by
        rw [map_pow, hφ_z₀]
        have hpow_E : ∀ m : ℕ, 0 < m → (E_mat 0 0) ^ m = E_mat 0 0 := fun m hm ↦ by
          induction m with
          | zero => simp at hm
          | succ k ih =>
            by_cases hk : k = 0
            · subst hk; simp
            · rw [pow_succ, ih (Nat.pos_of_ne_zero hk)]
              ext p q; fin_cases p <;> fin_cases q <;> simp [E_mat, Matrix.mul_apply]
        rw [smul_pow, hpow_E n (Nat.succ_pos _)]
      have htr_val : quatTrd (z₀ ^ n) = φ x i j ^ n := by
        rw [show z₀ ^ n = φ.symm ((φ x i j ^ n) • E_mat 0 0) from by rw [← hφ_zn, AlgEquiv.symm_apply_apply],
          quatTrd_symm_eq_trace]
        simp [E_mat, Matrix.trace]
      rw [htr_val, New.mem_LocInt, map_mul, map_pow, ← hb, ← ha, ← WithZero.coe_pow,
        ← WithZero.coe_mul, ← WithZero.coe_one, WithZero.coe_le_coe] at hzn_tr
      have hsum : (Multiplicative.toAdd b) + (n : ℤ) * (Multiplicative.toAdd a) ≤ 0 := by
        simpa using Multiplicative.toAdd_le.mpr hzn_tr
      have hb_ge : -((Multiplicative.toAdd b).natAbs : ℤ) ≤ Multiplicative.toAdd b :=
        neg_le.mp (Int.le_natAbs.trans (by simp))
      have hn_eq : (n : ℤ) = ((Multiplicative.toAdd b).natAbs : ℤ) + 1 := rfl
      nlinarith
    refine ⟨Matrix.of fun i j ↦ ⟨φ x i j, hent i j⟩, ?_⟩
    ext i j; simp
  · rintro ⟨M, hM⟩
    have hx : x = ∑ p : Fin 2, ∑ q : Fin 2,
        (algebraMap (New.LocInt v) (D.atFinPlace v) (M p q)) * φ.symm (E_mat p q) := by
      apply φ.injective
      rw [← hM, map_sum]
      simp_rw [map_sum, map_mul, AlgEquiv.apply_symm_apply,
        IsScalarTower.algebraMap_apply (New.LocInt v) (New.LocField v) (D.atFinPlace v),
        φ.commutes]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E_mat, Matrix.algebraMap_eq_diagonal, Fin.sum_univ_two]
    rw [hx]
    refine (D.localOrder 𝒪 v).sum_mem fun p _ ↦ (D.localOrder 𝒪 v).sum_mem fun q _ ↦ ?_
    exact (D.localOrder 𝒪 v).mul_mem (Subring.subset_closure (Or.inl ⟨M p q, rfl⟩)) (hE p q)

lemma carayolLocalQuatIncl_mem_localOrder {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] (w : New.FinPlace (cmCompositum F d)) {y : D.atFinPlace (w.below F)}
    (hy : y ∈ D.localOrder 𝒪 (w.below F)) :
    carayolLocalQuatIncl D d w y ∈ localCarayolOrder 𝒪 d w := by
  let E := cmCompositum F d
  let v := w.below F
  let S_gen := Set.range (algebraMap (New.LocField v) (D.atFinPlace v) ∘
      algebraMap (New.LocInt v) (New.LocField v)) ∪
    (quatMap (algebraMap F (New.LocField v)) '' (𝒪.carrier : Set D.Carrier))
  change y ∈ Subring.closure S_gen at hy
  induction hy using Subring.closure_induction with
  | mem y hy_gen =>
    rcases hy_gen with ⟨c, rfl⟩ | ⟨q, hq, rfl⟩
    · have hc_val : Valued.v (carayolLocFieldIncl d w (algebraMap (New.LocInt v) (New.LocField v) c)) ≤ 1 := by
        obtain ⟨r, hr0, hr⟩ := New.exists_v_locMap_eq_pow (algebraMap F E) (rfl : w.below F = v)
        rw [carayolLocFieldIncl, hr]
        exact pow_le_one₀ zero_le (New.mem_LocInt.mp c.2)
      let c_w : New.LocInt w := ⟨carayolLocFieldIncl d w c.val, New.mem_LocInt.mpr hc_val⟩
      have heq : carayolLocalQuatIncl D d w (algebraMap (New.LocField v) (D.atFinPlace v) c.val) =
          (algebraMap (New.LocField w) (carayolLocalAlg D E w) ∘
            algebraMap (New.LocInt w) (New.LocField w)) c_w :=
        QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)
      change carayolLocalQuatIncl D d w (algebraMap (New.LocField v) (D.atFinPlace v) c.val) ∈
        localCarayolOrder 𝒪 d w
      rw [heq]; exact Subring.subset_closure (Or.inl ⟨c_w, rfl⟩)
    · let q_E : carayolAlg D E := quatMap (algebraMap F E) q
      have hq_E : q_E ∈ carayolOrder 𝒪 d := Subring.subset_closure (Or.inr ⟨q, hq, rfl⟩)
      have heq : carayolLocalQuatIncl D d w (quatMap (algebraMap F (New.LocField v)) q) =
          (carayolEvalAtE D E w).comp (carayolDiagEmbE D E) q_E := by
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> exact carayolLocFieldIncl_algebraMap d w _
      rw [heq]; exact Subring.subset_closure (Or.inr ⟨q_E, hq_E, rfl⟩)
  | one => rw [map_one]; exact (localCarayolOrder 𝒪 d w).one_mem
  | mul a b _ _ ha hb => rw [map_mul]; exact (localCarayolOrder 𝒪 d w).mul_mem ha hb
  | zero => rw [map_zero]; exact (localCarayolOrder 𝒪 d w).zero_mem
  | add a b _ _ ha hb => rw [map_add]; exact (localCarayolOrder 𝒪 d w).add_mem ha hb
  | neg a _ ha => rw [map_neg]; exact (localCarayolOrder 𝒪 d w).neg_mem ha

/-- `carayolSplitMatIso` identifies `localCarayolOrder 𝒪 d w` with `M₂(LocInt w)` at any place
`w` whose `F`-projection satisfies `K ≤ D.adelicOrderUnits 𝒪` and `IsMaximalCompactAt`. -/
theorem carayolSplitMatIso_localOrder_iff {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] {K : Subgroup D.QuatAdelic} (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    {w : New.FinPlace (cmCompositum F d)}
    {φ : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))}
    (hmax : IsMaximalCompactAt D K (w.below F) φ) (x : carayolLocalAlg D (cmCompositum F d) w) :
    x ∈ localCarayolOrder 𝒪 d w ↔
      ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ x i j ∈ New.LocInt w := by
  let E := cmCompositum F d
  let v := w.below F
  constructor
  · intro hx
    induction hx using Subring.closure_induction with
    | mem z hz =>
      intro i j
      rcases hz with ⟨c, rfl⟩ | ⟨q_E, hq_E, rfl⟩
      · have hcomm : carayolSplitMatIso (F := F) (D := D) d w φ
            (algebraMap (New.LocField w) (carayolLocalAlg D E w) c.val) =
            (c.val) • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) := by
          rw [(carayolSplitMatIso d w φ).commutes, Algebra.algebraMap_eq_smul_one]
        change carayolSplitMatIso (F := F) (D := D) d w φ
          (algebraMap (New.LocField w) (carayolLocalAlg D E w) c.val) i j ∈ New.LocInt w
        rw [hcomm]; fin_cases i <;> fin_cases j <;> simp [c.2, (New.LocInt w).zero_mem]
      · revert i j
        induction hq_E using Subring.closure_induction with
        | mem y hy =>
          intro i j
          rcases hy with ⟨r, rfl⟩ | ⟨q, hq, rfl⟩
          · have heq : ((carayolEvalAtE D E w).comp (carayolDiagEmbE D E))
                (⟨(r : E), 0, 0, 0⟩ : carayolAlg D E) =
                algebraMap (New.LocField w) (carayolLocalAlg D E w)
                  (algebraMap E (New.LocField w) r.val) := rfl
            rw [congrArg (fun z ↦ carayolSplitMatIso d w φ z i j) heq,
              (carayolSplitMatIso d w φ).commutes, Algebra.algebraMap_eq_smul_one]
            have hr_int : algebraMap E (New.LocField w) r.val ∈ New.LocInt w :=
              New.mem_LocInt.mpr (New.mem_Ô.mp (New.coe_mem_Ô r) w)
            fin_cases i <;> fin_cases j <;> simp [hr_int, (New.LocInt w).zero_mem]
          · have hq_loc : quatMap (algebraMap F (New.LocField v)) q ∈ D.localOrder 𝒪 v :=
              Subring.subset_closure (Or.inr ⟨q, hq, rfl⟩)
            obtain ⟨M, hM⟩ := (localOrder_eq_mat_of_isMaximalCompactAt hK_le hmax _).mp hq_loc
            have heq : ((carayolEvalAtE D E w).comp (carayolDiagEmbE D E))
                (quatMap (algebraMap F E) q) =
                carayolLocalQuatIncl D d w (quatMap (algebraMap F (New.LocField v)) q) := by
              refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
                exact (carayolLocFieldIncl_algebraMap d w _).symm
            rw [congrArg (fun z ↦ carayolSplitMatIso d w φ z i j) heq,
              carayolSplitMatIso_localQuatIncl, ← hM, Matrix.map_map]
            obtain ⟨r, hr0, hr⟩ := New.exists_v_locMap_eq_pow (algebraMap F E) (rfl : w.below F = v)
            rw [New.mem_LocInt]
            change Valued.v (carayolLocFieldIncl d w ((M i j).val)) ≤ 1
            rw [carayolLocFieldIncl, hr]
            exact pow_le_one₀ zero_le (New.mem_LocInt.mp (M i j).2)
        | one => intro i j; simp; fin_cases i <;> fin_cases j <;> simp [(New.LocInt w).one_mem, (New.LocInt w).zero_mem]
        | mul a b _ _ ha hb =>
          intro i j; simp only [map_mul, Matrix.mul_apply]
          exact (New.LocInt w).toSubring.sum_mem fun k _ ↦ (New.LocInt w).toSubring.mul_mem (ha i k) (hb k j)
        | zero => intro i j; simp [(New.LocInt w).zero_mem]
        | add a b _ _ ha hb =>
          intro i j; simp only [map_add]; exact (New.LocInt w).toSubring.add_mem (ha i j) (hb i j)
        | neg a _ ha =>
          intro i j; simp only [map_neg]; exact (New.LocInt w).toSubring.neg_mem (ha i j)
    | one =>
      intro i j; rw [map_one]
      fin_cases i <;> fin_cases j <;> simp [(New.LocInt w).one_mem, (New.LocInt w).zero_mem]
    | mul a b _ _ ha hb =>
      intro i j; rw [map_mul, Matrix.mul_apply]
      exact (New.LocInt w).toSubring.sum_mem fun k _ ↦ (New.LocInt w).toSubring.mul_mem (ha i k) (hb k j)
    | zero => intro i j; rw [map_zero]; exact (New.LocInt w).zero_mem
    | add a b _ _ ha hb => intro i j; rw [map_add]; exact (New.LocInt w).toSubring.add_mem (ha i j) (hb i j)
    | neg a _ ha => intro i j; rw [map_neg]; exact (New.LocInt w).toSubring.neg_mem (ha i j)
  · intro hM
    let M : Matrix (Fin 2) (Fin 2) (New.LocField w) := carayolSplitMatIso d w φ x
    let E_mat (p q : Fin 2) : Matrix (Fin 2) (Fin 2) (New.LocField v) :=
      Matrix.of fun r c ↦ if r = p ∧ c = q then 1 else 0
    have hx_eq : x = ∑ p : Fin 2, ∑ q : Fin 2,
        (M p q) • carayolLocalQuatIncl D d w (φ.symm (E_mat p q)) := by
      apply (carayolSplitMatIso d w φ).injective
      rw [map_sum]; simp_rw [map_sum, map_smul, carayolSplitMatIso_localQuatIncl, AlgEquiv.apply_symm_apply]
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, E_mat, Fin.sum_univ_two]
    rw [hx_eq]
    refine (localCarayolOrder 𝒪 d w).sum_mem fun p _ ↦ (localCarayolOrder 𝒪 d w).sum_mem fun q _ ↦ ?_
    have hE_mem : φ.symm (E_mat p q) ∈ D.localOrder 𝒪 v :=
      elemMat_mem_localOrder_of_isMaximalCompactAt hK_le hmax p q
    have h1 : (M p q) • (1 : carayolLocalAlg D E w) ∈ localCarayolOrder 𝒪 d w := by
      have hsm : (M p q) • (1 : carayolLocalAlg D E w) =
          (algebraMap (New.LocField w) (carayolLocalAlg D E w) ∘
            algebraMap (New.LocInt w) (New.LocField w)) ⟨M p q, hM p q⟩ := by
        rw [Function.comp_apply, Algebra.algebraMap_eq_smul_one]; rfl
      rw [hsm]; exact Subring.subset_closure (Or.inl ⟨⟨M p q, hM p q⟩, rfl⟩)
    rw [← one_mul (carayolLocalQuatIncl D d w _), ← smul_mul_assoc]
    exact (localCarayolOrder 𝒪 d w).mul_mem h1 (carayolLocalQuatIncl_mem_localOrder 𝒪 d w hE_mem)

end MaximalOrderAndMatIso

end Lib.HilbertGalois.Carayol
