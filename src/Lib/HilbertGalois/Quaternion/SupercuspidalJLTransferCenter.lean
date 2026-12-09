module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferAway
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeat
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Central unit matching between `K₀` and `K_indef`

Extracted from `SupercuspidalJLTransferNeatStab` to respect the 400-LOC limit:
`center_evalAt_scalar`, `centerUnitsIn_indefLevel_iff`, and `centerUnits_norm_eq_one`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma center_evalAt_scalar (D : QuatAlg F) (w : New.FinPlace F) (a : Fˣ) :
    D.evalAt w (D.diagEmb (D.centerUnitsHom a)) =
      Units.map (algebraMap (New.LocField w) (D.atFinPlace w)).toMonoidHom
        (Units.map (algebraMap F (New.LocField w)).toMonoidHom a) := by
  have hre : (algebraMap F D.Carrier a.1).re = a.1 := by simp [Algebra.algebraMap_eq_smul_one]
  have him : (algebraMap F D.Carrier a.1).imI = 0 ∧ (algebraMap F D.Carrier a.1).imJ = 0 ∧
      (algebraMap F D.Carrier a.1).imK = 0 := by simp [Algebra.algebraMap_eq_smul_one]
  apply Units.ext; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
  · change ((algebraMap F (New.𝔸f F)) (algebraMap F D.Carrier a.1).re) w = algebraMap F (New.LocField w) a.1
    rw [hre]; exact FiniteAdeleRing.algebraMap_apply (𝓞 F) F a.1 w
  · change ((algebraMap F (New.𝔸f F)) (algebraMap F D.Carrier a.1).imI) w = 0
    rw [him.1, map_zero]; rfl
  · change ((algebraMap F (New.𝔸f F)) (algebraMap F D.Carrier a.1).imJ) w = 0
    rw [him.2.1, map_zero]; rfl
  · change ((algebraMap F (New.𝔸f F)) (algebraMap F D.Carrier a.1).imK) w = 0
    rw [him.2.2, map_zero]; rfl

omit [NumberField.IsTotallyReal F] in
lemma centerUnitsIn_indefLevel_iff (D_inf D_v₀ : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (S : Finset (New.FinPlace F)) {m : ℕ} (K₀ K' : Subgroup D_inf.QuatAdelic)
    (hK₀_le : K₀ ≤ K')
    (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ (φ_inf v₀))
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀)
    (𝒪₀ : D_v₀.QuatOrder) (a : Fˣ) :
    D_inf.centerUnitsHom a ∈ D_inf.centerUnitsIn K₀ ↔
      D_v₀.centerUnitsHom a ∈ D_v₀.centerUnitsIn (indefLevelSubgroup iso 𝒪₀ m) := by
  let a_loc : (New.LocField v₀)ˣ := Units.map (algebraMap F (New.LocField v₀)).toMonoidHom a
  have hsc_inf : Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ (D_inf.diagEmb (D_inf.centerUnitsHom a))) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) a_loc := by
    rw [center_evalAt_scalar]; apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    change φ_inf v₀ (algebraMap (New.LocField v₀) (D_inf.atFinPlace v₀) a_loc.1) i j = _
    rw [AlgEquiv.commutes]
    simp only [Matrix.algebraMap_eq_diagonal, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply]
    rfl
  have hv₀_equiv : Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ (D_inf.diagEmb (D_inf.centerUnitsHom a))) ∈
        New.localCongruence (Fin 2) v₀ m ↔
      D_v₀.evalAt v₀ (D_v₀.diagEmb (D_v₀.centerUnitsHom a)) ∈ divCongruence D_v₀ 𝒪₀ v₀ m := by
    rw [hsc_inf, New.mem_localCongruence]
    constructor
    · rintro ⟨hint, hE⟩
      have ha1 : (a_loc : New.LocField v₀) ∈ New.LocInt v₀ :=
        New.mem_LocInt.mpr ((New.mem_intGL.mp hint).1 0 0)
      have ha2 : (a_loc⁻¹ : (New.LocField v₀)ˣ).1 ∈ New.LocInt v₀ := by
        have h := (New.mem_intGL.mp hint).2 0 0
        rw [← map_inv, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
          Matrix.diagonal_apply_eq] at h
        exact New.mem_LocInt.mpr h
      have hdiv : Valued.v ((a_loc : New.LocField v₀) - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
        simpa [Matrix.GeneralLinearGroup.coe_scalar] using hE 0 0
      refine ⟨⟨Subring.subset_closure (Or.inl ⟨⟨_, ha1⟩, rfl⟩),
        Subring.subset_closure (Or.inl ⟨⟨_, ha2⟩, rfl⟩)⟩, ?_⟩
      let ϖm : New.LocField v₀ := (New.uniformizer v₀ : New.LocField v₀) ^ (m + 1)
      have hϖm_v : Valued.v ϖm = WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
        simp [ϖm, map_pow, New.v_uniformizer, ← WithZero.exp_nsmul]
      have hy_int : ((a_loc : New.LocField v₀) - 1) / ϖm ∈ New.LocInt v₀ := by
        rw [New.mem_LocInt, map_div₀, hϖm_v]; exact div_le_one_of_le₀ hdiv bot_le
      refine ⟨algebraMap (New.LocInt v₀) (D_v₀.atFinPlace v₀) ⟨_, hy_int⟩,
        Subring.subset_closure (Or.inl ⟨⟨_, hy_int⟩,
          (IsScalarTower.algebraMap_apply (New.LocInt v₀) (New.LocField v₀) (D_v₀.atFinPlace v₀) _).symm⟩), ?_⟩
      have hϖm_ne : ϖm ≠ 0 := pow_ne_zero _ (New.uniformizer v₀).ne_zero
      rw [center_evalAt_scalar,
        IsScalarTower.algebraMap_apply (New.LocInt v₀) (New.LocField v₀) (D_v₀.atFinPlace v₀)]
      change algebraMap (New.LocField v₀) (D_v₀.atFinPlace v₀) (a_loc : New.LocField v₀) - 1 =
        algebraMap (New.LocField v₀) (D_v₀.atFinPlace v₀) ϖm *
          algebraMap (New.LocField v₀) (D_v₀.atFinPlace v₀) (((a_loc : New.LocField v₀) - 1) / ϖm)
      rw [← map_one (algebraMap (New.LocField v₀) (D_v₀.atFinPlace v₀)), ← map_sub, ← map_mul,
        mul_div_cancel₀ _ hϖm_ne]
    · rintro ⟨_, y, hy, hxy⟩
      have ha_loc_eq : (D_v₀.evalAt v₀ (D_v₀.diagEmb (D_v₀.centerUnitsHom a))).1 - 1 =
          ((a_loc : New.LocField v₀) - 1) • (1 : D_v₀.atFinPlace v₀) := by
        rw [center_evalAt_scalar]; ext <;> simp [a_loc, Algebra.algebraMap_eq_smul_one]
      let ϖm : New.LocField v₀ := (New.uniformizer v₀ : New.LocField v₀) ^ (m + 1)
      have hϖm_v : Valued.v ϖm = WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
        simp [ϖm, map_pow, New.v_uniformizer, ← WithZero.exp_nsmul]
      have hϖm_ne : ϖm ≠ 0 := pow_ne_zero _ (New.uniformizer v₀).ne_zero
      have hy_eq : y = (((a_loc : New.LocField v₀) - 1) / ϖm) • (1 : D_v₀.atFinPlace v₀) := by
        have h1 : algebraMap (New.LocField v₀) (D_v₀.atFinPlace v₀) ϖm * y =
            algebraMap (New.LocField v₀) (D_v₀.atFinPlace v₀) ϖm *
              ((((a_loc : New.LocField v₀) - 1) / ϖm) • (1 : D_v₀.atFinPlace v₀)) := by
          rw [← hxy, ha_loc_eq, ← Algebra.smul_def, smul_smul, mul_div_cancel₀ _ hϖm_ne]
        have h2 := congrArg (algebraMap (New.LocField v₀) (D_v₀.atFinPlace v₀) ϖm⁻¹ * ·) h1
        simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hϖm_ne, map_one, one_mul] using h2
      have hnrd_y := (localOrder_trd_nrd_mem_LocInt D_v₀ 𝒪₀ v₀ hy).2
      rw [hy_eq, New.mem_LocInt] at hnrd_y
      have hsq_le : Valued.v (((a_loc : New.LocField v₀) - 1) / ϖm) ^ 2 ≤ 1 := by
        simpa [quatNrd, sq] using hnrd_y
      have hdiv_le : Valued.v (((a_loc : New.LocField v₀) - 1) / ϖm) ≤ 1 := by
        by_contra! hgt
        exact (not_le.mpr (one_lt_pow₀ hgt two_ne_zero)) hsq_le
      have hdiff_le : Valued.v ((a_loc : New.LocField v₀) - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
        rw [map_div₀, hϖm_v] at hdiv_le
        exact (div_le_one₀ WithZero.exp_pos).mp hdiv_le
      have ha1_le : Valued.v (a_loc : New.LocField v₀) ≤ 1 := by
        rw [show (a_loc : New.LocField v₀) = 1 + ((a_loc : New.LocField v₀) - 1) by ring]
        exact (Valuation.map_add_le_max' _ _ _).trans
          (max_le (by simp) (hdiff_le.trans (WithZero.exp_le_exp.mpr (by omega))))
      have ha2_le : Valued.v ((a_loc⁻¹ : (New.LocField v₀)ˣ) : New.LocField v₀) ≤ 1 := by
        have hv1 : Valued.v (a_loc : New.LocField v₀) = 1 := by
          rw [show (a_loc : New.LocField v₀) = 1 + ((a_loc : New.LocField v₀) - 1) by ring]
          have hlt1 : Valued.v ((a_loc : New.LocField v₀) - 1) < Valued.v (1 : New.LocField v₀) := by
            rw [map_one, ← WithZero.exp_zero]
            exact hdiff_le.trans_lt (WithZero.exp_lt_exp.mpr (by omega))
          exact (Valuation.map_add_eq_of_lt_left _ hlt1).trans (map_one _)
        simp [hv1]
      refine ⟨New.mem_intGL.mpr ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, fun i j ↦ ?_⟩
      · simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply]
        split_ifs <;> [exact New.mem_LocInt.mpr ha1_le; exact zero_mem _]
      · rw [← map_inv]
        simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply]
        split_ifs <;> [exact New.mem_LocInt.mpr ha2_le; exact zero_mem _]
      · simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.sub_apply,
          Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs <;> [exact hdiff_le; simp]
  let p_inf := (quatProductEquiv D_inf v₀ (D_inf.diagEmb (D_inf.centerUnitsHom a))).1
  let p_indef := (quatProductEquiv D_v₀ v₀ (D_v₀.diagEmb (D_v₀.centerUnitsHom a))).1
  have hiso_p : iso.toMulEquiv p_inf = p_indef := by
    apply Subtype.ext; apply Units.ext; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      (apply FiniteAdeleRing.ext F; intro w)
    all_goals
      have hw_eq : D_v₀.evalAt w (iso.toMulEquiv p_inf).1 = D_v₀.evalAt w p_indef.1 := by
        by_cases hw : w = v₀
        · rw [hw]; exact (iso.toMulEquiv p_inf).2.trans p_indef.2.symm
        · apply Units.map_injective (f := (φ_indef w hw).toMonoidHom) (φ_indef w hw).injective
          have hpi : Units.map (φ_inf w).toMonoidHom (D_inf.evalAt w p_inf.1) =
              Matrix.GeneralLinearGroup.scalar (Fin 2)
                (Units.map (algebraMap F (New.LocField w)).toMonoidHom a) := by
            change Units.map (φ_inf w).toMonoidHom
              (D_inf.evalAt w (D_inf.diagEmb (D_inf.centerUnitsHom a) *
                (D_inf.singleQuatUnit v₀ _)⁻¹)) = _
            rw [map_mul, map_inv, evalAt_singleQuatUnit_ne'' D_inf hw, inv_one, mul_one,
              center_evalAt_scalar]
            apply Units.ext; refine Matrix.ext fun i j ↦ ?_
            change φ_inf w (algebraMap (New.LocField w) (D_inf.atFinPlace w) (algebraMap F (New.LocField w) a.1)) i j = _
            rw [AlgEquiv.commutes]
            simp only [Matrix.algebraMap_eq_diagonal, Matrix.GeneralLinearGroup.coe_scalar,
              Matrix.scalar_apply]
            rfl
          have hpd : Units.map (φ_indef w hw).toMonoidHom (D_v₀.evalAt w p_indef.1) =
              Matrix.GeneralLinearGroup.scalar (Fin 2)
                (Units.map (algebraMap F (New.LocField w)).toMonoidHom a) := by
            change Units.map (φ_indef w hw).toMonoidHom
              (D_v₀.evalAt w (D_v₀.diagEmb (D_v₀.centerUnitsHom a) *
                (D_v₀.singleQuatUnit v₀ _)⁻¹)) = _
            rw [map_mul, map_inv, evalAt_singleQuatUnit_ne'' D_v₀ hw, inv_one, mul_one,
              center_evalAt_scalar]
            apply Units.ext; refine Matrix.ext fun i j ↦ ?_
            change φ_indef w hw (algebraMap (New.LocField w) (D_v₀.atFinPlace w) (algebraMap F (New.LocField w) a.1)) i j = _
            rw [AlgEquiv.commutes]
            simp only [Matrix.algebraMap_eq_diagonal, Matrix.GeneralLinearGroup.coe_scalar,
              Matrix.scalar_apply]
            rfl
          rw [hpd]
          by_cases hwS : w ∈ S
          · rw [iso.map_evalAt_mem w hwS hw p_inf, hpi]
            apply Units.ext
            rw [Units.val_mul, Units.val_mul]
            simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
            rw [show (Matrix.diagonal fun _ : Fin 2 ↦
                  ((Units.map (algebraMap F (New.LocField w)).toMonoidHom a : (New.LocField w)ˣ) : New.LocField w)) =
                algebraMap F (New.LocField w) a.1 • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) from by
                  ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply],
              Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, ← Units.val_mul, inv_mul_cancel,
              Units.val_one]
          · rw [iso.map_evalAt_notMem w hw hwS p_inf, hpi]
      first
        | exact congrArg QuaternionAlgebra.re (congrArg Units.val hw_eq)
        | exact congrArg QuaternionAlgebra.imI (congrArg Units.val hw_eq)
        | exact congrArg QuaternionAlgebra.imJ (congrArg Units.val hw_eq)
        | exact congrArg QuaternionAlgebra.imK (congrArg Units.val hw_eq)
  have hsingle_K' (hc : Units.map (φ_inf v₀).toMonoidHom
      (D_inf.evalAt v₀ (D_inf.diagEmb (D_inf.centerUnitsHom a))) ∈ New.localCongruence (Fin 2) v₀ m) :
      D_inf.singleQuatUnit v₀ (D_inf.evalAt v₀ (D_inf.diagEmb (D_inf.centerUnitsHom a))) ∈ K' := by
    let u := Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ (D_inf.diagEmb (D_inf.centerUnitsHom a)))
    have hint := New.mem_intGL.mp (New.mem_localCongruence.mp hc).1
    let M₁ : Matrix (Fin 2) (Fin 2) (New.LocInt v₀) := Matrix.of fun i j ↦ ⟨u.1 i j, hint.1 i j⟩
    let M₂ : Matrix (Fin 2) (Fin 2) (New.LocInt v₀) := Matrix.of fun i j ↦ ⟨(u⁻¹).1 i j, hint.2 i j⟩
    have h12 : M₁ * M₂ = 1 := Matrix.ext fun i j ↦ Subtype.ext <| by
      have hv := congrFun (congrFun u.val_inv i) j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at hv ⊢
      simp only [M₁, M₂, Matrix.of_apply, AddMemClass.coe_add, MulMemClass.coe_mul]
      split_ifs at hv ⊢ with h <;> simpa [h] using hv
    have h21 : M₂ * M₁ = 1 := Matrix.ext fun i j ↦ Subtype.ext <| by
      have hv := congrFun (congrFun u.inv_val i) j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at hv ⊢
      simp only [M₁, M₂, Matrix.of_apply, AddMemClass.coe_add, MulMemClass.coe_mul]
      split_ifs at hv ⊢ with h <;> simpa [h] using hv
    let M : GL (Fin 2) (New.LocInt v₀) := ⟨M₁, M₂, h12, h21⟩
    have hm_eq : Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) M =
        Units.map (φ_inf v₀).toMonoidHom
          (D_inf.evalAt v₀ (D_inf.diagEmb (D_inf.centerUnitsHom a))) :=
      Units.ext (Matrix.ext fun _ _ ↦ rfl)
    have h1 := hmax_v₀.1 M
    rw [hm_eq] at h1
    rwa [show Units.map (φ_inf v₀).symm.toMonoidHom (Units.map (φ_inf v₀).toMonoidHom
        (D_inf.evalAt v₀ (D_inf.diagEmb (D_inf.centerUnitsHom a)))) =
        D_inf.evalAt v₀ (D_inf.diagEmb (D_inf.centerUnitsHom a)) from
      Units.ext ((φ_inf v₀).symm_apply_apply _)] at h1
  constructor
  · intro ha
    have hc := (hK₀_char _ (hK₀_le ha.2)).mp ha.2
    refine ⟨⟨a, rfl⟩, ⟨p_inf, ?_, hiso_p⟩, hv₀_equiv.mp hc⟩
    exact hK'_away _ (K'.mul_mem (hK₀_le ha.2) (K'.inv_mem (hsingle_K' hc))) p_inf.2
  · rintro ⟨_, ⟨x, hxK, hxq⟩, hdiv⟩
    have hc := hv₀_equiv.mpr hdiv
    have hpi : p_inf ∈ K₀.comap (quatAwaySubgroup D_inf v₀).subtype := by
      rwa [iso.toMulEquiv.injective (hxq.trans hiso_p.symm)] at hxK
    have hdiag_K' : D_inf.diagEmb (D_inf.centerUnitsHom a) ∈ K' := by
      have heq : D_inf.diagEmb (D_inf.centerUnitsHom a) =
          p_inf.1 * D_inf.singleQuatUnit v₀
            (D_inf.evalAt v₀ (D_inf.diagEmb (D_inf.centerUnitsHom a))) :=
        ((quatProductEquiv D_inf v₀).left_inv _).symm
      rw [heq]; exact K'.mul_mem (hK₀_le hpi) (hsingle_K' hc)
    exact ⟨⟨a, rfl⟩, (hK₀_char _ hdiag_K').mpr hc⟩

omit [NumberField.IsTotallyReal F] in
lemma centerUnits_norm_eq_one (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ)
    (hω_triv : ∀ u_v : (New.LocInt v₀)ˣ,
      Valued.v ((u_v : New.LocField v₀) - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) → ω u_v = 1)
    (K' K₀ : Subgroup D_inf.QuatAdelic) (hK₀_le : K₀ ≤ K')
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hcent : ∀ a : Fˣ, D_inf.centerUnitsHom a ∈ D_inf.centerUnitsIn K' →
      ∃ u_v : (New.LocInt v₀)ˣ, (u_v : New.LocField v₀) = algebraMap F (New.LocField v₀) a.1 ∧
        (ω u_v : ℂ) = (Algebra.norm ℚ (a : F) : ℂ))
    {a : Fˣ} (ha : D_inf.centerUnitsHom a ∈ D_inf.centerUnitsIn K₀) :
    Algebra.norm ℚ (a : F) = 1 := by
  obtain ⟨u_v, huv_eq, huv_norm⟩ := hcent a ⟨⟨a, rfl⟩, hK₀_le ha.2⟩
  have hcong := (hK₀_char _ (hK₀_le ha.2)).mp ha.2
  have hE := (New.mem_localCongruence.mp hcong).2 0 0
  have hsc : (Units.map (φ_inf v₀).toMonoidHom
      (D_inf.evalAt v₀ (D_inf.diagEmb (D_inf.centerUnitsHom a)))).1 0 0 =
      algebraMap F (New.LocField v₀) a.1 := by
    rw [center_evalAt_scalar]
    change φ_inf v₀ (algebraMap (New.LocField v₀) (D_inf.atFinPlace v₀) (algebraMap F (New.LocField v₀) a.1)) 0 0 = _
    rw [AlgEquiv.commutes]
    simp [Matrix.algebraMap_eq_diagonal]
  simp only [Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, hsc, ← huv_eq] at hE
  have h1 : (ω u_v : ℂ) = 1 := by rw [hω_triv u_v hE, Units.val_one]
  rw [h1] at huv_norm
  exact_mod_cast huv_norm.symm

end Lib.HilbertGalois.SJL
