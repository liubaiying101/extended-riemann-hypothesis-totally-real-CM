module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeScaleShift
public import Lib.HilbertGalois.Carayol.CarayolGPrimeUtMat
import Lib.HilbertGalois.Carayol.CarayolBergmanWoodsHoleEllipticDual
import Lib.HilbertGalois.Carayol.CarayolGPrimeCompat
import Lib.HilbertGalois.Carayol.CarayolGPrimeInvLocal

/-!
# Integral `adelicCarayolOrder 𝒪 d` Membership for `c_{p₁}^2 * U_t` and `c_w`-Shifted Split Generators

Proves:
1. `carayolUtShift_mul_utElem_mem_order`: `(c_{p₁}^2 * g_Ut).val.val ∈ adelicCarayolOrder 𝒪 d`.
2. `splitOrder_mem_of_int`: `(c_s * h_L).val.val ∈ adelicCarayolOrder 𝒪 d` and
   `(c_s^2 * h_S).val.val ∈ adelicCarayolOrder 𝒪 d` from `hK₀_split`, `hc_int`, and `hc_star`.
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Matrix Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField Pointwise

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section OrderMem

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma cast_unit_val {D : QuatAlg F} {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂)
    (x : (D.atFinPlace u₂)ˣ) : (h ▸ x : (D.atFinPlace u₁)ˣ).val = h ▸ x.val := by
  subst h; rfl

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma cast_algebraMap {D : QuatAlg F} {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂)
    (a : New.LocField u₂) :
    h ▸ algebraMap (New.LocField u₂) (D.atFinPlace u₂) a =
      algebraMap (New.LocField u₁) (D.atFinPlace u₁) (carayolLocCast h a) := by
  subst h; rfl

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma cast_smul {D : QuatAlg F} {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂)
    (a : New.LocField u₂) (x : D.atFinPlace u₂) :
    h ▸ (a • x) = (carayolLocCast h a) • (h ▸ x) := by
  subst h; rfl

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma v_carayolLocCast_le_one {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂)
    {a : New.LocField u₂} (ha : Valued.v a ≤ 1) : Valued.v (carayolLocCast h a) ≤ 1 := by
  subst h; exact ha

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma evalAt_singleQuatUnit_eq_cast {D : QuatAlg F} {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂)
    (x : (D.atFinPlace u₂)ˣ) :
    (D.evalAt u₁ (D.singleQuatUnit u₂ x)).val = h.symm ▸ x.val := by
  subst h
  exact QuaternionAlgebra.ext (by change (1 + New.singleAdele u₁ _) u₁ = _; simp)
    (by change New.singleAdele u₁ _ u₁ = _; simp) (by change New.singleAdele u₁ _ u₁ = _; simp)
    (by change New.singleAdele u₁ _ u₁ = _; simp)

lemma carayolUtShift_mul_utElem_mem_order {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {K₀ : Subgroup (carayolSimilAdelic D d)} (hNeat₀ : CarayolGPrimeNeatLevel D 𝒪 d K₀)
    (hK₀_v₁ : ∀ M ∈ New.proIwahori (n := Fin 2) (F := New.LocField (w₁.below F)),
      M.val.det = 1 → ∀ hdet,
      carayolD1ToSimil d ⟨D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom M), hdet⟩ ∈ K₀) :
    (carayolUtShift D (w₁.below F) d * carayolSimilUtElem w₁ φ₁ false).val.val ∈
      adelicCarayolOrder 𝒪 d := by
  let E := cmCompositum F d; let v₁ := w₁.below F; let ϖ := New.uniformizer v₁
  let p₁ := ringChar (New.ResField v₁)
  have ⟨_, hv₁_p⟩ := carayolUtPrime_spec v₁
  intro w'
  have hc_w' : carayolEvalAtE D E w' (carayolUtShift D v₁ d).val.val =
      algebraMap (New.LocField w') (carayolLocalAlg D E w') ((p₁ : New.LocField w') ^ 2) := by
    have he : (carayolUtShiftIdele v₁ d).val w' = (p₁ : New.LocField w') ^ 2 := by
      dsimp only [carayolUtShiftIdele, carayolUtShiftIdeleF, p₁]
      rw [Units.coe_map, Units.val_pow_eq_pow_val, map_pow]
      change ((New.finAdeleIncl F E (p₁ : New.𝔸f F)) ^ 2) w' = _
      rw [map_natCast]; rfl
    exact QuaternionAlgebra.ext he rfl rfl rfl
  rw [Subgroup.coe_mul, Units.val_mul, map_mul, hc_w']
  by_cases hw' : w'.below F = v₁
  · have hM1 : (localUpperUniGL (1 : New.LocField v₁)) ∈ New.proIwahori :=
      (proIwahori_iff_local _).mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [localUpperUniGL],
        by simp [localUpperUniGL], by simp [localUpperUniGL], by simp [localUpperUniGL]⟩
    have hM2 : (localLowerUniGL ϖ.1) ∈ New.proIwahori :=
      (proIwahori_iff_local _).mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;>
          [simp [localLowerUniGL]; simp [localLowerUniGL]; exact (v_unif_lt_one v₁).le; simp [localLowerUniGL]],
        v_unif_lt_one v₁, by simp [localLowerUniGL], by simp [localLowerUniGL]⟩
    have hq_d1 (M : GL (Fin 2) (New.LocField v₁)) (hM : M ∈ New.proIwahori) (hd : M.val.det = 1) :
        matPsi w' hw' φ₁ M.val ∈ localCarayolOrder 𝒪 d w' := by
      have hmem := localCarayolOrder_of_subring_mem 𝒪 K₀ hNeat₀
        (hK₀_v₁ M hM hd (singleQuatUnit_mem_normOne D v₁ φ₁ hd)) w'
      rwa [show (carayolD1ToSimil d ⟨D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom M),
            singleQuatUnit_mem_normOne D v₁ φ₁ hd⟩).val.val =
          (carayolQuatInclAdelic D E (D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom M))).val from rfl,
        evalAtE_quat_cast w' hw', show (D.evalAt v₁ (D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom M))).val =
          φ₁.symm M.val from QuaternionAlgebra.ext (by change (1 + New.singleAdele v₁ _) v₁ = _; simp)
          (by change New.singleAdele v₁ _ v₁ = _; simp) (by change New.singleAdele v₁ _ v₁ = _; simp)
          (by change New.singleAdele v₁ _ v₁ = _; simp)] at hmem
    obtain ⟨_, _, m00, m11⟩ := matPsi_basis_mem 𝒪 w' hw' φ₁ ϖ.1
      (hq_d1 _ hM1 (by simp [localUpperUniGL, Matrix.det_fin_two]))
      (hq_d1 _ hM2 (by simp [localLowerUniGL, Matrix.det_fin_two]))
    have hut : carayolEvalAtE D E w' (carayolSimilUtElem w₁ φ₁ false).val.val =
        matPsi w' hw' φ₁ (TauCeti.diagGL ![ϖ, ϖ⁻¹]).val := by
      change carayolEvalAtE D E w' (carayolQuatInclAdelic D E
        (D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom
          (if false = true then TauCeti.diagGL ![ϖ⁻¹, ϖ] else TauCeti.diagGL ![ϖ, ϖ⁻¹])))).val = _
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [evalAtE_quat_cast w' hw', evalAt_singleQuatUnit_eq_cast (rfl : v₁ = v₁)]
      rfl
    have hdiag : (p₁ : New.LocField v₁) ^ 2 • (TauCeti.diagGL ![ϖ, ϖ⁻¹]).val =
        (p₁ : New.LocField v₁) ^ 2 • (ϖ.1 • Matrix.single 0 0 1) +
        ((p₁ : New.LocField v₁) * ϖ.1⁻¹) ^ 2 • (ϖ.1 • Matrix.single 1 1 1) := by
      have hm00 (a b : Fin 2) : (Matrix.single 0 0 (1 : New.LocField v₁)) a b =
          if a = 0 ∧ b = 0 then 1 else 0 := by simp [Matrix.single_apply, eq_comm]
      have hm11 (a b : Fin 2) : (Matrix.single 1 1 (1 : New.LocField v₁)) a b =
          if a = 1 ∧ b = 1 then 1 else 0 := by simp [Matrix.single_apply, eq_comm]
      refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hm00, hm11]
      · rw [show (TauCeti.diagGL ![ϖ, ϖ⁻¹]).val ⟨0, by decide⟩ ⟨0, by decide⟩ = ϖ.1 by simp]
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨rfl, rfl⟩)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (by cases h.1))]
        ring
      · rw [show (TauCeti.diagGL ![ϖ, ϖ⁻¹]).val ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 by simp]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by cases h.2)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (by cases h.1))]
        ring
      · rw [show (TauCeti.diagGL ![ϖ, ϖ⁻¹]).val ⟨1, by decide⟩ ⟨0, by decide⟩ = 0 by simp]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by cases h.1)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (by cases h.2))]
        ring
      · rw [show (TauCeti.diagGL ![ϖ, ϖ⁻¹]).val ⟨1, by decide⟩ ⟨1, by decide⟩ = ϖ.1⁻¹ by simp]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by cases h.1)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨rfl, rfl⟩))]
        field_simp [ϖ.ne_zero]; ring
    have hp_lt : Valued.v (p₁ : New.LocField v₁) < 1 := by
      rw [show (p₁ : New.LocField v₁) = algebraMap F (New.LocField v₁) ((p₁ : 𝓞 F) : F) by simp,
        New.v_algebraMap_eq_intValuation]
      exact (v₁.intValuation_lt_one_iff_mem (p₁ : 𝓞 F)).mpr hv₁_p
    have hpϖ : ((p₁ : New.LocField v₁) * ϖ.1⁻¹) ^ 2 ∈ New.LocInt v₁ :=
      (New.LocInt v₁).pow_mem (New.mem_LocInt.mpr (by
        rw [mul_comm]; exact New.v_uniformizer_inv_mul_le_one_iff.mpr hp_lt)) 2
    have hp2 : (p₁ : New.LocField v₁) ^ 2 ∈ New.LocInt v₁ :=
      (New.LocInt v₁).pow_mem (New.mem_LocInt.mpr hp_lt.le) 2
    have hprod_eq : algebraMap (New.LocField w') (carayolLocalAlg D E w') ((p₁ : New.LocField w') ^ 2) *
          matPsi w' hw' φ₁ (TauCeti.diagGL ![ϖ, ϖ⁻¹]).val =
        matPsi w' hw' φ₁ ((p₁ : New.LocField v₁) ^ 2 • (TauCeti.diagGL ![ϖ, ϖ⁻¹]).val) := by
      rw [matPsi_smul]; congr 1; simp [carayolLocCast, map_pow, map_natCast]
    rw [hut, hprod_eq, hdiag, map_add,
      matPsi_smul w' hw' φ₁ ((p₁ : New.LocField v₁) ^ 2) (ϖ.1 • Matrix.single 0 0 1),
      matPsi_smul w' hw' φ₁ (((p₁ : New.LocField v₁) * ϖ.1⁻¹) ^ 2) (ϖ.1 • Matrix.single 1 1 1)]
    exact (localCarayolOrder 𝒪 d w').add_mem
      ((localCarayolOrder 𝒪 d w').mul_mem (localCarayolOrder_incl_scalar 𝒪 w' hw' hp2) m00)
      ((localCarayolOrder 𝒪 d w').mul_mem (localCarayolOrder_incl_scalar 𝒪 w' hw' hpϖ) m11)
  · have h_one : carayolEvalAtE D E w' (carayolSimilUtElem w₁ φ₁ false).val.val = 1 := by
      dsimp only [carayolSimilUtElem]; simp only [Bool.false_eq_true, ↓reduceIte]
      change carayolEvalAtE D E w' (carayolQuatInclAdelic D E _).val = 1
      rw [carayolEvalAtE_quatInclAdelic]
      have hd : D.evalAt (w'.below F) (D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom
          (TauCeti.diagGL ![ϖ, ϖ⁻¹]))) = 1 := Units.ext <| QuaternionAlgebra.ext
        (by change (1 + New.singleAdele v₁ _) (w'.below F) = 1; simp [hw'])
        (by change New.singleAdele v₁ _ (w'.below F) = 0; simp [hw'])
        (by change New.singleAdele v₁ _ (w'.below F) = 0; simp [hw'])
        (by change New.singleAdele v₁ _ (w'.below F) = 0; simp [hw'])
      dsimp only [v₁, ϖ] at hd; rw [hd, Units.val_one, map_one]
    rw [h_one, mul_one]
    have hp_mem : (p₁ : New.LocField w') ∈ New.LocInt w' := by
      have hm := (New.LocInt w').toSubring.nsmul_mem (New.LocInt w').one_mem p₁
      rwa [nsmul_eq_mul, mul_one] at hm
    exact Subring.subset_closure (Or.inl ⟨⟨(p₁ : New.LocField w') ^ 2,
      (New.LocInt w').toSubring.pow_mem hp_mem 2⟩, rfl⟩)

lemma splitOrder_mem_of_int {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K₀ : Subgroup (carayolSimilAdelic D d)}
    (hNeat₀ : CarayolGPrimeNeatLevel D 𝒪 d K₀) (w : New.FinPlace (cmCompositum F d))
    (hstar : star w ≠ w) (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hK₀_split : ∀ M ∈ New.localIntGL (Fin 2) (w.below F),
      carayolSplitUnitElem w hstar (Units.map φ_v.symm.toMonoidHom M) ∈ K₀)
    {c : carayolSimilAdelic D d} {e_c : (New.𝔸f (cmCompositum F d))ˣ}
    (hc_fac : c.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_c)
    (hc_int : e_c.val ∈ New.Ô (cmCompositum F d))
    (hc_star : Valued.v (e_c.val (star w) * (carayolLocFieldIncl d (star w)
      (carayolLocCast (star_place_below_eq w) (New.uniformizer (w.below F)).1))⁻¹) ≤ 1) :
    (∀ L : CarayolDim1Subspace (w.below F),
      (c * carayolSimilCosetElem w hstar φ_v L).val.val ∈ adelicCarayolOrder 𝒪 d) ∧
    (c ^ 2 * carayolSimilS w hstar φ_v).val.val ∈ adelicCarayolOrder 𝒪 d := by
  let E := cmCompositum F d; let v := w.below F; let ϖ := New.uniformizer v
  have hbasis (w' : New.FinPlace E) (hw' : w'.below F = v) (hw_or : w' = w ∨ w' = star w) :
      matPsi w' hw' φ_v (Matrix.single 0 1 1) ∈ localCarayolOrder 𝒪 d w' ∧
      matPsi w' hw' φ_v (Matrix.single 1 0 1) ∈ localCarayolOrder 𝒪 d w' ∧
      matPsi w' hw' φ_v (Matrix.single 0 0 1) ∈ localCarayolOrder 𝒪 d w' ∧
      matPsi w' hw' φ_v (Matrix.single 1 1 1) ∈ localCarayolOrder 𝒪 d w' := by
    have hsp_mem (M : GL (Fin 2) (New.LocField v)) (hM : M ∈ New.localIntGL (Fin 2) v) (hdet : M.val.det = 1) :
        matPsi w' hw' φ_v M.val ∈ localCarayolOrder 𝒪 d w' := by
      have hmem := localCarayolOrder_of_subring_mem 𝒪 K₀ hNeat₀ (hK₀_split M hM) w'
      rcases hw_or with rfl | rfl
      · rwa [carayolEvalAtE_splitUnitElem_self w' hstar] at hmem
      · have hev_sw : carayolEvalAtE D E (star w)
            (carayolSplitUnitElem w hstar (Units.map φ_v.symm.toMonoidHom M)).val.val =
            matPsi (star w) hw' φ_v M.val := by
          change carayolEvalAtE D E (star w) (carayolSplitUnitRaw w _).val = _
          rw [carayolSplitUnitRaw, Units.val_mul, map_mul, evalAtE_singleAtE_ne hstar, one_mul,
            evalAtE_singleAtE_self]
          have hst_eq : star ((Units.map φ_v.symm.toMonoidHom M)⁻¹.val) = φ_v.symm M.val := by
            have hnrd : quatNrd (φ_v.symm M.val) = 1 := by
              rw [quatNrd_algEquiv_mat_gen φ_v, φ_v.apply_symm_apply, hdet]
            have hm := local_inv_nrd_mul_eq_star_inv (Units.map φ_v.symm.toMonoidHom M)
            change (⟨(quatNrd (φ_v.symm M.val))⁻¹, 0, 0, 0⟩ : D.atFinPlace v) * φ_v.symm M.val = _ at hm
            rw [hnrd, inv_one, show (⟨1, 0, 0, 0⟩ : D.atFinPlace v) = 1 from rfl, one_mul] at hm
            exact hm.symm
          have hcast : (hw' ▸ (⟨star ((Units.map φ_v.symm.toMonoidHom M)⁻¹.val),
                star ((Units.map φ_v.symm.toMonoidHom M).val),
                by rw [← star_mul, Units.mul_inv, star_one],
                by rw [← star_mul, Units.inv_mul, star_one]⟩ :
              (D.atFinPlace v)ˣ)).val = hw'.symm ▸ φ_v.symm M.val := by
            rw [cast_unit_val hw', ← hst_eq]
          exact congrArg (carayolLocalQuatIncl D d (star w)) hcast
        rwa [hev_sw] at hmem
    have hM1 : localUpperUniGL (1 : New.LocField v) ∈ New.localIntGL (Fin 2) v :=
      New.mem_intGL.mpr ⟨fun i j ↦ New.mem_LocInt.mpr (by fin_cases i <;> fin_cases j <;> simp [localUpperUniGL]),
        fun i j ↦ New.mem_LocInt.mpr (by fin_cases i <;> fin_cases j <;> simp [localUpperUniGL])⟩
    have hM2 : localLowerUniGL (1 : New.LocField v) ∈ New.localIntGL (Fin 2) v :=
      New.mem_intGL.mpr ⟨fun i j ↦ New.mem_LocInt.mpr (by fin_cases i <;> fin_cases j <;> simp [localLowerUniGL]),
        fun i j ↦ New.mem_LocInt.mpr (by fin_cases i <;> fin_cases j <;> simp [localLowerUniGL])⟩
    simpa only [one_smul] using matPsi_basis_mem 𝒪 w' hw' φ_v 1
      (hsp_mem _ hM1 (by simp [localUpperUniGL, Matrix.det_fin_two]))
      (hsp_mem _ hM2 (by simp [localLowerUniGL, Matrix.det_fin_two]))
  have hmat_mem (w' : New.FinPlace E) (hw' : w'.below F = v) (hw_or : w' = w ∨ w' = star w)
      (a : New.LocField w') (ha : a ∈ New.LocInt w') (A : Matrix (Fin 2) (Fin 2) (New.LocField v))
      (hA : ∀ i j, A i j ∈ New.LocInt v) :
      algebraMap (New.LocField w') (carayolLocalAlg D E w') a * matPsi w' hw' φ_v A ∈ localCarayolOrder 𝒪 d w' := by
    obtain ⟨b01, b10, b00, b11⟩ := hbasis w' hw' hw_or
    have hdec : A = A 0 0 • Matrix.single 0 0 1 + A 0 1 • Matrix.single 0 1 1 +
        A 1 0 • Matrix.single 1 0 1 + A 1 1 • Matrix.single 1 1 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hterm {i j} (hb : matPsi w' hw' φ_v (Matrix.single i j 1) ∈ localCarayolOrder 𝒪 d w') :
        algebraMap (New.LocField w') (carayolLocalAlg D E w') a *
          matPsi w' hw' φ_v (A i j • Matrix.single i j 1) ∈ localCarayolOrder 𝒪 d w' := by
      rw [matPsi_smul, ← mul_assoc]
      exact (localCarayolOrder 𝒪 d w').mul_mem ((localCarayolOrder 𝒪 d w').mul_mem
        (Subring.subset_closure (Or.inl ⟨⟨a, ha⟩, rfl⟩))
        (localCarayolOrder_incl_scalar 𝒪 w' hw' (hA i j))) hb
    rw [hdec, map_add, map_add, map_add, mul_add, mul_add, mul_add]
    exact (localCarayolOrder 𝒪 d w').add_mem ((localCarayolOrder 𝒪 d w').add_mem
      ((localCarayolOrder 𝒪 d w').add_mem (hterm b00) (hterm b01)) (hterm b10)) (hterm b11)
  have hc_ev (w' : New.FinPlace E) :
      carayolEvalAtE D E w' c.val.val =
        algebraMap (New.LocField w') (carayolLocalAlg D E w') (e_c.val w') := by
    rw [hc_fac]; exact QuaternionAlgebra.ext rfl rfl rfl rfl
  refine ⟨fun L w' ↦ ?_, fun w' ↦ ?_⟩
  · rw [Subgroup.coe_mul, Units.val_mul, map_mul, hc_ev]
    by_cases hw : w' = w
    · subst hw
      have hB : New.basicCosetRep L.1 ∈ New.basicDoubleCoset (Fin 2) (w'.below F) 1 :=
        Eq.mp (congrArg (fun j ↦ New.basicCosetRep L.1 ∈ New.basicDoubleCoset (Fin 2) (w'.below F) j) L.2)
          (New.basicCosetRep_mem_basicDoubleCoset L.1)
      rw [show (carayolSimilCosetElem w' hstar φ_v L).val.val =
          (carayolSplitUnitElem w' hstar _).val.val from rfl,
        show carayolEvalAtE D E w' (carayolSplitUnitElem w' hstar _).val.val =
            matPsi w' rfl φ_v (New.transposeGL (New.basicCosetRep L.1)).val from by
          rw [carayolEvalAtE_splitUnitElem_self w' hstar]; rfl]
      exact hmat_mem w' rfl (Or.inl rfl) (e_c.val w') (New.mem_LocInt.mpr (New.mem_Ô.mp hc_int w')) _
        fun i j ↦ New.mem_LocInt.mpr (hB.1 j i)
    · by_cases hsw : w' = star w
      · subst hsw
        have hB : New.basicCosetRep L.1 ∈ New.basicDoubleCoset (Fin 2) v 1 :=
          Eq.mp (congrArg (fun j ↦ New.basicCosetRep L.1 ∈ New.basicDoubleCoset (Fin 2) v j) L.2)
            (New.basicCosetRep_mem_basicDoubleCoset L.1)
        let B := New.transposeGL (New.basicCosetRep L.1)
        have hnrd : quatNrd (φ_v.symm B.val) = B.val.det := by
          rw [quatNrd_algEquiv_mat_gen φ_v, φ_v.apply_symm_apply]
        have hv_det : Valued.v B.val.det = Valued.v ϖ.1 := by
          change Valued.v (New.basicCosetRep L.1).valᵀ.det = Valued.v ϖ.1
          rw [Matrix.det_transpose, New.v_uniformizer]; exact hB.2.2
        have hst : star ((Units.map φ_v.symm.toMonoidHom B)⁻¹.val) = B.val.det⁻¹ • φ_v.symm B.val := by
          have hm := local_inv_nrd_mul_eq_star_inv (Units.map φ_v.symm.toMonoidHom B)
          change (⟨(quatNrd (φ_v.symm B.val))⁻¹, 0, 0, 0⟩ : D.atFinPlace v) * φ_v.symm B.val = _ at hm
          rw [hnrd] at hm; rw [← hm, Algebra.smul_def]; rfl
        have hev_sw : carayolEvalAtE D E (star w) (carayolSimilCosetElem w hstar φ_v L).val.val =
            algebraMap (New.LocField (star w)) (carayolLocalAlg D E (star w))
              (carayolLocFieldIncl d (star w) (carayolLocCast (star_place_below_eq w) B.val.det⁻¹)) *
            matPsi (star w) (star_place_below_eq w) φ_v B.val := by
          rw [← matPsi_smul (star w) (star_place_below_eq w) φ_v B.val.det⁻¹ B.val]
          change carayolEvalAtE D E (star w) (carayolSplitUnitRaw w (Units.map φ_v.symm.toMonoidHom B)).val = _
          rw [carayolSplitUnitRaw, Units.val_mul, map_mul, evalAtE_singleAtE_ne hstar, one_mul,
            evalAtE_singleAtE_self]
          have hcast : (star_place_below_eq w ▸
              (⟨star ((Units.map φ_v.symm.toMonoidHom B)⁻¹.val),
                star ((Units.map φ_v.symm.toMonoidHom B).val),
                by rw [← star_mul, Units.mul_inv, star_one],
                by rw [← star_mul, Units.inv_mul, star_one]⟩ :
                (D.atFinPlace (w.below F))ˣ)).val =
              (star_place_below_eq w).symm ▸ (B.val.det⁻¹ • φ_v.symm B.val) := by
            rw [cast_unit_val (star_place_below_eq w), ← hst]
          have h_sm : carayolLocalQuatIncl D d (star w)
                ((star_place_below_eq w).symm ▸ (B.val.det⁻¹ • φ_v.symm B.val)) =
              matPsi (star w) (star_place_below_eq w) φ_v (B.val.det⁻¹ • B.val) := by
            rw [← _root_.map_smul φ_v.symm B.val.det⁻¹ B.val]; rfl
          exact (congrArg (carayolLocalQuatIncl D d (star w)) hcast).trans h_sm
        have hc_bstar : Valued.v (e_c.val (star w) *
            carayolLocFieldIncl d (star w) (carayolLocCast (star_place_below_eq w) B.val.det⁻¹)) ≤ 1 := by
          have hsplit : e_c.val (star w) *
              carayolLocFieldIncl d (star w) (carayolLocCast (star_place_below_eq w) B.val.det⁻¹) =
              (e_c.val (star w) * (carayolLocFieldIncl d (star w)
                (carayolLocCast (star_place_below_eq w) ϖ.1))⁻¹) *
              carayolLocFieldIncl d (star w) (carayolLocCast (star_place_below_eq w) (ϖ.1 * B.val.det⁻¹)) := by
            rw [map_mul, map_mul, mul_assoc (e_c.val (star w)), ← mul_assoc _ (carayolLocFieldIncl d (star w)
                (carayolLocCast (star_place_below_eq w) ϖ.1)) _,
              inv_mul_cancel₀ ((map_ne_zero _).mpr ((map_ne_zero _).mpr ϖ.ne_zero)),
              one_mul]
          have hu_le : Valued.v (ϖ.1 * B.val.det⁻¹) ≤ 1 := by
            rw [map_mul, map_inv₀, hv_det, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr ϖ.ne_zero)]
          have hu_e : Valued.v (carayolLocFieldIncl d (star w)
              (carayolLocCast (star_place_below_eq w) (ϖ.1 * B.val.det⁻¹))) ≤ 1 :=
            (New.v_locMap_le_one_iff (algebraMap F E) rfl).mpr
              (v_carayolLocCast_le_one (star_place_below_eq w) hu_le)
          rw [hsplit, map_mul]
          exact mul_le_one' hc_star hu_e
        rw [hev_sw, ← mul_assoc, ← map_mul]
        exact hmat_mem (star w) (star_place_below_eq w) (Or.inr rfl) _ (New.mem_LocInt.mpr hc_bstar) _
          fun i j ↦ New.mem_LocInt.mpr (hB.1 j i)
      · have h_one : carayolEvalAtE D E w' (carayolSimilCosetElem w hstar φ_v L).val.val = 1 := by
          change carayolEvalAtE D E w' (carayolSplitUnitRaw w _).val = 1
          rw [carayolSplitUnitRaw, Units.val_mul, map_mul,
            evalAtE_singleAtE_ne hw, evalAtE_singleAtE_ne hsw, mul_one]
        rw [h_one, mul_one]
        exact Subring.subset_closure (Or.inl ⟨⟨e_c.val w', New.mem_LocInt.mpr (New.mem_Ô.mp hc_int w')⟩, rfl⟩)
  · have hcsq : carayolEvalAtE D E w' (c ^ 2).val.val =
        algebraMap (New.LocField w') (carayolLocalAlg D E w') ((e_c.val w') ^ 2) := by
      rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, map_pow, hc_ev, ← map_pow]
    rw [Subgroup.coe_mul, Units.val_mul, map_mul, hcsq]
    by_cases hw : w' = w
    · subst hw
      have hS_w : carayolEvalAtE D E w' (carayolSimilS w' hstar φ_v).val.val =
          matPsi w' rfl φ_v (TauCeti.diagGL ![New.uniformizer (w'.below F), New.uniformizer (w'.below F)]).val := by
        change carayolEvalAtE D E w' (carayolSplitHeckeRaw w' φ_v _ _).val = _
        rw [carayolSplitHeckeRaw, Units.val_mul, map_mul, evalAtE_singleAtE_self,
          evalAtE_singleAtE_ne hstar.symm, mul_one]; rfl
      rw [hS_w]
      exact hmat_mem w' rfl (Or.inl rfl) _ ((New.LocInt w').pow_mem (New.mem_LocInt.mpr (New.mem_Ô.mp hc_int w')) 2) _
        fun i j ↦ New.mem_LocInt.mpr (by fin_cases i <;> fin_cases j <;> simp [(v_unif_lt_one (w'.below F)).le])
    · by_cases hsw : w' = star w
      · subst hsw
        have hS_sw : carayolEvalAtE D E (star w) (carayolSimilS w hstar φ_v).val.val =
            algebraMap (New.LocField (star w)) (carayolLocalAlg D E (star w))
              ((carayolLocFieldIncl d (star w) (carayolLocCast (star_place_below_eq w) ϖ.1))⁻¹) := by
          change carayolEvalAtE D E (star w) (carayolSplitHeckeRaw w φ_v ϖ ϖ).val = _
          rw [carayolSplitHeckeRaw, Units.val_mul, map_mul, evalAtE_singleAtE_ne hstar, one_mul,
            evalAtE_singleAtE_self]
          have hdiag_v : (TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹]).val = algebraMap (New.LocField v) _ ϖ.1⁻¹ := by
            refine Matrix.ext fun i j ↦ ?_
            fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]
          have hdiag : (TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹]).val = algebraMap (New.LocField (w.below F)) _ ϖ.1⁻¹ :=
            hdiag_v
          have hcast : (star_place_below_eq w ▸
              (Units.map φ_v.symm.toMonoidHom (TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹])) :
                (D.atFinPlace ((star w).below F))ˣ).val =
              algebraMap (New.LocField ((star w).below F)) _ (carayolLocCast (star_place_below_eq w) ϖ.1⁻¹) := by
            have h0 : (Units.map φ_v.symm.toMonoidHom (TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹])).val =
                algebraMap (New.LocField (w.below F)) _ ϖ.1⁻¹ := by
              change φ_v.symm (TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹]).val = _
              rw [hdiag, φ_v.symm.commutes]
            rw [cast_unit_val (star_place_below_eq w), h0, cast_algebraMap (star_place_below_eq w)]
          have hq_val : ((Units.map (carayolLocalQuatIncl D d (star w)).toMonoidHom)
                (star_place_below_eq w ▸
                  (Units.map φ_v.symm.toMonoidHom (TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹])))).val =
              carayolLocalQuatIncl D d (star w)
                ((star_place_below_eq w ▸
                  (Units.map φ_v.symm.toMonoidHom (TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹])) :
                  (D.atFinPlace ((star w).below F))ˣ).val) := rfl
          rw [hq_val, hcast, ← map_inv₀ (carayolLocFieldIncl d (star w)),
            ← map_inv₀ (carayolLocCast (star_place_below_eq w))]
          exact QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)
        rw [hS_sw, ← map_mul, show e_c.val (star w) ^ 2 * _ =
            e_c.val (star w) * (e_c.val (star w) * (carayolLocFieldIncl d (star w)
              (carayolLocCast (star_place_below_eq w) ϖ.1))⁻¹) by ring]
        exact Subring.subset_closure (Or.inl ⟨⟨_, (New.LocInt (star w)).toSubring.mul_mem
          (New.mem_LocInt.mpr (New.mem_Ô.mp hc_int (star w))) (New.mem_LocInt.mpr hc_star)⟩, rfl⟩)
      · have h_one : carayolEvalAtE D E w' (carayolSimilS w hstar φ_v).val.val = 1 := by
          change carayolEvalAtE D E w' (carayolSplitHeckeRaw w φ_v _ _).val = 1
          rw [carayolSplitHeckeRaw, Units.val_mul, map_mul,
            evalAtE_singleAtE_ne hw, evalAtE_singleAtE_ne hsw, mul_one]
        rw [h_one, mul_one]
        exact Subring.subset_closure (Or.inl ⟨⟨e_c.val w' ^ 2,
          (New.LocInt w').pow_mem (New.mem_LocInt.mpr (New.mem_Ô.mp hc_int w')) 2⟩, rfl⟩)

end OrderMem

end Lib.HilbertGalois.Carayol
