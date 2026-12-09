module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeHeckeOp
public import Lib.HilbertGalois.Carayol.CarayolGPrimeUtMat
public import Lib.HilbertGalois.Carayol.CarayolIwahoriNilpotent
import Lib.HilbertGalois.Carayol.CarayolSimilGraphClosure

/-!
# Split-Place `S_v` Right-Balance and `G'` Level Compatibility

Proves:
* `carayolSimilScaleVal_eq_one` and specializations to `carayolD1ToSimil`, `carayolSplitUnitElem`.
* `isHeckeRightBalancedG'_splitS`: right-balance for `carayolSimilS` on any subgroup `K'`.
* `carayolEvalAtE_quatInclAdelic`: evaluation of `carayolQuatInclAdelic` at finite places of `E_d`.
* `carayolSimilExtend_right_inv_of_compat` & `carayolSimilExtend_right_inv_proIwahori`:
  right-`K'`-invariance of `carayolSimilExtend` for base and `1`-step pro-`p` Iwahori levels.
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section ScaleAndSplitS

lemma carayolSimilScaleVal_eq_one {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {g : carayolSimilAdelic D d}
    (hg : g.val.val * carayolStarAdelic g.val.val = 1) :
    carayolSimilScaleVal g = 1 := by
  let E := cmCompositum F d
  have h1 : carayolCMInclAdelic D E (New.finAdeleIncl ℚ E
      (algebraMap ℚ (New.𝔸f ℚ) (1 : ℚ) * (1 : (New.Ô ℚ)ˣ).val.val)) =
      carayolCMInclAdelic D E (New.finAdeleIncl ℚ E
        (algebraMap ℚ (New.𝔸f ℚ) (carayolSimilScaleVal g) *
          g.property.choose_spec.choose.val.val)) := by
    simp only [map_one, Units.val_one, Submonoid.coe_one, mul_one]
    exact hg.symm.trans g.property.choose_spec.choose_spec.2
  have hinj_cm : Function.Injective (carayolCMInclAdelic D E) := fun _ _ hxy ↦
    congrArg QuaternionAlgebra.re hxy
  exact (rat_pos_mul_unit_Ô_inj one_pos (carayolSimilScaleVal_pos g)
    (New.adeleMap_injective (algebraMap ℚ E) (hinj_cm h1))).symm

lemma carayolSimilScaleVal_splitUnitElem {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (x : (D.atFinPlace (w.below F))ˣ) :
    carayolSimilScaleVal (carayolSplitUnitElem w hstar x) = 1 :=
  carayolSimilScaleVal_eq_one (carayolSplitUnitRaw_mul_star w hstar x)

lemma carayolSimilScaleVal_d1ToSimil {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (x : carayolQuatNormOne D) :
    carayolSimilScaleVal (carayolD1ToSimil d x) = 1 := by
  refine carayolSimilScaleVal_eq_one ?_
  change carayolQuatInclRing D (cmCompositum F d) x.1.val *
      carayolStarAdelic (carayolQuatInclRing D (cmCompositum F d) x.1.val) = 1
  rw [carayolStarAdelic_quatIncl (cmCompositum_star_algebraMap F d),
    ← map_mul (carayolQuatInclRing D (cmCompositum F d))]
  have hx : x.1.val * star x.1.val = 1 := by
    have hq : x.1.val * star x.1.val = ⟨quatNrd x.1.val, 0, 0, 0⟩ := by
      rcases x.1.val with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatNrd] <;> ring
    rw [hq, show quatNrd x.1.val = 1 from x.2]; rfl
  rw [hx, map_one]

lemma isHeckeRightBalancedG'_splitS {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K' : Subgroup (carayolSimilAdelic D d))
    (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))) :
    IsHeckeRightBalancedG' K' ({()} : Finset Unit) (fun _ ↦ (1 : ℂ))
      (fun _ ↦ carayolSimilS w hstar φ_v) := fun u hu ↦
  ⟨1, fun _ _ ↦ ⟨Finset.mem_singleton_self _, rfl, u, hu, by simp [(carayolSimilS_comm w hstar φ_v u).symm]⟩⟩

lemma carayolCMIncl_central {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {c : carayolSimilAdelic D d}
    {e_c : (New.𝔸f (cmCompositum F d))ˣ}
    (hc : c.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_c)
    (g : carayolSimilAdelic D d) : g * c = c * g := by
  apply Subtype.ext; apply Units.ext
  change g.1.val * c.1.val = c.1.val * g.1.val
  rw [hc]
  change g.1.val * ⟨e_c.val, 0, 0, 0⟩ = ⟨e_c.val, 0, 0, 0⟩ * g.1.val
  rcases g.1.val with ⟨_, _, _, _⟩
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [mul_comm]

lemma carayolSimilLocalMatrixAt_cmIncl_one {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {c : carayolSimilAdelic D d} {e_c : (New.𝔸f (cmCompositum F d))ˣ}
    (hc : c.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_c)
    (hw1 : e_c.val w₁ = 1) :
    carayolSimilLocalMatrixAt w₁ φ₁ c = 1 := by
  apply Units.ext
  change carayolLocalAlgHomAt w₁ φ₁ (carayolEvalAtE D (cmCompositum F d) w₁ c.1.val) = 1
  have hce : carayolEvalAtE D (cmCompositum F d) w₁ c.1.val = ⟨e_c.val w₁, 0, 0, 0⟩ := by
    rw [hc]; exact QuaternionAlgebra.ext rfl rfl rfl rfl
  rw [hce, hw1]
  exact map_one _

lemma carayolSimilS_inv_comm {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (g : carayolSimilAdelic D d) :
    g * (carayolSimilS w hstar φ_v)⁻¹ = (carayolSimilS w hstar φ_v)⁻¹ * g :=
  mul_inv_eq_iff_eq_mul.mpr
    (by rw [mul_assoc, carayolSimilS_comm w hstar φ_v g, ← mul_assoc, inv_mul_cancel, one_mul])

lemma isHeckeRightBalancedG'_mul_central {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K' : Subgroup (carayolSimilAdelic D d)}
    {ι : Type*} {I : Finset ι} {a : ι → ℂ} {h : ι → carayolSimilAdelic D d}
    {z : carayolSimilAdelic D d} (hz : ∀ g, g * z = z * g)
    (hb : IsHeckeRightBalancedG' K' I a h) :
    IsHeckeRightBalancedG' K' I a (fun i ↦ z * h i) := fun u hu ↦ by
  obtain ⟨π, hπ⟩ := hb u hu
  refine ⟨π, fun i hi ↦ ?_⟩
  obtain ⟨h1, h2, u', hu', heq⟩ := hπ i hi
  exact ⟨h1, h2, u', hu', by dsimp only; rw [← mul_assoc, hz u, mul_assoc, heq, mul_assoc]⟩

lemma isHeckeRightBalancedG'_splitS_inv {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K' : Subgroup (carayolSimilAdelic D d))
    (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))) :
    IsHeckeRightBalancedG' K' ({()} : Finset Unit) (fun _ ↦ (1 : ℂ))
      (fun _ ↦ (carayolSimilS w hstar φ_v)⁻¹) := fun u hu ↦
  ⟨1, fun _ _ ↦ ⟨Finset.mem_singleton_self _, rfl, u, hu, by simp [(carayolSimilS_inv_comm w hstar φ_v u).symm]⟩⟩

lemma carayolSimilUtElem_true_eq_inv {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F))) :
    carayolSimilUtElem w₁ φ₁ true = (carayolSimilUtElem w₁ φ₁ false)⁻¹ := by
  let v₁ := w₁.below F; let ϖ := New.uniformizer v₁
  have hm : TauCeti.diagGL ![ϖ⁻¹, ϖ] = (TauCeti.diagGL ![ϖ, ϖ⁻¹])⁻¹ :=
    eq_inv_of_mul_eq_one_left (Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp)
  apply Subtype.ext
  change carayolQuatInclAdelic D (cmCompositum F d)
      (D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (TauCeti.diagGL ![ϖ⁻¹, ϖ]))) =
    (carayolQuatInclAdelic D (cmCompositum F d)
      (D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (TauCeti.diagGL ![ϖ, ϖ⁻¹]))))⁻¹
  rw [hm, map_inv, map_inv, map_inv]

end ScaleAndSplitS

section RightInvariance

lemma carayolEvalAtE_quatInclAdelic (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (u : New.FinPlace (cmCompositum F d)) (q : D.QuatAdelic) :
    carayolEvalAtE D (cmCompositum F d) u (carayolQuatInclAdelic D (cmCompositum F d) q).val =
      carayolLocalQuatIncl D d u (D.evalAt (u.below F) q).val :=
  QuaternionAlgebra.ext (New.adeleMap_apply (algebraMap F _) rfl _)
    (New.adeleMap_apply (algebraMap F _) rfl _)
    (New.adeleMap_apply (algebraMap F _) rfl _)
    (New.adeleMap_apply (algebraMap F _) rfl _)

lemma carayolSimilExtend_right_inv_of_compat {D : QuatAlg F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K_base : Subgroup D.QuatAdelic} {K' : Subgroup (carayolSimilAdelic D d)}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {h_D : UpperHalfPlane → D.QuatAdelic → V}
    (hh_K : ∀ u ∈ K_base, ∀ z g, h_D z (g * u) = h_D z g)
    {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, h_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • h_D z g)
    {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    (hχ : ∀ a : (New.𝔸f F)ˣ, χ (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
    (hK'_compat : ∀ u ∈ K', ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
      u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
        carayolQuatInclAdelic D (cmCompositum F d) q_u ∧ χ e_u = 1 ∧ q_u ∈ K_base) :
    ∀ u ∈ K', ∀ z g, carayolSimilExtend h_D χ z (g * u) = carayolSimilExtend h_D χ z g := by
  intro u hu z g
  obtain ⟨e_g, q_g, hg⟩ := carayolSimilAdelic_factor_quat_cm g
  obtain ⟨e_u, q_u, hu_eq, he_u, hq_u⟩ := hK'_compat u hu
  rw [carayolSimilExtend_mul_cm_quat hω hχ z g u hg hu_eq, he_u, Units.val_one, one_smul,
    hh_K q_u hq_u, carayolSimilExtend_apply hω hχ z g hg]

lemma carayolSimilExtend_right_inv_proIwahori {D : QuatAlg F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d)) (hstar₁ : star w₁ ≠ w₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {K_base : Subgroup D.QuatAdelic} {K₀ : Subgroup (carayolSimilAdelic D d)}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {h_D : UpperHalfPlane → D.QuatAdelic → V}
    (hh_K' : ∀ u ∈ carayolProIwahoriAt D (w₁.below F) φ₁ K_base, ∀ z g, h_D z (g * u) = h_D z g)
    {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, h_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • h_D z g)
    {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    (hχ : ∀ a : (New.𝔸f F)ˣ, χ (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
    (hK₀_compat : ∀ u ∈ K₀, ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
      e_u ∈ New.idelesUnitOff ∅ ∧
      u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
        carayolQuatInclAdelic D (cmCompositum F d) q_u ∧
      χ e_u = 1 ∧ q_u ∈ K_base ∧ Valued.v (e_u.val w₁ - 1) < 1) :
    ∀ u ∈ carayolSimilProIwahoriAt w₁ φ₁ K₀, ∀ z g,
      carayolSimilExtend h_D χ z (g * u) = carayolSimilExtend h_D χ z g := by
  refine carayolSimilExtend_right_inv_of_compat hh_K' hω hχ fun u hu ↦ ?_
  obtain ⟨e_u, q_u, he_off, hu_eq, he_χ, hq_K, he_1⟩ := hK₀_compat u hu.1
  let incl := carayolLocFieldIncl d w₁
  let M_q := Units.map φ₁.toMonoidHom (D.evalAt (w₁.below F) q_u)
  have hloc : (carayolSimilLocalMatrixAt w₁ φ₁ u).val = e_u.val w₁ • M_q.val.map incl := by
    change carayolLocalAlgHomAt w₁ φ₁ (carayolEvalAtE D (cmCompositum F d) w₁ u.1.val) = _
    simp only [hu_eq, Units.val_mul, Units.coe_map, map_mul]
    have hcm_e : carayolLocalAlgHomAt w₁ φ₁ (carayolEvalAtE D (cmCompositum F d) w₁
        ((carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u.val)) = e_u.val w₁ • 1 := by
      have hce : carayolEvalAtE D (cmCompositum F d) w₁
          ((carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u.val) = ⟨e_u.val w₁, 0, 0, 0⟩ :=
        QuaternionAlgebra.ext rfl rfl rfl rfl
      rw [hce, carayolLocalAlgHomAt_smul]
    rw [hcm_e, carayolEvalAtE_quatInclAdelic, carayolLocalAlgHomAt_localQuatIncl, smul_mul_assoc, one_mul]; rfl
  have hv_e : Valued.v (e_u.val w₁) = 1 := New.mem_idelesUnitOff.mp he_off w₁ (Set.notMem_empty w₁)
  have he0 : e_u.val w₁ ≠ 0 := (Valuation.ne_zero_iff Valued.v).mp (by rw [hv_e]; exact one_ne_zero)
  have hv_einv : Valued.v (e_u.val w₁)⁻¹ = 1 := by rw [map_inv₀, hv_e, inv_one]
  have hpro_u := (proIwahori_iff_local (carayolSimilLocalMatrixAt w₁ φ₁ u)).mp hu.2
  have hmeq (i j : Fin 2) : incl (M_q.val i j) =
      (e_u.val w₁)⁻¹ * (carayolSimilLocalMatrixAt w₁ φ₁ u).val i j := by
    rw [hloc, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, ← mul_assoc, inv_mul_cancel₀ he0, one_mul]
  have hdiag_lt (i : Fin 2) (hi : Valued.v ((carayolSimilLocalMatrixAt w₁ φ₁ u).val i i - 1) < 1) :
      Valued.v (M_q.val i i - 1) < 1 := by
    have h_id : (e_u.val w₁)⁻¹ * (carayolSimilLocalMatrixAt w₁ φ₁ u).val i i - 1 =
        (e_u.val w₁)⁻¹ * (((carayolSimilLocalMatrixAt w₁ φ₁ u).val i i - 1) - (e_u.val w₁ - 1)) := by
      calc (e_u.val w₁)⁻¹ * (carayolSimilLocalMatrixAt w₁ φ₁ u).val i i - 1
          = (e_u.val w₁)⁻¹ * (carayolSimilLocalMatrixAt w₁ φ₁ u).val i i -
              (e_u.val w₁)⁻¹ * e_u.val w₁ := congrArg (_ - ·) (inv_mul_cancel₀ he0).symm
        _ = _ := by ring
    rw [← v_carayolLocFieldIncl_of_isSplit hstar₁, map_sub, map_one, hmeq i i, h_id,
      map_mul, hv_einv, one_mul]
    exact Valued.v.map_sub_lt hi he_1
  have hq_pro : carayolLocalMatrixAt D (w₁.below F) φ₁ q_u ∈ New.proIwahori :=
    (proIwahori_iff_local M_q).mpr
      ⟨fun i j ↦ by
        rw [← v_carayolLocFieldIncl_of_isSplit hstar₁, hmeq i j, map_mul, hv_einv, one_mul]; exact hpro_u.1 i j,
       by rw [← v_carayolLocFieldIncl_of_isSplit hstar₁, hmeq 1 0, map_mul, hv_einv, one_mul]; exact hpro_u.2.1,
       hdiag_lt 0 hpro_u.2.2.1, hdiag_lt 1 hpro_u.2.2.2⟩
  exact ⟨e_u, q_u, hu_eq, he_χ, ⟨hq_K, hq_pro⟩⟩

end RightInvariance

end Lib.HilbertGalois.Carayol
