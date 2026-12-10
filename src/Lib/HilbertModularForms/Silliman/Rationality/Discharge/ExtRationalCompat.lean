module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtAnalyticEval
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGAGACompat
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtRationalEval
public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupInterface
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartInj
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Rational Compatibility `rational_compat` for `C0_ext` (`ExtRationalCompat`)

Discharges `S3SubgroupModelData.rational_compat` for
`(Y0ℂ (C_ext_O ep), TauCeti.tensorPow (L0ℂ (C_ext_O ep)) (extIndexInOne ep * d))`
(`rational_compat_ext`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits MonoidalCategory NumberField
  NumberField.InfinitePlace Opposite Polynomial TauCeti TauCeti.AlgebraicGeometry TopologicalSpace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section RationalCompatDischarge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

private def y0GermAlgHom (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) :
    letI : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
    letI : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
    letI := y0CAlgebra ep (W_ℂ ep j.1)
    Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) →ₐ[ℂ] (Y0ℂ (C_ext_O ep)).functionField :=
  letI : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
  letI : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
  letI : Nonempty (W_ℂ ep j.1) := j.2
  letI := y0CAlgebra ep (W_ℂ ep j.1)
  { toFun s := (Y0ℂ (C_ext_O ep)).germToFunctionField (W_ℂ ep j.1) s
    map_one' := map_one _
    map_mul' := map_mul _
    map_zero' := map_zero _
    map_add' := map_add _
    commutes' c := by
      change ((Y0ℂ (C_ext_O ep)).germToFunctionField (W_ℂ ep j.1)).hom (algebraMap ℂ _ c) = _
      rw [y0CAlgebra_eq_baseRing, Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
        Scheme.baseRingToFunctionField_eq_comp_appLE ℂ (Y0ℂ (C_ext_O ep)) (W_ℂ ep j.1),
        Scheme.baseRingToStructurePresheaf_app_eq_appLE]; rfl }

theorem rational_compat_ext (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl)
    (pkg : ExtSheetPackage ep) {d : ℕ} (hd : 0 < d) :
    let Y := Y0ℂ (C_ext_O ep); let D := extIndexInOne ep * d; let hD := mul_pos (extIndexInOne_pos ep) hd
    let ℒ := TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D
    let j₀ : ExtNonemptyIdx ep := ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩
    letI : AlgebraicGeometry.IsIntegral Y := isIntegral_Y0ℂ_ext ep
    letI : Nonempty (W_ℂ ep j₀.1) := j₀.2; letI : Y.Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
    letI : Module ℂ Γ(ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ ℒ.obj ⊤
    let αSheet := pkg.hlifts.2.choose; let τSheet := pkg.hlifts.2.choose_spec.choose
    ∀ (f : ClassicalSubgroupForms pkg.Γ₀ (((D * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ)))
      (P_cov Q₀ : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
      (A : Fin pkg.e_deg → MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ),
      P_cov ≠ 0 → Q₀ ≠ 0 →
      (∀ x, MvPolynomial.eval x P_cov ≠ 0 → MvPolynomial.eval x Q₀ ≠ 0 ∧ ∀ ish : Fin pkg.e_deg,
        MvPolynomial.eval x Q₀ * ((f.1 (τSheet x ish) * (pkg.f₀ ^ extIndexInOne ep).1 (τSheet x ish)) /
            (pkg.f₀ ^ extIndexInOne ep).1 (τSheet x ish) ^ (d + 1)) =
          ∑ m : Fin pkg.e_deg, MvPolynomial.eval x (A m) * (αSheet x ish) ^ (m : ℕ)) →
      ∃ q : Y.functionField,
        (∀ s : Γ(ℒ.obj, ⊤),
          Scheme.Modules.rationalFunction ℒ.obj (t_ℂ ep hD j₀) (dense_W_ℂ_zero ep) ⊤ s = q →
            an_ext hF ep pkg hd s = f) ∧
        (∀ (j : ExtNonemptyIdx ep) [Nonempty (W_ℂ ep j.1)],
          ∃ (a b : Γ(Y, W_ℂ ep j.1)) (f_loc : HodgeFrame.HolomorphicOnOpen F (V_chart ep j.1)),
          b ≠ 0 ∧ evChart_ext ep j a = evChart_ext ep j b * f_loc ∧
          Y.germToFunctionField (W_ℂ ep j.1) b * q =
            Y.germToFunctionField (W_ℂ ep j.1) a *
              Scheme.Modules.rationalFunction ℒ.obj (t_ℂ ep hD j₀) (dense_W_ℂ_zero ep) (W_ℂ ep j.1)
                (Scheme.Modules.trivializationGenerator ℒ.obj (t_ℂ ep hD j))) := by
  intro Y D hD ℒ j₀ αSheet τSheet f P_cov Q₀ A hP_cov hQ₀ h_eq
  let : AlgebraicGeometry.IsIntegral Y := isIntegral_Y0ℂ_ext ep
  let : Nonempty (W_ℂ ep j₀.1) := j₀.2; let : Y.Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
  let : Finite (ExtIndex ep) := ep.instFiniteExt; let : Fintype (ExtIndex ep) := Fintype.ofFinite _
  let eExt := Fintype.equivFin (ExtIndex ep)
  let D_A := Finset.univ.sup fun m : Fin pkg.e_deg ↦ (A m).totalDegree
  let D_Q := Q₀.totalDegree; let D_P := pkg.P_α.totalDegree
  let rf0 := Scheme.Modules.rationalFunction ℒ.obj (t_ℂ ep hD j₀) (dense_W_ℂ_zero ep)
    (W_ℂ ep j₀.1) (s_gen_ℂ ep D j₀.1)
  have hs0_ne : s_gen_ℂ ep D j₀.1 ≠ 0 := fun h0 ↦ by
    have h10 : (1 : Γ(Y, W_ℂ ep j₀.1)) = 0 :=
      Scheme.Modules.injective_smul_of_le_nonvanishingLocus (nonvanishingLocus_s_gen_ℂ ep hD j₀.1)
        (by dsimp only; rw [h0, smul_zero, smul_zero])
    obtain ⟨z₀, hz₀⟩ := V_chart_zero_nonempty ep
    let : Algebra ℂ Γ(Y, W_ℂ ep j₀.1) := y0CAlgebra ep (W_ℂ ep j₀.1)
    have h := congrArg ((openHolEvalAlgHom hz₀).comp (evChart_ext ep j₀)) h10
    rw [map_one, map_zero] at h; exact one_ne_zero h
  have hrf0_ne : rf0 ≠ 0 :=
    (Scheme.Modules.rationalFunction_eq_zero_iff ℒ.obj (t_ℂ ep hD j₀) (dense_W_ℂ_zero ep)
      (W_ℂ ep j₀.1) (s_gen_ℂ ep D j₀.1)).not.mpr hs0_ne
  let q_u := (∑ m : Fin pkg.e_deg,
      MvPolynomial.eval₂Hom (algebraMap ℂ Y.functionField) (xAlg_ext ep pkg) (A m) *
        αAlg_ext ep pkg ^ (m : ℕ)) /
    MvPolynomial.eval₂Hom (algebraMap ℂ Y.functionField) (xAlg_ext ep pkg) Q₀
  let q := rf0 * q_u * Y.germToFunctionField (W_ℂ ep j₀.1) (extF0W ep pkg j₀) ^ D
  have hchart (j : ExtNonemptyIdx ep) :
      let : Nonempty (W_ℂ ep j.1) := j.2
      let : Algebra ℂ Γ(Y, W_ℂ ep j.1) := y0CAlgebra ep (W_ℂ ep j.1)
      let f0_j := extF0W ep pkg j; let fk_j := extFkW ep pkg j
      let αNum_j := mvpolyClearDen (fun k ↦ extRatioA ep j (eExt.symm k)) (fun _ ↦ f0_j)
        (MvPolynomial.rename eExt pkg.P_α) D_P
      let αDen_j := f0_j ^ (Fintype.card (ExtIndex ep) * D_P)
      let cQ_j := mvpolyClearDen fk_j (fun _ ↦ f0_j) Q₀ D_Q
      let cA_j (m : Fin pkg.e_deg) := mvpolyClearDen fk_j (fun _ ↦ f0_j) (A m) D_A
      let cSum_j := ∑ m : Fin pkg.e_deg, cA_j m * αNum_j ^ (m : ℕ) * αDen_j ^ (pkg.e_deg - (m : ℕ))
      let a'_j := f0_j ^ (Fintype.card (InfinitePlace F) * D_Q) * cSum_j * f0_j ^ D
      let b'_j := f0_j ^ (Fintype.card (InfinitePlace F) * D_A) * αDen_j ^ pkg.e_deg * cQ_j
      b'_j ≠ 0 ∧ evChart_ext ep j a'_j = evChart_ext ep j b'_j * f_std_holomorphic ep j D f ∧
        Y.germToFunctionField (W_ℂ ep j.1) b'_j * (q_u * Y.germToFunctionField (W_ℂ ep j.1) f0_j ^ D) =
          Y.germToFunctionField (W_ℂ ep j.1) a'_j := by
    intro _ _ f0_j fk_j αNum_j αDen_j cQ_j cA_j cSum_j a'_j b'_j
    let : Nonempty (W_ℂ ep j.1) := j.2
    let : Algebra ℂ Γ(Y, W_ℂ ep j.1) := y0CAlgebra ep (W_ℂ ep j.1)
    let : IsDomain Γ(Y, W_ℂ ep j.1) := (Y.germToFunctionField_injective (W_ℂ ep j.1)).isDomain _
    have hf0_ne : f0_j ≠ 0 := extF0W_ne_zero ep pkg j
    have hcQ_ne : cQ_j ≠ 0 := mvpolyClearDen_extF0W_ne_zero ep pkg j hQ₀ le_rfl
    have hb'_ne : b'_j ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hf0_ne)
      (pow_ne_zero _ (pow_ne_zero _ hf0_ne))) hcQ_ne
    have hff_eq : Y.germToFunctionField (W_ℂ ep j.1) b'_j *
        (q_u * Y.germToFunctionField (W_ℂ ep j.1) f0_j ^ D) = Y.germToFunctionField (W_ℂ ep j.1) a'_j := by
      let φ_j := y0GermAlgHom ep j
      have hφ0_ne : φ_j f0_j ≠ 0 :=
        (map_ne_zero_iff _ (Y.germToFunctionField_injective (W_ℂ ep j.1))).mpr hf0_ne
      have hx_rel (k : Fin (Fintype.card (InfinitePlace F))) :
          φ_j f0_j * xAlg_ext ep pkg k = φ_j (fk_j k) := by
        rw [← xAlg_ext_eq_on_chart ep pkg j k]
        exact mul_div_cancel₀ _ hφ0_ne
      have hα_rel (k : Fin (Fintype.card (ExtIndex ep))) :
          φ_j f0_j * (Y.germToFunctionField (W_ℂ ep j.1) (extRatioA ep j (eExt.symm k)) / φ_j f0_j) =
            φ_j (extRatioA ep j (eExt.symm k)) := mul_div_cancel₀ _ hφ0_ne
      have hcQ_ff : φ_j cQ_j = φ_j f0_j ^ (Fintype.card (InfinitePlace F) * D_Q) *
          MvPolynomial.eval₂Hom (algebraMap ℂ Y.functionField) (xAlg_ext ep pkg) Q₀ := by
        have hm := map_mvpolyClearDen φ_j fk_j (fun _ ↦ f0_j) (xAlg_ext ep pkg) hx_rel Q₀ le_rfl
        dsimp only [cQ_j] at hm ⊢
        rw [hm, Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm Q₀.totalDegree _]
      have hcA_ff (m : Fin pkg.e_deg) : φ_j (cA_j m) = φ_j f0_j ^ (Fintype.card (InfinitePlace F) * D_A) *
          MvPolynomial.eval₂Hom (algebraMap ℂ Y.functionField) (xAlg_ext ep pkg) (A m) := by
        have hm := map_mvpolyClearDen φ_j fk_j (fun _ ↦ f0_j) (xAlg_ext ep pkg) hx_rel (A m)
          (Finset.le_sup (f := fun n : Fin pkg.e_deg ↦ (A n).totalDegree) (Finset.mem_univ m))
        dsimp only [cA_j] at hm ⊢
        rw [hm, Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm D_A _]
      have hαNum_ff : φ_j αNum_j = φ_j αDen_j * αAlg_ext ep pkg := by
        have hm := map_mvpolyClearDen φ_j (fun k ↦ extRatioA ep j (eExt.symm k)) (fun _ ↦ f0_j)
          (fun k ↦ Y.germToFunctionField (W_ℂ ep j.1) (extRatioA ep j (eExt.symm k)) / φ_j f0_j)
          hα_rel (MvPolynomial.rename eExt pkg.P_α) (MvPolynomial.totalDegree_rename_le _ _)
        have hren : MvPolynomial.eval₂Hom (algebraMap ℂ Y.functionField)
              (fun k ↦ Y.germToFunctionField (W_ℂ ep j.1) (extRatioA ep j (eExt.symm k)) / φ_j f0_j)
              (MvPolynomial.rename eExt pkg.P_α) = αAlg_ext ep pkg := by
          rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
          convert αAlg_ext_eq_on_chart ep pkg j using 2; funext a; simp; rfl
        rw [hren, Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm pkg.P_α.totalDegree _] at hm
        dsimp only [αNum_j, αDen_j]; rw [hm, map_pow]
      have hcSum_ff : φ_j cSum_j = φ_j f0_j ^ (Fintype.card (InfinitePlace F) * D_A) *
          φ_j αDen_j ^ pkg.e_deg *
          ∑ m : Fin pkg.e_deg, MvPolynomial.eval₂Hom (algebraMap ℂ Y.functionField) (xAlg_ext ep pkg) (A m) *
            αAlg_ext ep pkg ^ (m : ℕ) := by
        dsimp only [cSum_j]; rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [map_mul, map_mul, map_pow, map_pow, hcA_ff, hαNum_ff, mul_pow]
        have hp : φ_j αDen_j ^ (m : ℕ) * φ_j αDen_j ^ (pkg.e_deg - (m : ℕ)) = φ_j αDen_j ^ pkg.e_deg := by
          rw [← pow_add, Nat.add_sub_cancel' m.2.le]
        rw [← hp]; ring
      have hQ_ff_ne : MvPolynomial.eval₂Hom (algebraMap ℂ Y.functionField) (xAlg_ext ep pkg) Q₀ ≠ 0 := by
        intro h0; apply hcQ_ne; apply Y.germToFunctionField_injective (W_ℂ ep j.1)
        exact (hcQ_ff.trans (by rw [h0, mul_zero])).trans (map_zero _).symm
      change φ_j b'_j * (q_u * φ_j f0_j ^ D) = φ_j a'_j
      have ha_ff : φ_j a'_j = φ_j f0_j ^ (Fintype.card (InfinitePlace F) * D_Q) *
          (φ_j f0_j ^ (Fintype.card (InfinitePlace F) * D_A) * φ_j αDen_j ^ pkg.e_deg *
            ∑ m : Fin pkg.e_deg, MvPolynomial.eval₂Hom (algebraMap ℂ Y.functionField) (xAlg_ext ep pkg) (A m) *
              αAlg_ext ep pkg ^ (m : ℕ)) * φ_j f0_j ^ D := by
        dsimp only [a'_j]; rw [map_mul, map_mul, map_pow, map_pow, hcSum_ff]
      have hb_ff : φ_j b'_j = φ_j f0_j ^ (Fintype.card (InfinitePlace F) * D_A) *
          φ_j αDen_j ^ pkg.e_deg *
          (φ_j f0_j ^ (Fintype.card (InfinitePlace F) * D_Q) *
            MvPolynomial.eval₂Hom (algebraMap ℂ Y.functionField) (xAlg_ext ep pkg) Q₀) := by
        dsimp only [b'_j]; rw [map_mul, map_mul, map_pow, map_pow, hcQ_ff]
      rw [ha_ff, hb_ff]
      exact (rat_clear_eq (φ_j f0_j) (φ_j αDen_j) _ _ (Fintype.card (InfinitePlace F)) D D_A D_Q
        pkg.e_deg hQ_ff_ne).symm
    exact ⟨hb'_ne, chart_a_b_good_eq hF ep pkg hd j f P_cov Q₀ A hP_cov hQ₀ αSheet τSheet
      pkg.hlifts.2.choose_spec.choose_spec.1 pkg.hlifts.2.choose_spec.choose_spec.2.1 h_eq, hff_eq⟩
  refine ⟨q, fun s hs ↦ ?_, fun j _ ↦ ?_⟩
  · obtain ⟨hb0, hev0, hff0⟩ := hchart j₀
    let : Algebra ℂ Γ(Y, W_ℂ ep j₀.1) := y0CAlgebra ep (W_ℂ ep j₀.1)
    let f0_0 := extF0W ep pkg j₀; let fk_0 := extFkW ep pkg j₀
    let αNum_0 := mvpolyClearDen (fun k ↦ extRatioA ep j₀ (eExt.symm k)) (fun _ ↦ f0_0)
      (MvPolynomial.rename eExt pkg.P_α) D_P
    let αDen_0 := f0_0 ^ (Fintype.card (ExtIndex ep) * D_P)
    let cQ_0 := mvpolyClearDen fk_0 (fun _ ↦ f0_0) Q₀ D_Q
    let cA_0 (m : Fin pkg.e_deg) := mvpolyClearDen fk_0 (fun _ ↦ f0_0) (A m) D_A
    let cSum_0 := ∑ m : Fin pkg.e_deg, cA_0 m * αNum_0 ^ (m : ℕ) * αDen_0 ^ (pkg.e_deg - (m : ℕ))
    let a'_0 := f0_0 ^ (Fintype.card (InfinitePlace F) * D_Q) * cSum_0 * f0_0 ^ D
    let b'_0 := f0_0 ^ (Fintype.card (InfinitePlace F) * D_A) * αDen_0 ^ pkg.e_deg * cQ_0
    have hrf_s : Scheme.Modules.rationalFunction ℒ.obj (t_ℂ ep hD j₀) (dense_W_ℂ_zero ep) ⊤ s =
        Y.germToFunctionField (W_ℂ ep j₀.1) (extractRatio_ℂ ep D j₀ s) * rf0 := by
      rw [← Scheme.Modules.rationalFunction_map ℒ.obj (t_ℂ ep hD j₀) (dense_W_ℂ_zero ep)
        (homOfLE le_top : W_ℂ ep j₀.1 ⟶ ⊤) s, extractRatio_ℂ_spec ep D j₀ s,
        Scheme.Modules.rationalFunction_smul]
    rw [hrf_s] at hs
    have hrat_s : Y.germToFunctionField (W_ℂ ep j₀.1) (extractRatio_ℂ ep D j₀ s) =
        q_u * Y.germToFunctionField (W_ℂ ep j₀.1) f0_0 ^ D :=
      mul_right_cancel₀ hrf0_ne (hs.trans (by dsimp only [q]; ring))
    have hring : b'_0 * extractRatio_ℂ ep D j₀ s = a'_0 :=
      Y.germToFunctionField_injective (W_ℂ ep j₀.1) <| by rw [map_mul, hrat_s]; exact hff0
    have hev_s := congrArg (evChart_ext ep j₀) hring
    rw [map_mul, hev0] at hev_s
    obtain ⟨z₀, hz₀⟩ := V_chart_zero_nonempty ep
    obtain ⟨z₁, -, hz₁, hbz₁⟩ := hevChart_loc_ext ep j₀ b'_0 hb0 z₀ hz₀ 1 one_pos
    have hb_cont : ContinuousAt
        (extendZero F (V_chart ep j₀.1) (evChart_ext ep j₀ b'_0).1) z₁ :=
      (evChart_ext ep j₀ b'_0).2.continuousOn.continuousAt ((isOpen_V_chart ep j₀.1).mem_nhds hz₁)
    have hbz₁' : extendZero F (V_chart ep j₀.1) (evChart_ext ep j₀ b'_0).1 z₁ ≠ 0 := by
      rwa [extendZero_apply_of_mem _ hz₁]
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem ((isOpen_V_chart ep j₀.1).mem_nhds hz₁) (hb_cont.eventually_ne hbz₁'))
    let diff : HolomorphicHalfSpaceRing F :=
      anFun_ℂ ep hD s - ⟨f.1, (mem_classicalSubgroupForms_iff.mp f.2).2.1⟩
    suffices h0 : diff = 0 from Subtype.ext (funext fun τ ↦ sub_eq_zero.mp
      (congrArg (fun g : HolomorphicHalfSpaceRing F ↦ g.1 τ) h0))
    by_contra hdiff_ne
    obtain ⟨z₂, hz₂_ball, hdz₂⟩ := halfSpaceSet_restrict_ne_zero hdiff_ne hr fun u hu ↦ (hr_sub hu).1.1
    have hz₂ := (hr_sub hz₂_ball).1
    have hbz₂ : (evChart_ext ep j₀ b'_0).eval hz₂ ≠ 0 := by
      have h := (hr_sub hz₂_ball).2; rwa [Set.mem_ofPred_eq, extendZero_apply_of_mem _ hz₂] at h
    have hev2 := congrArg (fun g : HodgeFrame.HolomorphicOnOpen F _ ↦ g.eval hz₂) hev_s
    rw [HolomorphicOnOpen.eval_mul, HolomorphicOnOpen.eval_mul] at hev2
    have h_eq2 := mul_left_cancel₀ hbz₂ hev2
    change (evChart_ext ep j₀ (extractRatio_ℂ ep D j₀ s)).eval hz₂ =
      f.1 (fun w ↦ UpperHalfPlane.ofComplex (z₂ w)) /
        (rmExtNullForm ep j₀.1).1 (fun w ↦ UpperHalfPlane.ofComplex (z₂ w)) ^ D at h_eq2
    apply hdz₂
    change (anFun_ℂ ep hD s).1 (fun w ↦ UpperHalfPlane.ofComplex (z₂ w)) -
      f.1 (fun w ↦ UpperHalfPlane.ofComplex (z₂ w)) = 0
    rw [anFun_ℂ_eq_chart ep hD s j₀ hz₂, h_eq2, div_mul_cancel₀ _ (pow_ne_zero D hz₂.2), sub_self]
  · obtain ⟨hbj, hevj, hffj⟩ := hchart j
    obtain ⟨u_j, hu_j⟩ := exists_unit_smul_trivializationGenerator_t_ℂ ep hD j
    let : Algebra ℂ Γ(Y, W_ℂ ep j.1) := y0CAlgebra ep (W_ℂ ep j.1)
    let f0_j := extF0W ep pkg j; let fk_j := extFkW ep pkg j
    let αNum_j := mvpolyClearDen (fun k ↦ extRatioA ep j (eExt.symm k)) (fun _ ↦ f0_j)
      (MvPolynomial.rename eExt pkg.P_α) D_P
    let αDen_j := f0_j ^ (Fintype.card (ExtIndex ep) * D_P)
    let cQ_j := mvpolyClearDen fk_j (fun _ ↦ f0_j) Q₀ D_Q
    let cA_j (m : Fin pkg.e_deg) := mvpolyClearDen fk_j (fun _ ↦ f0_j) (A m) D_A
    let cSum_j := ∑ m : Fin pkg.e_deg, cA_j m * αNum_j ^ (m : ℕ) * αDen_j ^ (pkg.e_deg - (m : ℕ))
    let a'_j := f0_j ^ (Fintype.card (InfinitePlace F) * D_Q) * cSum_j * f0_j ^ D
    let b'_j := f0_j ^ (Fintype.card (InfinitePlace F) * D_A) * αDen_j ^ pkg.e_deg * cQ_j
    refine ⟨(u_j : Γ(Y, W_ℂ ep j.1)) * a'_j, b'_j,
      evChart_ext ep j (u_j : Γ(Y, W_ℂ ep j.1)) * f_std_holomorphic ep j D f, hbj, ?_, ?_⟩
    · rw [map_mul, hevj]; ring
    · have htriv_rf : Scheme.Modules.rationalFunction ℒ.obj (t_ℂ ep hD j₀) (dense_W_ℂ_zero ep)
            (W_ℂ ep j.1) (Scheme.Modules.trivializationGenerator ℒ.obj (t_ℂ ep hD j)) =
          Y.germToFunctionField (W_ℂ ep j.1) ((u_j⁻¹ : (Γ(Y, W_ℂ ep j.1))ˣ) : Γ(Y, W_ℂ ep j.1)) *
            (Y.germToFunctionField (W_ℂ ep j₀.1) (extRatioA ep j₀ j.1) ^ D * rf0) := by
        have h1 : Scheme.Modules.trivializationGenerator ℒ.obj (t_ℂ ep hD j) =
            ((u_j⁻¹ : (Γ(Y, W_ℂ ep j.1))ˣ) : Γ(Y, W_ℂ ep j.1)) • s_gen_ℂ ep D j.1 := by
          rw [hu_j, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
        rw [h1, Scheme.Modules.rationalFunction_smul, rationalFunction_s_gen_ℂ ep hD j]
      have h_ov : Y.germToFunctionField (W_ℂ ep j.1) f0_j *
            Y.germToFunctionField (W_ℂ ep j₀.1) (extRatioA ep j₀ j.1) =
          Y.germToFunctionField (W_ℂ ep j₀.1) (extF0W ep pkg j₀) := by
        let W : Y.Opens := W_ℂ ep j₀.1 ⊓ W_ℂ ep j.1
        have hW_ne : Nonempty W := Opens.nonempty_coeSort.mpr
          (((dense_W_ℂ_zero ep).inter_open_nonempty _ (W_ℂ ep j.1).isOpen
            (Opens.nonempty_coeSort.mp j.2)).imp fun _ h ↦ ⟨h.2, h.1⟩)
        have h0 := congrArg ((Y0ℂ (C_ext_O ep)).germToFunctionField W) (extF0W_overlap ep pkg j)
        rw [map_mul, (Y0ℂ (C_ext_O ep)).presheaf.germ_res_apply,
          (Y0ℂ (C_ext_O ep)).presheaf.germ_res_apply,
          (Y0ℂ (C_ext_O ep)).presheaf.germ_res_apply] at h0
        exact h0
      have hu_inv : Y.germToFunctionField (W_ℂ ep j.1) (u_j : Γ(Y, W_ℂ ep j.1)) *
            Y.germToFunctionField (W_ℂ ep j.1) ((u_j⁻¹ : (Γ(Y, W_ℂ ep j.1))ˣ) : Γ(Y, W_ℂ ep j.1)) = 1 := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      rw [htriv_rf, map_mul (Y.germToFunctionField (W_ℂ ep j.1)).hom (u_j : Γ(Y, W_ℂ ep j.1)) a'_j]
      calc Y.germToFunctionField (W_ℂ ep j.1) b'_j * q
          = (Y.germToFunctionField (W_ℂ ep j.1) b'_j *
              (q_u * Y.germToFunctionField (W_ℂ ep j.1) f0_j ^ D)) *
              (Y.germToFunctionField (W_ℂ ep j₀.1) (extRatioA ep j₀ j.1) ^ D * rf0) := by
            dsimp only [q]; rw [← h_ov, mul_pow]; ring
        _ = Y.germToFunctionField (W_ℂ ep j.1) a'_j *
              (Y.germToFunctionField (W_ℂ ep j₀.1) (extRatioA ep j₀ j.1) ^ D * rf0) := by rw [hffj]
        _ = (Y.germToFunctionField (W_ℂ ep j.1) (u_j : Γ(Y, W_ℂ ep j.1)) *
              Y.germToFunctionField (W_ℂ ep j.1) ((u_j⁻¹ : (Γ(Y, W_ℂ ep j.1))ˣ) : Γ(Y, W_ℂ ep j.1))) *
              (Y.germToFunctionField (W_ℂ ep j.1) a'_j *
                (Y.germToFunctionField (W_ℂ ep j₀.1) (extRatioA ep j₀ j.1) ^ D * rf0)) := by
            rw [hu_inv, one_mul]
        _ = _ := by ring

end RationalCompatDischarge

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
