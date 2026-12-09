module

public import Lib.HilbertModularForms.Geometry.Compactification.PolyGrowthExtension
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartEval
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartNorm
public import TauCeti.Analysis.Complex.RiemannExtension
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Holomorphic Extension `evChart_ext` on `Y0ℂ` (`ExtChartExtend`)

1. `algebraMap_affine_W_ℂ_injective`: for any affine open `U_O` of `(C_ext_O ep).scheme.left`,
   `(ν0ℂ ep).appLE _ _ _ : Γ(C_ext_ℂ ep, p⁻¹ᵁ U_O) →+* Γ(Y0ℂ, pY0ℂ⁻¹ᵁ ν⁻¹ᵁ U_O)` is injective.
2. `evChart_ext`: `ℂ`-algebra homomorphism `Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) →ₐ[ℂ] HolomorphicOnOpen F (V_chart ep j.1)`.
3. `evChart_ext_comp_ν0ℂ`: compatibility with `evC_ext`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits NumberField NumberField.InfinitePlace
  Opposite TauCeti TauCeti.AlgebraicGeometry TopologicalSpace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField Polynomial TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section ChartExtension

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

lemma instIsDomainVO (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) :
    IsDomain Γ((C_ext_O ep).scheme.left, V_O ep j.1) :=
  let _ : AlgebraicGeometry.IsIntegral (C_ext_O ep).scheme.left := isIntegral_rmExtNullClosure (C_ext_O ep)
  let _ : Nonempty (V_O ep j.1) := nonempty_V_O_of_nonempty_W_ℂ ep j.1 j.2
  ((C_ext_O ep).scheme.left.germToFunctionField_injective (V_O ep j.1)).isDomain _

private lemma appLE_fromNormalization_injective (ep : ExtParams P 𝔫 cl)
    (U_O : (C_ext_O ep).scheme.left.Opens) (hU_ne : Nonempty U_O) :
    Function.Injective (letI := isIntegral_rmExtNullClosure (C_ext_O ep);
      ((C_ext_O ep).scheme.left.fromSpecStalk (genericPoint _)).fromNormalization.appLE
        U_O (_ ⁻¹ᵁ U_O) le_rfl).hom := by
  have : AlgebraicGeometry.IsIntegral (C_ext_O ep).scheme.left := isIntegral_rmExtNullClosure (C_ext_O ep)
  let C := (C_ext_O ep).scheme.left
  let f := C.fromSpecStalk (genericPoint C)
  have hgenV : genericPoint C ∈ U_O := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _
  have htop : f ⁻¹ᵁ U_O = ⊤ := TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_top hgenV
  have htopW : f.toNormalization ⁻¹ᵁ (f.fromNormalization ⁻¹ᵁ U_O) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage, f.toNormalization_fromNormalization, htop]
  let S := C.presheaf.stalk (genericPoint C)
  have hcomp : f.fromNormalization.appLE U_O (f.fromNormalization ⁻¹ᵁ U_O) le_rfl ≫
      f.toNormalization.appLE (f.fromNormalization ⁻¹ᵁ U_O) ⊤ htopW.ge = f.appLE U_O ⊤ htop.ge := by
    rw [Scheme.Hom.appLE_comp_appLE]; congr 1; exact f.toNormalization_fromNormalization
  have h_germ : f.appLE U_O ⊤ htop.ge ≫ (Scheme.ΓSpecIso S).hom = C.germToFunctionField U_O := by
    dsimp only [Scheme.Hom.appLE, C, S]
    have hm : (Spec ((C_ext_O ep).scheme.left.presheaf.stalk (genericPoint _))).presheaf.map
          (homOfLE (le_top : f ⁻¹ᵁ U_O ≤ ⊤)).op ≫
        (Spec _).presheaf.map (homOfLE htop.ge).op = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 _)]
      exact CategoryTheory.Functor.map_id _ _
    rw [Scheme.fromSpecStalk_app hgenV]
    simp only [Category.assoc]
    rw [← Category.assoc ((Spec _).presheaf.map (homOfLE _).op) _ (Scheme.ΓSpecIso _).hom,
      hm, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  intro a b hab
  have h1 (x : Γ(C, U_O)) : ((f.toNormalization.appLE _ ⊤ htopW.ge ≫ (Scheme.ΓSpecIso S).hom).hom)
      ((f.fromNormalization.appLE U_O (f.fromNormalization ⁻¹ᵁ U_O) le_rfl).hom x) =
      C.germToFunctionField U_O x := by
    rw [← h_germ, ← hcomp, Category.assoc]; rfl
  exact @Scheme.germToFunctionField_injective C _ U_O hU_ne a b
    ((h1 a).symm.trans ((congrArg _ hab).trans (h1 b)))

lemma algebraMap_affine_W_ℂ_injective (ep : ExtParams P 𝔫 cl)
    (U_O : (C_ext_O ep).scheme.left.Opens) (hU : IsAffineOpen U_O)
    {W_ℂ' : (Y0ℂ (C_ext_O ep)).Opens}
    (hW_eq : W_ℂ' = pY0ℂ ep ⁻¹ᵁ (ν0Ext (C_ext_O ep) ⁻¹ᵁ U_O)) :
    have hle : W_ℂ' ≤ ν0ℂ ep ⁻¹ᵁ (pC_extℂ ep ⁻¹ᵁ U_O) := by
      rw [hW_eq, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ν0ℂ_fst]
    Function.Injective ((ν0ℂ ep).appLE (pC_extℂ ep ⁻¹ᵁ U_O) W_ℂ' hle).hom := by
  intro hle
  subst hW_eq
  let U_ℂ := pC_extℂ ep ⁻¹ᵁ U_O
  let W_O := ν0Ext (C_ext_O ep) ⁻¹ᵁ U_O
  by_cases hU_ne : Nonempty U_O
  · have hνO_inj : Function.Injective ((ν0Ext (C_ext_O ep)).appLE U_O W_O le_rfl).hom :=
      appLE_fromNormalization_injective ep U_O hU_ne
    let K := K_ext ep
    let _ : Algebra (O_ext ep) K := inferInstance
    let _ : Algebra K ℂ := (IsFractionRing.lift (hιO_ext ep)).toAlgebra
    have : IsScalarTower (O_ext ep) K ℂ := IsScalarTower.of_algebraMap_eq fun o ↦
      (IsFractionRing.lift_algebraMap (hιO_ext ep) o).symm
    have : Module.Flat (O_ext ep) K := IsLocalization.flat K (O_ext ep)⁰
    have : Module.Flat K ℂ := inferInstance
    have hFlatC : Module.Flat (O_ext ep) ℂ := Module.Flat.trans (O_ext ep) K ℂ
    have : TauCeti.Ring.IsUniversallyJapanese (O_ext ep) := isUniversallyJapanese_O_ext ep
    have : IsFinite (ν0Ext (C_ext_O ep)) := isFinite_ν0Ext (C_ext_O ep)
    have hW_aff : IsAffineOpen W_O := hU.preimage (ν0Ext (C_ext_O ep))
    let _ := openAlgebraO (C_ext_O ep).scheme.hom U_O
    let _ := bcOpenAlgebraO (C_ext_O ep).scheme.hom ℂ U_ℂ
    let _ := openAlgebraO (sY0Ext (C_ext_O ep)) W_O
    let _ := bcOpenAlgebraO (sY0Ext (C_ext_O ep)) ℂ (pY0ℂ ep ⁻¹ᵁ W_O)
    let eA := pullbackTensorEquivOfIsAffineOpen (s := (C_ext_O ep).scheme.hom) (R' := ℂ) hU
    let eB := pullbackTensorEquivOfIsAffineOpen (s := sY0Ext (C_ext_O ep)) (R' := ℂ) hW_aff
    let νO := ((ν0Ext (C_ext_O ep)).appLE U_O W_O le_rfl).hom
    let νO_lin : Γ((C_ext_O ep).scheme.left, U_O) →ₗ[O_ext ep] Γ(Y0Ext_O ep, W_O) :=
      { toFun := νO
        map_add' := map_add _
        map_smul' o a := by
          change νO (algebraMap (O_ext ep) _ o * a) = algebraMap (O_ext ep) _ o * νO a
          rw [map_mul]; congr 1
          have hcomp := Scheme.Hom.appLE_comp_appLE (ν0Ext (C_ext_O ep)) (C_ext_O ep).scheme.hom
            ⊤ U_O W_O (le_top : U_O ≤ (C_ext_O ep).scheme.hom ⁻¹ᵁ ⊤) le_rfl
          exact ConcreteCategory.congr_hom hcomp ((Scheme.ΓSpecIso (.of (O_ext ep))).inv o) }
    have hten_inj : Function.Injective (LinearMap.rTensor ℂ νO_lin) :=
      Module.Flat.rTensor_preserves_injective_linearMap νO_lin hνO_inj
    have h_eq (t : Γ((C_ext_O ep).scheme.left, U_O) ⊗[O_ext ep] ℂ) :
        ((ν0ℂ ep).appLE U_ℂ (pY0ℂ ep ⁻¹ᵁ W_O) hle).hom (eA t) = eB (LinearMap.rTensor ℂ νO_lin t) := by
      induction t using TensorProduct.inductionOn with
      | tmul a c =>
        rw [LinearMap.rTensor_tmul]
        change ((ν0ℂ ep).appLE _ _ _).hom (pullbackTensorHom _ ℂ U_O (a ⊗ₜ c)) =
          pullbackTensorHom _ ℂ W_O (νO a ⊗ₜ c)
        rw [pullbackTensorHom_tmul, pullbackTensorHom_tmul, map_mul]; congr 1
        · have hL : (pC_extℂ ep).app U_O ≫ (ν0ℂ ep).appLE U_ℂ (pY0ℂ ep ⁻¹ᵁ W_O) hle =
              (ν0Ext (C_ext_O ep)).appLE U_O W_O le_rfl ≫ (pY0ℂ ep).app W_O := by
            rw [Scheme.Hom.app_eq_appLE (pC_extℂ ep), Scheme.Hom.app_eq_appLE (pY0ℂ ep),
              Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
            congr 1; exact ν0ℂ_fst ep
          exact ConcreteCategory.congr_hom hL a
        · have h1 : toOpenR' (C_ext_O ep).scheme.hom ℂ U_ℂ c =
              (sC_extℂ ep).appLE ⊤ U_ℂ (le_top : U_ℂ ≤ sC_extℂ ep ⁻¹ᵁ ⊤)
                ((Scheme.ΓSpecIso (.of ℂ)).inv c) := rfl
          have h2 : toOpenR' (sY0Ext (C_ext_O ep)) ℂ (pY0ℂ ep ⁻¹ᵁ W_O) c =
              (sY0ℂ ep).appLE ⊤ (pY0ℂ ep ⁻¹ᵁ W_O) (le_top : pY0ℂ ep ⁻¹ᵁ W_O ≤ sY0ℂ ep ⁻¹ᵁ ⊤)
                ((Scheme.ΓSpecIso (.of ℂ)).inv c) := rfl
          rw [h1, h2]
          have hR := (Scheme.Hom.appLE_comp_appLE (ν0ℂ ep) (sC_extℂ ep) ⊤ U_ℂ (pY0ℂ ep ⁻¹ᵁ W_O)
            (le_top : U_ℂ ≤ sC_extℂ ep ⁻¹ᵁ ⊤) hle).trans (by rw [ν0ℂ_snd ep])
          change ((ν0ℂ ep).appLE U_ℂ (pY0ℂ ep ⁻¹ᵁ W_O) hle).hom
              (((sC_extℂ ep).appLE ⊤ U_ℂ _).hom _) = _
          rw [← CommRingCat.comp_apply, hR]
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    intro x y hxy
    rw [← eA.apply_symm_apply x, ← eA.apply_symm_apply y, h_eq, h_eq] at hxy
    exact eA.symm.injective (hten_inj (eB.injective hxy))
  · intro x y _
    exact TopCat.Presheaf.section_ext (C_ext_ℂ ep).sheaf U_ℂ x y fun u hu ↦
      (hU_ne ⟨⟨pC_extℂ ep u, hu⟩⟩).elim

lemma algebraMap_W_ℂ_injective (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) :
    Function.Injective ((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1)
      (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom :=
  algebraMap_affine_W_ℂ_injective ep (V_O ep j.1) (isAffineOpen_V_O ep j.1)
    (congrArg (pY0ℂ ep ⁻¹ᵁ ·) (W_ext_eq_preimage_V_O ep j.1))

lemma eq_of_mul_evC_eq (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep)
    (q : Γ((C_ext_O ep).scheme.left, V_O ep j.1)) (hq : q ≠ 0)
    {H₁ H₂ : HolomorphicOnOpen F (V_chart ep j.1)}
    (hmul : evC_ext ep j.1 ((pC_extℂ ep).app (V_O ep j.1) q) * H₁ =
      evC_ext ep j.1 ((pC_extℂ ep).app (V_O ep j.1) q) * H₂) :
    H₁ = H₂ := by
  ext z₀ hz₀
  by_contra hne
  have hcont : ContinuousAt (fun z ↦ extendZero F (V_chart ep j.1) H₁.1 z -
      extendZero F (V_chart ep j.1) H₂.1 z) z₀ :=
    (H₁.2.continuousOn.continuousAt ((isOpen_V_chart ep j.1).mem_nhds hz₀)).sub
      (H₂.2.continuousOn.continuousAt ((isOpen_V_chart ep j.1).mem_nhds hz₀))
  have hne0 : extendZero F (V_chart ep j.1) H₁.1 z₀ -
      extendZero F (V_chart ep j.1) H₂.1 z₀ ≠ 0 := by
    rw [extendZero_apply_of_mem _ hz₀, extendZero_apply_of_mem _ hz₀]
    exact sub_ne_zero.mpr hne
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (hcont.eventually_ne hne0)
  obtain ⟨z₁, hz₁_ball, hz₁, hqz₁⟩ := holomorphic_nz_of_ne_zero_V_O ep j.1 q hq z₀ hz₀ r hr
  have hev := congrArg (fun h : HolomorphicOnOpen F (V_chart ep j.1) ↦ h.eval hz₁) hmul
  have heq : H₁.eval hz₁ = H₂.eval hz₁ := mul_left_cancel₀ hqz₁ (by simpa using hev)
  have hdiff := hr_sub hz₁_ball
  simp only [Set.mem_ofPred_eq, extendZero_apply_of_mem _ hz₁] at hdiff
  exact hdiff (sub_eq_zero.mpr heq)

lemma exists_holomorphic_extension_W_ℂ (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep)
    (s : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)) :
    ∃ (G : HolomorphicOnOpen F (V_chart ep j.1)),
      ∀ (q : Γ((C_ext_O ep).scheme.left, V_O ep j.1)) (p : Γ(C_ext_ℂ ep, V_ℂ ep j.1)),
        q ≠ 0 →
        ((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1) (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom
          ((pC_extℂ ep).app (V_O ep j.1) q) * s =
          ((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1) (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom p →
        evC_ext ep j.1 ((pC_extℂ ep).app (V_O ep j.1) q) * G = evC_ext ep j.1 p := by
  let _ := ((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1) (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom.toAlgebra
  obtain ⟨hInt, q₀, p₀, hq₀, hqp₀⟩ := exists_integral_and_denom_W_ℂ ep j s
  obtain ⟨P, hPm, hPs⟩ := hInt
  let _ := cExtCAlgebra ep (V_ℂ ep j.1)
  let q₀' : Γ(C_ext_ℂ ep, V_ℂ ep j.1) := (pC_extℂ ep).app (V_O ep j.1) q₀
  let q₀_hol := evC_ext ep j.1 q₀'
  let p₀_hol := evC_ext ep j.1 p₀
  let U := V_chart ep j.1
  let g : Unit → (InfinitePlace F → ℂ) → ℂ := fun _ z ↦ extendZero F U q₀_hol.1 z
  have hg_an : ∀ i, AnalyticOnNhd ℂ (g i) U := fun _ z₀ hz₀ ↦ by
    refine (evC_ext_analyticAt ep j.1 q₀' hz₀).congr ?_
    filter_upwards [(isOpen_V_chart ep j.1).mem_nhds hz₀] with z hz
    change ofSection q₀' (.of ℂ) (ptC_of_V_chart ep z) = extendZero F U q₀_hol.1 z
    rw [extendZero_apply_of_mem U hz]; rfl
  let A := {z | ∀ i, g i z = 0}
  let f : (InfinitePlace F → ℂ) → ℂ := fun z ↦ extendZero F U p₀_hol.1 z / extendZero F U q₀_hol.1 z
  have hf_diff : DifferentiableOn ℂ f (U \ A) := fun z ⟨hzU, hzA⟩ ↦
    ((p₀_hol.2 z hzU).mono Set.sdiff_subset).mul
      (((q₀_hol.2 z hzU).mono Set.sdiff_subset).inv (fun h0 ↦ hzA fun _ ↦ h0))
  have hP_pos : 1 ≤ P.natDegree := by
    by_contra h0
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPm (by omega)
    rw [hP1, Polynomial.eval₂_one] at hPs
    have : Nonempty (W_ℂ ep j.1) := j.2
    have : IsIntegrallyClosed Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) := isIntegrallyClosed_W_ℂ ep j.1
    exact one_ne_zero hPs
  let E : Γ(C_ext_ℂ ep, V_ℂ ep j.1) :=
    ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * p₀ ^ m * q₀' ^ (P.natDegree - m)
  let φ := algebraMap Γ(C_ext_ℂ ep, V_ℂ ep j.1) Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)
  have hE0 : E = 0 := algebraMap_W_ℂ_injective ep j <| by
    change φ E = φ 0
    rw [map_zero, ← mul_zero (φ q₀' ^ P.natDegree), ← hPs, map_sum, Polynomial.eval₂_eq_sum_range,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp only [map_mul, map_pow]
    have hpow : φ p₀ ^ m * φ q₀' ^ (P.natDegree - m) = φ q₀' ^ P.natDegree * s ^ m := by
      rw [← hqp₀, mul_pow, mul_right_comm (φ q₀' ^ m), ← pow_add, Nat.add_sub_cancel' hm_le]
    change φ (P.coeff m) * φ p₀ ^ m * φ q₀' ^ (P.natDegree - m) =
      φ q₀' ^ P.natDegree * (φ (P.coeff m) * s ^ m)
    rw [mul_assoc, hpow]; ring
  have hf_bdd : ∀ x ∈ U, ∃ V ∈ 𝓝 x, BddAbove (norm ∘ f '' (V \ A)) := fun x hx ↦ by
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp ((isOpen_V_chart ep j.1).mem_nhds hx)
    let r := r₀ / 2
    have hcb : Metric.closedBall x r ⊆ U := fun z hz ↦
      hr₀_sub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hr₀)))
    have hbd (m : ℕ) : ∃ C : ℝ, ∀ z ∈ Metric.closedBall x r,
        ‖extendZero F U (evC_ext ep j.1 (P.coeff m)).1 z‖ ≤ C := by
      obtain ⟨C, hC⟩ := ((isCompact_closedBall x r).image_of_continuousOn
        ((evC_ext ep j.1 (P.coeff m)).2.continuousOn.mono hcb).norm).bddAbove
      exact ⟨C, fun z hz ↦ hC ⟨z, hz, rfl⟩⟩
    choose C hC using hbd
    refine ⟨Metric.ball x r, Metric.ball_mem_nhds x (half_pos hr₀),
      1 + ∑ m ∈ Finset.range P.natDegree, C m, ?_⟩
    rintro _ ⟨z, ⟨hzb, hzA⟩, rfl⟩
    have hzU : z ∈ U := hcb (Metric.ball_subset_closedBall hzb)
    have hqz : extendZero F U q₀_hol.1 z ≠ 0 := fun h0 ↦ hzA fun _ ↦ h0
    let evz : Γ(C_ext_ℂ ep, V_ℂ ep j.1) →+* ℂ :=
      { toFun := fun a ↦ extendZero F U (evC_ext ep j.1 a).1 z
        map_one' := by simp [extendZero_apply_of_mem U hzU]
        map_mul' a b := by simp [extendZero_apply_of_mem U hzU]
        map_zero' := by simp [extendZero_apply_of_mem U hzU]
        map_add' a b := by simp [extendZero_apply_of_mem U hzU] }
    let Pz : ℂ[X] := P.map evz
    have hPz_deg : Pz.natDegree = P.natDegree := hPm.natDegree_map evz
    have hPz_lc : Pz.leadingCoeff = 1 := (hPm.map evz).leadingCoeff
    have hPz_root : Pz.eval (f z) = 0 := by
      have hEz : evz E = 0 := by rw [hE0, map_zero]
      have hmul : evz q₀' ^ P.natDegree * Pz.eval (f z) = 0 := by
        rw [← hEz, Polynomial.eval_eq_sum_range, hPz_deg, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_le : m ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        simp only [Pz, Polynomial.coeff_map, map_mul, map_pow, f]
        change evz q₀' ^ P.natDegree * (evz (P.coeff m) * (evz p₀ / evz q₀') ^ m) =
          evz (P.coeff m) * evz p₀ ^ m * evz q₀' ^ (P.natDegree - m)
        have hpow : evz q₀' ^ P.natDegree = evz q₀' ^ m * evz q₀' ^ (P.natDegree - m) := by
          rw [← pow_add, Nat.add_sub_cancel' hm_le]
        rw [div_pow, hpow]
        calc (evz q₀' ^ m * evz q₀' ^ (P.natDegree - m)) * (evz (P.coeff m) * (evz p₀ ^ m / evz q₀' ^ m)) =
            (evz (P.coeff m) * evz p₀ ^ m * evz q₀' ^ (P.natDegree - m)) * (evz q₀' ^ m / evz q₀' ^ m) := by ring
          _ = evz (P.coeff m) * evz p₀ ^ m * evz q₀' ^ (P.natDegree - m) := by
            have hqz_pow : evz q₀' ^ m ≠ 0 := pow_ne_zero m hqz
            rw [div_self hqz_pow, mul_one]
      exact mul_left_cancel₀ (pow_ne_zero _ hqz) (hmul.trans (mul_zero _).symm)
    have hcb_bd := cauchy_root_bound (hPz_deg ▸ hP_pos) hPz_root
    rw [hPz_lc, norm_one, one_mul, hPz_deg] at hcb_bd
    refine hcb_bd.trans (add_le_add_right (Finset.sum_le_sum fun m _ ↦ ?_) 1)
    simpa [Pz, evz] using hC m z (Metric.ball_subset_closedBall hzb)
  obtain ⟨G_fn, hG_an, hG_eq⟩ := exists_analyticOnNhd_eqOn_sdiff_setOf_forall_eq_zero
    (isOpen_V_chart ep j.1) hg_an hf_diff hf_bdd
  let G : HolomorphicOnOpen F U :=
    ⟨fun z ↦ G_fn z.1, fun z₀ hz₀ ↦ ((hG_an z₀ hz₀).congr (Filter.EventuallyEq.symm <| by
      filter_upwards [(isOpen_V_chart ep j.1).mem_nhds hz₀] with z hz
      exact extendZero_apply_of_mem U hz)).differentiableAt.differentiableWithinAt⟩
  have hG₀ : q₀_hol * G = p₀_hol := by
    ext z₀ hz₀; by_contra hne
    have hcont : ContinuousAt (fun z ↦ extendZero F U (q₀_hol * G - p₀_hol).1 z) z₀ :=
      (q₀_hol * G - p₀_hol).2.continuousOn.continuousAt ((isOpen_V_chart ep j.1).mem_nhds hz₀)
    have hne0 : extendZero F U (q₀_hol * G - p₀_hol).1 z₀ ≠ 0 := by
      rw [extendZero_apply_of_mem _ hz₀]; exact sub_ne_zero.mpr hne
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (hcont.eventually_ne hne0)
    obtain ⟨z₁, hz₁_ball, hz₁, hqz₁⟩ := holomorphic_nz_of_ne_zero_V_O ep j.1 q₀ hq₀ z₀ hz₀ r hr
    have hG_z₁ : G.eval hz₁ = p₀_hol.eval hz₁ / q₀_hol.eval hz₁ := by
      change G_fn z₁ = _
      rw [hG_eq ⟨hz₁, fun hA ↦ by
        have h := hA (); simp only [g, extendZero_apply_of_mem U hz₁] at h
        exact hqz₁ (by change q₀_hol.eval hz₁ = 0; exact h)⟩]
      simp [f, extendZero_apply_of_mem U hz₁, HolomorphicOnOpen.eval]
    have hdiff := hr_sub hz₁_ball
    simp only [Set.mem_ofPred_eq, extendZero_apply_of_mem U hz₁] at hdiff
    apply hdiff; change q₀_hol.eval hz₁ * G.eval hz₁ - p₀_hol.eval hz₁ = 0
    rw [hG_z₁, mul_div_cancel₀ _ hqz₁, sub_self]
  refine ⟨G, fun q p hq hrel ↦ ?_⟩
  have hrelC : (pC_extℂ ep).app (V_O ep j.1) q * p₀ = q₀' * p :=
    algebraMap_W_ℂ_injective ep j <| by
      change φ ((pC_extℂ ep).app (V_O ep j.1) q * p₀) = φ (q₀' * p)
      rw [map_mul, map_mul, ← hqp₀]
      have hrel' : φ ((pC_extℂ ep).app (V_O ep j.1) q) * s = φ p := hrel
      rw [← hrel']; ring
  refine eq_of_mul_evC_eq ep j q₀ hq₀ ?_
  rw [mul_left_comm, hG₀, ← map_mul, hrelC, map_mul]

/-- Holomorphic evaluation `evChart_ext ep j : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) →ₐ[ℂ]
HolomorphicOnOpen F (V_chart ep j.1)`. -/
def evChart_ext (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) :
    letI := y0CAlgebra ep (W_ℂ ep j.1)
    Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) →ₐ[ℂ] HolomorphicOnOpen F (V_chart ep j.1) :=
  letI := y0CAlgebra ep (W_ℂ ep j.1)
  { toFun := fun s ↦ (exists_holomorphic_extension_W_ℂ ep j s).choose
    map_one' := by
      have := instIsDomainVO ep j
      exact eq_of_mul_evC_eq ep j 1 one_ne_zero (by
        simpa using (exists_holomorphic_extension_W_ℂ ep j 1).choose_spec 1 1 one_ne_zero (by simp))
    map_mul' a b := by
      have := instIsDomainVO ep j
      let _ := ((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1) (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom.toAlgebra
      obtain ⟨_, q₁, p₁, hq₁, h₁⟩ := exists_integral_and_denom_W_ℂ ep j a
      obtain ⟨_, q₂, p₂, hq₂, h₂⟩ := exists_integral_and_denom_W_ℂ ep j b
      have hq₁₂ : q₁ * q₂ ≠ 0 := mul_ne_zero hq₁ hq₂
      let φ := algebraMap Γ(C_ext_ℂ ep, V_ℂ ep j.1) Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)
      have hrel : φ ((pC_extℂ ep).app (V_O ep j.1) (q₁ * q₂)) * (a * b) = φ (p₁ * p₂) := by
        rw [map_mul ((pC_extℂ ep).app (V_O ep j.1)).hom, map_mul φ, map_mul φ]
        linear_combination (φ ((pC_extℂ ep).app (V_O ep j.1) q₂) * b) * h₁ + φ p₁ * h₂
      have hs := (exists_holomorphic_extension_W_ℂ ep j (a * b)).choose_spec (q₁ * q₂) (p₁ * p₂) hq₁₂ hrel
      have ha := (exists_holomorphic_extension_W_ℂ ep j a).choose_spec q₁ p₁ hq₁ h₁
      have hb := (exists_holomorphic_extension_W_ℂ ep j b).choose_spec q₂ p₂ hq₂ h₂
      refine eq_of_mul_evC_eq ep j (q₁ * q₂) hq₁₂ ?_
      rw [hs, map_mul ((pC_extℂ ep).app (V_O ep j.1)).hom, map_mul (evC_ext ep j.1),
        map_mul (evC_ext ep j.1), ← ha, ← hb]; ring
    map_zero' := by
      have := instIsDomainVO ep j
      exact eq_of_mul_evC_eq ep j 1 one_ne_zero (by
        simpa using (exists_holomorphic_extension_W_ℂ ep j 0).choose_spec 1 0 one_ne_zero (by simp))
    map_add' a b := by
      have := instIsDomainVO ep j
      let _ := ((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1) (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom.toAlgebra
      obtain ⟨_, q₁, p₁, hq₁, h₁⟩ := exists_integral_and_denom_W_ℂ ep j a
      obtain ⟨_, q₂, p₂, hq₂, h₂⟩ := exists_integral_and_denom_W_ℂ ep j b
      have hq₁₂ : q₁ * q₂ ≠ 0 := mul_ne_zero hq₁ hq₂
      let φ := algebraMap Γ(C_ext_ℂ ep, V_ℂ ep j.1) Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)
      have hrel : φ ((pC_extℂ ep).app (V_O ep j.1) (q₁ * q₂)) * (a + b) =
          φ ((pC_extℂ ep).app (V_O ep j.1) q₂ * p₁ + (pC_extℂ ep).app (V_O ep j.1) q₁ * p₂) := by
        rw [map_add φ, map_mul φ, map_mul φ, map_mul ((pC_extℂ ep).app _).hom, map_mul φ]
        linear_combination φ ((pC_extℂ ep).app (V_O ep j.1) q₂) * h₁ +
          φ ((pC_extℂ ep).app (V_O ep j.1) q₁) * h₂
      have hs := (exists_holomorphic_extension_W_ℂ ep j (a + b)).choose_spec (q₁ * q₂) _ hq₁₂ hrel
      have ha := (exists_holomorphic_extension_W_ℂ ep j a).choose_spec q₁ p₁ hq₁ h₁
      have hb := (exists_holomorphic_extension_W_ℂ ep j b).choose_spec q₂ p₂ hq₂ h₂
      refine eq_of_mul_evC_eq ep j (q₁ * q₂) hq₁₂ ?_
      rw [hs, map_mul ((pC_extℂ ep).app _).hom, map_mul (evC_ext ep j.1), map_add (evC_ext ep j.1),
        map_mul (evC_ext ep j.1), map_mul (evC_ext ep j.1), ← ha, ← hb]; ring
    commutes' c := by
      have := instIsDomainVO ep j
      let _ := cExtCAlgebra ep (V_ℂ ep j.1)
      have hR := (Scheme.Hom.appLE_comp_appLE (ν0ℂ ep) (sC_extℂ ep) ⊤ (V_ℂ ep j.1) (W_ℂ ep j.1)
        (le_top : V_ℂ ep j.1 ≤ sC_extℂ ep ⁻¹ᵁ ⊤) (W_ℂ_eq_preimage_V_ℂ ep j.1).le).trans
        (by rw [ν0ℂ_snd ep])
      have h_alg : ((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1) (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom
            (algebraMap ℂ Γ(C_ext_ℂ ep, V_ℂ ep j.1) c) = algebraMap ℂ Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) c := by
        change ((ν0ℂ ep).appLE _ _ _).hom (((sC_extℂ ep).appLE ⊤ (V_ℂ ep j.1)
          (le_top : V_ℂ ep j.1 ≤ sC_extℂ ep ⁻¹ᵁ ⊤)).hom ((Scheme.ΓSpecIso (.of ℂ)).inv c)) =
          ((sY0ℂ ep).appLE ⊤ (W_ℂ ep j.1) (le_top : W_ℂ ep j.1 ≤ sY0ℂ ep ⁻¹ᵁ ⊤)).hom _
        rw [← CommRingCat.comp_apply, hR]; rfl
      have hs := (exists_holomorphic_extension_W_ℂ ep j (algebraMap ℂ _ c)).choose_spec
        1 (algebraMap ℂ _ c) one_ne_zero (by simpa using h_alg.symm)
      refine eq_of_mul_evC_eq ep j 1 one_ne_zero ?_
      rw [hs, (evC_ext ep j.1).commutes]; simp only [map_one, one_mul] }

lemma evChart_ext_comp_ν0ℂ (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep)
    (a : Γ(C_ext_ℂ ep, V_ℂ ep j.1)) :
    evChart_ext ep j (((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1)
      (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom a) = evC_ext ep j.1 a := by
  have : IsDomain Γ((C_ext_O ep).scheme.left, V_O ep j.1) := instIsDomainVO ep j
  have hs := (exists_holomorphic_extension_W_ℂ ep j (((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1)
    (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom a)).choose_spec 1 a one_ne_zero (by simp)
  exact eq_of_mul_evC_eq ep j 1 one_ne_zero (by simpa [evChart_ext] using hs)

end ChartExtension

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
