module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueCuspCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.Interface
import Lib.HilbertModularForms.Silliman.ConstTerm.RMDiamondOrbitGroup
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases

/-!
# Adelic Diamond Cusp Steps and Generic-Point Rigidity

1. `cuspDiaAct_comm`, `cuspDiaAct_mul`, `cuspDiaAct_eq_self_of_rayClassMk_eq_one`, and
   `exists_cuspDiaAct_of_cuspDiaSetoid`: group-action properties of `cuspDiaAct` on `CuspPUnramFin`.
2. `chart_cuspDiaAct_act`: `L.G`-lift of `cuspDiaAct` on `(OC.chart c).section_`.
3. `section_eq_of_genericPoint_eq`: two `L.sY'`-sections agreeing at `genericPoint` are equal.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum IsLocalRing Limits NumberField TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

attribute [local instance] MvPolynomial.gradedAlgebra

section AdelicCuspSteps

variable {F : Type} [Field F] [NumberField F]

theorem scalarGL_mul_comm (z : 𝔸ᶠ[𝓞 F, F]ˣ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    g * scalarGL z = scalarGL z * g := by
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem scalarGL_mul_idele (x y : 𝔸ᶠ[𝓞 F, F]ˣ) :
    scalarGL (x * y) = scalarGL x * scalarGL y := by
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two]

theorem mkAdelicCusp_mul_scalarGL_congr {𝔫 : (Ideal (𝓞 F))⁰}
    {g₁ g₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (h : mkAdelicCusp 𝔫 g₁ = mkAdelicCusp 𝔫 g₂)
    (z : 𝔸ᶠ[𝓞 F, F]ˣ) :
    mkAdelicCusp 𝔫 (g₁ * scalarGL z) = mkAdelicCusp 𝔫 (g₂ * scalarGL z) := by
  obtain ⟨b, hb, u, hu, hg⟩ := Quotient.exact h
  refine Quotient.sound ⟨b, hb, u, hu, ?_⟩
  rw [hg]; simp only [mul_assoc]
  rw [scalarGL_mul_comm z u, ← mul_assoc g₁ (scalarGL z) u]

theorem cuspDiaAct_comm {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (𝔞 𝔟 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫) :
    cuspDiaAct p 𝔞 (cuspDiaAct p 𝔟 c) = cuspDiaAct p 𝔟 (cuspDiaAct p 𝔞 c) := by
  apply Subtype.ext
  change mkAdelicCusp 𝔫 ((cuspDiaAct p 𝔟 c).1.out * scalarGL (primeToIdele 𝔫 𝔞)) =
    mkAdelicCusp 𝔫 ((cuspDiaAct p 𝔞 c).1.out * scalarGL (primeToIdele 𝔫 𝔟))
  rw [mkAdelicCusp_mul_scalarGL_congr (Quotient.out_eq (cuspDiaAct p 𝔟 c).1),
    mkAdelicCusp_mul_scalarGL_congr (Quotient.out_eq (cuspDiaAct p 𝔞 c).1),
    mul_assoc, mul_assoc, scalarGL_mul_comm (primeToIdele 𝔫 𝔞) (scalarGL (primeToIdele 𝔫 𝔟))]

theorem cuspDiaAct_mul {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (𝔞 𝔟 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫) :
    cuspDiaAct p 𝔞 (cuspDiaAct p 𝔟 c) = cuspDiaAct p (𝔟 * 𝔞) c := by
  apply Subtype.ext
  change mkAdelicCusp 𝔫 ((cuspDiaAct p 𝔟 c).1.out * scalarGL (primeToIdele 𝔫 𝔞)) =
    mkAdelicCusp 𝔫 (c.1.out * scalarGL (primeToIdele 𝔫 (𝔟 * 𝔞)))
  rw [mkAdelicCusp_mul_scalarGL_congr (Quotient.out_eq (cuspDiaAct p 𝔟 c).1)]
  let err : 𝔸ᶠ[𝓞 F, F]ˣ :=
    (primeToIdele 𝔫 (𝔟 * 𝔞))⁻¹ * (primeToIdele 𝔫 𝔟 * primeToIdele 𝔫 𝔞)
  have herr_id : toFractionalIdeal err = 1 := by
    rw [map_mul, map_inv, map_mul, toFractionalIdeal_primeToIdele, toFractionalIdeal_primeToIdele,
      toFractionalIdeal_primeToIdele, Subgroup.coe_mul, inv_mul_cancel]
  have herr_v : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → (err : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
    intro v hv
    simp only [err, Units.val_mul, FiniteAdeleRing.mul_apply, coe_units_inv_apply,
      primeToIdele_apply_eq_one 𝔫 (𝔟 * 𝔞) hv, primeToIdele_apply_eq_one 𝔫 𝔟 hv,
      primeToIdele_apply_eq_one 𝔫 𝔞 hv, inv_one, mul_one]
  have herr_K1 : scalarGL err ∈ K1 𝔫 := scalarGL_mem_K1_of_idele_one 𝔫 herr_id herr_v
  have hprod : scalarGL (primeToIdele 𝔫 𝔟) * scalarGL (primeToIdele 𝔫 𝔞) =
      scalarGL (primeToIdele 𝔫 (𝔟 * 𝔞)) * scalarGL err := by
    rw [← scalarGL_mul_idele, ← scalarGL_mul_idele]; congr 1; simp [err]
  symm
  refine Quotient.sound ⟨1, one_mem _, scalarGL err, herr_K1, ?_⟩
  rw [map_one, one_mul, mul_assoc, mul_assoc, hprod]

theorem cuspDiaAct_eq_self_of_rayClassMk_eq_one {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {𝔠 : idealsPrimeTo (narrowRayModulus 𝔫)} (hc : rayClassMk (narrowRayModulus 𝔫) 𝔠 = 1)
    (c : CuspPUnramFin p 𝔫) :
    cuspDiaAct p 𝔠 c = c := by
  obtain ⟨γ, hγ, hγ_id⟩ := mem_ray_iff.mp ((rayClassMk_eq_one_iff (I := 𝔠)).mp hc)
  let γ_𝔸 := unitEmbedding (𝓞 F) F γ
  let u : 𝔸ᶠ[𝓞 F, F]ˣ := γ_𝔸⁻¹ * primeToIdele 𝔫 𝔠
  have hu : u ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv,
      toFractionalIdeal_unitEmbedding, hγ_id, toFractionalIdeal_primeToIdele, inv_mul_cancel]
  have hu_int := (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1
  have h𝔫 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have hu_mem : (⟨(u : 𝔸ᶠ[𝓞 F, F]), hu_int⟩ - 1 : integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1 := by
    rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫]
    obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫)
    rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]
    intro v
    rw [FiniteAdeleRing.mul_apply, HeightOneSpectrum.mem_adicCompletionIntegers, map_mul]
    by_cases hv : v.asIdeal ∣ 𝔫.1
    · have hγ_inv := mem_congruenceSubgroup.mp
        ((congruenceSubgroup (narrowRayModulus 𝔫)).inv_mem (mem_congruenceSubgroup.mpr hγ))
      have huv : (u : 𝔸ᶠ[𝓞 F, F]) v = algebraMap F (v.adicCompletion F) (γ⁻¹ : Fˣ) := by
        simp only [u, γ_𝔸, Units.val_mul, FiniteAdeleRing.mul_apply,
          primeToIdele_apply_eq_one 𝔫 𝔠 hv, mul_one, ← map_inv, unitEmbedding_apply]; rfl
      have hval := hγ_inv.valuation_sub_one_le (by simpa using hv)
      simp only [Modulus.exponent_def, narrowRayModulus_finitePart] at hval
      have hsub : Valued.v (((⟨(u : 𝔸ᶠ[𝓞 F, F]), hu_int⟩ - 1 : integralAdeles (𝓞 F) F) :
          𝔸ᶠ[𝓞 F, F]) v) ≤ WithZero.exp (-(FractionalIdeal.count F v 𝔫.1 : ℤ)) := by
        change Valued.v ((u : 𝔸ᶠ[𝓞 F, F]) v - 1) ≤ _
        rw [huv, ← map_one (algebraMap F (v.adicCompletion F)), ← map_sub]
        change Valued.v ((((γ⁻¹ : Fˣ) : F) - 1 : F) : v.adicCompletion F) ≤ _
        rwa [v.valuedAdicCompletion_eq_valuation',
          FractionalIdeal.count_coeIdeal F v (nonZeroDivisors.ne_zero 𝔫.2)]
      have hord := count_coe_toFractionalIdeal t v; rw [ht, FractionalIdeal.coe_mk0, adicOrd_def] at hord
      have hne : Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v) ≠ 0 :=
        (Valued.v).zero_iff.not.mpr (coe_units_apply_ne_zero t v)
      rw [valued_coe_units_inv_apply, ← WithZero.exp_log hne,
        ← neg_neg (Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v)).log, ← hord, WithZero.exp_neg, inv_inv]
      exact (mul_le_mul_of_nonneg_left hsub zero_le).trans
        (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])
    · have hord : adicOrd t v = 0 := by
        rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]
        exact (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero 𝔫.2)).mpr hv
      rw [valued_coe_units_inv_apply, adicOrd_eq_zero_iff.mp hord, inv_one, one_mul]
      exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp
        (mem_integralAdeles.mp (Subtype.prop _) v)
  let γ_mat : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) γ
  have hγ_borel : γ_mat ∈ BorelPlus F :=
    ⟨by rw [mem_GL2Plus_iff]; simp [γ_mat, sq], by simp [γ_mat]⟩
  have hdiag : diagEmb γ_mat = scalarGL γ_𝔸 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagEmb, γ_mat, scalarGL, Matrix.GeneralLinearGroup.coe_scalar, γ_𝔸,
        unitEmbedding_apply]
  apply Subtype.ext
  change mkAdelicCusp 𝔫 (c.1.out * scalarGL (primeToIdele 𝔫 𝔠)) = c.1
  have hq : mkAdelicCusp 𝔫 c.1.out = mkAdelicCusp 𝔫 (c.1.out * scalarGL (primeToIdele 𝔫 𝔠)) := by
    refine Quotient.sound ⟨γ_mat, hγ_borel, scalarGL u, scalarGL_mem_K1_of_sub_one_mem 𝔫 hu hu_mem, ?_⟩
    have hprod : scalarGL (primeToIdele 𝔫 𝔠) = scalarGL γ_𝔸 * scalarGL u := by
      rw [← scalarGL_mul_idele]; congr 1; simp [u]
    rw [hprod, hdiag, ← mul_assoc, scalarGL_mul_comm γ_𝔸 c.1.out, mul_assoc]
  exact hq.symm.trans (mkAdelicCusp_out_eq c)

theorem cuspDiaAct_eq_of_cuspDiaStep {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₁ c₂ : CuspPUnramFin p 𝔫} (h : cuspDiaStep p 𝔫 c₁ c₂) :
    ∃ 𝔞 : idealsPrimeTo (narrowRayModulus 𝔫), c₂ = cuspDiaAct p 𝔞 c₁ := by
  rcases h with ⟨𝔞, g, h₁, h₂⟩
  refine ⟨𝔞, Subtype.ext ?_⟩
  rw [h₂]
  have hout : mkAdelicCusp 𝔫 g = mkAdelicCusp 𝔫 c₁.1.out := by rw [← h₁, mkAdelicCusp_out_eq]
  exact mkAdelicCusp_mul_scalarGL_congr hout (primeToIdele 𝔫 𝔞)

theorem exists_cuspDiaAct_of_cuspDiaSetoid {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₁ c₂ : CuspPUnramFin p 𝔫} (h : (cuspDiaSetoid p 𝔫).r c₁ c₂) :
    ∃ 𝔞 : idealsPrimeTo (narrowRayModulus 𝔫), c₂ = cuspDiaAct p 𝔞 c₁ := by
  change Relation.EqvGen (cuspDiaStep p 𝔫) c₁ c₂ at h
  induction h with
  | rel _ _ hxy => exact cuspDiaAct_eq_of_cuspDiaStep hxy
  | refl x =>
    refine ⟨1, ?_⟩
    exact (cuspDiaAct_eq_self_of_rayClassMk_eq_one (map_one _) x).symm
  | symm x y _ ih =>
    rcases ih with ⟨𝔞, rfl⟩
    obtain ⟨𝔟, h𝔟⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) (rayClassMk (narrowRayModulus 𝔫) 𝔞)⁻¹
    refine ⟨𝔟, ?_⟩
    rw [cuspDiaAct_mul]
    exact (cuspDiaAct_eq_self_of_rayClassMk_eq_one
      (by rw [map_mul, h𝔟, mul_inv_cancel]) x).symm
  | trans _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨𝔞, rfl⟩
    rcases ih₂ with ⟨𝔟, rfl⟩
    exact ⟨𝔞 * 𝔟, cuspDiaAct_mul 𝔟 𝔞 _⟩

end AdelicCuspSteps

section GenericRigidity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

theorem aut_mul_asIso_hom {Y : Scheme.{0}} {G : Type} [Group G] (σ : G →* Aut Y) (a b : G) :
    (σ a).asIso.hom ≫ (σ b).asIso.hom = (σ (b * a)).asIso.hom := by
  rw [map_mul]; rfl

theorem chart_cuspDiaAct_act {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (c : CuspPUnramFin p 𝔫) :
    ∃ g : (levelCoverTrue U 𝔫).G,
      (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g) = rayClassMk (narrowRayModulus 𝔫) 𝔞 ∧
      (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
        (OC.chart (cuspDiaAct p 𝔞 c)).section_ := by
  obtain ⟨g, hg_dia, hsec⟩ := OC.hcuspStepG_dia 𝔞 c
  refine ⟨g, hg_dia, ?_⟩
  change (OC.toS7OrbitCuspChartData.chart c).section_ ≫ _ =
    (OC.toS7OrbitCuspChartData.chart (cuspDiaAct p 𝔞 c)).section_
  rw [OC.toS7OrbitCuspChartData.chart_section c,
    OC.toS7OrbitCuspChartData.chart_section (cuspDiaAct p 𝔞 c)]
  exact hsec

theorem isSeparated_levelCoverTrue_sY' (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) : IsSeparated (levelCoverTrue U 𝔫).sY' := by
  let L := levelCoverTrue U 𝔫
  have hpr : IsProper (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule L.σ L.E.O')) :=
    isProper_proj_toSpecCoeff L.E.O' L.σ
  have : IsProper L.sY' := by
    rw [← L.hf_over]; exact MorphismProperty.comp_mem @IsProper _ _ inferInstance hpr
  exact inferInstance

private lemma stalkCongr_hom_trans_eq_id {X : Scheme.{0}} {x y : X} (h₁ : x = y) (h₂ : y = x) :
    (X.presheaf.stalkCongr (.of_eq h₁)).hom ≫ (X.presheaf.stalkCongr (.of_eq h₂)).hom =
      𝟙 (X.presheaf.stalk x) := by
  subst h₁; simp

private lemma stalkCongr_hom_trans {X : Scheme.{0}} {x y z : X} (h₁ : x = y) (h₂ : y = z) :
    (X.presheaf.stalkCongr (.of_eq h₁)).hom ≫ (X.presheaf.stalkCongr (.of_eq h₂)).hom =
      (X.presheaf.stalkCongr (.of_eq (h₁.trans h₂))).hom := by
  subst h₁; subst h₂; simp

private lemma fromSpecResidueField_section_eq {X Y : Scheme.{0}} (p : Y ⟶ X)
    {s₁ s₂ : X ⟶ Y} (hs₁ : s₁ ≫ p = 𝟙 X) (hs₂ : s₂ ≫ p = 𝟙 X) (η : X) (hpt : s₁ η = s₂ η) :
    X.fromSpecResidueField η ≫ s₁ = X.fromSpecResidueField η ≫ s₂ := by
  rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Scheme.residueFieldCongr_fromSpecResidueField hpt, ← Spec.map_comp_assoc]
  congr 2
  have hη₁ : p (s₁ η) = η := by rw [← Scheme.Hom.comp_apply, hs₁]; rfl
  let g_res : X.residueField η ⟶ Y.residueField (s₁ η) :=
    (X.residueFieldCongr hη₁.symm).hom ≫ p.residueFieldMap (s₁ η)
  have hleft₁ : g_res ≫ s₁.residueFieldMap η = 𝟙 (X.residueField η) := by
    ext y
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
    change (X.residue η ≫ g_res ≫ s₁.residueFieldMap η).hom r = (X.residue η).hom r
    have hcalc : X.residue η ≫ g_res ≫ s₁.residueFieldMap η = X.residue η := by
      dsimp only [g_res]
      simp only [Category.assoc]
      calc X.residue η ≫ (X.residueFieldCongr hη₁.symm).hom ≫ p.residueFieldMap (s₁ η) ≫
            s₁.residueFieldMap η
          = (X.presheaf.stalkCongr (.of_eq hη₁.symm)).hom ≫ X.residue (p (s₁ η)) ≫
              p.residueFieldMap (s₁ η) ≫ s₁.residueFieldMap η := by
            rw [Scheme.residue_residueFieldCongr_assoc]
        _ = (X.presheaf.stalkCongr (.of_eq hη₁.symm)).hom ≫ p.stalkMap (s₁ η) ≫
              Y.residue (s₁ η) ≫ s₁.residueFieldMap η := by
            rw [Scheme.residue_residueFieldMap_assoc]
        _ = (X.presheaf.stalkCongr (.of_eq hη₁.symm)).hom ≫ p.stalkMap (s₁ η) ≫
              s₁.stalkMap η ≫ X.residue η := by
            rw [Scheme.residue_residueFieldMap]
        _ = (X.presheaf.stalkCongr (.of_eq hη₁.symm)).hom ≫
              ((s₁ ≫ p).stalkMap η ≫ X.residue η) := by
            rw [Scheme.Hom.stalkMap_comp, Category.assoc]
        _ = ((X.presheaf.stalkCongr (.of_eq hη₁.symm)).hom ≫ (s₁ ≫ p).stalkMap η) ≫
              X.residue η := (Category.assoc _ _ _).symm
        _ = 𝟙 (X.presheaf.stalk η) ≫ X.residue η := by
            congr 1
            have hsc := Scheme.Hom.stalkMap_congr (s₁ ≫ p) (𝟙 X) hs₁ η η rfl
            simp only [Scheme.Hom.stalkMap_id] at hsc
            have hid : (X.presheaf.stalkCongr (.of_eq (rfl : η = η))).hom =
                𝟙 (X.presheaf.stalk η) := by simp
            rw [hid, Category.comp_id] at hsc
            have hsc' : (s₁ ≫ p).stalkMap η =
                (X.presheaf.stalkCongr (.of_eq (by rw [hs₁]; rfl : (s₁ ≫ p) η = η))).hom :=
              hsc.trans (Category.comp_id _)
            have hcomp : (X.presheaf.stalkCongr (.of_eq hη₁.symm)).hom ≫
                (X.presheaf.stalkCongr (.of_eq (by rw [hs₁]; rfl : (s₁ ≫ p) η = η))).hom =
                𝟙 (X.presheaf.stalk η) :=
              stalkCongr_hom_trans_eq_id (by rw [hs₁]; rfl : η = (s₁ ≫ p) η)
                (by rw [hs₁]; rfl : (s₁ ≫ p) η = η)
            exact (congrArg ((X.presheaf.stalkCongr (.of_eq hη₁.symm)).hom ≫ ·) hsc').trans hcomp
        _ = X.residue η := Category.id_comp _
    exact congrArg (fun φ : X.presheaf.stalk η ⟶ X.residueField η ↦ φ.hom r) hcalc
  have hleft₂ : g_res ≫ (Y.residueFieldCongr hpt).hom ≫ s₂.residueFieldMap η =
      𝟙 (X.residueField η) := by
    ext y
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
    change (X.residue η ≫ g_res ≫ (Y.residueFieldCongr hpt).hom ≫
      s₂.residueFieldMap η).hom r = (X.residue η).hom r
    have hcalc : X.residue η ≫ g_res ≫ (Y.residueFieldCongr hpt).hom ≫
        s₂.residueFieldMap η = X.residue η := by
      dsimp only [g_res]
      simp only [Category.assoc]
      calc X.residue η ≫ (X.residueFieldCongr hη₁.symm).hom ≫ p.residueFieldMap (s₁ η) ≫
            (Y.residueFieldCongr hpt).hom ≫ s₂.residueFieldMap η
          = (X.presheaf.stalkCongr (.of_eq hη₁.symm)).hom ≫ X.residue (p (s₁ η)) ≫
              p.residueFieldMap (s₁ η) ≫ (Y.residueFieldCongr hpt).hom ≫
              s₂.residueFieldMap η := by
            rw [Scheme.residue_residueFieldCongr_assoc]
        _ = (X.presheaf.stalkCongr (.of_eq hη₁.symm)).hom ≫ p.stalkMap (s₁ η) ≫
              Y.residue (s₁ η) ≫ (Y.residueFieldCongr hpt).hom ≫ s₂.residueFieldMap η := by
            rw [Scheme.residue_residueFieldMap_assoc]
        _ = (X.presheaf.stalkCongr (.of_eq hη₁.symm)).hom ≫ p.stalkMap (s₁ η) ≫
              (Y.presheaf.stalkCongr (.of_eq hpt)).hom ≫ Y.residue (s₂ η) ≫
              s₂.residueFieldMap η := by
            rw [Scheme.residue_residueFieldCongr_assoc]
        _ = (X.presheaf.stalkCongr (.of_eq hη₁.symm)).hom ≫ p.stalkMap (s₁ η) ≫
              (Y.presheaf.stalkCongr (.of_eq hpt)).hom ≫ s₂.stalkMap η ≫ X.residue η := by
            rw [Scheme.residue_residueFieldMap]
        _ = ((X.presheaf.stalkCongr (.of_eq (by rw [← hpt, hη₁] : η = p (s₂ η)))).hom ≫
              (s₂ ≫ p).stalkMap η) ≫ X.residue η := by
            have hst1 : p.stalkMap (s₁ η) ≫ (Y.presheaf.stalkCongr (.of_eq hpt)).hom =
                (X.presheaf.stalkCongr (.of_eq (congrArg p hpt))).hom ≫ p.stalkMap (s₂ η) :=
              Scheme.Hom.stalkMap_congr p p rfl (s₁ η) (s₂ η) hpt
            have hst2 : (X.presheaf.stalkCongr (.of_eq hη₁.symm)).hom ≫
                (X.presheaf.stalkCongr (.of_eq (congrArg p hpt))).hom =
                (X.presheaf.stalkCongr (.of_eq (by rw [← hpt, hη₁]))).hom :=
              stalkCongr_hom_trans hη₁.symm (congrArg p hpt)
            have htail : p.stalkMap (s₁ η) ≫ (Y.presheaf.stalkCongr (.of_eq hpt)).hom ≫
                  s₂.stalkMap η ≫ X.residue η =
                (X.presheaf.stalkCongr (.of_eq (congrArg p hpt))).hom ≫
                  (s₂ ≫ p).stalkMap η ≫ X.residue η := by
              rw [← Category.assoc _ _ (s₂.stalkMap η ≫ X.residue η), hst1, Category.assoc,
                ← Category.assoc (p.stalkMap (s₂ η)), ← Scheme.Hom.stalkMap_comp]
            rw [htail, ← Category.assoc, hst2]
            exact (Category.assoc _ _ _).symm
        _ = 𝟙 (X.presheaf.stalk η) ≫ X.residue η := by
            congr 1
            have hsc := Scheme.Hom.stalkMap_congr (s₂ ≫ p) (𝟙 X) hs₂ η η rfl
            simp only [Scheme.Hom.stalkMap_id] at hsc
            have hid : (X.presheaf.stalkCongr (.of_eq (rfl : η = η))).hom =
                𝟙 (X.presheaf.stalk η) := by simp
            rw [hid, Category.comp_id] at hsc
            have hsc' : (s₂ ≫ p).stalkMap η =
                (X.presheaf.stalkCongr (.of_eq (by rw [hs₂]; rfl : (s₂ ≫ p) η = η))).hom :=
              hsc.trans (Category.comp_id _)
            have hcomp : (X.presheaf.stalkCongr (.of_eq (by rw [← hpt, hη₁] : η = p (s₂ η)))).hom ≫
                (X.presheaf.stalkCongr (.of_eq (by rw [hs₂]; rfl : (s₂ ≫ p) η = η))).hom =
                𝟙 (X.presheaf.stalk η) :=
              stalkCongr_hom_trans_eq_id (by rw [hs₂]; rfl : η = (s₂ ≫ p) η)
                (by rw [hs₂]; rfl : (s₂ ≫ p) η = η)
            exact (congrArg ((X.presheaf.stalkCongr
              (.of_eq (by rw [← hpt, hη₁] : η = p (s₂ η)))).hom ≫ ·) hsc').trans hcomp
        _ = X.residue η := Category.id_comp _
    exact congrArg (fun φ : X.presheaf.stalk η ⟶ X.residueField η ↦ φ.hom r) hcalc
  have hinj : Function.Injective (s₁.residueFieldMap η).hom := RingHom.injective _
  ext y
  have h1 : (s₁.residueFieldMap η).hom (g_res.hom ((s₁.residueFieldMap η).hom y)) =
      (s₁.residueFieldMap η).hom y := by
    have := ConcreteCategory.congr_hom hleft₁ ((s₁.residueFieldMap η).hom y)
    simpa [CommRingCat.comp_apply] using this
  have h2 := ConcreteCategory.congr_hom hleft₂ ((s₁.residueFieldMap η).hom y)
  have hgid : g_res.hom ((s₁.residueFieldMap η).hom y) = y := hinj h1
  simpa [CommRingCat.comp_apply, hgid] using h2.symm

theorem section_eq_of_genericPoint_eq (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {s₁ s₂ : Spec (.of (levelCoverTrue U 𝔫).E.O') ⟶ (levelCoverTrue U 𝔫).Y'}
    (hs₁ : s₁ ≫ (levelCoverTrue U 𝔫).sY' = 𝟙 _)
    (hs₂ : s₂ ≫ (levelCoverTrue U 𝔫).sY' = 𝟙 _)
    (hpt : s₁ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O'))) =
      s₂ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')))) :
    s₁ = s₂ := by
  let L := levelCoverTrue U 𝔫
  let X : Scheme := Spec (.of L.E.O')
  let η : X := genericPoint X
  have : IsSeparated L.sY' := isSeparated_levelCoverTrue_sY' U 𝔫
  have hDense : Dense ({η} : Set X) := by
    rw [dense_iff_closure_eq]
    exact genericPoint_closure X
  refine ext_of_fromSpecResidueField_eq s₁ s₂ L.sY' {η} hDense (fun x hx ↦ ?_) (by rw [hs₁, hs₂])
  obtain rfl : x = η := hx
  exact fromSpecResidueField_section_eq L.sY' hs₁ hs₂ η hpt

end GenericRigidity

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
