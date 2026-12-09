module

public import Lib.AlgebraicGeometry.Degeneration.ThetaHeisenbergMatchBase
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.RigidTwoBase
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.ThetaShiftBase
import Lib.AlgebraicGeometry.Degeneration.UniformizationAutomorphy
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetry Character and Heisenberg Shift Operators on `w.F_laurent`

Uses `ThetaShiftBase` and `UniformizationAutomorphy` to construct:
1. `witness_exists_sym_and_even`: `(χ₀, ε)` with `w.a.d y = w.a.d y⁻¹ * evalChar χ₀ y` and
   `w.F_laurent (-j) = ε • invertLaurent χ₀ (w.F_laurent j)`;
2. `witness_exists_bichar_and_shift`: `(c, χ_of, c_of)` with
   `thetaTranslate (x_of s) (χ_of s) (c_of s) (w.F_laurent t) = c s t • w.F_laurent (s + t)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

section ThetaCross

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  [Fintype (RMLevelIndex P e (r * r * n))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  {X : RMConcreteFamily P he hn hr hr1 i ιO C} {w₀ : C.scheme.left}
  (arc : RMGenericArc X w₀)
  {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
  [Field E'] [Algebra V' E'] [IsFractionRing V' E'] [Algebra arc.E E']
  {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜]
  (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅
    (arc.abelianVariety.baseChange E').toOver) [IsMonHom eA.hom]
  {M_tor : ℕ} {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
  [CharZero F₁] [Algebra E' F₁] [Algebra arc.E F₁] [IsScalarTower arc.E E' F₁]
  [NormedAlgebra (DVRFrac V' E') F₁]
  (w : UniformizationPointsWitness (g := Module.finrank ℚ F) V' E' 𝒜
    (X.N_U.pull (genericFibreToFamily arc eA)) M_tor F₁)

/-- Constructs the symmetry character `χ₀` and evenness scalar `ε` for `(w.a, w.F_laurent)`. -/
theorem witness_exists_sym_and_even
    (ι_F₁ : F₁ →+* ℂ) (hι : ι_F₁.comp (algebraMap arc.E F₁) = arc.ι) :
    ∃ (χ₀ : Fin (Module.finrank ℚ F) → ℤ) (ε : F₁ˣ),
      (∀ j : RMLevelIndex P e (r * r * n), w.F_laurent (-j) = (ε : F₁) • invertLaurent χ₀ (w.F_laurent j)) ∧
      (∀ y : w.u_F₁.ker, w.a.d y = w.a.d y⁻¹ * evalChar χ₀ y.1) := by
  let T := RMLevelIndex P e (r * r * n); let tF := arcBaseMapF₁ arc E' F₁
  obtain ⟨W, fn, hW, hfn_reg, hfn_val⟩ := exists_rm_isRegularOn_bicharacter P he hn hr hr1 i ιO X tF
  have htτ : Spec.map (CommRingCat.ofHom ι_F₁) ≫ tF = X.ηU X.τ₀ :=
    specMap_comp_arcBaseMapF₁ arc E' F₁ ι_F₁ hι
  have hfn0 (j : T) : fn 0 j (.of F₁) tF = 1 := by
    apply ι_F₁.injective; rw [map_one]
    have hreg := hfn_reg 0 j (CommRingCat.ofHom ι_F₁) tF hW
    rw [htτ, hfn_val 0 j X.τ₀ (htτ ▸ hW.comp _),
      ← rmLevelBicharacterVal_neg_eq_swap P he hn hr j 0, neg_zero,
      rmLevelBicharacterVal_zero P he hn hr] at hreg
    exact hreg.symm
  have hcross (j₁ j₂ : T) :
      w.F_laurent (-j₁) * invertLaurent 0 (w.F_laurent j₂) =
        w.F_laurent (-j₂) * invertLaurent 0 (w.F_laurent j₁) := by
    refine entire_eq_of_eval_eq w.ϖ_F₁ w.hϖ0 w.hϖ1 fun z ↦ ?_
    rw [EntireLaurent.eval_mul, EntireLaurent.eval_mul, invertLaurent_eval, invertLaurent_eval]
    simp only [neg_zero, evalChar_zero, Units.val_one, one_mul]
    have hcz := witness_N_U_coords arc eA w z; have hcz' := witness_N_U_coords arc eA w z⁻¹
    have hy_hom : ((w.u_F₁ z).left ≫ famProj arc eA) ≫ X.A_U.hom = tF := by
      rw [Category.assoc, famProj_comp_hom, ← Category.assoc, (w.u_F₁ z).w]; exact Category.id_comp _
    have hneg_pt : ((w.u_F₁ z).left ≫ famProj arc eA) ≫
        ((((-1 : ℤˣ) : ℤ) • 𝟙 X.A_U) ≫ translation (X.dualLevelSections 0)).left =
        (w.u_F₁ z⁻¹).left ≫ famProj arc eA := by
      let _ : GrpObj X.A_U := rmAbelianGrpObj X
      let p : (Over.map tF).obj (𝟙_ _) ⟶ X.A_U := pushPointF₁ arc eA (𝟙_ _) (w.u_F₁ z)
      let p' : (Over.map tF).obj (𝟙_ _) ⟶ X.A_U := pushPointF₁ arc eA (𝟙_ _) (w.u_F₁ z⁻¹)
      have hadd0 : p' + p = 0 := by
        change pushPointF₁ arc eA (𝟙_ _) (w.u_F₁ z⁻¹) * pushPointF₁ arc eA (𝟙_ _) (w.u_F₁ z) = 1
        rw [← (pushPointF₁ arc eA (𝟙_ _)).map_mul, ← w.u_F₁.map_mul, inv_mul_cancel,
          w.u_F₁.map_one, (pushPointF₁ arc eA (𝟙_ _)).map_one]
      have hp'_eq : p' = -p := eq_neg_of_add_eq_zero_left hadd0
      have hp : p ≫ ((((-1 : ℤˣ) : ℤ) • 𝟙 X.A_U) ≫ translation (X.dualLevelSections 0)) = p' := by
        rw [hp'_eq, ← Category.assoc, AddGrpObj.comp_zsmul, Category.comp_id, comp_translation, map_zero,
          AddMonObj.comp_zero, add_zero, Units.val_neg, Units.val_one, neg_smul, one_zsmul]
      have hp_left := congrArg Over.Hom.left hp
      rw [Over.comp_left, pushPointF₁_apply_left, pushPointF₁_apply_left] at hp_left
      exact hp_left
    obtain ⟨l, hl⟩ := X.N_U.exists_landsIn ((w.u_F₁ z).left ≫ famProj arc eA)
    obtain ⟨m, hm⟩ := X.N_U.exists_landsIn ((w.u_F₁ z⁻¹).left ≫ famProj arc eA)
    have hl_u := (hcz.landsIn_iff_isUnit l).1 hl; have hm_u := (hcz'.landsIn_iff_isUnit m).1 hm
    have hrel (j : T) : EntireLaurent.eval (L := F₁) z (w.F_laurent (-j)) *
          EntireLaurent.eval (L := F₁) z⁻¹ (w.F_laurent m) =
        EntireLaurent.eval (L := F₁) z (w.F_laurent (-m)) *
          EntireLaurent.eval (L := F₁) z⁻¹ (w.F_laurent j) := by
      have ht := rm_theta_shift_transition_eq (X := X) hfn_reg hfn_val (hy_hom.symm ▸ hW)
        (-1 : ℤˣ) 0 l m j hl (hneg_pt.symm ▸ hm)
      rw [hy_hom, hfn0 j, hfn0 m, one_mul, one_mul, hneg_pt, hcz.transition_eq_mul_inverse hl_u,
        hcz.transition_eq_mul_inverse hl_u, hcz'.transition_eq_mul_inverse hm_u,
        Ring.inverse_eq_inv'] at ht
      simp only [Units.val_neg, Units.val_one, neg_smul, one_zsmul, zero_add] at ht
      have hmul := congrArg (· * (EntireLaurent.eval (L := F₁) z (w.F_laurent l) *
        EntireLaurent.eval (L := F₁) z⁻¹ (w.F_laurent m))) ht
      have hne_l := hl_u.ne_zero; have hne_m := hm_u.ne_zero
      field_simp [hne_l, hne_m] at hmul; exact hmul
    refine mul_right_cancel₀ hm_u.ne_zero ?_
    calc EntireLaurent.eval (L := F₁) z (w.F_laurent (-j₁)) *
            EntireLaurent.eval (L := F₁) z⁻¹ (w.F_laurent j₂) *
            EntireLaurent.eval (L := F₁) z⁻¹ (w.F_laurent m)
        = (EntireLaurent.eval (L := F₁) z (w.F_laurent (-j₁)) *
            EntireLaurent.eval (L := F₁) z⁻¹ (w.F_laurent m)) *
            EntireLaurent.eval (L := F₁) z⁻¹ (w.F_laurent j₂) := by ring
      _ = (EntireLaurent.eval (L := F₁) z (w.F_laurent (-m)) *
            EntireLaurent.eval (L := F₁) z⁻¹ (w.F_laurent j₁)) *
            EntireLaurent.eval (L := F₁) z⁻¹ (w.F_laurent j₂) := by rw [hrel j₁]
      _ = (EntireLaurent.eval (L := F₁) z (w.F_laurent (-m)) *
            EntireLaurent.eval (L := F₁) z⁻¹ (w.F_laurent j₂)) *
            EntireLaurent.eval (L := F₁) z⁻¹ (w.F_laurent j₁) := by ring
      _ = (EntireLaurent.eval (L := F₁) z (w.F_laurent (-j₂)) *
            EntireLaurent.eval (L := F₁) z⁻¹ (w.F_laurent m)) *
            EntireLaurent.eval (L := F₁) z⁻¹ (w.F_laurent j₁) := by rw [← hrel j₂]
      _ = _ := by ring
  have hG_span : ∀ N : ℕ, 1 ≤ N →
      Ideal.span (Set.range fun j : T ↦ (w.F_laurent (-j)).toPolyannulus
        (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
          (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity))
          (Module.finrank ℚ F) N)) = ⊤ := fun N hN ↦ by
    let r_N := symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N
    have hrng : (Set.range fun j : T ↦ (w.F_laurent (-j)).toPolyannulus r_N) =
        Set.range fun j : T ↦ (w.F_laurent j).toPolyannulus r_N := by
      ext f; exact ⟨fun ⟨j, hj⟩ ↦ ⟨-j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨-j, by simpa using hj⟩⟩
    change Ideal.span (Set.range fun j : T ↦ (w.F_laurent (-j)).toPolyannulus r_N) = ⊤
    rw [hrng]; exact w.hF_span N hN
  exact exists_sym_and_invertLaurent_of_cross_mul w.ϖ_F₁ w.hϖ0 w.hϖ1 w.hm_rat w.a
    w.hF_span w.hF_mem hG_span (fun j ↦ w.hF_mem (-j)) hcross

/-- Constructs the bicharacter `c : T → AddChar T F₁` and Heisenberg translation data
`(χ_of, c_of)` acting on `w.F_laurent`. -/
theorem witness_exists_bichar_and_shift
    (ι_F₁ : F₁ →+* ℂ) (hι : ι_F₁.comp (algebraMap arc.E F₁) = arc.ι)
    (x_of : RMLevelIndex P e (r * r * n) → Fin (Module.finrank ℚ F) → F₁ˣ)
    (hx_push : ∀ s : RMLevelIndex P e (r * r * n),
      (w.u_F₁ (x_of s)).left ≫ famProj arc eA = arcBaseMapF₁ arc E' F₁ ≫ (X.dualLevelSections s).left) :
    ∃ (c : RMLevelIndex P e (r * r * n) → AddChar (RMLevelIndex P e (r * r * n)) F₁)
      (χ_of : RMLevelIndex P e (r * r * n) → Fin (Module.finrank ℚ F) → ℤ)
      (c_of : RMLevelIndex P e (r * r * n) → F₁ˣ),
      (∀ s t, c s (-t) = c t s) ∧
      (∀ [Fintype (rmLagrangian P he hn r)], ∀ s ∉ rmLagrangian P he hn r,
        ∑ l : rmLagrangian P he hn r, c s l.1 ^ 2 = 0) ∧
      (∀ s t, thetaTranslate (x_of s) (χ_of s) (c_of s) (w.F_laurent t) =
        (c s t : F₁) • w.F_laurent (s + t)) ∧
      (∀ s (y : w.u_F₁.ker), evalChar (χ_of s) y.1 = evalChar (w.a.φ y) (x_of s)) := by
  let T := RMLevelIndex P e (r * r * n); let tF := arcBaseMapF₁ arc E' F₁
  obtain ⟨W, fn, hW, hfn_reg, hfn_val⟩ := exists_rm_isRegularOn_bicharacter P he hn hr hr1 i ιO X tF
  have htτ : Spec.map (CommRingCat.ofHom ι_F₁) ≫ tF = X.ηU X.τ₀ :=
    specMap_comp_arcBaseMapF₁ arc E' F₁ ι_F₁ hι
  have hι_fn (s m : T) : ι_F₁ (fn s m (.of F₁) tF) = rmLevelBicharacterVal P e n r s m := by
    have hreg := hfn_reg s m (CommRingCat.ofHom ι_F₁) tF hW
    rw [htτ, hfn_val s m X.τ₀ (htτ ▸ hW.comp _)] at hreg; exact hreg.symm
  let c (s : T) : AddChar T F₁ :=
    AddChar.mk (fun m ↦ fn s m (.of F₁) tF)
      (ι_F₁.injective (by rw [hι_fn, map_one, rmLevelBicharacterVal_zero P he hn hr]))
      (fun m₁ m₂ ↦ ι_F₁.injective (by rw [map_mul, hι_fn, hι_fn, hι_fn, rmLevelBicharacterVal_add P he hn hr]))
  have hc_swap (s t : T) : c s (-t) = c t s :=
    ι_F₁.injective (by change ι_F₁ (fn s (-t) (.of F₁) tF) = ι_F₁ (fn t s (.of F₁) tF); rw [hι_fn, hι_fn, rmLevelBicharacterVal_neg_eq_swap P he hn hr])
  have hc_sum [Fintype (rmLagrangian P he hn r)] (s : T) (hs : s ∉ rmLagrangian P he hn r) :
      ∑ l : rmLagrangian P he hn r, c s l.1 ^ 2 = 0 :=
    ι_F₁.injective (by
      simp only [map_sum, map_pow, map_zero]; change ∑ l : rmLagrangian P he hn r, ι_F₁ (fn s l.1 (.of F₁) tF) ^ 2 = 0
      simp_rw [hι_fn]; exact sum_rmLevelBicharacterVal_sq_eq_zero P he hn hr hs)
  have hshift_ex (s : T) : ∃ (χ_s : Fin (Module.finrank ℚ F) → ℤ) (c_s : F₁ˣ),
      (∀ t : T, (c s t : F₁) • w.F_laurent (s + t) = thetaTranslate (x_of s) χ_s c_s (w.F_laurent t)) ∧
      (∀ y : w.u_F₁.ker, evalChar χ_s y.1 = evalChar (w.a.φ y) (x_of s)) := by
    let G : T → EntireLaurent F₁ (Module.finrank ℚ F) := fun j ↦ (c s j : F₁) • w.F_laurent (s + j)
    have hG_mem (j : T) : G j ∈ ThetaSpace w.a := (ThetaSpace w.a).smul_mem (c s j) (w.hF_mem (s + j))
    have hG_span (N : ℕ) (hN : 1 ≤ N) :
        Ideal.span (Set.range fun j : T ↦ (G j).toPolyannulus
          (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
            (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity))
            (Module.finrank ℚ F) N)) = ⊤ := by
      let r_N := symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
        (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N
      change Ideal.span (Set.range fun j : T ↦ (G j).toPolyannulus r_N) = ⊤
      rw [eq_top_iff, ← w.hF_span N hN, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have hinv : c s (j - s) * c s (-(j - s)) = 1 := by
        rw [← (c s).map_add_eq_mul, add_neg_cancel, (c s).map_zero_eq_one]
      have heq : (w.F_laurent j).toPolyannulus r_N =
          algebraMap F₁ (Polyannulus F₁ (Module.finrank ℚ F) r_N) (c s (-(j - s))) *
            (G (j - s)).toPolyannulus r_N := by
        rw [← Algebra.smul_def, ← map_smul]; congr 1
        dsimp only [G]
        rw [smul_smul, add_sub_cancel, mul_comm (c s (-(j - s))), hinv, one_smul]
      dsimp only
      change (w.F_laurent j).toPolyannulus r_N ∈ _
      rw [heq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j - s, rfl⟩)
    have hcross (j₁ j₂ : T) :
        G j₁ * EntireLaurent.translate (x_of s) (w.F_laurent j₂) =
          G j₂ * EntireLaurent.translate (x_of s) (w.F_laurent j₁) := by
      refine entire_eq_of_eval_eq w.ϖ_F₁ w.hϖ0 w.hϖ1 fun z ↦ ?_
      rw [EntireLaurent.eval_mul, EntireLaurent.eval_mul, EntireLaurent.eval_translate,
        EntireLaurent.eval_translate, EntireLaurent.eval_smul, EntireLaurent.eval_smul,
        smul_eq_mul, smul_eq_mul]
      have hcz := witness_N_U_coords arc eA w z; have hczs := witness_N_U_coords arc eA w (x_of s * z)
      have hy_hom : ((w.u_F₁ z).left ≫ famProj arc eA) ≫ X.A_U.hom = tF := by
        rw [Category.assoc, famProj_comp_hom, ← Category.assoc, (w.u_F₁ z).w]; exact Category.id_comp _
      have htr_pt : ((w.u_F₁ z).left ≫ famProj arc eA) ≫
          ((((1 : ℤˣ) : ℤ) • 𝟙 X.A_U) ≫ translation (X.dualLevelSections s)).left =
          (w.u_F₁ (x_of s * z)).left ≫ famProj arc eA := by
        let _ : GrpObj X.A_U := rmAbelianGrpObj X
        have h1 := congrArg Over.Hom.left ((pushPointF₁ arc eA (𝟙_ _)).map_mul (w.u_F₁ (x_of s)) (w.u_F₁ z))
        rw [← map_mul w.u_F₁, pushPointF₁_apply_left] at h1
        let pz : (Over.map tF).obj (𝟙_ _) ⟶ X.A_U := pushPointF₁ arc eA (𝟙_ _) (w.u_F₁ z)
        let ps : (Over.map tF).obj (𝟙_ _) ⟶ X.A_U := pushPointF₁ arc eA (𝟙_ _) (w.u_F₁ (x_of s))
        have hps_eq : ps = toUnit ((Over.map tF).obj (𝟙_ _)) ≫ X.dualLevelSections s :=
          Over.OverMorphism.ext ((pushPointF₁_apply_left arc eA (𝟙_ _) (w.u_F₁ (x_of s))).trans (hx_push s))
        have hp : pz ≫ ((((1 : ℤˣ) : ℤ) • 𝟙 X.A_U) ≫ translation (X.dualLevelSections s)) = ps * pz := by
          rw [← Category.assoc, Units.val_one, one_zsmul, Category.comp_id, comp_translation, ← hps_eq, add_comm]; rfl
        have hp_left := congrArg Over.Hom.left hp
        rw [Over.comp_left, pushPointF₁_apply_left] at hp_left
        exact hp_left.trans h1.symm
      obtain ⟨l, hl⟩ := X.N_U.exists_landsIn ((w.u_F₁ z).left ≫ famProj arc eA)
      obtain ⟨m, hm⟩ := X.N_U.exists_landsIn ((w.u_F₁ (x_of s * z)).left ≫ famProj arc eA)
      have hl_u := (hcz.landsIn_iff_isUnit l).1 hl; have hm_u := (hczs.landsIn_iff_isUnit m).1 hm
      have hrel (j : T) : (c s j * EntireLaurent.eval (L := F₁) z (w.F_laurent (s + j))) *
            EntireLaurent.eval (L := F₁) (x_of s * z) (w.F_laurent m) =
          (c s m * EntireLaurent.eval (L := F₁) z (w.F_laurent (s + m))) *
            EntireLaurent.eval (L := F₁) (x_of s * z) (w.F_laurent j) := by
        have ht := rm_theta_shift_transition_eq (X := X) hfn_reg hfn_val (hy_hom.symm ▸ hW)
          (1 : ℤˣ) s l m j hl (htr_pt.symm ▸ hm)
        rw [hy_hom, htr_pt, hcz.transition_eq_mul_inverse hl_u, hcz.transition_eq_mul_inverse hl_u,
          hczs.transition_eq_mul_inverse hm_u, Ring.inverse_eq_inv'] at ht
        simp only [Units.val_one, one_zsmul] at ht
        have hmul := congrArg (· * (EntireLaurent.eval (L := F₁) z (w.F_laurent l) *
          EntireLaurent.eval (L := F₁) (x_of s * z) (w.F_laurent m))) ht
        have hne_l := hl_u.ne_zero; have hne_m := hm_u.ne_zero
        field_simp [hne_l, hne_m] at hmul
        change (fn s j (.of F₁) tF * _) * _ = (fn s m (.of F₁) tF * _) * _
        exact hmul
      refine mul_right_cancel₀ hm_u.ne_zero ?_
      calc c s j₁ * EntireLaurent.eval (L := F₁) z (w.F_laurent (s + j₁)) *
              EntireLaurent.eval (L := F₁) (x_of s * z) (w.F_laurent j₂) *
              EntireLaurent.eval (L := F₁) (x_of s * z) (w.F_laurent m)
          = (c s j₁ * EntireLaurent.eval (L := F₁) z (w.F_laurent (s + j₁)) *
              EntireLaurent.eval (L := F₁) (x_of s * z) (w.F_laurent m)) *
              EntireLaurent.eval (L := F₁) (x_of s * z) (w.F_laurent j₂) := by ring
        _ = (c s m * EntireLaurent.eval (L := F₁) z (w.F_laurent (s + m)) *
              EntireLaurent.eval (L := F₁) (x_of s * z) (w.F_laurent j₁)) *
              EntireLaurent.eval (L := F₁) (x_of s * z) (w.F_laurent j₂) := by rw [hrel j₁]
        _ = (c s m * EntireLaurent.eval (L := F₁) z (w.F_laurent (s + m)) *
              EntireLaurent.eval (L := F₁) (x_of s * z) (w.F_laurent j₂)) *
              EntireLaurent.eval (L := F₁) (x_of s * z) (w.F_laurent j₁) := by ring
        _ = (c s j₂ * EntireLaurent.eval (L := F₁) z (w.F_laurent (s + j₂)) *
              EntireLaurent.eval (L := F₁) (x_of s * z) (w.F_laurent m)) *
              EntireLaurent.eval (L := F₁) (x_of s * z) (w.F_laurent j₁) := by rw [← hrel j₂]
        _ = _ := by ring
    exact exists_thetaTranslate_of_cross_mul w.ϖ_F₁ w.hϖ0 w.hϖ1 w.hm_rat w.a w.hF_span w.hF_mem
      (x_of s) hG_span hG_mem hcross
  choose χ_of c_of hshift hcompat using hshift_ex
  exact ⟨c, χ_of, c_of, hc_swap, fun s hs ↦ hc_sum s hs, fun s t ↦ (hshift s t).symm, hcompat⟩

end ThetaCross

end Lib.HilbertModularForms.Geometry.Engine
