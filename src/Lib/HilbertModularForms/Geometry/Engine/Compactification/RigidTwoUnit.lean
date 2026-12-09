module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.RigidTwoBase
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.RigidTwoPoly
import Lib.AlgebraicGeometry.Degeneration.BLExtendUnitHom
import Lib.AlgebraicGeometry.Degeneration.ThetaLagrangianOrth
import Lib.AlgebraicGeometry.Degeneration.ThetaValuationBase
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rigidified `[2]^*`-Frame Global Unit Identification on Uniformization Witnesses

Assembles the symmetric-box units from `exists_polyUnit_rigidTwo` (`RigidTwoPoly`) into a global
unit `U ∈ (EntireLaurent F₁ g)ˣ` with `U(1) = 1`, identifies `U = X^{-χ₀}` via `unique_rigidTwoUnit`,
and evaluates `rmRigidTwoFrame X` at every torus point `w.u_F₁ x`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

section RigidTwoUnit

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
  [CharZero F₁] [Algebra E' F₁] [NormedAlgebra (DVRFrac V' E') F₁]
  (w : UniformizationPointsWitness (g := Module.finrank ℚ F) V' E' 𝒜
    (X.N_U.pull (genericFibreToFamily arc eA)) M_tor F₁)

private lemma exists_entireUnit_rigidTwo
    (k : RMLevelIndex P e (r * r * n)) (hk : EntireLaurent.eval (L := F₁) 1 (w.F_laurent k) ≠ 0) :
    ∃ U : (EntireLaurent F₁ (Module.finrank ℚ F))ˣ,
      ∀ (z : Fin (Module.finrank ℚ F) → F₁ˣ) (j₁ j₃ : RMLevelIndex P e (r * r * n)),
        EntireLaurent.eval (L := F₁) (z ^ 2) (w.F_laurent j₁) ≠ 0 →
        EntireLaurent.eval (L := F₁) z (w.F_laurent j₃) ≠ 0 →
        EntireLaurent.eval (L := F₁) z (U : EntireLaurent F₁ (Module.finrank ℚ F)) *
            (rmRigidTwoFrame X ((j₁, k), j₃) (.of F₁) ((w.u_F₁ z).left ≫ famProj arc eA) *
              EntireLaurent.eval (L := F₁) (z ^ 2) (w.F_laurent j₁) *
              (EntireLaurent.eval (L := F₁) 1 (w.F_laurent k)) ^ 3) =
          (EntireLaurent.eval (L := F₁) z (w.F_laurent j₃)) ^ 4 := by
  classical
  let g := Module.finrank ℚ F; let q := ‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))
  have hq0 : 0 < q := Real.rpow_pos_of_pos w.hϖ0 _
  have hq1 : q < 1 := Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)
  let rad (N : ℕ) := symmBox q hq0 hq1 g (N + 1)
  have hle (N : ℕ) : rad N ≤ rad (N + 1) := boxRadii_le_boxRadii (fun _ ↦ by omega) (fun _ ↦ by omega)
  have hunit_le (N : ℕ) : PolyannulusRadii.unit g ≤ rad N := fun _ ↦ by
    simp only [PolyannulusRadii.unit, rad, symmBox, boxRadii, zpow_neg, zpow_natCast]
    exact ⟨pow_le_one₀ hq0.le hq1.le, (one_le_inv₀ (pow_pos hq0 _)).mpr (pow_le_one₀ hq0.le hq1.le)⟩
  choose uN huN using fun N : ℕ ↦ exists_polyUnit_rigidTwo arc eA w k hk (N + 1) (by omega)
  have hex_eval_ne (z : Fin g → F₁ˣ) : ∃ j, EntireLaurent.eval (L := F₁) z (w.F_laurent j) ≠ 0 := by
    obtain ⟨j, hj⟩ := (X.N_U.pull (famProj arc eA)).exists_landsIn (w.u_F₁ z).left
    have hc := w.hF_coords z
    rw [IsHomogeneousCoords.pull_iff, IsHomogeneousCoords.pull_iff, Category.assoc] at hc
    exact ⟨j, isUnit_iff_ne_zero.mp ((hc.landsIn_iff_isUnit j).mp (New.landsIn_preimage.mp hj))⟩
  have hres (N : ℕ) : Units.map (Polyannulus.restrict (hle N)).toMonoidHom (uN (N + 1)) = uN N := by
    apply Units.ext; rw [Units.coe_map]
    apply sub_eq_zero.mp; apply Polyannulus.restrict_injective (hunit_le N); rw [map_zero]
    refine polyannulus_eq_zero_of_eval_unit_seq_zero w.ϖ_F₁ w.hϖ0 w.hϖ1 _ fun m ↦ ?_
    let z := fun i ↦ unitSeq w.ϖ_F₁ w.hϖ0 w.hϖ1 (m i)
    have hzu : ∀ i, (PolyannulusRadii.unit g).ρ i ≤ ‖(z i : F₁)‖ ∧ ‖(z i : F₁)‖ ≤ (PolyannulusRadii.unit g).R i :=
      fun i ↦ ⟨(norm_unitSeq w.ϖ_F₁ w.hϖ0 w.hϖ1 (m i)).ge, (norm_unitSeq w.ϖ_F₁ w.hϖ0 w.hϖ1 (m i)).le⟩
    have hzr : ∀ i, (rad N).ρ i ≤ ‖(z i : F₁)‖ ∧ ‖(z i : F₁)‖ ≤ (rad N).R i := PolyannulusRadii.mem_of_le (hunit_le N) hzu
    have hzr' : ∀ i, (rad (N + 1)).ρ i ≤ ‖(z i : F₁)‖ ∧ ‖(z i : F₁)‖ ≤ (rad (N + 1)).R i := PolyannulusRadii.mem_of_le (hle N) hzr
    obtain ⟨j₁, hj₁⟩ := hex_eval_ne (z ^ 2); obtain ⟨j₃, hj₃⟩ := hex_eval_ne z
    have h1 := huN N z hzr j₁ j₃ hj₁ hj₃; have h2 := huN (N + 1) z hzr' j₁ j₃ hj₁ hj₃
    have hden_ne : rmRigidTwoFrame X ((j₁, k), j₃) (.of F₁) ((w.u_F₁ z).left ≫ famProj arc eA) *
        EntireLaurent.eval (L := F₁) (z ^ 2) (w.F_laurent j₁) * (EntireLaurent.eval (L := F₁) 1 (w.F_laurent k)) ^ 3 ≠ 0 := by
      have hne4 : (EntireLaurent.eval (L := F₁) z (w.F_laurent j₃)) ^ 4 ≠ 0 := pow_ne_zero 4 hj₃
      intro h0; rw [h0, mul_zero] at h1; exact hne4 h1.symm
    have heq := mul_right_cancel₀ hden_ne (h2.trans h1.symm)
    rw [Polyannulus.eval_restrict, map_sub]
    change Polyannulus.eval (K := F₁) (L := F₁) (rad N) z hzr
        (Polyannulus.restrict (hle N) (uN (N + 1) : Polyannulus F₁ g (rad (N + 1)))) -
        Polyannulus.eval (K := F₁) (L := F₁) (rad N) z hzr (uN N : Polyannulus F₁ g (rad N)) = 0
    rw [Polyannulus.eval_restrict, heq, sub_self]
  have hcoeff (N : ℕ) (m : Fin g → ℤ) : (uN N : Polyannulus F₁ g (rad N)).coeff m = (uN 0 : Polyannulus F₁ g (rad 0)).coeff m ∧
      ((uN N)⁻¹ : (Polyannulus F₁ g (rad N))ˣ).val.coeff m = ((uN 0)⁻¹ : (Polyannulus F₁ g (rad 0))ˣ).val.coeff m := by
    induction N with
    | zero => exact ⟨rfl, rfl⟩
    | succ N ih =>
      refine ⟨(congrArg (·.coeff m) (congrArg Units.val (hres N))).trans ih.1, ?_⟩
      have hinv := congrArg (fun a : (Polyannulus F₁ g (rad N))ˣ ↦
        ((a⁻¹ : (Polyannulus F₁ g (rad N))ˣ) : Polyannulus F₁ g (rad N)).coeff m) (hres N)
      rw [← map_inv] at hinv
      exact hinv.trans ih.2
  let U_glob : EntireLaurent F₁ g := ⟨fun m ↦ (uN 0 : Polyannulus F₁ g (rad 0)).coeff m, fun R ↦ by
    obtain ⟨N, hN, hRN⟩ := symmBox_covers' hq0 hq1 R; obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    exact (Polyannulus.restrict hRN (uN M : Polyannulus F₁ g (rad M))).tendsto_zero.congr fun m ↦ by
      change ‖(uN M : Polyannulus F₁ g (rad M)).coeff m‖ * _ = ‖(uN 0 : Polyannulus F₁ g (rad 0)).coeff m‖ * _
      rw [(hcoeff M m).1]⟩
  let V_glob : EntireLaurent F₁ g := ⟨fun m ↦ ((uN 0)⁻¹ : (Polyannulus F₁ g (rad 0))ˣ).val.coeff m, fun R ↦ by
    obtain ⟨N, hN, hRN⟩ := symmBox_covers' hq0 hq1 R; obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    exact (Polyannulus.restrict hRN ((uN M)⁻¹ : (Polyannulus F₁ g (rad M))ˣ).val).tendsto_zero.congr fun m ↦ by
      change ‖((uN M)⁻¹ : (Polyannulus F₁ g (rad M))ˣ).val.coeff m‖ * _ =
        ‖((uN 0)⁻¹ : (Polyannulus F₁ g (rad 0))ˣ).val.coeff m‖ * _
      rw [(hcoeff M m).2]⟩
  have hU0 : U_glob.toPolyannulus (rad 0) = (uN 0 : Polyannulus F₁ g (rad 0)) := Polyannulus.ext fun _ ↦ rfl
  have hV0 : V_glob.toPolyannulus (rad 0) = ((uN 0)⁻¹ : (Polyannulus F₁ g (rad 0))ˣ).val := Polyannulus.ext fun _ ↦ rfl
  have hUV : U_glob * V_glob = 1 := EntireLaurent.toPolyannulus_injective (rad 0) <| by
    rw [map_mul, map_one, hU0, hV0]; exact (uN 0).mul_inv
  refine ⟨⟨U_glob, V_glob, hUV, (mul_comm _ _).trans hUV⟩, fun z j₁ j₃ hj₁ hj₃ ↦ ?_⟩
  let Rz := PolyannulusRadii.sphere (fun i ↦ ‖(z i : F₁)‖) (fun i ↦ norm_pos_iff.mpr (z i).ne_zero)
  obtain ⟨N, hN, hRN⟩ := symmBox_covers' hq0 hq1 Rz
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hzM : ∀ i, (rad M).ρ i ≤ ‖(z i : F₁)‖ ∧ ‖(z i : F₁)‖ ≤ (rad M).R i :=
    fun i ↦ ⟨(hRN i).1, (hRN i).2⟩
  have heq_toPoly : U_glob.toPolyannulus (rad M) = (uN M : Polyannulus F₁ g (rad M)) :=
    Polyannulus.ext fun m ↦ (hcoeff M m).1.symm
  have hev : EntireLaurent.eval (L := F₁) z U_glob =
      Polyannulus.eval (K := F₁) (L := F₁) (rad M) z hzM (uN M : Polyannulus F₁ g (rad M)) := by
    rw [← heq_toPoly, Polyannulus.eval_apply, EntireLaurent.eval_apply]; rfl
  change EntireLaurent.eval (L := F₁) z U_glob * _ = _
  rw [hev]; exact huN M z hzM j₁ j₃ hj₁ hj₃

/-- Exact evaluation of `rmRigidTwoFrame X` at every torus uniformization point `w.u_F₁ x`. -/
theorem rigidTwoFrame_eval_witness
    (χ₀ : Fin (Module.finrank ℚ F) → ℤ)
    (hsym : ∀ y : w.u_F₁.ker, w.a.d y = w.a.d y⁻¹ * evalChar χ₀ y.1)
    (k : RMLevelIndex P e (r * r * n)) (hk : EntireLaurent.eval (L := F₁) 1 (w.F_laurent k) ≠ 0)
    (x : Fin (Module.finrank ℚ F) → F₁ˣ) (j₁ j₃ : RMLevelIndex P e (r * r * n))
    (hj₁ : EntireLaurent.eval (L := F₁) (x ^ 2) (w.F_laurent j₁) ≠ 0)
    (hj₃ : EntireLaurent.eval (L := F₁) x (w.F_laurent j₃) ≠ 0) :
    rmRigidTwoFrame X ((j₁, k), j₃) (.of F₁) ((w.u_F₁ x).left ≫ famProj arc eA) *
        EntireLaurent.eval (L := F₁) (x ^ 2) (w.F_laurent j₁) *
        (EntireLaurent.eval (L := F₁) 1 (w.F_laurent k)) ^ 3 =
      (evalChar χ₀ x).val * (EntireLaurent.eval (L := F₁) x (w.F_laurent j₃)) ^ 4 := by
  let g := Module.finrank ℚ F
  obtain ⟨U, hU_eval⟩ := exists_entireUnit_rigidTwo arc eA w k hk
  have hex_eval_ne (z : Fin g → F₁ˣ) : ∃ j, EntireLaurent.eval (L := F₁) z (w.F_laurent j) ≠ 0 := by
    obtain ⟨j, hj⟩ := (X.N_U.pull (famProj arc eA)).exists_landsIn (w.u_F₁ z).left
    have hc := w.hF_coords z
    rw [IsHomogeneousCoords.pull_iff, IsHomogeneousCoords.pull_iff, Category.assoc] at hc
    exact ⟨j, isUnit_iff_ne_zero.mp ((hc.landsIn_iff_isUnit j).mp (New.landsIn_preimage.mp hj))⟩
  have hU_one : EntireLaurent.eval (L := F₁) 1 (U : EntireLaurent F₁ g) = 1 := by
    have h1 := hU_eval 1 k k (by simpa using hk) hk
    rw [one_pow, u_F₁_one_left arc eA w,
      rmRigidTwoFrame_zero X k (.of F₁) (arcBaseMapF₁ arc E' F₁) (landsIn_levelCoordBundle_of_eval_one_ne_zero arc eA w hk),
      one_mul, ← pow_succ'] at h1
    exact mul_right_cancel₀ (pow_ne_zero 4 hk) (h1.trans (one_mul _).symm)
  have hfk0 : w.F_laurent k ≠ 0 := fun h0 ↦ hk (by simp [h0])
  have hU_eq : ∀ y : w.u_F₁.ker, EntireLaurent.translate y.1 ((U : EntireLaurent F₁ g) * powTwoLaurent (w.F_laurent k)) =
      ((w.a.factor y : EntireLaurent F₁ g) ^ 4) * ((U : EntireLaurent F₁ g) * powTwoLaurent (w.F_laurent k)) := fun y ↦ by
    apply sub_eq_zero.mp; apply EntireLaurent.toPolyannulus_injective (PolyannulusRadii.unit g); rw [map_zero]
    refine polyannulus_eq_zero_of_eval_unit_seq_zero w.ϖ_F₁ w.hϖ0 w.hϖ1 _ fun m ↦ ?_
    let z := fun i ↦ unitSeq w.ϖ_F₁ w.hϖ0 w.hϖ1 (m i)
    have hzu : ∀ i, (PolyannulusRadii.unit g).ρ i ≤ ‖(z i : F₁)‖ ∧ ‖(z i : F₁)‖ ≤ (PolyannulusRadii.unit g).R i :=
      fun i ↦ ⟨(norm_unitSeq w.ϖ_F₁ w.hϖ0 w.hϖ1 (m i)).ge, (norm_unitSeq w.ϖ_F₁ w.hϖ0 w.hϖ1 (m i)).le⟩
    have hev_p (f : EntireLaurent F₁ g) :
        Polyannulus.eval (K := F₁) (L := F₁) (PolyannulusRadii.unit g) z hzu (f.toPolyannulus _) =
          EntireLaurent.eval (L := F₁) z f := by
      rw [Polyannulus.eval_apply, EntireLaurent.eval_apply]; rfl
    rw [map_sub, map_sub]
    change Polyannulus.eval (K := F₁) (L := F₁) (PolyannulusRadii.unit g) z hzu _ -
        Polyannulus.eval (K := F₁) (L := F₁) (PolyannulusRadii.unit g) z hzu _ = 0
    rw [hev_p, hev_p, sub_eq_zero]
    rw [EntireLaurent.eval_translate, EntireLaurent.eval_mul, EntireLaurent.eval_mul, EntireLaurent.eval_mul,
      powTwoLaurent_eval, powTwoLaurent_eval, map_pow]
    have hmul_sq : (y.1 * z) ^ 2 = (y ^ 2).1 * z ^ 2 := by rw [mul_pow]; rfl
    have hfk_tr : EntireLaurent.eval (L := F₁) ((y.1 * z) ^ 2) (w.F_laurent k) =
        EntireLaurent.eval (L := F₁) (z ^ 2) (w.a.factor (y ^ 2) : EntireLaurent F₁ g) *
          EntireLaurent.eval (L := F₁) (z ^ 2) (w.F_laurent k) := by
      rw [hmul_sq, ← EntireLaurent.eval_translate, w.hF_mem k (y ^ 2), EntireLaurent.eval_mul]
    by_cases hzk : EntireLaurent.eval (L := F₁) (z ^ 2) (w.F_laurent k) = 0
    · rw [hfk_tr, hzk, mul_zero, mul_zero, mul_zero, mul_zero]
    · obtain ⟨j₃, hj₃⟩ := hex_eval_ne z
      have hj₃_tr : EntireLaurent.eval (L := F₁) (y.1 * z) (w.F_laurent j₃) =
          EntireLaurent.eval (L := F₁) z (w.a.factor y : EntireLaurent F₁ g) *
            EntireLaurent.eval (L := F₁) z (w.F_laurent j₃) := by
        rw [← EntireLaurent.eval_translate, w.hF_mem j₃ y, EntireLaurent.eval_mul]
      have hfac_ne : EntireLaurent.eval (L := F₁) z (w.a.factor y : EntireLaurent F₁ g) ≠ 0 := by
        rw [w.a.factor_eq_monomial, EntireLaurent.eval_monomial, Algebra.algebraMap_self_apply]
        exact mul_ne_zero (inv_ne_zero (w.a.d y).ne_zero) (Units.ne_zero _)
      have hfac2_ne : EntireLaurent.eval (L := F₁) (z ^ 2) (w.a.factor (y ^ 2) : EntireLaurent F₁ g) ≠ 0 := by
        rw [w.a.factor_eq_monomial, EntireLaurent.eval_monomial, Algebra.algebraMap_self_apply]
        exact mul_ne_zero (inv_ne_zero (w.a.d (y ^ 2)).ne_zero) (Units.ne_zero _)
      have h1 := hU_eval z k j₃ hzk hj₃
      have h2 := hU_eval (y.1 * z) k j₃ (hfk_tr ▸ mul_ne_zero hfac2_ne hzk) (hj₃_tr ▸ mul_ne_zero hfac_ne hj₃)
      have hu_yz : w.u_F₁ (y.1 * z) = w.u_F₁ z := by
        rw [w.u_F₁.map_mul, MonoidHom.mem_ker.mp y.2, ← w.u_F₁.map_one, ← w.u_F₁.map_mul, one_mul]
      rw [hu_yz, hj₃_tr] at h2
      rw [mul_pow (EntireLaurent.eval (L := F₁) z (w.a.factor y : EntireLaurent F₁ g))] at h2
      have hrf_ne : rmRigidTwoFrame X ((k, k), j₃) (.of F₁) ((w.u_F₁ z).left ≫ famProj arc eA) *
          (EntireLaurent.eval (L := F₁) 1 (w.F_laurent k)) ^ 3 ≠ 0 := by
        intro h0
        have hzero : EntireLaurent.eval (L := F₁) z (U : EntireLaurent F₁ g) *
            (rmRigidTwoFrame X ((k, k), j₃) (.of F₁) ((w.u_F₁ z).left ≫ famProj arc eA) *
              EntireLaurent.eval (L := F₁) (z ^ 2) (w.F_laurent k) *
              (EntireLaurent.eval (L := F₁) 1 (w.F_laurent k)) ^ 3) = 0 := by
          rw [mul_right_comm (rmRigidTwoFrame _ _ _ _), h0, zero_mul, mul_zero]
        exact pow_ne_zero 4 hj₃ (h1.symm.trans hzero)
      have h_alg1 (a b r c : F₁) : a * b * (r * c) = a * (r * b * c) := by ring
      have h_alg2 (f u r k c : F₁) : f * (u * (r * k * c)) = f * (u * k) * (r * c) := by ring
      refine mul_right_cancel₀ hrf_ne ?_
      calc EntireLaurent.eval (L := F₁) (y.1 * z) (U : EntireLaurent F₁ g) *
              EntireLaurent.eval (L := F₁) ((y.1 * z) ^ 2) (w.F_laurent k) *
              (rmRigidTwoFrame X ((k, k), j₃) (.of F₁) ((w.u_F₁ z).left ≫ famProj arc eA) *
                (EntireLaurent.eval (L := F₁) 1 (w.F_laurent k)) ^ 3)
          = EntireLaurent.eval (L := F₁) (y.1 * z) (U : EntireLaurent F₁ g) *
              (rmRigidTwoFrame X ((k, k), j₃) (.of F₁) ((w.u_F₁ z).left ≫ famProj arc eA) *
                EntireLaurent.eval (L := F₁) ((y.1 * z) ^ 2) (w.F_laurent k) *
                (EntireLaurent.eval (L := F₁) 1 (w.F_laurent k)) ^ 3) := h_alg1 _ _ _ _
        _ = EntireLaurent.eval (L := F₁) z (w.a.factor y : EntireLaurent F₁ g) ^ 4 *
              (EntireLaurent.eval (L := F₁) z (w.F_laurent j₃)) ^ 4 := h2
        _ = EntireLaurent.eval (L := F₁) z (w.a.factor y : EntireLaurent F₁ g) ^ 4 *
              (EntireLaurent.eval (L := F₁) z (U : EntireLaurent F₁ g) *
                (rmRigidTwoFrame X ((k, k), j₃) (.of F₁) ((w.u_F₁ z).left ≫ famProj arc eA) *
                  EntireLaurent.eval (L := F₁) (z ^ 2) (w.F_laurent k) *
                  (EntireLaurent.eval (L := F₁) 1 (w.F_laurent k)) ^ 3)) := by rw [← h1]
        _ = _ := h_alg2 _ _ _ _ _
  have hU_mon : (U : EntireLaurent F₁ g) = EntireLaurent.monomial (-χ₀) (1 : F₁) :=
    unique_rigidTwoUnit w.a χ₀ hsym w.isPeriodLattice_ker U hU_one (w.hF_mem k) hfk0 hU_eq
  have hfinal := hU_eval x j₁ j₃ hj₁ hj₃
  rw [hU_mon, EntireLaurent.eval_monomial, Algebra.algebraMap_self_apply, one_mul, evalChar_neg,
    Units.val_inv_eq_inv_val] at hfinal
  have hmul := congrArg ((evalChar χ₀ x).val * ·) hfinal
  simpa only [← mul_assoc, mul_inv_cancel₀ (evalChar χ₀ x).ne_zero, one_mul] using hmul

end RigidTwoUnit

end Lib.HilbertModularForms.Geometry.Engine
