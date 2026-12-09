module

public import Lib.HilbertModularForms.Geometry.Engine.RMFiberMap
import Lib.HilbertModularForms.Geometry.Engine.RMFamilyMaps
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open CartesianMonoidalCategory Complex IsLocalRing New.ThetaTori New.Variety.ThetaNull

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xshBicharacter_ratio_eq {S : Scheme} {H : Type} [AddCommGroup H]
    {L : LineBundle S (H × H)} {t : Spec (.of ℂ) ⟶ S} {v θ : H → ℂ} {l m o : H}
    (hv : ∀ a b, v (a + b) = v a * v b)
    (hL : L.IsHomogeneousCoords t fun k : H × H ↦ v k.1 * θ (l + k.1) * θ k.2)
    (ht : LandsIn t (L.opens (-o - l, m - o))) :
    L.transition (-o - l, m - o) (m - o - l, -o) (.of ℂ) t = v m := by
  have hu : IsUnit (v (-o - l) * θ (l + (-o - l)) * θ (m - o)) :=
    (hL.landsIn_iff_isUnit (-o - l, m - o)).1 ht
  rw [hL.transition_eq_mul_inverse hu (m - o - l, -o)]
  have h1 : l + (m - o - l) = m - o := by abel
  have h2 : l + (-o - l) = -o := by abel
  have h3 : m - o - l = m + (-o - l) := by abel
  dsimp only; rw [h1, h2, h3, hv, Ring.inverse_eq_inv]; rw [h2] at hu
  have hne1 : v (-o - l) ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hne2 : θ (-o) ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hne3 : θ (m - o) ≠ 0 := fun h0 ↦ by simp [h0] at hu
  field_simp [hne1, hne2, hne3]

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma exists_xsh_isRegularOn_bicharacter
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {B : Type} [CommRing B] [IsLocalRing B] (t : Spec (.of B) ⟶ Xsh.U_sh.toScheme) :
    ∃ (W : Xsh.U_sh.toScheme.Opens)
      (fn : RMLevelIndex P e (r * r * n) → RMLevelIndex P e (r * r * n) →
        PointFn Xsh.U_sh.toScheme),
      LandsIn t W ∧
      (∀ l m, PointFn.IsRegularOn (fn l m) W) ∧
      ∀ l m (p : HilbertHalfSpace F × RMTwoTorsionIndex P), LandsIn (Xsh.ηU p) W →
        fn l m (.of ℂ) (Xsh.ηU p) = rmLevelBicharacterVal P e n r l m := by
  let N := r * r * n; let M := r ^ i * N
  have hM0 : M ≠ 0 :=
    mul_ne_zero (pow_ne_zero i hr.pos.ne') (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  let ι_map := rmLevelIndexMap P e N M
  obtain ⟨ι_hom, hι_coe, -⟩ := exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0
  have hι0 : ι_map 0 = 0 := by dsimp only [ι_map]; rw [← hι_coe, map_zero]
  let c (ω : RMLevelIndex P e M) : LineBundle Xsh.U_sh.toScheme (RMLevelIndex P e N) :=
    (levelCoordBundle Csh ω).pull Xsh.U_sh.ι
  have hc (ω) : (c ω).IsLinearSystem :=
    (New.ProjSpace.isLinearSystem_hyperplaneBundle.pull _).pull _ |>.pull Xsh.U_sh.ι
  have : Finite (RMLevelIndex P e N) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  let _ : Fintype (RMLevelIndex P e N) := Fintype.ofFinite _
  choose o _ ho_neg ho_sub using fun s : RMLevelIndex P e N ↦
    rmIsNonvanishingIndex_of_mem_peakChartsOpen ι_map (levelCoordBundle Csh)
      (Xsh.peak (t (closedPoint B)).2) s
  let W : Xsh.U_sh.toScheme.Opens :=
    ⨅ (l : RMLevelIndex P e N) (m : RMLevelIndex P e N), ((c (ι_map l)).mul (c 0)).opens (-o m - l, m - o m)
  have hW : LandsIn t W := (landsIn_iInf _).2 fun l ↦ (landsIn_iInf _).2 fun m ↦
    landsIn_inf.2 ⟨landsIn_iff_mem.2 (ho_neg m l (-o m - l) (by abel)),
      landsIn_iff_mem.2 (by rw [← hι0]; exact ho_sub m 0 (m - o m) (by rw [zero_add]))⟩
  have h_cocycle (l m : RMLevelIndex P e N) :
      ∃ rfn : PointFn Xsh.U_sh.toScheme, PointFn.IsRegularOn rfn W ∧
        ∀ p : HilbertHalfSpace F × RMTwoTorsionIndex P, LandsIn (Xsh.ηU p) W →
          rfn (.of ℂ) (Xsh.ηU p) = rmLevelBicharacterVal P e n r l m := by
    let L := (c (ι_map l)).mul (c 0)
    have hW_le : W ≤ L.opens (-o m - l, m - o m) := (iInf_le _ l).trans (iInf_le _ m)
    refine ⟨L.transition (-o m - l, m - o m) (m - o m - l, -o m),
      (((hc (ι_map l)).mul (hc 0)).isRegularOn_transition _ _).mono hW_le, fun p hp ↦ ?_⟩
    obtain ⟨u, hu_unit, hu⟩ :=
      rmShiftedThetaCoord_eval_shift_unit (he := he) (hn := hn) (hr := hr) p.1 p.2 l 1 0
    have h_σ : (c (ι_map l)).IsHomogeneousCoords (Xsh.ηU p)
        (fun k ↦ rmShiftedThetaCoord P e n r p.1 p.2 k (rmLevelLift P e N p.1 l)) := by
      dsimp only [c]; rw [← Xsh.σ_pull (ι_map l), IsHomogeneousCoords.pull_iff]
      have hcomp := xsh_toUnit_comp_sigma_rmLevelIndexMap Xsh p l
      rw [Over.comp_left] at hcomp; change Xsh.ηU p ≫ (Xsh.σ (ι_map l)).left = _ at hcomp
      rw [hcomp]; exact xshExpPoint_isHomogeneousCoords Xsh p (rmLevelLift P e N p.1 l)
    have h_l_coords : (c (ι_map l)).IsHomogeneousCoords (Xsh.ηU p)
        (fun k ↦ rmLevelBicharacterVal P e n r l k *
          rmShiftedThetaCoord P e n r p.1 p.2 (l + k) 0) := by
      have h_eq : (fun k ↦ rmLevelBicharacterVal P e n r l k *
            rmShiftedThetaCoord P e n r p.1 p.2 (l + k) 0) =
          u⁻¹ • (fun k ↦ rmShiftedThetaCoord P e n r p.1 p.2 k (rmLevelLift P e N p.1 l)) := by
        ext k; have huk := hu k; simp only [Units.val_one, one_zsmul, zero_add] at huk
        rw [Pi.smul_apply, smul_eq_mul, huk, inv_mul_cancel_left₀ hu_unit.ne_zero]
      rw [h_eq]; exact h_σ.smul hu_unit.inv
    have h_0_coords : (c 0).IsHomogeneousCoords (Xsh.ηU p)
        (fun k ↦ rmShiftedThetaCoord P e n r p.1 p.2 k 0) := by
      dsimp only [c]; rw [IsHomogeneousCoords.pull_iff, Xsh.ηU_eq p]
      simpa [rmLevelLift_zero] using isHomogeneousCoords_rmShiftedClosure_point Csh p 0
    exact xshBicharacter_ratio_eq (θ := fun k ↦ rmShiftedThetaCoord P e n r p.1 p.2 k 0)
      (rmLevelBicharacterVal_add P he hn hr l) (h_l_coords.mul h_0_coords) (hp.mono hW_le)
  choose fn hfn_reg hfn_val using h_cocycle
  exact ⟨W, fn, hW, hfn_reg, hfn_val⟩

lemma exists_xsh_isThetaStructure [IsNoetherianRing O]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {B : Type} [CommRing B] [IsLocalRing B] (t : Spec (.of B) ⟶ Xsh.U_sh.toScheme)
    {T : Over (Spec (.of B))} [AddObj T] [ModuleObj (𝓞 F) T]
    {q : (Over.map t).obj T ⟶ Xsh.A_U} (hq : IsGroupBaseChange t (B := T) q) :
    ∃ c : RMLevelIndex P e (r * r * n) → AddChar (RMLevelIndex P e (r * r * n)) B,
      IsThetaStructure (rmLagrangian P he hn r)
        (AddMonoidHom.comp hq.pullSection.toAddMonoidHom (xshDualLevelSections Xsh))
        (Xsh.embeds.isLinearSystem.pull q.left) c := by
  let N := r * r * n
  have hM0 : r ^ i * N ≠ 0 :=
    mul_ne_zero (pow_ne_zero i hr.pos.ne') (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  obtain ⟨W, fn, hW, hfn_reg, hfn_val⟩ := exists_xsh_isRegularOn_bicharacter Xsh t
  have : Finite (RMTwoTorsionIndex P) := finite_rmTwoTorsionIndex P
  have hη_sep : IsSeparatingFamily fun p : HilbertHalfSpace F × RMTwoTorsionIndex P ↦
      (toUnit (Over.mk (Xsh.ηU p))).left :=
    ⟨isReduced_uSh Xsh, Xsh.τ₀_dense.mono (Set.range_subset_iff.2 fun δ ↦ ⟨(Xsh.τ₀, δ), rfl⟩)⟩
  have h_ext {r₁ r₂ : PointFn Xsh.U_sh.toScheme} (h₁ : r₁.IsRegularOn W) (h₂ : r₂.IsRegularOn W)
      (h : ∀ p, LandsIn (Xsh.ηU p) W → r₁ (.of ℂ) (Xsh.ηU p) = r₂ (.of ℂ) (Xsh.ηU p)) :
      r₁ (.of B) t = r₂ (.of B) t := hη_sep.pointFn_ext h₁ h₂ h _ t hW
  let c (s : RMLevelIndex P e N) : AddChar (RMLevelIndex P e N) B :=
    .mk (fun m ↦ fn s m (.of B) t)
      (h_ext (r₂ := 1) (hfn_reg s 0) (by simp [PointFn.IsRegularOn]) fun p hp ↦ by
        simp [hfn_val s 0 p hp, rmLevelBicharacterVal_zero P he hn hr])
      (fun m m' ↦ h_ext (r₂ := fn s m * fn s m') (hfn_reg s (m + m'))
        (((hfn_reg s m).mul (hfn_reg s m')).mono (le_inf le_rfl le_rfl))
        fun p hp ↦ by simp [hfn_val _ _ p hp, rmLevelBicharacterVal_add P he hn hr])
  refine ⟨c, fun s m ↦ h_ext (hfn_reg s (-m)) (hfn_reg m s) fun p hp ↦ by
      simp [hfn_val _ _ p hp, rmLevelBicharacterVal_neg_eq_swap P he hn hr],
    fun ε s ↦ ?_, fun s hs ↦ ?_, ?_, fun s hs ↦ ?_⟩
  · refine exists_isSectionLift_coordSection _ _ fun l m _ y hl hm ↦
      ⟨⟨(ε : ℤ) • l - s, by simp only [H0_smul, map_obj_left, coordSection, add_sub_cancel,
        smul_smul, Int.units_coe_mul_self, one_smul, pull_transition, PointFn.pull,
        landsIn_preimage.1 hl, Xsh.N_U.transition_self, mul_one, AddChar.val_isUnit, IsUnit.map]⟩,
      fun k ↦ ?_⟩
    have h_comm : ((ε : ℤ) • 𝟙 T).left ≫
          (translation (hq.pullSection (xshDualLevelSections Xsh s))).left ≫ q.left =
        q.left ≫ ((ε : ℤ) • 𝟙 Xsh.A_U).left ≫ (translation (xshDualLevelSections Xsh s)).left := by
      simpa [← hq.translation_comp, Int.cast_smul_eq_zsmul] using
        hq.smul_id_comp (ε : ℤ) =≫ (translation (xshDualLevelSections Xsh s)).left
    have h_reg (m' : RMLevelIndex P e N) :
        (PointFn.pull Xsh.A_U.hom (fn s m') * Xsh.N_U.transition l ((ε : ℤ) • (s + m'))).IsRegularOn
          (Xsh.A_U.hom ⁻¹ᵁ W ⊓ Xsh.N_U.opens l) :=
      ((hfn_reg s m').pull Xsh.A_U.hom).mul (Xsh.embeds.isLinearSystem.isRegularOn_transition l _)
    have h_law : (PointFn.pull Xsh.A_U.hom (fn s k) *
          Xsh.N_U.transition l ((ε : ℤ) • (s + k))) _ (y ≫ q.left) =
        (PointFn.pull Xsh.A_U.hom (fn s m) * Xsh.N_U.transition l ((ε : ℤ) • (s + m)) *
          PointFn.pull (((ε : ℤ) • 𝟙 Xsh.A_U) ≫ translation (xshDualLevelSections Xsh s)).left
            (Xsh.N_U.transition m k)) _ (y ≫ q.left) := by
      refine Xsh.eU_sep.pointFn_ext ((h_reg k).mono inf_le_left) ((h_reg m).mul
        ((Xsh.embeds.isLinearSystem.isRegularOn_transition m k).pull _)) ?_ _ _
        (by simpa [← h_comm, LandsIn.comp, hW] using ⟨hl, hm⟩)
      rintro ⟨p, z⟩ hz; dsimp only at hz ⊢
      rw [landsIn_inf, landsIn_inf, landsIn_preimage, landsIn_preimage] at hz
      obtain ⟨⟨hzW, hz_l⟩, hz_tr⟩ := hz
      have h_base : (xshExpPoint Xsh p z).left ≫ Xsh.A_U.hom = Xsh.ηU p := Over.w _
      rw [h_base] at hzW
      have h_tr_pt : (xshExpPoint Xsh p z).left ≫
            (((ε : ℤ) • 𝟙 Xsh.A_U) ≫ translation (xshDualLevelSections Xsh s)).left =
          (xshExpPoint Xsh p ((ε : ℤ) • z + rmLevelLift P e N p.1 s)).left := by
        have h1 : xshExpPoint Xsh p z ≫ ((ε : ℤ) • 𝟙 Xsh.A_U) ≫
              translation (xshDualLevelSections Xsh s) =
            xshExpPoint Xsh p ((ε : ℤ) • z) +
              toUnit ((Over.map (Xsh.ηU p)).obj (𝟙_ _)) ≫ xshDualLevelSections Xsh s := by
          rw [← Category.assoc, AddGrpObj.comp_zsmul _ (𝟙 Xsh.A_U) (ε : ℤ), Category.comp_id,
            comp_translation, xshExpPoint, ← map_zsmul, ← map_zsmul]
        have h2 : toUnit ((Over.map (Xsh.ηU p)).obj (𝟙_ _)) ≫ xshDualLevelSections Xsh s =
            xshExpPoint Xsh p (rmLevelLift P e N p.1 s) := by
          apply OverMorphism.ext
          rw [xshDualLevelSections, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply,
            (exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0).choose_spec.1]
          exact xsh_toUnit_comp_sigma_rmLevelIndexMap Xsh p s
        rw [← Over.comp_left, h1, h2, xshExpPoint, ← map_add, ← map_add]
      rw [h_tr_pt] at hz_tr
      obtain ⟨u, hu_unit, hu⟩ :=
        rmShiftedThetaCoord_eval_shift_unit (he := he) (hn := hn) (hr := hr) p.1 p.2 s ε z
      have h_z := xshExpPoint_isHomogeneousCoords Xsh p z
      have h_trz := xshExpPoint_isHomogeneousCoords Xsh p ((ε : ℤ) • z + rmLevelLift P e N p.1 s)
      have h_l_u := (h_z.landsIn_iff_isUnit l).1 hz_l
      have h_m_u := (h_trz.landsIn_iff_isUnit m).1 hz_tr
      simp only [Pi.mul_apply, PointFn.pull, h_base, h_tr_pt, hfn_val s _ p hzW,
        h_z.transition_eq_mul_inverse h_l_u, h_trz.transition_eq_mul_inverse h_m_u,
        Ring.inverse_eq_inv]
      rw [hu k, hu m]
      have hm_ne : rmShiftedThetaCoord P e n r p.1 p.2 ((ε : ℤ) • (s + m)) z ≠ 0 := fun h0 ↦ by
        rw [hu m, h0, mul_zero, mul_zero] at h_m_u; exact h_m_u.ne_zero rfl
      have hbm_ne : rmLevelBicharacterVal P e n r s m ≠ 0 := fun h0 ↦ by
        rw [hu m, h0, zero_mul, mul_zero] at h_m_u; exact h_m_u.ne_zero rfl
      field_simp [h_l_u.ne_zero, hu_unit.ne_zero, hm_ne, hbm_ne]
    have h_fn_val (m' : RMLevelIndex P e N) :
        (Spec.preimage (y ≫ T.hom)).hom (c s m') = fn s m' _ (y ≫ q.left ≫ Xsh.A_U.hom) := by
      have h_base : (y ≫ q.left) ≫ Xsh.A_U.hom = Spec.map (Spec.preimage (y ≫ T.hom)) ≫ t := by
        rw [Category.assoc, q.w, Spec.map_preimage]; rfl
      rw [← Category.assoc, h_base]; exact (hfn_reg s m' (Spec.preimage (y ≫ T.hom)) t hW).symm
    simpa [H0_smul, coordSection_val, h_fn_val, ← h_comm, Category.assoc] using h_law
  · refine H0_ext fun _ _ B' u hu ↦ Xsh.eU_sep.pointFn_ext
      (Xsh.embeds.isLinearSystem.isRegularOn_transition _ _)
      (Xsh.embeds.isLinearSystem.isRegularOn_transition _ _) ?_ B' _ hu
    rintro ⟨p, z⟩ hz_i; dsimp only at hz_i ⊢
    have h_coords := xshExpPoint_isHomogeneousCoords Xsh p z
    have h_i := (h_coords.landsIn_iff_isUnit _).1 hz_i
    have h_eq0 := congrFun (rmLevelThetaCoord_eq_zero_of_mem_rmLagrangian P he hn hr p.1 hs)
      (z + rmTwoTorsionLift P p.1 p.2)
    have h_sh0 : rmShiftedThetaCoord P e n r p.1 p.2 s z = rmShiftedThetaCoord P e n r p.1 p.2 0 z := by
      simp only [rmShiftedThetaCoord, h_eq0]
    simp only [h_coords.transition_eq_mul_inverse h_i, h_sh0]
  · simpa using hT.map (Spec.preimage (t ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom)).hom
  · have hsum_reg : (∑ l : rmLagrangian P he hn r, (fn s l.1) ^ 2).IsRegularOn W := by
      intro A B' φ u hu; simp only [Finset.sum_apply, Pi.pow_apply, map_sum, map_pow]
      exact Finset.sum_congr rfl fun l _ ↦ congrArg (· ^ 2) (hfn_reg s l.1 φ u hu)
    have hsum : (∑ l : rmLagrangian P he hn r, (fn s l.1) ^ 2) (.of B) t = 0 :=
      h_ext (r₂ := 0) hsum_reg (by simp [PointFn.IsRegularOn]) fun p hp ↦ by
        simpa [hfn_val _ _ p hp] using sum_rmLevelBicharacterVal_sq_eq_zero P he hn hr hs
    change ∑ l : rmLagrangian P he hn r, fn s l.1 (.of B) t ^ 2 = 0
    simpa only [Finset.sum_apply, Pi.pow_apply, Pi.zero_apply] using hsum

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xsh_picClass_neg_and_pairing_diag
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {T : Over Xsh.U_sh.toScheme} (y : T ⟶ Xsh.A_U) :
    Xsh.N_U.picClass.atPoint (-y) = Xsh.N_U.picClass.atPoint y ∧
      Xsh.N_U.picClass.pairing y y =
        2 • (Xsh.N_U.picClass.atPoint y - Xsh.N_U.picClass.atPoint 0) := by
  constructor
  · let M : LineBundle Xsh.A_U.left (RMLevelIndex P e (r * r * n)) :=
      { opens := fun i ↦ Xsh.N_U.opens (-i)
        transition := fun i j ↦ Xsh.N_U.transition (-i) (-j)
        cover := ((Equiv.neg (RMLevelIndex P e (r * r * n))).iSup_comp
          (g := fun i ↦ Xsh.N_U.opens i)).trans Xsh.N_U.cover
        regular := fun i j ↦ Xsh.N_U.regular (-i) (-j)
        transition_self := fun i A t ht ↦ Xsh.N_U.transition_self (-i) A t ht
        transition_trans := fun i j k A t hi hj hk ↦ Xsh.N_U.transition_trans (-i) (-j) (-k) A t hi hj hk }
    have hM_lin : M.IsLinearSystem :=
      { isRegularOn_transition := fun i j ↦ Xsh.embeds.isLinearSystem.isRegularOn_transition (-i) (-j)
        transition_eq_zero := fun j _ ht ↦ Xsh.embeds.isLinearSystem.transition_eq_zero (-j) ht
        isHomogeneousCoords_transition := fun ht ↦ .intro
          (fun j ↦ (Xsh.embeds.isLinearSystem.isHomogeneousCoords_transition ht (-j)).1)
          (fun j k hj ↦ (Xsh.embeds.isLinearSystem.isHomogeneousCoords_transition ht (-j)).2 (-k) hj) }
    have hM_pic : M.picClass = Xsh.N_U.picClass :=
      picClass_eq_of_isHomogeneousCoords (s := fun j i ↦ Xsh.N_U.transition (-i) j)
        (fun j ↦ ⟨fun i ↦ Xsh.embeds.isLinearSystem.isRegularOn_transition (-i) j,
          fun i k A t hi hk ↦ (Xsh.embeds.isLinearSystem.isSection j).2 (-i) (-k) A t hi hk⟩)
        fun i A t ht ↦ Xsh.embeds.isLinearSystem.isHomogeneousCoords_transition ht
    have h_pull_eq : Xsh.N_U.pull (-𝟙 Xsh.A_U).left = M := by
      refine hM_lin.ext_of_transition_eq_mul (Xsh.embeds.isLinearSystem.pull _)
        fun i j k A t hi hj ↦ ?_
      refine Xsh.eU_sep.pointFn_ext
        (((Xsh.embeds.isLinearSystem.isRegularOn_transition j k).pull (-𝟙 Xsh.A_U).left).mono inf_le_right)
        ((((Xsh.embeds.isLinearSystem.isRegularOn_transition j i).pull (-𝟙 Xsh.A_U).left).mul
          (Xsh.embeds.isLinearSystem.isRegularOn_transition (-i) (-k))).mono (by rw [inf_comm]))
        ?_ A t (landsIn_inf.2 ⟨hi, hj⟩)
      rintro ⟨p, z⟩ hz; dsimp only at hz ⊢; rw [landsIn_inf, landsIn_preimage] at hz
      have h_neg_pt : (xshExpPoint Xsh p z).left ≫ (-𝟙 Xsh.A_U).left = (xshExpPoint Xsh p (-z)).left :=
        congrArg Over.Hom.left (show xshExpPoint Xsh p z ≫ (-𝟙 Xsh.A_U) =
            (isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU p)).pointEquiv
              ((Xsh.u p).expMap (-z)) by rw [AddGrpObj.comp_neg, Category.comp_id, map_neg, map_neg])
      rw [h_neg_pt] at hz
      obtain ⟨ε, hε, h_neg_th⟩ := rmShiftedThetaCoord_neg P he hn hr p.1 p.2
      have hε_ne : ε ≠ 0 := fun h0 ↦ by simp [h0] at hε
      have h_z := xshExpPoint_isHomogeneousCoords Xsh p z
      have h_nz := xshExpPoint_isHomogeneousCoords Xsh p (-z)
      have h_i_u := (h_z.landsIn_iff_isUnit (-i)).1 hz.1
      have h_j_u := (h_nz.landsIn_iff_isUnit j).1 hz.2
      have h_i_th : rmShiftedThetaCoord P e n r p.1 p.2 i (-z) =
          ε * rmShiftedThetaCoord P e n r p.1 p.2 (-i) z := by
        simpa [neg_neg] using h_neg_th (-i) z
      have h_j_th : rmShiftedThetaCoord P e n r p.1 p.2 j (-z) =
          ε * rmShiftedThetaCoord P e n r p.1 p.2 (-j) z := by
        simpa [neg_neg] using h_neg_th (-j) z
      have h_k_th : rmShiftedThetaCoord P e n r p.1 p.2 k (-z) =
          ε * rmShiftedThetaCoord P e n r p.1 p.2 (-k) z := by
        simpa [neg_neg] using h_neg_th (-k) z
      simp only [Pi.mul_apply, PointFn.pull, h_neg_pt, h_z.transition_eq_mul_inverse h_i_u,
        h_nz.transition_eq_mul_inverse h_j_u, h_i_th, h_j_th, h_k_th, Ring.inverse_eq_inv]
      have h_nj_u : rmShiftedThetaCoord P e n r p.1 p.2 (-j) z ≠ 0 := fun h0 ↦ by
        rw [h_j_th, h0, mul_zero] at h_j_u; exact h_j_u.ne_zero rfl
      field_simp [h_i_u.ne_zero, h_nj_u, hε_ne]
    have h_pic_neg : Xsh.N_U.picClass.pull (-𝟙 Xsh.A_U).left = Xsh.N_U.picClass := by
      rw [Pic.pull_picClass, h_pull_eq, hM_pic]
    have hy_neg : -y = y ≫ (-𝟙 Xsh.A_U) := by rw [AddGrpObj.comp_neg, Category.comp_id]
    rw [hy_neg, Pic.atPoint, Pic.atPoint, Over.comp_left, Pic.pull_comp, h_pic_neg]
  · have h_par := Xsh.parallelogram y y; rw [sub_self] at h_par
    simp only [Pic.pairing]; linear_combination (norm := abel) h_par

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xsh_eq_of_level_coords_eq [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {B : CommRingCat} (t t' : Spec B ⟶ Xsh.U_sh.toScheme)
    (h_base : t ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom = t' ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom)
    (h_coords : ∀ ω : RMLevelIndex P e (r ^ i * (r * r * n)),
      Xsh.N_U.pull (t ≫ (Xsh.σ ω).left) = Xsh.N_U.pull (t' ≫ (Xsh.σ ω).left)) :
    t = t' := by
  let _ : Fintype (RMLevelIndex P e (r ^ i * (r * r * n))) := Fintype.ofFinite _
  have hπ := isProjEmbedding_pi_rmShiftedLevelCoordBundle Csh
  have h_pull : (LineBundle.pi (levelCoordBundle Csh)).pull (t ≫ Xsh.U_sh.ι) =
      (LineBundle.pi (levelCoordBundle Csh)).pull (t' ≫ Xsh.U_sh.ι) := by
    simp only [pull_pi]; congr 1; funext ω
    rw [LineBundle.pull_comp, LineBundle.pull_comp, ← Xsh.σ_pull ω,
      ← LineBundle.pull_comp, ← LineBundle.pull_comp, h_coords ω]
  exact (cancel_mono Xsh.U_sh.ι).1 (hπ.ext h_pull (by simpa [Category.assoc] using h_base))

def xshHasSpanningCoords
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {k : Type} [Field k] (x₀ : Spec (.of k) ⟶ Xsh.U_sh.toScheme) : Prop :=
  ∀ ⦃B : Type⦄ [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (b : Spec (.of B) ⟶ Spec (.of k)),
    HasConstFunctions (xshFiber Xsh (b ≫ x₀)).hom ∧
    Submodule.span B (Set.range (coordSection
      (Xsh.embeds.of_isPullback
        (isGroupBaseChange_counit (O := 𝓞 F) (b ≫ x₀)).isPullback).isLinearSystem)) = ⊤


end Lib.HilbertModularForms.Geometry.Engine
