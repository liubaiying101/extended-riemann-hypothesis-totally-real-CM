module

public import Lib.AlgebraicGeometry.Degeneration.UniformizationAutomorphy
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.RigidTwoBase
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.TorsionUniformization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Theta Transition Identities on `X.A_U` and Lagrangian Invariance of `w.F_laurent`

Without assuming invertibility of `|T|` in the base ring `O`, establishes:
- `fiberGrpIso_hom_left_fst`: compatibility between `fiberGrpIso` and `famProj`;
- `rm_theta_shift_transition_eq` and `rm_theta_lagrangian_transition_eq` on `X.A_U` via `X.eU_sep`;
- `witness_F_laurent_eq_zero_of_mem_lagrangian`: `w.F_laurent l = w.F_laurent 0` for `l ∈ Lg`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

section ThetaShiftBase

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  [Fintype (RMLevelIndex P e (r * r * n))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  {X : RMConcreteFamily P he hn hr hr1 i ιO C} {w₀ : C.scheme.left}

private lemma mapGrp_pullbackComp_hom_left_fst {S₁ S₂ S₃ : Scheme.{0}}
    {f : S₂ ⟶ S₃} {g : S₁ ⟶ S₂} {k : S₁ ⟶ S₃} (h : g ≫ f = k) (G : Grp (Over S₃)) :
    ((Functor.mapGrpCompIso.symm.app G ≪≫
      (Functor.mapGrpNatIso (Over.pullbackCompIsoOfEq h)).app G).hom.hom.hom).left ≫
      Limits.pullback.fst G.X.hom k =
    Limits.pullback.fst ((Over.pullback f).obj G.X).hom g ≫ Limits.pullback.fst G.X.hom f := by
  have heq : (Functor.mapGrpCompIso.symm.app G ≪≫
      (Functor.mapGrpNatIso (Over.pullbackCompIsoOfEq h)).app G).hom.hom.hom =
      (Over.pullbackCompIsoOfEq h).hom.app G.X := by
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Grp.comp', Mon.comp_hom',
      Functor.mapGrpCompIso_inv_app_hom_hom, Functor.mapGrpNatIso_hom_app_hom_hom]
    exact Category.id_comp _
  exact (congrArg (fun m ↦ m.left ≫ Limits.pullback.fst G.X.hom k) heq).trans
    (Over.pullbackCompIsoOfEq_hom_app_left_fst h G.X)

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma fiberGrpIso_hom_left_fst (arc : RMGenericArc X w₀) {V' E' F₁ : Type} [CommRing V']
    [Field E'] [Field F₁] [Algebra V' E'] [Algebra arc.E E'] [Algebra E' F₁]
    {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜]
    (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅
      (arc.abelianVariety.baseChange E').toOver) :
    (fiberGrpIso arc eA (F₁ := F₁)).hom.left ≫
        Limits.pullback.fst X.A_U.hom (arcBaseMapF₁ arc E' F₁) =
      famProj arc eA (F₁ := F₁) := by
  let G0 : Grp (Over X.U_ab.toScheme) := { X := X.A_U, grp := rmAbelianGrpObj X }
  let s1 := Spec.algebraMap arc.E E'; let s2 := Spec.algebraMap E' F₁
  let M1 := Functor.mapGrpCompIso.symm.app G0 ≪≫
    (Functor.mapGrpNatIso (Over.pullbackCompIsoOfEq
      (rfl : arcBaseMapE' arc E' = s1 ≫ arc.genPoint))).app G0
  let M2 := Functor.mapGrpCompIso.symm.app G0 ≪≫
    (Functor.mapGrpNatIso (Over.pullbackCompIsoOfEq
      (rfl : arcBaseMapF₁ arc E' F₁ = s2 ≫ arcBaseMapE' arc E'))).app G0
  let m1 : ((Over.pullback s1).obj ((Over.pullback arc.genPoint).obj X.A_U)).left ⟶
      ((Over.pullback (arcBaseMapE' arc E')).obj X.A_U).left := M1.hom.hom.hom.left
  let p₁ : ((Over.pullback s2).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)).left ⟶
      ((Over.pullback s2).obj ((Over.pullback s1).obj ((Over.pullback arc.genPoint).obj X.A_U))).left :=
    ((Over.pullback s2).map (eA.hom ≫ eqToHom (abVar_baseChange_toOver_eq arc E'))).left
  let p₂ : ((Over.pullback s2).obj ((Over.pullback s1).obj ((Over.pullback arc.genPoint).obj X.A_U))).left ⟶
      ((Over.pullback s2).obj ((Over.pullback (arcBaseMapE' arc E')).obj X.A_U)).left :=
    ((Over.pullback s2).mapGrp.map M1.hom).hom.hom.left
  let p₃ : ((Over.pullback s2).obj ((Over.pullback (arcBaseMapE' arc E')).obj X.A_U)).left ⟶
      ((Over.pullback (arcBaseMapF₁ arc E' F₁)).obj X.A_U).left := M2.hom.hom.hom.left
  have hM2 : p₃ ≫ Limits.pullback.fst X.A_U.hom (arcBaseMapF₁ arc E' F₁) =
      Limits.pullback.fst ((Over.pullback (arcBaseMapE' arc E')).obj X.A_U).hom s2 ≫
        Limits.pullback.fst X.A_U.hom (arcBaseMapE' arc E') :=
    mapGrp_pullbackComp_hom_left_fst _ G0
  have hp₂ : p₂ ≫ Limits.pullback.fst ((Over.pullback (arcBaseMapE' arc E')).obj X.A_U).hom s2 =
      Limits.pullback.fst ((Over.pullback s1).obj ((Over.pullback arc.genPoint).obj X.A_U)).hom s2 ≫ m1 :=
    Limits.pullback.lift_fst _ _ _
  have hM1 : m1 ≫ Limits.pullback.fst X.A_U.hom (arcBaseMapE' arc E') =
      Limits.pullback.fst ((Over.pullback arc.genPoint).obj X.A_U).hom s1 ≫
        Limits.pullback.fst X.A_U.hom arc.genPoint :=
    mapGrp_pullbackComp_hom_left_fst _ G0
  have hp₁ : p₁ ≫ Limits.pullback.fst ((Over.pullback s1).obj ((Over.pullback arc.genPoint).obj X.A_U)).hom s2 =
      Limits.pullback.fst ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).hom s2 ≫
        (eA.hom ≫ eqToHom (abVar_baseChange_toOver_eq arc E')).left :=
    Limits.pullback.lift_fst _ _ _
  calc (fiberGrpIso arc eA (F₁ := F₁)).hom.left ≫ Limits.pullback.fst X.A_U.hom (arcBaseMapF₁ arc E' F₁)
      = p₁ ≫ p₂ ≫ (p₃ ≫ Limits.pullback.fst X.A_U.hom (arcBaseMapF₁ arc E' F₁)) := by
          change (p₁ ≫ p₂ ≫ p₃) ≫ _ = _; simp only [Category.assoc]
    _ = p₁ ≫ (p₂ ≫ Limits.pullback.fst ((Over.pullback (arcBaseMapE' arc E')).obj X.A_U).hom s2) ≫
          Limits.pullback.fst X.A_U.hom (arcBaseMapE' arc E') := by rw [hM2, Category.assoc]
    _ = (p₁ ≫ Limits.pullback.fst ((Over.pullback s1).obj ((Over.pullback arc.genPoint).obj X.A_U)).hom s2) ≫
          (m1 ≫ Limits.pullback.fst X.A_U.hom (arcBaseMapE' arc E')) := by
          rw [hp₂]; simp only [Category.assoc]
    _ = Limits.pullback.fst ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).hom s2 ≫
          (eA.hom ≫ eqToHom (abVar_baseChange_toOver_eq arc E')).left ≫
          Limits.pullback.fst ((Over.pullback arc.genPoint).obj X.A_U).hom s1 ≫
          Limits.pullback.fst X.A_U.hom arc.genPoint := by rw [hp₁, hM1, Category.assoc]
    _ = famProj arc eA (F₁ := F₁) := by
          simp only [famProj, genericFibreToFamily, Over.comp_left, Category.assoc]; rfl

omit [Fintype (RMLevelIndex P e (r * r * n))] in
private lemma rmExpPt_theta_shift_unit (he : IsOddPolChoice P p0 e) (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) (s : RMLevelIndex P e (r * r * n)) (ε : ℤˣ) (z : RMComplexSpace F) :
    ∃ u : ℂ, IsUnit u ∧ ∀ k : RMLevelIndex P e (r * r * n),
      rmLevelThetaCoord P e n r τ k ((ε : ℤ) • z + rmLevelLift P e (r * r * n) τ s) =
        u * (rmLevelBicharacterVal P e n r s k *
          rmLevelThetaCoord P e n r τ ((ε : ℤ) • (s + k)) z) := by
  let B := rmAutomorphyForm e (r * r * n) τ; let ls := rmLevelLift P e (r * r * n) τ s
  let u : ℂ := Complex.exp (B ls ((ε : ℤ) • z) + B ls ls / 2) * rmRescaledMult P e n r τ ls
  refine ⟨u, IsUnit.mk0 u (mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (Complex.exp_ne_zero _))),
    fun k ↦ ?_⟩
  have hshift := congrFun (rmLevelThetaCoord_thetaShift P he hn hr τ s k) ((ε : ℤ) • z)
  rw [thetaShift_apply_apply, Pi.smul_apply, smul_eq_mul,
    ← rmLevelBicharacterVal_eq_riemannForm P he hn hr τ s k] at hshift
  have hparity : rmLevelThetaCoord P e n r τ (s + k) ((ε : ℤ) • z) =
      rmLevelThetaCoord P e n r τ ((ε : ℤ) • (s + k)) z := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp
    · simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, rmLevelThetaCoord_neg_arg P he hn hr τ]
  rw [hparity] at hshift
  have hexp : Complex.exp (B ls ((ε : ℤ) • z) + B ls ls / 2) *
      Complex.exp (-(B ls ((ε : ℤ) • z) + B ls ls / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc rmLevelThetaCoord P e n r τ k ((ε : ℤ) • z + ls)
      = Complex.exp (B ls ((ε : ℤ) • z) + B ls ls / 2) *
          (Complex.exp (-(B ls ((ε : ℤ) • z) + B ls ls / 2)) *
            rmLevelThetaCoord P e n r τ k ((ε : ℤ) • z + ls)) := by rw [← mul_assoc, hexp, one_mul]
    _ = u * (rmLevelBicharacterVal P e n r s k *
          rmLevelThetaCoord P e n r τ ((ε : ℤ) • (s + k)) z) := by rw [hshift]; dsimp only [u]; ring

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma rm_theta_shift_transition_eq
    {W : X.U_ab.toScheme.Opens}
    {fn : RMLevelIndex P e (r * r * n) → RMLevelIndex P e (r * r * n) → New.PointFn X.U_ab.toScheme}
    (hfn_reg : ∀ s m, (fn s m).IsRegularOn W)
    (hfn_val : ∀ s m (τ : HilbertHalfSpace F), New.LandsIn (X.ηU τ) W →
      fn s m (.of ℂ) (X.ηU τ) = rmLevelBicharacterVal P e n r s m)
    {B : CommRingCat} {y : Spec B ⟶ X.A_U.left} (hyW : New.LandsIn (y ≫ X.A_U.hom) W)
    (ε : ℤˣ) (s l m k : RMLevelIndex P e (r * r * n))
    (hl : New.LandsIn y (X.N_U.opens l))
    (hm : New.LandsIn (y ≫ (((ε : ℤ) • 𝟙 X.A_U) ≫ translation (X.dualLevelSections s)).left)
      (X.N_U.opens m)) :
    fn s k B (y ≫ X.A_U.hom) * X.N_U.transition l ((ε : ℤ) • (s + k)) B y =
      fn s m B (y ≫ X.A_U.hom) * X.N_U.transition l ((ε : ℤ) • (s + m)) B y *
        X.N_U.transition m k B
          (y ≫ (((ε : ℤ) • 𝟙 X.A_U) ≫ translation (X.dualLevelSections s)).left) := by
  let N := r * r * n
  have hM0 : r ^ i * N ≠ 0 :=
    mul_ne_zero (pow_ne_zero i hr.pos.ne') (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have h_reg (m' : RMLevelIndex P e N) :
      (New.PointFn.pull X.A_U.hom (fn s m') * X.N_U.transition l ((ε : ℤ) • (s + m'))).IsRegularOn
        (X.A_U.hom ⁻¹ᵁ W ⊓ X.N_U.opens l) :=
    ((hfn_reg s m').pull X.A_U.hom).mul (X.embeds.isLinearSystem.isRegularOn_transition l _)
  refine X.eU_sep.pointFn_ext ((h_reg k).mono inf_le_left)
    ((h_reg m).mul ((X.embeds.isLinearSystem.isRegularOn_transition m k).pull _)) ?_ B y
    (New.landsIn_inf.2 ⟨New.landsIn_inf.2 ⟨New.landsIn_preimage.2 hyW, hl⟩, New.landsIn_preimage.2 hm⟩)
  rintro ⟨τ, z⟩ hz; dsimp only at hz ⊢
  rw [New.landsIn_inf, New.landsIn_inf, New.landsIn_preimage, New.landsIn_preimage] at hz
  obtain ⟨⟨hzW, hz_l⟩, hz_tr⟩ := hz
  let ep (w : RMComplexSpace F) : (Over.map (X.ηU τ)).obj (𝟙_ (Over (Spec (.of ℂ)))) ⟶ X.A_U :=
    (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pointEquiv ((X.u τ).expMap w)
  have h_base : (ep z).left ≫ X.A_U.hom = X.ηU τ := Over.w _
  rw [h_base] at hzW
  have h_tr_pt : (ep z).left ≫ (((ε : ℤ) • 𝟙 X.A_U) ≫ translation (X.dualLevelSections s)).left =
      (ep ((ε : ℤ) • z + rmLevelLift P e N τ s)).left := by
    have h1 : ep z ≫ ((ε : ℤ) • 𝟙 X.A_U) ≫ translation (X.dualLevelSections s) =
        ep ((ε : ℤ) • z) + toUnit ((Over.map (X.ηU τ)).obj (𝟙_ _)) ≫ X.dualLevelSections s := by
      rw [← Category.assoc, AddGrpObj.comp_zsmul _ (𝟙 X.A_U) (ε : ℤ), Category.comp_id,
        comp_translation, ← map_zsmul, ← map_zsmul]
    have h2 : toUnit ((Over.map (X.ηU τ)).obj (𝟙_ _)) ≫ X.dualLevelSections s =
        ep (rmLevelLift P e N τ s) := by
      apply Over.OverMorphism.ext
      rw [RMConcreteFamily.dualLevelSections, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply,
        (exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0).choose_spec.1]
      have hsub : rmLevelLift P e (r ^ i * N) τ (rmLevelIndexMap P e N (r ^ i * N) s) -
          rmLevelLift P e N τ s ∈ (X.u τ).lattice :=
        (X.u_lattice τ).symm ▸ rmLevelLift_rmLevelIndexMap_sub_mem P e (dvd_mul_left _ _) hM0 τ s
      have hexp : (X.u τ).expMap (rmLevelLift P e (r ^ i * N) τ (rmLevelIndexMap P e N (r ^ i * N) s)) =
          (X.u τ).expMap (rmLevelLift P e N τ s) := by
        rw [← sub_eq_zero, ← map_sub]; exact ((X.u τ).eq_zero_iff _).1 hsub
      exact congrArg Over.Hom.left ((X.σ_at _ τ).trans (congrArg _ hexp))
    rw [← Over.comp_left, h1, h2, ← map_add, ← map_add]
  rw [h_tr_pt] at hz_tr
  obtain ⟨u, hu_unit, hu⟩ := rmExpPt_theta_shift_unit (P := P) (e := e) he hn hr τ s ε z
  have h_coords (w : RMComplexSpace F) :
      X.N_U.IsHomogeneousCoords (ep w).left (fun j ↦ rmLevelThetaCoord P e n r τ j w) := by
    have h := (X.u_theta τ).hasFieldCoords w
    rw [IsHomogeneousCoords.pull_iff, atGeneric_eq] at h
    rw [show (ep w).left = _ from congrArg Over.Hom.left ((isGroupBaseChange_counit (O := 𝓞 F)
      (A := X.A_U) (X.ηU τ)).pointEquiv_apply _)]; exact h
  have h_z := h_coords z; have h_trz := h_coords ((ε : ℤ) • z + rmLevelLift P e N τ s)
  have h_l_u := (h_z.landsIn_iff_isUnit l).1 hz_l; have h_m_u := (h_trz.landsIn_iff_isUnit m).1 hz_tr
  change fn s k (.of ℂ) ((ep z).left ≫ X.A_U.hom) *
      X.N_U.transition l ((ε : ℤ) • (s + k)) (.of ℂ) (ep z).left =
    fn s m (.of ℂ) ((ep z).left ≫ X.A_U.hom) *
      X.N_U.transition l ((ε : ℤ) • (s + m)) (.of ℂ) (ep z).left *
      X.N_U.transition m k (.of ℂ)
        ((ep z).left ≫ (((ε : ℤ) • 𝟙 X.A_U) ≫ translation (X.dualLevelSections s)).left)
  rw [h_base, h_tr_pt, hfn_val s k τ hzW, hfn_val s m τ hzW,
    h_z.transition_eq_mul_inverse h_l_u, h_z.transition_eq_mul_inverse h_l_u,
    h_trz.transition_eq_mul_inverse h_m_u, Ring.inverse_eq_inv', hu k, hu m]
  have hm_ne : rmLevelThetaCoord P e n r τ ((ε : ℤ) • (s + m)) z ≠ 0 := fun h0 ↦ by
    rw [hu m, h0, mul_zero, mul_zero] at h_m_u; exact h_m_u.ne_zero rfl
  have hbm_ne : rmLevelBicharacterVal P e n r s m ≠ 0 := fun h0 ↦ by
    rw [hu m, h0, zero_mul, mul_zero] at h_m_u; exact h_m_u.ne_zero rfl
  field_simp [h_l_u.ne_zero, hu_unit.ne_zero, hm_ne, hbm_ne]

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma rm_theta_lagrangian_transition_eq
    {B : CommRingCat} {y : Spec B ⟶ X.A_U.left}
    {s l : RMLevelIndex P e (r * r * n)} (hs : s ∈ rmLagrangian P he hn r)
    (hl : New.LandsIn y (X.N_U.opens l)) :
    X.N_U.transition l s B y = X.N_U.transition l 0 B y := by
  refine X.eU_sep.pointFn_ext (X.embeds.isLinearSystem.isRegularOn_transition l s)
    (X.embeds.isLinearSystem.isRegularOn_transition l 0) ?_ B y hl
  rintro ⟨τ, z⟩ hz
  have h_coords : X.N_U.IsHomogeneousCoords
      ((isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pointEquiv ((X.u τ).expMap z)).left
      (fun j ↦ rmLevelThetaCoord P e n r τ j z) := by
    have h := (X.u_theta τ).hasFieldCoords z
    rw [IsHomogeneousCoords.pull_iff, atGeneric_eq] at h
    rw [show _ = _ from congrArg Over.Hom.left ((isGroupBaseChange_counit (O := 𝓞 F)
      (A := X.A_U) (X.ηU τ)).pointEquiv_apply _)]; exact h
  have hl_u := (h_coords.landsIn_iff_isUnit l).1 hz
  simp only [h_coords.transition_eq_mul_inverse hl_u,
    rmLevelThetaCoord_eq_zero_of_mem_rmLagrangian P he hn hr τ hs]

variable (arc : RMGenericArc X w₀)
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

omit [IsMonHom eA.hom] [Algebra arc.E F₁] [IsScalarTower arc.E E' F₁] in
lemma witness_N_U_coords (z : Fin (Module.finrank ℚ F) → F₁ˣ) :
    X.N_U.IsHomogeneousCoords ((w.u_F₁ z).left ≫ famProj arc eA)
      (fun j ↦ EntireLaurent.eval (L := F₁) z (w.F_laurent j)) := by
  have h1 := w.hF_coords z
  rw [IsHomogeneousCoords.pull_iff, IsHomogeneousCoords.pull_iff, Category.assoc] at h1
  exact h1

omit [IsTotallyReal F] [CharZero F₁] in
lemma entire_eq_of_eval_eq (ϖ : F₁) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1)
    {f₁ f₂ : EntireLaurent F₁ (Module.finrank ℚ F)}
    (h : ∀ z : Fin (Module.finrank ℚ F) → F₁ˣ,
      EntireLaurent.eval (L := F₁) z f₁ = EntireLaurent.eval (L := F₁) z f₂) : f₁ = f₂ := by
  apply sub_eq_zero.mp; apply EntireLaurent.toPolyannulus_injective (PolyannulusRadii.unit _)
  rw [map_zero]
  refine polyannulus_eq_zero_of_eval_unit_seq_zero ϖ hϖ0 hϖ1 _ fun m ↦ ?_
  let z := fun i ↦ unitSeq ϖ hϖ0 hϖ1 (m i)
  have hzu : ∀ i, (PolyannulusRadii.unit _).ρ i ≤ ‖(z i : F₁)‖ ∧ ‖(z i : F₁)‖ ≤ (PolyannulusRadii.unit _).R i :=
    fun i ↦ ⟨(norm_unitSeq ϖ hϖ0 hϖ1 (m i)).ge, (norm_unitSeq ϖ hϖ0 hϖ1 (m i)).le⟩
  have hev (f : EntireLaurent F₁ (Module.finrank ℚ F)) :
      Polyannulus.eval (L := F₁) (PolyannulusRadii.unit _) z hzu (f.toPolyannulus _) =
        EntireLaurent.eval (L := F₁) z f := by
    rw [Polyannulus.eval_apply, EntireLaurent.eval_apply]; rfl
  rw [map_sub, map_sub]
  change Polyannulus.eval (PolyannulusRadii.unit _) z hzu _ -
      Polyannulus.eval (PolyannulusRadii.unit _) z hzu _ = 0
  rw [hev, hev, h z, sub_self]

omit [IsMonHom eA.hom] [Algebra arc.E F₁] [IsScalarTower arc.E E' F₁] in
/-- On `rmLagrangian P he hn r`, `w.F_laurent l = w.F_laurent 0`. -/
theorem witness_F_laurent_eq_zero_of_mem_lagrangian :
    ∀ l ∈ rmLagrangian P he hn r, w.F_laurent l = w.F_laurent 0 := fun s hs ↦ by
  refine entire_eq_of_eval_eq w.ϖ_F₁ w.hϖ0 w.hϖ1 fun z ↦ ?_
  have hc := witness_N_U_coords arc eA w z
  obtain ⟨l, hl⟩ := X.N_U.exists_landsIn ((w.u_F₁ z).left ≫ famProj arc eA)
  have hl_u := (hc.landsIn_iff_isUnit l).1 hl
  have htr := rm_theta_lagrangian_transition_eq (X := X) hs hl
  rw [hc.transition_eq_mul_inverse hl_u s, hc.transition_eq_mul_inverse hl_u 0,
    Ring.inverse_eq_inv'] at htr
  exact mul_right_cancel₀ (inv_ne_zero hl_u.ne_zero) htr

end ThetaShiftBase

end Lib.HilbertModularForms.Geometry.Engine
