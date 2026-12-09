module

public import Lib.HilbertModularForms.Geometry.Engine.RMLagrangianTheta
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaJointHolomorphic
public import Lib.Shimura.ThetaGroup
import Lib.HilbertModularForms.Geometry.Engine.RMFamilyMaps
import Mathlib.Tactic.Lemma

/-!
# Concrete Theta Structure and Polarization Symmetry on the RM Universal Family

Constructs the concrete `New.Variety.IsThetaStructure` on every local base change of the RM
universal abelian scheme `X.A_U` for `rmLagrangian P he hn r`, proves symmetry `[-1]^* N_U = N_U`
and the diagonal pairing identity `N_U.picClass.pairing y y = 2 • (atPoint y - atPoint 0)`, and
proves the level-coordinate point-equality criterion on `X.U_ab`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The level-`r² n` sections of `X.A_U` as an `AddMonoidHom` obtained by composing `X.σ` with
`rmLevelIndexMap`. -/
def RMConcreteFamily.dualLevelSections {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    RMLevelIndex P e (r * r * n) →+ (𝟙_ (Over X.U_ab.toScheme) ⟶ X.A_U) :=
  let hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  let hM0 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  let ι := (exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0).choose
  AddMonoidHom.comp
    (AddMonoidHom.mk' X.σ X.σ_add) ι

private abbrev rmExpPoint {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (τ : HilbertHalfSpace F) (z : RMComplexSpace F) :
    (Over.map (X.ηU τ)).obj (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) ⟶ X.A_U :=
  (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pointEquiv ((X.u τ).expMap z)

private lemma rmExpPoint_isHomogeneousCoords {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (τ : HilbertHalfSpace F)
    (z : RMComplexSpace F) :
    X.N_U.IsHomogeneousCoords (rmExpPoint X τ z).left (fun k ↦ rmLevelThetaCoord P e n r τ k z) := by
  have h := (X.u_theta τ).hasFieldCoords z
  rw [IsHomogeneousCoords.pull_iff, atGeneric_eq] at h
  rw [rmExpPoint, IsGroupBaseChange.pointEquiv_apply, Over.comp_left]; exact h

private lemma toUnit_comp_sigma_rmLevelIndexMap {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ}
    {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {i : ℕ} [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (τ : HilbertHalfSpace F)
    (l : RMLevelIndex P e (r * r * n)) :
    (toUnit (Over.mk (X.ηU τ)) ≫ X.σ (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)) l)).left =
      (rmExpPoint X τ (rmLevelLift P e (r * r * n) τ l)).left := by
  have hM0 : r ^ i * (r * r * n) ≠ 0 :=
    mul_ne_zero (pow_ne_zero i hr.pos.ne') (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have hsub : rmLevelLift P e (r ^ i * (r * r * n)) τ
        (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)) l) -
      rmLevelLift P e (r * r * n) τ l ∈ (X.u τ).lattice :=
    (X.u_lattice τ).symm ▸ rmLevelLift_rmLevelIndexMap_sub_mem P e (dvd_mul_left _ _) hM0 τ l
  have hexp : (X.u τ).expMap (rmLevelLift P e (r ^ i * (r * r * n)) τ
        (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)) l)) =
      (X.u τ).expMap (rmLevelLift P e (r * r * n) τ l) := by
    rw [← sub_eq_zero, ← map_sub]; exact ((X.u τ).eq_zero_iff _).1 hsub
  exact congrArg (fun f : Over.mk (X.ηU τ) ⟶ X.A_U ↦ f.left) ((X.σ_at _ τ).trans (congrArg _ hexp))

private lemma rmLevelThetaCoord_eval_shift_unit (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ}
    {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) (s : RMLevelIndex P e (r * r * n)) (ε : ℤˣ) (z : RMComplexSpace F) :
    ∃ u : ℂ, IsUnit u ∧ ∀ k : RMLevelIndex P e (r * r * n),
      rmLevelThetaCoord P e n r τ k ((ε : ℤ) • z + rmLevelLift P e (r * r * n) τ s) =
        u * (rmLevelBicharacterVal P e n r s k * rmLevelThetaCoord P e n r τ ((ε : ℤ) • (s + k)) z) := by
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

private lemma rmBicharacter_ratio_eq {S : Scheme} {H : Type} [AddCommGroup H]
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

theorem exists_rm_isRegularOn_bicharacter (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] (ιO : O →+* ℂ)
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {B : Type} [CommRing B] [IsLocalRing B] (t : Spec (CommRingCat.of B) ⟶ X.U_ab.toScheme) :
    ∃ (W : X.U_ab.toScheme.Opens)
      (fn : RMLevelIndex P e (r * r * n) → RMLevelIndex P e (r * r * n) →
        PointFn X.U_ab.toScheme),
      LandsIn t W ∧
      (∀ l m, PointFn.IsRegularOn (fn l m) W) ∧
      ∀ l m (τ : HilbertHalfSpace F), LandsIn (X.ηU τ) W →
        fn l m (CommRingCat.of ℂ) (X.ηU τ) = rmLevelBicharacterVal P e n r l m := by
  let N := r * r * n; let M := r ^ i * N
  have hM0 : M ≠ 0 :=
    mul_ne_zero (pow_ne_zero i hr.pos.ne') (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  let ι := rmLevelIndexMap P e N M
  obtain ⟨ι_hom, hι_coe, -⟩ := exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0
  have hι0 : ι 0 = 0 := by dsimp only [ι]; rw [← hι_coe, map_zero]
  let c (ω : RMLevelIndex P e M) : LineBundle X.U_ab.toScheme (RMLevelIndex P e N) :=
    (levelCoordBundle C ω).pull X.U_ab.ι
  have hc (ω) : (c ω).IsLinearSystem :=
    (isLinearSystem_rmLevelCoordBundle P he hn hr hr1 i ιO C ω).pull X.U_ab.ι
  choose o _ ho_neg ho_sub using fun s : RMLevelIndex P e N ↦
    rmIsNonvanishingIndex_of_mem_peakChartsOpen ι (levelCoordBundle C)
      (X.peak (t (IsLocalRing.closedPoint B)).2) s
  let W : X.U_ab.toScheme.Opens :=
    ⨅ (l : RMLevelIndex P e N) (m : RMLevelIndex P e N), ((c (ι l)).mul (c 0)).opens (-o m - l, m - o m)
  have hW : LandsIn t W := (landsIn_iInf _).2 fun l ↦ (landsIn_iInf _).2 fun m ↦
    landsIn_inf.2 ⟨landsIn_iff_mem.2 (ho_neg m l (-o m - l) (by abel)),
      landsIn_iff_mem.2 (by rw [← hι0]; exact ho_sub m 0 (m - o m) (by rw [zero_add]))⟩
  have h_cocycle (l m : RMLevelIndex P e N) :
      ∃ rfn : PointFn X.U_ab.toScheme, PointFn.IsRegularOn rfn W ∧
        ∀ τ : HilbertHalfSpace F, LandsIn (X.ηU τ) W →
          rfn (CommRingCat.of ℂ) (X.ηU τ) = rmLevelBicharacterVal P e n r l m := by
    let L := (c (ι l)).mul (c 0)
    have hW_le : W ≤ L.opens (-o m - l, m - o m) := (iInf_le _ l).trans (iInf_le _ m)
    refine ⟨L.transition (-o m - l, m - o m) (m - o m - l, -o m),
      (((hc (ι l)).mul (hc 0)).isRegularOn_transition _ _).mono hW_le, fun τ hτ ↦ ?_⟩
    obtain ⟨u, hu_unit, hu⟩ := rmLevelThetaCoord_eval_shift_unit P he hn hr τ l 1 0
    have h_σ : (c (ι l)).IsHomogeneousCoords (X.ηU τ)
        (fun k ↦ rmLevelThetaCoord P e n r τ k (rmLevelLift P e N τ l)) := by
      dsimp only [c]; rw [← X.σ_pull (ι l), IsHomogeneousCoords.pull_iff]
      have hcomp := toUnit_comp_sigma_rmLevelIndexMap X τ l
      rw [Over.comp_left] at hcomp; change X.ηU τ ≫ (X.σ (ι l)).left = _ at hcomp
      rw [hcomp]; exact rmExpPoint_isHomogeneousCoords X τ (rmLevelLift P e N τ l)
    have h_l_coords : (c (ι l)).IsHomogeneousCoords (X.ηU τ)
        (fun k ↦ rmLevelBicharacterVal P e n r l k * rmLevelThetaCoord P e n r τ (l + k) 0) := by
      have h_eq : (fun k ↦ rmLevelBicharacterVal P e n r l k * rmLevelThetaCoord P e n r τ (l + k) 0) =
          u⁻¹ • (fun k ↦ rmLevelThetaCoord P e n r τ k (rmLevelLift P e N τ l)) := by
        ext k; have huk := hu k; simp only [Units.val_one, one_zsmul, zero_add] at huk
        rw [Pi.smul_apply, smul_eq_mul, huk, inv_mul_cancel_left₀ hu_unit.ne_zero]
      rw [h_eq]; exact h_σ.smul hu_unit.inv
    have h_0_coords : (c 0).IsHomogeneousCoords (X.ηU τ) (fun k ↦ rmLevelThetaCoord P e n r τ k 0) := by
      dsimp only [c]; rw [IsHomogeneousCoords.pull_iff, X.ηU_eq τ]
      simpa [rmLevelLift_zero] using isHomogeneousCoords_rmLevelClosure_point P he hn hr hr1 i ιO C τ 0
    exact rmBicharacter_ratio_eq (θ := fun k ↦ rmLevelThetaCoord P e n r τ k 0)
      (rmLevelBicharacterVal_add P he hn hr l) (h_l_coords.mul h_0_coords) (hτ.mono hW_le)
  choose fn hfn_reg hfn_val using h_cocycle
  exact ⟨W, fn, hW, hfn_reg, hfn_val⟩

theorem exists_rm_isThetaStructure (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] (ιO : O →+* ℂ)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {B : Type} [CommRing B] [IsLocalRing B] (t : Spec (CommRingCat.of B) ⟶ X.U_ab.toScheme)
    {T : Over (Spec (CommRingCat.of B))} [AddObj T] [ModuleObj (𝓞 F) T]
    {q : (Over.map t).obj T ⟶ X.A_U} (hq : IsGroupBaseChange t (B := T) q) :
    ∃ c : RMLevelIndex P e (r * r * n) → AddChar (RMLevelIndex P e (r * r * n)) B,
      IsThetaStructure (rmLagrangian P he hn r)
        (AddMonoidHom.comp hq.pullSection.toAddMonoidHom X.dualLevelSections)
        (X.embeds.isLinearSystem.pull q.left) c := by
  let N := r * r * n
  have hM0 : r ^ i * N ≠ 0 :=
    mul_ne_zero (pow_ne_zero i hr.pos.ne') (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  obtain ⟨W, fn, hW, hfn_reg, hfn_val⟩ := exists_rm_isRegularOn_bicharacter P he hn hr hr1 i ιO X t
  have hη_sep : IsSeparatingFamily fun τ : HilbertHalfSpace F ↦ (toUnit (Over.mk (X.ηU τ))).left :=
    ⟨isReduced_of_isOpenImmersion X.U_ab.ι, X.τ₀_dense.mono (Set.range_subset_iff.2 fun _ ↦ ⟨X.τ₀, rfl⟩)⟩
  have h_ext {r₁ r₂ : PointFn X.U_ab.toScheme} (h₁ : r₁.IsRegularOn W) (h₂ : r₂.IsRegularOn W)
      (h : ∀ τ, LandsIn (X.ηU τ) W → r₁ (.of ℂ) (X.ηU τ) = r₂ (.of ℂ) (X.ηU τ)) :
      r₁ (.of B) t = r₂ (.of B) t := hη_sep.pointFn_ext h₁ h₂ h _ t hW
  let c (s : RMLevelIndex P e N) : AddChar (RMLevelIndex P e N) B :=
    .mk (fun m ↦ fn s m (.of B) t)
      (h_ext (r₂ := 1) (hfn_reg s 0) (by simp [PointFn.IsRegularOn]) fun τ hτ ↦ by
        simp [hfn_val s 0 τ hτ, rmLevelBicharacterVal_zero P he hn hr])
      (fun m m' ↦ h_ext (r₂ := fn s m * fn s m') (hfn_reg s (m + m'))
        (((hfn_reg s m).mul (hfn_reg s m')).mono (le_inf le_rfl le_rfl))
        fun τ hτ ↦ by simp [hfn_val _ _ τ hτ, rmLevelBicharacterVal_add P he hn hr])
  refine ⟨c, fun s m ↦ h_ext (hfn_reg s (-m)) (hfn_reg m s) fun τ hτ ↦ by
      simp [hfn_val _ _ τ hτ, rmLevelBicharacterVal_neg_eq_swap P he hn hr],
    fun ε s ↦ ?_, fun s hs ↦ ?_, ?_, fun s hs ↦ ?_⟩
  · refine exists_isSectionLift_coordSection _ _ fun l m _ y hl hm ↦
      ⟨⟨(ε : ℤ) • l - s, by simp only [H0_smul, map_obj_left, coordSection, add_sub_cancel,
        smul_smul, Int.units_coe_mul_self, one_smul, pull_transition, PointFn.pull,
        landsIn_preimage.1 hl, X.N_U.transition_self, mul_one, AddChar.val_isUnit, IsUnit.map]⟩,
      fun k ↦ ?_⟩
    have h_comm : ((ε : ℤ) • 𝟙 T).left ≫
          (translation (hq.pullSection (X.dualLevelSections s))).left ≫ q.left =
        q.left ≫ ((ε : ℤ) • 𝟙 X.A_U).left ≫ (translation (X.dualLevelSections s)).left := by
      simpa [← hq.translation_comp, Int.cast_smul_eq_zsmul] using
        hq.smul_id_comp (ε : ℤ) =≫ (translation (X.dualLevelSections s)).left
    have h_reg (m' : RMLevelIndex P e N) :
        (PointFn.pull X.A_U.hom (fn s m') * X.N_U.transition l ((ε : ℤ) • (s + m'))).IsRegularOn
          (X.A_U.hom ⁻¹ᵁ W ⊓ X.N_U.opens l) :=
      ((hfn_reg s m').pull X.A_U.hom).mul (X.embeds.isLinearSystem.isRegularOn_transition l _)
    have h_law : (PointFn.pull X.A_U.hom (fn s k) *
          X.N_U.transition l ((ε : ℤ) • (s + k))) _ (y ≫ q.left) =
        (PointFn.pull X.A_U.hom (fn s m) * X.N_U.transition l ((ε : ℤ) • (s + m)) *
          PointFn.pull (((ε : ℤ) • 𝟙 X.A_U) ≫ translation (X.dualLevelSections s)).left
            (X.N_U.transition m k)) _ (y ≫ q.left) := by
      refine X.eU_sep.pointFn_ext ((h_reg k).mono inf_le_left) ((h_reg m).mul
        ((X.embeds.isLinearSystem.isRegularOn_transition m k).pull _)) ?_ _ _
        (by simpa [← h_comm, LandsIn.comp, hW] using ⟨hl, hm⟩)
      rintro ⟨τ, z⟩ hz; dsimp only at hz ⊢
      rw [landsIn_inf, landsIn_inf, landsIn_preimage, landsIn_preimage] at hz
      obtain ⟨⟨hzW, hz_l⟩, hz_tr⟩ := hz
      have h_base : (rmExpPoint X τ z).left ≫ X.A_U.hom = X.ηU τ := Over.w _
      rw [h_base] at hzW
      have h_tr_pt : (rmExpPoint X τ z).left ≫
            (((ε : ℤ) • 𝟙 X.A_U) ≫ translation (X.dualLevelSections s)).left =
          (rmExpPoint X τ ((ε : ℤ) • z + rmLevelLift P e N τ s)).left := by
        have h1 : rmExpPoint X τ z ≫ ((ε : ℤ) • 𝟙 X.A_U) ≫ translation (X.dualLevelSections s) =
            rmExpPoint X τ ((ε : ℤ) • z) +
              toUnit ((Over.map (X.ηU τ)).obj (𝟙_ _)) ≫ X.dualLevelSections s := by
          rw [← Category.assoc, AddGrpObj.comp_zsmul _ (𝟙 X.A_U) (ε : ℤ), Category.comp_id,
            comp_translation, rmExpPoint, ← map_zsmul, ← map_zsmul]
        have h2 : toUnit ((Over.map (X.ηU τ)).obj (𝟙_ _)) ≫ X.dualLevelSections s =
            rmExpPoint X τ (rmLevelLift P e N τ s) := by
          apply OverMorphism.ext
          rw [RMConcreteFamily.dualLevelSections, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply,
            (exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0).choose_spec.1]
          exact toUnit_comp_sigma_rmLevelIndexMap X τ s
        rw [← Over.comp_left, h1, h2, rmExpPoint, ← map_add, ← map_add]
      rw [h_tr_pt] at hz_tr
      obtain ⟨u, hu_unit, hu⟩ := rmLevelThetaCoord_eval_shift_unit P he hn hr τ s ε z
      have h_z := rmExpPoint_isHomogeneousCoords X τ z
      have h_trz := rmExpPoint_isHomogeneousCoords X τ ((ε : ℤ) • z + rmLevelLift P e N τ s)
      have h_l_u := (h_z.landsIn_iff_isUnit l).1 hz_l
      have h_m_u := (h_trz.landsIn_iff_isUnit m).1 hz_tr
      simp only [Pi.mul_apply, PointFn.pull, h_base, h_tr_pt, hfn_val s _ τ hzW,
        h_z.transition_eq_mul_inverse h_l_u, h_trz.transition_eq_mul_inverse h_m_u,
        Ring.inverse_eq_inv]
      rw [hu k, hu m]
      have hm_ne : rmLevelThetaCoord P e n r τ ((ε : ℤ) • (s + m)) z ≠ 0 := fun h0 ↦ by
        rw [hu m, h0, mul_zero, mul_zero] at h_m_u; exact h_m_u.ne_zero rfl
      have hbm_ne : rmLevelBicharacterVal P e n r s m ≠ 0 := fun h0 ↦ by
        rw [hu m, h0, zero_mul, mul_zero] at h_m_u; exact h_m_u.ne_zero rfl
      field_simp [h_l_u.ne_zero, hu_unit.ne_zero, hm_ne, hbm_ne]
    have h_fn_val (m' : RMLevelIndex P e N) :
        (Spec.preimage (y ≫ T.hom)).hom (c s m') = fn s m' _ (y ≫ q.left ≫ X.A_U.hom) := by
      have h_base : (y ≫ q.left) ≫ X.A_U.hom = Spec.map (Spec.preimage (y ≫ T.hom)) ≫ t := by
        rw [Category.assoc, q.w, Spec.map_preimage]; rfl
      rw [← Category.assoc, h_base]; exact (hfn_reg s m' (Spec.preimage (y ≫ T.hom)) t hW).symm
    simpa [H0_smul, coordSection_val, h_fn_val, ← h_comm, Category.assoc] using h_law
  · refine H0_ext fun _ _ B' u hu ↦ X.eU_sep.pointFn_ext
      (X.embeds.isLinearSystem.isRegularOn_transition _ _)
      (X.embeds.isLinearSystem.isRegularOn_transition _ _) ?_ B' _ hu
    rintro ⟨τ, z⟩ hz_i; dsimp only at hz_i ⊢
    have h_coords := rmExpPoint_isHomogeneousCoords X τ z
    have h_i := (h_coords.landsIn_iff_isUnit _).1 hz_i
    simp only [h_coords.transition_eq_mul_inverse h_i,
      rmLevelThetaCoord_eq_zero_of_mem_rmLagrangian P he hn hr τ hs]
  · simpa using hT.map (Spec.preimage (t ≫ X.U_ab.ι ≫ C.scheme.hom)).hom
  · have hsum_reg : (∑ l : rmLagrangian P he hn r, (fn s l.1) ^ 2).IsRegularOn W := by
      intro A B' φ u hu; simp only [Finset.sum_apply, Pi.pow_apply, map_sum, map_pow]
      exact Finset.sum_congr rfl fun l _ ↦ congrArg (· ^ 2) (hfn_reg s l.1 φ u hu)
    have hsum : (∑ l : rmLagrangian P he hn r, (fn s l.1) ^ 2) (.of B) t = 0 :=
      h_ext (r₂ := 0) hsum_reg (by simp [PointFn.IsRegularOn]) fun τ hτ ↦ by
        simpa [hfn_val _ _ τ hτ] using sum_rmLevelBicharacterVal_sq_eq_zero P he hn hr hs
    change ∑ l : rmLagrangian P he hn r, fn s l.1 (.of B) t ^ 2 = 0
    simpa only [Finset.sum_apply, Pi.pow_apply, Pi.zero_apply] using hsum

theorem rm_picClass_neg_and_pairing_diag (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] (ιO : O →+* ℂ)
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {T : Over X.U_ab.toScheme} (y : T ⟶ X.A_U) :
    X.N_U.picClass.atPoint (-y) = X.N_U.picClass.atPoint y ∧
      X.N_U.picClass.pairing y y =
        2 • (X.N_U.picClass.atPoint y - X.N_U.picClass.atPoint 0) := by
  constructor
  · let M : LineBundle X.A_U.left (RMLevelIndex P e (r * r * n)) :=
      { opens := fun i ↦ X.N_U.opens (-i)
        transition := fun i j ↦ X.N_U.transition (-i) (-j)
        cover := ((Equiv.neg (RMLevelIndex P e (r * r * n))).iSup_comp
          (g := fun i ↦ X.N_U.opens i)).trans X.N_U.cover
        regular := fun i j ↦ X.N_U.regular (-i) (-j)
        transition_self := fun i A t ht ↦ X.N_U.transition_self (-i) A t ht
        transition_trans := fun i j k A t hi hj hk ↦ X.N_U.transition_trans (-i) (-j) (-k) A t hi hj hk }
    have hM_lin : M.IsLinearSystem :=
      { isRegularOn_transition := fun i j ↦ X.embeds.isLinearSystem.isRegularOn_transition (-i) (-j)
        transition_eq_zero := fun j _ ht ↦ X.embeds.isLinearSystem.transition_eq_zero (-j) ht
        isHomogeneousCoords_transition := fun ht ↦ .intro
          (fun j ↦ (X.embeds.isLinearSystem.isHomogeneousCoords_transition ht (-j)).1)
          (fun j k hj ↦ (X.embeds.isLinearSystem.isHomogeneousCoords_transition ht (-j)).2 (-k) hj) }
    have hM_pic : M.picClass = X.N_U.picClass :=
      picClass_eq_of_isHomogeneousCoords (s := fun j i ↦ X.N_U.transition (-i) j)
        (fun j ↦ ⟨fun i ↦ X.embeds.isLinearSystem.isRegularOn_transition (-i) j,
          fun i k A t hi hk ↦ (X.embeds.isLinearSystem.isSection j).2 (-i) (-k) A t hi hk⟩)
        fun i A t ht ↦ X.embeds.isLinearSystem.isHomogeneousCoords_transition ht
    have h_pull_eq : X.N_U.pull (-𝟙 X.A_U).left = M := by
      refine hM_lin.ext_of_transition_eq_mul (X.embeds.isLinearSystem.pull _)
        fun i j k A t hi hj ↦ ?_
      refine X.eU_sep.pointFn_ext
        (((X.embeds.isLinearSystem.isRegularOn_transition j k).pull (-𝟙 X.A_U).left).mono inf_le_right)
        ((((X.embeds.isLinearSystem.isRegularOn_transition j i).pull (-𝟙 X.A_U).left).mul
          (X.embeds.isLinearSystem.isRegularOn_transition (-i) (-k))).mono (by rw [inf_comm]))
        ?_ A t (landsIn_inf.2 ⟨hi, hj⟩)
      rintro ⟨τ, z⟩ hz; dsimp only at hz ⊢; rw [landsIn_inf, landsIn_preimage] at hz
      have h_neg_pt : (rmExpPoint X τ z).left ≫ (-𝟙 X.A_U).left = (rmExpPoint X τ (-z)).left :=
        congrArg Over.Hom.left (show rmExpPoint X τ z ≫ (-𝟙 X.A_U) =
            (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pointEquiv
              ((X.u τ).expMap (-z)) by rw [AddGrpObj.comp_neg, Category.comp_id, map_neg, map_neg])
      rw [h_neg_pt] at hz
      have h_z := rmExpPoint_isHomogeneousCoords X τ z
      have h_nz := rmExpPoint_isHomogeneousCoords X τ (-z)
      have h_i_u := (h_z.landsIn_iff_isUnit (-i)).1 hz.1
      have h_j_u := (h_nz.landsIn_iff_isUnit j).1 hz.2
      simp only [Pi.mul_apply, PointFn.pull, h_neg_pt, h_z.transition_eq_mul_inverse h_i_u,
        h_nz.transition_eq_mul_inverse h_j_u, rmLevelThetaCoord_neg_arg P he hn hr τ,
        Ring.inverse_eq_inv]
      have h_nj_u : rmLevelThetaCoord P e n r τ (-j) z ≠ 0 := by
        simpa [rmLevelThetaCoord_neg_arg P he hn hr τ] using h_j_u.ne_zero
      field_simp [h_i_u.ne_zero, h_nj_u]
    have h_pic_neg : X.N_U.picClass.pull (-𝟙 X.A_U).left = X.N_U.picClass := by
      rw [Pic.pull_picClass, h_pull_eq, hM_pic]
    have hy_neg : -y = y ≫ (-𝟙 X.A_U) := by rw [AddGrpObj.comp_neg, Category.comp_id]
    rw [hy_neg, Pic.atPoint, Pic.atPoint, Over.comp_left, Pic.pull_comp, h_pic_neg]
  · have h_par := X.parallelogram y y; rw [sub_self] at h_par
    simp only [Pic.pairing]; linear_combination (norm := abel) h_par

theorem rm_eq_of_level_coords_eq (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] (ιO : O →+* ℂ)
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {B : CommRingCat} (t t' : Spec B ⟶ X.U_ab.toScheme)
    (h_base : t ≫ X.U_ab.ι ≫ C.scheme.hom = t' ≫ X.U_ab.ι ≫ C.scheme.hom)
    (h_coords : ∀ ω : RMLevelIndex P e (r ^ i * (r * r * n)),
      X.N_U.pull (t ≫ (X.σ ω).left) = X.N_U.pull (t' ≫ (X.σ ω).left)) :
    t = t' := by
  let _ : Fintype (RMLevelIndex P e (r ^ i * (r * r * n))) := Fintype.ofFinite _
  have hπ := isProjEmbedding_pi_rmLevelCoordBundle P he hn hr hr1 i ιO C
  have h_pull : (LineBundle.pi (levelCoordBundle C)).pull (t ≫ X.U_ab.ι) =
      (LineBundle.pi (levelCoordBundle C)).pull (t' ≫ X.U_ab.ι) := by
    simp only [pull_pi]; congr 1; funext ω
    rw [LineBundle.pull_comp, LineBundle.pull_comp, ← X.σ_pull ω,
      ← LineBundle.pull_comp, ← LineBundle.pull_comp, h_coords ω]
  exact (cancel_mono X.U_ab.ι).1 (hπ.ext h_pull (by simpa [Category.assoc] using h_base))

end Lib.HilbertModularForms.Geometry.Engine
