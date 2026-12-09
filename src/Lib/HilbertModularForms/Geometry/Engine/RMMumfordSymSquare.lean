module

public import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleSheaf
public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
public import Lib.HilbertModularForms.Geometry.Engine.RMTorsionTwoFlat
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Basic
import Lib.Adelic.Hecke.ClassSums
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleMonoidal
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundlePullback
import Lib.HilbertModularForms.Geometry.Engine.RMThetaStructure
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange

/-!
# Canonical Mumford Square `N^{⊗2} ≅ Δ^* 𝒫` and 2-Torsion Translation Invariance

Bridges `X.N_U` via `RMMinimalCompactFoundation` (`lineBundleToInvertibleSheaf`,
`newPicToLineBundleClass`, `lineBundleToClass_pull`) to `TauCeti.GroupScheme.mumfordLineBundle`,
proving:
1. `(lineBundleToClass X.N_U).ParallelogramLaw` and `[-1]^* N_U = N_U` in `LineBundleClass`;
2. `rm_mumford_diag_eq_sq`: `Δ^* (mumfordClass N_U)` equals `(lineBundleToClass X.N_U)^2` normalized
   along the zero section (with canonical rigidification from `mumfordLineBundleFstRigidification`);
3. `rm_mumford_translate_twoTorsion`: for every `y ∈ A_U[2]`, `t_y^* N_U` is symmetric and its
   normalized square class `N^{⊗2}` equals that of `N_U` on the pulled-back family `A_T`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry TauCeti.GroupScheme
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
open scoped nonZeroDivisors NumberField MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

/-- The theta line bundle `X.N_U` as a `TauCeti.AlgebraicGeometry.InvertibleSheaf`. -/
def rmThetaInvertibleSheaf (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    InvertibleSheaf X.A_U.left :=
  lineBundleToInvertibleSheaf X.N_U

/-- Normalized Mumford line bundle `𝒫_N` on `A_U ×_{U_ab} A_U` attached to `X.N_U`. -/
def rmMumfordBundle (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    InvertibleSheaf ((rmAbelianScheme X).toOver ⊗ (rmAbelianScheme X).toOver).left :=
  mumfordLineBundle (rmAbelianScheme X).toOver (rmThetaInvertibleSheaf X)

/-- Diagonal pullback `Δ^* 𝒫_N` on `A_U`, canonically isomorphic to `N_U^{⊗2}` normalized at `0`. -/
def rmDiagMumfordBundle (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    InvertibleSheaf X.A_U.left :=
  (InvertibleSheaf.pullback (lift (𝟙 (rmAbelianScheme X).toOver)
    (𝟙 (rmAbelianScheme X).toOver)).left).obj (rmMumfordBundle X)

private lemma newPicToLineBundleClass_pull {X Y : Scheme.{0}} {κ : Type}
    (L : LineBundle X κ) (p : Y ⟶ X) :
    newPicToLineBundleClass Y (Multiplicative.ofAdd (L.picClass.pull p)) =
      LineBundleClass.pullback p (lineBundleToClass L) := by
  change newPicToLineBundleClass Y (Multiplicative.ofAdd (L.pull p).picClass) = _
  rw [newPicToLineBundleClass_picClass, lineBundleToClass_pull]

theorem rm_lineBundleClass_parallelogram (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    letI : GrpObj X.A_U := (rmAbelianScheme X).grpObj
    (lineBundleToClass X.N_U).ParallelogramLaw := by
  change @LineBundleClass.ParallelogramLaw _ (rmAbelianScheme X).toOver (rmAbelianScheme X).grpObj
    (lineBundleToClass X.N_U)
  rw [LineBundleClass.parallelogramLaw_iff]
  intro T x y
  let x' : T ⟶ X.A_U := x
  let y' : T ⟶ X.A_U := y
  have hpar := X.parallelogram (T := T) x' y'
  have h := congrArg (fun c : New.Pic T.left ↦
    newPicToLineBundleClass T.left (Multiplicative.ofAdd c)) hpar
  simp only [ofAdd_add, map_mul, newPicToLineBundleClass_nsmul, Pic.atPoint,
    newPicToLineBundleClass_pull] at h
  have hmul : (x * y : T ⟶ (rmAbelianScheme X).toOver).left = (x' + y').left := rfl
  have hdiv : (x / y : T ⟶ (rmAbelianScheme X).toOver).left = (x' - y').left := by
    rw [div_eq_mul_inv, sub_eq_add_neg]; rfl
  have hone : (1 : T ⟶ (rmAbelianScheme X).toOver).left = (0 : T ⟶ X.A_U).left := rfl
  rw [hmul, hdiv, hone]
  exact h

theorem rm_lineBundleClass_neg (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    LineBundleClass.pullback (AddGrpObj.neg (X := X.A_U)).left (lineBundleToClass X.N_U) =
      lineBundleToClass X.N_U := by
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  let := Fintype.ofFinite (RMLevelIndex P e (r * r * n))
  have hneg := (rm_picClass_neg_and_pairing_diag P he hn hr hr1 i ιO X (𝟙 X.A_U)).1
  have h := congrArg (fun c : New.Pic X.A_U.left ↦
    newPicToLineBundleClass X.A_U.left (Multiplicative.ofAdd c)) hneg
  simp only [Pic.atPoint, newPicToLineBundleClass_pull, Over.id_left,
    LineBundleClass.pullback_id] at h
  have h_id_neg : (-(𝟙 X.A_U) : X.A_U ⟶ X.A_U) = AddGrpObj.neg (X := X.A_U) := by
    change 𝟙 X.A_U ≫ AddGrpObj.neg = AddGrpObj.neg
    exact Category.id_comp _
  rwa [h_id_neg] at h

/-- **Canonical square identity (`sq_canonical`)**: the diagonal pullback `Δ^* 𝒫_N` has the same
Picard class as `N_U^{⊗2} ⊗ π^* e^* (N_U^{-⊗2})`. -/
theorem rm_mumford_diag_eq_sq (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    let L : LineBundleClass (rmAbelianScheme X).toOver.left := lineBundleToClass X.N_U
    LineBundleClass.mk (rmDiagMumfordBundle X) =
      L ^ 2 * (LineBundleClass.pullback (toUnit (rmAbelianScheme X).toOver ≫
        η[(rmAbelianScheme X).toOver]).left L)⁻¹ ^ 2 := by
  dsimp only
  let G := (rmAbelianScheme X).toOver
  let L₀ : InvertibleSheaf G.left := rmThetaInvertibleSheaf X
  let L : LineBundleClass G.left := LineBundleClass.mk L₀
  have hdiag : LineBundleClass.mk (rmDiagMumfordBundle X) =
      LineBundleClass.pairing L (𝟙 G) (𝟙 G) := by
    have h1 : LineBundleClass.mk (rmDiagMumfordBundle X) =
        LineBundleClass.pullback (lift (𝟙 G) (𝟙 G)).left
          (LineBundleClass.mk (mumfordLineBundle G L₀)) :=
      (LineBundleClass.pullback_mk (lift (𝟙 G) (𝟙 G)).left (mumfordLineBundle G L₀)).symm
    rw [h1, mk_mumfordLineBundle, mumfordClass_eq_pairing, LineBundleClass.pullback_pairing,
      lift_fst, lift_snd]
  change LineBundleClass.mk (rmDiagMumfordBundle X) =
    L ^ 2 * (LineBundleClass.pullback (toUnit G ≫ η[G]).left L)⁻¹ ^ 2
  rw [hdiag]
  have hpar := (LineBundleClass.parallelogramLaw_iff (G := G) L).mp
    (rm_lineBundleClass_parallelogram X) G (𝟙 G) (𝟙 G)
  have hdiv : (𝟙 G / 𝟙 G : G ⟶ G) = 1 := div_self' (𝟙 G)
  have hone : (1 : G ⟶ G) = toUnit G ≫ η[G] := rfl
  rw [LineBundleClass.pairing_def, Over.id_left, LineBundleClass.pullback_id]
  rw [hdiv, Over.id_left, LineBundleClass.pullback_id] at hpar
  rw [← hone]
  have hsq : LineBundleClass.pullback ((𝟙 G : G ⟶ G) * 𝟙 G).left L *
      LineBundleClass.pullback (1 : G ⟶ G).left L ^ 3 = L ^ 4 := by
    calc LineBundleClass.pullback ((𝟙 G : G ⟶ G) * 𝟙 G).left L *
          LineBundleClass.pullback (1 : G ⟶ G).left L ^ 3
        = LineBundleClass.pullback ((𝟙 G : G ⟶ G) * 𝟙 G).left L *
          LineBundleClass.pullback (1 : G ⟶ G).left L *
          LineBundleClass.pullback (1 : G ⟶ G).left L ^ 2 := by group
      _ = (L * L) ^ 2 := hpar
      _ = L ^ 4 := by rw [← sq L, ← pow_mul]
  have hmul : LineBundleClass.pullback ((𝟙 G : G ⟶ G) * 𝟙 G).left L =
      L ^ 4 * (LineBundleClass.pullback (1 : G ⟶ G).left L)⁻¹ ^ 3 := by
    rw [← hsq]; group
  rw [hmul]
  calc L ^ 4 * (LineBundleClass.pullback (1 : G ⟶ G).left L)⁻¹ ^ 3 * L⁻¹ * L⁻¹ *
        LineBundleClass.pullback (1 : G ⟶ G).left L
      = (L ^ 4 * L⁻¹ * L⁻¹) * ((LineBundleClass.pullback (1 : G ⟶ G).left L)⁻¹ ^ 3 *
        LineBundleClass.pullback (1 : G ⟶ G).left L) := by ac_rfl
    _ = L ^ 2 * (LineBundleClass.pullback (1 : G ⟶ G).left L)⁻¹ ^ 2 := by
        congr 1 <;> group

/-- Translation by a `T`-point `y : T ⟶ A_U[2]` preserves symmetry and the normalized square class
`N^{⊗2}` on the pulled-back family `A_T`. -/
theorem rm_mumford_translate_twoTorsion (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {T : Scheme.{0}} (t : T ⟶ X.U_ab.toScheme)
    (y : Over.mk t ⟶ (rmTwoTorsion X).toOver) :
    let A_T := AbelianScheme.baseChange (rmAbelianScheme X) t
    let N_T : LineBundleClass A_T.toOver.left := lineBundleToClass (X.fiberBundle t)
    let y_A : 𝟙_ (Over T) ⟶ A_T.toOver :=
      Over.homMk (pullback.lift (y.left ≫ (rmTwoTorsionι X).left) (𝟙 T) (by
        change (y.left ≫ (rmTwoTorsionι X).left) ≫ X.A_U.hom = 𝟙 T ≫ t
        rw [Category.assoc, Over.w, Over.w, Category.id_comp]; rfl))
        (by exact pullback.lift_snd _ _ _)
    let trans_y : A_T.toOver ⟶ A_T.toOver :=
      lift (𝟙 A_T.toOver) (toUnit A_T.toOver ≫ y_A) ≫ μ[A_T.toOver]
    let N'_T : LineBundleClass A_T.toOver.left := LineBundleClass.pullback trans_y.left N_T
    LineBundleClass.pullback (GrpObj.inv (X := A_T.toOver)).left N'_T = N'_T ∧
      N'_T ^ 2 * (LineBundleClass.pullback (toUnit A_T.toOver ≫ η[A_T.toOver]).left N'_T)⁻¹ ^ 2 =
        N_T ^ 2 * (LineBundleClass.pullback (toUnit A_T.toOver ≫ η[A_T.toOver]).left N_T)⁻¹ ^ 2 := by
  dsimp only
  let A_T := AbelianScheme.baseChange (rmAbelianScheme X) t
  let G := (rmAbelianScheme X).toOver
  let N_T : LineBundleClass A_T.toOver.left := lineBundleToClass (X.fiberBundle t)
  let y_A : 𝟙_ (Over T) ⟶ A_T.toOver :=
    Over.homMk (pullback.lift (y.left ≫ (rmTwoTorsionι X).left) (𝟙 T) (by
      change (y.left ≫ (rmTwoTorsionι X).left) ≫ X.A_U.hom = 𝟙 T ≫ t
      rw [Category.assoc, Over.w, Over.w, Category.id_comp]; rfl))
      (by exact pullback.lift_snd _ _ _)
  let trans_y : A_T.toOver ⟶ A_T.toOver :=
    lift (𝟙 A_T.toOver) (toUnit A_T.toOver ≫ y_A) ≫ μ[A_T.toOver]
  let N'_T : LineBundleClass A_T.toOver.left := LineBundleClass.pullback trans_y.left N_T
  let εG : (Over.map t).obj A_T.toOver ⟶ G := (Over.mapPullbackAdj t).counit.app G
  let p : A_T.toOver.left ⟶ X.A_U.left := εG.left
  have hNT_eq : N_T = LineBundleClass.pullback p (lineBundleToClass X.N_U) :=
    lineBundleToClass_pull X.N_U p
  let push (Z : Over T) : (Z ⟶ A_T.toOver) ≃* ((Over.map t).obj Z ⟶ G) :=
    baseChangePointMulEquiv t (Grp.mk G) Z
  have hpush_left {Z : Over T} (f : Z ⟶ A_T.toOver) : (push Z f).left = f.left ≫ p :=
    baseChangePointMulEquiv_apply_left t (Grp.mk G) Z f
  have hNT_par : N_T.ParallelogramLaw := by
    rw [LineBundleClass.parallelogramLaw_iff]
    intro Z a b
    have h := (LineBundleClass.parallelogramLaw_iff (G := G) (lineBundleToClass X.N_U)).mp
      (rm_lineBundleClass_parallelogram X) ((Over.map t).obj Z) (push Z a) (push Z b)
    rw [hNT_eq]
    simp only [LineBundleClass.pullback_comp, ← hpush_left, map_mul, map_div, map_one]
    exact h
  have hNT_inv : LineBundleClass.pullback (GrpObj.inv (X := A_T.toOver)).left N_T = N_T := by
    have hinv_p : (GrpObj.inv (X := A_T.toOver)).left ≫ p =
        p ≫ (AddGrpObj.neg (X := X.A_U)).left := by
      have h := congrArg Over.Hom.left (map_inv (push A_T.toOver) (𝟙 A_T.toOver))
      rw [hpush_left, Hom.inv_def, Hom.inv_def, Category.id_comp, Over.comp_left, hpush_left,
        Over.id_left, Category.id_comp] at h
      exact h
    rw [hNT_eq, LineBundleClass.pullback_comp, hinv_p, ← LineBundleClass.pullback_comp,
      rm_lineBundleClass_neg X]
  have hyA_sq : y_A * y_A = 1 := by
    apply (push (𝟙_ (Over T))).injective
    rw [map_mul, map_one]
    have h_eq : push (𝟙_ (Over T)) y_A = y ≫ rmTwoTorsionι X := by
      apply Over.OverMorphism.ext
      rw [hpush_left]
      change pullback.lift _ _ _ ≫ pullback.fst _ _ = y.left ≫ (rmTwoTorsionι X).left
      exact pullback.lift_fst _ _ _
    rw [h_eq]
    change (y ≫ rmTwoTorsionι X) + (y ≫ rmTwoTorsionι X) = 0
    rw [← two_nsmul, ← comp_nsmul, rmTwoTorsionι_two_smul X, AddMonObj.comp_zero]
  have hyA_inv : y_A⁻¹ = y_A := inv_eq_of_mul_eq_one_right hyA_sq
  let y_c : A_T.toOver ⟶ A_T.toOver := toUnit A_T.toOver ≫ y_A
  have hyc_inv : y_c⁻¹ = y_c := by
    change (toUnit A_T.toOver ≫ y_A)⁻¹ = toUnit A_T.toOver ≫ y_A
    rw [← GrpObj.comp_inv, hyA_inv]
  have htrans_eq : trans_y = 𝟙 A_T.toOver * y_c := rfl
  have hsym : LineBundleClass.pullback (GrpObj.inv (X := A_T.toOver)).left N'_T = N'_T := by
    have hcomm : (GrpObj.inv (X := A_T.toOver)) ≫ trans_y = trans_y ≫ GrpObj.inv (X := A_T.toOver) := by
      have h1 : (GrpObj.inv (X := A_T.toOver)) ≫ trans_y = (𝟙 A_T.toOver)⁻¹ * y_c := by
        rw [htrans_eq, MonObj.comp_mul, Category.comp_id]
        congr 1
        simp [y_c]
      have h2 : trans_y ≫ GrpObj.inv (X := A_T.toOver) = (𝟙 A_T.toOver * y_c)⁻¹ := by
        rw [htrans_eq]; rfl
      rw [h1, h2, mul_inv_rev, hyc_inv, mul_comm]
    dsimp only [N'_T]
    rw [LineBundleClass.pullback_comp, ← Over.comp_left, hcomm, Over.comp_left,
      ← LineBundleClass.pullback_comp, hNT_inv]
  have hsq : N'_T ^ 2 * (LineBundleClass.pullback (toUnit A_T.toOver ≫ η[A_T.toOver]).left N'_T)⁻¹ ^ 2 =
      N_T ^ 2 * (LineBundleClass.pullback (toUnit A_T.toOver ≫ η[A_T.toOver]).left N_T)⁻¹ ^ 2 := by
    have hpar := (LineBundleClass.parallelogramLaw_iff N_T).mp hNT_par A_T.toOver (𝟙 A_T.toOver) y_c
    have hdiv : (𝟙 A_T.toOver / y_c : A_T.toOver ⟶ A_T.toOver) = trans_y := by
      rw [div_eq_mul_inv, hyc_inv]; rfl
    have h0_trans : (toUnit A_T.toOver ≫ η[A_T.toOver]) ≫ trans_y = y_c := by
      rw [htrans_eq, MonObj.comp_mul]
      have h1 : (toUnit A_T.toOver ≫ η[A_T.toOver]) ≫ 𝟙 A_T.toOver = (1 : A_T.toOver ⟶ A_T.toOver) :=
        Category.comp_id _
      have h2 : (toUnit A_T.toOver ≫ η[A_T.toOver]) ≫ y_c = y_c := by
        simp [y_c]
      rw [h1, h2, one_mul]
    have hyc_pull : LineBundleClass.pullback y_c.left N_T =
        LineBundleClass.pullback (toUnit A_T.toOver ≫ η[A_T.toOver]).left N'_T := by
      dsimp only [N'_T]
      rw [LineBundleClass.pullback_comp, ← Over.comp_left, h0_trans]
    rw [← htrans_eq, hdiv, Over.id_left, LineBundleClass.pullback_id, hyc_pull] at hpar
    let c₀ := LineBundleClass.pullback (toUnit A_T.toOver ≫ η[A_T.toOver]).left N_T
    let c₁ := LineBundleClass.pullback (toUnit A_T.toOver ≫ η[A_T.toOver]).left N'_T
    have hpar' : N'_T ^ 2 * c₀ ^ 2 = N_T ^ 2 * c₁ ^ 2 := by
      change N'_T * N'_T * c₀ ^ 2 = (N_T * c₁) ^ 2 at hpar
      rwa [← sq, mul_pow] at hpar
    change N'_T ^ 2 * c₁⁻¹ ^ 2 = N_T ^ 2 * c₀⁻¹ ^ 2
    calc N'_T ^ 2 * c₁⁻¹ ^ 2
        = N'_T ^ 2 * c₁⁻¹ ^ 2 * (c₀ ^ 2 * c₀⁻¹ ^ 2) := by
          rw [← mul_pow c₀, mul_inv_cancel, one_pow, mul_one]
      _ = (N'_T ^ 2 * c₀ ^ 2) * c₁⁻¹ ^ 2 * c₀⁻¹ ^ 2 := by ac_rfl
      _ = (N_T ^ 2 * c₁ ^ 2) * c₁⁻¹ ^ 2 * c₀⁻¹ ^ 2 := by rw [hpar']
      _ = (N_T ^ 2 * c₀⁻¹ ^ 2) * (c₁ ^ 2 * c₁⁻¹ ^ 2) := by ac_rfl
      _ = N_T ^ 2 * c₀⁻¹ ^ 2 := by rw [← mul_pow c₁, mul_inv_cancel, one_pow, mul_one]
  exact ⟨hsym, hsq⟩

end Lib.HilbertModularForms.Geometry.Engine
