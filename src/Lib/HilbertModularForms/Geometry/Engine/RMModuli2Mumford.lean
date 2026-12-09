module

public import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleMonoidal
public import Lib.HilbertModularForms.Geometry.Engine.RMShiftedTwoTorsionAction
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Basic
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundlePullback
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics
import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Dense
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
open scoped nonZeroDivisors NumberField MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma rmShifted_theta_shift_ratio (he : IsOddPolChoice P p0 e) (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) (δ₀ δ : RMTwoTorsionIndex P) (z : RMComplexSpace F) :
    ∃ c : ℂˣ, (fun s : RMLevelIndex P e (r * r * n) ↦
        rmShiftedThetaCoord P e n r τ δ₀ s (z + rmTwoTorsionLift P τ δ)) =
      (c : ℂ) • fun s ↦ rmShiftedThetaCoord P e n r τ (δ₀ + δ) s z := by
  let N := r * r * n; let B := rmAutomorphyForm e N τ
  let y₀ := rmTwoTorsionLift P τ δ₀; let y := rmTwoTorsionLift P τ δ
  let y' := rmTwoTorsionLift P τ (δ₀ + δ); let l := y₀ + y - y'
  have hl : l ∈ rmLattice P τ := rmTwoTorsionLift_add_sub_mem P τ δ₀ δ
  let c₀ : ℂ := Complex.exp (-B y₀ (z + y) + B y' z) * rmMultiplier e N τ l *
    Complex.exp (B l (z + y') + B l l / 2)
  have hc₀ : c₀ ≠ 0 := mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (by simp [rmMultiplier]))
    (Complex.exp_ne_zero _)
  refine ⟨Units.mk0 c₀ hc₀, funext fun s ↦ ?_⟩
  have hθ := New.apply_add_of_mem_thetaSpace (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ s)
    hl (z + y')
  have hsum : z + y + y₀ = z + y' + l := by dsimp [l]; abel
  simp only [Pi.smul_apply, smul_eq_mul, rmShiftedThetaCoord]
  change Complex.exp (-B y₀ (z + y)) * rmLevelThetaCoord P e n r τ s (z + y + y₀) =
    c₀ * (Complex.exp (-B y' z) * rmLevelThetaCoord P e n r τ s (z + y'))
  rw [hsum, hθ]
  have hexp : Complex.exp (-B y₀ (z + y) + B y' z) * Complex.exp (-B y' z) =
      Complex.exp (-B y₀ (z + y)) := by rw [← Complex.exp_add]; congr 1; ring
  calc Complex.exp (-B y₀ (z + y)) * (rmMultiplier e N τ l *
        Complex.exp (B l (z + y') + B l l / 2) * rmLevelThetaCoord P e n r τ s (z + y'))
      = (Complex.exp (-B y₀ (z + y) + B y' z) * Complex.exp (-B y' z)) * (rmMultiplier e N τ l *
          Complex.exp (B l (z + y') + B l l / 2) * rmLevelThetaCoord P e n r τ s (z + y')) := by rw [hexp]
    _ = _ := by dsimp only [c₀]; ring

lemma newPicToLineBundleClass_pull' {X Y : Scheme.{0}} {κ : Type}
    (L : LineBundle X κ) (p : Y ⟶ X) :
    newPicToLineBundleClass Y (Multiplicative.ofAdd (L.picClass.pull p)) =
      LineBundleClass.pullback p (lineBundleToClass L) := by
  change newPicToLineBundleClass Y (Multiplicative.ofAdd (L.pull p).picClass) = _
  rw [newPicToLineBundleClass_picClass, lineBundleToClass_pull]

omit [Fintype (RMLevelIndex P e (r * r * n))] [IsNoetherianRing O] in
lemma rmShifted_lineBundleClass_parallelogram
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    letI : GrpObj Xsh.A_U := (rmShiftedAbelianScheme Xsh).grpObj
    (lineBundleToClass Xsh.N_U).ParallelogramLaw := by
  change @LineBundleClass.ParallelogramLaw _ (rmShiftedAbelianScheme Xsh).toOver
    (rmShiftedAbelianScheme Xsh).grpObj (lineBundleToClass Xsh.N_U)
  rw [LineBundleClass.parallelogramLaw_iff]
  intro T x y
  have h := congrArg (fun c : New.Pic T.left ↦
    newPicToLineBundleClass T.left (Multiplicative.ofAdd c)) (Xsh.parallelogram (T := T) x y)
  simp only [ofAdd_add, map_mul, newPicToLineBundleClass_nsmul, Pic.atPoint,
    newPicToLineBundleClass_pull'] at h
  exact h

omit [Fintype (RMLevelIndex P e (r * r * n))] [IsNoetherianRing O] in
lemma rmShifted_mumford_diag_eq_sq
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    let G := (rmShiftedAbelianScheme Xsh).toOver
    let M_X : InvertibleSheaf G.left :=
      (InvertibleSheaf.pullback (lift (𝟙 G) (𝟙 G)).left).obj
        (TauCeti.GroupScheme.mumfordLineBundle G (lineBundleToInvertibleSheaf Xsh.N_U))
    let L : LineBundleClass G.left := lineBundleToClass Xsh.N_U
    LineBundleClass.mk M_X = L ^ 2 * (LineBundleClass.pullback (toUnit G ≫ η[G]).left L)⁻¹ ^ 2 := by
  dsimp only
  let G := (rmShiftedAbelianScheme Xsh).toOver
  let L₀ : InvertibleSheaf G.left := lineBundleToInvertibleSheaf Xsh.N_U
  let L : LineBundleClass G.left := LineBundleClass.mk L₀
  have hdiag : LineBundleClass.mk ((InvertibleSheaf.pullback (lift (𝟙 G) (𝟙 G)).left).obj
      (TauCeti.GroupScheme.mumfordLineBundle G L₀)) = LineBundleClass.pairing L (𝟙 G) (𝟙 G) := by
    rw [← LineBundleClass.pullback_mk, TauCeti.GroupScheme.mk_mumfordLineBundle,
      TauCeti.GroupScheme.mumfordClass_eq_pairing, LineBundleClass.pullback_pairing, lift_fst, lift_snd]
  change LineBundleClass.mk ((InvertibleSheaf.pullback (lift (𝟙 G) (𝟙 G)).left).obj
    (TauCeti.GroupScheme.mumfordLineBundle G L₀)) =
    L ^ 2 * (LineBundleClass.pullback (toUnit G ≫ η[G]).left L)⁻¹ ^ 2
  rw [hdiag]
  have hpar := (LineBundleClass.parallelogramLaw_iff (G := G) L).mp
    (rmShifted_lineBundleClass_parallelogram Xsh) G (𝟙 G) (𝟙 G)
  have hdiv : (𝟙 G / 𝟙 G : G ⟶ G) = 1 := div_self' (𝟙 G)
  have hone : (1 : G ⟶ G) = toUnit G ≫ η[G] := rfl
  rw [LineBundleClass.pairing_def, Over.id_left, LineBundleClass.pullback_id]
  rw [hdiv, Over.id_left, LineBundleClass.pullback_id] at hpar; rw [← hone]
  have hsq : LineBundleClass.pullback ((𝟙 G : G ⟶ G) * 𝟙 G).left L *
      LineBundleClass.pullback (1 : G ⟶ G).left L ^ 3 = L ^ 4 := by
    calc _ = LineBundleClass.pullback ((𝟙 G : G ⟶ G) * 𝟙 G).left L *
          LineBundleClass.pullback (1 : G ⟶ G).left L *
          LineBundleClass.pullback (1 : G ⟶ G).left L ^ 2 := by group
      _ = (L * L) ^ 2 := hpar
      _ = L ^ 4 := by rw [← sq L, ← pow_mul]
  have hmul : LineBundleClass.pullback ((𝟙 G : G ⟶ G) * 𝟙 G).left L =
      L ^ 4 * (LineBundleClass.pullback (1 : G ⟶ G).left L)⁻¹ ^ 3 := by rw [← hsq]; group
  rw [hmul]; calc _ = (L ^ 4 * L⁻¹ * L⁻¹) * ((LineBundleClass.pullback (1 : G ⟶ G).left L)⁻¹ ^ 3 *
      LineBundleClass.pullback (1 : G ⟶ G).left L) := by ac_rfl
    _ = L ^ 2 * (LineBundleClass.pullback (1 : G ⟶ G).left L)⁻¹ ^ 2 := by congr 1 <;> group

omit [Fintype (RMLevelIndex P e (r * r * n))] [IsNoetherianRing O] in
lemma rmShifted_mumford_translate_twoTorsion
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {T : Scheme.{0}} (t : T ⟶ Xsh.U_sh.toScheme)
    (y : Over.mk t ⟶ (rmShiftedTwoTorsion Xsh).toOver) :
    let A_T := (rmShiftedAbelianScheme Xsh).baseChange t
    let p := ((Over.mapPullbackAdj t).counit.app Xsh.A_U).left
    let N_T : LineBundleClass A_T.toOver.left := LineBundleClass.pullback p (lineBundleToClass Xsh.N_U)
    let y_A : 𝟙_ (Over T) ⟶ A_T.toOver :=
      Over.homMk (pullback.lift (y.left ≫ (rmShiftedTwoTorsionι Xsh).left) (𝟙 T) (by
        change (y.left ≫ (rmShiftedTwoTorsionι Xsh).left) ≫ Xsh.A_U.hom = 𝟙 T ≫ t
        rw [Category.assoc, Over.w, Over.w, Category.id_comp]; rfl))
        (pullback.lift_snd _ _ _)
    let trans_y : A_T.toOver ⟶ A_T.toOver :=
      lift (𝟙 A_T.toOver) (toUnit A_T.toOver ≫ y_A) ≫ μ[A_T.toOver]
    let N'_T : LineBundleClass A_T.toOver.left := LineBundleClass.pullback trans_y.left N_T
    N'_T ^ 2 * (LineBundleClass.pullback (toUnit A_T.toOver ≫ η[A_T.toOver]).left N'_T)⁻¹ ^ 2 =
      N_T ^ 2 * (LineBundleClass.pullback (toUnit A_T.toOver ≫ η[A_T.toOver]).left N_T)⁻¹ ^ 2 := by
  dsimp only
  let A_T := (rmShiftedAbelianScheme Xsh).baseChange t
  let G := (rmShiftedAbelianScheme Xsh).toOver
  let p : A_T.toOver.left ⟶ Xsh.A_U.left := ((Over.mapPullbackAdj t).counit.app Xsh.A_U).left
  let N_T : LineBundleClass A_T.toOver.left := LineBundleClass.pullback p (lineBundleToClass Xsh.N_U)
  let y_A : 𝟙_ (Over T) ⟶ A_T.toOver :=
    Over.homMk (pullback.lift (y.left ≫ (rmShiftedTwoTorsionι Xsh).left) (𝟙 T) (by
      change (y.left ≫ (rmShiftedTwoTorsionι Xsh).left) ≫ Xsh.A_U.hom = 𝟙 T ≫ t
      rw [Category.assoc, Over.w, Over.w, Category.id_comp]; rfl)) (pullback.lift_snd _ _ _)
  let trans_y : A_T.toOver ⟶ A_T.toOver :=
    lift (𝟙 A_T.toOver) (toUnit A_T.toOver ≫ y_A) ≫ μ[A_T.toOver]
  let N'_T : LineBundleClass A_T.toOver.left := LineBundleClass.pullback trans_y.left N_T
  let push (Z : Over T) : (Z ⟶ A_T.toOver) ≃* ((Over.map t).obj Z ⟶ G) :=
    TauCeti.GroupScheme.baseChangePointMulEquiv t (Grp.mk G) Z
  have hpush_left {Z : Over T} (f : Z ⟶ A_T.toOver) : (push Z f).left = f.left ≫ p :=
    TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left t (Grp.mk G) Z f
  have hNT_par : N_T.ParallelogramLaw := by
    rw [LineBundleClass.parallelogramLaw_iff]; intro Z a b
    have h := (LineBundleClass.parallelogramLaw_iff (G := G) (lineBundleToClass Xsh.N_U)).mp
      (rmShifted_lineBundleClass_parallelogram Xsh) ((Over.map t).obj Z) (push Z a) (push Z b)
    dsimp only [N_T]; simp only [LineBundleClass.pullback_comp, ← hpush_left, map_mul, map_div, map_one]
    exact h
  have hyA_sq : y_A * y_A = 1 := by
    apply (push (𝟙_ (Over T))).injective; rw [map_mul, map_one]
    have h_eq : push (𝟙_ (Over T)) y_A = y ≫ rmShiftedTwoTorsionι Xsh :=
      Over.OverMorphism.ext (by rw [hpush_left]; exact pullback.lift_fst _ _ _)
    rw [h_eq]; change (y ≫ rmShiftedTwoTorsionι Xsh) + (y ≫ rmShiftedTwoTorsionι Xsh) = 0
    rw [← two_nsmul, ← comp_nsmul, rmShiftedTwoTorsionι_two_smul Xsh, AddMonObj.comp_zero]
  let y_c : A_T.toOver ⟶ A_T.toOver := toUnit A_T.toOver ≫ y_A
  have hyc_inv : y_c⁻¹ = y_c := by
    change (toUnit A_T.toOver ≫ y_A)⁻¹ = toUnit A_T.toOver ≫ y_A
    rw [← GrpObj.comp_inv, inv_eq_of_mul_eq_one_right hyA_sq]
  have htrans_eq : trans_y = 𝟙 A_T.toOver * y_c := rfl
  have hpar := (LineBundleClass.parallelogramLaw_iff N_T).mp hNT_par A_T.toOver (𝟙 A_T.toOver) y_c
  have hdiv : (𝟙 A_T.toOver / y_c : A_T.toOver ⟶ A_T.toOver) = trans_y := by
    rw [div_eq_mul_inv, hyc_inv]; rfl
  have h0_trans : (toUnit A_T.toOver ≫ η[A_T.toOver]) ≫ trans_y = y_c := by
    rw [htrans_eq, MonObj.comp_mul, Category.comp_id]
    change (1 : A_T.toOver ⟶ A_T.toOver) * ((toUnit A_T.toOver ≫ η[A_T.toOver]) ≫ y_c) = y_c
    rw [one_mul]; simp [y_c]
  have hyc_pull : LineBundleClass.pullback y_c.left N_T =
      LineBundleClass.pullback (toUnit A_T.toOver ≫ η[A_T.toOver]).left N'_T := by
    have hL : LineBundleClass.pullback y_c.left N_T =
        LineBundleClass.pullback (y_c.left ≫ p) (lineBundleToClass Xsh.N_U) :=
      LineBundleClass.pullback_comp y_c.left p (lineBundleToClass Xsh.N_U)
    have hR : LineBundleClass.pullback (toUnit A_T.toOver ≫ η[A_T.toOver]).left N'_T =
        LineBundleClass.pullback ((toUnit A_T.toOver ≫ η[A_T.toOver]).left ≫ trans_y.left ≫ p)
          (lineBundleToClass Xsh.N_U) := by
      dsimp only [N'_T, N_T]
      rw [LineBundleClass.pullback_comp trans_y.left p (lineBundleToClass Xsh.N_U),
        LineBundleClass.pullback_comp (toUnit A_T.toOver ≫ η[A_T.toOver]).left (trans_y.left ≫ p)
          (lineBundleToClass Xsh.N_U)]
    rw [hL, hR, ← Category.assoc, ← Over.comp_left, h0_trans]
  rw [← htrans_eq, hdiv, Over.id_left, LineBundleClass.pullback_id, hyc_pull] at hpar
  let c₀ := LineBundleClass.pullback (toUnit A_T.toOver ≫ η[A_T.toOver]).left N_T
  let c₁ := LineBundleClass.pullback (toUnit A_T.toOver ≫ η[A_T.toOver]).left N'_T
  have hpar' : N'_T ^ 2 * c₀ ^ 2 = N_T ^ 2 * c₁ ^ 2 := by
    change N'_T * N'_T * c₀ ^ 2 = (N_T * c₁) ^ 2 at hpar; rwa [← sq, mul_pow] at hpar
  change N'_T ^ 2 * c₁⁻¹ ^ 2 = N_T ^ 2 * c₀⁻¹ ^ 2
  calc N'_T ^ 2 * c₁⁻¹ ^ 2
      = N'_T ^ 2 * c₁⁻¹ ^ 2 * (c₀ ^ 2 * c₀⁻¹ ^ 2) := by rw [← mul_pow c₀, mul_inv_cancel, one_pow, mul_one]
    _ = (N'_T ^ 2 * c₀ ^ 2) * c₁⁻¹ ^ 2 * c₀⁻¹ ^ 2 := by ac_rfl
    _ = (N_T ^ 2 * c₁ ^ 2) * c₁⁻¹ ^ 2 * c₀⁻¹ ^ 2 := by rw [hpar']
    _ = (N_T ^ 2 * c₀⁻¹ ^ 2) * (c₁ ^ 2 * c₁⁻¹ ^ 2) := by ac_rfl
    _ = N_T ^ 2 * c₀⁻¹ ^ 2 := by rw [← mul_pow c₁, mul_inv_cancel, one_pow, mul_one]


end Lib.HilbertModularForms.Geometry.Engine
