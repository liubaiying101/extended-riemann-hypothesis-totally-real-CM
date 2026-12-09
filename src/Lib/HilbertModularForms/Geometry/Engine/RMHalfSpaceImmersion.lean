module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaJointHolomorphic
import Lib.Shimura.IntegralModel.BallImmersion
import Mathlib.Tactic.Lemma

/-!
# Holomorphic Immersion of the Hilbert Upper Half-Space into `U_ab`

Proves that the complex moduli parametrization `τ ↦ X.ηU τ` from `Fin (Module.finrank ℚ F) → ℂ`
(identifying `Fin g ≃ InfinitePlace F`) into the open abelian locus `X.U_ab.toScheme` is a
holomorphic immersion at every point of the Hilbert upper half-space, using the derivative of the
RM period map `rmPeriodMap τ` and `fderiv_apply_eq_neg_of_eventually_eq_zero`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits MonoidalCategory NumberField
  NumberField.InfinitePlace Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Canonical equivalence `Fin (Module.finrank ℚ F) ≃ InfinitePlace F` for totally real `F`. -/
def rmPlaceEquiv (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] :
    Fin (Module.finrank ℚ F) ≃ InfinitePlace F :=
  (finCongr <| by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero,
      ← NumberField.IsTotallyReal.finrank]).trans (Fintype.equivFin (InfinitePlace F)).symm

/-- Upper-half-space point attached to `w : Fin g → ℂ` via `rmPlaceEquiv F`. -/
def rmHalfSpaceOfFin (w : Fin (Module.finrank ℚ F) → ℂ) : HilbertHalfSpace F :=
  fun p ↦ UpperHalfPlane.ofComplex (w ((rmPlaceEquiv F).symm p))

/-- Coordinates in `Fin g → ℂ` of a point `τ : HilbertHalfSpace F`. -/
def rmFinOfHalfSpace (τ : HilbertHalfSpace F) : Fin (Module.finrank ℚ F) → ℂ :=
  fun k ↦ (τ (rmPlaceEquiv F k) : ℂ)

/-- The real-linear period equivalence `RMComplexSpace F ≃ₗ[ℝ] RMComplexSpace F` sending `(x₀, x₁)`
written via `rmPeriodMap τ₀` to `rmPeriodMap τ`. -/
def rmPeriodTransport (τ₀ : HilbertHalfSpace F) (τ : InfinitePlace F → ℂ)
    (y : RMComplexSpace F) : RMComplexSpace F :=
  fun w ↦ (rmCoordX τ₀ w y : ℂ) * τ w + (rmCoordY τ₀ w y : ℂ)

omit [NumberField.IsTotallyReal F] in
private def rmPeriodTransportCLM (τ₀ : HilbertHalfSpace F) (y : RMComplexSpace F) :
    (InfinitePlace F → ℂ) →L[ℂ] RMComplexSpace F :=
  ContinuousLinearMap.pi fun w ↦
    (rmCoordX τ₀ w y : ℂ) • ContinuousLinearMap.proj (R := ℂ) w

omit [NumberField.IsTotallyReal F] in
private lemma hasFDerivAt_rmPeriodTransport (τ₀ : HilbertHalfSpace F) (y : RMComplexSpace F)
    (τ : InfinitePlace F → ℂ) :
    HasFDerivAt (fun τ' ↦ rmPeriodTransport τ₀ τ' y) (rmPeriodTransportCLM τ₀ y) τ := by
  have h_eq : (fun τ' ↦ rmPeriodTransport τ₀ τ' y) =
      fun τ' ↦ rmPeriodTransportCLM τ₀ y τ' + fun w ↦ (rmCoordY τ₀ w y : ℂ) := by
    ext τ' w
    simp [rmPeriodTransport, rmPeriodTransportCLM]
  rw [h_eq]
  exact (rmPeriodTransportCLM τ₀ y).hasFDerivAt.add_const _

theorem rmPeriodTransport_mem_rmLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (τ₀ : HilbertHalfSpace F) {τ : InfinitePlace F → ℂ} (hτ : τ ∈ halfSpaceSet F)
    {l : RMComplexSpace F} (hl : l ∈ rmLattice P τ₀) :
    rmPeriodTransport τ₀ τ l ∈ rmLattice P (fun w ↦ UpperHalfPlane.ofComplex (τ w)) := by
  obtain ⟨v, hv, rfl⟩ := hl
  refine ⟨v, hv, ?_⟩
  ext w
  simp only [rmPeriodTransport, (rmCoord_rmPeriodMap τ₀ v w).1, (rmCoord_rmPeriodMap τ₀ v w).2]
  simp [rmPeriodMap, UpperHalfPlane.ofComplex_apply_of_im_pos (hτ w)]

theorem rmPeriodTransport_fderiv_eq_zero_of_complexLinear (τ₀ : HilbertHalfSpace F)
    (v : InfinitePlace F → ℂ)
    (h_lin : ∀ y : RMComplexSpace F,
      fderiv ℂ (fun τ ↦ rmPeriodTransport τ₀ τ (Complex.I • y)) (fun w ↦ (τ₀ w : ℂ)) v =
        Complex.I • fderiv ℂ (fun τ ↦ rmPeriodTransport τ₀ τ y) (fun w ↦ (τ₀ w : ℂ)) v) :
    v = 0 := by
  have _ := ‹NumberField.IsTotallyReal F›
  ext w
  have hw := congrFun (h_lin (fun _ ↦ 1)) w
  rw [(hasFDerivAt_rmPeriodTransport τ₀ _ _).fderiv,
    (hasFDerivAt_rmPeriodTransport τ₀ _ _).fderiv] at hw
  simp only [rmPeriodTransportCLM, ContinuousLinearMap.pi_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.smul_apply, mul_one, rmCoordX,
    Complex.I_im, Complex.one_im, zero_div, Complex.ofReal_zero, zero_mul, mul_zero,
    one_div, Complex.ofReal_inv] at hw
  have him : ((τ₀ w).im : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (τ₀ w).im_pos.ne')
  exact (mul_eq_zero.mp hw).resolve_left him

private lemma rmHalfSpace_isHolomorphicImmersionAt_aux (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr1 : 1 < r) (i : ℕ) [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] (ιO : O →+* ℂ)
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) :
    IsHolomorphicImmersionAt
      (fun τ' : InfinitePlace F → ℂ ↦ X.ηU (fun p ↦ UpperHalfPlane.ofComplex (τ' p)))
      (fun p ↦ (τ p : ℂ)) := by
  let τ₀ : InfinitePlace F → ℂ := fun p ↦ (τ p : ℂ)
  have hτ₀ : τ₀ ∈ halfSpaceSet F := fun p ↦ (τ p).im_pos
  let η (τ' : InfinitePlace F → ℂ) : HilbertHalfSpace F :=
    fun p ↦ UpperHalfPlane.ofComplex (τ' p)
  let ψ (q : (InfinitePlace F → ℂ) × RMComplexSpace F) :
      Spec (CommRingCat.of ℂ) ⟶ X.A_U.left :=
    atGeneric (X.u (η q.1)).expMap q.2 ≫
      ((Over.mapPullbackAdj (X.ηU (η q.1))).counit.app X.A_U).left
  have h_hol (z : RMComplexSpace F) : HolomorphicAt ψ (τ₀, z) :=
    rmUniformisation_holomorphicAt P he hn hr hr1 i ιO X hτ₀ z
  have h_over (τ' : InfinitePlace F → ℂ) (z : RMComplexSpace F) :
      ψ (τ', z) ≫ X.A_U.hom = X.ηU (η τ') := by
    dsimp [ψ]
    have hw1 := Over.w ((Over.mapPullbackAdj (X.ηU (η τ'))).counit.app X.A_U)
    have hw2 := Over.w ((X.u (η τ')).expMap z)
    dsimp at hw1 hw2
    rw [Category.assoc, hw1, ← Category.assoc, hw2, Category.id_comp]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · simpa [h_over _ 0] using ((h_hol 0).comp (g := fun τ' ↦ (τ', (0 : RMComplexSpace F)))
      (ContDiffAt.analyticAt (by fun_prop))).comp_hom X.A_U.hom
  let T (y : RMComplexSpace F) (τ' : InfinitePlace F → ℂ) : RMComplexSpace F :=
    rmPeriodTransport τ τ' y
  let T' (y : RMComplexSpace F) : RMComplexSpace F := fderiv ℂ (T y) τ₀ v
  have hT_self (y : RMComplexSpace F) : T y τ₀ = y := by
    ext w
    have him : (τ w).im ≠ 0 := (τ w).im_pos.ne'
    apply Complex.ext
    · simp [T, rmPeriodTransport, rmCoordX, rmCoordY, τ₀]
    · simp [T, rmPeriodTransport, rmCoordX, rmCoordY, τ₀, div_mul_cancel₀ _ him]
  have hT_diff (y : RMComplexSpace F) :
      HasFDerivAt (T y) (rmPeriodTransportCLM τ y) τ₀ :=
    hasFDerivAt_rmPeriodTransport τ y τ₀
  have h_torsion (l : RMComplexSpace F) (hl : l ∈ rmLattice P τ) (k : ℕ) (hk : k ≠ 0) :
      IsFirstOrderConst ψ (τ₀, (k : ℂ)⁻¹ • T l τ₀) (v, (k : ℂ)⁻¹ • T' l) := by
    have h_curve : HasFDerivAt (fun τ' : InfinitePlace F → ℂ ↦ (τ', (k : ℂ)⁻¹ • T l τ'))
        ((ContinuousLinearMap.id ℂ (InfinitePlace F → ℂ)).prod
          ((k : ℂ)⁻¹ • fderiv ℂ (T l) τ₀)) τ₀ := by
      rw [(hT_diff l).fderiv]
      exact (hasFDerivAt_id τ₀).prodMk ((hT_diff l).const_smul (k : ℂ)⁻¹)
    have h_mul_eq : ∀ᶠ τ' in nhds τ₀,
        ψ (τ', (k : ℂ)⁻¹ • T l τ') ≫ (k • 𝟙 X.A_U).left =
          X.ηU (η τ') ≫ (0 : 𝟙_ (Over X.U_ab.toScheme) ⟶ X.A_U).left := by
      filter_upwards [isOpen_halfSpaceSet.mem_nhds hτ₀] with τ' hτ'
      have h_lat : T l τ' ∈ (X.u (η τ')).lattice := by
        rw [X.u_lattice]
        exact rmPeriodTransport_mem_rmLattice P τ hτ' hl
      have h_exp0 : (X.u (η τ')).expMap (T l τ') = 0 :=
        ((X.u (η τ')).eq_zero_iff (T l τ')).mp h_lat
      have h_k : k • ((k : ℂ)⁻¹ • T l τ') = T l τ' := by
        rw [← Nat.cast_smul_eq_nsmul ℂ k, smul_smul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk), one_smul]
      let bc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU (η τ'))
      calc ψ (τ', (k : ℂ)⁻¹ • T l τ') ≫ (k • 𝟙 X.A_U).left
          = ((X.u (η τ')).expMap ((k : ℂ)⁻¹ • T l τ')).left ≫
              ((Over.mapPullbackAdj (X.ηU (η τ'))).counit.app X.A_U).left ≫
                (k • 𝟙 X.A_U).left := by
            simp [ψ, atGeneric_eq, Category.assoc]
        _ = ((X.u (η τ')).expMap ((k : ℂ)⁻¹ • T l τ')).left ≫
              (k • 𝟙 ((Over.pullback (X.ηU (η τ'))).obj X.A_U)).left ≫
                ((Over.mapPullbackAdj (X.ηU (η τ'))).counit.app X.A_U).left := by
            rw [← bc.nsmul_id_comp k]
        _ = ((X.u (η τ')).expMap (k • ((k : ℂ)⁻¹ • T l τ'))).left ≫
              ((Over.mapPullbackAdj (X.ηU (η τ'))).counit.app X.A_U).left := by
            rw [← Category.assoc, ← Over.comp_left, comp_nsmul, Category.comp_id, ← map_nsmul]
        _ = (bc.pullSection 0).left ≫
              ((Over.mapPullbackAdj (X.ηU (η τ'))).counit.app X.A_U).left := by
            rw [h_k, h_exp0, map_zero]
        _ = X.ηU (η τ') ≫ (0 : 𝟙_ (Over X.U_ab.toScheme) ⟶ X.A_U).left :=
            bc.pullSection_comp 0
    have h_still :
        IsFirstOrderConst (fun τ' ↦ ψ (τ', (k : ℂ)⁻¹ • T l τ') ≫ (k • 𝟙 X.A_U).left) τ₀ v := by
      have h_still0 :
          IsFirstOrderConst (fun τ' ↦ X.ηU (η τ') ≫ (0 : 𝟙_ (Over X.U_ab.toScheme) ⟶ X.A_U).left)
            τ₀ v :=
        hv.comp_hom (0 : 𝟙_ (Over X.U_ab.toScheme) ⟶ X.A_U).left
      unfold IsFirstOrderConst at h_still0 ⊢
      dsimp only at h_still0 ⊢
      rw [Filter.Eventually.self_of_nhds h_mul_eq]
      exact h_still0.congr (Filter.Eventually.mono h_mul_eq fun _ h ↦ h.symm)
    have h_hol_pt : HolomorphicAt ψ (τ₀, (k : ℂ)⁻¹ • T l τ₀) := h_hol ((k : ℂ)⁻¹ • T l τ₀)
    have h_jet_mul :
        IsFirstOrderConst (fun q ↦ ψ q ≫ (k • 𝟙 X.A_U).left) (τ₀, (k : ℂ)⁻¹ • T l τ₀)
          (v, (k : ℂ)⁻¹ • T' l) :=
      (isJet_comp_iff h_curve (h_hol_pt.comp_hom (k • 𝟙 X.A_U).left)).mp h_still
    exact h_hol_pt.isFirstOrderConst_of_nsmul X.relDim hk h_jet_mul
  obtain ⟨-, h_fibre_still⟩ :=
    (X.u (η τ₀)).isHolomorphicImmersionAt_of_isPullback
      (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU (η τ₀))).isPullback 0
  refine rmPeriodTransport_fderiv_eq_zero_of_complexLinear τ v fun y ↦
    sub_eq_zero.mp (h_fibre_still _ ?_)
  refine (isJet_comp_iff (hasFDerivAt_prodMk_right τ₀ 0) (h_hol 0)).mpr
    (isFirstOrderConst_iff.mpr fun U r hU ↦ ?_)
  obtain ⟨h_near, h_analytic⟩ : (∀ᶠ w in nhds (τ₀, 0), LandsIn (ψ w) U) ∧
      AnalyticAt ℂ (fun w ↦ PointFn.ofSection r (CommRingCat.of ℂ) (ψ w)) (τ₀, 0) :=
    h_hol 0 (PointFn.isRegularOn_ofSection r) hU
  obtain ⟨D₂, hD₂⟩ := h_analytic.fderiv.differentiableAt
  set i : RMComplexSpace F →L[ℂ] (InfinitePlace F → ℂ) × RMComplexSpace F := .inr ℂ _ _
  have h_fderiv_T'_eq (y : RMComplexSpace F) :
      fderiv ℂ (fun q ↦ PointFn.ofSection r _ (ψ q)) (τ₀, 0) (i (T' y)) = -D₂ (i y) (v, 0) := by
    have := rmLattice_discrete P τ
    have := rmLattice_isZLattice P τ
    have h_span : y ∈ Submodule.span ℝ (rmLattice P τ : Set (RMComplexSpace F)) := by
      simp [IsZLattice.span_top]
    induction h_span using Submodule.span_induction with
    | mem l hl =>
      refine fderiv_apply_eq_neg_of_eventually_eq_zero hD₂ ?_
      have h_curve_lim : Tendsto (fun k : ℕ ↦ (τ₀, (k : ℂ)⁻¹ • T l τ₀)) atTop (nhds (τ₀, 0)) :=
        tendsto_const_nhds.prodMk_nhds (tendsto_inv_atTop_nhds_zero_nat.zero_smul_const _)
      filter_upwards [eventually_ne_atTop 0, h_curve_lim.eventually h_near] with k hk h_in
      simpa [i, hT_self] using isFirstOrderConst_iff.mp (h_torsion l hl k hk) U r h_in
    | zero =>
      have h0 : T 0 = 0 := by
        ext τ' w
        simp [T, rmPeriodTransport, rmCoordX, rmCoordY]
      simp [T', h0]
    | add y y' _ _ hy hy' =>
      have h_T'_add : T' (y + y') = T' y + T' y' := by
        have h_add : T (y + y') = T y + T y' := by
          ext τ' w
          simp [T, rmPeriodTransport, rmCoordX, rmCoordY, Complex.add_im, Complex.add_re, add_div]
          ring
        have h_diff_add := (hT_diff y).add (hT_diff y')
        rw [← h_add] at h_diff_add
        simp [T', h_diff_add.fderiv, (hT_diff y).fderiv, (hT_diff y').fderiv]
      simp only [h_T'_add, map_add, add_apply, neg_add, hy, hy']
    | smul a y _ hy =>
      have h_T'_smul : T' (a • y) = a • T' y := by
        have h_smul : T (a • y) = (a : ℂ) • T y := by
          ext τ' w
          simp [T, rmPeriodTransport, rmCoordX, rmCoordY, Complex.real_smul]
          ring
        have h_diff_smul := (hT_diff y).const_smul (a : ℂ)
        rw [← h_smul] at h_diff_smul
        simp [T', h_diff_smul.fderiv, (hT_diff y).fderiv]
      simp [h_T'_smul, hy]
  have h_diff_arg :
      (0, T' (Complex.I • y) - Complex.I • T' y) = i (T' (Complex.I • y)) - Complex.I • i (T' y) := by
    simp [i]
  change (fderiv ℂ (fun q ↦ PointFn.ofSection r _ (ψ q)) (τ₀, 0))
    (0, T' (Complex.I • y) - Complex.I • T' y) = 0
  rw [h_diff_arg, map_sub, map_smul, h_fderiv_T'_eq, h_fderiv_T'_eq]
  simp

theorem rmHalfSpace_isHolomorphicImmersionAt (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr1 : 1 < r) (i : ℕ) [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] (ιO : O →+* ℂ)
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) :
    IsHolomorphicImmersionAt
      (fun w : Fin (Module.finrank ℚ F) → ℂ ↦ X.ηU (rmHalfSpaceOfFin w))
      (rmFinOfHalfSpace τ) := by
  let eFin : (Fin (Module.finrank ℚ F) → ℂ) →L[ℂ] (InfinitePlace F → ℂ) :=
    ContinuousLinearMap.pi fun p ↦ ContinuousLinearMap.proj (R := ℂ) ((rmPlaceEquiv F).symm p)
  have he_pt : eFin (rmFinOfHalfSpace τ) = fun p ↦ (τ p : ℂ) := by
    ext p
    simp [eFin, rmFinOfHalfSpace]
  have he_inj : Function.Injective eFin := by
    intro w₁ w₂ h
    ext k
    have := congrFun h (rmPlaceEquiv F k)
    simpa [eFin] using this
  have h_imm := rmHalfSpace_isHolomorphicImmersionAt_aux P he hn hr hr1 i ιO X τ
  rw [← he_pt] at h_imm
  refine ⟨h_imm.1.comp (eFin.analyticAt _), fun v hv ↦ ?_⟩
  have h_jet := (isJet_comp_iff (eFin.hasFDerivAt) h_imm.1).mp hv
  exact he_inj ((h_imm.2 (eFin v) h_jet).trans (map_zero eFin).symm)

theorem rmHalfSpace_eventually_specializes (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr1 : 1 < r) (i : ℕ) [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] (ιO : O →+* ℂ)
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    ∀ᶠ w : Fin (Module.finrank ℚ F) → ℂ in nhds (rmFinOfHalfSpace X.τ₀),
      X.ηU (rmHalfSpaceOfFin (rmFinOfHalfSpace X.τ₀)) (IsLocalRing.closedPoint ℂ) ⤳
        X.ηU (rmHalfSpaceOfFin w) (IsLocalRing.closedPoint ℂ) := by
  refine Filter.Eventually.of_forall fun w ↦ ?_
  have h_eq : rmHalfSpaceOfFin (rmFinOfHalfSpace X.τ₀) = X.τ₀ := by
    ext p
    simp [rmHalfSpaceOfFin, rmFinOfHalfSpace, UpperHalfPlane.ofComplex_apply_of_im_pos (X.τ₀ p).im_pos]
  rw [h_eq]
  exact X.τ₀_spec (rmHalfSpaceOfFin w)

end Lib.HilbertModularForms.Geometry.Engine
