module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtCoordQSeries
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Injective Cusp Chart Homomorphism on `RMExtNullClosure`

Constructs `rmExtBundle C_ext`, `rmExtNullChartToFormalRingQ0` on `Γ(C_ext, V₀)`, and proves
injectivity (`rmExtNullChartToFormalRingQ0_injective`), constant surjectivity, and base
`O`-compatibility (`rmExtNullChartToFormalRingQ0_base`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsLocalRing Limits NumberField
  NumberField.InfinitePlace Over Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section ExtCuspChartHom

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

/-- Pullback of `O(1)` along `C_ext.proj ()` to `C_ext.scheme.left`. -/
def rmExtBundle {ep : ExtParams P 𝔫 cl} {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (C_ext : RMExtNullClosure ep ιO) :
    New.LineBundle C_ext.scheme.left (ExtIndex ep) :=
  ((New.ProjSpace.hyperplaneBundle _).pull Limits.prod.fst).pull (C_ext.proj ()).left

theorem isProjEmbedding_rmExtBundle {ep : ExtParams P 𝔫 cl} {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (C_ext : RMExtNullClosure ep ιO) : (rmExtBundle C_ext).IsProjEmbedding C_ext.scheme.hom := by
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  have : IsClosedImmersion (C_ext.proj ()).left := isClosedImmersion_rmExtNullClosure_proj C_ext
  exact
    { isLinearSystem := New.isProjEmbedding_projSpace.isLinearSystem.pull (C_ext.proj ()).left
      isProper := isProper_rmExtNullClosure C_ext
      eq_of_transition_eq {i A a b} ha hb hc hb' :=
        (cancel_mono (C_ext.proj ()).left).1 <| New.isProjEmbedding_projSpace.eq_of_transition_eq
          ha hb hc (by
            have hw : (C_ext.proj ()).left ≫ Limits.prod.snd = C_ext.scheme.hom :=
              Over.w (C_ext.proj ())
            rw [Category.assoc, Category.assoc, hw, hb']) }

lemma clear_denom_eval₂_ext {σ R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a : σ → S) (u uinv : S) (hu : u * uinv = 1) (Q : MvPolynomial σ R) :
    u ^ Q.totalDegree * MvPolynomial.eval₂ φ (fun i ↦ a i * uinv) Q =
      ∑ s ∈ Q.support, φ (Q.coeff s) * u ^ (Q.totalDegree - s.sum fun _ k ↦ k) *
        ∏ i ∈ s.support, a i ^ s i := by
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hpow : u ^ Q.totalDegree = u ^ (Q.totalDegree - s.sum fun _ k ↦ k) *
      ∏ i ∈ s.support, u ^ s i := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]; congr 1
    exact (Nat.sub_add_cancel (MvPolynomial.le_totalDegree hs)).symm
  change u ^ Q.totalDegree * (φ (Q.coeff s) * ∏ i ∈ s.support, (a i * uinv) ^ s i) = _
  rw [hpow, show u ^ (Q.totalDegree - s.sum fun _ k ↦ k) * (∏ i ∈ s.support, u ^ s i) *
      (φ (Q.coeff s) * ∏ i ∈ s.support, (a i * uinv) ^ s i) =
      φ (Q.coeff s) * u ^ (Q.totalDegree - s.sum fun _ k ↦ k) *
        ((∏ i ∈ s.support, u ^ s i) * ∏ i ∈ s.support, (a i * uinv) ^ s i) by ring]
  congr 1; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_pow, mul_left_comm, ← mul_pow, hu, one_pow, mul_one]

private lemma rmExtCoords_denom_at_I_ne_zero (ep : ExtParams P 𝔫 cl) :
    rmExtNullCoords ep (fun _ ↦ ⟨Complex.I, by simp⟩) (Sum.inl (Sum.inl 0)) ≠ 0 := by
  let τ₀ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
  change rmAugNullCoords (P.t cl) ep.e 1 ep.r' τ₀ (Sum.inl 0) ≠ 0
  refine pow_ne_zero _ ?_
  have hsum := hasSum_rmLevelThetaCoord_zero_eq_qSeries (P.t cl) ep.he odd_one ep.hr' τ₀ 0
  let M := rmThetaQLattice (P.t cl) ep.he.2.1 ep.hr2n_ne_zero
  have hre_nonneg (ν : PosSupport M) :
      0 ≤ ((rmLevelThetaNullQSeries (P.t cl) ep.he odd_one ep.hr' 0
        (zetaLevelComplex (P.t cl) ep.e 1 ep.r')).coeff ν * eF ν.1 τ₀).re := by
    have hk : (rmLevelThetaNullQSeries (P.t cl) ep.he odd_one ep.hr' 0
        (zetaLevelComplex (P.t cl) ep.e 1 ep.r')).coeff ν =
        ((finite_rmLevelQuadExp_fiber (P.t cl) ep.he.2.1 one_ne_zero (r := ep.r') 0 ν.1).toFinset.card : ℂ) := by
      simp [rmLevelThetaNullQSeries, rmLevelPhaseInt,
        show rmLevelU0 (P.t cl) ep.e (ep.r' * ep.r' * 1) 0 = 0 from by simp [rmLevelU0],
        show rmLevelU1 (P.t cl) ep.e (ep.r' * ep.r' * 1) 0 = 0 from by simp [rmLevelU1]]
    have heF_pos : eF ν.1 τ₀ = (Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w ν.1) : ℂ) := by
      simp only [eF, τ₀, Complex.ofReal_exp]; congr 1
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
        Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [show (2 : ℂ) * Real.pi * I * (((realEmb w ν.1 : ℝ) : ℂ) * I) =
          (((realEmb w ν.1 : ℝ) : ℂ) * (2 * Real.pi)) * I ^ 2 by ring, Complex.I_sq]; ring
    rw [hk, heF_pos, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity
  have hge1 : 1 ≤ (rmLevelThetaCoord (P.t cl) ep.e 1 ep.r' τ₀ 0 0).re :=
    (by rw [rmLevelThetaNullQSeries_constCoeff_zero, one_mul]; simp [PosSupport.zero, eF] :
      ((rmLevelThetaNullQSeries (P.t cl) ep.he odd_one ep.hr' 0
        (zetaLevelComplex (P.t cl) ep.e 1 ep.r')).coeff (PosSupport.zero M) *
          eF (PosSupport.zero M).1 τ₀).re = 1) ▸
      le_hasSum (Complex.reCLM.hasSum hsum) (PosSupport.zero M) fun ν _ ↦ hre_nonneg ν
  intro h0; rw [h0, Complex.zero_re] at hge1; linarith

private lemma rmExtCoords_analyticAt (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    AnalyticAt ℂ (fun τ : InfinitePlace F → ℂ ↦
      rmExtNullCoords ep (fun w ↦ UpperHalfPlane.ofComplex (τ w)) j) τ₀ := by
  have hAbAn (n : ℕ) (hn : n ≠ 0) (a b : F) : AnalyticAt ℂ
      (fun τ : InfinitePlace F → ℂ ↦
        rmThetaAb ep.e n a b (fun w ↦ UpperHalfPlane.ofComplex (τ w))) τ₀ := by
    have han := rmClassicalTheta_periodMap_analyticAt_tau ep.he.2.1 hn 1 a ![0, b] hτ₀
    have heq : (fun τ : InfinitePlace F → ℂ ↦
        let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w)
        rmClassicalTheta ep.e n hτ a (((1 : ℕ) : ℂ) • rmPeriodMap hτ ![0, b])) =
        fun τ : InfinitePlace F → ℂ ↦
          rmThetaAb ep.e n a b (fun w ↦ UpperHalfPlane.ofComplex (τ w)) := by
      ext τ; dsimp only [rmThetaAb]; congr 1; ext w; simp [rmPeriodMap]
    rwa [heq] at han
  rcases j with (s | ⟨⟩) | s | p
  · refine ((rmLevelThetaCoord_levelLift_scaled_analyticAt_tau (P.t cl) ep.he one_ne_zero
      (ep.r' * ep.r' * 1) 0 s hτ₀).pow (4 * 2 ^ Module.finrank ℚ F)).congr
        (Filter.Eventually.of_forall fun τ ↦ ?_)
    have hg : rmGaussFactor ep.e (ep.r' * ep.r')
        (fun w ↦ UpperHalfPlane.ofComplex (τ w)) 0 = 1 := by simp [rmGaussFactor]
    simp [rmExtNullCoords, rmAugNullCoords, rmLevelLift_zero, hg]
  · exact analyticAt_rmAugE0 (P.t cl) ep.he odd_one ep.hr' hτ₀
  · exact (hAbAn 4 (by norm_num) (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
      (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s)).pow _
  · exact (hAbAn 1 one_ne_zero (rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i p.1)
      (rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i p.1)).mul
      ((hAbAn 1 one_ne_zero (rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i p.2)
        (rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i p.2)).pow _)

lemma ext_qhom_isConvergent {ep : ExtParams P 𝔫 cl} {O : Type} [CommRing O]
    (ιO : O →+* ℂ) (ζ_aug : Oˣ) (hζ_aug : ιO ζ_aug = zetaLevelComplex (P.t cl) ep.e 1 ep.r')
    (ζ_ev : Oˣ) (hζ_ev : ιO ζ_ev = zetaEvenComplex ep)
    (ζ_sep : Oˣ) (hζ_sep : ιO ζ_sep = zetaSepComplex ep)
    (Q : MvPolynomial (ExtIndex ep) (CommRingCat.of O)) :
    let num := fun j ↦ rmExtCoordQSeries ep j ζ_aug ζ_ev ζ_sep
    let denom := rmExtDenomQSeries ep ζ_aug ζ_ev ζ_sep
    let Q_hom : FormalQSeries F (rmExtQLattice ep) O := ∑ s ∈ Q.support,
      FormalQSeries.constHom (Q.coeff s) * denom ^ (Q.totalDegree - s.sum fun _ k ↦ k) *
        ∏ j ∈ s.support, num j ^ s j
    IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO Q_hom)
      (fun τ ↦ ∑ s ∈ Q.support, ιO (Q.coeff s) *
        rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ (Q.totalDegree - s.sum fun _ k ↦ k) *
        ∏ j ∈ s.support, rmExtNullCoords ep τ j ^ s j) := by
  intro num denom Q_hom
  have hζ_a : Units.map ιO.toMonoidHom ζ_aug = zetaLevelComplex (P.t cl) ep.e 1 ep.r' := Units.ext hζ_aug
  have hζ_e : Units.map ιO.toMonoidHom ζ_ev = zetaEvenComplex ep := Units.ext hζ_ev
  have hζ_s : Units.map ιO.toMonoidHom ζ_sep = zetaSepComplex ep := Units.ext hζ_sep
  have hnum_c (j) : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO (num j))
      (fun τ ↦ rmExtNullCoords ep τ j) := by
    dsimp only [num]; rw [rmExtCoordQSeries_map, hζ_a, hζ_e, hζ_s]
    exact isConvergentQSeries_rmExtCoordQSeries ep j
  have hconst (a : O) : TateCuspData.mapFormalQSeries (M := rmExtQLattice ep) ιO
      (FormalQSeries.constHom a) = FormalQSeries.constHom (ιO a) := by
    ext ν; change ιO (if ν = PosSupport.zero _ then a else 0) = if ν = PosSupport.zero _ then ιO a else 0
    split_ifs <;> simp
  have hmap : TateCuspData.mapFormalQSeries ιO Q_hom = ∑ s ∈ Q.support,
      FormalQSeries.constHom (ιO (Q.coeff s)) *
        (TateCuspData.mapFormalQSeries ιO (num (Sum.inl (Sum.inl 0)))) ^ (Q.totalDegree - s.sum fun _ k ↦ k) *
        ∏ j ∈ s.support, (TateCuspData.mapFormalQSeries ιO (num j)) ^ s j := by
    dsimp only [Q_hom, denom]; simp [map_sum, map_mul, map_pow, map_prod, hconst]; rfl
  rw [hmap]
  exact isConvergentQSeries_sum Q.support fun s _ ↦
    hasSum_formalQSeries_mul (hasSum_formalQSeries_mul (isConvergentQSeries_constHom (ιO (Q.coeff s)))
      ((hnum_c (Sum.inl (Sum.inl 0))).pow _)) (isConvergentQSeries_prod s.support fun j _ ↦ (hnum_c j).pow _)

theorem eval₂_rmExtRatio_eq_zero_of_vanish {ep : ExtParams P 𝔫 cl}
    {O : Type} [CommRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ_aug : Oˣ) (hζ_aug : ιO ζ_aug = zetaLevelComplex (P.t cl) ep.e 1 ep.r')
    (ζ_ev : Oˣ) (hζ_ev : ιO ζ_ev = zetaEvenComplex ep)
    (ζ_sep : Oˣ) (hζ_sep : ιO ζ_sep = zetaSepComplex ep) (C_ext : RMExtNullClosure ep ιO)
    {π₀ : MvPolynomial (ExtIndex ep) (CommRingCat.of O) →+*
      Γ(C_ext.scheme.left, (rmExtBundle C_ext).opens (Sum.inl (Sum.inl 0)))}
    (hπ₀ : ∀ {A : CommRingCat} {t : Spec A ⟶ C_ext.scheme.left},
      New.LandsIn t ((rmExtBundle C_ext).opens (Sum.inl (Sum.inl 0))) → ∀ Q,
        New.PointFn.ofSection (π₀ Q) A t =
          MvPolynomial.eval₂Hom (Spec.preimage (t ≫ C_ext.scheme.hom)).hom
            (fun j ↦ (rmExtBundle C_ext).transition (Sum.inl (Sum.inl 0)) j A t) Q)
    {Q : MvPolynomial (ExtIndex ep) (CommRingCat.of O)} (hQ : Q ∈ RingHom.ker π₀) :
    MvPolynomial.eval₂ FormalQSeries.constHom (fun j ↦ rmExtRatioQSeries ep j ζ_aug ζ_ev ζ_sep) Q = 0 := by
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  let L_C := rmExtBundle C_ext
  let num := fun j ↦ rmExtCoordQSeries ep j ζ_aug ζ_ev ζ_sep
  let denom := rmExtDenomQSeries ep ζ_aug ζ_ev ζ_sep
  let A_ℂ (j) (τ : InfinitePlace F → ℂ) : ℂ :=
    rmExtNullCoords ep (fun w ↦ UpperHalfPlane.ofComplex (τ w)) j
  let G (τ : InfinitePlace F → ℂ) : ℂ := ∑ s ∈ Q.support, ιO (Q.coeff s) *
    A_ℂ (Sum.inl (Sum.inl 0)) τ ^ (Q.totalDegree - s.sum fun _ k ↦ k) * ∏ j ∈ s.support, A_ℂ j τ ^ s j
  have hG_an : AnalyticOnNhd ℂ G (halfSpaceSet F) := fun τ₀ hτ₀ ↦ by
    have hsum : AnalyticAt ℂ (∑ s ∈ Q.support,
        (fun τ ↦ ιO (Q.coeff s) * A_ℂ (Sum.inl (Sum.inl 0)) τ ^ (Q.totalDegree - s.sum fun _ k ↦ k)) *
        (∏ j ∈ s.support, fun τ ↦ A_ℂ j τ ^ s j)) τ₀ :=
      Finset.analyticAt_sum Q.support fun s _ ↦
        (analyticAt_const.mul ((rmExtCoords_analyticAt ep _ hτ₀).pow _)).mul
          (Finset.analyticAt_prod s.support fun j _ ↦ (rmExtCoords_analyticAt ep j hτ₀).pow _)
    exact hsum.congr (Filter.Eventually.of_forall fun τ ↦ by simp [G])
  let τI : InfinitePlace F → ℂ := fun _ ↦ Complex.I
  have hτI_mem : τI ∈ halfSpaceSet F := fun _ ↦ by simp [τI]
  have hτI_ne : A_ℂ (Sum.inl (Sum.inl 0)) τI ≠ 0 := by
    convert rmExtCoords_denom_at_I_ne_zero ep using 2
    ext w; simp [τI, UpperHalfPlane.ofComplex_apply_of_im_pos (by simp : 0 < Complex.I.im)]
  have hG_ev : ∀ᶠ τ in nhds τI, G τ = 0 := by
    filter_upwards [isOpen_halfSpaceSet.mem_nhds hτI_mem,
      ((rmExtCoords_analyticAt ep (Sum.inl (Sum.inl 0)) hτI_mem).continuousAt.eventually_ne hτI_ne)] with
      τ _ hτ0
    let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w)
    have hcoords : L_C.IsHomogeneousCoords (C_ext.point τ').left (rmExtNullCoords ep τ') := by
      dsimp only [L_C, rmExtBundle]
      rw [New.LineBundle.IsHomogeneousCoords.pull_iff, ← Over.comp_left, C_ext.point_comp_proj]
      exact rmExtNullCoordPoint_isHomogeneousCoords ep ιO τ'
    have hlands := (hcoords.landsIn_iff_isUnit (Sum.inl (Sum.inl 0))).mpr hτ0.isUnit
    have hev := hπ₀ hlands Q
    have hbase : CommRingCat.Hom.hom (Spec.preimage ((C_ext.point τ').left ≫ C_ext.scheme.hom)) =
        ιO := by
      rw [Over.w (C_ext.point τ')]
      change CommRingCat.Hom.hom (Spec.preimage (Spec.map (CommRingCat.ofHom ιO))) = ιO
      rw [Spec.preimage_map]; rfl
    rw [RingHom.mem_ker.mp hQ, ← map_zero π₀, hπ₀ hlands 0, map_zero, hbase,
      show (fun j ↦ L_C.transition (Sum.inl (Sum.inl 0)) j (.of ℂ) (C_ext.point τ').left) =
          fun j ↦ A_ℂ j τ * (A_ℂ (Sum.inl (Sum.inl 0)) τ)⁻¹ from funext fun j ↦ by
        simpa only [A_ℂ, Ring.inverse_eq_inv'] using hcoords.transition_eq_mul_inverse hτ0.isUnit j] at hev
    have hmul := congrArg (A_ℂ (Sum.inl (Sum.inl 0)) τ ^ Q.totalDegree * ·)
      (by simpa only [MvPolynomial.coe_eval₂Hom] using hev.symm :
        MvPolynomial.eval₂ ιO (fun j ↦ A_ℂ j τ * (A_ℂ (Sum.inl (Sum.inl 0)) τ)⁻¹) Q = 0)
    rw [mul_zero, clear_denom_eval₂_ext ιO (fun j ↦ A_ℂ j τ) _ _ (mul_inv_cancel₀ hτ0) Q] at hmul
    exact hmul
  have hG_zero : ∀ τ ∈ halfSpaceSet F, G τ = 0 :=
    hG_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isConnected_halfSpaceSet.isPreconnected hτI_mem hG_ev
  let Q_hom : FormalQSeries F (rmExtQLattice ep) O := ∑ s ∈ Q.support,
    FormalQSeries.constHom (Q.coeff s) * denom ^ (Q.totalDegree - s.sum fun _ k ↦ k) * ∏ j ∈ s.support, num j ^ s j
  have hQ_conv : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO Q_hom) 0 := by
    have hfn0 : (fun τ ↦ ∑ s ∈ Q.support, ιO (Q.coeff s) *
        rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ (Q.totalDegree - s.sum fun _ k ↦ k) *
        ∏ j ∈ s.support, rmExtNullCoords ep τ j ^ s j) = 0 := funext fun τ ↦ by
      have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
        funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
      simpa only [G, A_ℂ, hτ_eq, Pi.zero_apply] using hG_zero (fun w ↦ (τ w : ℂ)) (fun w ↦ (τ w).im_pos)
    simpa only [hfn0] using ext_qhom_isConvergent ιO ζ_aug hζ_aug ζ_ev hζ_ev ζ_sep hζ_sep Q
  have hQ0 : Q_hom = 0 := FormalQSeries.ext (funext fun ν ↦ hιO
    ((congrArg (fun f : FormalQSeries F _ ℂ ↦ f.coeff ν)
      (formalQSeries_eq_zero_of_isConvergentQSeries_zero hQ_conv)).trans (map_zero ιO).symm))
  let uinv : FormalQSeries F (rmExtQLattice ep) O :=
    ↑((isUnit_rmExtDenomQSeries ep ζ_aug ζ_ev ζ_sep).unit⁻¹)
  have huuinv : denom * uinv = 1 := (isUnit_rmExtDenomQSeries ep ζ_aug ζ_ev ζ_sep).mul_val_inv
  calc MvPolynomial.eval₂ FormalQSeries.constHom (fun j ↦ rmExtRatioQSeries ep j ζ_aug ζ_ev ζ_sep) Q
      = uinv ^ Q.totalDegree * (denom ^ Q.totalDegree *
          MvPolynomial.eval₂ FormalQSeries.constHom (fun j ↦ num j * uinv) Q) := by
        rw [← mul_assoc, ← mul_pow, mul_comm uinv denom, huuinv, one_pow, one_mul]; rfl
    _ = 0 := by rw [(clear_denom_eval₂_ext FormalQSeries.constHom num denom uinv huuinv Q).trans hQ0, mul_zero]

/-- Cusp chart homomorphism `Γ(C_ext, V₀) →+* FormalRingQ0 (rmExtQLattice ep) (rmExtCuspUnitSubgroup ep) O`. -/
def rmExtNullChartToFormalRingQ0 {ep : ExtParams P 𝔫 cl} {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (hιO : Function.Injective ιO) (ζ_aug : Oˣ)
    (hζ_aug : ιO ζ_aug = zetaLevelComplex (P.t cl) ep.e 1 ep.r')
    (ζ_ev : Oˣ) (hζ_ev : ιO ζ_ev = zetaEvenComplex ep)
    (ζ_sep : Oˣ) (hζ_sep : ιO ζ_sep = zetaSepComplex ep) (C_ext : RMExtNullClosure ep ιO) :
    Γ(C_ext.scheme.left, (rmExtBundle C_ext).opens (Sum.inl (Sum.inl 0))) →+*
      FormalRingQ0 (rmExtQLattice ep) (rmExtCuspUnitSubgroup ep)
        (rmExtCuspUnitSubgroup_le_totPos ep) O :=
  let : Finite (ExtIndex ep) := ep.instFiniteExt
  let hch := Classical.choose_spec ((isProjEmbedding_rmExtBundle C_ext).exists_affine_chart (Sum.inl (Sum.inl 0)))
  let π₀ := Classical.choose hch; let hπ₀ := Classical.choose_spec hch
  have hζ_aM : ζ_aug ^ Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) = 1 := Units.ext <| hιO <| by
    rw [Units.val_pow_eq_pow_val, map_pow, hζ_aug, Units.val_one, map_one]; dsimp [zetaLevelComplex]
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.card_pos).ne'),
      Complex.exp_two_pi_mul_I]
  have hζ_eM : ζ_ev ^ extEvenPhaseOrder ep = 1 := Units.ext <| hιO <| by
    rw [Units.val_pow_eq_pow_val, map_pow, hζ_ev, Units.val_one, map_one]; dsimp [zetaEvenComplex]
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (extEvenPhaseOrder_ne_zero ep)),
      Complex.exp_two_pi_mul_I]
  have hζ_sM : ζ_sep ^ extSepPhaseOrder ep = 1 := Units.ext <| hιO <| by
    rw [Units.val_pow_eq_pow_val, map_pow, hζ_sep, Units.val_one, map_one]; dsimp [zetaSepComplex]
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (extSepPhaseOrder_ne_zero ep)),
      Complex.exp_two_pi_mul_I]
  (affineChartQSeriesHom π₀ hπ₀.1 (fun j ↦ rmExtRatioQSeries ep j ζ_aug ζ_ev ζ_sep)
    fun _ hQ ↦ eval₂_rmExtRatio_eq_zero_of_vanish hιO ζ_aug hζ_aug ζ_ev hζ_ev ζ_sep hζ_sep C_ext hπ₀.2.2 hQ).codRestrict _
    fun b ↦ by
      obtain ⟨Q, rfl⟩ := hπ₀.1 b; rw [affineChartQSeriesHom_apply]
      induction Q using MvPolynomial.induction_on with
      | C a => rw [MvPolynomial.eval₂_C]; exact constHom_mem_formalRingQ0 _ _ _ (a : O)
      | add _ _ hp hq => rw [MvPolynomial.eval₂_add]; exact Subring.add_mem _ hp hq
      | mul_X _ j hp => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
                        exact Subring.mul_mem _ hp (rmExtRatioQSeries_mem_formalRingQ0 ep j hζ_aM hζ_eM hζ_sM)

theorem rmExtNullChartToFormalRingQ0_injective {ep : ExtParams P 𝔫 cl} {O : Type} [CommRing O]
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ_aug : Oˣ) (hζ_aug : ιO ζ_aug = zetaLevelComplex (P.t cl) ep.e 1 ep.r')
    (ζ_ev : Oˣ) (hζ_ev : ιO ζ_ev = zetaEvenComplex ep)
    (ζ_sep : Oˣ) (hζ_sep : ιO ζ_sep = zetaSepComplex ep) (C_ext : RMExtNullClosure ep ιO) :
    Function.Injective (rmExtNullChartToFormalRingQ0 hιO ζ_aug hζ_aug ζ_ev hζ_ev ζ_sep hζ_sep C_ext) := by
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  rw [injective_iff_map_eq_zero]; intro b hb
  let L_C := rmExtBundle C_ext; let V₀ := L_C.opens (Sum.inl (Sum.inl 0))
  have hex := (isProjEmbedding_rmExtBundle C_ext).exists_affine_chart (Sum.inl (Sum.inl 0))
  let hU : IsAffineOpen V₀ := Classical.choose hex
  let hch := Classical.choose_spec hex; let π₀ := Classical.choose hch; let hπ₀ := Classical.choose_spec hch
  obtain ⟨Q, rfl⟩ := hπ₀.1 b
  have hQ_eval : MvPolynomial.eval₂ FormalQSeries.constHom (fun j ↦ rmExtRatioQSeries ep j ζ_aug ζ_ev ζ_sep) Q = 0 := by
    have hb' := congrArg (fun x : FormalRingQ0 _ _ _ O ↦ x.1) hb
    change affineChartQSeriesHom π₀ hπ₀.1 _ _ (π₀ Q) = 0 at hb'; rwa [affineChartQSeriesHom_apply] at hb'
  let num := fun j ↦ rmExtCoordQSeries ep j ζ_aug ζ_ev ζ_sep; let denom := rmExtDenomQSeries ep ζ_aug ζ_ev ζ_sep
  let uinv : FormalQSeries F (rmExtQLattice ep) O := ↑((isUnit_rmExtDenomQSeries ep ζ_aug ζ_ev ζ_sep).unit⁻¹)
  let Q_hom : FormalQSeries F (rmExtQLattice ep) O := ∑ s ∈ Q.support,
    FormalQSeries.constHom (Q.coeff s) * denom ^ (Q.totalDegree - s.sum fun _ k ↦ k) * ∏ j ∈ s.support, num j ^ s j
  have hQ_hom_zero : Q_hom = 0 := by
    dsimp only [Q_hom]
    have hQ' : MvPolynomial.eval₂ FormalQSeries.constHom (fun i ↦ num i * uinv) Q = 0 := hQ_eval
    rw [← clear_denom_eval₂_ext FormalQSeries.constHom num denom uinv
      (isUnit_rmExtDenomQSeries ep ζ_aug ζ_ev ζ_sep).mul_val_inv Q, hQ', mul_zero]
  have hsum := ext_qhom_isConvergent ιO ζ_aug hζ_aug ζ_ev hζ_ev ζ_sep hζ_sep Q
  have hFval_zero (τ : HilbertHalfSpace F) : ∑ s ∈ Q.support, ιO (Q.coeff s) *
      rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ (Q.totalDegree - s.sum fun _ k ↦ k) *
      ∏ j ∈ s.support, rmExtNullCoords ep τ j ^ s j = 0 := by
    have hq0 : TateCuspData.mapFormalQSeries ιO Q_hom = 0 := by rw [hQ_hom_zero, map_zero]
    have hs1 : HasSum (fun ν : PosSupport (rmExtQLattice ep) ↦
        (0 : FormalQSeries F (rmExtQLattice ep) ℂ).coeff ν * eF ν.1 τ)
        (∑ s ∈ Q.support, ιO (Q.coeff s) *
          rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ (Q.totalDegree - s.sum fun _ k ↦ k) *
          ∏ j ∈ s.support, rmExtNullCoords ep τ j ^ s j) := by
      have h2 := (hsum τ).2
      change HasSum (fun ν : PosSupport (rmExtQLattice ep) ↦
        (TateCuspData.mapFormalQSeries ιO Q_hom).coeff ν * eF ν.1 τ) _ at h2
      rwa [hq0] at h2
    exact hs1.unique (hasSum_zero.congr_fun fun ν ↦
      show (0 : FormalQSeries F (rmExtQLattice ep) ℂ).coeff ν * eF ν.1 τ = 0 from
        zero_mul (eF ν.1 τ))
  have hagree (τ : HilbertHalfSpace F) (hlands : New.LandsIn (C_ext.point τ).left V₀) :
      New.PointFn.ofSection (π₀ Q) (CommRingCat.of ℂ) (C_ext.point τ).left =
        New.PointFn.ofSection (0 : Γ(C_ext.scheme.left, V₀)) (CommRingCat.of ℂ) (C_ext.point τ).left := by
    have hcoords : L_C.IsHomogeneousCoords (C_ext.point τ).left (rmExtNullCoords ep τ) := by
      dsimp only [L_C, rmExtBundle]
      rw [New.LineBundle.IsHomogeneousCoords.pull_iff, ← Over.comp_left, C_ext.point_comp_proj]
      exact rmExtNullCoordPoint_isHomogeneousCoords ep ιO τ
    have hunit0 := (hcoords.landsIn_iff_isUnit (Sum.inl (Sum.inl 0))).mp hlands
    have hbase : CommRingCat.Hom.hom (Spec.preimage ((C_ext.point τ).left ≫ C_ext.scheme.hom)) = ιO := by
      rw [Over.w (C_ext.point τ)]
      change CommRingCat.Hom.hom (Spec.preimage (Spec.map (CommRingCat.ofHom ιO))) = ιO
      rw [Spec.preimage_map]; rfl
    have hev := hπ₀.2.2 hlands Q
    have htrans : (fun j ↦ (rmExtBundle C_ext).transition (Sum.inl (Sum.inl 0)) j (.of ℂ) (C_ext.point τ).left) =
        fun j ↦ rmExtNullCoords ep τ j * (rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)))⁻¹ :=
      funext fun j ↦ by simpa only [Ring.inverse_eq_inv'] using hcoords.transition_eq_mul_inverse hunit0 j
    rw [hev, hbase, htrans,
      show New.PointFn.ofSection (0 : Γ(C_ext.scheme.left, V₀)) (.of ℂ) (C_ext.point τ).left = 0 by
        rw [← map_zero π₀, hπ₀.2.2 hlands 0, map_zero]]
    refine mul_left_cancel₀ (pow_ne_zero Q.totalDegree hunit0.ne_zero) ?_; rw [mul_zero]
    change rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ Q.totalDegree *
      MvPolynomial.eval₂ ιO (fun j ↦ rmExtNullCoords ep τ j *
        (rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)))⁻¹) Q = 0
    rw [clear_denom_eval₂_ext ιO (rmExtNullCoords ep τ) _ _ (mul_inv_cancel₀ hunit0.ne_zero) Q]
    exact hFval_zero τ
  have h_ext := C_ext.isSeparatingFamily.pointFn_ext
    (New.PointFn.isRegularOn_ofSection (π₀ Q))
    (New.PointFn.isRegularOn_ofSection (0 : Γ(C_ext.scheme.left, V₀)))
    hagree Γ(C_ext.scheme.left, V₀) hU.fromSpec (New.landsIn_fromSpec hU (𝟙 _))
  rwa [← Category.id_comp hU.fromSpec, ← Spec.map_id,
    New.PointFn.ofSection_map_fromSpec, New.PointFn.ofSection_map_fromSpec] at h_ext

theorem rmExtNullChartToFormalRingQ0_base {ep : ExtParams P 𝔫 cl} {O : Type} [CommRing O]
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ_aug : Oˣ) (hζ_aug : ιO ζ_aug = zetaLevelComplex (P.t cl) ep.e 1 ep.r')
    (ζ_ev : Oˣ) (hζ_ev : ιO ζ_ev = zetaEvenComplex ep)
    (ζ_sep : Oˣ) (hζ_sep : ιO ζ_sep = zetaSepComplex ep) (C_ext : RMExtNullClosure ep ιO) (o : O) :
    rmExtNullChartToFormalRingQ0 hιO ζ_aug hζ_aug ζ_ev hζ_ev ζ_sep hζ_sep C_ext
        (C_ext.scheme.hom.appLE ⊤ ((rmExtBundle C_ext).opens (Sum.inl (Sum.inl 0))) le_top
          ((Scheme.ΓSpecIso (.of O)).inv o)) =
      ⟨FormalQSeries.constHom o, constHom_mem_formalRingQ0 _ _ _ o⟩ := by
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  let V₀ := (rmExtBundle C_ext).opens (Sum.inl (Sum.inl 0))
  have hex := (isProjEmbedding_rmExtBundle C_ext).exists_affine_chart (Sum.inl (Sum.inl 0))
  let hU : IsAffineOpen V₀ := Classical.choose hex
  let hch := Classical.choose_spec hex; let π₀ := Classical.choose hch; let hπ₀ := Classical.choose_spec hch
  have hspec : Spec.map (CommRingCat.ofHom (π₀.comp MvPolynomial.C)) =
      Spec.map ((Scheme.ΓSpecIso (.of O)).inv ≫ C_ext.scheme.hom.appLE ⊤ V₀ le_top) := by
    change New.specMap (π₀.comp MvPolynomial.C) = _; rw [hπ₀.2.1]
    have hcomp := (isAffineOpen_top (Spec (.of O))).SpecMap_appLE_fromSpec C_ext.scheme.hom hU le_top
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at hcomp; exact hcomp.symm
  have hsec : π₀ (MvPolynomial.C o) =
      C_ext.scheme.hom.appLE ⊤ V₀ le_top ((Scheme.ΓSpecIso (.of O)).inv o) :=
    congrArg (fun φ : CommRingCat.of O ⟶ Γ(C_ext.scheme.left, V₀) ↦ φ o) (Spec.map_inj.mp hspec)
  rw [← hsec]; refine Subtype.ext ?_
  change affineChartQSeriesHom π₀ hπ₀.1 _ _ (π₀ (MvPolynomial.C o)) = _
  rw [affineChartQSeriesHom_apply, MvPolynomial.eval₂_C]

end ExtCuspChartHom

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
