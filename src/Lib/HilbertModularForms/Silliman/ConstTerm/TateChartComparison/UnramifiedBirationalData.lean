module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.TwoTorsionAnalytic
public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonGlobalSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedBirationalOpen
import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartIso
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedBirational
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Birational Open Locus & Holomorphic Detector for `finiteToAbelianOfRmMinCompactAug`

Constructs `BirationalFiniteToAbelianData U c`: an affine open `W_ab ⊆ (U.G.X c).U_ab`
over an affine basic open `W_lo ⊆ rmAugCuspLocusCompl (U.G.C0_aug c)` on which
`finiteToAbelianOfRmMinCompactAug` restricts to an isomorphism, together with a global
holomorphic function `H_bir` on `halfSpaceSet F` nonzero at `τ₀` whose nonvanishing implies
`(U.G.X c).ηU τ` lands in `W_ab`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsLocalRing Limits NumberField
  NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover New New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section BirationalData

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma clear_denom_eval₂_bir {σ R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a : σ → S) (u uinv : S) (hu : u * uinv = 1) (Q : MvPolynomial σ R) :
    u ^ Q.totalDegree * MvPolynomial.eval₂ φ (fun i ↦ a i * uinv) Q =
      ∑ s ∈ Q.support, φ (Q.coeff s) * u ^ (Q.totalDegree - s.sum fun _ k ↦ k) *
        ∏ i ∈ s.support, a i ^ s i := by
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hpow : u ^ Q.totalDegree =
      u ^ (Q.totalDegree - s.sum fun _ k ↦ k) * ∏ i ∈ s.support, u ^ s i := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
    congr 1; exact (Nat.sub_add_cancel (MvPolynomial.le_totalDegree hs)).symm
  change u ^ Q.totalDegree * (φ (Q.coeff s) * ∏ i ∈ s.support, (a i * uinv) ^ s i) = _
  rw [hpow]
  calc u ^ (Q.totalDegree - s.sum fun _ k ↦ k) * (∏ i ∈ s.support, u ^ s i) *
        (φ (Q.coeff s) * ∏ i ∈ s.support, (a i * uinv) ^ s i)
      = φ (Q.coeff s) * u ^ (Q.totalDegree - s.sum fun _ k ↦ k) *
          ∏ i ∈ s.support, (u ^ s i * (a i * uinv) ^ s i) := by rw [Finset.prod_mul_distrib]; ring
    _ = _ := by
        congr 1; exact Finset.prod_congr rfl fun i _ ↦ by
          rw [mul_pow, mul_left_comm, ← mul_pow, hu, one_pow, mul_one]

/-- Birational open locus `W_ab ⊆ X.U_ab` over `W_lo ⊆ rmAugCuspLocusCompl C0` where
`finiteToAbelianOfRmMinCompactAug` is an isomorphism, with holomorphic detector `H_bir`. -/
structure BirationalFiniteToAbelianData (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) where
  W_lo : (U.G.C0_aug c).scheme.left.Opens
  hW_lo_aff : IsAffineOpen W_lo
  hW_lo_le : W_lo ≤ rmAugCuspLocusCompl (U.G.C0_aug c)
  W_ab : (U.G.X c).U_ab.toScheme.Opens
  hW_ab_eq : W_ab = rmAugNullMapToC0 (U.G.X c) (U.G.C0_aug c) ⁻¹ᵁ W_lo
  hW_ab_aff : IsAffineOpen W_ab
  hW_ab_iso :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
    let p_aug := finiteToAbelianOfRmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)
    IsIso (p_aug.resLE W_ab (p_aug ⁻¹ᵁ W_ab) le_rfl)
  H_bir : (InfinitePlace F → ℂ) → ℂ
  hH_an : AnalyticOnNhd ℂ H_bir (halfSpaceSet F)
  hH_τ₀ : H_bir (fun w ↦ ((U.G.X c).τ₀ w : ℂ)) ≠ 0
  hH_lands : ∀ τ : HilbertHalfSpace F,
    H_bir (fun w ↦ (τ w : ℂ)) ≠ 0 → New.LandsIn ((U.G.X c).ηU τ) W_ab

private lemma resLE_appTop_topIso_inv_bir {X Y : Scheme.{0}} (g : X ⟶ Y)
    (W : Y.Opens) (W' : X.Opens) (hle : W' ≤ g ⁻¹ᵁ W) (s : Γ(Y, W)) :
    (g.resLE W W' hle).appTop (W.topIso.inv s) =
      W'.topIso.inv (X.presheaf.map (homOfLE hle).op ((g.app W).hom s)) := by
  have hL : Y.presheaf.map (eqToHom (Scheme.Opens.ι_image_top W)).op ≫
      g.appLE (W.ι ''ᵁ ⊤) (W'.ι ''ᵁ (g.resLE W W' hle ⁻¹ᵁ ⊤)) (by simp [hle]) =
      g.app W ≫ X.presheaf.map (homOfLE hle).op ≫
        X.presheaf.map (eqToHom (by simp : W'.ι ''ᵁ (g.resLE W W' hle ⁻¹ᵁ ⊤) = W')).op := by
    dsimp only [Scheme.Hom.appLE]
    rw [← Category.assoc, g.naturality (eqToHom (Scheme.Opens.ι_image_top W)).op, Category.assoc]
    congr 1; rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]; rfl
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.resLE_appLE]
  simp only [Scheme.Opens.topIso_inv]
  erw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Category.assoc]
  exact ConcreteCategory.congr_hom hL s

lemma exists_birational_open_finiteToAbelian (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    Nonempty (BirationalFiniteToAbelianData U c) := by
  let X := U.G.X c; let C_aug := U.G.C_aug c; let C0 := U.G.C0_aug c; let hA3 := U.G.hA3 c
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let : Finite (RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1)) := Fintype.finite (U.G.instFin1 c)
  let : Finite (RMLevelIndex (P.t c) (U.G.e c) (U.G.r c ^ U.G.i c * (U.G.r c * U.G.r c * 1))) := Fintype.finite (U.G.instFin2 c)
  have hr1_c : 1 < U.G.r c := by have := U.G.hr3 c; omega
  let L_C0 := rmAugC0Bundle C0
  let hnz := exists_rmLevelThetaCoord_apply_ne_zero (P.t c) (U.G.he c) odd_one (U.G.hr c) X.τ₀ hr1_c 0
  let j₀ : RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1) ⊕ Unit := Sum.inl hnz.choose
  have hj₀_ne : rmAugNullCoords (P.t c) (U.G.e c) 1 (U.G.r c) X.τ₀ j₀ ≠ 0 :=
    pow_ne_zero _ hnz.choose_spec
  let V₀ : C0.scheme.left.Opens := L_C0.opens j₀
  obtain ⟨hV₀, π₀, hπ₀_surj, -, hπ₀_eval⟩ := (isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart j₀
  let p₀ : C0.scheme.left := (C0.point X.τ₀).left (closedPoint ℂ)
  have hcoords_τ₀ : L_C0.IsHomogeneousCoords (C0.point X.τ₀).left
      (rmAugNullCoords (P.t c) (U.G.e c) 1 (U.G.r c) X.τ₀) := by
    dsimp only [L_C0, rmAugC0Bundle]
    rw [New.LineBundle.IsHomogeneousCoords.pull_iff, ← Over.comp_left, C0.point_comp_proj]
    exact rmAugNullCoordPoint_isHomogeneousCoords (P.t c) (U.G.he c) odd_one (U.G.hr c)
      hr1_c U.G.ιO X.τ₀
  have hp₀_lands_V₀ : New.LandsIn (C0.point X.τ₀).left V₀ :=
    (hcoords_τ₀.landsIn_iff_isUnit j₀).mpr hj₀_ne.isUnit
  have hp₀_V₀ : p₀ ∈ V₀ := hp₀_lands_V₀ (Set.mem_univ (closedPoint ℂ))
  have hp₀_eq : p₀ = rmAugNullMapToC0 X C0 ((X.ηU X.τ₀) (closedPoint ℂ)) := by
    dsimp only [p₀]; rw [← rmAugNullMapToC0_comp_ηU X C0 X.τ₀]; rfl
  have hp₀_compl : p₀ ∈ rmAugCuspLocusCompl C0 := by
    rw [hp₀_eq]
    exact fun hmem ↦ rmAugNullMap_disjoint_rmAugCuspCharLocus X ((X.ηU X.τ₀) (closedPoint ℂ))
      (by simpa [rmAugCuspLocus, ← Scheme.Hom.comp_apply, rmAugNullMapToC0_comp_proj] using hmem)
  obtain ⟨a_loc, ha_loc_le, hp₀_a⟩ :=
    hV₀.exists_basicOpen_le (V := V₀ ⊓ rmAugCuspLocusCompl C0) ⟨p₀, hp₀_V₀, hp₀_compl⟩ hp₀_V₀
  let V_loc := C0.scheme.left.basicOpen a_loc
  have hV_loc_aff : IsAffineOpen V_loc := hV₀.basicOpen a_loc
  have hV_loc_compl : V_loc ≤ rmAugCuspLocusCompl C0 := ha_loc_le.trans inf_le_right
  have hW_loc_ne : Nonempty (rmAugNullMapToC0 X C0 ⁻¹ᵁ V_loc) :=
    ⟨⟨(X.ηU X.τ₀) (closedPoint ℂ), by
      change rmAugNullMapToC0 X C0 ((X.ηU X.τ₀) (closedPoint ℂ)) ∈ V_loc
      simpa [← hp₀_eq] using hp₀_a⟩⟩
  obtain ⟨hp_inj, d_W, hd_W_ne, hd_W_clear⟩ :=
    exists_clear_denom_W_loc U c hV_loc_aff hV_loc_compl hW_loc_ne
  let W_loc_ab := rmAugNullMapToC0 X C0 ⁻¹ᵁ V_loc
  have hfin_q := isFinite_nullMap_resLE U c hV_loc_aff hV_loc_compl
  let q_lo := (rmAugNullMapToC0 X C0).resLE V_loc W_loc_ab le_rfl
  have : IsFinite q_lo := hfin_q.2
  have : IsAffine V_loc.toScheme := hV_loc_aff
  have hq_int : q_lo.appTop.hom.IsIntegral := by
    let _ : Algebra Γ(V_loc.toScheme, ⊤) Γ(W_loc_ab.toScheme, ⊤) := q_lo.appTop.hom.toAlgebra
    have : Module.Finite Γ(V_loc.toScheme, ⊤) Γ(W_loc_ab.toScheme, ⊤) := q_lo.finite_appTop
    have : Algebra.IsIntegral Γ(V_loc.toScheme, ⊤) Γ(W_loc_ab.toScheme, ⊤) := inferInstance
    exact Algebra.IsIntegral.isIntegral
  have : IrreducibleSpace C0.scheme.left := by
    have h_sub : Subsingleton (Over.mk (Spec.map (CommRingCat.ofHom U.G.ιO))).left :=
      inferInstanceAs (Subsingleton (Spec (.of ℂ)))
    have h_rng : Set.range (C0.point X.τ₀).left = {p₀} := by
      ext z
      refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hz ↦ ⟨closedPoint ℂ, hz.symm⟩⟩
      have hy_eq : y = closedPoint ℂ := @Subsingleton.elim _ h_sub y (closedPoint ℂ)
      rw [← hy, hy_eq]; rfl
    have h_clo : closure {p₀} = Set.univ := by
      rw [← h_rng]; exact (denseRange_C0_point_τ₀ U c).closure_range
    exact {
      isPreirreducible_univ := by
        simpa [h_clo] using (isIrreducible_singleton (x := p₀)).closure.isPreirreducible
      toNonempty := ⟨p₀⟩ }
  have : IsReduced C0.scheme.left := C0.isSeparatingFamily.1
  have : AlgebraicGeometry.IsIntegral C0.scheme.left :=
    isIntegral_of_irreducibleSpace_of_isReduced C0.scheme.left
  have : AlgebraicGeometry.IsIntegral X.U_ab.toScheme := isIntegral_rmUab U c
  have : Nonempty V_loc := ⟨⟨p₀, hp₀_a⟩⟩
  have : AlgebraicGeometry.IsIntegral V_loc.toScheme := isIntegral_of_isOpenImmersion V_loc.ι
  have : Nonempty W_loc_ab := hW_loc_ne
  have : AlgebraicGeometry.IsIntegral W_loc_ab.toScheme :=
    isIntegral_of_isOpenImmersion W_loc_ab.ι
  have : IsDomain Γ(V_loc.toScheme, ⊤) := inferInstance
  have : IsDomain Γ(W_loc_ab.toScheme, ⊤) := inferInstance
  have : IsDomain Γ(C0.scheme.left, V_loc) :=
    V_loc.topIso.symm.commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  have : IsDomain Γ(X.U_ab.toScheme, W_loc_ab) :=
    W_loc_ab.topIso.symm.commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  let d_W_top : Γ(W_loc_ab.toScheme, ⊤) := W_loc_ab.topIso.inv.hom d_W
  have hd_W_top_ne : d_W_top ≠ 0 := fun h0 ↦ hd_W_ne
    ((W_loc_ab.topIso.symm.commRingCatIsoToRingEquiv.map_eq_zero_iff).mp h0)
  obtain ⟨d_lo_top, hd_lo_top_ne, m_W_top, hm_W_top⟩ :=
    exists_nonzero_mul_mem_range_of_integral q_lo.appTop.hom hq_int hd_W_top_ne
  let d_lo : Γ(C0.scheme.left, V_loc) := V_loc.topIso.hom.hom d_lo_top
  have hd_lo_ne : d_lo ≠ 0 := fun h0 ↦ hd_lo_top_ne
    ((V_loc.topIso.commRingCatIsoToRingEquiv.map_eq_zero_iff).mp h0)
  let m_W : Γ(X.U_ab.toScheme, W_loc_ab) := W_loc_ab.topIso.hom.hom m_W_top
  have hm_W : ((rmAugNullMapToC0 X C0).app V_loc).hom d_lo = d_W * m_W := by
    have hinv_dl : V_loc.topIso.inv.hom d_lo = d_lo_top :=
      V_loc.topIso.commRingCatIsoToRingEquiv.symm_apply_apply d_lo_top
    have hres := resLE_appTop_topIso_inv_bir (rmAugNullMapToC0 X C0) V_loc W_loc_ab le_rfl d_lo
    rw [hinv_dl, hm_W_top] at hres
    have h1 : W_loc_ab.topIso.hom.hom (d_W_top * m_W_top) = d_W * m_W := by
      rw [map_mul]; exact congrArg₂ (· * ·)
        (W_loc_ab.topIso.commRingCatIsoToRingEquiv.apply_symm_apply d_W) rfl
    have h2 : W_loc_ab.topIso.hom.hom (W_loc_ab.topIso.inv.hom
        ((X.U_ab.toScheme.presheaf.map (homOfLE le_rfl).op).hom
          (((rmAugNullMapToC0 X C0).app V_loc).hom d_lo))) =
        ((rmAugNullMapToC0 X C0).app V_loc).hom d_lo := by
      change (W_loc_ab.topIso.inv ≫ W_loc_ab.topIso.hom).hom
        ((X.U_ab.toScheme.presheaf.map (𝟙 _)).hom (((rmAugNullMapToC0 X C0).app V_loc).hom d_lo)) = _
      rw [Iso.inv_hom_id, CategoryTheory.Functor.map_id]; rfl
    exact h2.symm.trans ((congrArg W_loc_ab.topIso.hom.hom hres).symm.trans h1)
  let resV : Γ(C0.scheme.left, V₀) →+* Γ(C0.scheme.left, V_loc) :=
    (C0.scheme.left.presheaf.map (homOfLE (C0.scheme.left.basicOpen_le a_loc)).op).hom
  let _ : Algebra Γ(C0.scheme.left, V₀) Γ(C0.scheme.left, V_loc) := resV.toAlgebra
  have hloc_V₀ : IsLocalization.Away a_loc Γ(C0.scheme.left, V_loc) :=
    hV₀.isLocalization_basicOpen a_loc
  obtain ⟨⟨f_top, s_a⟩, hfs⟩ :=
    @IsLocalization.surj _ _ (Submonoid.powers a_loc) Γ(C0.scheme.left, V_loc) _ _ hloc_V₀ d_lo
  obtain ⟨k_a, hk_a⟩ := s_a.2
  dsimp only at hk_a
  have hd_lo_mul : d_lo * resV (a_loc ^ k_a) = resV f_top := by
    change d_lo * algebraMap Γ(C0.scheme.left, (rmAugC0Bundle C0).opens j₀) Γ(C0.scheme.left, V_loc)
      (a_loc ^ k_a) = _
    rw [hk_a]; exact hfs
  let f_bir : Γ(C0.scheme.left, V₀) := f_top * a_loc
  have hf_bir_res : resV f_bir = d_lo * resV (a_loc ^ (k_a + 1)) := by
    calc resV f_bir = resV f_top * resV a_loc := map_mul resV f_top a_loc
      _ = (d_lo * resV (a_loc ^ k_a)) * resV a_loc := by rw [hd_lo_mul]
      _ = d_lo * (resV (a_loc ^ k_a) * resV a_loc) := mul_assoc _ _ _
      _ = d_lo * resV (a_loc ^ (k_a + 1)) := by rw [← map_mul, ← pow_succ]
  have ha_unit : IsUnit (resV a_loc) :=
    @IsLocalization.map_units _ _ (Submonoid.powers a_loc) Γ(C0.scheme.left, V_loc) _ _ hloc_V₀
      ⟨a_loc, Submonoid.mem_powers a_loc⟩
  have hf_bir_V_ne : resV f_bir ≠ 0 := by
    rw [hf_bir_res]
    exact mul_ne_zero hd_lo_ne (by rw [map_pow]; exact (ha_unit.pow _).ne_zero)
  let W_lo : C0.scheme.left.Opens := C0.scheme.left.basicOpen f_bir
  have hW_lo_le_V : W_lo ≤ V_loc := by
    change C0.scheme.left.basicOpen (f_top * a_loc) ≤ C0.scheme.left.basicOpen a_loc
    rw [C0.scheme.left.basicOpen_mul]; exact inf_le_right
  have hW_lo_aff : IsAffineOpen W_lo := hV₀.basicOpen f_bir
  have hW_lo_le : W_lo ≤ rmAugCuspLocusCompl C0 := hW_lo_le_V.trans hV_loc_compl
  let W_ab : X.U_ab.toScheme.Opens := rmAugNullMapToC0 X C0 ⁻¹ᵁ W_lo
  have hW_ab_aff : IsAffineOpen W_ab := (isFinite_nullMap_resLE U c hW_lo_aff hW_lo_le).1
  let d_ab : Γ(X.U_ab.toScheme, W_loc_ab) := ((rmAugNullMapToC0 X C0).app V_loc).hom (resV f_bir)
  have hd_ab_mul : d_ab =
      d_W * (m_W * ((rmAugNullMapToC0 X C0).app V_loc).hom (resV (a_loc ^ (k_a + 1)))) := by
    have h1 : d_ab = ((rmAugNullMapToC0 X C0).app V_loc).hom d_lo *
        ((rmAugNullMapToC0 X C0).app V_loc).hom (resV (a_loc ^ (k_a + 1))) := by
      dsimp only [d_ab]; rw [hf_bir_res, map_mul]
    rw [hm_W] at h1; exact h1.trans (mul_assoc _ _ _)
  let p_aug := finiteToAbelianOfRmMinCompactAug X C_aug hA3
  have : AlgebraicGeometry.IsIntegral (augMinCompactOpen X C_aug).toScheme :=
    isIntegral_augMinCompactOpen U c
  have : IsFinite p_aug := isFinite_finiteToAbelianOfRmMinCompactAug X C_aug hA3
  have hdom_null : IsDominant (rmAugNullMapToC0 X C0) := isDominant_rmAugNullMapToC0 U c
  have : Nonempty (rmAugNullMapToC0 X C0 ⁻¹ᵁ V_loc) := hW_loc_ne
  have hnull_inj : Function.Injective ((rmAugNullMapToC0 X C0).app V_loc).hom :=
    app_injective_of_isDominant _ _
  have hd_ab_ne : d_ab ≠ 0 := fun h0 ↦ hf_bir_V_ne (hnull_inj (h0.trans (map_zero _).symm))
  have hd_ab_clear : ∀ y : Γ((augMinCompactOpen X C_aug).toScheme, p_aug ⁻¹ᵁ W_loc_ab),
      ∃ r : Γ(X.U_ab.toScheme, W_loc_ab), (p_aug.app W_loc_ab).hom d_ab * y =
        (p_aug.app W_loc_ab).hom r := fun y ↦ by
    obtain ⟨r₀, hr₀⟩ := hd_W_clear y
    change (p_aug.app W_loc_ab).hom d_W * y = (p_aug.app W_loc_ab).hom r₀ at hr₀
    let c₀ := m_W * ((rmAugNullMapToC0 X C0).app V_loc).hom (resV (a_loc ^ (k_a + 1)))
    refine ⟨c₀ * r₀, ?_⟩
    have hmul : (p_aug.app W_loc_ab).hom d_ab * y =
        (p_aug.app W_loc_ab).hom c₀ * ((p_aug.app W_loc_ab).hom d_W * y) := by
      rw [hd_ab_mul, map_mul, map_mul]; ring
    rw [hmul, hr₀, ← map_mul]
  have hiso_d_ab := isIso_resLE_basicOpen_of_clear p_aug hfin_q.1 hd_ab_ne hp_inj hd_ab_clear
  have hW_ab_eq_basic : W_ab = X.U_ab.toScheme.basicOpen d_ab := by
    have hV_inter : W_lo = V_loc ⊓ C0.scheme.left.basicOpen f_bir :=
      (inf_of_le_right hW_lo_le_V).symm
    have h_res_nat : d_ab = (X.U_ab.toScheme.presheaf.map
        (homOfLE ((rmAugNullMapToC0 X C0).preimage_mono (C0.scheme.left.basicOpen_le a_loc))).op).hom
        (((rmAugNullMapToC0 X C0).app V₀).hom f_bir) := by
      dsimp only [d_ab, resV]
      have hnat := ConcreteCategory.congr_hom
        ((rmAugNullMapToC0 X C0).toShHom.hom.c.naturality
          (homOfLE (C0.scheme.left.basicOpen_le a_loc)).op) f_bir
      exact hnat
    have h_pre_bir : rmAugNullMapToC0 X C0 ⁻¹ᵁ C0.scheme.left.basicOpen f_bir =
        X.U_ab.toScheme.basicOpen (((rmAugNullMapToC0 X C0).app V₀).hom f_bir) :=
      (rmAugNullMapToC0 X C0).preimage_basicOpen f_bir
    rw [show W_ab = rmAugNullMapToC0 X C0 ⁻¹ᵁ W_lo from rfl, hV_inter,
      Scheme.Hom.preimage_inf, h_pre_bir, h_res_nat, X.U_ab.toScheme.basicOpen_res]
  have hW_ab_iso : IsIso (p_aug.resLE W_ab (p_aug ⁻¹ᵁ W_ab) le_rfl) :=
    (show ∀ {A B : X.U_ab.toScheme.Opens}, A = B →
        (IsIso (p_aug.resLE A (p_aug ⁻¹ᵁ A) le_rfl) ↔
          IsIso (p_aug.resLE B (p_aug ⁻¹ᵁ B) le_rfl)) by
      rintro A _ rfl; rfl) hW_ab_eq_basic |>.mpr hiso_d_ab
  obtain ⟨Q, hQ⟩ := hπ₀_surj f_bir
  let A_ℂ (j) (τ : InfinitePlace F → ℂ) : ℂ :=
    rmAugNullCoords (P.t c) (U.G.e c) 1 (U.G.r c) (fun w ↦ UpperHalfPlane.ofComplex (τ w)) j
  let H_Q (τ : InfinitePlace F → ℂ) : ℂ :=
    ∑ s ∈ Q.support, U.G.ιO (Q.coeff s) * A_ℂ j₀ τ ^ (Q.totalDegree - s.sum fun _ k ↦ k) *
      ∏ j ∈ s.support, A_ℂ j τ ^ s j
  let H_bir (τ : InfinitePlace F → ℂ) : ℂ := A_ℂ j₀ τ * H_Q τ
  have hAn (j) (τ₀ : InfinitePlace F → ℂ) (hτ₀ : τ₀ ∈ halfSpaceSet F) : AnalyticAt ℂ (A_ℂ j) τ₀ := by
    rcases j with s | ⟨⟩
    · refine ((rmLevelThetaCoord_levelLift_scaled_analyticAt_tau (P.t c) (U.G.he c)
        odd_one.pos.ne' (U.G.r c * U.G.r c * 1) 0 s hτ₀).pow (4 * 2 ^ Module.finrank ℚ F)).congr
        (Filter.Eventually.of_forall fun τ ↦ ?_)
      simp [A_ℂ, rmAugNullCoords, rmLevelLift_zero, rmGaussFactor]
    · exact analyticAt_rmAugE0 (P.t c) (U.G.he c) odd_one (U.G.hr c) hτ₀
  have hH_an : AnalyticOnNhd ℂ H_bir (halfSpaceSet F) := fun τ₀ hτ₀ ↦ by
    have hHQ : AnalyticAt ℂ (∑ s ∈ Q.support, (fun τ ↦ U.G.ιO (Q.coeff s) *
        A_ℂ j₀ τ ^ (Q.totalDegree - s.sum fun _ k ↦ k)) *
        (∏ j ∈ s.support, fun τ ↦ A_ℂ j τ ^ s j)) τ₀ :=
      Finset.analyticAt_sum Q.support fun s _ ↦
        (analyticAt_const.mul ((hAn j₀ τ₀ hτ₀).pow _)).mul
          (Finset.analyticAt_prod s.support fun j _ ↦ (hAn j τ₀ hτ₀).pow _)
    exact (hAn j₀ τ₀ hτ₀).mul (hHQ.congr (Filter.Eventually.of_forall fun τ ↦ by simp [H_Q]))
  have hbase_eval (τ : HilbertHalfSpace F) :
      (Spec.preimage ((C0.point τ).left ≫ C0.scheme.hom)).hom = U.G.ιO := by
    rw [Over.w (C0.point τ)]
    change (Spec.preimage (Spec.map (CommRingCat.ofHom U.G.ιO))).hom = U.G.ιO
    simp
  have h_eval_τ (τ : HilbertHalfSpace F) (hτ_j₀ : rmAugNullCoords (P.t c) (U.G.e c) 1 (U.G.r c) τ j₀ ≠ 0) :
      let τ' : InfinitePlace F → ℂ := fun w ↦ (τ w : ℂ)
      New.LandsIn (C0.point τ).left V₀ ∧
        A_ℂ j₀ τ' ^ Q.totalDegree * ofSection f_bir (.of ℂ) (C0.point τ).left = H_Q τ' := by
    intro τ'
    have hcoords : L_C0.IsHomogeneousCoords (C0.point τ).left
        (rmAugNullCoords (P.t c) (U.G.e c) 1 (U.G.r c) τ) := by
      dsimp only [L_C0, rmAugC0Bundle]
      rw [New.LineBundle.IsHomogeneousCoords.pull_iff, ← Over.comp_left, C0.point_comp_proj]
      exact rmAugNullCoordPoint_isHomogeneousCoords (P.t c) (U.G.he c) odd_one (U.G.hr c)
        hr1_c U.G.ιO τ
    have hlands : New.LandsIn (C0.point τ).left V₀ :=
      (hcoords.landsIn_iff_isUnit j₀).mpr hτ_j₀.isUnit
    refine ⟨hlands, ?_⟩
    have hev := hπ₀_eval hlands Q
    rw [hQ, hbase_eval τ] at hev
    have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ' w)) = τ := funext fun w ↦
      UpperHalfPlane.ext (by simp [τ', UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos])
    have hA_eq (j) : A_ℂ j τ' = rmAugNullCoords (P.t c) (U.G.e c) 1 (U.G.r c) τ j := by
      dsimp only [A_ℂ]; rw [hτ_eq]
    have htrans : (fun j ↦ L_C0.transition j₀ j (.of ℂ) (C0.point τ).left) =
        fun j ↦ A_ℂ j τ' * (A_ℂ j₀ τ')⁻¹ := funext fun j ↦ by
      simpa only [hA_eq, Ring.inverse_eq_inv'] using hcoords.transition_eq_mul_inverse hτ_j₀.isUnit j
    rw [hev]
    change A_ℂ j₀ τ' ^ Q.totalDegree * MvPolynomial.eval₂ U.G.ιO
        (fun j ↦ L_C0.transition j₀ j (.of ℂ) (C0.point τ).left) Q = H_Q τ'
    rw [htrans]
    exact clear_denom_eval₂_bir U.G.ιO (fun j ↦ A_ℂ j τ') (A_ℂ j₀ τ') (A_ℂ j₀ τ')⁻¹
      (mul_inv_cancel₀ (by rw [hA_eq]; exact hτ_j₀)) Q
  have hH_τ₀ : H_bir (fun w ↦ (X.τ₀ w : ℂ)) ≠ 0 := by
    have hτ₀_eq : (fun w ↦ UpperHalfPlane.ofComplex ((X.τ₀ w : ℂ))) = X.τ₀ := funext fun w ↦
      UpperHalfPlane.ext (by simp [UpperHalfPlane.ofComplex_apply_of_im_pos (X.τ₀ w).im_pos])
    have hA₀ : A_ℂ j₀ (fun w ↦ (X.τ₀ w : ℂ)) ≠ 0 := by dsimp only [A_ℂ]; rw [hτ₀_eq]; exact hj₀_ne
    have hf_bir_ne : f_bir ≠ 0 := fun h0 ↦ hf_bir_V_ne (by rw [h0, map_zero])
    have : Nonempty V₀ := ⟨⟨p₀, hp₀_V₀⟩⟩
    have : AlgebraicGeometry.IsIntegral V₀.toScheme := isIntegral_of_isOpenImmersion V₀.ι
    have : IsDomain Γ(C0.scheme.left, V₀) :=
      V₀.topIso.symm.commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
    have hW_lo_ne : Nonempty W_lo := by
      by_contra hmt
      have hbot : W_lo = ⊥ := by ext z; exact ⟨fun hz ↦ hmt ⟨⟨z, hz⟩⟩, False.elim⟩
      have hsub : Subsingleton Γ(C0.scheme.left, W_lo) := by rw [hbot]; infer_instance
      let _ : Algebra Γ(C0.scheme.left, V₀) Γ(C0.scheme.left, W_lo) :=
        (C0.scheme.left.presheaf.map (homOfLE (C0.scheme.left.basicOpen_le f_bir)).op).hom.toAlgebra
      have hloc_W := hV₀.isLocalization_basicOpen f_bir
      have h0 : algebraMap Γ(C0.scheme.left, V₀) Γ(C0.scheme.left, W_lo) f_bir =
          algebraMap Γ(C0.scheme.left, V₀) Γ(C0.scheme.left, W_lo) 0 :=
        @Subsingleton.elim _ hsub _ _
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := (@IsLocalization.eq_iff_exists _ _ (Submonoid.powers f_bir)
        Γ(C0.scheme.left, W_lo) _ _ hloc_W).mp h0
      exact mul_ne_zero (pow_ne_zero k hf_bir_ne) hf_bir_ne (by simpa [mul_zero] using hk.symm)
    have hp₀_W_lo : p₀ ∈ W_lo := denseRange_C0_mem_open (denseRange_C0_point_τ₀ U c) hW_lo_ne
    have h_sub : Subsingleton (Over.mk (Spec.map (CommRingCat.ofHom U.G.ιO))).left :=
      inferInstanceAs (Subsingleton (Spec (.of ℂ)))
    have hlands_W_lo : New.LandsIn (C0.point X.τ₀).left W_lo := fun x _ ↦ by
      change (C0.point X.τ₀).left x ∈ W_lo
      rw [@Subsingleton.elim _ h_sub x (closedPoint ℂ)]; exact hp₀_W_lo
    have h_of_ne : ofSection f_bir (.of ℂ) (C0.point X.τ₀).left ≠ 0 :=
      ((New.PointFn.landsIn_basicOpen hp₀_lands_V₀ f_bir).mp hlands_W_lo).ne_zero
    have hHQ_ne : H_Q (fun w ↦ (X.τ₀ w : ℂ)) ≠ 0 := by
      rw [← (h_eval_τ X.τ₀ hj₀_ne).2]
      exact mul_ne_zero (pow_ne_zero _ hA₀) h_of_ne
    exact mul_ne_zero hA₀ hHQ_ne
  have hH_lands (τ : HilbertHalfSpace F) (hτ : H_bir (fun w ↦ (τ w : ℂ)) ≠ 0) :
      New.LandsIn (X.ηU τ) W_ab := by
    have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex ((τ w : ℂ))) = τ := funext fun w ↦
      UpperHalfPlane.ext (by simp [UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos])
    have hA_ne : A_ℂ j₀ (fun w ↦ (τ w : ℂ)) ≠ 0 := left_ne_zero_of_mul hτ
    have hj₀_τ : rmAugNullCoords (P.t c) (U.G.e c) 1 (U.G.r c) τ j₀ ≠ 0 := by
      simpa only [A_ℂ, hτ_eq] using hA_ne
    have hHQ_ne : H_Q (fun w ↦ (τ w : ℂ)) ≠ 0 := right_ne_zero_of_mul hτ
    obtain ⟨hlands_V₀, hev⟩ := h_eval_τ τ hj₀_τ
    have h_of_ne : ofSection f_bir (.of ℂ) (C0.point τ).left ≠ 0 := fun h0 ↦
      hHQ_ne (by rw [← hev, h0, mul_zero])
    have hlands_W_lo : New.LandsIn (C0.point τ).left W_lo :=
      (New.PointFn.landsIn_basicOpen hlands_V₀ f_bir).mpr h_of_ne.isUnit
    intro pt hpt
    have hmem : (C0.point τ).left pt ∈ W_lo := hlands_W_lo hpt
    change rmAugNullMapToC0 X C0 (X.ηU τ pt) ∈ W_lo
    rwa [← Scheme.Hom.comp_apply, rmAugNullMapToC0_comp_ηU]
  exact ⟨⟨W_lo, hW_lo_aff, hW_lo_le, W_ab, rfl, hW_ab_aff, hW_ab_iso, H_bir, hH_an, hH_τ₀, hH_lands⟩⟩

end BirationalData

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
