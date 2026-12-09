module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.FormalQExpMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeTheta.Unconditional
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdThetaLift
import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQNormal
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrStdCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdTensorHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.TameKoecherUnit
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherLocalCoord
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Unconditional Standard-`∞` Formal `q`-Expansion (`StdQExpDef`)

Defines on `mkTrueSetup P p 𝔫`:
1. `stdMinorCoord` and `stdMinorCoordY`: the local ratio `f_s` expressing `e_θ^{⊗ k}(p_ω^* s)` in
   terms of `(stdMinorSec)^{⊗ k}` on `stdMinorNvOpen`, transferred to `stdMinorNvOpenY ⊆ yOrbUnr`.
2. `stdRatioJacHi`, `stdThetaZeroHi`, `stdRawJacHi`: lifted Jacobian and `θ₀` series in
   `FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr`.
3. `exists_stdHodgeQExp_integral`: proves `q_frac(s) = (±1)^k * ratioJac^k * Φ(germ f_s')` is
   integral over (hence lies in) `FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr` via `exists_koecherUnit_std`,
   Hartogs extension `yOrbUnrAb_hartogs_bijective`, and local finiteness
   `yOrbUnrQExpO_mem_formalQSeries_of_tameW`.
4. `stdQExpHodgeLinear` and `stdQExpLinear : StdQExpLinear (mkTrueSetup P p 𝔫) 𝔫 pkgHT (stdM P p 𝔫)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Limits
  MonoidalCategory NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp

section IntegralityAndLinearMap

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Lifted `rmThetaRatioJacDet` at `stdVoronoiMinor` in `FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr`. -/
def stdRatioJacHi (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : FormalQSeries F (stdM P p 𝔫 c) (mkTrueSetup P p 𝔫).S.OUnr :=
  let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let q_c := orbitQOfClass 𝔫 c
  let c_q := stdClass 𝔫 c; let ref := yOrbUnrChartRefine U 𝔫 o (1, q_c)
  formalQSeriesOfLe ref.hM₀_le U.S.OUnr
    (formalQSeriesOfLe (rmThetaQLattice_le_rmLevelTorsionQLattice U c_q) U.S.OUnr
      (rmThetaRatioJacDet (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q)
        (stdVoronoiMinor U c_q) (stdZetaO U c_q)))

/-- Lifted `rmLevelThetaNullQSeries 0` in `FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr`. -/
def stdThetaZeroHi (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : FormalQSeries F (stdM P p 𝔫 c) (mkTrueSetup P p 𝔫).S.OUnr :=
  let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let q_c := orbitQOfClass 𝔫 c
  let c_q := stdClass 𝔫 c; let ref := yOrbUnrChartRefine U 𝔫 o (1, q_c)
  formalQSeriesOfLe ref.hM₀_le U.S.OUnr
    (formalQSeriesOfLe (rmThetaQLattice_le_rmLevelTorsionQLattice U c_q) U.S.OUnr
      (rmLevelThetaNullQSeries (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) 0 (stdZetaO U c_q)))

/-- Lifted `rmThetaRawJacDet` at `stdVoronoiMinor` in `FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr`. -/
def stdRawJacHi (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : FormalQSeries F (stdM P p 𝔫 c) (mkTrueSetup P p 𝔫).S.OUnr :=
  let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let q_c := orbitQOfClass 𝔫 c
  let c_q := stdClass 𝔫 c; let ref := yOrbUnrChartRefine U 𝔫 o (1, q_c)
  formalQSeriesOfLe ref.hM₀_le U.S.OUnr
    (formalQSeriesOfLe (rmThetaQLattice_le_rmLevelTorsionQLattice U c_q) U.S.OUnr
      (rmThetaRawJacDet (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q)
        (stdVoronoiMinor U c_q) (stdZetaO U c_q)))

lemma stdThetaZeroHi_pow_mul_ratio (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    stdThetaZeroHi P p 𝔫 c ^ Module.finrank ℚ F * stdRatioJacHi P p 𝔫 c =
      stdRawJacHi P p 𝔫 c := by
  let U := mkTrueSetup P p 𝔫; let c_q := stdClass 𝔫 c
  let ref := yOrbUnrChartRefine U 𝔫 (orbitIdxOfClass 𝔫 c) (1, orbitQOfClass 𝔫 c)
  have h := congrArg (fun x ↦ formalQSeriesOfLe ref.hM₀_le U.S.OUnr
    (formalQSeriesOfLe (rmThetaQLattice_le_rmLevelTorsionQLattice U c_q) U.S.OUnr x))
    (rmThetaNullZeroUnit_pow_mul_ratio (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q)
      (stdVoronoiMinor U c_q) (stdZetaO U c_q))
  simp only [map_mul, map_pow] at h
  dsimp only [stdThetaZeroHi, stdRatioJacHi, stdRawJacHi, stdM]
  exact h

theorem exists_stdHodgeQExp_integral (hg : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (k : ℕ)
    (s : Γ((TauCeti.tensorPow (stdHodgeSheaf P p 𝔫) k).obj, ⊤)) :
    let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let c_q := stdClass 𝔫 c
    let j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫 := (1, orbitQOfClass 𝔫 c)
    let ref := yOrbUnrChartRefine U 𝔫 o j
    let td := yOrbUnrStdTwistedQExp U 𝔫 o j (primeToPNorm_dvd_orbitDGlob_trueSetup P p 𝔫 U)
    letI := isIntegral_yOrbUnr U 𝔫 o
    letI : IrreducibleSpace (yOrbUnr U 𝔫 o) :=
      @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_yOrbUnr U 𝔫 o)
    letI : Nonempty (stdMinorNvOpenY P p 𝔫 c) := nonempty_stdMinorNvOpenY P p 𝔫 c
    letI : IsDomain (FormalQSeries F (yOrbUnrStdCuspParams U 𝔫 o j).M_big U.S.OUnr) :=
      isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr) := isDomain_formalQSeries
    ∃ q_s : FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr,
      algebraMap (FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr) _ q_s =
        algebraMap _ _ (FormalQSeries.constHom (stdJacSign U c_q : U.S.OUnr) ^ k *
          stdRatioJacHi P p 𝔫 c ^ k) *
        formalQSeriesFracOfLe ref.hM₁_le U.S.OUnr
          (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField (stdMinorNvOpenY P p 𝔫 c)).hom
            (stdMinorCoordY P p 𝔫 c k s))) := by
  intro U o c_q j ref td
  let q_c := orbitQOfClass 𝔫 c
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : AlgebraicGeometry.IsIntegral (unramifiedCurve U c_q) := isIntegral_unramifiedCurve_of_hg U hg c_q
  let _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let _ : IrreducibleSpace (yOrbUnr U 𝔫 o) :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_yOrbUnr U 𝔫 o)
  let _ : IsDomain (FormalQSeries F (yOrbUnrStdCuspParams U 𝔫 o j).M_big U.S.OUnr) :=
    isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr) := isDomain_formalQSeries
  have _ : IsIntegrallyClosed (FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr) :=
    isIntegrallyClosed_formalQSeries_of_dvr
  let N := unramifiedHodgeThetaExp hg U c_q
  have hN : 0 < N := unramifiedHodgeThetaExp_pos hg U c_q
  let i₃ := stdVoronoiMinor U c_q
  let W_θ := stdThetaOpen P p 𝔫 c
  let W_nv := stdMinorNvOpen P p 𝔫 c
  let W_nvY := stdMinorNvOpenY P p 𝔫 c
  let _ : Nonempty W_nvY := nonempty_stdMinorNvOpenY P p 𝔫 c
  let ι_unr := stdThetaToUnr P p 𝔫 c
  let ι_Y := stdThetaToY P p 𝔫 c
  let π := yOrbUnrToTame U 𝔫 o j
  let D_Z := canonYTameUnrChart U hg c_q
  let W_Y := π ⁻¹ᵁ D_Z.W
  let _ : Nonempty W_Y := nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
  let V'_unr := unramifiedToUab U c_q ⁻¹ᵁ rmThetaOpen (U.G.X c_q) 0
  have hW_eq : W_θ = (yOrbUnrAbOpen U 𝔫 o).ι ⁻¹ᵁ W_Y :=
    yOrbUnrAbToUnramified_preimage_thetaOpen U hg 𝔫 o j
  have hW_nvY_le : W_nvY ≤ W_Y := by
    rintro _ ⟨x, -, rfl⟩
    exact hW_eq.le x.2
  -- Step 1: local coordinate `g₃` on `unramifiedCurve` and global `N`-th power section `a_s` on `W_θ`.
  obtain ⟨g₃, hg₃_alg, hg₃_an⟩ :=
    exists_localPowCoord_unr hg U c_q ι_unr rfl (stdThetaCtx P p 𝔫 c) i₃
  let s₃ : Γ(Y_tame_unr U c_q, D_Z.W) := (unramifiedToDZEquiv U hg c_q).symm g₃
  let L := (InvertibleSheaf.pullback (stdThetaToUab P p 𝔫 c)).obj (rmHodgeLine (U.G.X c_q))
  let f_s := stdMinorCoord P p 𝔫 c k s
  let f_s' := stdMinorCoordY P p 𝔫 c k s
  have htop_unr : (⊤ : W_θ.toScheme.Opens) ≤ ι_unr ⁻¹ᵁ V'_unr := fun x _ ↦ x.2
  obtain ⟨a_s, ha_s⟩ := exists_global_pow_coord_of_triv L N k
    (formalHodgePowTriv_of_unramified_thetaCtx hg U c_q ι_unr rfl (stdThetaCtx P p 𝔫 c))
    (stdMinorSec P p 𝔫 c) ((ι_unr.appLE V'_unr ⊤ htop_unr).hom g₃) hg₃_alg
    (stdPullHodgeSec P p 𝔫 c k s) W_nv f_s (stdMinorCoord_spec P p 𝔫 c k s)
  -- Step 2: Hartogs-extend `a_s` across `yOrbUnr \ yOrbUnrAbOpen` to `a_ext ∈ Γ(yOrbUnr, W_Y)`.
  let a_ab : Γ((yOrbUnrAbOpen U 𝔫 o).toScheme, (yOrbUnrAbOpen U 𝔫 o).ι ⁻¹ᵁ W_Y) :=
    (yOrbUnrAbOpen U 𝔫 o).toScheme.presheaf.map (eqToHom hW_eq.symm).op (W_θ.topIso.hom a_s)
  obtain ⟨a_ext, ha_ext⟩ := (yOrbUnrAb_hartogs_bijective U hg 𝔫 o q_c W_Y).2 a_ab
  -- Step 3: prove `a_ext|_{W_nvY} = f_s'^N * ((π.app D_Z.W s₃)|_{W_nvY})^k` via `openImmersionTransfer`.
  let e_tr := openImmersionTransfer ι_Y W_nv
  have hsec_eq : (yOrbUnr U 𝔫 o).presheaf.map (homOfLE hW_nvY_le).op a_ext =
      f_s' ^ N * ((yOrbUnr U 𝔫 o).presheaf.map (homOfLE hW_nvY_le).op (π.app D_Z.W s₃)) ^ k := by
    apply e_tr.injective
    rw [map_mul, map_pow, map_pow, stdMinorCoordY_transfer]
    have htr_res (x : Γ(yOrbUnr U 𝔫 o, W_Y)) :
        e_tr ((yOrbUnr U 𝔫 o).presheaf.map (homOfLE hW_nvY_le).op x) =
          ι_Y.appLE W_Y W_nv (fun y _ ↦ hW_eq.le y.2) x :=
      ConcreteCategory.congr_hom (Scheme.Hom.map_appLE ι_Y (U := W_nvY) (V := W_nv)
        (fun y hy ↦ ⟨y, hy, rfl⟩) (homOfLE hW_nvY_le).op) x
    have ha_tr : e_tr ((yOrbUnr U 𝔫 o).presheaf.map (homOfLE hW_nvY_le).op a_ext) =
        W_θ.toScheme.presheaf.map (homOfLE (le_top : W_nv ≤ ⊤)).op a_s := by
      rw [htr_res, ← ConcreteCategory.congr_hom (Scheme.Hom.appLE_map ι_Y (U := W_Y) (V := ⊤)
        (fun x _ ↦ hW_eq.le x.2) (homOfLE (le_top : W_nv ≤ ⊤)).op) a_ext, ConcreteCategory.comp_apply]
      congr 1
      have hcomp := (Scheme.Hom.appLE_comp_appLE W_θ.ι (yOrbUnrAbOpen U 𝔫 o).ι W_Y W_θ ⊤
        hW_eq.le W_θ.ι_preimage_self.ge).symm
      change (W_θ.ι ≫ (yOrbUnrAbOpen U 𝔫 o).ι).appLE W_Y ⊤ _ a_ext = a_s
      rw [hcomp, ConcreteCategory.comp_apply]
      have h1 : (yOrbUnrAbOpen U 𝔫 o).ι.appLE W_Y W_θ hW_eq.le a_ext = W_θ.topIso.hom a_s := by
        rw [← ConcreteCategory.congr_hom (Scheme.Hom.appLE_map (yOrbUnrAbOpen U 𝔫 o).ι (U := W_Y)
          (V := (yOrbUnrAbOpen U 𝔫 o).ι ⁻¹ᵁ W_Y) le_rfl (eqToHom hW_eq).op) a_ext,
          ConcreteCategory.comp_apply, ha_ext]
        dsimp only [a_ab]
        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
          eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
      rw [h1, Scheme.Opens.ι_appLE]
      exact ConcreteCategory.congr_hom W_θ.topIso.hom_inv_id a_s
    have hs₃_tr : e_tr ((yOrbUnr U 𝔫 o).presheaf.map (homOfLE hW_nvY_le).op (π.app D_Z.W s₃)) =
        W_θ.toScheme.presheaf.map (homOfLE (le_top : W_nv ≤ ⊤)).op
          ((ι_unr.appLE V'_unr ⊤ htop_unr).hom g₃) := by
      have hg₃_eq : g₃ = ((unramifiedToYTame U c_q).appLE D_Z.W V'_unr
          (unramifiedToYTame_preimage_W U hg c_q).ge).hom s₃ :=
        ((unramifiedToDZEquiv U hg c_q).apply_symm_apply g₃).symm
      have hmor : ι_unr ≫ unramifiedToYTame U c_q = ι_Y ≫ π := by
        dsimp only [ι_unr, stdThetaToUnr, ι_Y, stdThetaToY]
        rw [Category.assoc, yOrbUnrAbToUnramified_comp_toYTame, ← Category.assoc]
      have hcongr : ∀ {h₁ h₂ : W_θ.toScheme ⟶ Y_tame_unr U c_q} (hh : h₁ = h₂)
          (p₁ : ⊤ ≤ h₁ ⁻¹ᵁ D_Z.W) (p₂ : ⊤ ≤ h₂ ⁻¹ᵁ D_Z.W),
          h₁.appLE D_Z.W ⊤ p₁ = h₂.appLE D_Z.W ⊤ p₂ := by rintro _ _ rfl _ _; rfl
      rw [htr_res, hg₃_eq, Scheme.Hom.app_eq_appLE π]
      have hm_eq := ((Scheme.Hom.appLE_comp_appLE ι_Y π D_Z.W W_Y W_nv le_rfl (fun x _ ↦ hW_eq.le x.2)).trans
        (Scheme.Hom.appLE_map (ι_Y ≫ π) (U := D_Z.W) (V := ⊤) (fun x _ ↦ hW_eq.le x.2)
          (homOfLE (le_top : W_nv ≤ ⊤)).op).symm).trans
        (congrArg (· ≫ _) ((hcongr hmor (fun x _ ↦ (unramifiedToYTame_preimage_W U hg c_q).ge x.2) _).symm.trans
          (Scheme.Hom.appLE_comp_appLE ι_unr (unramifiedToYTame U c_q) D_Z.W V'_unr ⊤
            (unramifiedToYTame_preimage_W U hg c_q).ge htop_unr).symm))
      exact ConcreteCategory.congr_hom hm_eq s₃
    rw [ha_tr, hs₃_tr]; exact ha_s
  -- Step 4: pass to `FractionRing (FormalQSeries F (stdM c) U.S.OUnr)` and apply Koecher + local finiteness.
  let f₁ := formalQSeriesFracOfLe ref.hM₁_le U.S.OUnr
  let f₂ := yOrbUnrQExpO U 𝔫 o td
  have hgerm_eq : ((yOrbUnr U 𝔫 o).germToFunctionField W_Y).hom a_ext =
      ((yOrbUnr U 𝔫 o).germToFunctionField W_nvY).hom f_s' ^ N *
        ((yOrbUnr U 𝔫 o).germToFunctionField W_Y).hom (π.app D_Z.W s₃) ^ k := by
    have h := congrArg ((yOrbUnr U 𝔫 o).germToFunctionField W_nvY).hom hsec_eq
    rw [map_mul, map_pow, map_pow, TopCat.Presheaf.germ_res_apply,
      TopCat.Presheaf.germ_res_apply] at h
    exact h
  obtain ⟨q_a, hq_a⟩ := yOrbUnrQExpO_mem_formalQSeries_of_tameW U hg 𝔫 o j
    (primeToPNorm_dvd_orbitDGlob_trueSetup P p 𝔫 U) a_ext
  obtain ⟨u₀, hu₀⟩ := exists_koecherUnit_std hg U c_q
  let q_s₃_hi : FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr :=
    formalQSeriesOfLe ref.hM₀_le U.S.OUnr (tameChartQSeries U hg c_q s₃)
  have hkoe : q_s₃_hi * stdThetaZeroHi P p 𝔫 c ^ (2 * N) =
      FormalQSeries.constHom (u₀ : U.S.OUnr) * stdRatioJacHi P p 𝔫 c ^ N := by
    have h := congrArg (formalQSeriesOfLe ref.hM₀_le U.S.OUnr) (hu₀ i₃ g₃ hg₃_an)
    simp only [map_mul, map_pow, formalQSeriesOfLe_constHom] at h
    dsimp only [q_s₃_hi, stdThetaZeroHi, stdRatioJacHi]; exact h
  have hrat_pow : stdRatioJacHi P p 𝔫 c ^ N =
      FormalQSeries.constHom ((u₀⁻¹ : U.S.OUnrˣ) : U.S.OUnr) *
        stdThetaZeroHi P p 𝔫 c ^ (2 * N) * q_s₃_hi := by
    calc stdRatioJacHi P p 𝔫 c ^ N
        = FormalQSeries.constHom ((u₀⁻¹ : U.S.OUnrˣ) : U.S.OUnr) *
            (FormalQSeries.constHom (u₀ : U.S.OUnr) * stdRatioJacHi P p 𝔫 c ^ N) := by
          rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
      _ = _ := by rw [← hkoe]; ring
  have hΦ_s₃ : f₁ (f₂ (((yOrbUnr U 𝔫 o).germToFunctionField W_Y).hom (π.app D_Z.W s₃))) =
      algebraMap (FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr) _ q_s₃_hi :=
    yOrbUnrQExpO_comp_yOrbUnrToTame U hg 𝔫 o j td ref.hM₁_le ref.hM₀_le s₃
  let rhs : FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr :=
    FormalQSeries.constHom (stdJacSign U c_q : U.S.OUnr) ^ (k * N) *
      FormalQSeries.constHom ((u₀⁻¹ : U.S.OUnrˣ) : U.S.OUnr) ^ k *
      stdThetaZeroHi P p 𝔫 c ^ (2 * N * k) * q_a
  let q_frac := algebraMap (FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr) _
      (FormalQSeries.constHom (stdJacSign U c_q : U.S.OUnr) ^ k * stdRatioJacHi P p 𝔫 c ^ k) *
    f₁ (f₂ (((yOrbUnr U 𝔫 o).germToFunctionField W_nvY).hom f_s'))
  have hpow_eq : q_frac ^ N = algebraMap _ _ rhs := by
    have hcoeff : (FormalQSeries.constHom (stdJacSign U c_q : U.S.OUnr) ^ k *
          stdRatioJacHi P p 𝔫 c ^ k) ^ N =
        (FormalQSeries.constHom (stdJacSign U c_q : U.S.OUnr) ^ (k * N) *
          FormalQSeries.constHom ((u₀⁻¹ : U.S.OUnrˣ) : U.S.OUnr) ^ k *
          stdThetaZeroHi P p 𝔫 c ^ (2 * N * k)) * q_s₃_hi ^ k := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k N, pow_mul (stdRatioJacHi P p 𝔫 c) N k,
        hrat_pow, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm N k]; ring
    have hΦ_a : f₁ (f₂ (((yOrbUnr U 𝔫 o).germToFunctionField W_nvY).hom f_s')) ^ N *
          algebraMap _ _ (q_s₃_hi ^ k) = algebraMap _ _ q_a := by
      rw [hq_a, hgerm_eq, f₂.map_mul, f₂.map_pow, f₂.map_pow, f₁.map_mul, f₁.map_pow, f₁.map_pow,
        hΦ_s₃, map_pow]
    dsimp only [q_frac, rhs]
    rw [mul_pow, ← map_pow, hcoeff, map_mul, mul_assoc,
      mul_comm (algebraMap _ _ (q_s₃_hi ^ k)), hΦ_a, ← map_mul]
  have hint : IsIntegral (FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr) q_frac :=
    ⟨Polynomial.X ^ N - Polynomial.C rhs, Polynomial.monic_X_pow_sub_C rhs hN.ne', by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        hpow_eq, sub_self]⟩
  exact (isIntegrallyClosed_iff (FractionRing (FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr))).mp
    inferInstance hint

/-- Unconditional `O'`-linear standard-`∞` formal `q`-expansion on weight-`k` Hodge sections. -/
def stdQExpHodgeLinear (hg : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (k : ℕ) (c : NarrowClassGroup F) :
    let U := mkTrueSetup P p 𝔫
    letI : (levelCoverTrueAbelianOpen U 𝔫).toScheme.Over (Spec (.of U.S.OUnr)) :=
      ⟨(levelCoverTrueAbelianOpen U 𝔫).ι ≫ (levelCoverTrue U 𝔫).sY'⟩
    letI : Module U.S.OUnr Γ((TauCeti.tensorPow (stdHodgeSheaf P p 𝔫) k).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule U.S.OUnr _ ⊤
    Γ((TauCeti.tensorPow (stdHodgeSheaf P p 𝔫) k).obj, ⊤)
      →ₗ[U.S.OUnr] FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr :=
  let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let c_q := stdClass 𝔫 c
  letI : (levelCoverTrueAbelianOpen U 𝔫).toScheme.Over (Spec (.of U.S.OUnr)) :=
    ⟨(levelCoverTrueAbelianOpen U 𝔫).ι ≫ (levelCoverTrue U 𝔫).sY'⟩
  letI : Module U.S.OUnr Γ((TauCeti.tensorPow (stdHodgeSheaf P p 𝔫) k).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule U.S.OUnr _ ⊤
  letI := isIntegral_yOrbUnr U 𝔫 o
  letI : IrreducibleSpace (yOrbUnr U 𝔫 o) :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_yOrbUnr U 𝔫 o)
  letI : Nonempty (stdMinorNvOpenY P p 𝔫 c) := nonempty_stdMinorNvOpenY P p 𝔫 c
  letI : IsDomain (FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr) := isDomain_formalQSeries
  { toFun := fun s ↦ (exists_stdHodgeQExp_integral hg P p 𝔫 c k s).choose
    map_add' := fun s₁ s₂ ↦ by
      apply IsFractionRing.injective (FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr)
        (FractionRing (FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr))
      rw [RingHom.map_add,
        (exists_stdHodgeQExp_integral hg P p 𝔫 c k (s₁ + s₂)).choose_spec,
        (exists_stdHodgeQExp_integral hg P p 𝔫 c k s₁).choose_spec,
        (exists_stdHodgeQExp_integral hg P p 𝔫 c k s₂).choose_spec]
      have hfY : stdMinorCoordY P p 𝔫 c k (s₁ + s₂) =
          stdMinorCoordY P p 𝔫 c k s₁ + stdMinorCoordY P p 𝔫 c k s₂ := by
        dsimp only [stdMinorCoordY]; rw [stdMinorCoord_add, map_add]
      rw [hfY, RingHom.map_add, RingHom.map_add, RingHom.map_add, mul_add]
    map_smul' := fun r s ↦ by
      apply IsFractionRing.injective (FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr)
        (FractionRing (FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr))
      have hmul_alg := (algebraMap (FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr)
          (FractionRing (FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr))).map_mul
        (FormalQSeries.constHom r) (exists_stdHodgeQExp_integral hg P p 𝔫 c k s).choose
      refine ((exists_stdHodgeQExp_integral hg P p 𝔫 c k (r • s)).choose_spec.trans ?_).trans
        ((congrArg (algebraMap _ _ (FormalQSeries.constHom r) * ·)
          (exists_stdHodgeQExp_integral hg P p 𝔫 c k s).choose_spec.symm).trans hmul_alg.symm)
      have hfY : stdMinorCoordY P p 𝔫 c k (r • s) =
          toOpenO (yOrbUnrBase U 𝔫 o) (stdMinorNvOpenY P p 𝔫 c) r * stdMinorCoordY P p 𝔫 c k s := by
        apply (openImmersionTransfer (stdThetaToY P p 𝔫 c) (stdMinorNvOpen P p 𝔫 c)).injective
        rw [map_mul, stdMinorCoordY_transfer, stdMinorCoordY_transfer]
        exact stdMinorCoord_smul P p 𝔫 c k r s
      let j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫 := (1, orbitQOfClass 𝔫 c)
      let ref := yOrbUnrChartRefine U 𝔫 o j
      let td := yOrbUnrStdTwistedQExp U 𝔫 o j (primeToPNorm_dvd_orbitDGlob_trueSetup P p 𝔫 U)
      let _ : IsDomain (FormalQSeries F (yOrbUnrStdCuspParams U 𝔫 o j).M_big U.S.OUnr) := isDomain_formalQSeries
      have hΦ_r : formalQSeriesFracOfLe ref.hM₁_le U.S.OUnr
            (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField (stdMinorNvOpenY P p 𝔫 c)).hom
              (toOpenO (yOrbUnrBase U 𝔫 o) (stdMinorNvOpenY P p 𝔫 c) r))) =
          algebraMap (FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr) _ (FormalQSeries.constHom r) := by
        have hmem := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem (stdMinorNvOpenY P p 𝔫 c)
        rw [show ((yOrbUnr U 𝔫 o).germToFunctionField (stdMinorNvOpenY P p 𝔫 c)).hom
              (toOpenO (yOrbUnrBase U 𝔫 o) (stdMinorNvOpenY P p 𝔫 c) r) =
            toStalkO (yOrbUnrBase U 𝔫 o) (genericPoint (yOrbUnr U 𝔫 o)) r from
          germ_toOpenO_eq_toStalkO (yOrbUnrBase U 𝔫 o) (stdMinorNvOpenY P p 𝔫 c) hmem r,
          yOrbUnrQExpO_const, formalQSeriesFracOfLe_algebraMap, formalQSeriesOfLe_constHom]
      rw [hfY, ((yOrbUnr U 𝔫 o).germToFunctionField _).hom.map_mul,
        (yOrbUnrQExpO U 𝔫 o td).map_mul, (formalQSeriesFracOfLe ref.hM₁_le U.S.OUnr).map_mul,
        hΦ_r, mul_left_comm] }

lemma stdQExpHodgeLinear_spec (hg : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (p : ℕ)
    [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) (k : ℕ) (c : NarrowClassGroup F)
    (s : Γ((TauCeti.tensorPow (stdHodgeSheaf P p 𝔫) k).obj, ⊤)) :
    let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let c_q := stdClass 𝔫 c
    let j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫 := (1, orbitQOfClass 𝔫 c)
    let ref := yOrbUnrChartRefine U 𝔫 o j
    let td := yOrbUnrStdTwistedQExp U 𝔫 o j (primeToPNorm_dvd_orbitDGlob_trueSetup P p 𝔫 U)
    letI := isIntegral_yOrbUnr U 𝔫 o
    letI : IrreducibleSpace (yOrbUnr U 𝔫 o) :=
      @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_yOrbUnr U 𝔫 o)
    letI : Nonempty (stdMinorNvOpenY P p 𝔫 c) := nonempty_stdMinorNvOpenY P p 𝔫 c
    letI : IsDomain (FormalQSeries F (yOrbUnrStdCuspParams U 𝔫 o j).M_big U.S.OUnr) :=
      isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr) := isDomain_formalQSeries
    algebraMap (FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr) _
        (stdQExpHodgeLinear hg P p 𝔫 k c s) =
      algebraMap _ _ (FormalQSeries.constHom (stdJacSign U c_q : U.S.OUnr) ^ k *
        stdRatioJacHi P p 𝔫 c ^ k) *
      formalQSeriesFracOfLe ref.hM₁_le U.S.OUnr
        (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField (stdMinorNvOpenY P p 𝔫 c)).hom
          (stdMinorCoordY P p 𝔫 c k s))) :=
  (exists_stdHodgeQExp_integral hg P p 𝔫 c k s).choose_spec

/-- **Unconditional `StdQExpLinear` on `mkTrueSetup P p 𝔫`** for `S7AnalyticGlueBridgeData`. -/
def stdQExpLinear (hg : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) :
    StdQExpLinear (mkTrueSetup P p 𝔫) 𝔫
      (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 (trueCoverHodgeLinInput_trueSetup P p 𝔫))
      (stdM P p 𝔫) := fun q r c ↦
  let U := mkTrueSetup P p 𝔫
  let pkgHT := mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 (trueCoverHodgeLinInput_trueSetup P p 𝔫)
  letI : (InvariantQuotient.quotient (levelCoverTrue U 𝔫).σY').Over (Spec (.of (levelCoverTrue U 𝔫).E.O')) :=
    ⟨pkgHT.Q.toPow.toQuot.sBase⟩
  letI : (hodgeOfPkg pkgHT).U'.toScheme.Over (Spec (.of (levelCoverTrue U 𝔫).E.O')) :=
    ⟨(hodgeOfPkg pkgHT).U'.ι ≫ (levelCoverTrue U 𝔫).sY'⟩
  letI : Module (levelCoverTrue U 𝔫).E.O'
      Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ (hodgeOfPkg pkgHT).ℰ_O r, ⊤) :=
    Scheme.Modules.sectionsBaseModule (levelCoverTrue U 𝔫).E.O' _ ⊤
  letI : Module (levelCoverTrue U 𝔫).E.O'
      Γ((TauCeti.tensorPow (hodgeOfPkg pkgHT).ω (2 * (pkgHT.m * q + r.1) + 1)).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule (levelCoverTrue U 𝔫).E.O' _ ⊤
  let f : Γ((TauCeti.tensorPow (hodgeOfPkg pkgHT).ω (2 * (pkgHT.m * q + r.1) + 1)).obj, ⊤)
      →ₗ[(levelCoverTrue U 𝔫).E.O'] FormalQSeries F (stdM P p 𝔫 c) (levelCoverTrue U 𝔫).E.O' :=
    stdQExpHodgeLinear hg P p 𝔫 (2 * (pkgHT.m * q + r.1) + 1) c
  f.comp (liftSectionToHodgePowO (hodgeOfPkg pkgHT) pkgHT.Q.hπ_over pkgHT.eℒ q r)

end IntegralityAndLinearMap

end Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
