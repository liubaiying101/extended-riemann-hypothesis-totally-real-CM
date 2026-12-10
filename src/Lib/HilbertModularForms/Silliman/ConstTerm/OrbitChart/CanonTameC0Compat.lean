module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspZ0QExpAnalytic
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonYTameUnrChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonYTameUnrQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalChartQExpHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination

/-!
# `C0_aug` Compatibility for Transparent Canonical Tame `q`-Expansions (`CanonTameC0Compat`)

Connects `(canonYTamePkgCuspData U hg c).dQ.qExpK` and `chartFuncFieldQExp (canonYTameUnrChart U hg c)`
to `rmAugNullChartToFormalRingQ0 U.G.hιO ζ_T hζ_T (U.G.C0_aug c)` on sections of
`(rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl 0)`:
1. `canonYTamePkgCuspData_qExpK_C0` (K1): `(canonYTamePkgCuspData U hg c).dQ.qExpK` on the
   `eCaug.hom`-image of `augC0ToFuncFieldAny (U.G.X c) (U.G.C_aug c) t` equals the `eO`-transported
   `rmAugToTorsionQ0` of `rmAugNullChartToFormalRingQ0 U.G.hιO ζ_T hζ_T (U.G.C0_aug c) t`.
2. `canonYTameUnrChart_qExp_C0` (K2): `chartFuncFieldQExp (canonYTameUnrChart U hg c)` on the
   pulled-back germ of `t` in `K(Y_tame_unr U c)` equals `rmAugToTorsionQ0Lat ... U.S.OUnr` of
   `formalRingQ0Map ... U.S.toUnr (rmAugNullChartToFormalRingQ0 U.G.hιO ζ_T hζ_T (U.G.C0_aug c) t)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits
  NumberField Over TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section CanonTameC0Compat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma mapFormalQSeries_formalQSeriesOfLe_map {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂)
    {R₀ R₁ R₂ : Type*} [CommRing R₀] [CommRing R₁] [CommRing R₂]
    (f₁ : R₀ →+* R₁) (f₂ : R₁ →+* R₂) (q : FormalQSeries F M₁ R₀) :
    TateCuspData.mapFormalQSeries f₂
        (formalQSeriesOfLe hM R₁ (TateCuspData.mapFormalQSeries f₁ q)) =
      formalQSeriesOfLe hM R₂ (TateCuspData.mapFormalQSeries (f₂.comp f₁) q) := by
  apply FormalQSeries.ext; funext ν
  change f₂ ((formalQSeriesOfLe hM R₁ (TateCuspData.mapFormalQSeries f₁ q)).coeff ν) =
    (formalQSeriesOfLe hM R₂ (TateCuspData.mapFormalQSeries (f₂.comp f₁) q)).coeff ν
  dsimp only [formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  by_cases hmem : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F)
  · rw [dite_eq_left hmem, dite_eq_left hmem]; rfl
  · rw [dite_eq_right hmem, dite_eq_right hmem, map_zero]

private lemma mapFrac_rmLevelTorsionFracToSeries_algebraMap
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    {O : Type} [CommRing O] [IsDomain O] {ι : O →+* ℂ} (hι : Function.Injective ι)
    (x : RMLevelTorsionQ0Ring P he hn hr i O) :
    letI : IsDomain (RMLevelTorsionQ0Ring P he hn hr i O) := isDomain_formalRingQ0
    letI : IsDomain (FormalQSeries F (rmLevelTorsionQLattice P he hn hr i) O) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (rmLevelTorsionQLattice P he hn hr i) ℂ) := isDomain_formalQSeries
    mapFracFormalQSeriesRing (rmLevelTorsionQLattice P he hn hr i) hι
        (rmLevelTorsionFracToSeries he hn hr i O (algebraMap _ _ x)) =
      algebraMap (FormalQSeries F (rmLevelTorsionQLattice P he hn hr i) ℂ) _
        (TateCuspData.mapFormalQSeries ι x.1) := by
  let _ : IsDomain (RMLevelTorsionQ0Ring P he hn hr i O) := isDomain_formalRingQ0
  let _ : IsDomain (FormalQSeries F (rmLevelTorsionQLattice P he hn hr i) O) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F (rmLevelTorsionQLattice P he hn hr i) ℂ) := isDomain_formalQSeries
  dsimp only [rmLevelTorsionFracToSeries]
  rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, mapFracFormalQSeriesRing_algebraMap]; rfl

variable {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- **(K1)**: `(canonYTamePkgCuspData U hg c).dQ.qExpK` on the `eCaug`-image of
`augC0ToFuncFieldAny (U.G.X c) (U.G.C_aug c) t` agrees with `rmAugNullChartToFormalRingQ0`
transported along `eO := cycAwayIsoOfDvd ...`. -/
theorem canonYTamePkgCuspData_qExpK_C0
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (c : NarrowClassGroup F) (ζ_T : (U.G.OGlob)ˣ)
    (hζ_T : U.G.ιO ζ_T = (zetaLevelComplex (P.t c) (U.G.e c) 1 (U.G.r c) : ℂ))
    (t : Γ((U.G.C0_aug c).scheme.left, (rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl 0))) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    letI : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) :=
      isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
    letI : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) :=
      isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
    letI : AlgebraicGeometry.IsIntegral (U.G.C_aug c).scheme.left := isIntegral_C_aug_glob U.G c
    letI : AlgebraicGeometry.IsIntegral (tameGlobalSetupOfSetup U c).C_aug.scheme.left :=
      isIntegral_rmAugLevelClosure (tameGlobalSetupOfSetup U c).X (tameGlobalSetupOfSetup U c).C_aug
    letI : IsDominant (canonYTameGlobalIso U c).eCaug.hom :=
      isDominant_of_iso (canonYTameGlobalIso U c).eCaug
    letI : IsDomain (RMLevelTorsionQ0Ring (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c)
        (OGlob (tameMT U c) U.G.M_glob m_aux)) := isDomain_formalRingQ0
    let eO : U.G.OGlob ≃+* OGlob (tameMT U c) U.G.M_glob m_aux :=
      cycAwayIsoOfDvd (U.G.M_glob * m_aux) (tameD U c) (tame_dvd_left U c) (tame_dvd_sq U c)
    (canonYTamePkgCuspData U hg c).dQ.qExpK
        ((dominantFunctionFieldMap (canonYTameGlobalIso U c).eCaug.hom).hom
          (augC0ToFuncFieldAny (U.G.X c) (U.G.C_aug c) t)) =
      algebraMap (RMLevelTorsionQ0Ring (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c)
          (OGlob (tameMT U c) U.G.M_glob m_aux)) _
        (rmAugToTorsionQ0 (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c)
          (OGlob (tameMT U c) U.G.M_glob m_aux)
          (formalRingQ0Map (rmAugQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c))
            (rmAugCuspUnitSubgroup (P.t c) (U.G.e c) 1 (U.G.r c))
            (rmAugCuspUnitSubgroup_le_totPos (P.t c) (U.G.e c) 1 (U.G.r c)) eO.toRingHom
            (rmAugNullChartToFormalRingQ0 U.G.hιO ζ_T hζ_T (U.G.C0_aug c) t))) := by
  intro eO
  let Gc := tameGlobalSetupOfSetup U c; let iso := canonYTameGlobalIso U c
  let cd := canonYTamePkgCuspData U hg c; let O_t := OGlob (tameMT U c) U.G.M_glob m_aux
  let M₀ := rmLevelTorsionQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c)
  let L_lat := rmAugQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c)
  have hL_le : (L_lat : FractionalIdeal (𝓞 F)⁰ F) ≤ M₀ :=
    rmAugQLattice_le_rmLevelTorsionQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c)
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob; let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let _ : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let _ : IsDomain O_t := isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let _ : IsNoetherianRing O_t := isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let _ : AlgebraicGeometry.IsIntegral (U.G.C_aug c).scheme.left := isIntegral_C_aug_glob U.G c
  let _ : AlgebraicGeometry.IsIntegral Gc.C_aug.scheme.left := isIntegral_rmAugLevelClosure Gc.X Gc.C_aug
  have _ : IsDominant iso.eCaug.hom := isDominant_of_iso iso.eCaug
  let _ : IsDomain (RMLevelTorsionQ0Ring (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c) O_t) := isDomain_formalRingQ0
  let _ : IsDomain (FormalQSeries F M₀ O_t) := isDomain_formalQSeries; let _ : IsDomain (FormalQSeries F M₀ ℂ) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F L_lat U.G.OGlob) := isDomain_formalQSeries; let _ : IsDomain (FormalQSeries F L_lat ℂ) := isDomain_formalQSeries
  let W_C := (rmAugLevelSegreBundle Gc.C_aug).opens cd.dQ.b₀
  let _ : Nonempty W_C := cd.dQ.hW_ne
  let _ : Algebra Γ(Gc.C_aug.scheme.left, W_C) Gc.C_aug.scheme.left.functionField :=
    (Gc.C_aug.scheme.left.germToFunctionField W_C).hom.toAlgebra
  have _ : IsFractionRing Γ(Gc.C_aug.scheme.left, W_C) Gc.C_aug.scheme.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen _ W_C cd.dQ.hW_aff
  let V₀ := (rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl 0)
  let W_U := (rmAugProjNull (U.G.C_aug c)).left ⁻¹ᵁ V₀
  have _ : Nonempty W_U := by
    have _ : Nonempty V₀ := v2_nonempty_rmAugC0Bundle U.G c
    have _ : IsDominant (rmAugProjNull (U.G.C_aug c)).left :=
      (rmAugMinCompactData (U.G.X c) (U.G.C_aug c)).dominant_π
    have _ : AlgebraicGeometry.IsIntegral (U.G.C0_aug c).scheme.left :=
      (rmAugMinCompactData (U.G.X c) (U.G.C_aug c)).integral_lo
    exact ⟨⟨genericPoint _, by
      show (rmAugProjNull (U.G.C_aug c)).left (genericPoint _) ∈ V₀
      rw [Scheme.Hom.genericPoint_eq_of_isDominant]
      exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V₀⟩⟩
  let f : Gc.C_aug.scheme.left.functionField :=
    (dominantFunctionFieldMap iso.eCaug.hom).hom (augC0ToFuncFieldAny (U.G.X c) (U.G.C_aug c) t)
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := Γ(Gc.C_aug.scheme.left, W_C)) f
  have hb_ne : ((Gc.C_aug.scheme.left.germToFunctionField W_C).hom b) ≠ 0 :=
    (map_ne_zero_iff _ (Gc.C_aug.scheme.left.germToFunctionField_injective W_C)).mpr
      (nonZeroDivisors.ne_zero hb)
  obtain ⟨N_a, D_a, hDa_ne, hq_a, fNa, fDa, hNa_c, hDa_c, ha_ev⟩ := cd.dQ.hqExpK_eval a
  obtain ⟨N_b, D_b, hDb_ne, hq_b, fNb, fDb, hNb_c, hDb_c, hb_ev⟩ := cd.dQ.hqExpK_eval b
  have hNb_ne : N_b ≠ 0 := fun h0 ↦ hb_ne <| cd.dQ.qExpK.injective <| by rw [hq_b, h0, map_zero, zero_div, map_zero]
  obtain ⟨N_C0, D_C0, hDC0_ne, hmul_C0, fN, fD, hfN_c, hfD_c, ht_ev⟩ := rmAugNullChart_convergent_eval U.G c ζ_T hζ_T t
  let q₀ := rmAugNullChartToFormalRingQ0 U.G.hιO ζ_T hζ_T (U.G.C0_aug c) t
  let q_t : RMLevelTorsionQ0Ring (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c) O_t :=
    rmAugToTorsionQ0 (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c) O_t
      (formalRingQ0Map L_lat (rmAugCuspUnitSubgroup (P.t c) (U.G.e c) 1 (U.G.r c))
        (rmAugCuspUnitSubgroup_le_totPos (P.t c) (U.G.e c) 1 (U.G.r c)) eO.toRingHom q₀)
  let V : Gc.C_aug.scheme.left.Opens := W_C ⊓ (iso.eCaug.hom ⁻¹ᵁ W_U)
  have hV_ne : Nonempty V := ⟨⟨genericPoint _, TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W_C, by
    show iso.eCaug.hom (genericPoint Gc.C_aug.scheme.left) ∈ W_U
    rw [Scheme.Hom.genericPoint_eq_of_isDominant]; exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W_U⟩⟩
  have hsec_eq : Gc.C_aug.scheme.left.presheaf.map (homOfLE (show V ≤ W_C from inf_le_left)).op a =
      Gc.C_aug.scheme.left.presheaf.map (homOfLE (show V ≤ W_C from inf_le_left)).op b *
        iso.eCaug.hom.appLE W_U V inf_le_right ((rmAugProjNull (U.G.C_aug c)).left.app V₀ t) := by
    apply Gc.C_aug.scheme.left.germToFunctionField_injective V; rw [map_mul]
    have hres (s : Γ(Gc.C_aug.scheme.left, W_C)) :
        (Gc.C_aug.scheme.left.germToFunctionField V).hom (Gc.C_aug.scheme.left.presheaf.map (homOfLE inf_le_left).op s) =
          (Gc.C_aug.scheme.left.germToFunctionField W_C).hom s :=
      ConcreteCategory.congr_hom (Gc.C_aug.scheme.left.presheaf.germ_res (homOfLE inf_le_left)
        (genericPoint _) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V)) s
    have happ : (Gc.C_aug.scheme.left.germToFunctionField V).hom
          (iso.eCaug.hom.appLE W_U V inf_le_right ((rmAugProjNull (U.G.C_aug c)).left.app V₀ t)) = f :=
      (ConcreteCategory.congr_hom (Gc.C_aug.scheme.left.presheaf.germ_res (homOfLE inf_le_right)
        (genericPoint _) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V)) _).trans
        (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap
          iso.eCaug.hom W_U).symm ((rmAugProjNull (U.G.C_aug c)).left.app V₀ t))
    rw [hres, hres, happ, ← hab]; exact (mul_div_cancel₀ _ hb_ne).symm
  obtain ⟨τ₀, hτ₀_V⟩ := DenseRange.exists_mem_open Gc.C_aug.isSeparatingFamily.2
    V.isOpen ⟨hV_ne.some.1, hV_ne.some.2⟩
  have hτ₀_WC : LandsIn (Gc.C_aug.point τ₀).left W_C := fun z _ ↦ by
    rw [Subsingleton.elim (α := Spec (.of ℂ)) z (closedPoint ℂ)]; exact hτ₀_V.1
  have hpt_null (τ : HilbertHalfSpace F) :
      (Gc.C_aug.point τ).left ≫ iso.eCaug.hom ≫ (rmAugProjNull (U.G.C_aug c)).left =
        ((U.G.C0_aug c).point τ).left := by
    rw [← Category.assoc]
    change (rcPointLeft Gc.C_aug τ ≫ iso.eCaug.hom) ≫ (rmAugProjNull (U.G.C_aug c)).left = _
    rw [iso.heCaug_pt τ]; exact congrArg Over.Hom.left (rmAugProjNull_comp_point (U.G.C_aug c) τ)
  have hτ₀_V₀ : LandsIn ((U.G.C0_aug c).point τ₀).left V₀ := fun z _ ↦ by
    rw [Subsingleton.elim (α := Spec (.of ℂ)) z (closedPoint ℂ), ← hpt_null τ₀]; exact hτ₀_V.2
  have hnhd_V₀ : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
      LandsIn ((U.G.C0_aug c).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left V₀ := by
    have hτ₀_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ₀ w : ℂ)) = τ₀ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₀ w).im_pos
    have hτ₀_V₀' : LandsIn ((fun z : InfinitePlace F → ℂ ↦
          ((U.G.C0_aug c).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left)
        (fun w ↦ (τ₀ w : ℂ))) V₀ := by dsimp only; rw [hτ₀_eq]; exact hτ₀_V₀
    exact ((holomorphicAt_rmAugNullClosure_point (U.G.C0_aug c) (fun w ↦ (τ₀ w).im_pos))
      (PointFn.isRegularOn_ofSection (0 : Γ((U.G.C0_aug c).scheme.left, V₀))) hτ₀_V₀').1
  let qNa := TateCuspData.mapFormalQSeries Gc.ιO N_a.1; let qDa := TateCuspData.mapFormalQSeries Gc.ιO D_a.1
  let qNb := TateCuspData.mapFormalQSeries Gc.ιO N_b.1; let qDb := TateCuspData.mapFormalQSeries Gc.ιO D_b.1
  let qNC0 := formalQSeriesOfLe hL_le ℂ (TateCuspData.mapFormalQSeries U.G.ιO N_C0)
  let qDC0 := formalQSeriesOfLe hL_le ℂ (TateCuspData.mapFormalQSeries U.G.ιO D_C0)
  have hdiff_zero : qNa * qDb * qDC0 - qDa * qNb * qNC0 = 0 := by
    have hconv : IsConvergentQSeries (TateCuspData.mapFormalQSeries (RingHom.id ℂ)
        (qNa * qDb * qDC0 - qDa * qNb * qNC0))
        (fun τ ↦ fNa τ * fDb τ * fD τ - fDa τ * fNb τ * fN τ) := by
      rw [show TateCuspData.mapFormalQSeries (RingHom.id ℂ)
          (qNa * qDb * qDC0 - qDa * qNb * qNC0) = qNa * qDb * qDC0 - qDa * qNb * qNC0 from
        FormalQSeries.ext (funext fun _ ↦ rfl)]
      exact (hasSum_formalQSeries_mul (hasSum_formalQSeries_mul hNa_c hDb_c)
          (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hL_le hfD_c)).sub
        (hasSum_formalQSeries_mul (hasSum_formalQSeries_mul hDa_c hNb_c)
          (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hL_le hfN_c))
    refine formalQSeries_eq_zero_of_isConvergentQSeries_nhd (RingHom.id ℂ).injective hconv (τ₀ := τ₀) ?_
    filter_upwards [landsIn_segreOpens_nhd Gc.C_aug cd.dQ.b₀ τ₀ hτ₀_WC, hnhd_V₀] with z h1 h2
    set τ := fun w ↦ UpperHalfPlane.ofComplex (z w)
    have hV_l : LandsIn (Gc.C_aug.point τ).left V := fun pt _ ↦ ⟨h1 trivial, by
      show (rmAugProjNull (U.G.C_aug c)).left (iso.eCaug.hom ((Gc.C_aug.point τ).left pt)) ∈ V₀
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hpt_null τ]; exact h2 trivial⟩
    have hres_ev (s : Γ(Gc.C_aug.scheme.left, W_C)) :
        ofSection (Gc.C_aug.scheme.left.presheaf.map (homOfLE (show V ≤ W_C from inf_le_left)).op s)
            (.of ℂ) (Gc.C_aug.point τ).left = ofSection s (.of ℂ) (Gc.C_aug.point τ).left :=
      (show Scheme.Hom.appLE (𝟙 Gc.C_aug.scheme.left) W_C V (show V ≤ _ from inf_le_left) s =
          Gc.C_aug.scheme.left.presheaf.map (homOfLE (show V ≤ W_C from inf_le_left)).op s from
        by rw [Scheme.Hom.appLE]; exact ConcreteCategory.congr_hom (Category.id_comp _) s) ▸
        ofSection_appLE (𝟙 Gc.C_aug.scheme.left) (show V ≤ _ from inf_le_left) s hV_l
    have hmul_ev : ofSection a (.of ℂ) (Gc.C_aug.point τ).left =
        ofSection b (.of ℂ) (Gc.C_aug.point τ).left * ofSection t (.of ℂ) ((U.G.C0_aug c).point τ).left := by
      have h1' := congrArg (evalAtComplexPoint (Gc.C_aug.point τ).left hV_l) hsec_eq
      rw [map_mul] at h1'
      change ofSection (Gc.C_aug.scheme.left.presheaf.map (homOfLE inf_le_left).op a) (.of ℂ) _ =
        ofSection (Gc.C_aug.scheme.left.presheaf.map (homOfLE inf_le_left).op b) (.of ℂ) _ *
          ofSection (iso.eCaug.hom.appLE W_U V inf_le_right
            ((rmAugProjNull (U.G.C_aug c)).left.app V₀ t)) (.of ℂ) _ at h1'
      rw [hres_ev, hres_ev, ofSection_appLE _ inf_le_right _ hV_l] at h1'
      have hWU_l : LandsIn ((Gc.C_aug.point τ).left ≫ iso.eCaug.hom) W_U := fun pt _ ↦ (hV_l trivial).2
      have happ_eq : (rmAugProjNull (U.G.C_aug c)).left.appLE V₀ W_U le_rfl t =
          (rmAugProjNull (U.G.C_aug c)).left.app V₀ t := by
        change ((rmAugProjNull (U.G.C_aug c)).left.app V₀ ≫
          (U.G.C_aug c).scheme.left.presheaf.map (𝟙 _)) t = _
        rw [CategoryTheory.Functor.map_id, Category.comp_id]
      have ht_ev_eq : ofSection ((rmAugProjNull (U.G.C_aug c)).left.app V₀ t) (.of ℂ)
            ((Gc.C_aug.point τ).left ≫ iso.eCaug.hom) = ofSection t (.of ℂ) ((U.G.C0_aug c).point τ).left := by
        rw [← happ_eq, ofSection_appLE _ le_rfl t hWU_l, Category.assoc, hpt_null τ]
      rwa [ht_ev_eq] at h1'
    rw [(ha_ev τ h1).2, (hb_ev τ h1).2, (ht_ev τ h2).2]
    linear_combination (fDa τ * fDb τ * fD τ) * hmul_ev
  apply (rmLevelTorsionFracToSeries (U.G.he c) odd_one (U.G.hr c) (U.G.i c) O_t).injective
  apply (mapFracFormalQSeriesRing M₀ Gc.hιO).injective
  have hι_comp : Gc.ιO.comp eO.toRingHom = U.G.ιO := by
    rw [U.G.hιO_eq]
    exact cycAwayComplexHom_comp_cycAwayIsoOfDvd (U.G.M_glob * m_aux) (tameD U c)
      (tame_dvd_left U c) (tame_dvd_sq U c)
  have hqt_mul : TateCuspData.mapFormalQSeries Gc.ιO q_t.1 * qDC0 = qNC0 := by
    change TateCuspData.mapFormalQSeries Gc.ιO
        (formalQSeriesOfLe hL_le O_t (TateCuspData.mapFormalQSeries eO.toRingHom q₀.1)) * qDC0 = qNC0
    rw [mapFormalQSeries_formalQSeriesOfLe_map hL_le eO.toRingHom Gc.ιO q₀.1, hι_comp]
    change formalQSeriesOfLe hL_le ℂ (TateCuspData.mapFormalQSeries U.G.ιO q₀.1) *
        formalQSeriesOfLe hL_le ℂ (TateCuspData.mapFormalQSeries U.G.ιO D_C0) =
      formalQSeriesOfLe hL_le ℂ (TateCuspData.mapFormalQSeries U.G.ιO N_C0)
    rw [← map_mul, ← map_mul, hmul_C0]
  have hne_C (x : RMLevelTorsionQ0Ring (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c) O_t) (hx : x ≠ 0) :
      algebraMap (FormalQSeries F M₀ ℂ) (FractionRing (FormalQSeries F M₀ ℂ))
        (TateCuspData.mapFormalQSeries Gc.ιO x.1) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ hx <| Subtype.ext <|
      mapFormalQSeries_injective Gc.hιO (h0.trans (map_zero _).symm)
  have hDa_neC := hne_C D_a hDa_ne; have hDb_neC := hne_C D_b hDb_ne; have hNb_neC := hne_C N_b hNb_ne
  have hDC0_neC : algebraMap (FormalQSeries F M₀ ℂ) (FractionRing (FormalQSeries F M₀ ℂ)) qDC0 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ hDC0_ne <|
      mapFormalQSeries_injective U.G.hιO ((formalQSeriesOfLe_inj hL_le ℂ (h0.trans (map_zero _).symm)).trans
        (map_zero _).symm)
  have hf_div : (dominantFunctionFieldMap iso.eCaug.hom).hom (augC0ToFuncFieldAny (U.G.X c) (U.G.C_aug c) t) =
      (Gc.C_aug.scheme.left.germToFunctionField W_C).hom a /
        (Gc.C_aug.scheme.left.germToFunctionField W_C).hom b := hab.symm
  rw [hf_div, map_div₀, map_div₀, map_div₀, hq_a, hq_b, map_div₀, map_div₀, map_div₀, map_div₀]
  iterate 5 rw [mapFrac_rmLevelTorsionFracToSeries_algebraMap]
  have hqt_div : algebraMap (FormalQSeries F M₀ ℂ) (FractionRing (FormalQSeries F M₀ ℂ))
        (TateCuspData.mapFormalQSeries Gc.ιO q_t.1) = algebraMap _ _ qNC0 / algebraMap _ _ qDC0 :=
    eq_div_of_mul_eq hDC0_neC (by rw [← map_mul, hqt_mul])
  have hrel := congrArg (algebraMap (FormalQSeries F M₀ ℂ) (FractionRing (FormalQSeries F M₀ ℂ)))
    (sub_eq_zero.mp hdiff_zero)
  simp only [map_mul] at hrel
  dsimp only [M₀] at hDa_neC hDb_neC hNb_neC hDC0_neC hqt_div hrel ⊢
  rw [hqt_div]; field_simp [hDa_neC, hDb_neC, hNb_neC, hDC0_neC]; linear_combination hrel

/-- **(K2)**: `chartFuncFieldQExp (canonYTameUnrChart U hg c)` on the pulled-back germ of
`t : Γ((U.G.C0_aug c).scheme.left, V₀)` agrees with `rmAugToTorsionQ0Lat ... U.S.OUnr` of
`formalRingQ0Map ... U.S.toUnr (rmAugNullChartToFormalRingQ0 U.G.hιO ζ_T hζ_T (U.G.C0_aug c) t)`. -/
theorem canonYTameUnrChart_qExp_C0
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (c : NarrowClassGroup F) (ζ_T : (U.G.OGlob)ˣ)
    (hζ_T : U.G.ιO ζ_T = (zetaLevelComplex (P.t c) (U.G.e c) 1 (U.G.r c) : ℂ))
    (t : Γ((U.G.C0_aug c).scheme.left, (rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl 0))) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IsLocallyNoetherian (Y_tame_unr U c) :=
      have : IsProper (sY_tame_unr U c) := isProper_sY_tame_unr U c
      LocallyOfFiniteType.isLocallyNoetherian (sY_tame_unr U c)
    letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
    letI : IsDominant (prY_tame_unr U c) := isDominant_prY_tame_unr U c
    letI : AlgebraicGeometry.IsIntegral (U.G.C0_aug c).scheme.left :=
      (rmAugMinCompactData (U.G.X c) (U.G.C_aug c)).integral_lo
    letI : IsDominant (rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c)) :=
      (rmAugMinCompactData (U.G.X c) (U.G.C_aug c)).isDominant_toLo
    letI : Nonempty ((rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl 0)) :=
      v2_nonempty_rmAugC0Bundle U.G c
    letI : IsDomain (RMLevelTorsionQ0LatRing (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c) U.S.OUnr) :=
      isDomain_formalRingQ0Lat
    chartFuncFieldQExp (canonYTameUnrChart U hg c)
        ((dominantFunctionFieldMap (prY_tame_unr U c)).hom
          ((dominantFunctionFieldMap (rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c))).hom
            (((U.G.C0_aug c).scheme.left.germToFunctionField
              ((rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl 0))).hom t))) =
      algebraMap (RMLevelTorsionQ0LatRing (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c) U.S.OUnr)
          (FractionRing (RMLevelTorsionQ0LatRing (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c) U.S.OUnr))
        (rmAugToTorsionQ0Lat (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c) U.S.OUnr
          (formalRingQ0Map (rmAugQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c))
            (rmAugCuspUnitSubgroup (P.t c) (U.G.e c) 1 (U.G.r c))
            (rmAugCuspUnitSubgroup_le_totPos (P.t c) (U.G.e c) 1 (U.G.r c)) U.S.toUnr
            (rmAugNullChartToFormalRingQ0 U.G.hιO ζ_T hζ_T (U.G.C0_aug c) t))) := by
  let Gc := tameGlobalSetupOfSetup U c; let O_t := OGlob (tameMT U c) U.G.M_glob m_aux
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob; let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let _ : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob; let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : IsDomain O_t := isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c); let _ : IsNoetherianRing O_t := isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let _ : TauCeti.Ring.IsUniversallyJapanese O_t := isUniversallyJapanese_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let _ : IsAdicComplete (maximalIdeal (tameLocalSetupOfSetup U c).OUnr) (tameLocalSetupOfSetup U c).OUnr := (tameLocalSetupOfSetup U c).isAdicComplete_oUnr
  let _ : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c; have _ : IsLocallyNoetherian (Y_tame_unr U c) :=
    have : IsProper (sY_tame_unr U c) := isProper_sY_tame_unr U c; LocallyOfFiniteType.isLocallyNoetherian (sY_tame_unr U c)
  let _ : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c; have _ : IsDominant (prY_tame_unr U c) := isDominant_prY_tame_unr U c
  let _ : AlgebraicGeometry.IsIntegral (U.G.C_aug c).scheme.left := isIntegral_C_aug_glob U.G c
  let _ : AlgebraicGeometry.IsIntegral Gc.C_aug.scheme.left := isIntegral_rmAugLevelClosure Gc.X Gc.C_aug
  have _ : IsDominant (canonYTameGlobalIso U c).eCaug.hom := isDominant_of_iso (canonYTameGlobalIso U c).eCaug
  let _ : AlgebraicGeometry.IsIntegral (U.G.C0_aug c).scheme.left := (rmAugMinCompactData (U.G.X c) (U.G.C_aug c)).integral_lo
  have _ : IsDominant (rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c)) := (rmAugMinCompactData (U.G.X c) (U.G.C_aug c)).isDominant_toLo
  let _ : Nonempty ((rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl 0)) := v2_nonempty_rmAugC0Bundle U.G c
  let _ : IsDomain (RMLevelTorsionQ0Ring (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c) O_t) := isDomain_formalRingQ0
  let _ : IsDomain (RMLevelTorsionQ0LatRing (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c) U.S.OUnr) := isDomain_formalRingQ0Lat
  let V₀ := (rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl 0)
  have hV₀ : IsAffineOpen V₀ := Classical.choose ((isProjEmbedding_rmAugC0Bundle (U.G.C0_aug c)).exists_affine_chart (Sum.inl 0))
  let ν := rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c)
  have hfin : IsFinite ν := (isFinite_and_isProper_rmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)).1
  have _ : Nonempty (ν ⁻¹ᵁ V₀) := ⟨⟨genericPoint _, by
    show ν (genericPoint _) ∈ V₀
    rw [Scheme.Hom.genericPoint_eq_of_isDominant]; exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V₀⟩⟩
  let y_t : (U.G.Y c).functionField :=
    (dominantFunctionFieldMap ν).hom (((U.G.C0_aug c).scheme.left.germToFunctionField V₀).hom t)
  have hy_germ : y_t = ((U.G.Y c).germToFunctionField (ν ⁻¹ᵁ V₀)).hom (ν.app V₀ t) :=
    ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap ν V₀) t
  have hψ_eq : (ψ_Y_to_C_aug U.G c).hom y_t = augC0ToFuncFieldAny (U.G.X c) (U.G.C_aug c) t := by
    let D := rmAugMinCompactData (U.G.X c) (U.G.C_aug c)
    have heq : ((D.genMap.normalizationObjIso hV₀).hom (ν.app V₀ t)).1 = (D.genMap.app V₀).hom t := by
      have hc := congrArg (· ≫ (D.genMap.normalizationObjIso hV₀).hom) (D.genMap.fromNormalization_app hV₀)
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hc; exact congrArg (fun f ↦ (f t).1) hc
    rw [hy_germ, ← genMapAppPreimageEquivAny_eq_germ (U.G.X c) (U.G.C_aug c) hfin
        (ψ_Y_to_C_aug U.G c) (ψ_Y_to_C_aug_spec U.G c) (ν.app V₀ t), heq]
    exact genMapAppPreimageEquivAny_comp_app (U.G.X c) (U.G.C_aug c) t
  let eO := cycAwayIsoOfDvd (U.G.M_glob * m_aux) (tameD U c) (tame_dvd_left U c) (tame_dvd_sq U c)
  let eUnr := oUnrEquivOfDvd (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S
  let ιO_to_U : O_t →+* U.S.OUnr := eUnr.symm.toRingHom.comp (tameLocalSetupOfSetup U c).toUnr
  have hιO_eq : ιO_to_U.comp eO.toRingHom = U.S.toUnr := RingHom.ext fun a ↦ by
    rw [RingHom.comp_apply]; apply eUnr.injective
    change eUnr (eUnr.symm ((tameLocalSetupOfSetup U c).toUnr (eO a))) = eUnr (U.S.toUnr a)
    rw [eUnr.apply_symm_apply]
    exact (RingHom.congr_fun (oUnrEquivOfDvd_toUnr (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S) a).symm
  have hmain := canonYTameUnrChart_qExp_Y_glob U hg c y_t
  rw [hψ_eq, canonYTamePkgCuspData_qExpK_C0 U hg c ζ_T hζ_T t] at hmain
  refine hmain.trans ?_
  dsimp only [rmLevelTorsionFracToLat]; rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply]
  congr 1; apply Subtype.ext; apply Subtype.ext
  refine (mapFormalQSeries_formalQSeriesOfLe_map
    (rmAugQLattice_le_rmLevelTorsionQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c))
    eO.toRingHom ιO_to_U (rmAugNullChartToFormalRingQ0 U.G.hιO ζ_T hζ_T (U.G.C0_aug c) t).1).trans ?_
  rw [hιO_eq]; rfl

end CanonTameC0Compat

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
