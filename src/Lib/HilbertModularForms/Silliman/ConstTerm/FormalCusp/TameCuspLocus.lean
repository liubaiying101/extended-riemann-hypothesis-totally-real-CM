module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.TameIsoWitness
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.StandardCuspLocusMem
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Standard Cusp Point Membership in `rmAugCuspLocus` on `Y_tame_unr`

Defines `standardCuspChart_Y_tame_unr_cusp`, proves its stalk Krull-dimension bound
`ringKrullDim_stalk_le_standardCuspChart_Y_tame_unr_cusp`, and proves unconditionally that its
cusp point maps into `rmAugCuspLocus (U.G.C0_aug c)` (`standardCuspChart_Y_tame_unr_cusp_c_mem_cuspLocus`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsLocalRing Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  New New.LineBundle New.ProjSpace New.Variety New.Variety.ThetaNull
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge

section TameCuspLocus

attribute [local instance] MvPolynomial.gradedAlgebra

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma mem_rmAugCuspCharLocus_of_proj_fst {O₁ O₂ T : Type} [CommRing O₁] [CommRing O₂]
    [AddCommGroup T] [Fintype T]
    {q : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O₂) ⟶ ProjSpace (T ⊕ Unit) ⨯ Spec (.of O₁)}
    (hq : q ≫ Limits.prod.fst = Limits.prod.fst)
    {x : (ProjSpace (T ⊕ Unit) ⨯ Spec (.of O₂) : Scheme.{0})}
    (hx : x ∈ rmAugCuspCharLocus O₂ T) : q x ∈ rmAugCuspCharLocus O₁ T := by
  have hfst : (Limits.prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O₁) ⟶ _) (q x) =
      (Limits.prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O₂) ⟶ _) x := by
    rw [← Scheme.Hom.comp_apply, hq]
  rcases hx with hx_star | hx_even
  · exact Or.inl (by change _ ∈ ProjectiveSpectrum.zeroLocus _ _; rw [hfst]; exact hx_star)
  · right
    simp only [Set.mem_iUnion] at hx_even ⊢
    obtain ⟨H, hH, a, ha⟩ := hx_even
    refine ⟨H, hH, a, ?_⟩
    change _ ∈ ProjectiveSpectrum.zeroLocus _ _
    rw [hfst]
    exact ha

/-- Standard-`∞` `FormalCuspChartData` on `Y_tame_unr U c` built from `exists_yTameUnr_iso_witness`,
matching `standardCuspChart_Y_tame_unr`'s `.T` while preserving the `C0_aug` cusp compatibility. -/
def standardCuspChart_Y_tame_unr_cusp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    FormalCuspChartData (F := F) U.S.OUnr (sY_tame_unr U c) :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let Sc := tameLocalSetupOfSetup U c
  letI : IsAdicComplete (maximalIdeal Sc.OUnr) Sc.OUnr := Sc.isAdicComplete_oUnr
  let Gc := tameGlobalSetupOfSetup U c
  let pkg := tamePkgOfSetup U hg c
  haveI : IsLocallyNoetherian pkg.Y_unr :=
    have : IsProper pkg.toBase_unr := pkg.h_proper
    LocallyOfFiniteType.isLocallyNoetherian pkg.toBase_unr
  let hpb :
      letI : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) :=
        isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
      letI : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) :=
        isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
      IsPullback pkg.p_unr pkg.toBase_unr (rmMinCompactAugBase Gc.X Gc.C_aug)
        (Spec.map (CommRingCat.ofHom Sc.toUnr)) :=
    IsPullback.of_hasPullback _ _
  let exζ₁ := exists_zetaLevelTorsionComplex_in_oGlob (P.t c) (U.G.he c) odd_one (U.G.hr c)
    (U.G.i c) U.G.M_glob m_aux ((U.G.hM_dvd_lev c).trans (dvd_mul_right U.G.M_glob m_aux))
  let exζT := exists_zetaLevelComplex_in_oGlob (P.t c) (U.G.e c) 1 (U.G.r c)
    U.G.M_glob m_aux (U.G.hM_dvd_base c)
  let d : PkgStandardCuspData pkg :=
    (exists_pkgStandardCuspData pkg hpb exζ₁.choose exζ₁.choose_spec exζT.choose exζT.choose_spec).some
  let D_pkg := FormalCuspChartData.ofPkgStandardCuspData pkg hpb d exζT.choose exζT.choose_spec
  let eUnr := oUnrEquivOfDvd (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S
  let D_pkg_U := chartMapBaseRing D_pkg eUnr.symm rfl
  let w := exists_yTameUnr_iso_witness U hg c
  chartOfOpenImmersion D_pkg_U w.choose.hom w.choose_spec.choose_spec.choose_spec.1

theorem ringKrullDim_stalk_le_standardCuspChart_Y_tame_unr_cusp
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    ringKrullDim ((Y_tame_unr U c).presheaf.stalk (standardCuspChart_Y_tame_unr_cusp U hg c).c) ≤
      ringKrullDim (standardCuspChart_Y_tame_unr_cusp U hg c).T := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let Sc := tameLocalSetupOfSetup U c
  let : IsAdicComplete (maximalIdeal Sc.OUnr) Sc.OUnr := Sc.isAdicComplete_oUnr
  let pkg := tamePkgOfSetup U hg c
  have : IsLocallyNoetherian pkg.Y_unr :=
    have : IsProper pkg.toBase_unr := pkg.h_proper
    LocallyOfFiniteType.isLocallyNoetherian pkg.toBase_unr
  let Gc := tameGlobalSetupOfSetup U c
  let hpb :
      letI : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) :=
        isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
      letI : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) :=
        isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
      IsPullback pkg.p_unr pkg.toBase_unr (rmMinCompactAugBase Gc.X Gc.C_aug)
        (Spec.map (CommRingCat.ofHom Sc.toUnr)) :=
    IsPullback.of_hasPullback _ _
  let exζ₁ := exists_zetaLevelTorsionComplex_in_oGlob (P.t c) (U.G.he c) odd_one (U.G.hr c)
    (U.G.i c) U.G.M_glob m_aux ((U.G.hM_dvd_lev c).trans (dvd_mul_right U.G.M_glob m_aux))
  let exζT := exists_zetaLevelComplex_in_oGlob (P.t c) (U.G.e c) 1 (U.G.r c)
    U.G.M_glob m_aux (U.G.hM_dvd_base c)
  let d : PkgStandardCuspData pkg :=
    (exists_pkgStandardCuspData pkg hpb exζ₁.choose exζ₁.choose_spec exζT.choose exζT.choose_spec).some
  let D_pkg := FormalCuspChartData.ofPkgStandardCuspData pkg hpb d exζT.choose exζT.choose_spec
  let eUnr := oUnrEquivOfDvd (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S
  let D_pkg_U := chartMapBaseRing D_pkg eUnr.symm rfl
  let w := exists_yTameUnr_iso_witness U hg c
  exact (ringKrullDim_stalk_chartOfOpenImmersion D_pkg_U w.choose.hom
    w.choose_spec.choose_spec.choose_spec.1).trans_le
    (ringKrullDim_chartMapBaseRing D_pkg eUnr.symm rfl
      (FormalCuspChartData.ringKrullDim_stalk_le_ofPkgStandardCuspData pkg hpb d
        exζT.choose exζT.choose_spec))

/-- The cusp point of `standardCuspChart_Y_tame_unr_cusp U hg c` maps into `rmAugCuspLocus`. -/
theorem standardCuspChart_Y_tame_unr_cusp_c_mem_cuspLocus
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c)
        (prY_tame_unr U c (standardCuspChart_Y_tame_unr_cusp U hg c).c) ∈
      rmAugCuspLocus (U.G.C0_aug c) := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let Sc := tameLocalSetupOfSetup U c
  let : IsAdicComplete (maximalIdeal Sc.OUnr) Sc.OUnr := Sc.isAdicComplete_oUnr
  let Gc := tameGlobalSetupOfSetup U c
  let pkg := tamePkgOfSetup U hg c
  let hpb :
      letI : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) :=
        isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
      letI : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) :=
        isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
      IsPullback pkg.p_unr pkg.toBase_unr (rmMinCompactAugBase Gc.X Gc.C_aug)
        (Spec.map (CommRingCat.ofHom Sc.toUnr)) :=
    IsPullback.of_hasPullback _ _
  let exζ₁ := exists_zetaLevelTorsionComplex_in_oGlob (P.t c) (U.G.he c) odd_one (U.G.hr c)
    (U.G.i c) U.G.M_glob m_aux ((U.G.hM_dvd_lev c).trans (dvd_mul_right U.G.M_glob m_aux))
  let exζT := exists_zetaLevelComplex_in_oGlob (P.t c) (U.G.e c) 1 (U.G.r c)
    U.G.M_glob m_aux (U.G.hM_dvd_base c)
  let d : PkgStandardCuspData pkg :=
    (exists_pkgStandardCuspData pkg hpb exζ₁.choose exζ₁.choose_spec exζT.choose exζT.choose_spec).some
  let w := exists_yTameUnr_iso_witness U hg c
  let eY := w.choose
  let eY_glob := w.choose_spec.choose
  let eC0 := w.choose_spec.choose_spec.choose
  obtain ⟨_, heY_pr, heY_null, heC0_proj⟩ := w.choose_spec.choose_spec.choose_spec
  have hc_eq : (standardCuspChart_Y_tame_unr_cusp U hg c).c = eY.hom d.c := rfl
  have himg : rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c)
      (prY_tame_unr U c (standardCuspChart_Y_tame_unr_cusp U hg c).c) =
      eC0.hom (rmMinCompactAugToNull Gc.X Gc.C_aug (pkg.p_unr d.c)) := by
    rw [hc_eq, ← Scheme.Hom.comp_apply (f := eY.hom), heY_pr, Scheme.Hom.comp_apply,
      ← Scheme.Hom.comp_apply (f := eY_glob.hom), heY_null, Scheme.Hom.comp_apply]
  rw [himg]
  change ((U.G.C0_aug c).proj ()).left (eC0.hom (rmMinCompactAugToNull Gc.X Gc.C_aug (pkg.p_unr d.c))) ∈
    rmAugCuspCharLocus U.G.OGlob _
  rw [← Scheme.Hom.comp_apply, heC0_proj, Scheme.Hom.comp_apply]
  refine mem_rmAugCuspCharLocus_of_proj_fst (Limits.prod.map_fst _ _) ?_
  let z₀ := rmMinCompactAugToNull Gc.X Gc.C_aug (pkg.p_unr d.c)
  change z₀ ∈ rmAugCuspLocus Gc.C0_aug
  let : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) := isDomain_cycAway _ _
  let : IsDedekindDomain (OGlob (tameMT U c) U.G.M_glob m_aux) := isDedekindDomain_cycAway _ _
  have : Sc.𝔭.IsMaximal := Ideal.IsPrime.isMaximal Sc.h𝔭_prime Sc.h𝔭_ne_bot
  let hU := Classical.choose ((isProjEmbedding_rmAugC0Bundle Gc.C0_aug).exists_affine_chart (Sum.inl 0))
  let ev := FormalQSeries.constCoeffHom.comp ((FormalRingQ0 _ _ _ _).subtype.comp
    (rmAugNullChartToFormalRingQ0 Gc.hιO exζT.choose exζT.choose_spec Gc.C0_aug))
  let c₀ : PrimeSpectrum Γ(Gc.C0_aug.scheme.left, (rmAugC0Bundle Gc.C0_aug).opens (Sum.inl 0)) :=
    ⟨Ideal.comap ev Sc.𝔭, Ideal.comap_isPrime ev Sc.𝔭⟩
  have hz₀_mem : z₀ ∈ (rmAugC0Bundle Gc.C0_aug).opens (Sum.inl 0) := d.hc_mem
  have hp_eq : hU.primeIdealOf ⟨z₀, hz₀_mem⟩ = c₀ := by
    refine PrimeSpectrum.ext (Ideal.ext fun b ↦ ?_)
    rw [mem_primeIdealOf_iff_not_isUnit_germ hU hz₀_mem b]
    change ¬ IsUnit (Gc.C0_aug.scheme.left.presheaf.germ _ z₀ hz₀_mem b) ↔ ev b ∈ Sc.𝔭
    let ν := rmMinCompactAugToNull Gc.X Gc.C_aug
    have h1 : IsUnit (Gc.C0_aug.scheme.left.presheaf.germ _ z₀ hz₀_mem b) ↔
        IsUnit (pkg.Y_unr.presheaf.germ (pkg.p_unr ⁻¹ᵁ (ν ⁻¹ᵁ _)) d.c d.hc_mem
          (pkg.p_unr.app (ν ⁻¹ᵁ _) (ν.app _ b))) := by
      have hgerm1 : (pkg.p_unr.stalkMap d.c).hom
            ((rmMinCompactAug Gc.X Gc.C_aug).presheaf.germ
              (ν ⁻¹ᵁ (rmAugC0Bundle Gc.C0_aug).opens (Sum.inl 0)) (pkg.p_unr d.c) d.hc_mem
              (ν.app _ b)) =
          pkg.Y_unr.presheaf.germ _ d.c d.hc_mem (pkg.p_unr.app (ν ⁻¹ᵁ _) (ν.app _ b)) :=
        Scheme.Hom.germ_stalkMap_apply pkg.p_unr
          (ν ⁻¹ᵁ (rmAugC0Bundle Gc.C0_aug).opens (Sum.inl 0)) d.c d.hc_mem (ν.app _ b)
      have hgerm2 : (ν.stalkMap (pkg.p_unr d.c)).hom (Gc.C0_aug.scheme.left.presheaf.germ _ z₀ hz₀_mem b) =
          (rmMinCompactAug Gc.X Gc.C_aug).presheaf.germ
            (ν ⁻¹ᵁ (rmAugC0Bundle Gc.C0_aug).opens (Sum.inl 0)) (pkg.p_unr d.c) d.hc_mem
            (ν.app _ b) :=
        Scheme.Hom.germ_stalkMap_apply ν _ (pkg.p_unr d.c) d.hc_mem b
      rw [← hgerm1, ← hgerm2]
      exact ⟨fun h ↦ (h.map _).map _, fun h ↦ isUnit_of_map_unit _ _ (isUnit_of_map_unit _ _ h)⟩
    have h2 : IsUnit (pkg.Y_unr.presheaf.germ _ d.c d.hc_mem (pkg.p_unr.app (ν ⁻¹ᵁ _) (ν.app _ b))) ↔
        IsUnit (d.φ_unr (pkg.p_unr.app (ν ⁻¹ᵁ _) (ν.app _ b))) := by
      rw [← d.hψ_germ]
      exact ⟨fun h ↦ h.map d.ψ, fun h ↦ isUnit_of_map_unit d.ψ _ h⟩
    have h3 : IsUnit (d.φ_unr (pkg.p_unr.app (ν ⁻¹ᵁ _) (ν.app _ b))) ↔ IsUnit (Sc.toUnr (ev b)) := by
      rw [d.hφ_C0 exζT.choose exζT.choose_spec b, isUnit_iff_constCoeff_formalRingQ0Lat]
      have hconst :
          ((rmAugToTorsionQ0Lat (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c) Sc.OUnr
            (formalRingQ0Map (rmAugQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c))
              (rmAugCuspUnitSubgroup (P.t c) (U.G.e c) 1 (U.G.r c))
              (rmAugCuspUnitSubgroup_le_totPos (P.t c) (U.G.e c) 1 (U.G.r c)) Sc.toUnr
              (rmAugNullChartToFormalRingQ0 Gc.hιO exζT.choose exζT.choose_spec Gc.C0_aug b))).1.1.coeff
            (PosSupport.zero (rmLevelTorsionQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c)))) =
          Sc.toUnr (ev b) := by
        change (formalQSeriesOfLe
            (rmAugQLattice_le_rmLevelTorsionQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c))
            Sc.OUnr _).coeff (PosSupport.zero _) = _
        dsimp only [formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        have h0 : (PosSupport.zero (rmLevelTorsionQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c)) : F) ∈
            (rmAugQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) : FractionalIdeal (𝓞 F)⁰ F) :=
          FractionalIdeal.zero_mem _
        rw [dite_eq_left h0]; rfl
      rw [hconst]
    have h4 : ¬ IsUnit (Sc.toUnr (ev b)) ↔ ev b ∈ Sc.𝔭 := by
      rw [← mem_nonunits_iff, ← mem_maximalIdeal]
      have : Sc.toUnr (ev b) ∈ maximalIdeal Sc.OUnr ↔
          algebraMap _ Sc.RLoc (ev b) ∈ maximalIdeal Sc.RLoc := by
        change (algebraMap Sc.RLoc Sc.OUnr) (algebraMap _ Sc.RLoc (ev b)) ∈ maximalIdeal Sc.OUnr ↔ _
        simp only [mem_maximalIdeal, mem_nonunits_iff]
        exact ⟨fun h hu ↦ h (hu.map _), fun h hu ↦ h (isUnit_of_map_unit _ _ hu)⟩
      have hunder : Ideal.comap (algebraMap (OGlob (tameMT U c) U.G.M_glob m_aux) Sc.RLoc)
          (maximalIdeal Sc.RLoc) = Sc.𝔭 :=
        IsLocalization.AtPrime.under_maximalIdeal Sc.RLoc Sc.𝔭
      rw [this, ← Ideal.mem_comap (f := algebraMap _ Sc.RLoc), hunder]
    rw [h1, h2, h3, h4]
  have hz₀_eq : z₀ = hU.fromSpec c₀ := by
    rw [← hp_eq]; exact (hU.fromSpec_primeIdealOf ⟨z₀, hz₀_mem⟩).symm
  rw [hz₀_eq]
  exact cuspPoint_mem_rmAugCuspLocus (by have := U.G.hr3 c; omega)
    Gc.hιO exζT.choose exζT.choose_spec Gc.C0_aug Sc.𝔭

end TameCuspLocus

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
