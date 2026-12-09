module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.TameCuspLocus
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CompletionCuspSep
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.ProperChartAugIdeal
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.ProperSecCuspLocus
import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.AugIdealTransfer
import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.PkgAugIdealPrime
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.AugIdealTransferExtra
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.ProperSecCuspLocusTame
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Augmentation Ideal Prime Containment on Tame `Y_tame_unr` Cusp Charts

Isolates the `tamePkgOfSetup` + `exists_yTameUnr_iso_witness` prime-containment transfer into
two small, focused theorems so `AugIdealSameOrb` stays lightweight:
1. `augIdeal_le_prime_of_pkgStandardCusp_and_cuspLocus`: `FormalRingQ0Lat.augIdeal ≤ Q_pkg` on
   `D_pkg := FormalCuspChartData.ofPkgStandardCuspData ...` from `rmAugCuspLocus` membership.
2. `augIdeal_le_prime_of_tame_cusp`: transports (1) along `eY : pkg.Y_unr ≅ Y_tame_unr U c` and
   `eUnr.symm : Sc.OUnr ≃+* U.S.OUnr` to `standardCuspChart_Y_tame_unr_cusp U hg c`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.Excellence New New.Variety.ThetaNull
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly

section TameCuspAugIdeal

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private theorem specMap_fromSpec_eq_tame {X Y : Scheme.{0}} (f : X ⟶ Y) {U : Y.Opens}
    {V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h_eq : f ⁻¹ᵁ U = V)
    (g : Γ(Y, U) →+* Γ(X, V)) (hg : HEq g (f.app U).hom) :
    Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec = hV.fromSpec ≫ f := by
  subst h_eq; rw [eq_of_heq hg]
  change Spec.map (f.app U) ≫ hU.fromSpec = hV.fromSpec ≫ f
  simpa only [Scheme.Hom.appLE_eq_app] using hU.SpecMap_appLE_fromSpec f hV le_rfl

/-- Transfers `augIdeal ≤ Q_pkg` on `D_pkg := FormalCuspChartData.ofPkgStandardCuspData ...`
from `rmAugCuspLocus` membership of `(sec_pkg ≫ pkg.p_unr ≫ rmMinCompactAugToNull ...) (genericPoint _)`. -/
theorem augIdeal_le_prime_of_pkgStandardCusp_and_cuspLocus
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (c : NarrowClassGroup F)
    (hpb :
      let Sc := tameLocalSetupOfSetup U c
      let Gc := tameGlobalSetupOfSetup U c
      let pkg := tamePkgOfSetup U hg c
      letI : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) :=
        isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
      letI : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) :=
        isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
      IsPullback pkg.p_unr pkg.toBase_unr (rmMinCompactAugBase Gc.X Gc.C_aug)
        (Spec.map (CommRingCat.ofHom Sc.toUnr)))
    (d : PkgStandardCuspData (tamePkgOfSetup U hg c))
    (ζ_T : (OGlob (tameMT U c) U.G.M_glob m_aux)ˣ)
    (hζ_T : (tameGlobalSetupOfSetup U c).ιO (ζ_T : OGlob (tameMT U c) U.G.M_glob m_aux) =
      (zetaLevelComplex (P.t c) (U.G.e c) 1 (U.G.r c) : ℂ))
    (sec_pkg : Spec (.of (tameLocalSetupOfSetup U c).OUnr) ⟶ (tamePkgOfSetup U hg c).Y_unr)
    (hsec_pkg_pt : sec_pkg (closedPoint (tameLocalSetupOfSetup U c).OUnr) = d.c)
    (hcusp_pkg :
      let Sc := tameLocalSetupOfSetup U c
      let Gc := tameGlobalSetupOfSetup U c
      let pkg := tamePkgOfSetup U hg c
      (sec_pkg ≫ pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug)
        (genericPoint (Spec (.of Sc.OUnr))) ∈ rmAugCuspLocus Gc.C0_aug)
    (Q_pkg :
      let Sc := tameLocalSetupOfSetup U c
      letI : IsAdicComplete (maximalIdeal Sc.OUnr) Sc.OUnr := Sc.isAdicComplete_oUnr
      let D_pkg := FormalCuspChartData.ofPkgStandardCuspData (tamePkgOfSetup U hg c) hpb d ζ_T hζ_T
      Ideal D_pkg.T)
    [Q_pkg.IsPrime]
    (hQ_pkg :
      let Sc := tameLocalSetupOfSetup U c
      letI : IsAdicComplete (maximalIdeal Sc.OUnr) Sc.OUnr := Sc.isAdicComplete_oUnr
      let D_pkg := FormalCuspChartData.ofPkgStandardCuspData (tamePkgOfSetup U hg c) hpb d ζ_T hζ_T
      Q_pkg.comap (formalRingQ0LatAdicLiftHom D_pkg.ψ) =
        RingHom.ker (sectionCompletedEvalHom D_pkg sec_pkg hsec_pkg_pt)) :
    let Sc := tameLocalSetupOfSetup U c
    letI : IsAdicComplete (maximalIdeal Sc.OUnr) Sc.OUnr := Sc.isAdicComplete_oUnr
    FormalRingQ0Lat.augIdeal Sc.OUnr ≤ Q_pkg := by
  let Sc := tameLocalSetupOfSetup U c
  let : IsAdicComplete (maximalIdeal Sc.OUnr) Sc.OUnr := Sc.isAdicComplete_oUnr
  let Gc := tameGlobalSetupOfSetup U c
  let pkg := tamePkgOfSetup U hg c
  let D_pkg := FormalCuspChartData.ofPkgStandardCuspData pkg hpb d ζ_T hζ_T
  have hsec_pkg_pt' : sec_pkg (closedPoint Sc.OUnr) = D_pkg.c := hsec_pkg_pt
  refine augIdeal_le_prime_of_pkgStandardCusp pkg hpb d ζ_T hζ_T ?_
  let V₀_glob := (rmAugC0Bundle Gc.C0_aug).opens (Sum.inl 0)
  let hU_glob := Classical.choose ((isProjEmbedding_rmAugC0Bundle Gc.C0_aug).exists_affine_chart (Sum.inl 0))
  let g_glob0 : Γ(Gc.C0_aug.scheme.left, V₀_glob) →+* pkg.Y_unr.presheaf.stalk D_pkg.c :=
    (pkg.Y_unr.presheaf.germ _ D_pkg.c D_pkg.hc_mem).hom.comp
      ((pkg.p_unr.app ((rmMinCompactAugToNull Gc.X Gc.C_aug) ⁻¹ᵁ V₀_glob)).hom.comp
        ((rmMinCompactAugToNull Gc.X Gc.C_aug).app V₀_glob).hom)
  let Φ₀ := formalRingQ0LatAdicLiftHom D_pkg.ψ
  let R_cusp := pkg.Y_unr.presheaf.stalk D_pkg.c
  let P_glob := Q_pkg.comap (Φ₀.comp
    ((algebraMap R_cusp (AdicCompletion (maximalIdeal R_cusp) R_cusp)).comp g_glob0))
  have hP_glob_eq : P_glob =
      RingHom.ker ((sectionStalkEvalHom D_pkg sec_pkg hsec_pkg_pt').comp g_glob0) := by
    ext b
    change (formalRingQ0LatAdicLiftHom D_pkg.ψ)
        (AdicCompletion.of (maximalIdeal R_cusp) R_cusp (g_glob0 b)) ∈ Q_pkg ↔ _
    rw [← Ideal.mem_comap (f := formalRingQ0LatAdicLiftHom D_pkg.ψ), hQ_pkg, RingHom.mem_ker,
      RingHom.mem_ker, RingHom.comp_apply]
    change (sectionCompletedEvalHom D_pkg sec_pkg hsec_pkg_pt')
        (AdicCompletion.of (maximalIdeal (pkg.Y_unr.presheaf.stalk D_pkg.c))
          (pkg.Y_unr.presheaf.stalk D_pkg.c) (g_glob0 b)) = 0 ↔
      (sectionStalkEvalHom D_pkg sec_pkg hsec_pkg_pt') (g_glob0 b) = 0
    rw [sectionCompletedEvalHom_of]
  let sec_C0 : Spec (.of Sc.OUnr) ⟶ Gc.C0_aug.scheme.left :=
    sec_pkg ≫ pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug
  have hsec_C0_fromSpec :
      Spec.map (CommRingCat.ofHom ((sectionStalkEvalHom D_pkg sec_pkg hsec_pkg_pt').comp g_glob0)) ≫
          hU_glob.fromSpec = sec_C0 := by
    let f_pkg : Γ(Gc.C0_aug.scheme.left, V₀_glob) →+* Γ(pkg.Y_unr, D_pkg.W) :=
      ((pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug).app V₀_glob).hom
    have hcomp_open : (sectionStalkEvalHom D_pkg sec_pkg hsec_pkg_pt').comp g_glob0 =
        (sectionOpenEvalHom D_pkg sec_pkg hsec_pkg_pt').comp f_pkg := by
      refine RingHom.ext fun b ↦ ?_
      change sectionStalkEvalHom D_pkg sec_pkg hsec_pkg_pt'
          (pkg.Y_unr.presheaf.germ D_pkg.W D_pkg.c D_pkg.hc_mem (f_pkg b)) =
        sectionOpenEvalHom D_pkg sec_pkg hsec_pkg_pt' (f_pkg b)
      exact sectionStalkEvalHom_germ D_pkg sec_pkg hsec_pkg_pt' (f_pkg b)
    rw [hcomp_open, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    have hW1 : Spec.map (CommRingCat.ofHom f_pkg) ≫ hU_glob.fromSpec =
        D_pkg.hW.fromSpec ≫ pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug :=
      specMap_fromSpec_eq_tame (pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug)
        hU_glob D_pkg.hW rfl f_pkg HEq.rfl
    rw [hW1, ← Category.assoc, specMap_sectionOpenEvalHom D_pkg sec_pkg hsec_pkg_pt']
  have hspec_eq : hU_glob.fromSpec ⟨P_glob, Ideal.comap_isPrime _ Q_pkg⟩ =
      sec_C0 (genericPoint (Spec (.of Sc.OUnr))) := by
    have hgen : Spec.map (CommRingCat.ofHom ((sectionStalkEvalHom D_pkg sec_pkg hsec_pkg_pt').comp g_glob0))
        (genericPoint (Spec (.of Sc.OUnr))) = ⟨P_glob, Ideal.comap_isPrime _ Q_pkg⟩ := by
      apply PrimeSpectrum.ext; ext b
      change ((sectionStalkEvalHom D_pkg sec_pkg hsec_pkg_pt').comp g_glob0) b ∈
          (genericPoint (Spec (.of Sc.OUnr))).asIdeal ↔ b ∈ P_glob
      rw [congrArg PrimeSpectrum.asIdeal (genericPoint_eq_bot_of_affine (.of Sc.OUnr)), hP_glob_eq]
      change ((sectionStalkEvalHom D_pkg sec_pkg hsec_pkg_pt').comp g_glob0) b ∈
          (⊥ : Ideal Sc.OUnr) ↔ _
      rw [Ideal.mem_bot, RingHom.mem_ker]
    rw [← hgen, ← Scheme.Hom.comp_apply, hsec_C0_fromSpec]
  change hU_glob.fromSpec ⟨P_glob, Ideal.comap_isPrime _ Q_pkg⟩ ∈ rmAugCuspLocus Gc.C0_aug
  rw [hspec_eq]
  exact hcusp_pkg

/-- Transfers `augIdeal ≤ Q_Z` on `standardCuspChart_Y_tame_unr_cusp U hg c` from
`rmAugCuspLocus` membership of `(sec_Z ≫ prY_tame_unr U c ≫ rmMinCompactAugToNull ...) (genericPoint _)`. -/
theorem augIdeal_le_prime_of_tame_cusp
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (c : NarrowClassGroup F)
    (sec_Z : Spec (.of U.S.OUnr) ⟶ Y_tame_unr U c)
    (hptZ :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      sec_Z (closedPoint U.S.OUnr) = (standardCuspChart_Y_tame_unr_cusp U hg c).c)
    (hcusp_Z : (sec_Z ≫ prY_tame_unr U c ≫ rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c))
      (genericPoint (Spec (.of U.S.OUnr))) ∈ rmAugCuspLocus (U.G.C0_aug c))
    (Q_Z :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      Ideal (standardCuspChart_Y_tame_unr_cusp U hg c).T)
    [Q_Z.IsPrime]
    (hQ_Z :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      let D_Z := standardCuspChart_Y_tame_unr_cusp U hg c
      Q_Z.comap (formalRingQ0LatAdicLiftHom D_Z.ψ) =
        RingHom.ker (sectionCompletedEvalHom D_Z sec_Z hptZ)) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    FormalRingQ0Lat.augIdeal U.S.OUnr ≤ Q_Z := by
  let Sc := tameLocalSetupOfSetup U c
  let : IsAdicComplete (maximalIdeal Sc.OUnr) Sc.OUnr := Sc.isAdicComplete_oUnr
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let Gc := tameGlobalSetupOfSetup U c
  let pkg := tamePkgOfSetup U hg c
  have : IsLocallyNoetherian pkg.Y_unr :=
    have : IsProper pkg.toBase_unr := pkg.h_proper
    LocallyOfFiniteType.isLocallyNoetherian pkg.toBase_unr
  have _ : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
  have _ : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let hpb : IsPullback pkg.p_unr pkg.toBase_unr (rmMinCompactAugBase Gc.X Gc.C_aug)
      (Spec.map (CommRingCat.ofHom Sc.toUnr)) := IsPullback.of_hasPullback _ _
  let exζ₁ := exists_zetaLevelTorsionComplex_in_oGlob (P.t c) (U.G.he c) odd_one (U.G.hr c)
    (U.G.i c) U.G.M_glob m_aux ((U.G.hM_dvd_lev c).trans (dvd_mul_right U.G.M_glob m_aux))
  let exζT := exists_zetaLevelComplex_in_oGlob (P.t c) (U.G.e c) 1 (U.G.r c)
    U.G.M_glob m_aux (U.G.hM_dvd_base c)
  let d : PkgStandardCuspData pkg :=
    (exists_pkgStandardCuspData pkg hpb exζ₁.choose exζ₁.choose_spec exζT.choose exζT.choose_spec).some
  let D_pkg := FormalCuspChartData.ofPkgStandardCuspData pkg hpb d exζT.choose exζT.choose_spec
  let eO := cycAwayIsoOfDvd (U.G.M_glob * m_aux) (tameD U c) (tame_dvd_left U c) (tame_dvd_sq U c)
  let eUnr := oUnrEquivOfDvd (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S
  let D_pkg_U := chartMapBaseRing D_pkg eUnr.symm rfl
  let w := exists_yTameUnr_iso_witness U hg c
  let eY := w.choose; let eY_glob := w.choose_spec.choose; let eC0 := w.choose_spec.choose_spec.choose
  obtain ⟨heY_base, heY_pr, heY_null, heC0_proj⟩ := w.choose_spec.choose_spec.choose_spec
  let sec_pkg_U := sec_Z ≫ eY.inv
  have hsec_pkg_U : sec_pkg_U ≫ eY.hom = sec_Z := by
    dsimp only [sec_pkg_U]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let Q_Z' : Ideal (chartOfOpenImmersion D_pkg_U eY.hom heY_base).T := Q_Z
  have _ : Q_Z'.IsPrime := ‹Q_Z.IsPrime›
  refine @augIdeal_le_prime_ofOpenImmersion F _ _ _ U.S.OUnr _ _ _ _ _ _ _ _
    D_pkg_U eY.hom inferInstance heY_base sec_Z hptZ sec_pkg_U hsec_pkg_U ?_ Q_Z' ‹Q_Z'.IsPrime› hQ_Z
  intro hpt_pkg_U Q_U hQ_Up hQ_U
  have _ : Q_U.IsPrime := hQ_Up
  refine augIdeal_le_prime_of_chartMapBaseRing D_pkg eUnr.symm rfl sec_pkg_U hpt_pkg_U ?_ Q_U hQ_U
  intro sec_pkg hpt_pkg Q_pkg hQ_pkgp hQ_pkg
  have _ : Q_pkg.IsPrime := hQ_pkgp
  have hcusp_pkg : (sec_pkg ≫ pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug)
      (genericPoint (Spec (.of Sc.OUnr))) ∈ rmAugCuspLocus Gc.C0_aug := by
    have heC0_sec : (sec_pkg ≫ pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug) ≫ eC0.hom =
        Spec.map (CommRingCat.ofHom eUnr.toRingHom) ≫ sec_Z ≫ prY_tame_unr U c ≫
          rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c) := by
      calc (Spec.map (CommRingCat.ofHom eUnr.toRingHom) ≫ sec_Z ≫ eY.inv) ≫
            pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug ≫ eC0.hom
          = Spec.map (CommRingCat.ofHom eUnr.toRingHom) ≫ sec_Z ≫
              (eY.inv ≫ pkg.p_unr ≫ eY_glob.hom) ≫ rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c) := by
            rw [← heY_null]; simp only [Category.assoc]; rfl
        _ = Spec.map (CommRingCat.ofHom eUnr.toRingHom) ≫ sec_Z ≫ prY_tame_unr U c ≫
              rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c) := by
            rw [show eY.inv ≫ pkg.p_unr ≫ eY_glob.hom = prY_tame_unr U c from by
              rw [Iso.inv_comp_eq, heY_pr]]
    have heC0_mem : eC0.hom ((sec_pkg ≫ pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug)
        (genericPoint (Spec (.of Sc.OUnr)))) ∈ rmAugCuspLocus (U.G.C0_aug c) := by
      rw [← Scheme.Hom.comp_apply, heC0_sec, Scheme.Hom.comp_apply]
      have hgen_map : Spec.map (CommRingCat.ofHom eUnr.toRingHom)
          (genericPoint (Spec (.of Sc.OUnr))) = genericPoint (Spec (.of U.S.OUnr)) := by
        rw [genericPoint_eq_bot_of_affine (.of Sc.OUnr), genericPoint_eq_bot_of_affine (.of U.S.OUnr)]
        apply PrimeSpectrum.ext
        change Ideal.comap eUnr.toRingHom ⊥ = ⊥
        ext z
        simp only [Ideal.mem_comap, Ideal.mem_bot]
        exact map_eq_zero_iff eUnr.toRingHom eUnr.injective
      rw [hgen_map]; exact hcusp_Z
    change ((Gc.C0_aug.proj ()).left) ((sec_pkg ≫ pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug)
        (genericPoint (Spec (.of Sc.OUnr)))) ∈
      rmAugCuspCharLocus (OGlob (tameMT U c) U.G.M_glob m_aux) _
    have hfst : (Limits.prod.fst : ProjSpace _ ⨯ Spec (.of U.G.OGlob) ⟶ _)
          (((U.G.C0_aug c).proj ()).left (eC0.hom ((sec_pkg ≫ pkg.p_unr ≫
            rmMinCompactAugToNull Gc.X Gc.C_aug) (genericPoint (Spec (.of Sc.OUnr)))))) =
        (Limits.prod.fst : ProjSpace _ ⨯ Spec (.of (OGlob (tameMT U c) U.G.M_glob m_aux)) ⟶ _)
          ((Gc.C0_aug.proj ()).left ((sec_pkg ≫ pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug)
            (genericPoint (Spec (.of Sc.OUnr))))) :=
      congrArg (fun f : Gc.C0_aug.scheme.left ⟶ _ ↦ f ((sec_pkg ≫ pkg.p_unr ≫
          rmMinCompactAugToNull Gc.X Gc.C_aug) (genericPoint (Spec (.of Sc.OUnr)))))
        (show eC0.hom ≫ ((U.G.C0_aug c).proj ()).left ≫ Limits.prod.fst =
            (Gc.C0_aug.proj ()).left ≫ Limits.prod.fst by
          rw [← Category.assoc, heC0_proj, Category.assoc, Limits.prod.map_fst, Category.comp_id])
    exact mem_rmAugCuspCharLocus_of_fst_eq hfst heC0_mem
  exact augIdeal_le_prime_of_pkgStandardCusp_and_cuspLocus U hg c hpb d exζT.choose exζT.choose_spec
    sec_pkg hpt_pkg hcusp_pkg Q_pkg hQ_pkg

end TameCuspAugIdeal

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
