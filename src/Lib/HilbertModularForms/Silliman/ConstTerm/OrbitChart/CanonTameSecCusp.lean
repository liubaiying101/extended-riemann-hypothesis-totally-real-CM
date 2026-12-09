module

public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.AugIdealPrime
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.CanonTameCuspLocus
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonYTameUnrChart
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Generic-Point Cusp-Locus Membership for `canonYTameUnrChart` (`CanonTameSecCusp`)

`canonYTameUnrChart_sec_mem_cuspLocus`: the chart section `(canonYTameUnrChart U hg c).section_`
composed with `prY_tame_unr U c ≫ rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c)` maps
`genericPoint (Spec (.of U.S.OUnr))` into `rmAugCuspLocus (U.G.C0_aug c)`.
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
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.LineBundle New.ProjSpace New.Variety New.Variety.ThetaNull Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section CanonTameSecCusp

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma mem_rmAugCuspCharLocus_of_proj_fst' {O₁ O₂ T : Type} [CommRing O₁] [CommRing O₂]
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
    exact ⟨H, hH, a, by change _ ∈ ProjectiveSpectrum.zeroLocus _ _; rw [hfst]; exact ha⟩

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma canonYTameGlobalIso_heC0_proj' (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    let eO := cycAwayIsoOfDvd (U.G.M_glob * m_aux) (tameD U c) (tame_dvd_left U c) (tame_dvd_sq U c)
    (canonYTameGlobalIso U c).eC0.hom ≫ ((U.G.C0_aug c).proj ()).left =
      ((tameGlobalSetupOfSetup U c).C0_aug.proj ()).left ≫
        Limits.prod.map (𝟙 _) (specIsoOfRingEquiv eO).hom := by
  intro eO
  let Gc := tameGlobalSetupOfSetup U c
  let iso := canonYTameGlobalIso U c
  let fO : Spec (.of (OGlob (tameMT U c) U.G.M_glob m_aux)) ≅ Spec (.of U.G.OGlob) :=
    specIsoOfRingEquiv eO
  have hι_comp : Gc.ιO.comp eO.toRingHom = U.G.ιO := by
    rw [U.G.hιO_eq]
    exact cycAwayComplexHom_comp_cycAwayIsoOfDvd (U.G.M_glob * m_aux) (tameD U c)
      (tame_dvd_left U c) (tame_dvd_sq U c)
  have hp_base : Spec.map (CommRingCat.ofHom Gc.ιO) ≫ fO.hom =
      Spec.map (CommRingCat.ofHom U.G.ιO) := by
    dsimp only [fO, specIsoOfRingEquiv]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hι_comp]
  let prodIso : ProjSpace (RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1) ⊕ Unit) ⨯
        Spec (.of (OGlob (tameMT U c) U.G.M_glob m_aux)) ≅
      ProjSpace (RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1) ⊕ Unit) ⨯
        Spec (.of U.G.OGlob) :=
    Limits.prod.mapIso (Iso.refl _) fO
  have hprod_snd : prodIso.hom ≫ Limits.prod.snd = Limits.prod.snd ≫ fO.hom :=
    Limits.prod.map_snd _ _
  have hprod_inv_snd : prodIso.inv ≫ Limits.prod.snd = Limits.prod.snd ≫ fO.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hprod_snd, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hpt_C0 (τ : HilbertHalfSpace F) :
      (rmAugNullCoordPoint (P.t c) (U.G.he c) odd_one (U.G.hr c) (by have := U.G.hr3 c; omega)
          Gc.ιO τ).left ≫ prodIso.hom =
        (rmAugNullCoordPoint (P.t c) (U.G.he c) odd_one (U.G.hr c) (by have := U.G.hr3 c; omega)
          U.G.ιO τ).left := by
    let p₁ := rmAugNullCoordPoint (P.t c) (U.G.he c) odd_one (U.G.hr c)
      (by have := U.G.hr3 c; omega) Gc.ιO τ
    let p₂ := rmAugNullCoordPoint (P.t c) (U.G.he c) odd_one (U.G.hr c)
      (by have := U.G.hr3 c; omega) U.G.ιO τ
    have hbase : (p₁.left ≫ prodIso.hom) ≫ Limits.prod.snd = p₂.left ≫ Limits.prod.snd :=
      (Category.assoc _ _ _).trans ((congrArg (p₁.left ≫ ·) hprod_snd).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fO.hom) p₁.w).trans
          (hp_base.trans p₂.w.symm))))
    have hc1 := rmAugNullCoordPoint_isHomogeneousCoords (P.t c) (U.G.he c) odd_one (U.G.hr c)
      (by have := U.G.hr3 c; omega) Gc.ιO τ
    have hc2 := rmAugNullCoordPoint_isHomogeneousCoords (P.t c) (U.G.he c) odd_one (U.G.hr c)
      (by have := U.G.hr3 c; omega) U.G.ιO τ
    have hc1' : ((ProjSpace.hyperplaneBundle _).pull Limits.prod.fst).IsHomogeneousCoords
        (p₁.left ≫ prodIso.hom) (rmAugNullCoords (P.t c) (U.G.e c) 1 (U.G.r c) τ) := by
      rw [IsHomogeneousCoords.pull_iff, Category.assoc]
      dsimp only [prodIso]
      rw [Limits.prod.mapIso_hom, Limits.prod.map_fst, Iso.refl_hom, Category.comp_id]
      exact IsHomogeneousCoords.pull_iff.mp hc1
    exact isProjEmbedding_projSpace.eq_of_isHomogeneousCoords hbase hc1' hc2
      (LineBundle.exists_landsIn _ _)
  let G : Over (Spec (.of (OGlob (tameMT U c) U.G.M_glob m_aux))) :=
    Over.mk (Limits.prod.snd :
      ProjSpace (RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1) ⊕ Unit) ⨯
        Spec (.of (OGlob (tameMT U c) U.G.M_glob m_aux)) ⟶ _)
  have hG_proper : IsProper G.hom := isProjEmbedding_projSpace.isProper
  have hG_sep : IsSeparated G.hom := inferInstance
  let lhs : Gc.C0_aug.scheme ⟶ G :=
    Over.homMk (iso.eC0.hom ≫ ((U.G.C0_aug c).proj ()).left ≫ prodIso.inv) <| by
      rw [Category.assoc, Category.assoc]
      change iso.eC0.hom ≫ ((U.G.C0_aug c).proj ()).left ≫ prodIso.inv ≫ Limits.prod.snd =
        Gc.C0_aug.scheme.hom
      rw [hprod_inv_snd, ← Category.assoc ((U.G.C0_aug c).proj ()).left,
        show ((U.G.C0_aug c).proj ()).left ≫ Limits.prod.snd = (U.G.C0_aug c).scheme.hom from
          Over.w ((U.G.C0_aug c).proj ()),
        ← Category.assoc, iso.heC0_base, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let rhs : Gc.C0_aug.scheme ⟶ G := Gc.C0_aug.proj ()
  have hlhs_eq : lhs = rhs :=
    New.IsSeparatingFamily.hom_ext Gc.C0_aug.isSeparatingFamily fun τ ↦ Over.OverMorphism.ext <| by
      change (Gc.C0_aug.point τ).left ≫ iso.eC0.hom ≫ ((U.G.C0_aug c).proj ()).left ≫ prodIso.inv =
        (Gc.C0_aug.point τ).left ≫ (Gc.C0_aug.proj ()).left
      have hpt : (Gc.C0_aug.point τ).left ≫ iso.eC0.hom = ((U.G.C0_aug c).point τ).left := by
        rw [← rmAugProjNull_comp_point Gc.C_aug τ, Over.comp_left, Category.assoc,
          ← iso.heCaug_null, ← Category.assoc,
          show ((Gc.C_aug).point τ).left = rcPointLeft Gc.C_aug τ from rfl,
          iso.heCaug_pt τ]
        exact congrArg Over.Hom.left (rmAugProjNull_comp_point (U.G.C_aug c) τ)
      rw [← Category.assoc, hpt, ← Category.assoc ((U.G.C0_aug c).point τ).left,
        ← Over.comp_left, (U.G.C0_aug c).point_comp_proj τ (),
        ← Over.comp_left, Gc.C0_aug.point_comp_proj τ ()]
      exact (Iso.comp_inv_eq prodIso).mpr (hpt_C0 τ).symm
  have hleft : (iso.eC0.hom ≫ ((U.G.C0_aug c).proj ()).left ≫ prodIso.inv) ≫ prodIso.hom =
      (Gc.C0_aug.proj ()).left ≫ prodIso.hom :=
    congrArg (fun m ↦ m.left ≫ prodIso.hom) hlhs_eq
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] at hleft
  simpa only [prodIso, Limits.prod.mapIso_hom, Iso.refl_hom] using hleft

private theorem chartMapBaseRing_section'
    {O₁ O₂ : Type} [CommRing O₁] [IsDomain O₁] [IsDiscreteValuationRing O₁]
    [IsAdicComplete (maximalIdeal O₁) O₁]
    [CommRing O₂] [IsDomain O₂] [IsDiscreteValuationRing O₂]
    [IsAdicComplete (maximalIdeal O₂) O₂]
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] {toBase₁ : Y ⟶ Spec (.of O₁)}
    (D : FormalCuspChartData (F := F) O₁ toBase₁) (e : O₁ ≃+* O₂)
    {toBase₂ : Y ⟶ Spec (.of O₂)}
    (hto : toBase₂ = toBase₁ ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom)) :
    (chartMapBaseRing D e hto).section_ =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ D.section_ := by
  dsimp only [FormalCuspChartData.section_, chartMapBaseRing, FormalCuspChartData.evalHom]
  have hev : (FormalRingQ0Lat.constCoeffHom O₂).comp
      ((formalRingQ0LatRingEquiv (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) e).toRingHom.comp D.φ) =
      e.toRingHom.comp ((FormalRingQ0Lat.constCoeffHom O₁).comp D.φ) :=
    RingHom.ext fun _ ↦ rfl
  rw [hev, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

private theorem specMap_fromSpec_eq' {X Y : Scheme.{0}} (f : X ⟶ Y) {U : Y.Opens}
    {V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h_eq : f ⁻¹ᵁ U = V)
    (g : Γ(Y, U) →+* Γ(X, V)) (hg : HEq g (f.app U).hom) :
    Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec = hV.fromSpec ≫ f := by
  subst h_eq; rw [eq_of_heq hg]
  change Spec.map (f.app U) ≫ hU.fromSpec = hV.fromSpec ≫ f
  simpa only [Scheme.Hom.appLE_eq_app] using hU.SpecMap_appLE_fromSpec f hV le_rfl

/-- The section of `canonYTameUnrChart U hg c` sends `genericPoint (Spec (.of U.S.OUnr))` into
`rmAugCuspLocus (U.G.C0_aug c)` along `prY_tame_unr U c ≫ rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c)`. -/
theorem canonYTameUnrChart_sec_mem_cuspLocus (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    ((canonYTameUnrChart U hg c).section_ ≫ prY_tame_unr U c ≫
        rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c))
        (genericPoint (Spec (.of U.S.OUnr))) ∈
      rmAugCuspLocus (U.G.C0_aug c) := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let Sc := tameLocalSetupOfSetup U c
  let _ : IsAdicComplete (maximalIdeal Sc.OUnr) Sc.OUnr := Sc.isAdicComplete_oUnr
  have _ : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) := isDomain_cycAway _ _
  have _ : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) := isNoetherianRing_cycAway _ _
  let Gc := tameGlobalSetupOfSetup U c
  let pkg := tamePkgOfSetup U hg c
  have _ : IsLocallyNoetherian pkg.Y_unr :=
    have : IsProper pkg.toBase_unr := pkg.h_proper
    LocallyOfFiniteType.isLocallyNoetherian pkg.toBase_unr
  let ζ_T := (canonYTameZetaT U c).1
  let hζ_T := (canonYTameZetaT U c).2
  let cd := canonYTamePkgCuspData U hg c
  let D_pkg := canonYTamePkgChart U hg c
  let iso := canonYTameGlobalIso U c
  let eY := canonYTameUnrIso U hg c iso
  let eUnr := oUnrEquivOfDvd (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S
  have hDZ_eq : (canonYTameUnrChart U hg c).section_ =
      Spec.map (CommRingCat.ofHom eUnr.symm.toRingHom) ≫ D_pkg.section_ ≫ eY.hom := by
    dsimp only [canonYTameUnrChart]
    rw [chartOfOpenImmersion_section]
    dsimp only [canonYTamePkgChartU]
    rw [chartMapBaseRing_section', Category.assoc]
  have hcomp_gen : ((canonYTameUnrChart U hg c).section_ ≫ prY_tame_unr U c ≫
        rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c))
        (genericPoint (Spec (.of U.S.OUnr))) =
      iso.eC0.hom ((D_pkg.section_ ≫ pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug)
        (genericPoint (Spec (.of Sc.OUnr)))) := by
    rw [hDZ_eq, Category.assoc, Category.assoc, ← Category.assoc eY.hom,
      canonYTameUnrIso_hom_fst U hg c iso, Category.assoc pkg.p_unr, iso.heY_toLo]
    simp only [Scheme.Hom.comp_apply]
    have hgen_map : Spec.map (CommRingCat.ofHom eUnr.symm.toRingHom)
        (genericPoint (Spec (.of U.S.OUnr))) = genericPoint (Spec (.of Sc.OUnr)) := by
      rw [genericPoint_eq_bot_of_affine (.of U.S.OUnr), genericPoint_eq_bot_of_affine (.of Sc.OUnr)]
      apply PrimeSpectrum.ext
      change Ideal.comap eUnr.symm.toRingHom ⊥ = ⊥
      ext z
      simp only [Ideal.mem_comap, Ideal.mem_bot]
      exact map_eq_zero_iff eUnr.symm.toRingHom eUnr.symm.injective
    rw [hgen_map]
  have hmem_pkg : (D_pkg.section_ ≫ pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug)
      (genericPoint (Spec (.of Sc.OUnr))) ∈ rmAugCuspLocus Gc.C0_aug := by
    let hU_glob := (isProjEmbedding_rmAugC0Bundle Gc.C0_aug).exists_affine_chart (Sum.inl 0) |>.choose
    let ev := FormalQSeries.constCoeffHom.comp ((FormalRingQ0 _ _ _ _).subtype.comp
      (rmAugNullChartToFormalRingQ0 Gc.hιO ζ_T hζ_T Gc.C0_aug))
    let c₀ : PrimeSpectrum Γ(Gc.C0_aug.scheme.left, (rmAugC0Bundle Gc.C0_aug).opens (Sum.inl 0)) :=
      ⟨RingHom.ker ev, Ideal.comap_isPrime ev ⊥⟩
    have hmem_pt : (D_pkg.section_ ≫ pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug)
        (genericPoint (Spec (.of Sc.OUnr))) = hU_glob.fromSpec c₀ := by
      have hev_eq : D_pkg.evalHom.comp ((pkg.p_unr.app _).hom.comp
          ((rmMinCompactAugToNull Gc.X Gc.C_aug).app _).hom) = Sc.toUnr.comp ev := by
        refine RingHom.ext fun b ↦ ?_
        change FormalRingQ0Lat.constCoeffHom Sc.OUnr (cd.d.φ_unr (pkg.p_unr.app _ _)) = Sc.toUnr (ev b)
        rw [cd.d.hφ_C0 ζ_T hζ_T b]
        change (if _ : (0 : F) ∈ (rmAugQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) :
            FractionalIdeal (𝓞 F)⁰ F) then Sc.toUnr (ev b) else 0) = Sc.toUnr (ev b)
        exact dite_eq_left (FractionalIdeal.zero_mem _)
      let f_pkg : Γ(Gc.C0_aug.scheme.left, (rmAugC0Bundle Gc.C0_aug).opens (Sum.inl 0)) →+*
          Γ(pkg.Y_unr, D_pkg.W) :=
        ((pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug).app _).hom
      have hW1 : Spec.map (CommRingCat.ofHom f_pkg) ≫ hU_glob.fromSpec =
          D_pkg.hW.fromSpec ≫ (pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug) :=
        specMap_fromSpec_eq' (pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug)
          hU_glob D_pkg.hW rfl f_pkg HEq.rfl
      have hsec_eq : D_pkg.section_ ≫ pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug =
          Spec.map (CommRingCat.ofHom (Sc.toUnr.comp ev)) ≫ hU_glob.fromSpec := by
        dsimp only [FormalCuspChartData.section_]
        rw [Category.assoc, ← hW1, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have hf_eq : D_pkg.evalHom.comp f_pkg = Sc.toUnr.comp ev := by
          dsimp only [f_pkg]; rw [Scheme.Hom.comp_app]; exact hev_eq
        rw [hf_eq]
      rw [hsec_eq, Scheme.Hom.comp_apply]; congr 1; apply PrimeSpectrum.ext; ext b
      change Sc.toUnr (ev b) ∈ (genericPoint (Spec (.of Sc.OUnr))).asIdeal ↔ ev b = 0
      rw [congrArg PrimeSpectrum.asIdeal (genericPoint_eq_bot_of_affine (.of Sc.OUnr))]
      change Sc.toUnr (ev b) ∈ (⊥ : Ideal Sc.OUnr) ↔ ev b = 0; rw [Ideal.mem_bot]
      exact ⟨fun h ↦ Sc.toUnr_injective (h.trans (map_zero Sc.toUnr).symm), fun h ↦ by rw [h, map_zero]⟩
    rw [hmem_pt]
    exact genericCuspPoint_mem_rmAugCuspLocus (hr3 := U.G.hr3 c) Gc.hιO ζ_T hζ_T Gc.C0_aug
  rw [hcomp_gen]
  change ((U.G.C0_aug c).proj ()).left (iso.eC0.hom ((D_pkg.section_ ≫ pkg.p_unr ≫
      rmMinCompactAugToNull Gc.X Gc.C_aug) (genericPoint (Spec (.of Sc.OUnr))))) ∈
    rmAugCuspCharLocus U.G.OGlob _
  rw [← Scheme.Hom.comp_apply, canonYTameGlobalIso_heC0_proj' U c, Scheme.Hom.comp_apply]
  exact mem_rmAugCuspCharLocus_of_proj_fst' (Limits.prod.map_fst _ _) hmem_pkg

end CanonTameSecCusp

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
