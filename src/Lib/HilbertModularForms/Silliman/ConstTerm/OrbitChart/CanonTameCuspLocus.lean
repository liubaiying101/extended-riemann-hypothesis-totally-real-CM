module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.StandardCuspLocusMem
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonYTameUnrChart
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Cusp Locus Membership for the Transparent Tame Chart (`CanonTameCuspLocus`)

Proves unconditionally that the cusp point `(canonYTameUnrChart U hg c).c` of the transparent
standard-`∞` chart `canonYTameUnrChart U hg c` on `Y_tame_unr U c` maps into `rmAugCuspLocus
(U.G.C0_aug c)` (`canonYTameUnrChart_c_mem_cuspLocus`).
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

section CanonTameCuspLocus

attribute [local instance] MvPolynomial.gradedAlgebra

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

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma canonYTameGlobalIso_heC0_proj (U : S7CommonUnramifiedSetup P p m_aux hpm)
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

private lemma pkg_cusp_mem_rmAugCuspLocus (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F)
    (d : PkgStandardCuspData (tamePkgOfSetup U hg c)) :
    rmMinCompactAugToNull (tameGlobalSetupOfSetup U c).X (tameGlobalSetupOfSetup U c).C_aug
        ((tamePkgOfSetup U hg c).p_unr d.c) ∈
      rmAugCuspLocus (tameGlobalSetupOfSetup U c).C0_aug := by
  let Sc := tameLocalSetupOfSetup U c
  let Gc := tameGlobalSetupOfSetup U c
  let pkg := tamePkgOfSetup U hg c
  let ζ_T := (canonYTameZetaT U c).1
  let hζ_T := (canonYTameZetaT U c).2
  let z₀ := rmMinCompactAugToNull Gc.X Gc.C_aug (pkg.p_unr d.c)
  change z₀ ∈ rmAugCuspLocus Gc.C0_aug
  let _ : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) := isDomain_cycAway _ _
  let _ : IsDedekindDomain (OGlob (tameMT U c) U.G.M_glob m_aux) := isDedekindDomain_cycAway _ _
  have : Sc.𝔭.IsMaximal := Ideal.IsPrime.isMaximal Sc.h𝔭_prime Sc.h𝔭_ne_bot
  let hU := Classical.choose ((isProjEmbedding_rmAugC0Bundle Gc.C0_aug).exists_affine_chart (Sum.inl 0))
  let ev := FormalQSeries.constCoeffHom.comp ((FormalRingQ0 _ _ _ _).subtype.comp
    (rmAugNullChartToFormalRingQ0 Gc.hιO ζ_T hζ_T Gc.C0_aug))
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
      have hgerm2 : (ν.stalkMap (pkg.p_unr d.c)).hom
            (Gc.C0_aug.scheme.left.presheaf.germ _ z₀ hz₀_mem b) =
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
      rw [d.hφ_C0 ζ_T hζ_T b, isUnit_iff_constCoeff_formalRingQ0Lat]
      have hconst :
          ((rmAugToTorsionQ0Lat (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c) Sc.OUnr
            (formalRingQ0Map (rmAugQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c))
              (rmAugCuspUnitSubgroup (P.t c) (U.G.e c) 1 (U.G.r c))
              (rmAugCuspUnitSubgroup_le_totPos (P.t c) (U.G.e c) 1 (U.G.r c)) Sc.toUnr
              (rmAugNullChartToFormalRingQ0 Gc.hιO ζ_T hζ_T Gc.C0_aug b))).1.1.coeff
            (PosSupport.zero (rmLevelTorsionQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c)))) =
          Sc.toUnr (ev b) := by
        change (formalQSeriesOfLe
            (rmAugQLattice_le_rmLevelTorsionQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c))
            Sc.OUnr _).coeff (PosSupport.zero _) = _
        dsimp only [formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        have h0 : (PosSupport.zero
            (rmLevelTorsionQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c)) : F) ∈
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
    Gc.hιO ζ_T hζ_T Gc.C0_aug Sc.𝔭

/-- The cusp point of the transparent standard-`∞` chart `canonYTameUnrChart U hg c` maps into
`rmAugCuspLocus (U.G.C0_aug c)`. -/
theorem canonYTameUnrChart_c_mem_cuspLocus (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c) (prY_tame_unr U c (canonYTameUnrChart U hg c).c) ∈
      rmAugCuspLocus (U.G.C0_aug c) := by
  let Gc := tameGlobalSetupOfSetup U c
  let pkg := tamePkgOfSetup U hg c
  let iso := canonYTameGlobalIso U c
  let eY := canonYTameUnrIso U hg c iso
  let cd := canonYTamePkgCuspData U hg c
  have hc_eq : (canonYTameUnrChart U hg c).c = eY.hom cd.d.c := rfl
  have himg : rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c)
      (prY_tame_unr U c (canonYTameUnrChart U hg c).c) =
      iso.eC0.hom (rmMinCompactAugToNull Gc.X Gc.C_aug (pkg.p_unr cd.d.c)) := by
    rw [hc_eq, ← Scheme.Hom.comp_apply (f := eY.hom), canonYTameUnrIso_hom_fst,
      Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply (f := iso.eY.hom), iso.heY_toLo,
      Scheme.Hom.comp_apply]
  rw [himg]
  change ((U.G.C0_aug c).proj ()).left
      (iso.eC0.hom (rmMinCompactAugToNull Gc.X Gc.C_aug (pkg.p_unr cd.d.c))) ∈
    rmAugCuspCharLocus U.G.OGlob _
  rw [← Scheme.Hom.comp_apply, canonYTameGlobalIso_heC0_proj U c, Scheme.Hom.comp_apply]
  exact mem_rmAugCuspCharLocus_of_proj_fst (Limits.prod.map_fst _ _)
    (pkg_cusp_mem_rmAugCuspLocus U hg c cd.d)

end CanonTameCuspLocus

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
