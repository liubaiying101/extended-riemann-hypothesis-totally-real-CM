module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.C0CanonChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartPrimePoint
import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.PkgAugIdealPrime
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Augmentation Ideal Containment at `c0CanonChart` Prime Points (`C0CanonAugPrime`)

Proves `augIdeal_le_prime_of_c0CanonChart`: for any prime `Q : Ideal (c0CanonChart U hg c).T`
whose `chartPrimePoint` maps into `rmAugCuspLocus (U.G.C0_aug c)` in global `U.G.C0_aug c`,
we have `FormalRingQ0Lat.augIdeal U.S.OUnr ≤ Q`.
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

section C0CanonAugPrime

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma chartPrimePoint_chartOfOpenImmersion
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O]
    {Y₁ Y₂ : Scheme.{0}} {toBase₁ : Y₁ ⟶ Spec (.of O)} {toBase₂ : Y₂ ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase₁) (ι : Y₁ ⟶ Y₂) [IsOpenImmersion ι]
    (hι_over : ι ≫ toBase₂ = toBase₁) (Q : Ideal D.T) [hQ : Q.IsPrime] :
    ι (chartPrimePoint D Q) =
      @chartPrimePoint F _ _ _ O _ _ _ _ _ _ (chartOfOpenImmersion D ι hι_over) Q hQ := by
  let D₂ := chartOfOpenImmersion D ι hι_over
  have hpre : ι ⁻¹ᵁ D₂.W = D.W := openImmersion_preimage_opensRange ι D.hW
  have hspec : Spec.map (ι.appLE D₂.W D.W hpre.ge) ≫ D₂.hW.fromSpec = D.hW.fromSpec ≫ ι :=
    D₂.hW.SpecMap_appLE_fromSpec ι D.hW hpre.ge
  dsimp only [chartPrimePoint]
  let p₁ : Spec Γ(Y₁, D.W) := ⟨Q.comap D.φ, Ideal.comap_isPrime D.φ Q⟩
  change (D.hW.fromSpec ≫ ι) p₁ = _
  rw [← hspec, Scheme.Hom.comp_apply]
  rfl

private lemma chartPrimePoint_chartMapBaseRing
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {O₁ O₂ : Type} [CommRing O₁] [IsDomain O₁] [IsDiscreteValuationRing O₁]
    [IsAdicComplete (maximalIdeal O₁) O₁]
    [CommRing O₂] [IsDomain O₂] [IsDiscreteValuationRing O₂]
    [IsAdicComplete (maximalIdeal O₂) O₂]
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] {toBase₁ : Y ⟶ Spec (.of O₁)}
    (D : FormalCuspChartData (F := F) O₁ toBase₁) (e : O₁ ≃+* O₂)
    {toBase₂ : Y ⟶ Spec (.of O₂)}
    (hto : toBase₂ = toBase₁ ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom))
    (Q : Ideal (chartMapBaseRing D e hto).T) (hQ : Q.IsPrime) :
    have _ := hQ
    chartPrimePoint (chartMapBaseRing D e hto) Q =
      chartPrimePoint D (Q.comap (formalRingQ0LatRingEquiv (L := D.L) (M_hi := D.M_hi)
        (hL_hi := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL) e).toRingHom) := by
  have _ := hQ; rfl

private lemma augIdeal_le_of_ringEquiv
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O₁ O₂ : Type} [CommRing O₁] [CommRing O₂] (e : O₁ ≃+* O₂)
    {Q : Ideal (FormalRingQ0Lat L M_hi hL U hU hUL O₂)}
    (haug : FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
        (U := U) (hU := hU) (hUL := hUL) O₁ ≤
      Q.comap (formalRingQ0LatRingEquiv (L := L) (M_hi := M_hi) (hL_hi := hL)
        (U := U) (hU := hU) (hUL := hUL) e).toRingHom) :
    FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
      (U := U) (hU := hU) (hUL := hUL) O₂ ≤ Q := by
  let eT := formalRingQ0LatRingEquiv (L := L) (M_hi := M_hi) (hL_hi := hL)
    (U := U) (hU := hU) (hUL := hUL) e
  intro f hf
  have hmem : eT.symm f ∈ FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
      (U := U) (hU := hU) (hUL := hUL) O₁ := by
    change e.symm (f.1.1.coeff (PosSupport.zero M_hi)) = 0
    rw [show f.1.1.coeff (PosSupport.zero M_hi) = 0 from hf, map_zero]
  have hmemQ : eT (eT.symm f) ∈ Q := haug hmem
  rwa [eT.apply_symm_apply] at hmemQ

private theorem specMap_fromSpec_eq'' {X Y : Scheme.{0}} (f : X ⟶ Y) {U : Y.Opens}
    {V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h_eq : f ⁻¹ᵁ U = V)
    (g : Γ(Y, U) →+* Γ(X, V)) (hg : HEq g (f.app U).hom) :
    Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec = hV.fromSpec ≫ f := by
  subst h_eq; rw [eq_of_heq hg]
  change Spec.map (f.app U) ≫ hU.fromSpec = hV.fromSpec ≫ f
  simpa only [Scheme.Hom.appLE_eq_app] using hU.SpecMap_appLE_fromSpec f hV le_rfl

private lemma mem_rmAugCuspCharLocus_of_fst_eq'' {O₁ O₂ T : Type} [CommRing O₁] [CommRing O₂]
    [AddCommGroup T] [Fintype T]
    {x₁ : (ProjSpace (T ⊕ Unit) ⨯ Spec (.of O₁) : Scheme.{0})}
    {x₂ : (ProjSpace (T ⊕ Unit) ⨯ Spec (.of O₂) : Scheme.{0})}
    (hfst : (Limits.prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O₁) ⟶ _) x₁ =
      (Limits.prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O₂) ⟶ _) x₂)
    (hx : x₁ ∈ rmAugCuspCharLocus O₁ T) : x₂ ∈ rmAugCuspCharLocus O₂ T := by
  rcases hx with hx_star | hx_even
  · exact Or.inl (by change _ ∈ ProjectiveSpectrum.zeroLocus _ _; rw [← hfst]; exact hx_star)
  · right
    simp only [Set.mem_iUnion] at hx_even ⊢
    obtain ⟨H, hH, a, ha⟩ := hx_even
    exact ⟨H, hH, a, by change _ ∈ ProjectiveSpectrum.zeroLocus _ _; rw [← hfst]; exact ha⟩

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma canonYTameGlobalIso_heC0_proj'' (U : S7CommonUnramifiedSetup P p m_aux hpm)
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

private lemma pkg_chartPrimePoint_eq_fromSpec
    {P0 : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P0 p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}
    {hpad : RMHasPadding F r 1} {i : ℕ}
    {h_deg : IsCutDegree (RMLevelIndex P0 e (r * r * n)) i r (rmThetaRank P0 e n r)}
    [Fintype (RMLevelIndex P0 e (r * r * n))]
    [Fintype (RMLevelIndex P0 e (r ^ i * (r * r * n)))]
    {M m p' : ℕ} [NeZero M] [NeZero m] [Fact p'.Prime]
    {G : GlobalAugmentedSetup P0 he hn hr hr3 hpad i h_deg M m}
    {hpD : ¬ p' ∣ (Nat.card (RMLevelIndex P0 e (r * r * n)) * M * m)}
    [NeZero (Nat.card (RMLevelIndex P0 e (r * r * n)) * M * m)]
    {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P0 e (r * r * n)) * M * m) p' hpD}
    (pkg : S2BaseChangePackage P0 he hn hr hr3 hpad i h_deg G S)
    (hpb :
      letI : IsDomain (OGlob (Nat.card (RMLevelIndex P0 e (r * r * n))) M m) :=
        isDomain_cycAway (M * m) _
      letI : IsNoetherianRing (OGlob (Nat.card (RMLevelIndex P0 e (r * r * n))) M m) :=
        isNoetherianRing_cycAway (M * m) _
      IsPullback pkg.p_unr pkg.toBase_unr (rmMinCompactAugBase G.X G.C_aug)
        (Spec.map (CommRingCat.ofHom S.toUnr)))
    (d : PkgStandardCuspData pkg)
    (ζ_T : (OGlob (Nat.card (RMLevelIndex P0 e (r * r * n))) M m)ˣ)
    (hζ_T : G.ιO ζ_T = zetaLevelComplex P0 e n r)
    (Q : Ideal (FormalCuspChartData.ofPkgStandardCuspData pkg hpb d ζ_T hζ_T).T) [Q.IsPrime] :
    let D₀ := FormalCuspChartData.ofPkgStandardCuspData pkg hpb d ζ_T hζ_T
    let V₀_glob := (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)
    let hU_glob := Classical.choose ((isProjEmbedding_rmAugC0Bundle G.C0_aug).exists_affine_chart (Sum.inl 0))
    let g_glob0 : Γ(G.C0_aug.scheme.left, V₀_glob) →+* pkg.Y_unr.presheaf.stalk d.c :=
      (pkg.Y_unr.presheaf.germ _ d.c d.hc_mem).hom.comp
        ((pkg.p_unr.app ((rmMinCompactAugToNull G.X G.C_aug) ⁻¹ᵁ V₀_glob)).hom.comp
          ((rmMinCompactAugToNull G.X G.C_aug).app V₀_glob).hom)
    let Φ₀ := formalRingQ0LatAdicLiftHom D₀.ψ
    let R_cusp := pkg.Y_unr.presheaf.stalk d.c
    let P_glob := Q.comap (Φ₀.comp
      ((algebraMap R_cusp (AdicCompletion (maximalIdeal R_cusp) R_cusp)).comp g_glob0))
    hU_glob.fromSpec ⟨P_glob, Ideal.comap_isPrime _ Q⟩ =
      (pkg.p_unr ≫ rmMinCompactAugToNull G.X G.C_aug) (chartPrimePoint D₀ Q) := by
  intro D₀ V₀_glob hU_glob g_glob0 Φ₀ R_cusp P_glob
  let f_pkg : Γ(G.C0_aug.scheme.left, V₀_glob) →+* Γ(pkg.Y_unr, D₀.W) :=
    ((pkg.p_unr ≫ rmMinCompactAugToNull G.X G.C_aug).app V₀_glob).hom
  have hW1 : Spec.map (CommRingCat.ofHom f_pkg) ≫ hU_glob.fromSpec =
      D₀.hW.fromSpec ≫ pkg.p_unr ≫ rmMinCompactAugToNull G.X G.C_aug :=
    specMap_fromSpec_eq'' (pkg.p_unr ≫ rmMinCompactAugToNull G.X G.C_aug)
      hU_glob D₀.hW rfl f_pkg HEq.rfl
  let p_glob : Spec Γ(G.C0_aug.scheme.left, V₀_glob) := ⟨P_glob, Ideal.comap_isPrime _ Q⟩
  let p_pkg : Spec Γ(pkg.Y_unr, D₀.W) := ⟨Q.comap D₀.φ, Ideal.comap_isPrime D₀.φ Q⟩
  have hsp : Spec.map (CommRingCat.ofHom f_pkg) p_pkg = p_glob := by
    apply PrimeSpectrum.ext; ext b
    change D₀.φ (f_pkg b) ∈ Q ↔
      Φ₀ (AdicCompletion.of (maximalIdeal R_cusp) R_cusp (g_glob0 b)) ∈ Q
    have hg : AdicCompletion.of (maximalIdeal R_cusp) R_cusp (g_glob0 b) =
        AdicCompletion.of (maximalIdeal (pkg.Y_unr.presheaf.stalk D₀.c))
          (pkg.Y_unr.presheaf.stalk D₀.c)
          (pkg.Y_unr.presheaf.germ D₀.W D₀.c D₀.hc_mem (f_pkg b)) := by
      dsimp only [g_glob0, f_pkg]; rw [Scheme.Hom.comp_app]; rfl
    rw [hg, formalRingQ0LatAdicLiftHom_of, D₀.hψ_germ]
  change hU_glob.fromSpec p_glob = (D₀.hW.fromSpec ≫ pkg.p_unr ≫ rmMinCompactAugToNull G.X G.C_aug) p_pkg
  rw [← hW1, Scheme.Hom.comp_apply, hsp]

/-- If `chartPrimePoint (c0CanonChart U hg c) Q` maps into `rmAugCuspLocus (U.G.C0_aug c)` in
the global `C0_aug` scheme, then `FormalRingQ0Lat.augIdeal U.S.OUnr ≤ Q`. -/
theorem augIdeal_le_prime_of_c0CanonChart (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI := isIntegral_C0aug U.G c
    ∀ (Q : Ideal (c0CanonChart U hg c).T) [Q.IsPrime],
      selfNormTo (U.G.C0_aug c).scheme.left
          (normUnrToNorm U (U.G.C0_aug c).scheme.hom (chartPrimePoint (c0CanonChart U hg c) Q)) ∈
        rmAugCuspLocus (U.G.C0_aug c) →
      FormalRingQ0Lat.augIdeal U.S.OUnr ≤ Q := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  have _ := isIntegral_C0aug U.G c
  have _ := isIntegral_C0NormUnr U c
  have _ := isIntegral_Y_tame_unr U c
  have _ := isLocallyNoetherian_C0NormUnr U c
  have _ := isLocallyNoetherian_Y_tame_unr U c
  have _ : IsProper (U.G.C0_aug c).scheme.hom := isProper_rmAugNullClosure _
  have _ : IsDominant (tameUnrToC0NormUnr U c) := ⟨(surjective_tameUnrToC0NormUnr U c).denseRange⟩
  intro Q hQp hcusp
  let D_canon := canonYTameUnrChart U hg c
  let D_c0 := c0CanonChart U hg c
  let _ : IsDomain D_canon.T := isDomain_formalRingQ0Lat
  let Q_canon : Ideal D_canon.T := Q
  have _ : Q_canon.IsPrime := hQp
  have hmap_c0 : tameUnrToC0NormUnr U c (chartPrimePoint D_canon Q_canon) =
      chartPrimePoint D_c0 Q := by
    refine map_chartPrimePoint D_canon D_c0 (tameUnrToC0NormUnr U c) D_c0.hc_mem (RingHom.id _)
      Function.injective_id (fun w ↦ ?_) Q_canon
    have h1 := (chartFuncFieldQExp_c0ChartOf U c D_canon (ringKrullDim_stalk_le_canonYTameUnrChart U hg c) w).symm
    have hid : chartFracMap (RingHom.id D_canon.T) Function.injective_id = RingHom.id _ :=
      IsFractionRing.ringHom_ext fun _ ↦ chartFracMap_algebraMap _ _ _
    exact h1.trans (congrArg (fun f : FractionRing D_canon.T →+* FractionRing D_canon.T ↦ f _) hid).symm
  have hnorm_eq :
      selfNormTo (U.G.C0_aug c).scheme.left
          (normUnrToNorm U (U.G.C0_aug c).scheme.hom (chartPrimePoint D_c0 Q)) =
        (prY_tame_unr U c ≫ rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c))
          (chartPrimePoint D_canon Q_canon) := by
    have hcomp : tameUnrToC0NormUnr U c ≫ normUnrToNorm U (U.G.C0_aug c).scheme.hom ≫
        selfNormTo (U.G.C0_aug c).scheme.left =
        prY_tame_unr U c ≫ rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c) := by
      rw [← Category.assoc, ← (isPullback_tameUnrToC0NormUnr U c).w, Category.assoc,
        tameToC0Norm_selfNormTo]
    rw [← hmap_c0]
    change (tameUnrToC0NormUnr U c ≫ normUnrToNorm U (U.G.C0_aug c).scheme.hom ≫
        selfNormTo (U.G.C0_aug c).scheme.left) (chartPrimePoint D_canon Q_canon) = _
    rw [hcomp]
  let Sc := tameLocalSetupOfSetup U c
  let _ : IsAdicComplete (maximalIdeal Sc.OUnr) Sc.OUnr := Sc.isAdicComplete_oUnr
  have _ : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) := isDomain_cycAway _ _
  have _ : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) := isNoetherianRing_cycAway _ _
  let Gc := tameGlobalSetupOfSetup U c
  let pkg := tamePkgOfSetup U hg c
  have _ : IsLocallyNoetherian pkg.Y_unr :=
    have : IsProper pkg.toBase_unr := pkg.h_proper
    LocallyOfFiniteType.isLocallyNoetherian pkg.toBase_unr
  let hpb : IsPullback pkg.p_unr pkg.toBase_unr (rmMinCompactAugBase Gc.X Gc.C_aug)
      (Spec.map (CommRingCat.ofHom Sc.toUnr)) := IsPullback.of_hasPullback _ _
  let cd := canonYTamePkgCuspData U hg c
  let ζ_T := (canonYTameZetaT U c).1
  let hζ_T := (canonYTameZetaT U c).2
  let D_pkg := FormalCuspChartData.ofPkgStandardCuspData pkg hpb cd.d ζ_T hζ_T
  let iso := canonYTameGlobalIso U c
  let eY := canonYTameUnrIso U hg c iso
  let eUnr := oUnrEquivOfDvd (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S
  let eT := formalRingQ0LatRingEquiv (L := D_pkg.L) (M_hi := D_pkg.M_hi) (hL_hi := D_pkg.hL)
    (U := D_pkg.U) (hU := D_pkg.hU) (hUL := D_pkg.hUL) eUnr.symm
  let Q_U : Ideal (canonYTamePkgChartU U hg c).T := Q_canon
  have _ : Q_U.IsPrime := hQp
  let Q_pkg : Ideal D_pkg.T := Q_U.comap eT.toRingHom
  have hQ_pkg : Q_pkg.IsPrime := Ideal.comap_isPrime eT.toRingHom Q_U
  have hpt_canon : chartPrimePoint D_canon Q_canon = eY.hom (chartPrimePoint D_pkg Q_pkg) := by
    have h1 : eY.hom (chartPrimePoint (canonYTamePkgChartU U hg c) Q_U) =
        chartPrimePoint D_canon Q_canon :=
      chartPrimePoint_chartOfOpenImmersion (canonYTamePkgChartU U hg c) eY.hom
        (canonYTameUnrIso_hom_snd U hg c iso) Q_U
    have h2 : chartPrimePoint (canonYTamePkgChartU U hg c) Q_U = chartPrimePoint D_pkg Q_pkg := by
      dsimp only [canonYTamePkgChartU, canonYTamePkgChart, canonPkgChart]
      exact chartPrimePoint_chartMapBaseRing D_pkg eUnr.symm rfl Q_U hQp
    exact h1.symm.trans (congrArg eY.hom h2)
  have hcusp_pkg : (pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug)
      (chartPrimePoint D_pkg Q_pkg) ∈ rmAugCuspLocus Gc.C0_aug := by
    have heC0_eq : iso.eC0.hom ((pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug)
          (chartPrimePoint D_pkg Q_pkg)) =
        (prY_tame_unr U c ≫ rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c))
          (chartPrimePoint D_canon Q_canon) := by
      calc iso.eC0.hom ((pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug)
              (chartPrimePoint D_pkg Q_pkg))
          = (pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug ≫ iso.eC0.hom)
              (chartPrimePoint D_pkg Q_pkg) := by
            simp only [Scheme.Hom.comp_apply]
        _ = (pkg.p_unr ≫ iso.eY.hom ≫ rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c))
              (chartPrimePoint D_pkg Q_pkg) := by
            rw [← iso.heY_toLo]
        _ = (eY.hom ≫ prY_tame_unr U c ≫ rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c))
              (chartPrimePoint D_pkg Q_pkg) := by
            rw [← Category.assoc pkg.p_unr, ← canonYTameUnrIso_hom_fst U hg c iso,
              Category.assoc eY.hom]
        _ = (prY_tame_unr U c ≫ rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c))
              (chartPrimePoint D_canon Q_canon) := by
            rw [Scheme.Hom.comp_apply, ← hpt_canon]
    have heC0_mem : iso.eC0.hom ((pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug)
        (chartPrimePoint D_pkg Q_pkg)) ∈ rmAugCuspLocus (U.G.C0_aug c) := by
      rw [heC0_eq, ← hnorm_eq]; exact hcusp
    have hfst := congrArg (fun f : Gc.C0_aug.scheme.left ⟶ _ ↦
        f ((pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug) (chartPrimePoint D_pkg Q_pkg)))
      (show iso.eC0.hom ≫ ((U.G.C0_aug c).proj ()).left ≫ Limits.prod.fst =
          (Gc.C0_aug.proj ()).left ≫ Limits.prod.fst by
        rw [← Category.assoc, canonYTameGlobalIso_heC0_proj'' U c, Category.assoc,
          Limits.prod.map_fst, Category.comp_id])
    exact mem_rmAugCuspCharLocus_of_fst_eq'' hfst heC0_mem
  have hz_cusp := hcusp_pkg
  rw [← pkg_chartPrimePoint_eq_fromSpec pkg hpb cd.d ζ_T hζ_T Q_pkg] at hz_cusp
  exact augIdeal_le_of_ringEquiv eUnr.symm
    (augIdeal_le_prime_of_pkgStandardCusp pkg hpb cd.d ζ_T hζ_T (Q := Q_pkg) hz_cusp)

end C0CanonAugPrime

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
