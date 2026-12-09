module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGalProj
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Galois Automorphism `galCExt` on `C_ext_O` (`ExtGalC`)

1. Constructs `mapQ0_ext ep σ : Q0_ext ep →+* Q0_ext ep` and the chart ring automorphism
   `φ_V0 ep σ` on `Γ((C_ext_O ep).scheme.left, V0_ext ep)`.
2. Lifts `galProjSpaceHom ep σ` along the closed immersion `i_emb` to `galCExt ep σ`, proves
   `galCExt_appLE_V0`, and proves `IsIso (galCExt ep σ)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits New New.LineBundle New.ProjSpace NumberField Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.Ring
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section GaloisOnCExt

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

private lemma appLE_congr_local {X Y : Scheme} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) : f.appLE U V hf = g.appLE U V hg := by
  subst h; rfl

/-- Closed immersion `C_ext_O.scheme.left ⟶ ambientProjSpace ep`. -/
abbrev i_emb (ep : ExtParams P 𝔫 cl) : (C_ext_O ep).scheme.left ⟶ ambientProjSpace ep :=
  ((C_ext_O ep).proj ()).left

/-- Ring homomorphism on `Q0_ext ep` induced by `ringOfIntegersAlgEquiv σ`. -/
def mapQ0_ext (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) : Q0_ext ep →+* Q0_ext ep where
  toFun f := ⟨TateCuspData.mapFormalQSeries (M := rmExtQLattice ep)
    (ringOfIntegersAlgEquiv σ).toRingHom f.1, fun u ↦ by
    refine FormalQSeries.ext (funext fun ν ↦ ?_)
    exact congrArg (ringOfIntegersAlgEquiv σ)
      (congrArg (fun g : FormalQSeries F (rmExtQLattice ep) (O_ext ep) ↦ g.coeff ν) (f.2 u))⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' f g := Subtype.ext (map_add _ f.1 g.1)
  map_mul' f g := Subtype.ext (map_mul _ f.1 g.1)

lemma mapQ0_ext_inv_comp (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) (q : Q0_ext ep) :
    mapQ0_ext ep σ⁻¹ (mapQ0_ext ep σ q) = q :=
  Subtype.ext (FormalQSeries.ext (funext fun ν ↦ Subtype.ext (by
    change (σ⁻¹ : K_ext ep ≃ₐ[ℚ] K_ext ep) ((σ : K_ext ep ≃ₐ[ℚ] K_ext ep) _) = _
    exact σ.symm_apply_apply _)))

lemma V0_ext_isAffineOpen (ep : ExtParams P 𝔫 cl) : IsAffineOpen (V0_ext ep) :=
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  Classical.choose ((isProjEmbedding_rmExtBundle (C_ext_O ep)).exists_affine_chart
    (Sum.inl (Sum.inl 0)))

def chartMap0 (ep : ExtParams P 𝔫 cl) :
    MvPolynomial (ExtIndex ep) (O_ext ep) →+* Γ((C_ext_O ep).scheme.left, V0_ext ep) :=
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  Classical.choose (Classical.choose_spec
    ((isProjEmbedding_rmExtBundle (C_ext_O ep)).exists_affine_chart (Sum.inl (Sum.inl 0))))

lemma chartMap0_spec (ep : ExtParams P 𝔫 cl) :
    Function.Surjective (chartMap0 ep) ∧
    New.specMap ((chartMap0 ep).comp MvPolynomial.C) =
      (V0_ext_isAffineOpen ep).fromSpec ≫ (C_ext_O ep).scheme.hom ∧
    ∀ {A : CommRingCat} {t : Spec A ⟶ (C_ext_O ep).scheme.left},
      LandsIn t (V0_ext ep) → ∀ P : MvPolynomial (ExtIndex ep) (O_ext ep),
        PointFn.ofSection (chartMap0 ep P) A t =
          MvPolynomial.eval₂Hom (Spec.preimage (t ≫ (C_ext_O ep).scheme.hom)).hom
            (fun j : ExtIndex ep ↦ (rmExtBundle (C_ext_O ep)).transition (Sum.inl (Sum.inl 0)) j A t)
            P := by
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  exact Classical.choose_spec (Classical.choose_spec
    ((isProjEmbedding_rmExtBundle (C_ext_O ep)).exists_affine_chart (Sum.inl (Sum.inl 0))))

/-- Polynomial shift implementing `galProjSpaceHom ep σ` on the `0`-chart. -/
def σPoly (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    MvPolynomial (ExtIndex ep) (O_ext ep) →+* MvPolynomial (ExtIndex ep) (O_ext ep) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (ringOfIntegersAlgEquiv σ).toRingHom)
    (fun j ↦ MvPolynomial.C (galPhaseUnit ep σ j : O_ext ep) * MvPolynomial.X (galIndexPerm ep σ j))

/-- Cusp-chart formal `q`-series hom on `V0_ext ep`. -/
abbrev chartQ0 (ep : ExtParams P 𝔫 cl) :
    Γ((C_ext_O ep).scheme.left, V0_ext ep) →+* Q0_ext ep :=
  rmExtNullChartToFormalRingQ0 (hιO_ext ep) (ζ_aug_ext ep) (hζ_aug_ext ep)
    (ζ_ev_ext ep) (hζ_ev_ext ep) (ζ_sep_ext ep) (hζ_sep_ext ep) (C_ext_O ep)

private lemma chartQ0_chartMap0 (ep : ExtParams P 𝔫 cl)
    (P : MvPolynomial (ExtIndex ep) (O_ext ep)) :
    (chartQ0 ep (chartMap0 ep P)).1 =
      MvPolynomial.eval₂ FormalQSeries.constHom
        (fun j ↦ rmExtRatioQSeries ep j (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)) P := by
  dsimp only [chartQ0, rmExtNullChartToFormalRingQ0, chartMap0]
  exact affineChartQSeriesHom_apply _ _ _ _ P

lemma chartQ0_chartMap0_σPoly (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ))
    (P : MvPolynomial (ExtIndex ep) (O_ext ep)) :
    chartQ0 ep (chartMap0 ep (σPoly ep σ P)) = mapQ0_ext ep σ (chartQ0 ep (chartMap0 ep P)) := by
  refine Subtype.ext ?_
  dsimp only [mapQ0_ext, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [chartQ0_chartMap0, chartQ0_chartMap0]
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [σPoly, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.eval₂_C]
    refine FormalQSeries.ext (funext fun ν ↦ ?_)
    change (FormalQSeries.constHom ((ringOfIntegersAlgEquiv σ) a)).coeff ν =
      (ringOfIntegersAlgEquiv σ) ((FormalQSeries.constHom a).coeff ν)
    by_cases hν : ν = PosSupport.zero (rmExtQLattice ep)
    · change (if ν = PosSupport.zero (rmExtQLattice ep) then (ringOfIntegersAlgEquiv σ) a else 0) =
        (ringOfIntegersAlgEquiv σ) (if ν = PosSupport.zero (rmExtQLattice ep) then a else 0)
      simp [hν]
    · change (if ν = PosSupport.zero (rmExtQLattice ep) then (ringOfIntegersAlgEquiv σ) a else 0) =
        (ringOfIntegersAlgEquiv σ) (if ν = PosSupport.zero (rmExtQLattice ep) then a else 0)
      simp [hν]
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.eval₂_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] at hp ⊢
    rw [hp]
    congr 1
    dsimp only [σPoly]
    rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
      rmExtRatioQSeries_gal, Algebra.smul_def]
    rfl

/-- Chart ring automorphism `φ_V0 ep σ` on `Γ((C_ext_O ep).scheme.left, V0_ext ep)`. -/
def φ_V0 (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    Γ((C_ext_O ep).scheme.left, V0_ext ep) →+* Γ((C_ext_O ep).scheme.left, V0_ext ep) :=
  RingHom.liftOfRightInverse (chartMap0 ep) (Function.surjInv (chartMap0_spec ep).1)
    (Function.rightInverse_surjInv (chartMap0_spec ep).1)
    ⟨(chartMap0 ep).comp (σPoly ep σ), fun x hx ↦ by
      have h0 : chartQ0 ep (chartMap0 ep (σPoly ep σ x)) = 0 := by
        rw [chartQ0_chartMap0_σPoly, RingHom.mem_ker.mp hx, map_zero, map_zero]
      exact rmExtNullChartToFormalRingQ0_injective (hιO_ext ep) (ζ_aug_ext ep) (hζ_aug_ext ep)
        (ζ_ev_ext ep) (hζ_ev_ext ep) (ζ_sep_ext ep) (hζ_sep_ext ep) (C_ext_O ep)
        (h0.trans (map_zero _).symm)⟩

@[simp]
lemma φ_V0_chartMap0 (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ))
    (P : MvPolynomial (ExtIndex ep) (O_ext ep)) :
    φ_V0 ep σ (chartMap0 ep P) = chartMap0 ep (σPoly ep σ P) :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ P

theorem chartQ0_φ_V0 (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ))
    (b : Γ((C_ext_O ep).scheme.left, V0_ext ep)) :
    chartQ0 ep (φ_V0 ep σ b) = mapQ0_ext ep σ (chartQ0 ep b) := by
  obtain ⟨P, rfl⟩ := (chartMap0_spec ep).1 b
  rw [φ_V0_chartMap0, chartQ0_chartMap0_σPoly]

lemma φ_V0_inv_comp (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    (φ_V0 ep σ⁻¹).comp (φ_V0 ep σ) = RingHom.id _ := by
  ext b
  refine rmExtNullChartToFormalRingQ0_injective (hιO_ext ep) (ζ_aug_ext ep) (hζ_aug_ext ep)
    (ζ_ev_ext ep) (hζ_ev_ext ep) (ζ_sep_ext ep) (hζ_sep_ext ep) (C_ext_O ep) ?_
  rw [RingHom.comp_apply, RingHom.id_apply, chartQ0_φ_V0, chartQ0_φ_V0, mapQ0_ext_inv_comp]

private lemma chartMap0_C_eq_ambientBase (ep : ExtParams P 𝔫 cl) (o : O_ext ep) :
    chartMap0 ep (MvPolynomial.C o) =
      (i_emb ep).appLE ((ambientBundle ep).opens (Sum.inl (Sum.inl 0))) (V0_ext ep) le_rfl
        (ambientBaseMap ep ((ambientBundle ep).opens (Sum.inl (Sum.inl 0))) o) := by
  have hU := V0_ext_isAffineOpen ep
  have hlands : LandsIn hU.fromSpec (V0_ext ep) := by simpa using landsIn_fromSpec hU (𝟙 _)
  have hs0 := (chartMap0_spec ep).2.2 hlands (MvPolynomial.C o)
  rw [MvPolynomial.eval₂Hom_C] at hs0
  have hs1 : PointFn.ofSection ((i_emb ep).appLE _ (V0_ext ep) le_rfl
      (ambientBaseMap ep ((ambientBundle ep).opens (Sum.inl (Sum.inl 0))) o)) _ hU.fromSpec =
      PointFn.ofSection (ambientBaseMap ep ⊤ o) _ (hU.fromSpec ≫ i_emb ep) := by
    have ha := PointFn.ofSection_appLE (i_emb ep)
      (le_rfl : V0_ext ep ≤ i_emb ep ⁻¹ᵁ (ambientBundle ep).opens (Sum.inl (Sum.inl 0)))
      (ambientBaseMap ep ((ambientBundle ep).opens (Sum.inl (Sum.inl 0))) o) hlands
    exact ha.trans (ofSection_ambientBaseMap ep o _ _ (landsIn_preimage.mp hlands))
  have hs2 : PointFn.ofSection (ambientBaseMap ep ⊤ o) _ (hU.fromSpec ≫ i_emb ep) =
      (Spec.preimage (hU.fromSpec ≫ (C_ext_O ep).scheme.hom)).hom o := by
    dsimp only [ambientBaseMap, PointFn.evalSection]
    rw [PointFn.ofSection_eq landsIn_top]
    have hw : i_emb ep ≫ Limits.prod.snd = (C_ext_O ep).scheme.hom := ((C_ext_O ep).proj ()).w
    have hc1 := Scheme.Hom.appLE_comp_appLE (hU.fromSpec ≫ i_emb ep)
      (Limits.prod.snd : ambientProjSpace ep ⟶ Spec (.of (O_ext ep))) ⊤ ⊤ ⊤ le_top le_top
    have hc2 : hU.fromSpec ≫ i_emb ep ≫ Limits.prod.snd = hU.fromSpec ≫ (C_ext_O ep).scheme.hom := by rw [hw]
    have hn := Scheme.ΓSpecIso_naturality (Spec.preimage (hU.fromSpec ≫ (C_ext_O ep).scheme.hom))
    rw [Spec.map_preimage] at hn
    have hcomp : ((Scheme.ΓSpecIso (.of (O_ext ep))).inv ≫
        (Limits.prod.snd : ambientProjSpace ep ⟶ Spec (.of (O_ext ep))).appLE ⊤ ⊤ le_top) ≫
        (hU.fromSpec ≫ i_emb ep).appLE ⊤ ⊤ le_top ≫ (Scheme.ΓSpecIso _).hom =
        Spec.preimage (hU.fromSpec ≫ (C_ext_O ep).scheme.hom) := by
      rw [Category.assoc (Scheme.ΓSpecIso (.of (O_ext ep))).inv, reassoc_of% hc1,
        appLE_congr_local hc2 ⊤ ⊤ le_top le_top,
        show (hU.fromSpec ≫ (C_ext_O ep).scheme.hom).appLE ⊤ ⊤ le_top =
          (hU.fromSpec ≫ (C_ext_O ep).scheme.hom).appTop by
          dsimp [Scheme.Hom.appLE, Scheme.Hom.appTop]; simp,
        hn]
      exact (Scheme.ΓSpecIso (.of (O_ext ep))).inv_hom_id_assoc _
    exact congrArg (fun φ : CommRingCat.of (O_ext ep) ⟶ _ ↦ φ o) hcomp
  have hpt := hs0.trans (hs1.trans hs2).symm
  have h_l := PointFn.ofSection_map_fromSpec hU (chartMap0 ep (MvPolynomial.C o)) (𝟙 _)
  have h_r := PointFn.ofSection_map_fromSpec hU ((i_emb ep).appLE _ (V0_ext ep) le_rfl
    (ambientBaseMap ep ((ambientBundle ep).opens (Sum.inl (Sum.inl 0))) o)) (𝟙 _)
  rw [Spec.map_id, Category.id_comp] at h_l h_r
  exact h_l.symm.trans (hpt.trans h_r)

private lemma fromSpec_φ_V0_comp_i_emb (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    Spec.map (CommRingCat.ofHom (φ_V0 ep σ)) ≫ (V0_ext_isAffineOpen ep).fromSpec ≫ i_emb ep =
      (V0_ext_isAffineOpen ep).fromSpec ≫ i_emb ep ≫ galProjSpaceHom ep σ := by
  let hU := V0_ext_isAffineOpen ep
  have hs_in : LandsIn hU.fromSpec (V0_ext ep) := by simpa using landsIn_fromSpec hU (𝟙 _)
  have ht_lhs : LandsIn (Spec.map (CommRingCat.ofHom (φ_V0 ep σ)) ≫ hU.fromSpec) (V0_ext ep) :=
    landsIn_fromSpec hU _
  have ha_in : LandsIn (Spec.map (CommRingCat.ofHom (φ_V0 ep σ)) ≫ hU.fromSpec ≫ i_emb ep)
      ((ambientBundle ep).opens (Sum.inl (Sum.inl 0))) := by
    rw [← Category.assoc]
    exact landsIn_preimage.mp ht_lhs
  have hb_in : LandsIn (hU.fromSpec ≫ i_emb ep ≫ galProjSpaceHom ep σ)
      ((ambientBundle ep).opens (Sum.inl (Sum.inl 0))) := by
    rw [← Category.assoc, ← landsIn_preimage, galProjSpaceHom_preimage_opens_zero]
    exact landsIn_preimage.mp hs_in
  refine isProjEmbedding_projSpace.eq_of_transition_eq (i := Sum.inl (Sum.inl 0)) ha_in hb_in ?_ ?_
  · intro j
    have h1L := (chartMap0_spec ep).2.2 ht_lhs (MvPolynomial.X j)
    simp only [MvPolynomial.eval₂Hom_X'] at h1L
    have h2L := PointFn.ofSection_map_fromSpec hU (chartMap0 ep (MvPolynomial.X j))
      (CommRingCat.ofHom (φ_V0 ep σ))
    have hL : (ambientBundle ep).transition (Sum.inl (Sum.inl 0)) j _
        (Spec.map (CommRingCat.ofHom (φ_V0 ep σ)) ≫ hU.fromSpec ≫ i_emb ep) =
        φ_V0 ep σ (chartMap0 ep (MvPolynomial.X j)) := by
      rw [← Category.assoc]
      exact (h1L.symm.trans h2L)
    have htr := galProjSpaceHom_transition ep σ (Sum.inl (Sum.inl 0)) j (t := hU.fromSpec ≫ i_emb ep)
      (by rwa [galIndexPerm_zero])
    rw [galIndexPerm_zero] at htr
    have hu0 : galUnitFn ep σ (Sum.inl (Sum.inl 0)) _ (hU.fromSpec ≫ i_emb ep) = 1 := by
      dsimp only [galUnitFn]
      rw [galPhaseUnit_denom, Units.val_one]
      have h1 : ambientBaseMap ep ⊤ (1 : O_ext ep) = 1 := map_one _
      rw [h1, PointFn.ofSection_eq landsIn_top, map_one]
    rw [hu0, mul_one] at htr
    have hu_j : galUnitFn ep σ j _ (hU.fromSpec ≫ i_emb ep) =
        chartMap0 ep (MvPolynomial.C (galPhaseUnit ep σ j : O_ext ep)) := by
      dsimp only [galUnitFn]
      have ha1 := ofSection_ambientBaseMap ep (galPhaseUnit ep σ j : O_ext ep) _
        (hU.fromSpec ≫ i_emb ep) (landsIn_preimage.mp hs_in)
      have ha2 := PointFn.ofSection_appLE (i_emb ep)
        (le_rfl : V0_ext ep ≤ i_emb ep ⁻¹ᵁ (ambientBundle ep).opens (Sum.inl (Sum.inl 0)))
        (ambientBaseMap ep ((ambientBundle ep).opens (Sum.inl (Sum.inl 0)))
          (galPhaseUnit ep σ j : O_ext ep)) hs_in
      have ha3 := PointFn.ofSection_map_fromSpec hU
        (chartMap0 ep (MvPolynomial.C (galPhaseUnit ep σ j : O_ext ep))) (𝟙 _)
      rw [Spec.map_id, Category.id_comp] at ha3
      rw [← ha1, ← ha2, ← chartMap0_C_eq_ambientBase]
      exact ha3
    have htr_j : (ambientBundle ep).transition (Sum.inl (Sum.inl 0)) (galIndexPerm ep σ j) _
        (hU.fromSpec ≫ i_emb ep) = chartMap0 ep (MvPolynomial.X (galIndexPerm ep σ j)) := by
      have h1R := (chartMap0_spec ep).2.2 hs_in (MvPolynomial.X (galIndexPerm ep σ j))
      simp only [MvPolynomial.eval₂Hom_X'] at h1R
      have h2R := PointFn.ofSection_map_fromSpec hU (chartMap0 ep (MvPolynomial.X (galIndexPerm ep σ j))) (𝟙 _)
      rw [Spec.map_id, Category.id_comp] at h2R
      exact h1R.symm.trans h2R
    have hR : (ambientBundle ep).transition (Sum.inl (Sum.inl 0)) j _
        (hU.fromSpec ≫ i_emb ep ≫ galProjSpaceHom ep σ) =
        chartMap0 ep (MvPolynomial.C (galPhaseUnit ep σ j : O_ext ep) *
          MvPolynomial.X (galIndexPerm ep σ j)) := by
      rw [← Category.assoc hU.fromSpec (i_emb ep) (galProjSpaceHom ep σ), htr, hu_j, htr_j, ← map_mul]
    change (ambientBundle ep).transition (Sum.inl (Sum.inl 0)) j _
        (Spec.map (CommRingCat.ofHom (φ_V0 ep σ)) ≫ hU.fromSpec ≫ i_emb ep) =
      (ambientBundle ep).transition (Sum.inl (Sum.inl 0)) j _
        (hU.fromSpec ≫ i_emb ep ≫ galProjSpaceHom ep σ)
    rw [hL, hR, φ_V0_chartMap0]; simp [σPoly]
  · have hw : i_emb ep ≫ Limits.prod.snd = (C_ext_O ep).scheme.hom := ((C_ext_O ep).proj ()).w
    rw [Category.assoc, Category.assoc, hw, Category.assoc, Category.assoc, galProjSpaceHom_snd,
      ← Category.assoc (i_emb ep), hw, ← (chartMap0_spec ep).2.1, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← Category.assoc, ← (chartMap0_spec ep).2.1,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext o
    change φ_V0 ep σ (chartMap0 ep (MvPolynomial.C o)) =
      chartMap0 ep (MvPolynomial.C (ringOfIntegersAlgEquiv σ o))
    rw [φ_V0_chartMap0]; simp [σPoly]

private lemma dense_range_fromSpec_V0 (ep : ExtParams P 𝔫 cl) :
    Dense (Set.range (V0_ext_isAffineOpen ep).fromSpec) := by
  have : AlgebraicGeometry.IsIntegral (C_ext_O ep).scheme.left := isIntegral_rmExtNullClosure (C_ext_O ep)
  have hopen : IsOpen (Set.range (V0_ext_isAffineOpen ep).fromSpec) :=
    (V0_ext_isAffineOpen ep).fromSpec.isOpenEmbedding.isOpen_range
  have hnontriv : Nontrivial Γ((C_ext_O ep).scheme.left, V0_ext ep) := ⟨⟨1, 0, fun h ↦ by
    have h1 := congrArg (chartQ0 ep) h; rw [map_one, map_zero] at h1; exact one_ne_zero h1⟩⟩
  obtain ⟨I, hI⟩ := Ideal.exists_le_maximal (⊥ : Ideal Γ((C_ext_O ep).scheme.left, V0_ext ep)) bot_ne_top
  exact hopen.dense ⟨_, ⟨⟨I, hI.1.isPrime⟩, rfl⟩⟩

lemma exists_galCExt (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    ∃ g : (C_ext_O ep).scheme.left ⟶ (C_ext_O ep).scheme.left,
      g ≫ i_emb ep = i_emb ep ≫ galProjSpaceHom ep σ := by
  have : AlgebraicGeometry.IsIntegral (C_ext_O ep).scheme.left :=
    isIntegral_rmExtNullClosure (C_ext_O ep)
  have : IsClosedImmersion (i_emb ep) := isClosedImmersion_rmExtNullClosure_proj (C_ext_O ep)
  refine New.exists_lift_of_dense_preimage (i_emb ep) (i_emb ep ≫ galProjSpaceHom ep σ) ?_
  refine Dense.mono (Set.range_subset_iff.mpr fun x ↦ ?_) (dense_range_fromSpec_V0 ep)
  refine ⟨(Spec.map (CommRingCat.ofHom (φ_V0 ep σ)) ≫ (V0_ext_isAffineOpen ep).fromSpec) x, ?_⟩
  rw [← Scheme.Hom.comp_apply, Category.assoc, fromSpec_φ_V0_comp_i_emb, ← Category.assoc]
  rfl

/-- Galois automorphism `galCExt ep σ` on `(C_ext_O ep).scheme.left` over `Spec σ_O`. -/
def galCExt (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    (C_ext_O ep).scheme.left ⟶ (C_ext_O ep).scheme.left :=
  Classical.choose (exists_galCExt ep σ)

@[reassoc]
theorem galCExt_comp_i_emb (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    galCExt ep σ ≫ i_emb ep = i_emb ep ≫ galProjSpaceHom ep σ :=
  Classical.choose_spec (exists_galCExt ep σ)

@[reassoc]
theorem galCExt_comp_hom (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    galCExt ep σ ≫ (C_ext_O ep).scheme.hom =
      (C_ext_O ep).scheme.hom ≫
        Spec.map (CommRingCat.ofHom (ringOfIntegersAlgEquiv σ).toRingHom) := by
  have hw : i_emb ep ≫ Limits.prod.snd = (C_ext_O ep).scheme.hom := ((C_ext_O ep).proj ()).w
  rw [← hw, reassoc_of% galCExt_comp_i_emb, galProjSpaceHom_snd, ← Category.assoc, hw]

lemma galCExt_preimage_opens (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) (k : ExtIndex ep) :
    galCExt ep σ ⁻¹ᵁ (rmExtBundle (C_ext_O ep)).opens k =
      (rmExtBundle (C_ext_O ep)).opens (galIndexPerm ep σ k) := by
  change galCExt ep σ ⁻¹ᵁ i_emb ep ⁻¹ᵁ (ambientBundle ep).opens k =
    i_emb ep ⁻¹ᵁ (ambientBundle ep).opens (galIndexPerm ep σ k)
  rw [← Scheme.Hom.comp_preimage, galCExt_comp_i_emb, Scheme.Hom.comp_preimage,
    galProjSpaceHom_preimage_opens]

lemma galCExt_preimage_V0 (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    galCExt ep σ ⁻¹ᵁ V0_ext ep = V0_ext ep := by
  change galCExt ep σ ⁻¹ᵁ (rmExtBundle (C_ext_O ep)).opens (Sum.inl (Sum.inl 0)) = _
  rw [galCExt_preimage_opens, galIndexPerm_zero]

lemma galCExt_fromSpec (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    (V0_ext_isAffineOpen ep).fromSpec ≫ galCExt ep σ =
      Spec.map (CommRingCat.ofHom (φ_V0 ep σ)) ≫ (V0_ext_isAffineOpen ep).fromSpec := by
  have : IsClosedImmersion (i_emb ep) := isClosedImmersion_rmExtNullClosure_proj (C_ext_O ep)
  refine (cancel_mono (i_emb ep)).mp ?_
  rw [Category.assoc, galCExt_comp_i_emb, Category.assoc (Spec.map _), fromSpec_φ_V0_comp_i_emb]

theorem galCExt_appLE_V0 (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ))
    (hle : V0_ext ep ≤ galCExt ep σ ⁻¹ᵁ V0_ext ep)
    (b : Γ((C_ext_O ep).scheme.left, V0_ext ep)) :
    ((galCExt ep σ).appLE (V0_ext ep) (V0_ext ep) hle).hom b = φ_V0 ep σ b := by
  have hU := V0_ext_isAffineOpen ep
  have hlands : LandsIn hU.fromSpec (V0_ext ep) := by simpa using landsIn_fromSpec hU (𝟙 _)
  have hpt : PointFn.ofSection (((galCExt ep σ).appLE (V0_ext ep) (V0_ext ep) hle).hom b) _
      hU.fromSpec = φ_V0 ep σ b := by
    rw [PointFn.ofSection_appLE (galCExt ep σ) hle b hlands, galCExt_fromSpec]
    exact PointFn.ofSection_map_fromSpec hU b (CommRingCat.ofHom (φ_V0 ep σ))
  have h1 := PointFn.ofSection_map_fromSpec hU
    (((galCExt ep σ).appLE (V0_ext ep) (V0_ext ep) hle).hom b) (𝟙 _)
  rw [Spec.map_id, Category.id_comp] at h1
  exact h1.symm.trans hpt

lemma galCExt_inv_comp (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    galCExt ep σ⁻¹ ≫ galCExt ep σ = 𝟙 (C_ext_O ep).scheme.left := by
  have : IsProper (C_ext_O ep).scheme.hom := isProper_rmExtNullClosure (C_ext_O ep)
  have h_w : (galCExt ep σ⁻¹ ≫ galCExt ep σ) ≫ (C_ext_O ep).scheme.hom =
      𝟙 _ ≫ (C_ext_O ep).scheme.hom := by
    rw [Category.id_comp, Category.assoc, galCExt_comp_hom, reassoc_of% galCExt_comp_hom,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h1 : (ringOfIntegersAlgEquiv σ⁻¹).toRingHom.comp (ringOfIntegersAlgEquiv σ).toRingHom =
        RingHom.id _ := by
      ext x; exact σ.symm_apply_apply (x : K_ext ep)
    rw [h1, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
  have h_agree : (V0_ext_isAffineOpen ep).fromSpec ≫ (galCExt ep σ⁻¹ ≫ galCExt ep σ) =
      (V0_ext_isAffineOpen ep).fromSpec ≫ 𝟙 _ := by
    calc (V0_ext_isAffineOpen ep).fromSpec ≫ (galCExt ep σ⁻¹ ≫ galCExt ep σ)
        = ((V0_ext_isAffineOpen ep).fromSpec ≫ galCExt ep σ⁻¹) ≫ galCExt ep σ :=
            (Category.assoc _ _ _).symm
      _ = (Spec.map (CommRingCat.ofHom (φ_V0 ep σ⁻¹)) ≫ (V0_ext_isAffineOpen ep).fromSpec) ≫ galCExt ep σ := by
            rw [galCExt_fromSpec]
      _ = Spec.map (CommRingCat.ofHom (φ_V0 ep σ⁻¹)) ≫ (Spec.map (CommRingCat.ofHom (φ_V0 ep σ)) ≫ (V0_ext_isAffineOpen ep).fromSpec) := by
            rw [Category.assoc, galCExt_fromSpec]
      _ = Spec.map (CommRingCat.ofHom ((φ_V0 ep σ⁻¹).comp (φ_V0 ep σ))) ≫ (V0_ext_isAffineOpen ep).fromSpec := by
            rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      _ = (V0_ext_isAffineOpen ep).fromSpec ≫ 𝟙 _ := by
            rw [φ_V0_inv_comp, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, Category.comp_id]
  have hdense : Dense (⋃ _ : Unit, Set.range (V0_ext_isAffineOpen ep).fromSpec) := by
    simpa only [Set.iUnion_const] using dense_range_fromSpec_V0 ep
  exact ext_of_dense_iUnion_range_of_isSeparated (C_ext_O ep).scheme.hom h_w
    (fun _ : Unit ↦ (V0_ext_isAffineOpen ep).fromSpec) hdense fun _ ↦ h_agree

instance isIso_galCExt (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    IsIso (galCExt ep σ) :=
  ⟨⟨galCExt ep σ⁻¹, by simpa only [inv_inv] using galCExt_inv_comp ep σ⁻¹, galCExt_inv_comp ep σ⟩⟩

end GaloisOnCExt

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
