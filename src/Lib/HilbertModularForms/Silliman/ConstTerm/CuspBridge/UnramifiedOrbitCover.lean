module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.Integrality
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.EnlargedMAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.NormBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCodim.OrbitCodim
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.AuxSetup
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.SchemeBaseChangeNormality
import Lib.HilbertModularForms.Geometry.Engine.GRingMvPolyPadic
import Lib.HilbertModularForms.Geometry.Engine.GRingSurjective

/-!
# Unramified Orbit Components `yOrbUnr`, Scheme Properties, and `TrueSetup` Roots

Provides the unconditional `O_unr` base-change infrastructure for `levelCoverTrue U 𝔫`:
1. `yOrbUnr U 𝔫 o := pullback (yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)) (gUnr U)` and open immersions
   `yTrueUnrι U 𝔫 o q : yOrbUnr U 𝔫 o ⟶ (levelCoverTrue U 𝔫).Y'` with equivariance (`yTrueUnrι_act`),
   component disjointness (`yTrueUnrι_injective_pair`), and surjectivity (`yTrueUnrι_surjective`).
2. Unconditional `IsNormalScheme`, `IsProper`, `IsLocallyNoetherian`, `Flat`, and stalk `IsGRing`
   on `yOrbUnr U 𝔫 o` and `(levelCoverTrue U 𝔫).Y'`.
3. `exists_primitiveRoot_OUnr_trueSetup`: primitive `d`-th roots of unity in `U.S.OUnrˣ` for every
   `d ∣ primeToPAbsNorm p 𝔫` on `U : TrueSetup P p 𝔫`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge

/-! ### 1. Base-Changed Orbit Components `yOrbUnr` and Open Immersions `yTrueUnrι` -/

section YOrbUnr

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Base-changed per-orbit cover `Y_orb^μ(c_o) ×_{Spec M.OGlob} Spec O_unr`. -/
abbrev yOrbUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) : Scheme.{0} :=
  pullback (yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)) (gUnr U)

/-- Base-change projection `yOrbUnr U 𝔫 o ⟶ yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)`. -/
abbrev yOrbUnrToGlobal (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) : yOrbUnr U 𝔫 o ⟶ yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o) :=
  pullback.fst (yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)) (gUnr U)

/-- Structure morphism `yOrbUnr U 𝔫 o ⟶ Spec U.S.OUnr`. -/
abbrev yOrbUnrBase (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) : yOrbUnr U 𝔫 o ⟶ Spec (.of U.S.OUnr) :=
  pullback.snd (yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)) (gUnr U)

/-- Base-changed `OrbitG0`-action on `yOrbUnr U 𝔫 o` over `Spec U.S.OUnr`. -/
def yOrbUnrAct (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) :
    OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) →* Aut (yOrbUnr U 𝔫 o) :=
  pullbackAutAction (sX := yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)) (gUnr U)
    (yOrbActμ U.G 𝔫 (orbitBaseClass 𝔫 o)) (yOrbActμ_over U.G 𝔫 (orbitBaseClass 𝔫 o))

theorem yOrbUnrAct_over (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o)) :
    (yOrbUnrAct U 𝔫 o h).asIso.hom ≫ yOrbUnrBase U 𝔫 o = yOrbUnrBase U 𝔫 o :=
  pullbackAutAction_over (sX := yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)) (gUnr U)
    (yOrbActμ U.G 𝔫 (orbitBaseClass 𝔫 o)) (yOrbActμ_over U.G 𝔫 (orbitBaseClass 𝔫 o)) h

/-- Component inclusion `yOrbUnr U 𝔫 o ⟶ (levelCoverTrue U 𝔫).Y'` at `(o, q)`. -/
def yTrueUnrι (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) : yOrbUnr U 𝔫 o ⟶ (levelCoverTrue U 𝔫).Y' :=
  pullback.map (yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)) (gUnr U) (yTrueBaseμ U.G 𝔫) (gUnr U)
    (yTrueιμ U.G 𝔫 o q) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, yTrueιμ_base]) (Category.comp_id _)

theorem yTrueUnrι_toGlobal (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    yTrueUnrι U 𝔫 o q ≫ levelCoverTrueToGlobal U 𝔫 =
      yOrbUnrToGlobal U 𝔫 o ≫ yTrueιμ U.G 𝔫 o q :=
  pullback.lift_fst _ _ _

theorem yTrueUnrι_base (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    yTrueUnrι U 𝔫 o q ≫ (levelCoverTrue U 𝔫).sY' = yOrbUnrBase U 𝔫 o := by
  dsimp only [yTrueUnrι]
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

theorem isPullback_yTrueUnrι (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    IsPullback (yOrbUnrToGlobal U 𝔫 o) (yTrueUnrι U 𝔫 o q)
      (yTrueιμ U.G 𝔫 o q) (levelCoverTrueToGlobal U 𝔫) := by
  have houter : IsPullback (yOrbUnrToGlobal U 𝔫 o)
      (yTrueUnrι U 𝔫 o q ≫ (levelCoverTrue U 𝔫).sY')
      (yTrueιμ U.G 𝔫 o q ≫ yTrueBaseμ U.G 𝔫) (gUnr U) := by
    rw [yTrueUnrι_base, yTrueιμ_base]
    exact IsPullback.of_hasPullback (yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)) (gUnr U)
  exact IsPullback.of_bot houter (yTrueUnrι_toGlobal U 𝔫 o q).symm
    (IsPullback.of_hasPullback (yTrueBaseμ U.G 𝔫) (gUnr U))

instance isOpenImmersion_yTrueUnrι (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    IsOpenImmersion (yTrueUnrι U 𝔫 o q) :=
  MorphismProperty.of_isPullback (isPullback_yTrueUnrι U 𝔫 o q) inferInstance

theorem yTrueUnrι_act (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (g : TrueCoverGroup U.G 𝔫) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    yTrueUnrι U 𝔫 o q ≫ ((levelCoverTrue U 𝔫).σY' g).asIso.hom =
      (yOrbUnrAct U 𝔫 o (yTrueActElem U.G 𝔫 g o q)).asIso.hom ≫
        yTrueUnrι U 𝔫 o ((g.1 o).1.2 • q) := by
  apply pullback.hom_ext
  · change yTrueUnrι U 𝔫 o q ≫ ((levelCoverTrue U 𝔫).σY' g).asIso.hom ≫
        levelCoverTrueToGlobal U 𝔫 =
      (yOrbUnrAct U 𝔫 o (yTrueActElem U.G 𝔫 g o q)).asIso.hom ≫
        yTrueUnrι U 𝔫 o ((g.1 o).1.2 • q) ≫ levelCoverTrueToGlobal U 𝔫
    have h1 : ((levelCoverTrue U 𝔫).σY' g).asIso.hom ≫ levelCoverTrueToGlobal U 𝔫 =
        levelCoverTrueToGlobal U 𝔫 ≫ (yTrueActμ U.G 𝔫 g).asIso.hom :=
      pullback.lift_fst _ _ _
    have h2 : (yOrbUnrAct U 𝔫 o (yTrueActElem U.G 𝔫 g o q)).asIso.hom ≫ yOrbUnrToGlobal U 𝔫 o =
        yOrbUnrToGlobal U 𝔫 o ≫
          (yOrbActμ U.G 𝔫 (orbitBaseClass 𝔫 o) (yTrueActElem U.G 𝔫 g o q)).asIso.hom :=
      pullback.lift_fst _ _ _
    rw [h1, ← Category.assoc, yTrueUnrι_toGlobal, Category.assoc, yTrueιμ_act,
      yTrueUnrι_toGlobal, ← Category.assoc ((yOrbUnrAct U 𝔫 o _).asIso.hom), h2, Category.assoc]
  · change yTrueUnrι U 𝔫 o q ≫ ((levelCoverTrue U 𝔫).σY' g).asIso.hom ≫
        (levelCoverTrue U 𝔫).sY' =
      (yOrbUnrAct U 𝔫 o (yTrueActElem U.G 𝔫 g o q)).asIso.hom ≫
        yTrueUnrι U 𝔫 o ((g.1 o).1.2 • q) ≫ (levelCoverTrue U 𝔫).sY'
    rw [(levelCoverTrue U 𝔫).hσY'_over g, yTrueUnrι_base, yTrueUnrι_base]
    exact (yOrbUnrAct_over U 𝔫 o (yTrueActElem U.G 𝔫 g o q)).symm

theorem yTrueUnrι_injective_pair (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {o₁ o₂ : OrbitIndex 𝔫} {q₁ q₂ : OrbitQ 𝔫}
    {y₁ : yOrbUnr U 𝔫 o₁} {y₂ : yOrbUnr U 𝔫 o₂}
    (h : yTrueUnrι U 𝔫 o₁ q₁ y₁ = yTrueUnrι U 𝔫 o₂ q₂ y₂) : o₁ = o₂ ∧ q₁ = q₂ := by
  have h1 : (yTrueUnrι U 𝔫 o₁ q₁ ≫ levelCoverTrueToGlobal U 𝔫) y₁ =
      (yTrueUnrι U 𝔫 o₂ q₂ ≫ levelCoverTrueToGlobal U 𝔫) y₂ :=
    congrArg (levelCoverTrueToGlobal U 𝔫) h
  rw [yTrueUnrι_toGlobal, yTrueUnrι_toGlobal] at h1
  exact yTrueιμ_injective_pair U.G 𝔫 h1

theorem yTrueUnrι_surjective (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (x : (levelCoverTrue U 𝔫).Y') :
    ∃ (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) (y : yOrbUnr U 𝔫 o), yTrueUnrι U 𝔫 o q y = x := by
  obtain ⟨o, q, z, hz⟩ := yTrueιμ_surjective U.G 𝔫 (levelCoverTrueToGlobal U 𝔫 x)
  have hmem : x ∈ Set.range (yTrueUnrι U 𝔫 o q) := by
    let e := (isPullback_yTrueUnrι U 𝔫 o q).isoPullback
    have hcomp : e.hom ≫ pullback.snd (yTrueιμ U.G 𝔫 o q) (levelCoverTrueToGlobal U 𝔫) =
        yTrueUnrι U 𝔫 o q := by simp [e]
    rw [← hcomp]
    have hx_rng : x ∈ Set.range (pullback.snd (yTrueιμ U.G 𝔫 o q) (levelCoverTrueToGlobal U 𝔫)) := by
      rw [Scheme.Pullback.range_snd]
      exact ⟨z, hz⟩
    obtain ⟨w, hw⟩ := hx_rng
    refine ⟨e.inv w, ?_⟩
    change (e.inv ≫ e.hom ≫ pullback.snd _ _) w = x
    rw [Iso.inv_hom_id_assoc]
    exact hw
  obtain ⟨y, hy⟩ := hmem
  exact ⟨o, q, y, hy⟩

end YOrbUnr

/-! ### 2. Normality, Properness, Flatness, and Stalk G-Ring Property -/

section SchemeProperties

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

theorem isNormalScheme_yOrbUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) : IsNormalScheme (yOrbUnr U 𝔫 o) := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsDedekindDomain U.G.OGlob := U.G.isDedekindDomain_OGlob
  let : CharZero U.G.OGlob := U.G.charZero_OGlob
  let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  have : U.S.𝔭.IsPrime := U.S.h𝔭_prime
  have : IsNormalScheme (yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)) :=
    isNormalScheme_yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)
  have : LocallyOfFiniteType (yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)) :=
    locallyOfFiniteType_yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)
  exact isNormalScheme_pullback_dedekind_to_adicCompletion U.S.𝔭 U.S.h𝔭_ne_bot
    (yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o))

theorem isProper_yOrbUnrBase (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) : IsProper (yOrbUnrBase U 𝔫 o) := by
  have : IsProper (yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)) :=
    isProper_yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)
  infer_instance

theorem isLocallyNoetherian_yOrbUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) : IsLocallyNoetherian (yOrbUnr U 𝔫 o) := by
  have : IsProper (yOrbUnrBase U 𝔫 o) := isProper_yOrbUnrBase U 𝔫 o
  exact LocallyOfFiniteType.isLocallyNoetherian (yOrbUnrBase U 𝔫 o)

theorem flat_yOrbUnrToGlobal (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) : Flat (yOrbUnrToGlobal U 𝔫 o) := by
  let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  have : Flat (gUnr U) := Flat.SpecMap_iff.mpr U.S.flat_toUnr
  exact MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback (yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)) (gUnr U)).flip inferInstance

theorem isDominant_yOrbBaseμ (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : IsDominant (yOrbBaseμ M 𝔫 c₀) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset
    (closure_mono (Set.singleton_subset_iff.mpr
      ⟨genericPoint (yOrbμ M 𝔫 c₀), yOrbBaseOfField_genericPoint M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)⟩))
    (genericPoint_spec (Spec (.of M.OGlob))))⟩

theorem flat_yOrbBaseμ (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Flat (yOrbBaseμ M 𝔫 c₀) := by
  let : IsDedekindDomain M.OGlob := M.isDedekindDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  have : IsDominant (yOrbBaseμ M 𝔫 c₀) := isDominant_yOrbBaseμ M 𝔫 c₀
  exact flat_of_isDominant_over_dedekind (yOrbBaseμ M 𝔫 c₀)

theorem flat_yOrbUnrBase (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) : Flat (yOrbUnrBase U 𝔫 o) := by
  have : Flat (yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)) :=
    flat_yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)
  infer_instance

/-- Every stalk of any scheme locally of finite type over `Spec U.S.OUnr` is a G-ring. -/
theorem isGRing_stalk_of_locallyOfFiniteType_OUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of U.S.OUnr)) [LocallyOfFiniteType sY] (x : Y) :
    IsGRing (Y.presheaf.stalk x) := by
  have : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : Algebra ℤ_[p] U.S.OUnr := U.S.algebraPadicInt
  have _ : Module.Finite ℤ_[p] U.S.OUnr := U.S.moduleFinite_padicInt
  obtain ⟨W, hW, hxW, _⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : Y.Opens)) (TopologicalSpace.Opens.mem_top x)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : CommRingCat.of U.S.OUnr ⟶ Γ(Y, W),
      Spec.map ψ = hW.fromSpec ≫ sY := Spec.map_surjective _
  have hψ_ft : ψ.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := ψ)).mp (by rw [hψ]; infer_instance)
  have : IsGRing Γ(Y, W) := by
    let _ : Algebra U.S.OUnr Γ(Y, W) := ψ.hom.toAlgebra
    have : Algebra.FiniteType U.S.OUnr Γ(Y, W) := RingHom.finiteType_algebraMap.mp hψ_ft
    exact isGRing_of_finiteType_of_mvPolynomial (isGRing_mvPolynomial_of_finite_padicInt p U.S.OUnr)
  let _ := Y.presheaf.algebra_section_stalk ⟨x, hxW⟩
  have := hW.isLocalization_stalk ⟨x, hxW⟩
  exact IsGRing.of_isLocalization (hW.primeIdealOf ⟨x, hxW⟩).asIdeal.primeCompl

theorem isGRing_stalk_yOrbUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (x : yOrbUnr U 𝔫 o) : IsGRing ((yOrbUnr U 𝔫 o).presheaf.stalk x) := by
  have : IsProper (yOrbUnrBase U 𝔫 o) := isProper_yOrbUnrBase U 𝔫 o
  exact isGRing_stalk_of_locallyOfFiniteType_OUnr U (yOrbUnrBase U 𝔫 o) x

theorem isGRing_stalk_levelCoverTrue (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (x : (levelCoverTrue U 𝔫).Y') :
    IsGRing ((levelCoverTrue U 𝔫).Y'.presheaf.stalk x) := by
  let s : (levelCoverTrue U 𝔫).Y' ⟶ Spec (.of U.S.OUnr) := (levelCoverTrue U 𝔫).sY'
  have : IsProper s := by
    change IsProper (levelCoverTrue U 𝔫).sY'
    rw [← (levelCoverTrue U 𝔫).hf_over]
    exact MorphismProperty.comp_mem @IsProper _ _ inferInstance
      (isProper_proj_toSpecCoeff (levelCoverTrue U 𝔫).E.O' (levelCoverTrue U 𝔫).σ)
  exact isGRing_stalk_of_locallyOfFiniteType_OUnr U s x

end SchemeProperties

/-! ### 3. `EnlargedMAux` Primitive Roots in `U.S.OUnrˣ` for `TrueSetup P p 𝔫` -/

section TrueSetupPrimitiveRoots

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
theorem primeToPAbsNorm_eq_primeToPNorm (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    primeToPAbsNorm p 𝔫 = primeToPNorm p 𝔫 := rfl

/-- On `U : TrueSetup P p 𝔫`, every divisor `d ∣ primeToPAbsNorm p 𝔫` yields a primitive `d`-th
root of unity `ζ ∈ U.S.OUnrˣ` with `IsUnit (d : U.S.OUnr)` and `IsUnit (ζ^a - 1)` whenever
`¬ d ∣ a`. -/
theorem exists_primitiveRoot_OUnr_trueSetup {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫) {d : ℕ} (hd : d ∣ primeToPAbsNorm p 𝔫) :
    ∃ ζ : U.S.OUnrˣ,
      IsPrimitiveRoot (ζ : U.S.OUnr) d ∧
      IsUnit (d : U.S.OUnr) ∧
      (∀ (a : ℕ), ¬ d ∣ a → IsUnit ((ζ : U.S.OUnr) ^ a - 1)) ∧
      (∀ (a : ℤ), ¬ (d : ℤ) ∣ a → IsUnit (((ζ ^ a : U.S.OUnrˣ) : U.S.OUnr) - 1)) := by
  have hd_all : d ∣ U.G.M_glob * mAuxTrue p 𝔫 :=
    hd.trans ((primeToPNorm_dvd_mAuxTrue p 𝔫).trans (dvd_mul_left _ _))
  obtain ⟨ζ, hprim, hnat, hz⟩ := exists_primitiveRoot_OUnr_of_dvd U hd_all
  exact ⟨ζ, hprim, isUnit_natCast_OUnr_of_dvd U hd_all, hnat, hz⟩

end TrueSetupPrimitiveRoots

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
