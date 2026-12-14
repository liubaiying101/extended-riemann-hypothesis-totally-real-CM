module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.SerreNormalityGlue
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Scheme.Normal.TranscendentalSeparable

/-!
# Integrality of a Flat Normal Scheme from Its Generic Fiber

Criteria for a scheme `Y`, flat and normal over an integral domain `O`, to be integral. They
hold for any such `Y` and use nothing about moduli of abelian varieties:
- `isIntegral_of_flat_of_isNormalScheme_of_irreducible_genericFiber`: by flatness the generic
  fiber is dense in `Y`, so `Y` is irreducible as soon as the generic fiber is; a normal scheme is
  reduced, hence `Y` is integral;
- `isIntegral_pullback_of_geometricallyConnected_genericFiber`: if the generic fiber of `Y` is
  geometrically connected and `O` has characteristic zero, then a flat normal base change of `Y`
  along an injection `O →+* O_unr` of domains is integral. Its generic fiber is a base change of
  that of `Y` along the extension of fraction fields, so it is connected, and it is normal
  because that extension is separable; a connected normal Noetherian scheme is irreducible;
- `isIntegral_pullback_of_section_genericFiber`: the same when the generic fiber of `Y` is
  connected and has a rational point, which makes it geometrically connected.

## Implementation notes

`Mathlib.Combinatorics.Quiver.ReflQuiver` is imported for its instance `catToReflQuiver`. The
files that apply these criteria have it in scope, so their morphisms `Y ⟶ Spec O` are arrows
of the quiver it provides; with the import, the statements here are elaborated the same way.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry
open scoped nonZeroDivisors

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange

section GeneralIntegrality

private lemma range_specFractionRing {O : Type} [CommRing O] [IsDomain O] :
    Set.range (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) =
      {genericPoint (Spec (.of O))} := by
  ext y
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, rfl⟩
    rw [genericPoint_eq_bot_of_affine]
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap O (FractionRing O)) q.asIdeal = ⊥
    rw [eq_bot_iff]
    intro a ha
    have h0 : algebraMap O (FractionRing O) a = 0 := by
      have hq0 : q.asIdeal = ⊥ := (Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top
      change algebraMap O (FractionRing O) a ∈ q.asIdeal at ha
      rwa [hq0, Ideal.mem_bot] at ha
    exact (IsFractionRing.injective O (FractionRing O)) (h0.trans (map_zero _).symm)
  · intro hy
    subst hy
    refine ⟨genericPoint (Spec (.of (FractionRing O))), ?_⟩
    rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap O (FractionRing O)) ⊥ = ⊥
    rw [eq_bot_iff]
    intro a ha
    exact (IsFractionRing.injective O (FractionRing O))
      ((Ideal.mem_bot.mp ha).trans (map_zero _).symm)

/-- A flat normal scheme over an integral domain with irreducible generic fiber is integral. -/
theorem isIntegral_of_flat_of_isNormalScheme_of_irreducible_genericFiber
    {Y : Scheme.{0}} {O : Type} [CommRing O] [IsDomain O]
    (toBase : Y ⟶ Spec (.of O)) [Flat toBase] [IsNormalScheme Y]
    (hgen : IrreducibleSpace
      ((pullback toBase (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) :
        Scheme.{0}))) :
    AlgebraicGeometry.IsIntegral Y := by
  let ιK := Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))
  let pK := pullback.fst toBase ιK
  have hdense : Dense (Set.range pK) := by
    rw [dense_iff_inter_open]
    intro U hU_open hU_ne
    obtain ⟨x, hxU⟩ := hU_ne
    have hgen_map : GeneralizingMap toBase := Flat.generalizingMap toBase
    have hspec : genericPoint (Spec (.of O)) ⤳ toBase x := genericPoint_specializes (toBase x)
    obtain ⟨y, hyx, hy_eq⟩ := hgen_map hspec
    have hyU : y ∈ U := hyx.mem_open hU_open hxU
    have hy_rng : y ∈ Set.range pK := by
      rw [Scheme.Pullback.range_fst, range_specFractionRing]
      exact hy_eq
    exact ⟨y, hyU, hy_rng⟩
  have h_irred : IrreducibleSpace Y := by
    have hirr_rng : IsIrreducible (Set.range pK) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image pK pK.continuous.continuousOn
    have hirr_univ : IsIrreducible (Set.univ : Set Y) :=
      hdense.closure_eq ▸ hirr_rng.closure
    exact @IrreducibleSpace.mk Y _ ⟨hirr_univ.isPreirreducible⟩ ⟨hirr_univ.nonempty.some⟩
  have h_red : IsReduced Y := IsNormalScheme.isReduced Y
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

/-- Geometric connectedness of the generic fiber `Y_K` over `K = FractionRing O` (`CharZero K`)
yields `AlgebraicGeometry.IsIntegral` on any flat normal base change `Y_{O_unr}`. -/
theorem isIntegral_pullback_of_geometricallyConnected_genericFiber
    {O O_unr : Type} [CommRing O] [IsDomain O] [CharZero O]
    [CommRing O_unr] [IsDomain O_unr] (φ : O →+* O_unr) (hφ : Function.Injective φ)
    {Y : Scheme.{0}} (toBase : Y ⟶ Spec (.of O))
    [Flat (pullback.snd toBase (Spec.map (CommRingCat.ofHom φ)))]
    [IsNormalScheme Y] [IsNormalScheme (pullback toBase (Spec.map (CommRingCat.ofHom φ)))]
    [LocallyOfFiniteType toBase]
    (hgc : GeometricallyConnected
      (pullback.snd toBase (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))))) :
    AlgebraicGeometry.IsIntegral (pullback toBase (Spec.map (CommRingCat.ofHom φ))) := by
  let Y_unr : Scheme.{0} := pullback toBase (Spec.map (CommRingCat.ofHom φ))
  let toBase_unr : Y_unr ⟶ Spec (.of O_unr) := pullback.snd toBase (Spec.map (CommRingCat.ofHom φ))
  let K := FractionRing O
  let K_unr := FractionRing O_unr
  let hinj_comp : Function.Injective ((algebraMap O_unr K_unr).comp φ) :=
    (IsFractionRing.injective O_unr K_unr).comp hφ
  let φK : K →+* K_unr := IsFractionRing.lift hinj_comp
  let fK := Spec.map (CommRingCat.ofHom (algebraMap O K))
  let fK_unr := Spec.map (CommRingCat.ofHom (algebraMap O_unr K_unr))
  let gK := Spec.map (CommRingCat.ofHom φK)
  let Y_K := pullback toBase fK
  let Y_K_unr := pullback toBase_unr fK_unr
  let Y_K_unr' := pullback (pullback.snd toBase fK) gK
  have hfac : fK_unr ≫ Spec.map (CommRingCat.ofHom φ) = gK ≫ fK := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; ext x
    change algebraMap O_unr K_unr (φ x) = φK (algebraMap O K x)
    exact (IsFractionRing.lift_algebraMap hinj_comp x).symm
  let e1 : Y_K_unr ≅ pullback toBase (fK_unr ≫ Spec.map (CommRingCat.ofHom φ)) :=
    pullbackLeftPullbackSndIso toBase (Spec.map (CommRingCat.ofHom φ)) fK_unr
  let e2 : pullback toBase (fK_unr ≫ Spec.map (CommRingCat.ofHom φ)) ≅ pullback toBase (gK ≫ fK) :=
    pullback.congrHom rfl hfac
  let e3 : pullback toBase (gK ≫ fK) ≅ Y_K_unr' :=
    (pullbackLeftPullbackSndIso toBase fK gK).symm
  let e : Y_K_unr ≅ Y_K_unr' := e1 ≪≫ e2 ≪≫ e3
  let _ : Algebra K K_unr := φK.toAlgebra
  have _ : CharZero K := IsFractionRing.charZero O
  have _ : PerfectField K := @PerfectField.ofCharZero K _ inferInstance
  have _ : Algebra.IsTranscendentalSeparable K K_unr := inferInstance
  have hnorm_K : IsNormalScheme Y_K := isNormalScheme_pullback_localization O⁰ toBase
  have hnorm_unr' : IsNormalScheme Y_K_unr' :=
    isNormalScheme_pullback_of_isTranscendentalSeparable (pullback.snd toBase fK)
  have hconn_unr' : ConnectedSpace Y_K_unr' :=
    hgc.geometrically_connectedSpace gK (pullback.fst _ _) (pullback.snd _ _)
      (IsPullback.of_hasPullback (pullback.snd toBase fK) gK)
  have _ : LocallyOfFiniteType (pullback.snd (pullback.snd toBase fK) gK) := inferInstance
  have _ : IsLocallyNoetherian Y_K_unr' :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd (pullback.snd toBase fK) gK)
  have hirr_unr' : IrreducibleSpace Y_K_unr' :=
    irreducibleSpace_of_connected_of_isDomain_stalk Y_K_unr' fun x ↦
      (isNormalScheme_iff_forall_stalk.mp hnorm_unr' x).1
  have hirr_unr : IrreducibleSpace Y_K_unr := by
    have h_univ : IsIrreducible (Set.univ : Set Y_K_unr) := by
      have him := (IrreducibleSpace.isIrreducible_univ Y_K_unr').image
        (e.inv : Y_K_unr' → Y_K_unr) e.inv.continuous.continuousOn
      have hrng : e.inv '' Set.univ = (Set.univ : Set Y_K_unr) := by
        ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.hom x, trivial, ?_⟩⟩
        change (e.hom ≫ e.inv) x = x; simp
      exact hrng ▸ him
    exact @IrreducibleSpace.mk Y_K_unr _ ⟨h_univ.isPreirreducible⟩ ⟨h_univ.nonempty.some⟩
  exact isIntegral_of_flat_of_isNormalScheme_of_irreducible_genericFiber toBase_unr hirr_unr

/-- A `FractionRing O`-rational point on the connected generic fiber `Y_K` gives
`AlgebraicGeometry.IsIntegral Y_{O_unr}`. -/
theorem isIntegral_pullback_of_section_genericFiber
    {O O_unr : Type} [CommRing O] [IsDomain O] [CharZero O]
    [CommRing O_unr] [IsDomain O_unr] (φ : O →+* O_unr) (hφ : Function.Injective φ)
    {Y : Scheme.{0}} (toBase : Y ⟶ Spec (.of O))
    [Flat (pullback.snd toBase (Spec.map (CommRingCat.ofHom φ)))]
    [IsNormalScheme Y] [IsNormalScheme (pullback toBase (Spec.map (CommRingCat.ofHom φ)))]
    [LocallyOfFiniteType toBase]
    (hconn : ConnectedSpace
      ((pullback toBase (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) :
        Scheme.{0})))
    {s : Spec (.of (FractionRing O)) ⟶
      pullback toBase (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))}
    (hs : s ≫ pullback.snd toBase _ = 𝟙 _) :
    AlgebraicGeometry.IsIntegral (pullback toBase (Spec.map (CommRingCat.ofHom φ))) :=
  isIntegral_pullback_of_geometricallyConnected_genericFiber φ hφ toBase
    (TauCeti.geometricallyConnected_of_section hs)

end GeneralIntegrality

end Lib.HilbertModularForms.Geometry.Engine.BaseChange
