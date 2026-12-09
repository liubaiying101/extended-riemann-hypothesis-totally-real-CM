module

public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.DepthAtPoint
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.CoherentHartogs
import TauCeti.RingTheory.CohenMacaulay.Normal

/-!
# Coherent Hartogs Extension Across Codimension `≥ 2` Cusps (`g ≥ 2` Koecher Principle)

Wraps `TauCeti.AlgebraicGeometry.Modules.CoherentHartogs` (Stacks 0E9I) and Serre's `(S₂)`
condition for normal locally Noetherian schemes to extend sections and isomorphisms of invertible
sheaves across codimension-`≥ 2` boundary loci `{x_C}` (e.g. extending `ℒ_θ ≅ ℒ'_{4m}` and the
Cartier Hasse invariant `H` from `U_ab^{norm}` to all of `Y_ζ` when `g ≥ 2`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Order
  TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Engine

universe u

theorem two_le_stalkDepth_unit_of_isNormalScheme {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsNormalScheme Y] {x : Y} (hx : 2 ≤ Order.coheight x) :
    2 ≤ Scheme.Modules.stalkDepth (SheafOfModules.unit Y.ringCatSheaf) x := by
  rw [Scheme.Modules.stalkDepth_unit]
  exact IsLocalRing.two_le_depth_of_isIntegrallyClosed <| by
    rw [ringKrullDim_stalk_eq_coheight]
    exact WithBot.coe_le_coe.mpr hx

theorem stalkDepth_eq_unit_of_isInvertible {Y : Scheme.{u}} (ℒ : InvertibleSheaf Y) (x : Y) :
    ℒ.obj.stalkDepth x = Scheme.Modules.stalkDepth (SheafOfModules.unit Y.ringCatSheaf) x := by
  rw [Scheme.Modules.stalkDepth_def, Scheme.Modules.stalkDepth_unit]
  obtain ⟨e⟩ := Scheme.Modules.nonempty_linearEquiv_stalk_of_isInvertible ℒ.obj x
  exact depth_eq_of_iso e.symm.toModuleIso

theorem two_le_stalkDepth_of_isInvertible {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsNormalScheme Y] (ℒ : InvertibleSheaf Y) {x : Y} (hx : 2 ≤ Order.coheight x) :
    2 ≤ ℒ.obj.stalkDepth x := by
  rw [stalkDepth_eq_unit_of_isInvertible]
  exact two_le_stalkDepth_unit_of_isNormalScheme hx

theorem hartogs_isIso_restrictAdjunction_of_isInvertible {Y U : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsNormalScheme Y] (ℒ : InvertibleSheaf Y)
    (j : U ⟶ Y) [IsOpenImmersion j] (hcodim : ∀ x ∉ j.opensRange, 2 ≤ Order.coheight x) :
    IsIso ((Scheme.Modules.restrictAdjunction j).unit.app ℒ.obj) :=
  Scheme.Modules.isIso_restrictAdjunction_unit_app_of_two_le_depth ℒ.obj j
    fun _ hx ↦ two_le_stalkDepth_of_isInvertible ℒ (hcodim _ hx)

theorem hartogs_sections_bijective_of_isInvertible {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsNormalScheme Y] (ℒ : InvertibleSheaf Y) (U : Y.Opens)
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) :
    Function.Bijective (ℒ.obj.presheaf.map U.leTop.op) :=
  Scheme.Modules.presheaf_map_leTop_bijective_of_two_le_depth ℒ.obj U
    fun _ hx ↦ two_le_stalkDepth_of_isInvertible ℒ (hcodim _ hx)

theorem hartogs_extend_section_unique {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsNormalScheme Y] (ℒ : InvertibleSheaf Y) (U : Y.Opens)
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) (sU : Γ(ℒ.obj, U)) :
    ∃! s : Γ(ℒ.obj, ⊤), ℒ.obj.presheaf.map U.leTop.op s = sU :=
  (hartogs_sections_bijective_of_isInvertible ℒ U hcodim).existsUnique sU

theorem hartogs_extend_iso_invertible {Y U : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsNormalScheme Y] (ℒ₁ ℒ₂ : InvertibleSheaf Y) (j : U ⟶ Y) [IsOpenImmersion j]
    (hcodim : ∀ x ∉ j.opensRange, 2 ≤ Order.coheight x)
    (eU : ℒ₁.obj.restrict j ≅ ℒ₂.obj.restrict j) :
    Nonempty (ℒ₁.obj ≅ ℒ₂.obj) := by
  have := hartogs_isIso_restrictAdjunction_of_isInvertible ℒ₁ j hcodim
  have := hartogs_isIso_restrictAdjunction_of_isInvertible ℒ₂ j hcodim
  exact ⟨asIso ((Scheme.Modules.restrictAdjunction j).unit.app ℒ₁.obj) ≪≫
    (Scheme.Modules.pushforward j).mapIso eU ≪≫
    (asIso ((Scheme.Modules.restrictAdjunction j).unit.app ℒ₂.obj)).symm⟩

end Lib.HilbertModularForms.Geometry.Engine
