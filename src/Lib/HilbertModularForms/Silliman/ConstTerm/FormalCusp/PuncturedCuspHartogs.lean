module

public import Lib.HilbertModularForms.Geometry.Engine.AnalyticallyNormalOfGRing
public import Lib.HilbertModularForms.Geometry.Engine.HartogsExtension
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatFullRank
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspDim
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelQExpK
import TauCeti.AlgebraicGeometry.Cover.Open

/-!
# Formal Punctured Spectrum Hartogs Extension

1. `formalPuncturedCusp_sectionsEquiv_of_isNormal`:
   for any Noetherian normal domain `T` and ideal `I_aug` with `2 ≤ Order.coheight x` on
   `V(I_aug)`, `Γ(Spec (.of T), formalPuncturedCusp T I_aug) ≃+* T`.
2. `formalPuncturedCusp_sectionsEquiv`:
   specialization to `T = FormalRingQ0Lat ... A` and `I_aug = FormalRingQ0Lat.augIdeal A`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField Order TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp

section PuncturedHartogs

/-- **Abstract Formal Punctured Spectrum Hartogs**: for a Noetherian normal domain `T` and an ideal
`I_aug` whose zero locus `V(I_aug)` has `2 ≤ Order.coheight x` at every point, restriction maps
`Γ(Spec T, Spec T \ V(I_aug)) ≃+* T`. -/
def formalPuncturedCusp_sectionsEquiv_of_isNormal
    (T : Type) [CommRing T] [IsDomain T] [IsNoetherianRing T] [IsIntegrallyClosed T]
    (I_aug : Ideal T)
    (hcodim : ∀ x : Spec (.of T), I_aug ≤ x.asIdeal → 2 ≤ Order.coheight x) :
    Γ(Spec (.of T), formalPuncturedCusp T I_aug) ≃+* T :=
  let _ : IsNormalScheme (Spec (.of T)) := isNormalScheme_Spec (.of T)
  let _ : IsLocallyNoetherian (Spec (.of T)) := inferInstance
  let ℒ : InvertibleSheaf (Spec (.of T)) :=
    ⟨_root_.SheafOfModules.unit (Spec (.of T)).ringCatSheaf,
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_unit _⟩
  let U := formalPuncturedCusp T I_aug
  have hcodim' : ∀ x ∉ U, 2 ≤ Order.coheight x := fun x hx ↦
    hcodim x (not_not.mp (mem_formalPuncturedCusp_iff.not.mp hx))
  have hbij : Function.Bijective ((Spec (.of T)).presheaf.map U.leTop.op).hom :=
    hartogs_sections_bijective_of_isInvertible ℒ U hcodim'
  (RingEquiv.ofBijective ((Spec (.of T)).presheaf.map U.leTop.op).hom hbij).symm.trans
    (Scheme.ΓSpecIso (.of T)).commRingCatIsoToRingEquiv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Formal Punctured Spectrum Hartogs for `FormalRingQ0Lat`**:
`Γ(Spec (.of T), formalPuncturedCusp T (FormalRingQ0Lat.augIdeal A)) ≃+* T`. -/
def formalPuncturedCusp_sectionsEquiv (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    (hL_ne : L ≠ ⊥)
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed (FormalRingQ0Lat L M_hi hL U hU hUL A)] :
    Γ(Spec (.of (FormalRingQ0Lat L M_hi hL U hU hUL A)),
        formalPuncturedCusp (FormalRingQ0Lat L M_hi hL U hU hUL A)
          (FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
            (U := U) (hU := hU) (hUL := hUL) A)) ≃+*
      FormalRingQ0Lat L M_hi hL U hU hUL A :=
  let _ : IsDomain (FormalRingQ0Lat L M_hi hL U hU hUL A) := isDomain_formalRingQ0Lat
  let _ : IsNoetherianRing (FormalRingQ0Lat L M_hi hL U hU hUL A) :=
    isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne A
  formalPuncturedCusp_sectionsEquiv_of_isNormal
    (FormalRingQ0Lat L M_hi hL U hU hUL A) (FormalRingQ0Lat.augIdeal A)
    (two_le_coheight_formalRingQ0Lat_augIdeal hg hL_ne)

end PuncturedHartogs

end Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
