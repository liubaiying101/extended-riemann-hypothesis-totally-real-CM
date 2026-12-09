module

public import Lib.HilbertModularForms.Geometry.DelignePappas.LocalModelDef
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Scheme.Unibranch
import Lib.HilbertModularForms.Geometry.DelignePappas.FlatLCI
import Lib.HilbertModularForms.Geometry.DelignePappas.SeparableSmooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Scheme.Regular.Locus

/-!
# Special-Fiber Normality and Smooth Locus of `DPLocalModel F p`

Proves:
* `isNormalScheme_DPLocalModelSpecialFiber`: `DPLocalModelSpecialFiber F p` is normal for every
  totally real field `F` and every prime `p` (including `p = 2` and `p ∣ d_F`);
* `isGeometricallyUnibranch_DPLocalModelSpecialFiber`: the special fiber is geometrically
  unibranch;
* `smoothOfRelativeDimension_dpSmoothLocus` and `dense_dpSpecialFiberSmoothLocus`: the smooth
  locus has relative dimension `g` and is dense in the special fiber.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry NumberField

namespace Lib.HilbertModularForms.Geometry.DelignePappas

/-- **Main Normality Theorem (Special Fiber).** For every totally real number field `F` and every
prime `p` (including `p = 2` and `p ∣ d_F`), the mod-`p` special fiber
`DPLocalModelSpecialFiber F p` is a normal scheme. -/
theorem isNormalScheme_DPLocalModelSpecialFiber (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    IsNormalScheme (DPLocalModelSpecialFiber F p) := by
  have := isCohenMacaulay_DPLocalModelSpecialFiber F p
  refine isNormalScheme_iff_forall_affineOpens.mpr fun U ↦ ?_
  have hcm := U.property.isCohenMacaulay
  have : IsNoetherianRing Γ(DPLocalModelSpecialFiber F p, U) := hcm.1
  have hS2 : Module.SatisfiesSerreS 2 _ _ :=
    TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp hcm 2
  have hR1 : Ring.SatisfiesSerreR 1 Γ(DPLocalModelSpecialFiber F p, U) := by
    refine Ring.satisfiesSerreR_iff.2 fun q _ hq ↦ ?_
    let y : Spec (.of Γ(DPLocalModelSpecialFiber F p, U)) := ⟨q, inferInstance⟩
    let x := U.property.fromSpec y
    have hyx : x ∈ (U : (DPLocalModelSpecialFiber F p).Opens) := U.property.range_fromSpec.le ⟨y, rfl⟩
    have : y.asIdeal.IsPrime := y.isPrime
    have := U.property.isOpenImmersion_fromSpec
    have hco : Order.coheight x ≤ 1 := by
      rw [coheight_eq_of_isOpenImmersion U.property.fromSpec (x := y),
        ← idealHeight_eq_coheight (.of Γ(DPLocalModelSpecialFiber F p, U)) y]
      exact hq
    have hsm : x ∈ (DPLocalModelSpecialFiberToSpec F p).smoothLocus := by
      by_contra hnot
      exact absurd (two_le_coheight_of_notMem_smoothLocus_specialFiber F p x hnot |>.trans hco)
        (by decide)
    have hreg := (DPLocalModelSpecialFiberToSpec F p).mem_regularLocus_of_mem_smoothLocus hsm
      (Scheme.mem_regularLocus.mpr (isRegularLocalRing_stalk_Spec (.of (ZMod p)) _))
    have : IsRegularLocalRing ((DPLocalModelSpecialFiber F p).presheaf.stalk x) :=
      Scheme.mem_regularLocus.mp hreg
    let := TopCat.Presheaf.algebra_section_stalk (DPLocalModelSpecialFiber F p).presheaf ⟨x, hyx⟩
    have := U.property.isLocalization_stalk ⟨x, hyx⟩
    have hp : U.property.primeIdealOf ⟨x, hyx⟩ = y :=
      U.property.isOpenImmersion_fromSpec.base_open.injective (U.property.fromSpec_primeIdealOf _)
    have : IsLocalization.AtPrime ((DPLocalModelSpecialFiber F p).presheaf.stalk x) q := by
      simpa [hp] using U.property.isLocalization_stalk ⟨x, hyx⟩
    exact .of_ringEquiv (IsLocalization.algEquiv q.primeCompl
      ((DPLocalModelSpecialFiber F p).presheaf.stalk x) (Localization.AtPrime q)).toRingEquiv
  exact (isNormalScheme_Spec_iff_forall_localization _).mpr
    (TauCeti.forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.mpr
      ⟨hR1, hS2⟩)

/-- The mod-`p` special fiber `DPLocalModelSpecialFiber F p` is geometrically unibranch. -/
theorem isGeometricallyUnibranch_DPLocalModelSpecialFiber (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    AlgebraicGeometry.IsGeometricallyUnibranch (DPLocalModelSpecialFiber F p) := by
  have := isNormalScheme_DPLocalModelSpecialFiber F p
  infer_instance

/-- The smooth locus of `DPLocalModel F p ⟶ Spec ℤ_[p]`. -/
def dpSmoothLocus (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] :
    (DPLocalModel F p).Opens :=
  (DPLocalModelToSpec F p).smoothLocus

/-- The smooth locus of the special fiber `DPLocalModelSpecialFiber F p ⟶ Spec (ZMod p)`. -/
def dpSpecialFiberSmoothLocus (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] :
    (DPLocalModelSpecialFiber F p).Opens :=
  (DPLocalModelSpecialFiberToSpec F p).smoothLocus

/-- The smooth locus `dpSmoothLocus F p` is smooth of relative dimension `g = [F : ℚ]` over
`Spec ℤ_[p]`. -/
theorem smoothOfRelativeDimension_dpSmoothLocus (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    SmoothOfRelativeDimension (Module.finrank ℚ F)
      ((dpSmoothLocus F p).ι ≫ DPLocalModelToSpec F p) := by
  have := pureRelativeDimension_DPLocalModel F p
  exact AlgebraicGeometry.Scheme.Hom.smoothOfRelativeDimension_smoothLocus_ι_comp
    (DPLocalModelToSpec F p)

/-- The smooth locus `dpSpecialFiberSmoothLocus F p` is dense in the special fiber
`DPLocalModelSpecialFiber F p`. -/
theorem dense_dpSpecialFiberSmoothLocus (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    Dense (dpSpecialFiberSmoothLocus F p : Set (DPLocalModelSpecialFiber F p)) := by
  have := (isCohenMacaulay_DPLocalModelSpecialFiber F p).toIsLocallyNoetherian
  rw [dense_iff_inter_open]
  intro V hVo ⟨y, hy⟩
  obtain ⟨U, hU, hyU, hUV⟩ :=
    exists_isAffineOpen_mem_and_subset
      (show y ∈ (⟨V, hVo⟩ : (DPLocalModelSpecialFiber F p).Opens) from hy)
  obtain ⟨q₀, hq₀, _⟩ :=
    Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal)
  let z : Spec (.of Γ(DPLocalModelSpecialFiber F p, U)) := ⟨q₀, hq₀.1.1⟩
  let η := hU.fromSpec z
  have hηU : η ∈ U := hU.range_fromSpec.le ⟨z, rfl⟩
  have : z.asIdeal.IsPrime := z.isPrime
  have hz0 : Order.coheight z = 0 :=
    (idealHeight_eq_coheight (.of Γ(DPLocalModelSpecialFiber F p, U)) z).symm.trans
      (Ideal.height_eq_zero_iff.mpr hq₀)
  have := hU.isOpenImmersion_fromSpec
  have hη0 : Order.coheight η = 0 :=
    (coheight_eq_of_isOpenImmersion hU.fromSpec (x := z)).trans hz0
  refine ⟨η, hUV hηU, by_contra fun hnot ↦ ?_⟩
  have h2 := two_le_coheight_of_notMem_smoothLocus_specialFiber F p η hnot
  rw [hη0] at h2
  exact absurd h2 (by decide)

end Lib.HilbertModularForms.Geometry.DelignePappas
