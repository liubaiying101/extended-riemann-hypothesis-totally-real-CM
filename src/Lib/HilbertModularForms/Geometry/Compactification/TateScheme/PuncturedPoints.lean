module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FormalPunctured
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Points and functions on the formal punctured spectrum

This file supplies the geometric hypotheses of `exists_tateFormalHodgeTriv_of_bypass` on
`U_formal = Spec T \ V(I)`:

* `isIntegral_formalPunctured`: `U_formal` is integral when `T` is a domain and `U_formal` is nonempty;
* `isNormalScheme_formalPunctured`: `U_formal` is normal when `T` is integrally closed;
* `puncturedFun t`: the function `t ∈ T` restricted to `U_formal`, with
  `mem_basicOpen_puncturedFun` (`η = (𝔭)` lies in `D(t)` iff `t ∉ 𝔭`) and
  `puncturedFun_ne_zero`.

In the application `𝔭 = (p)`, the special-fibre point of P1.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

variable (T : Type) [CommRing T] (I : Ideal T)

/-- `U_formal` is a normal scheme when `T` is an integrally closed domain. -/
theorem isNormalScheme_formalPunctured [IsDomain T] [IsIntegrallyClosed T] :
    IsNormalScheme (formalPunctured T I).toScheme :=
  haveI := isNormalScheme_spec (T := T)
  inferInstance

/-- `U_formal` is integral when `T` is a domain and `U_formal` has a point. -/
theorem isIntegral_formalPunctured [IsDomain T] (x : Spec (.of T)) (hx : x ∈ formalPunctured T I) :
    IsIntegral (formalPunctured T I).toScheme :=
  haveI : Nonempty (formalPunctured T I) := ⟨⟨x, hx⟩⟩
  inferInstance

/-- The function `t ∈ T` restricted to `U_formal`. -/
def puncturedFun (t : T) : Γ((formalPunctured T I).toScheme, ⊤) :=
  (formalPunctured T I).ι.appTop ((Scheme.ΓSpecIso (.of T)).inv t)

variable {T I}

/-- A point `𝔭 ∈ U_formal` lies in the basic open of `t|_{U_formal}` iff `t ∉ 𝔭`. -/
theorem mem_basicOpen_puncturedFun (x : Spec (.of T)) (hx : x ∈ formalPunctured T I) (t : T) :
    (⟨x, hx⟩ : (formalPunctured T I).toScheme) ∈
        (formalPunctured T I).toScheme.basicOpen (puncturedFun T I t) ↔
      t ∉ (show PrimeSpectrum T from x).asIdeal := by
  rw [puncturedFun, ← Scheme.preimage_basicOpen_top]
  change x ∈ (Spec (.of T)).basicOpen ((Scheme.ΓSpecIso (.of T)).inv t) ↔ _
  rw [basicOpen_eq_of_affine]
  exact PrimeSpectrum.mem_basicOpen _ _

/-- A nonzero `t ∈ T` stays nonzero on a nonempty `U_formal` (`T` a domain). -/
theorem puncturedFun_ne_zero [IsDomain T] (x : Spec (.of T)) (hx : x ∈ formalPunctured T I)
    {t : T} (ht : t ≠ 0) : puncturedFun T I t ≠ 0 := by
  intro h0
  have hbot : (⊥ : PrimeSpectrum T) ∈ formalPunctured T I :=
    ((PrimeSpectrum.le_iff_specializes _ _).mp
      (bot_le : (⊥ : PrimeSpectrum T) ≤ (show PrimeSpectrum T from x))).mem_open
      (formalPunctured T I).isOpen hx
  have hmem := (mem_basicOpen_puncturedFun (⊥ : PrimeSpectrum T) hbot t).mpr
    (by simpa [PrimeSpectrum.asIdeal_bot] using ht)
  rw [h0, Scheme.basicOpen_zero] at hmem
  exact hmem

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
