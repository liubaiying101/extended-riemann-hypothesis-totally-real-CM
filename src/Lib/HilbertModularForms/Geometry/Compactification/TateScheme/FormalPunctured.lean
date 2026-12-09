module

public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Lib.HilbertModularForms.Geometry.Engine.HartogsExtension
import TauCeti.AlgebraicGeometry.Modules.CoherentHartogs

/-!
# The formal punctured spectrum `Spec T \ V(I)` and its Hartogs property

For a commutative ring `T` and an ideal `I ⊆ T`, `formalPunctured T I` is the open subscheme
`Spec T \ V(I)` of `Spec T`. In the application `T = FormalRingQ0Lat …` is the formal cusp ring and
`I` its augmentation ideal, so `formalPunctured T I` is the formal punctured neighbourhood `U_formal`
of a cusp.

When `T` is a Noetherian integrally closed domain and `V(I)` has codimension `≥ 2`, algebraic
Hartogs gives `Γ(U_formal, 𝒪) ≃+* T` (`formalPuncturedSectionsEquiv`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

variable (T : Type) [CommRing T] (I : Ideal T)

/-- The formal punctured spectrum `Spec T \ V(I)`, an open subscheme of `Spec T`. -/
def formalPunctured : (Spec (.of T)).Opens :=
  ⟨(PrimeSpectrum.zeroLocus (I : Set T))ᶜ, (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

variable {T I}

theorem mem_formalPunctured_iff (x : PrimeSpectrum T) :
    (x : Spec (.of T)) ∈ formalPunctured T I ↔ ¬ I ≤ x.asIdeal :=
  Iff.rfl

/-- `Spec` of an integrally closed domain is a normal scheme. -/
theorem isNormalScheme_spec [IsDomain T] [IsIntegrallyClosed T] :
    IsNormalScheme (Spec (.of T)) :=
  (isNormalScheme_Spec_iff (.of T)).mpr ‹_›

variable (T I)

/-- **Hartogs on the formal punctured spectrum (bijectivity).** If `T` is a Noetherian integrally
closed domain and every point of `V(I)` has coheight `≥ 2`, restriction
`Γ(Spec T, 𝒪) → Γ(Spec T \ V(I), 𝒪)` is bijective. -/
theorem formalPunctured_restrict_bijective [IsNoetherianRing T] [IsDomain T] [IsIntegrallyClosed T]
    (hcodim : ∀ x ∉ formalPunctured T I, 2 ≤ Order.coheight x) :
    Function.Bijective ((Spec (.of T)).presheaf.map (formalPunctured T I).leTop.op) := by
  have : IsNormalScheme (Spec (.of T)) := isNormalScheme_spec
  exact Scheme.Modules.presheaf_map_leTop_bijective_of_two_le_depth
    (SheafOfModules.unit (Spec (.of T)).ringCatSheaf) (formalPunctured T I)
    fun x hx ↦ Engine.two_le_stalkDepth_unit_of_isNormalScheme (hcodim x hx)

/-- **Hartogs on the formal punctured spectrum.** `Γ(Spec T \ V(I), 𝒪) ≃+* T` when `T` is a
Noetherian integrally closed domain and `V(I)` has codimension `≥ 2`. The inverse is
`t ↦ t|_{U_formal}`. -/
def formalPuncturedSectionsEquiv [IsNoetherianRing T] [IsDomain T] [IsIntegrallyClosed T]
    (hcodim : ∀ x ∉ formalPunctured T I, 2 ≤ Order.coheight x) :
    Γ(Spec (.of T), formalPunctured T I) ≃+* T :=
  (RingEquiv.ofBijective ((Spec (.of T)).presheaf.map (formalPunctured T I).leTop.op).hom
    (formalPunctured_restrict_bijective T I hcodim)).symm.trans
    (Scheme.ΓSpecIso (.of T)).commRingCatIsoToRingEquiv

theorem formalPuncturedSectionsEquiv_symm_apply [IsNoetherianRing T] [IsDomain T]
    [IsIntegrallyClosed T] (hcodim : ∀ x ∉ formalPunctured T I, 2 ≤ Order.coheight x) (t : T) :
    (formalPuncturedSectionsEquiv T I hcodim).symm t =
      (Spec (.of T)).presheaf.map (formalPunctured T I).leTop.op
        ((Scheme.ΓSpecIso (.of T)).inv t) := by
  simp [formalPuncturedSectionsEquiv, RingEquiv.symm_trans_apply]
  rfl

/-- The formal punctured spectrum as a scheme, with `Γ(U_formal, ⊤) ≃+* T`. -/
def formalPuncturedTopEquiv [IsNoetherianRing T] [IsDomain T] [IsIntegrallyClosed T]
    (hcodim : ∀ x ∉ formalPunctured T I, 2 ≤ Order.coheight x) :
    Γ((formalPunctured T I).toScheme, ⊤) ≃+* T :=
  ((formalPunctured T I).topIso).commRingCatIsoToRingEquiv.trans
    (formalPuncturedSectionsEquiv T I hcodim)

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
