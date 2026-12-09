module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-!
# Explicit trivialisations from nowhere-vanishing sections, and descent from tensor powers

* `isoUnitOfGenerator L s hs`: the explicit isomorphism `𝒪_X ≅ L`, `1 ↦ s`, attached to a global
  section `s` of an invertible sheaf with `X_s = ⊤`.
* `InvertibleSheaf.isoTrivialOfGenerator`: the same as an isomorphism `L ≅ trivial X` of line bundles.
* `nonvanishingLocus_eq_of_pow_isUnit`: if `e : L^{⊗N} ≅ 𝒪_X` with `N > 0` sends `s^{⊗N}` to a unit
  over `U`, then `s` vanishes nowhere on `U`.
* `isoTrivialOfPowGenerator`: hence `L ≅ trivial X` with `s ↦ 1`.

These are the route-independent descent steps for a weight-one formal Tate trivialisation: a
section of `ω` whose `N`-th power is a unit relative to a trivialisation of `ω^{⊗N}` trivialises `ω`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

universe u

variable {X : Scheme.{u}}

section Generator

variable (L : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]

/-- Multiplication by a fixed global section `s`, as an additive map `Γ(X, V) → Γ(L, V)`. -/
def smulSectionHom (s : Γ(L, ⊤)) (V : X.Opens) : Γ(X, V) →+ Γ(L, V) where
  toFun r := r • L.presheaf.map V.leTop.op s
  map_zero' := zero_smul _ _
  map_add' a b := add_smul a b _

/-- Multiplication by a fixed global section `s`, as a morphism `𝒪_X ⟶ L`. -/
def unitToOfSection (s : Γ(L, ⊤)) : (𝟙_ X.Modules : X.Modules) ⟶ L :=
  ⟨PresheafOfModules.homMk
    { app := fun V ↦ AddCommGrpCat.ofHom (smulSectionHom L s V.unop)
      naturality := fun {U V} i ↦ by
        cases U with | op U =>
        cases V with | op V =>
        ext r
        have h1 := L.map_smul i.unop (show Γ(X, U) from r) (L.presheaf.map U.leTop.op s)
        have h2 : L.presheaf.map i.unop.op (L.presheaf.map U.leTop.op s) =
            L.presheaf.map V.leTop.op s := by
          rw [← ConcreteCategory.comp_apply, ← L.presheaf.map_comp, ← op_comp,
            Subsingleton.elim (i.unop ≫ U.leTop) V.leTop]
        rw [h2] at h1
        exact h1.symm }
    (fun V r x ↦ by
      cases V with | op V =>
      change ((show Γ(X, V) from r) * (show Γ(X, V) from x)) • L.presheaf.map V.leTop.op s =
        (show Γ(X, V) from r) • ((show Γ(X, V) from x) • L.presheaf.map V.leTop.op s)
      exact mul_smul _ _ _)⟩

omit [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L] in
theorem unitToOfSection_app (s : Γ(L, ⊤)) (V : X.Opens) (r : Γ(X, V)) :
    Scheme.Modules.Hom.app (unitToOfSection L s) V (show Γ(𝟙_ X.Modules, V) from r) =
      r • L.presheaf.map V.leTop.op s :=
  rfl

theorem isIso_unitToOfSection {s : Γ(L, ⊤)} (hs : L.nonvanishingLocus s = ⊤) :
    IsIso (unitToOfSection L s) :=
  Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun V ↦
    (ConcreteCategory.isIso_iff_bijective _).2 <|
      (Scheme.Modules.le_nonvanishingLocus_iff s (𝟙 ⊤)).mp (le_of_eq hs.symm) V V.leTop

/-- **Explicit trivialisation by a nowhere-vanishing section:** `𝒪_X ≅ L`, `r ↦ r • s`. -/
def isoUnitOfGenerator (s : Γ(L, ⊤)) (hs : L.nonvanishingLocus s = ⊤) :
    (𝟙_ X.Modules : X.Modules) ≅ L :=
  haveI := isIso_unitToOfSection L hs
  asIso (unitToOfSection L s)

theorem isoUnitOfGenerator_hom_app (s : Γ(L, ⊤)) (hs : L.nonvanishingLocus s = ⊤)
    (V : X.Opens) (r : Γ(X, V)) :
    Scheme.Modules.Hom.app (isoUnitOfGenerator L s hs).hom V (show Γ(𝟙_ X.Modules, V) from r) =
      r • L.presheaf.map V.leTop.op s :=
  rfl

/-- The trivialisation `isoUnitOfGenerator` sends the unit global function `1` to `s`. -/
theorem isoUnitOfGenerator_hom_app_one (s : Γ(L, ⊤)) (hs : L.nonvanishingLocus s = ⊤) :
    Scheme.Modules.Hom.app (isoUnitOfGenerator L s hs).hom ⊤
      (show Γ(𝟙_ X.Modules, ⊤) from (1 : Γ(X, ⊤))) = s := by
  rw [isoUnitOfGenerator_hom_app, one_smul]
  change L.presheaf.map (𝟙 (op ⊤)) s = s
  rw [L.presheaf.map_id]
  rfl

end Generator

section PowDescent

variable {L : X.Modules} [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]

/-- **Descent of non-vanishing from tensor powers.** If `e : L^{⊗N} ≅ 𝒪_X` (`N > 0`) sends `s^{⊗N}`
to a unit over `U`, then `s` vanishes nowhere on `U`. -/
theorem nonvanishingLocus_eq_of_pow_isUnit {N : ℕ} (hN : 0 < N)
    (e : TauCeti.tensorPow L N ≅ (𝟙_ X.Modules : X.Modules)) {U : X.Opens}
    (s : Γ(L, U))
    (hu : IsUnit (show Γ(X, U) from
      Scheme.Modules.Hom.app e.hom U (Scheme.Modules.tensorPowSection s N))) :
    L.nonvanishingLocus s = U := by
  rw [← Scheme.Modules.nonvanishingLocus_tensorPowSection s hN,
    ← Scheme.Modules.nonvanishingLocus_hom_app e]
  refine (Scheme.Modules.nonvanishingLocus_unit (X := X) (U := U)
    (show Γ(X, U) from Scheme.Modules.Hom.app e.hom U
      (Scheme.Modules.tensorPowSection s N))).trans ?_
  exact X.basicOpen_of_isUnit hu

end PowDescent

namespace InvertibleSheaf

/-- **Explicit trivialisation of a line bundle by a nowhere-vanishing global section**, as an
isomorphism `L ≅ trivial X` in the category of line bundles. -/
def isoTrivialOfGenerator (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))
    (hs : L.obj.nonvanishingLocus s = ⊤) : L ≅ AlgebraicGeometry.InvertibleSheaf.trivial X :=
  ObjectProperty.isoMk _
    ((isoUnitOfGenerator L.obj s hs).symm ≪≫
      (AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit X).symm)

/-- **Weight-one descent.** If `e : L^{⊗N} ≅ 𝒪_X` (`N > 0`) sends `s^{⊗N}` to a unit, then `s`
trivialises `L`: `L ≅ trivial X` with `s ↦ 1`. -/
def isoTrivialOfPowGenerator (L : InvertibleSheaf X) {N : ℕ} (hN : 0 < N)
    (e : TauCeti.tensorPow L.obj N ≅ (𝟙_ X.Modules : X.Modules)) (s : Γ(L.obj, ⊤))
    (hu : IsUnit (show Γ(X, ⊤) from
      Scheme.Modules.Hom.app e.hom ⊤ (Scheme.Modules.tensorPowSection s N))) :
    L ≅ AlgebraicGeometry.InvertibleSheaf.trivial X :=
  isoTrivialOfGenerator L s (nonvanishingLocus_eq_of_pow_isUnit hN e s hu)

end InvertibleSheaf

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
