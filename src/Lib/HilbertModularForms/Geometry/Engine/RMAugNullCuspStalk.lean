module

public import Lib.HilbertModularForms.Geometry.Engine.RMAugNullCuspBase

/-!
# Concrete Cusp Point and Injective Local Stalk Hom on `C0`

Defines on `C0 : RMAugNullClosure P he hn hr hr1 ιO`:
- `rmAugNullCuspPrime` & `rmAugNullCuspPoint : C0.scheme.left` (inside `V₀`)
- `rmAugNullCuspStalkEquiv`: `𝒪_{C0, pt₀} ≃+* Localization.AtPrime c₀`
- `rmAugNullCuspStalkHom : 𝒪_{C0, pt₀} →+* RMAugDualLatRing P he hn hr O`, with
  `IsLocalHom`, `Function.Injective`, and `rmAugNullCuspStalkHom_germ_base` (preserving `ϖ`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section C0CuspStalk

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Concrete cusp prime ideal `c₀` on `V₀ = (rmAugC0Bundle C0).opens (Sum.inl 0)`. -/
def rmAugNullCuspPrime {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] [IsLocalRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r) (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    PrimeSpectrum Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)) :=
  let : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  let c₀ : Ideal Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)) :=
    Ideal.comap (FormalQSeries.constCoeffHom.comp ((FormalRingQ0 _ _ _ O).subtype.comp
      (rmAugNullChartToFormalRingQ0 hιO ζ hζ C0))) (maximalIdeal O)
  have : c₀.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ (rmAugNullChartToFormalRingQ0_const_surj hιO ζ hζ C0)
  ⟨c₀, inferInstance⟩

/-- Concrete infinity cusp point `pt₀ : C0.scheme.left` in `V₀`. -/
def rmAugNullCuspPoint {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] [IsLocalRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r) (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    C0.scheme.left :=
  let : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  (Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))).fromSpec
    (rmAugNullCuspPrime hιO ζ hζ C0)

theorem rmAugNullCuspPoint_mem {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] [IsLocalRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r) (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    rmAugNullCuspPoint hιO ζ hζ C0 ∈ (rmAugC0Bundle C0).opens (Sum.inl 0) := by
  let : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  let hU := Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
  change hU.fromSpec (rmAugNullCuspPrime hιO ζ hζ C0) ∈
    ((rmAugC0Bundle C0).opens (Sum.inl 0) : Set C0.scheme.left)
  rw [← hU.range_fromSpec]
  exact ⟨rmAugNullCuspPrime hιO ζ hζ C0, rfl⟩

/-- Canonical isomorphism `𝒪_{C0, pt₀} ≃+* Localization.AtPrime c₀`. -/
def rmAugNullCuspStalkEquiv {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] [IsLocalRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r) (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    C0.scheme.left.presheaf.stalk (rmAugNullCuspPoint hιO ζ hζ C0) ≃+*
      Localization.AtPrime (rmAugNullCuspPrime hιO ζ hζ C0).asIdeal := by
  let : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  let hU := Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
  let c₀ := rmAugNullCuspPrime hιO ζ hζ C0
  let : Algebra Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0))
      (C0.scheme.left.presheaf.stalk (hU.fromSpec c₀)) :=
    TopCat.Presheaf.algebra_section_stalk C0.scheme.left.presheaf
      ⟨hU.fromSpec c₀, rmAugNullCuspPoint_mem hιO ζ hζ C0⟩
  have : IsLocalization c₀.asIdeal.primeCompl
      (C0.scheme.left.presheaf.stalk (hU.fromSpec c₀)) :=
    hU.isLocalization_stalk' c₀ (rmAugNullCuspPoint_mem hιO ζ hζ C0)
  exact (IsLocalization.algEquiv c₀.asIdeal.primeCompl
    (C0.scheme.left.presheaf.stalk (hU.fromSpec c₀))
    (Localization.AtPrime c₀.asIdeal)).toRingEquiv

theorem rmAugNullCuspStalkEquiv_germ {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] [IsLocalRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r) (C0 : RMAugNullClosure P he hn hr hr1 ιO)
    (s : Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0))) :
    rmAugNullCuspStalkEquiv hιO ζ hζ C0
        (C0.scheme.left.presheaf.germ ((rmAugC0Bundle C0).opens (Sum.inl 0))
          (rmAugNullCuspPoint hιO ζ hζ C0) (rmAugNullCuspPoint_mem hιO ζ hζ C0) s) =
      algebraMap _ (Localization.AtPrime (rmAugNullCuspPrime hιO ζ hζ C0).asIdeal) s := by
  let : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  let hU := Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
  let c₀ := rmAugNullCuspPrime hιO ζ hζ C0
  let : Algebra Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0))
      (C0.scheme.left.presheaf.stalk (hU.fromSpec c₀)) :=
    TopCat.Presheaf.algebra_section_stalk C0.scheme.left.presheaf
      ⟨hU.fromSpec c₀, rmAugNullCuspPoint_mem hιO ζ hζ C0⟩
  have : IsLocalization c₀.asIdeal.primeCompl
      (C0.scheme.left.presheaf.stalk (hU.fromSpec c₀)) :=
    hU.isLocalization_stalk' c₀ (rmAugNullCuspPoint_mem hιO ζ hζ C0)
  exact AlgEquiv.commutes (IsLocalization.algEquiv c₀.asIdeal.primeCompl
    (C0.scheme.left.presheaf.stalk (hU.fromSpec c₀)) (Localization.AtPrime c₀.asIdeal)) s

/-- Injective local cusp-chart homomorphism `𝒪_{C0, pt₀} →+* RMAugDualLatRing P he hn hr O`. -/
def rmAugNullCuspStalkHom {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] [IsLocalRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r) (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    C0.scheme.left.presheaf.stalk (rmAugNullCuspPoint hιO ζ hζ C0) →+*
      RMAugDualLatRing P he hn hr O :=
  (rmAugNullStalkToFormalRingQ0Lat hιO ζ hζ C0).comp
    (rmAugNullCuspStalkEquiv hιO ζ hζ C0).toRingHom

instance isLocalHom_rmAugNullCuspStalkHom {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] [IsLocalRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r) (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    let := isLocalRing_formalRingQ0Lat (F := F) (L := rmThetaDualLat P e n r)
      (M_hi := rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
        (odd_polDegree_of_isOddPolChoice he).pos.ne')
      (hL_hi := rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
        (odd_polDegree_of_isOddPolChoice he).pos.ne')
      (U := rmAugCuspUnitSubgroup P e n r) (hU := rmAugCuspUnitSubgroup_le_totPos P e n r)
      (hUL := rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) (R := O)
    IsLocalHom (rmAugNullCuspStalkHom hιO ζ hζ C0) := by
  intro _; dsimp [rmAugNullCuspStalkHom]
  have hloc := isLocalHom_rmAugNullStalkToFormalRingQ0Lat hιO ζ hζ C0
  exact ⟨fun x hx ↦ by
    have hu := (hloc.map_nonunit
      ((rmAugNullCuspStalkEquiv hιO ζ hζ C0) x) hx).map
      (rmAugNullCuspStalkEquiv hιO ζ hζ C0).symm.toRingHom
    change IsUnit ((rmAugNullCuspStalkEquiv hιO ζ hζ C0).symm
      ((rmAugNullCuspStalkEquiv hιO ζ hζ C0) x)) at hu
    rwa [RingEquiv.symm_apply_apply] at hu⟩

theorem rmAugNullCuspStalkHom_injective {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] {ιO : O →+* ℂ}
    (hιO : Function.Injective ιO) (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r)
    (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    Function.Injective (rmAugNullCuspStalkHom hιO ζ hζ C0) :=
  (rmAugNullStalkToFormalRingQ0Lat_injective hιO ζ hζ C0).comp
    (rmAugNullCuspStalkEquiv hιO ζ hζ C0).injective

theorem rmAugNullCuspStalkHom_germ_base {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] [IsLocalRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r) (C0 : RMAugNullClosure P he hn hr hr1 ιO)
    (o : O) :
    rmAugNullCuspStalkHom hιO ζ hζ C0 (C0.scheme.left.presheaf.germ ⊤
        (rmAugNullCuspPoint hιO ζ hζ C0) trivial
        (C0.scheme.hom.appTop ((Scheme.ΓSpecIso (.of O)).inv o))) =
      FormalRingQ0Lat.constHom O o := by
  let : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  let c₀ : Ideal Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)) :=
    Ideal.comap (FormalQSeries.constCoeffHom.comp ((FormalRingQ0 _ _ _ O).subtype.comp
      (rmAugNullChartToFormalRingQ0 hιO ζ hζ C0))) (maximalIdeal O)
  have : c₀.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ (rmAugNullChartToFormalRingQ0_const_surj hιO ζ hζ C0)
  let V₀ := (rmAugC0Bundle C0).opens (Sum.inl 0)
  let pt₀ := rmAugNullCuspPoint hιO ζ hζ C0
  have hpt : pt₀ ∈ V₀ := rmAugNullCuspPoint_mem hιO ζ hζ C0
  let : Algebra Γ(C0.scheme.left, V₀) (C0.scheme.left.presheaf.stalk pt₀) :=
    TopCat.Presheaf.algebra_section_stalk C0.scheme.left.presheaf ⟨pt₀, hpt⟩
  rw [← C0.scheme.left.presheaf.germ_res (homOfLE le_top) pt₀ hpt]
  change rmAugNullStalkToFormalRingQ0Lat hιO ζ hζ C0
    (rmAugNullCuspStalkEquiv hιO ζ hζ C0 (C0.scheme.left.presheaf.germ V₀ pt₀ hpt
      (C0.scheme.hom.appLE ⊤ V₀ le_top ((Scheme.ΓSpecIso (.of O)).inv o)))) = _
  rw [rmAugNullCuspStalkEquiv_germ hιO ζ hζ C0]
  have ha_eq : rmAugNullStalkToFormalRingQ0Lat hιO ζ hζ C0 (algebraMap _ (Localization.AtPrime c₀)
      (C0.scheme.hom.appLE ⊤ V₀ le_top ((Scheme.ΓSpecIso (.of O)).inv o))) =
      rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0
        (C0.scheme.hom.appLE ⊤ V₀ le_top ((Scheme.ΓSpecIso (.of O)).inv o)) :=
    Subtype.ext <| Subtype.ext <| by
      change (rmAugToCongDualQ0 P he hn hr O (rmAugNullStalkToFormalRingQ0 hιO ζ hζ C0
        (algebraMap _ _ _))).1 = _
      rw [show rmAugNullStalkToFormalRingQ0 hιO ζ hζ C0 (algebraMap _ _ _) =
          rmAugNullChartToFormalRingQ0 hιO ζ hζ C0 _ from Subtype.ext (by
        change localizedQSeriesHom_of_isLocalRing _ c₀ _ (algebraMap _ _ _) = _
        exact localizedQSeriesHom_algebraMap _ c₀ _ _)]; rfl
  change rmAugNullStalkToFormalRingQ0Lat hιO ζ hζ C0 (algebraMap _ (Localization.AtPrime c₀)
      (C0.scheme.hom.appLE ⊤ V₀ le_top ((Scheme.ΓSpecIso (.of O)).inv o))) = _
  rw [ha_eq]
  exact rmAugNullChartToFormalRingQ0Lat_base hιO ζ hζ C0 o

end C0CuspStalk

end Lib.HilbertModularForms.Geometry.Engine
