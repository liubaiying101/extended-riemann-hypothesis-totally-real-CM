module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugMinCompact
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.CharZeroDescent
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.Interface
public import Lib.HilbertModularForms.Geometry.Engine.HartogsExtension
public import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactBaseChange
public import TauCeti.RingTheory.CohenMacaulay.Ring
import Mathlib.Tactic.HaveI

/-!
# Complex Base Change of `rmMinCompactAug`, Codimension-2 Hartogs, and `ℂ → K` Key Descent

Constructs the complex base change `augMinCompactComplex X C_aug := rmMinCompactAug X C_aug ×_{Spec O} Spec ℂ`
and its open abelian locus `augMinCompactOpenComplex X C_aug` over any Noetherian universally
Japanese domain `O ↪ ℂ` (without `[IsDiscreteValuationRing O]` or `[IsNormalScheme X.U_ab]`):
- `isNormalScheme_and_locallyNoetherian_augMinCompactComplex`: normality & local Noetherianness;
- `flat_augMinCompactComplexProj` & `isProper_augMinCompactComplexOver`: flatness & properness;
- `two_le_coheight_augMinCompactComplex` & `hartogs_bijective_augMinCompactComplex`: boundary
  codimension `≥ 2` and Hartogs extension bijectivity on `Y_ℂ` for `2 ≤ [F : ℚ]`;
- `charZeroKeyFormulaPkg_of_complexHodgeKey`: descends any complex Hodge-theta comparison
  `(ω_U^{⊗ expM})|_ℂ ≅ (L₀^{⊗ (2 * expM)})|_ℂ` on `U_K ×_K ℂ` down to `U_K`, producing
  `CharZeroKeyFormulaPkg X C_aug hA3` (both `ω_U^{⊗ M}|_K ≅ L₀^{⊗ 2M}|_K` and the weight-`2·2^g`
  form `ω_U^{⊗ (2·2^g·M)}|_K ≅ L_Y^{⊗ M}|_K`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Opposite Order Over
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine.GAGA

section AugComplexBaseChange

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] [TauCeti.Ring.IsUniversallyJapanese O]
  {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  {C0 : RMAugNullClosure P he hn hr hr1 ιO}

/-- Complex base change `Y_ℂ = rmMinCompactAug X C_aug ×_{Spec O} Spec ℂ`. -/
abbrev augMinCompactComplex (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) : Scheme.{0} :=
  Limits.pullback (augMinCompactBase X C_aug) (Spec.map (CommRingCat.ofHom ιO))

/-- Projection `Y_ℂ ⟶ rmMinCompactAug X C_aug`. -/
abbrev augMinCompactComplexProj (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) :
    augMinCompactComplex X C_aug ⟶ rmMinCompactAug X C_aug :=
  Limits.pullback.fst (augMinCompactBase X C_aug) (Spec.map (CommRingCat.ofHom ιO))

/-- Structure morphism `Y_ℂ ⟶ Spec ℂ`. -/
abbrev augMinCompactComplexOver (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) :
    augMinCompactComplex X C_aug ⟶ Spec (.of ℂ) :=
  Limits.pullback.snd (augMinCompactBase X C_aug) (Spec.map (CommRingCat.ofHom ιO))

/-- Open abelian locus `U_ℂ = p_ℂ⁻¹(augMinCompactOpen X C_aug)` inside `Y_ℂ`. -/
abbrev augMinCompactOpenComplex (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) : (augMinCompactComplex X C_aug).Opens :=
  augMinCompactComplexProj X C_aug ⁻¹ᵁ augMinCompactOpen X C_aug

/-- Pullback of the ample weight-`2·2^g` theta line bundle `L_Y` to `Y_ℂ`. -/
abbrev augMinCompactThetaLineComplex (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) : InvertibleSheaf (augMinCompactComplex X C_aug) :=
  (InvertibleSheaf.pullback (augMinCompactComplexProj X C_aug)).obj
    (augMinCompactThetaLine X C_aug)

/-- `Y_ℂ = rmMinCompactAug X C_aug ×_{Spec O} Spec ℂ` is normal and locally Noetherian over ANY
Noetherian universally Japanese domain `O ↪ ℂ` (no DVR or `IsNormalScheme X.U_ab` needed). -/
theorem isNormalScheme_and_locallyNoetherian_augMinCompactComplex
    (hιO : Function.Injective ιO) (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug) :
    IsNormalScheme (augMinCompactComplex X C_aug) ∧
      IsLocallyNoetherian (augMinCompactComplex X C_aug) := by
  have _ : IsNormalScheme (rmMinCompactAug X C_aug) := isNormalScheme_rmMinCompactAug X C_aug
  have _ : IsProper (augMinCompactBase X C_aug) :=
    (isFinite_and_isProper_rmMinCompactAug X C_aug hA3).2
  exact isNormalScheme_and_locallyNoetherian_complexBaseChange (augMinCompactBase X C_aug) ιO hιO

omit [TauCeti.Ring.IsUniversallyJapanese O] in
/-- Flatness of the projection `Y_ℂ ⟶ rmMinCompactAug X C_aug`. -/
theorem flat_augMinCompactComplexProj (hιO : Function.Injective ιO)
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    Flat (augMinCompactComplexProj X C_aug) :=
  flat_pullback_fst_complex (augMinCompactBase X C_aug) ιO hιO

omit [IsDomain O] in
/-- Properness of `Y_ℂ ⟶ Spec ℂ`. -/
theorem isProper_augMinCompactComplexOver (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug) :
    IsProper (augMinCompactComplexOver X C_aug) := by
  have _ : IsProper (augMinCompactBase X C_aug) :=
    (isFinite_and_isProper_rmMinCompactAug X C_aug hA3).2
  exact inferInstance

end AugComplexBaseChange

section AugComplexHartogsAndDescent

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsDedekindDomain O] [TauCeti.Ring.IsUniversallyJapanese O]
  {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  {C0 : RMAugNullClosure P he hn hr hr1 ιO}

/-- **Boundary codimension `≥ 2` on `Y_ℂ` (`[F : ℚ] ≥ 2`):** every point of
`Y_ℂ \ augMinCompactOpenComplex X C_aug` has `2 ≤ Order.coheight x`. -/
theorem two_le_coheight_augMinCompactComplex (hιO : Function.Injective ιO)
    (hg : 2 ≤ Module.finrank ℚ F) (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug) :
    ∀ x ∉ augMinCompactOpenComplex X C_aug, 2 ≤ Order.coheight x :=
  two_le_coheight_complexBaseChange (augMinCompactBase X C_aug) ιO hιO
    (augMinCompactOpen X C_aug) fun _ hy ↦
      two_le_coheight_rmMinCompactAug_boundary hιO hg X C_aug hA3 (not_not.mp hy)

/-- **Complex Hartogs extension on `Y_ℂ` (`[F : ℚ] ≥ 2`):** for ANY invertible sheaf `ℒ` on
`augMinCompactComplex X C_aug`, restriction `Γ(ℒ, ⊤) → Γ(ℒ, augMinCompactOpenComplex)` is
bijective. -/
theorem hartogs_bijective_augMinCompactComplex (hιO : Function.Injective ιO)
    (hg : 2 ≤ Module.finrank ℚ F) (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug)
    (ℒ : InvertibleSheaf (augMinCompactComplex X C_aug)) :
    Function.Bijective (ℒ.obj.presheaf.map
      (TopologicalSpace.Opens.leTop (augMinCompactOpenComplex X C_aug)).op) := by
  have ⟨_, _⟩ := isNormalScheme_and_locallyNoetherian_augMinCompactComplex hιO X C_aug hA3
  exact hartogs_sections_bijective_of_isInvertible ℒ (augMinCompactOpenComplex X C_aug)
    (two_le_coheight_augMinCompactComplex hιO hg X C_aug hA3)

/-- Complex base change `U_K ×_K ℂ` of the generic-fiber open abelian locus `U_K`. -/
abbrev augMinCompactOpenGenFiberComplex (hιO : Function.Injective ιO)
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) : Scheme.{0} :=
  Limits.pullback
    (Limits.pullback.snd ((augMinCompactOpen X C_aug).ι ≫ augMinCompactBase X C_aug)
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))))
    (Spec.map (CommRingCat.ofHom (IsFractionRing.lift hιO)))

/-- **Char-0 `ℂ → K` Key Formula descent:** given a complex Hodge-theta comparison
`(ω_U^{⊗ expM})|_ℂ ≅ (L₀^{⊗ (2 * expM)})|_ℂ` on `U_K ×_K ℂ` with `H⁰(U_K ×_K ℂ, 𝒪) = ℂ`, descends
it unconditionally to `U_K` and builds the full `CharZeroKeyFormulaPkg X C_aug hA3` (giving BOTH
`ω_U^{⊗ expM}|_K ≅ L₀^{⊗ 2*expM}|_K` for `S3` AND `ω_U^{⊗ (2·2^g·expM)}|_K ≅ L_Y^{⊗ expM}|_K`
for `S7`). -/
def charZeroKeyFormulaPkg_of_complexHodgeKey (hιO : Function.Injective ιO)
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug)
    (expM : ℕ) (hexpM : 0 < expM)
    (hH0 :
      let Uℂ := augMinCompactOpenGenFiberComplex hιO X C_aug
      letI : Uℂ.Over (Spec (.of ℂ)) := ⟨Limits.pullback.snd _ _⟩
      letI : Algebra ℂ Γ(Uℂ, ⊤) :=
        ((Uℂ.baseRingToStructurePresheaf ℂ).app (op ⊤)).hom.toAlgebra
      Function.Surjective (algebraMap ℂ Γ(Uℂ, ⊤)))
    (hkeyℂ :
      let pK : augMinCompactOpenGenFiber X C_aug ⟶ (augMinCompactOpen X C_aug).toScheme :=
        Limits.pullback.fst _ _
      let gℂ : augMinCompactOpenGenFiberComplex hιO X C_aug ⟶ augMinCompactOpenGenFiber X C_aug :=
        Limits.pullback.fst _ _
      Nonempty (((InvertibleSheaf.pullback gℂ).obj ((InvertibleSheaf.pullback pK).obj
          (TauCeti.tensorPow (augMinCompactHodgeOpen X C_aug hA3) expM))).obj ≅
        ((InvertibleSheaf.pullback gℂ).obj ((InvertibleSheaf.pullback pK).obj
          (TauCeti.tensorPow (augMinCompactHalfThetaOpen X C_aug hA3) (2 * expM)))).obj)) :
    CharZeroKeyFormulaPkg X C_aug hA3 := by
  let K := FractionRing O
  letI : Algebra K ℂ := (IsFractionRing.lift hιO).toAlgebra
  have hproper : IsProper (augMinCompactBase X C_aug) :=
    (isFinite_and_isProper_rmMinCompactAug X C_aug hA3).2
  have _ : IsLocallyNoetherian (rmMinCompactAug X C_aug) :=
    LocallyOfFiniteType.isLocallyNoetherian (augMinCompactBase X C_aug)
  have _ : CompactSpace (rmMinCompactAug X C_aug) :=
    QuasiCompact.compactSpace_of_compactSpace (augMinCompactBase X C_aug)
  have _ : IsNoetherian (rmMinCompactAug X C_aug) :=
    { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }
  have _ : TopologicalSpace.NoetherianSpace (rmMinCompactAug X C_aug) := inferInstance
  have _ : CompactSpace (augMinCompactOpen X C_aug).toScheme :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have _ : QuasiSeparatedSpace (augMinCompactOpen X C_aug).toScheme :=
    inferInstance
  have _ : QuasiCompact (Limits.pullback.fst ((augMinCompactOpen X C_aug).ι ≫ augMinCompactBase X C_aug)
      (Spec.map (CommRingCat.ofHom (algebraMap O K)))) := inferInstance
  have _ : CompactSpace (augMinCompactOpenGenFiber X C_aug) :=
    QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.fst _ _)
  have _ : QuasiSeparated (Limits.pullback.fst ((augMinCompactOpen X C_aug).ι ≫ augMinCompactBase X C_aug)
      (Spec.map (CommRingCat.ofHom (algebraMap O K)))) := inferInstance
  have _ : QuasiSeparatedSpace (augMinCompactOpenGenFiber X C_aug) :=
    quasiSeparatedSpace_of_quasiSeparated (Limits.pullback.fst _ _)
  letI : (augMinCompactOpenGenFiber X C_aug).Over (Spec (.of K)) := ⟨Limits.pullback.snd _ _⟩
  letI : (augMinCompactOpenGenFiberComplex hιO X C_aug).Over (Spec (.of ℂ)) :=
    ⟨Limits.pullback.snd _ _⟩
  have hH : IsPullback (Limits.pullback.fst _ _)
      ((augMinCompactOpenGenFiberComplex hιO X C_aug) ↘ Spec (.of ℂ))
      ((augMinCompactOpenGenFiber X C_aug) ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K ℂ))) :=
    IsPullback.of_hasPullback _ _
  exact charZeroKeyFormulaPkg_of_hodgeKey X C_aug hA3 expM hexpM
    (nonempty_iso_of_fieldBaseChange hH hH0 _ _ hkeyℂ)

end AugComplexHartogsAndDescent

end Lib.HilbertModularForms.Geometry.Engine.GAGA
