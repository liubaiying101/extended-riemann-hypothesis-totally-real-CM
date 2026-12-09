module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.SerreNormalityGlue
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.Interface
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
import TauCeti.RingTheory.Henselian.Basic

/-!
# RM Key Formula Instantiation: the base `U_K = augMinCompactOpenGenFiber X C_aug`

Base-scheme hypotheses of the abstract Moret-Bailly key formula (`link6_topDirectImage_picRat` and
its successors) for the generic fibre `U_K` of the open abelian locus of `rmMinCompactAug X C_aug`:

* `irreducibleSpace_pullback_fractionRing`: the generic fibre of an integral scheme over a domain
  `O` whose generic point maps to the generic point of `Spec O` is irreducible.
* `isNormalScheme_augMinCompactOpenGenFiber`, `isLocallyNoetherian_augMinCompactOpenGenFiber`,
  `isIntegral_augMinCompactOpenGenFiber`: `U_K` is normal, locally Noetherian and integral.
* `isUnit_natCast_augMinCompactOpenGenFiber`: every nonzero natural number (in particular `2`) is
  a unit of `Γ(U_K, ⊤)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.GAGA New
open scoped nonZeroDivisors

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section GenericFibre

variable {O : Type} [CommRing O] [IsDomain O]

/-- `Spec (Frac O) ⟶ Spec O` is a monomorphism. -/
instance mono_specMap_algebraMap_fractionRing :
    Mono (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) := by
  have hepi : Epi (CommRingCat.ofHom (algebraMap O (FractionRing O))) :=
    IsLocalization.epi O⁰ (FractionRing O)
  exact inferInstanceAs (Mono (Scheme.Spec.map (CommRingCat.ofHom
    (algebraMap O (FractionRing O))).op))

/-- `Spec (Frac O) ⟶ Spec O` is flat. -/
instance flat_specMap_algebraMap_fractionRing :
    Flat (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) :=
  Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

/-- The generic fibre `U ×_{Spec O} Spec (Frac O)` of an integral scheme `U` over a domain `O`,
whose generic point maps to the generic point of `Spec O`, is irreducible. -/
theorem irreducibleSpace_pullback_fractionRing {U : Scheme.{0}} [IsIntegral U]
    (f : U ⟶ Spec (.of O)) (hgen : f (genericPoint U) = genericPoint (Spec (.of O))) :
    IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap O (FractionRing O))))) := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))
  let pK : pullback f j ⟶ U := pullback.fst f j
  have hinj : Function.Injective pK := pK.injective
  have hgenmap : GeneralizingMap pK := Flat.generalizingMap pK
  have hpt : ∃ ξ : ↥(pullback f j), pK ξ = genericPoint U := by
    have hj : ∃ y : ↥(Spec (.of (FractionRing O))), j y = genericPoint (Spec (.of O)) := by
      have : IsDominant j := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr (by
        simp [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective O
          (FractionRing O))])⟩
      exact ⟨genericPoint _, j.genericPoint_eq_of_isDominant⟩
    obtain ⟨y, hy⟩ := hj
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (genericPoint U) y
      (hgen.trans hy.symm)
    exact ⟨z, hz⟩
  obtain ⟨ξ, hξ⟩ := hpt
  have hmem : ∀ V : Set ↥(pullback f j), IsOpen V → V.Nonempty → ξ ∈ V := by
    rintro V hV ⟨v, hv⟩
    have hspec : genericPoint U ⤳ pK v := genericPoint_specializes _
    obtain ⟨ξ', hξ', hξ'_eq⟩ := hgenmap hspec
    have : ξ' = ξ := hinj (hξ'_eq.trans hξ.symm)
    exact this ▸ hξ'.mem_open hV hv
  refine @IrreducibleSpace.mk _ _ ⟨?_⟩ ⟨ξ⟩
  rintro V₁ V₂ hV₁ hV₂ ⟨a, -, ha⟩ ⟨b, -, hb⟩
  exact ⟨ξ, Set.mem_univ _, hmem V₁ hV₁ ⟨a, ha⟩, hmem V₂ hV₂ ⟨b, hb⟩⟩

end GenericFibre

section RM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] [TauCeti.Ring.IsUniversallyJapanese O]
  {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  {C0 : RMAugNullClosure P he hn hr hr1 ιO}

omit [TauCeti.Ring.IsUniversallyJapanese O] in
/-- The structure morphism `rmMinCompactAug X C_aug ⟶ Spec O` is dominant when `ιO` is
injective. -/
theorem isDominant_augMinCompactBase (hιO : Function.Injective ιO)
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    IsDominant (augMinCompactBase X C_aug) := by
  have : IsDominant (rmMinCompactAugToNull X C_aug) := (rmAugMinCompactData X C_aug).isDominant_toLo
  have h_inj : IsDominant (Spec.map (CommRingCat.ofHom ιO)) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
      (by simp [(RingHom.injective_iff_ker_eq_bot _).mp hιO])⟩
  let g0 := rmAugEtaU X C_aug X.τ₀ ≫ (rmAugOpenAbelianLocus X C_aug).ι ≫ (rmAugProjNull C_aug).left
  have h_comp : g0 ≫ C0.scheme.hom = Spec.map (CommRingCat.ofHom ιO) := by
    dsimp only [g0]
    rw [Category.assoc, Category.assoc, Over.w (rmAugProjNull C_aug),
      ← Category.assoc, rmAugEtaU_comp_ι, (C_aug.point X.τ₀).w]
    rfl
  have : IsDominant (g0 ≫ C0.scheme.hom) := by rw [h_comp]; exact h_inj
  have : IsDominant C0.scheme.hom := IsDominant.of_comp g0 C0.scheme.hom
  exact ⟨(IsDominant.denseRange (f := C0.scheme.hom)).comp
    (IsDominant.denseRange (f := rmMinCompactAugToNull X C_aug)) C0.scheme.hom.continuous⟩

omit [IsDomain O] [TauCeti.Ring.IsUniversallyJapanese O] in
/-- `U_K = augMinCompactOpenGenFiber X C_aug` is a normal scheme. -/
theorem isNormalScheme_augMinCompactOpenGenFiber
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    IsNormalScheme (augMinCompactOpenGenFiber X C_aug) := by
  have : IsNormalScheme (rmMinCompactAug X C_aug) := isNormalScheme_rmMinCompactAug X C_aug
  have : IsNormalScheme (augMinCompactOpen X C_aug).toScheme :=
    IsNormalScheme.of_isOpenImmersion (augMinCompactOpen X C_aug).ι
  exact BaseChange.isNormalScheme_pullback_localization O⁰
    ((augMinCompactOpen X C_aug).ι ≫ augMinCompactBase X C_aug)

omit [IsDomain O] in
/-- `U_K = augMinCompactOpenGenFiber X C_aug` is locally Noetherian. -/
theorem isLocallyNoetherian_augMinCompactOpenGenFiber
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug) :
    IsLocallyNoetherian (augMinCompactOpenGenFiber X C_aug) := by
  have : IsProper (augMinCompactBase X C_aug) :=
    (isFinite_and_isProper_rmMinCompactAug X C_aug hA3).2
  exact LocallyOfFiniteType.isLocallyNoetherian
    (pullback.snd ((augMinCompactOpen X C_aug).ι ≫ augMinCompactBase X C_aug)
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))))

omit [IsDomain O] [TauCeti.Ring.IsUniversallyJapanese O] in
/-- The open abelian locus `augMinCompactOpen X C_aug` is nonempty. -/
theorem nonempty_augMinCompactOpen (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) : Nonempty (augMinCompactOpen X C_aug).toScheme := by
  have hdom : IsDominant (rmMinCompactAugToNull X C_aug) :=
    (rmAugMinCompactData X C_aug).isDominant_toLo
  let z : (rmAugOpenAbelianLocus X C_aug).toScheme :=
    rmAugEtaU X C_aug X.τ₀ (IsLocalRing.closedPoint ℂ)
  have hz : (rmAugProjNull C_aug).left z.1 ∈ rmAugCuspLocusCompl C0 :=
    rmAugOpenAbelianLocus_le_preimage_cuspLocusCompl X C_aug z.2
  obtain ⟨y, hy⟩ := hdom.denseRange.exists_mem_open (rmAugCuspLocusCompl C0).isOpen ⟨_, hz⟩
  exact ⟨⟨y, hy⟩⟩

omit [TauCeti.Ring.IsUniversallyJapanese O] in
/-- `U_K = augMinCompactOpenGenFiber X C_aug` is integral when `ιO` is injective. -/
theorem isIntegral_augMinCompactOpenGenFiber (hιO : Function.Injective ιO)
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    IsIntegral (augMinCompactOpenGenFiber X C_aug) := by
  have : IsIntegral (rmMinCompactAug X C_aug) := isIntegral_rmMinCompactAug X C_aug
  have := nonempty_augMinCompactOpen X C_aug
  have : IsIntegral (augMinCompactOpen X C_aug).toScheme := inferInstance
  have := isDominant_augMinCompactBase hιO X C_aug
  have : IsDominant ((augMinCompactOpen X C_aug).ι ≫ augMinCompactBase X C_aug) := inferInstance
  have := irreducibleSpace_pullback_fractionRing
    ((augMinCompactOpen X C_aug).ι ≫ augMinCompactBase X C_aug)
    (Scheme.Hom.genericPoint_eq_of_isDominant _)
  have := isNormalScheme_augMinCompactOpenGenFiber X C_aug
  exact isIntegral_of_irreducibleSpace_of_isReduced _

omit [TauCeti.Ring.IsUniversallyJapanese O] in
/-- Every nonzero natural number is a unit of `Γ(U_K, ⊤)` (`U_K` lives over `Frac O`, of
characteristic zero). -/
theorem isUnit_natCast_augMinCompactOpenGenFiber
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    {m : ℕ} (hm : m ≠ 0) : IsUnit (m : Γ(augMinCompactOpenGenFiber X C_aug, ⊤)) := by
  have : CharZero O :=
    ⟨fun k l h ↦ Nat.cast_injective (R := ℂ) (by simpa [map_natCast] using congrArg ιO h)⟩
  let φ : FractionRing O →+* Γ(augMinCompactOpenGenFiber X C_aug, ⊤) :=
    (pullback.snd ((augMinCompactOpen X C_aug).ι ≫ augMinCompactBase X C_aug)
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))).appTop.hom.comp
      (Scheme.ΓSpecIso (.of (FractionRing O))).inv.hom
  have h : IsUnit (m : FractionRing O) := (Nat.cast_ne_zero.mpr hm).isUnit
  simpa using h.map φ

omit [TauCeti.Ring.IsUniversallyJapanese O] in
/-- `2` is a unit of `Γ(U_K, ⊤)`. -/
theorem isUnit_two_augMinCompactOpenGenFiber
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    IsUnit (2 : Γ(augMinCompactOpenGenFiber X C_aug, ⊤)) := by
  simpa using isUnit_natCast_augMinCompactOpenGenFiber X C_aug two_ne_zero

end RM

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
