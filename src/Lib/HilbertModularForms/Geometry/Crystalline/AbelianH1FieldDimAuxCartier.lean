module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import Lib.HilbertModularForms.Geometry.Crystalline.AuslanderBuchsbaumUFD
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.CanonicalSection
import TauCeti.AlgebraicGeometry.CartierDivisor.IdealSheaf
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.AffineComplement
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# Invertible Sheaves Cutting Out Nonempty Affine Opens on Abelian Varieties

For any abelian variety `B` over a field `L` and any nonempty affine open `U₀ ⊆ B`, constructs an
invertible sheaf `M` on `B` and a global section `s : Γ(M, ⊤)` whose nonvanishing locus is `U₀`.

Since `B` is smooth over `Spec L`, it is regular, so every stalk of `B` is a regular local ring,
hence a UFD by Auslander–Buchsbaum (`uniqueFactorizationMonoid_of_isRegularLocalRing`). As `B` is
separated and integral, `Scheme.isEffectiveCartier_vanishingIdeal_compl_of_isAffineOpen` shows that
the vanishing ideal `I` of `U₀ᶜ` is effective Cartier. Passing to the associated effective Cartier
divisor `D = I.toCartierDivisor` gives `M = 𝒪_B(D)` and its canonical global section `s_D`, whose
nonvanishing locus equals `U₀`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- On an abelian variety `B` over a field `L`, any nonempty affine open `U₀` is the nonvanishing
locus of a global section of an invertible sheaf. -/
theorem exists_invertibleSheaf_nonvanishingLocus_eq_of_isAffineOpen
    (L : Type u) [Field L] (B : AbelianVariety L)
    (U₀ : B.toScheme.Opens) (hU₀ : IsAffineOpen U₀) (hne : Nonempty U₀) :
    ∃ (M : InvertibleSheaf B.toScheme) (s : Γ(M.obj, ⊤)),
      M.obj.nonvanishingLocus s = U₀ := by
  have : IsRegularRing (CommRingCat.of L) := inferInstance
  have : IsRegular (Spec (.of L)) := inferInstance
  have : IsRegular B.toScheme := IsRegular.of_smooth B.toOver.hom
  have hUFD : ∀ x : B.toScheme, UniqueFactorizationMonoid (B.toScheme.presheaf.stalk x) :=
    fun x ↦ uniqueFactorizationMonoid_of_isRegularLocalRing (B.toScheme.presheaf.stalk x)
  have : B.toScheme.IsSeparated := Scheme.IsSeparated.of_isSeparated B.toOver.hom
  have : IsAffineHom (pullback.diagonal (terminal.from B.toScheme)) := inferInstance
  have hdense : Dense (U₀ : Set B.toScheme) :=
    dense_iff_inter_open.mpr fun W hW hWne ↦
      nonempty_preirreducible_inter hW U₀.isOpen hWne (Set.nonempty_coe_sort.mp hne)
  let Z : Closeds B.toScheme := ⟨(U₀ : Set B.toScheme)ᶜ, U₀.isOpen.isClosed_compl⟩
  let I : B.toScheme.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z
  have hI : I.IsEffectiveCartier :=
    B.toScheme.isEffectiveCartier_vanishingIdeal_compl_of_isAffineOpen hU₀ hdense fun x _ ↦ hUFD x
  let D := hI.toCartierDivisor
  have hD : D.IsEffective := hI.isEffective_toCartierDivisor
  have hloc : D.sheaf.nonvanishingLocus hD.canonicalSection = U₀ := by
    refine le_antisymm ?_ ?_
    · intro x hx
      by_contra hxU₀
      obtain ⟨V, hxV, b, hb, hVb⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hI x
      have : Nonempty V.val := ⟨⟨x, hxV⟩⟩
      have hb0 : b ≠ 0 := hb.isLeftRegular.ne_zero
      let f := Units.mk0 (B.toScheme.germToFunctionField V.val b)
        ((map_ne_zero_iff _ (B.toScheme.germToFunctionField_injective V.val)).mpr hb0)
      have hf : D.IsLocalEquationAt x f :=
        Scheme.CartierDivisor.isLocalEquationAt_iff.mpr
          ⟨V.val, hxV, (hI.toCartierDivisor_restrict V hb0 hVb).symm⟩
      obtain ⟨c, hc⟩ := hD.inv_mem_range_of_mem_nonvanishingLocus hx hf
      have hunit : IsUnit (B.toScheme.presheaf.germ V.val x hxV b) := by
        refine IsUnit.of_mul_eq_one c
          (IsFractionRing.injective (B.toScheme.presheaf.stalk x) B.toScheme.functionField ?_)
        rw [map_mul, map_one, B.toScheme.algebraMap_germ_eq_germToFunctionField hxV b, hc]
        exact Units.mul_inv f
      have hxZ : x ∈ I.support := by
        rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]
        exact hxU₀
      have hzero := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := V) hxV).mp hxZ
      have hnot : x ∉ B.toScheme.basicOpen b :=
        (B.toScheme.mem_zeroLocus_iff (I.ideal V) x).mp hzero b (hVb ▸ Ideal.mem_span_singleton_self b)
      exact hnot ((B.toScheme.mem_basicOpen b x hxV).mpr hunit)
    · intro x hxU₀
      obtain ⟨V, hV, hxV, hVU₀⟩ := exists_isAffineOpen_mem_and_subset hxU₀
      suffices hle : V ≤ D.sheaf.nonvanishingLocus hD.canonicalSection from hle hxV
      refine (Scheme.Modules.le_nonvanishingLocus_iff hD.canonicalSection
        (homOfLE (le_top : V ≤ ⊤))).mpr fun W j ↦ ?_
      have hIV : I.ideal ⟨V, hV⟩ = Ideal.span {(1 : Γ(B.toScheme, V))} := by
        rw [Ideal.span_singleton_one, Scheme.IdealSheafData.vanishingIdeal_ideal]
        change PrimeSpectrum.vanishingIdeal (hV.fromSpec ⁻¹' (Z : Set B.toScheme)) = ⊤
        have hempty : (fun z : PrimeSpectrum Γ(B.toScheme, V) ↦ hV.fromSpec z) ⁻¹'
            (Z : Set B.toScheme) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro z hz
          exact hz (hVU₀ (((Set.ext_iff.mp hV.range_fromSpec) _).mp (Set.mem_range_self z)))
        rw [hempty, PrimeSpectrum.vanishingIdeal_empty]
      have : Nonempty V := ⟨⟨x, hxV⟩⟩
      have hDV : D |_ V = Scheme.rationalUnitClass B.toScheme V (Additive.ofMul 1) := by
        convert hI.toCartierDivisor_restrict ⟨V, hV⟩ (one_ne_zero : (1 : Γ(B.toScheme, V)) ≠ 0) hIV
          using 2
        exact congrArg Additive.ofMul (Units.ext (map_one _).symm)
      rcases isEmpty_or_nonempty W with hW | hW
      · have hbot : W = ⊥ := Opens.coe_eq_empty.mp (Set.isEmpty_coe_sort.mp hW)
        have : Subsingleton Γ(D.sheaf, W) :=
          ⟨fun a b ↦ D.sheafι_app_injective W (@Subsingleton.elim _
            (Scheme.subsingleton_rationalFunctions W hbot) _ _)⟩
        have : Subsingleton Γ(B.toScheme, W) :=
          ⟨fun a b ↦ by
            apply B.toScheme.IsSheaf.section_ext
            intro y hy
            simp [hbot] at hy⟩
        exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
      · set sW := D.sheaf.presheaf.map (j ≫ homOfLE (le_top : V ≤ ⊤)).op hD.canonicalSection
        have hrat (r : Γ(B.toScheme, W)) :
            Scheme.rationalFunctionsEquiv W (Scheme.Modules.Hom.app D.sheafι W (r • sW)) =
              B.toScheme.germToFunctionField W r := by
          simp only [Scheme.Modules.Hom.app_smul, map_smul, Algebra.smul_def,
            RingHom.algebraMap_toAlgebra]
          have h1 : Scheme.rationalFunctionsEquiv W (Scheme.Modules.Hom.app D.sheafι W sW) = 1 :=
            hD.rationalFunctionsEquiv_sheafι_app_map_canonicalSection W
          rw [h1, mul_one]
        refine ⟨fun r₁ r₂ h ↦ B.toScheme.germToFunctionField_injective W ?_, fun t ↦ ?_⟩
        · dsimp only at h
          rw [← hrat r₁, ← hrat r₂, h]
        · obtain ⟨a, ha⟩ := (Scheme.CartierDivisor.mem_sections_iff_of_rationalUnitClass_eq j.le
            hDV.symm).mp (D.sheafι_app_mem W t)
          refine ⟨a, D.sheafι_app_injective W ((Scheme.rationalFunctionsEquiv W).injective ?_)⟩
          rw [hrat a, ha, Units.val_one, one_mul]
  let φ : D.sheaf ≅ D.toInvertibleSheaf.obj := eqToIso D.toInvertibleSheaf_obj.symm
  refine ⟨D.toInvertibleSheaf, φ.hom.app ⊤ hD.canonicalSection, ?_⟩
  rw [Scheme.Modules.nonvanishingLocus_hom_app φ hD.canonicalSection, hloc]

end Lib.HilbertModularForms.Geometry.Crystalline
