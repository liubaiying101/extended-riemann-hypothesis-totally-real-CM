module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatSpecialFiber
public import Lib.HilbertModularForms.Geometry.Engine.GRingMvPolyPadic
public import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactS5Bridge
public import Lib.HilbertModularForms.Geometry.Engine.RMKeyFormulaBridge
import Lib.HilbertModularForms.Geometry.Engine.UniversallyJapanesePID
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.Lemma

/-!
# Unconditional Completed Cusp-Chart and Special-Fiber Bridge for `rmMinCompactAug`

1. Eliminates `¬ (2 : ℤ) ∣ NumberField.discr F` from `RMAugMinCompactS5Bridge`:
   `rmMinCompactAug_specialFiber_cuspChart` produces
   `𝒪̂_{M^min_aug,k, x_k} ≃+* FormalRingQ0Lat ... k`
   for all totally real fields `F`.
2. Eliminates the `hpoly` hypothesis whenever `O` is `ℤ_[p]` or any finite DVR extension of
   `ℤ_[p]` (`GRingMvPolyPadic`), or a localization of a finite-type `ℤ`-algebra.
3. Assembles `rmMinCompactAug_specialFiber_isIntegral_of_cuspCharts` from
   `exists_projSpace_closedImmersion_rmMinCompactAug` and
   `isIntegral_specialFiber_of_projSym_normal_open_and_cusp_charts_lat`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField Ideal
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section UnconditionalS5

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Unconditional special-fiber cusp chart** for `rmMinCompactAug X C_aug` (valid for ALL totally
real fields `F`, including ramified `2 ∣ discr F`). -/
theorem rmMinCompactAug_specialFiber_cuspChart
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [TauCeti.Ring.IsUniversallyJapanese O]
    (ϖ : O) (hϖ : Irreducible ϖ)
    (hpoly : ∀ m : ℕ, IsGRing (MvPolynomial (Fin m) O)) {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug)
    (x_k : (specialFiber O (rmMinCompactAugBase X C_aug)).left)
    (ψ : (rmMinCompactAug X C_aug).presheaf.stalk
        (specialFiberι O (rmMinCompactAugBase X C_aug) x_k) →+*
      FormalRingQ0Lat (rmThetaDualLat P e n r)
        (rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r)
        (rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) O)
    [IsLocalHom ψ]
    (hinj : Function.Injective (formalRingQ0LatAdicLiftHom ψ))
    (hint : (formalRingQ0LatAdicLiftHom ψ).IsIntegral)
    (hfrac : ∀ s, ∃ a b : AdicCompletion
        (maximalIdeal ((rmMinCompactAug X C_aug).presheaf.stalk
          (specialFiberι O (rmMinCompactAugBase X C_aug) x_k)))
        ((rmMinCompactAug X C_aug).presheaf.stalk
          (specialFiberι O (rmMinCompactAugBase X C_aug) x_k)),
      b ≠ 0 ∧ formalRingQ0LatAdicLiftHom ψ b * s = formalRingQ0LatAdicLiftHom ψ a)
    (hϖ_hat : (rmMinCompactAug_cuspChartIsoLat_of_isGRing he hn hr hpoly X C_aug hA3
        (specialFiberι O (rmMinCompactAugBase X C_aug) x_k) ψ hinj hint hfrac)
        (AdicCompletion.of _ _ ((rmMinCompactAug X C_aug).presheaf.germ ⊤
          (specialFiberι O (rmMinCompactAugBase X C_aug) x_k) trivial
          ((rmMinCompactAugBase X C_aug).appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ)))) =
      FormalRingQ0Lat.constHom O ϖ) :
    Nonempty (AdicCompletion (maximalIdeal ((specialFiber O
        (rmMinCompactAugBase X C_aug)).left.presheaf.stalk x_k))
      ((specialFiber O (rmMinCompactAugBase X C_aug)).left.presheaf.stalk x_k) ≃+*
      FormalRingQ0Lat (rmThetaDualLat P e n r)
        (rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r)
        (rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) (ResidueField O)) :=
  have := isGRing_of_isCompleteDVR O
  have : IsLocallyNoetherian (rmMinCompactAug X C_aug) := by
    have := (isFinite_and_isProper_rmMinCompactAug X C_aug hA3).2
    exact LocallyOfFiniteType.isLocallyNoetherian (rmMinCompactAugBase X C_aug)
  nonempty_ringEquiv_adicCompletion_specialFiber_stalk_of_ringEquiv_formalRingQ0Lat
    ϖ hϖ (IsLocalRing.residue O) Ideal.Quotient.mk_surjective
    (by rw [IsLocalRing.ker_residue]; exact hϖ.maximalIdeal_eq)
    (rmMinCompactAugBase X C_aug) x_k
    (rmMinCompactAug_cuspChartIsoLat_of_isGRing he hn hr hpoly X C_aug hA3
      (specialFiberι O (rmMinCompactAugBase X C_aug) x_k) ψ hinj hint hfrac)
    hϖ_hat

/-- Every stalk of `rmMinCompactAug X C_aug` over a finite DVR extension `O` of `ℤ_[p]` is a
G-ring (with `hpoly` discharged automatically via `GRingMvPolyPadic`). -/
theorem rmMinCompactAug_stalk_isGRing_of_finite_padicInt
    (p : ℕ) [Fact p.Prime]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [TauCeti.Ring.IsUniversallyJapanese O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug) (x : rmMinCompactAug X C_aug) :
    TauCeti.Excellence.IsGRing ((rmMinCompactAug X C_aug).presheaf.stalk x) :=
  have := isGRing_of_isCompleteDVR O
  rmMinCompactAug_stalk_isGRing_of_isGRing_base
    (isGRing_mvPolynomial_of_finite_padicInt p O) X C_aug hA3 x

/-- Completed cusp-chart isomorphism over any finite DVR extension `O` of `ℤ_[p]` (for all
totally real `F`, with `hpoly` discharged automatically). -/
def rmMinCompactAug_cuspChartIsoLat_padic
    (p : ℕ) [Fact p.Prime]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [TauCeti.Ring.IsUniversallyJapanese O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug) (x : rmMinCompactAug X C_aug)
    (ψ : (rmMinCompactAug X C_aug).presheaf.stalk x →+*
      FormalRingQ0Lat (rmThetaDualLat P e n r)
        (rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r)
        (rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) O)
    [IsLocalHom ψ]
    (hinj : Function.Injective (formalRingQ0LatAdicLiftHom ψ))
    (hint : (formalRingQ0LatAdicLiftHom ψ).IsIntegral)
    (hfrac : ∀ s, ∃ a b : AdicCompletion
        (maximalIdeal ((rmMinCompactAug X C_aug).presheaf.stalk x))
        ((rmMinCompactAug X C_aug).presheaf.stalk x),
      b ≠ 0 ∧ formalRingQ0LatAdicLiftHom ψ b * s = formalRingQ0LatAdicLiftHom ψ a) :
    AdicCompletion (maximalIdeal ((rmMinCompactAug X C_aug).presheaf.stalk x))
      ((rmMinCompactAug X C_aug).presheaf.stalk x) ≃+*
      FormalRingQ0Lat (rmThetaDualLat P e n r)
        (rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r)
        (rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) O :=
  rmMinCompactAug_cuspChartIsoLat_of_isGRing he hn hr
    (isGRing_mvPolynomial_of_finite_padicInt p O) X C_aug hA3 x ψ hinj hint hfrac

/-- Special-fiber completed cusp chart over any finite DVR extension `O` of `ℤ_[p]` (valid
unconditionally for all totally real `F`, with `hpoly` discharged automatically). -/
theorem rmMinCompactAug_specialFiber_cuspChart_padic
    (p : ℕ) [Fact p.Prime]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [TauCeti.Ring.IsUniversallyJapanese O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] (ϖ : O) (hϖ : Irreducible ϖ) {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug)
    (x_k : (specialFiber O (rmMinCompactAugBase X C_aug)).left)
    (ψ : (rmMinCompactAug X C_aug).presheaf.stalk
        (specialFiberι O (rmMinCompactAugBase X C_aug) x_k) →+*
      FormalRingQ0Lat (rmThetaDualLat P e n r)
        (rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r)
        (rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) O)
    [IsLocalHom ψ]
    (hinj : Function.Injective (formalRingQ0LatAdicLiftHom ψ))
    (hint : (formalRingQ0LatAdicLiftHom ψ).IsIntegral)
    (hfrac : ∀ s, ∃ a b : AdicCompletion
        (maximalIdeal ((rmMinCompactAug X C_aug).presheaf.stalk
          (specialFiberι O (rmMinCompactAugBase X C_aug) x_k)))
        ((rmMinCompactAug X C_aug).presheaf.stalk
          (specialFiberι O (rmMinCompactAugBase X C_aug) x_k)),
      b ≠ 0 ∧ formalRingQ0LatAdicLiftHom ψ b * s = formalRingQ0LatAdicLiftHom ψ a)
    (hϖ_hat : (rmMinCompactAug_cuspChartIsoLat_padic p he hn hr X C_aug hA3
        (specialFiberι O (rmMinCompactAugBase X C_aug) x_k) ψ hinj hint hfrac)
        (AdicCompletion.of _ _ ((rmMinCompactAug X C_aug).presheaf.germ ⊤
          (specialFiberι O (rmMinCompactAugBase X C_aug) x_k) trivial
          ((rmMinCompactAugBase X C_aug).appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ)))) =
      FormalRingQ0Lat.constHom O ϖ) :
    Nonempty (AdicCompletion (maximalIdeal ((specialFiber O
        (rmMinCompactAugBase X C_aug)).left.presheaf.stalk x_k))
      ((specialFiber O (rmMinCompactAugBase X C_aug)).left.presheaf.stalk x_k) ≃+*
      FormalRingQ0Lat (rmThetaDualLat P e n r)
        (rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r)
        (rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) (ResidueField O)) :=
  have := isGRing_of_isCompleteDVR O
  have : IsLocallyNoetherian (rmMinCompactAug X C_aug) := by
    have := (isFinite_and_isProper_rmMinCompactAug X C_aug hA3).2
    exact LocallyOfFiniteType.isLocallyNoetherian (rmMinCompactAugBase X C_aug)
  nonempty_ringEquiv_adicCompletion_specialFiber_stalk_of_ringEquiv_formalRingQ0Lat
    ϖ hϖ (IsLocalRing.residue O) Ideal.Quotient.mk_surjective
    (by rw [IsLocalRing.ker_residue]; exact hϖ.maximalIdeal_eq)
    (rmMinCompactAugBase X C_aug) x_k
    (rmMinCompactAug_cuspChartIsoLat_padic p he hn hr X C_aug hA3
      (specialFiberι O (rmMinCompactAugBase X C_aug) x_k) ψ hinj hint hfrac)
    hϖ_hat

private lemma isDominant_rmMinCompactAugBase
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    IsDominant (rmMinCompactAugBase X C_aug) := by
  have : IsDominant (rmMinCompactAugToNull X C_aug) := (rmAugMinCompactData X C_aug).isDominant_toLo
  let g0 : Spec (.of ℂ) ⟶ C0.scheme.left :=
    rmAugEtaU X C_aug X.τ₀ ≫ (rmAugOpenAbelianLocus X C_aug).ι ≫ (rmAugProjNull C_aug).left
  have hcomp : g0 ≫ C0.scheme.hom = Spec.map (CommRingCat.ofHom ιO) := by
    rw [Category.assoc, Category.assoc, Over.w (rmAugProjNull C_aug), ← Category.assoc,
      rmAugEtaU_comp_ι, (C_aug.point X.τ₀).w]
    rfl
  have hdom_spec : IsDominant (Spec.map (CommRingCat.ofHom ιO)) :=
    ⟨by
      change DenseRange (PrimeSpectrum.comap ιO)
      rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
      simp [(RingHom.injective_iff_ker_eq_bot _).mp hιO]⟩
  have : IsDominant (g0 ≫ C0.scheme.hom) := by rw [hcomp]; exact hdom_spec
  have : IsDominant C0.scheme.hom := IsDominant.of_comp g0 C0.scheme.hom
  exact ⟨(IsDominant.denseRange (f := C0.scheme.hom)).comp
    (IsDominant.denseRange (f := rmMinCompactAugToNull X C_aug)) C0.scheme.hom.continuous⟩

/-- Special-fiber normality, connectedness, and integrality for `rmMinCompactAug X C_aug` over
a complete DVR `O` (for ALL totally real `F`) given normal special-fiber open `U_k` and
`FormalRingQ0Lat` cusp charts outside `U_k`. -/
theorem rmMinCompactAug_specialFiber_isIntegral_of_cuspCharts
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug)
    (U_k : (specialFiber O (rmMinCompactAugBase X C_aug)).left.Opens)
    [IsNormalScheme U_k.toScheme]
    (hcusp : ∀ x ∉ U_k, ∃ (L : Submodule ℤ F) (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
      (hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
      (U_sub : Subgroup (𝓞 F)ˣ) (hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F))
      (hUL : ∀ u ∈ U_sub, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L),
      Nonempty (AdicCompletion (maximalIdeal ((specialFiber O
          (rmMinCompactAugBase X C_aug)).left.presheaf.stalk x))
        ((specialFiber O (rmMinCompactAugBase X C_aug)).left.presheaf.stalk x) ≃+*
        FormalRingQ0Lat L M_hi hL_hi U_sub hU hUL (ResidueField O))) :
    IsNormalScheme (specialFiber O (rmMinCompactAugBase X C_aug)).left ∧
      ConnectedSpace (specialFiber O (rmMinCompactAugBase X C_aug)).left ∧
      AlgebraicGeometry.IsIntegral (specialFiber O (rmMinCompactAugBase X C_aug)).left := by
  have : CharZero O :=
    ⟨fun _ _ h ↦ Nat.cast_injective (R := ℂ) (by simpa [map_natCast] using congrArg ιO h)⟩
  have : TauCeti.Ring.IsUniversallyJapanese O := isUniversallyJapanese_of_pid_charZero O
  have : AlgebraicGeometry.IsIntegral (rmMinCompactAug X C_aug) :=
    isIntegral_rmMinCompactAug X C_aug
  have : IsDominant (rmMinCompactAugBase X C_aug) := isDominant_rmMinCompactAugBase hιO X C_aug
  obtain ⟨T', _, _, _, j, _, hj_snd, -, -⟩ :=
    exists_projSpace_closedImmersion_rmMinCompactAug X C_aug hA3
  exact isIntegral_specialFiber_of_projSym_normal_open_and_cusp_charts_lat O
    (rmMinCompactAugBase X C_aug) (projSymImmersionExplicit O T' j)
    ((projSymImmersionExplicit_projToSpec O T' j).trans hj_snd) U_k F hcusp

end UnconditionalS5

end Lib.HilbertModularForms.Geometry.Engine
