module

public import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactCuspLift
public import Lib.HilbertModularForms.Geometry.Engine.RMAugNullCuspStalk
public import Lib.HilbertModularForms.Geometry.Engine.RMKeyFormulaBridge
import Lib.HilbertModularForms.Geometry.Engine.UniversallyJapanesePID
import Mathlib.Tactic.Ext

/-!
# Stalk Properties of the Cusp Lift `ψ` on `rmMinCompactAug`

Proves for `x_cusp := rmMinCompactAugCuspPoint` and `ψ := rmMinCompactAugCuspStalkHom`:
1. `rmMinCompactAugCuspPoint_mem`: `x_cusp ∈ (rmMinCompactAugToNull X C_aug) ⁻¹ᵁ V₀`.
2. `rmMinCompactAugToNull_cuspPoint`: `(rmMinCompactAugToNull X C_aug) x_cusp = rmAugNullCuspPoint`.
3. `isLocalHom_rmMinCompactAugCuspStalkHom`: `IsLocalHom ψ`.
4. `rmMinCompactAugCuspStalkHom_injective`: `Function.Injective ψ`.
5. `rmMinCompactAugCuspStalkHom_germ_base`: `ψ` sends base `o : O` (including uniformizers `ϖ`)
   to `FormalRingQ0Lat.constHom O o`.
6. `rmMinCompactAugCuspStalkHom_comp_toNull`: compatibility of `ψ` with `rmAugNullCuspStalkHom`
   along `(rmMinCompactAugToNull X C_aug).stalkMap x_cusp`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section StalkProps

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
  {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem rmMinCompactAugCuspPoint_mem
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug)
    [AlgebraicGeometry.IsIntegral C_aug.scheme.left]
    (qExpK : C_aug.scheme.left.functionField →+* FractionRing (RMAugDualLatRing P he hn hr O))
    (hqExpK : ∀ b : Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)),
      qExpK (augC0ToFuncField hιO ζ hζ X C_aug b) = algebraMap _ _
        (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 b)) :
    rmMinCompactAugCuspPoint hιO ζ hζ X C_aug hA3 qExpK hqExpK ∈
      (rmMinCompactAugToNull X C_aug) ⁻¹ᵁ (rmAugC0Bundle C0).opens (Sum.inl 0) := by
  have : CharZero O :=
    ⟨fun _ _ h ↦ Nat.cast_injective (R := ℂ) (by simpa [map_natCast] using congrArg ιO h)⟩
  have : TauCeti.Ring.IsUniversallyJapanese O := isUniversallyJapanese_of_pid_charZero O
  have : IsFinite (rmMinCompactAugToNull X C_aug) :=
    (isFinite_and_isProper_rmMinCompactAug X C_aug hA3).1
  let hU := Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
  let hV := hU.preimage (rmMinCompactAugToNull X C_aug)
  change hV.fromSpec (rmMinCompactAugCuspPrime hιO ζ hζ X C_aug qExpK hqExpK) ∈
    (((rmMinCompactAugToNull X C_aug) ⁻¹ᵁ (rmAugC0Bundle C0).opens (Sum.inl 0)) : Set _)
  rw [← hV.range_fromSpec]
  exact ⟨rmMinCompactAugCuspPrime hιO ζ hζ X C_aug qExpK hqExpK, rfl⟩

theorem rmMinCompactAugToNull_cuspPoint
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug)
    [AlgebraicGeometry.IsIntegral C_aug.scheme.left]
    (qExpK : C_aug.scheme.left.functionField →+* FractionRing (RMAugDualLatRing P he hn hr O))
    (hqExpK : ∀ b : Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)),
      qExpK (augC0ToFuncField hιO ζ hζ X C_aug b) = algebraMap _ _
        (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 b)) :
    rmMinCompactAugToNull X C_aug
        (rmMinCompactAugCuspPoint hιO ζ hζ X C_aug hA3 qExpK hqExpK) =
      rmAugNullCuspPoint hιO ζ hζ C0 := by
  have : CharZero O :=
    ⟨fun _ _ h ↦ Nat.cast_injective (R := ℂ) (by simpa [map_natCast] using congrArg ιO h)⟩
  have : TauCeti.Ring.IsUniversallyJapanese O := isUniversallyJapanese_of_pid_charZero O
  have : IsFinite (rmMinCompactAugToNull X C_aug) :=
    (isFinite_and_isProper_rmMinCompactAug X C_aug hA3).1
  let V₀ := (rmAugC0Bundle C0).opens (Sum.inl 0)
  let hU : IsAffineOpen V₀ :=
    Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
  let hV := hU.preimage (rmMinCompactAugToNull X C_aug)
  let p_Y := rmMinCompactAugCuspPrime hιO ζ hζ X C_aug qExpK hqExpK
  have hcomp := hU.SpecMap_appLE_fromSpec (rmMinCompactAugToNull X C_aug) hV le_rfl
  rw [← Scheme.Hom.app_eq_appLE] at hcomp
  have hpt := congrArg (fun m ↦ m.base p_Y) hcomp
  change hU.fromSpec (Spec.map ((rmMinCompactAugToNull X C_aug).app V₀) p_Y) =
    rmMinCompactAugToNull X C_aug (rmMinCompactAugCuspPoint hιO ζ hζ X C_aug hA3 qExpK hqExpK)
    at hpt
  rw [← hpt]; congr 1; apply PrimeSpectrum.ext; ext b
  change b ∈ Ideal.comap ((rmMinCompactAugToNull X C_aug).app V₀).hom p_Y.asIdeal ↔
    b ∈ (rmAugNullCuspPrime hιO ζ hζ C0).asIdeal
  rw [Ideal.mem_comap]
  let : IsLocalRing (RMAugDualLatRing P he hn hr O) := isLocalRing_formalRingQ0Lat
  change rmMinCompactAugCuspSectionHom hιO ζ hζ X C_aug qExpK hqExpK
      ((rmMinCompactAugToNull X C_aug).app V₀ b) ∈ maximalIdeal _ ↔ _
  rw [rmMinCompactAugCuspSectionHom_comp_toNull hιO ζ hζ X C_aug qExpK hqExpK b]
  change (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 b) ∈ maximalIdeal _ ↔
    FormalQSeries.constCoeffHom ((rmAugNullChartToFormalRingQ0 hιO ζ hζ C0) b).1 ∈ maximalIdeal O
  simp only [mem_maximalIdeal, mem_nonunits_iff, not_iff_not, isUnit_iff_constCoeff_formalRingQ0Lat]
  change IsUnit ((formalRingQ0OfLe _ (rmAugCuspUnitSubgroup P e n r) _ O
      (rmAugNullChartToFormalRingQ0 hιO ζ hζ C0 b)).1.coeff (PosSupport.zero _)) ↔ _
  rw [formalRingQ0OfLe_constCoeff]
  rfl

instance isLocalHom_rmMinCompactAugCuspStalkHom
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug)
    [AlgebraicGeometry.IsIntegral C_aug.scheme.left]
    (qExpK : C_aug.scheme.left.functionField →+* FractionRing (RMAugDualLatRing P he hn hr O))
    (hqExpK : ∀ b : Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)),
      qExpK (augC0ToFuncField hιO ζ hζ X C_aug b) = algebraMap _ _
        (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 b)) :
    let := isLocalRing_formalRingQ0Lat (F := F) (L := rmThetaDualLat P e n r)
      (M_hi := rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
        (odd_polDegree_of_isOddPolChoice he).pos.ne')
      (hL_hi := rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
        (odd_polDegree_of_isOddPolChoice he).pos.ne')
      (U := rmAugCuspUnitSubgroup P e n r) (hU := rmAugCuspUnitSubgroup_le_totPos P e n r)
      (hUL := rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) (R := O)
    IsLocalHom (rmMinCompactAugCuspStalkHom hιO ζ hζ X C_aug hA3 qExpK hqExpK) := by
  intro _
  have : CharZero O :=
    ⟨fun _ _ h ↦ Nat.cast_injective (R := ℂ) (by simpa [map_natCast] using congrArg ιO h)⟩
  have : TauCeti.Ring.IsUniversallyJapanese O := isUniversallyJapanese_of_pid_charZero O
  have : IsFinite (rmMinCompactAugToNull X C_aug) :=
    (isFinite_and_isProper_rmMinCompactAug X C_aug hA3).1
  let hU : IsAffineOpen ((rmAugC0Bundle C0).opens (Sum.inl 0)) :=
    Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
  let hV := hU.preimage (rmMinCompactAugToNull X C_aug)
  let p_Y := rmMinCompactAugCuspPrime hιO ζ hζ X C_aug qExpK hqExpK
  let x := rmMinCompactAugCuspPoint hιO ζ hζ X C_aug hA3 qExpK hqExpK
  have hx := rmMinCompactAugCuspPoint_mem hιO ζ hζ X C_aug hA3 qExpK hqExpK
  let : Algebra Γ(rmMinCompactAug X C_aug, _) ((rmMinCompactAug X C_aug).presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk (rmMinCompactAug X C_aug).presheaf ⟨x, hx⟩
  have : IsLocalization p_Y.asIdeal.primeCompl ((rmMinCompactAug X C_aug).presheaf.stalk x) :=
    hV.isLocalization_stalk' p_Y hx
  let φ := rmMinCompactAugCuspSectionHom hιO ζ hζ X C_aug qExpK hqExpK
  let ψ := rmMinCompactAugCuspStalkHom hιO ζ hζ X C_aug hA3 qExpK hqExpK
  constructor
  intro z hz
  obtain ⟨⟨a, s⟩, hmk⟩ := IsLocalization.mk'_surjective p_Y.asIdeal.primeCompl z
  dsimp only at hmk
  have hsp : z * algebraMap _ _ s.1 = algebraMap _ _ a := by
    have := IsLocalization.mk'_spec (S := (rmMinCompactAug X C_aug).presheaf.stalk x) a s
    rwa [hmk] at this
  have hfa : φ a = ψ (algebraMap _ _ a) :=
    (IsLocalization.lift_eq (M := p_Y.asIdeal.primeCompl) _ a).symm
  have hfs : φ s.1 = ψ (algebraMap _ _ s.1) :=
    (IsLocalization.lift_eq (M := p_Y.asIdeal.primeCompl) _ s.1).symm
  have ha : a ∉ p_Y.asIdeal := by
    intro hap
    have ham : φ a ∈ maximalIdeal _ := hap
    have hm := congrArg ψ hsp
    rw [map_mul, ← hfa, ← hfs] at hm
    have hprod : ψ z * φ s.1 ∈ maximalIdeal _ := hm ▸ ham
    exact (Ideal.IsPrime.mul_mem_iff_mem_or_mem inferInstance).mp hprod |>.elim
      (fun hzm ↦ notMem_maximalIdeal.mpr hz hzm) fun hsm ↦ s.2 hsm
  have hu_a : IsUnit (algebraMap Γ(rmMinCompactAug X C_aug, _)
      ((rmMinCompactAug X C_aug).presheaf.stalk x) a) :=
    IsLocalization.map_units ((rmMinCompactAug X C_aug).presheaf.stalk x)
      (⟨a, ha⟩ : p_Y.asIdeal.primeCompl)
  exact (IsUnit.mul_iff.mp (hsp.symm ▸ hu_a)).1

theorem rmMinCompactAugCuspStalkHom_injective
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug)
    [AlgebraicGeometry.IsIntegral C_aug.scheme.left]
    (qExpK : C_aug.scheme.left.functionField →+* FractionRing (RMAugDualLatRing P he hn hr O))
    (hqExpK : ∀ b : Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)),
      qExpK (augC0ToFuncField hιO ζ hζ X C_aug b) = algebraMap _ _
        (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 b)) :
    Function.Injective (rmMinCompactAugCuspStalkHom hιO ζ hζ X C_aug hA3 qExpK hqExpK) := by
  have : CharZero O :=
    ⟨fun _ _ h ↦ Nat.cast_injective (R := ℂ) (by simpa [map_natCast] using congrArg ιO h)⟩
  have : TauCeti.Ring.IsUniversallyJapanese O := isUniversallyJapanese_of_pid_charZero O
  have : IsFinite (rmMinCompactAugToNull X C_aug) :=
    (isFinite_and_isProper_rmMinCompactAug X C_aug hA3).1
  let hU : IsAffineOpen ((rmAugC0Bundle C0).opens (Sum.inl 0)) :=
    Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
  let hV := hU.preimage (rmMinCompactAugToNull X C_aug)
  let p_Y := rmMinCompactAugCuspPrime hιO ζ hζ X C_aug qExpK hqExpK
  let x := rmMinCompactAugCuspPoint hιO ζ hζ X C_aug hA3 qExpK hqExpK
  have hx := rmMinCompactAugCuspPoint_mem hιO ζ hζ X C_aug hA3 qExpK hqExpK
  let : Algebra Γ(rmMinCompactAug X C_aug, _) ((rmMinCompactAug X C_aug).presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk (rmMinCompactAug X C_aug).presheaf ⟨x, hx⟩
  have : IsLocalization p_Y.asIdeal.primeCompl ((rmMinCompactAug X C_aug).presheaf.stalk x) :=
    hV.isLocalization_stalk' p_Y hx
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨a, s⟩, hmk⟩ := IsLocalization.mk'_surjective p_Y.asIdeal.primeCompl z
  dsimp only at hmk
  have hsp : z * algebraMap _ _ s.1 = algebraMap _ _ a := by
    have := IsLocalization.mk'_spec (S := (rmMinCompactAug X C_aug).presheaf.stalk x) a s
    rwa [hmk] at this
  have hfa : rmMinCompactAugCuspSectionHom hιO ζ hζ X C_aug qExpK hqExpK a = 0 := by
    have hm := congrArg (rmMinCompactAugCuspStalkHom hιO ζ hζ X C_aug hA3 qExpK hqExpK) hsp
    rw [map_mul, hz, zero_mul] at hm
    have hlift : rmMinCompactAugCuspStalkHom hιO ζ hζ X C_aug hA3 qExpK hqExpK
        (algebraMap _ _ a) =
        rmMinCompactAugCuspSectionHom hιO ζ hζ X C_aug qExpK hqExpK a :=
      IsLocalization.lift_eq _ a
    exact hlift.symm.trans hm.symm
  have ha0 : a = 0 :=
    rmMinCompactAugCuspSectionHom_injective hιO ζ hζ X C_aug qExpK hqExpK
      (hfa.trans (map_zero _).symm)
  rw [← hmk, ha0, IsLocalization.mk'_zero]

theorem rmMinCompactAugCuspStalkHom_germ_base
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug)
    [AlgebraicGeometry.IsIntegral C_aug.scheme.left]
    (qExpK : C_aug.scheme.left.functionField →+* FractionRing (RMAugDualLatRing P he hn hr O))
    (hqExpK : ∀ b : Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)),
      qExpK (augC0ToFuncField hιO ζ hζ X C_aug b) = algebraMap _ _
        (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 b))
    (o : O) :
    rmMinCompactAugCuspStalkHom hιO ζ hζ X C_aug hA3 qExpK hqExpK
        ((rmMinCompactAug X C_aug).presheaf.germ ⊤
          (rmMinCompactAugCuspPoint hιO ζ hζ X C_aug hA3 qExpK hqExpK) trivial
          ((rmMinCompactAugBase X C_aug).appTop ((Scheme.ΓSpecIso (.of O)).inv o))) =
      FormalRingQ0Lat.constHom O o := by
  have : CharZero O :=
    ⟨fun _ _ h ↦ Nat.cast_injective (R := ℂ) (by simpa [map_natCast] using congrArg ιO h)⟩
  have : TauCeti.Ring.IsUniversallyJapanese O := isUniversallyJapanese_of_pid_charZero O
  have : IsFinite (rmMinCompactAugToNull X C_aug) :=
    (isFinite_and_isProper_rmMinCompactAug X C_aug hA3).1
  let V₀ := (rmAugC0Bundle C0).opens (Sum.inl 0)
  let hU : IsAffineOpen V₀ :=
    Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
  let hV := hU.preimage (rmMinCompactAugToNull X C_aug)
  let p_Y := rmMinCompactAugCuspPrime hιO ζ hζ X C_aug qExpK hqExpK
  let x := rmMinCompactAugCuspPoint hιO ζ hζ X C_aug hA3 qExpK hqExpK
  have hx := rmMinCompactAugCuspPoint_mem hιO ζ hζ X C_aug hA3 qExpK hqExpK
  let : Algebra Γ(rmMinCompactAug X C_aug, _) ((rmMinCompactAug X C_aug).presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk (rmMinCompactAug X C_aug).presheaf ⟨x, hx⟩
  have : IsLocalization p_Y.asIdeal.primeCompl ((rmMinCompactAug X C_aug).presheaf.stalk x) :=
    hV.isLocalization_stalk' p_Y hx
  have h_res : (rmMinCompactAug X C_aug).presheaf.germ ⊤ x trivial
      ((rmMinCompactAugBase X C_aug).appTop ((Scheme.ΓSpecIso (.of O)).inv o)) =
      algebraMap Γ(rmMinCompactAug X C_aug, (rmMinCompactAugToNull X C_aug) ⁻¹ᵁ V₀)
        ((rmMinCompactAug X C_aug).presheaf.stalk x)
        ((rmMinCompactAugToNull X C_aug).app V₀
          (C0.scheme.hom.appLE ⊤ V₀ le_top ((Scheme.ΓSpecIso (.of O)).inv o))) := by
    let i0 : V₀ ⟶ C0.scheme.hom ⁻¹ᵁ ⊤ := homOfLE (by simp)
    symm
    change (rmMinCompactAug X C_aug).presheaf.germ _ x hx
      (((C0.scheme.hom.app ⊤ ≫ C0.scheme.left.presheaf.map i0.op) ≫
        (rmMinCompactAugToNull X C_aug).app V₀) ((Scheme.ΓSpecIso (.of O)).inv o)) = _
    rw [Category.assoc, (rmMinCompactAugToNull X C_aug).naturality i0.op,
      ← Category.assoc, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
    rfl
  rw [h_res]
  change rmMinCompactAugCuspStalkHom hιO ζ hζ X C_aug hA3 qExpK hqExpK
      (algebraMap Γ(rmMinCompactAug X C_aug, _) ((rmMinCompactAug X C_aug).presheaf.stalk x) _) = _
  rw [show rmMinCompactAugCuspStalkHom hιO ζ hζ X C_aug hA3 qExpK hqExpK (algebraMap _ _ _) =
      rmMinCompactAugCuspSectionHom hιO ζ hζ X C_aug qExpK hqExpK _ from
    IsLocalization.lift_eq _ _]
  rw [rmMinCompactAugCuspSectionHom_comp_toNull hιO ζ hζ X C_aug qExpK hqExpK]
  exact rmAugNullChartToFormalRingQ0Lat_base hιO ζ hζ C0 o

theorem rmMinCompactAugCuspStalkHom_comp_toNull
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug)
    [AlgebraicGeometry.IsIntegral C_aug.scheme.left]
    (qExpK : C_aug.scheme.left.functionField →+* FractionRing (RMAugDualLatRing P he hn hr O))
    (hqExpK : ∀ b : Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)),
      qExpK (augC0ToFuncField hιO ζ hζ X C_aug b) = algebraMap _ _
        (rmAugNullChartToFormalRingQ0Lat hιO ζ hζ C0 b))
    (z : C0.scheme.left.presheaf.stalk (rmAugNullCuspPoint hιO ζ hζ C0)) :
    rmMinCompactAugCuspStalkHom hιO ζ hζ X C_aug hA3 qExpK hqExpK
        ((rmMinCompactAugToNull X C_aug).stalkMap
          (rmMinCompactAugCuspPoint hιO ζ hζ X C_aug hA3 qExpK hqExpK)
          ((C0.scheme.left.presheaf.stalkCongr
            (Inseparable.of_eq
              (rmMinCompactAugToNull_cuspPoint hιO ζ hζ X C_aug hA3 qExpK hqExpK).symm)).hom z)) =
      rmAugNullCuspStalkHom hιO ζ hζ C0 z := by
  have : CharZero O :=
    ⟨fun _ _ h ↦ Nat.cast_injective (R := ℂ) (by simpa [map_natCast] using congrArg ιO h)⟩
  have : TauCeti.Ring.IsUniversallyJapanese O := isUniversallyJapanese_of_pid_charZero O
  let V₀ := (rmAugC0Bundle C0).opens (Sum.inl 0)
  let hU : IsAffineOpen V₀ :=
    Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
  let c₀ := rmAugNullCuspPrime hιO ζ hζ C0
  let pt₀ := rmAugNullCuspPoint hιO ζ hζ C0
  have hpt₀ := rmAugNullCuspPoint_mem hιO ζ hζ C0
  let : Algebra Γ(C0.scheme.left, V₀) (C0.scheme.left.presheaf.stalk pt₀) :=
    TopCat.Presheaf.algebra_section_stalk C0.scheme.left.presheaf ⟨pt₀, hpt₀⟩
  have : IsLocalization c₀.asIdeal.primeCompl (C0.scheme.left.presheaf.stalk pt₀) :=
    hU.isLocalization_stalk' c₀ hpt₀
  obtain ⟨⟨a, s⟩, hmk⟩ := IsLocalization.mk'_surjective c₀.asIdeal.primeCompl z
  dsimp only at hmk
  have hsp : z * algebraMap _ (C0.scheme.left.presheaf.stalk pt₀) s.1 = algebraMap _ _ a := by
    have := IsLocalization.mk'_spec (S := C0.scheme.left.presheaf.stalk pt₀) a s; rwa [hmk] at this
  let : IsDomain (RMAugDualLatRing P he hn hr O) := isDomain_formalRingQ0Lat
  let : IsLocalRing (RMAugDualLatRing P he hn hr O) := isLocalRing_formalRingQ0Lat
  let φ_C0 := rmAugNullCuspStalkHom hιO ζ hζ C0
  let ψ_Y := rmMinCompactAugCuspStalkHom hιO ζ hζ X C_aug hA3 qExpK hqExpK
  let stMap : C0.scheme.left.presheaf.stalk pt₀ →+*
      (rmMinCompactAug X C_aug).presheaf.stalk
        (rmMinCompactAugCuspPoint hιO ζ hζ X C_aug hA3 qExpK hqExpK) :=
    ((rmMinCompactAugToNull X C_aug).stalkMap
      (rmMinCompactAugCuspPoint hιO ζ hζ X C_aug hA3 qExpK hqExpK)).hom.comp
      (C0.scheme.left.presheaf.stalkCongr
        (Inseparable.of_eq
          (rmMinCompactAugToNull_cuspPoint hιO ζ hζ X C_aug hA3 qExpK hqExpK).symm)).hom.hom
  have h_alg (b : Γ(C0.scheme.left, V₀)) :
      ψ_Y (stMap (algebraMap _ (C0.scheme.left.presheaf.stalk pt₀) b)) =
        φ_C0 (algebraMap _ _ b) := by
    have : IsFinite (rmMinCompactAugToNull X C_aug) :=
      (isFinite_and_isProper_rmMinCompactAug X C_aug hA3).1
    let hV := hU.preimage (rmMinCompactAugToNull X C_aug)
    let p_Y := rmMinCompactAugCuspPrime hιO ζ hζ X C_aug qExpK hqExpK
    let x := rmMinCompactAugCuspPoint hιO ζ hζ X C_aug hA3 qExpK hqExpK
    have hx := rmMinCompactAugCuspPoint_mem hιO ζ hζ X C_aug hA3 qExpK hqExpK
    let : Algebra Γ(rmMinCompactAug X C_aug, _) ((rmMinCompactAug X C_aug).presheaf.stalk x) :=
      TopCat.Presheaf.algebra_section_stalk (rmMinCompactAug X C_aug).presheaf ⟨x, hx⟩
    have : IsLocalization p_Y.asIdeal.primeCompl ((rmMinCompactAug X C_aug).presheaf.stalk x) :=
      hV.isLocalization_stalk' p_Y hx
    have hst : stMap (algebraMap _ _ b) =
        algebraMap Γ(rmMinCompactAug X C_aug, _) ((rmMinCompactAug X C_aug).presheaf.stalk x)
          ((rmMinCompactAugToNull X C_aug).app V₀ b) := by
      have h_sp : C0.scheme.left.presheaf.germ V₀ pt₀ hpt₀ ≫
          (C0.scheme.left.presheaf.stalkCongr (Inseparable.of_eq
            (rmMinCompactAugToNull_cuspPoint hιO ζ hζ X C_aug hA3 qExpK hqExpK).symm)).hom =
          C0.scheme.left.presheaf.germ V₀ ((rmMinCompactAugToNull X C_aug) x)
            (rmMinCompactAugToNull_cuspPoint hιO ζ hζ X C_aug hA3 qExpK hqExpK ▸ hpt₀) :=
        TopCat.Presheaf.germ_stalkSpecializes _ hpt₀
          (Inseparable.of_eq
            (rmMinCompactAugToNull_cuspPoint hιO ζ hζ X C_aug hA3 qExpK hqExpK).symm).ge
      dsimp only [stMap]
      rw [RingHom.comp_apply]
      change ((rmMinCompactAugToNull X C_aug).stalkMap x)
        ((C0.scheme.left.presheaf.stalkCongr _).hom
          (C0.scheme.left.presheaf.germ V₀ pt₀ hpt₀ b)) = _
      rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Category.assoc,
        h_sp, CommRingCat.comp_apply, Scheme.Hom.germ_stalkMap_apply]
      rfl
    rw [hst]
    change ψ_Y (algebraMap _ _ ((rmMinCompactAugToNull X C_aug).app V₀ b)) = _
    rw [show ψ_Y (algebraMap _ _ ((rmMinCompactAugToNull X C_aug).app V₀ b)) =
        rmMinCompactAugCuspSectionHom hιO ζ hζ X C_aug qExpK hqExpK
          ((rmMinCompactAugToNull X C_aug).app V₀ b) from IsLocalization.lift_eq _ _,
      rmMinCompactAugCuspSectionHom_comp_toNull hιO ζ hζ X C_aug qExpK hqExpK]
    symm
    change rmAugNullStalkToFormalRingQ0Lat hιO ζ hζ C0
      (rmAugNullCuspStalkEquiv hιO ζ hζ C0
        (C0.scheme.left.presheaf.germ V₀ pt₀ hpt₀ b)) = _
    rw [rmAugNullCuspStalkEquiv_germ hιO ζ hζ C0 b]
    let c₀_id : Ideal Γ(C0.scheme.left, V₀) :=
      Ideal.comap (FormalQSeries.constCoeffHom.comp ((FormalRingQ0 _ _ _ O).subtype.comp
        (rmAugNullChartToFormalRingQ0 hιO ζ hζ C0))) (maximalIdeal O)
    have : c₀_id.IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ (rmAugNullChartToFormalRingQ0_const_surj hιO ζ hζ C0)
    change rmAugNullStalkToFormalRingQ0Lat hιO ζ hζ C0
      (algebraMap _ (Localization.AtPrime c₀_id) b) = _
    exact Subtype.ext <| Subtype.ext <| by
      change (rmAugToCongDualQ0 P he hn hr O (rmAugNullStalkToFormalRingQ0 hιO ζ hζ C0
        (algebraMap _ _ b))).1 = _
      rw [show rmAugNullStalkToFormalRingQ0 hιO ζ hζ C0 (algebraMap _ _ b) =
          rmAugNullChartToFormalRingQ0 hιO ζ hζ C0 b from Subtype.ext (by
        change localizedQSeriesHom_of_isLocalRing _ c₀_id _ (algebraMap _ _ b) = _
        exact localizedQSeriesHom_algebraMap _ c₀_id _ b)]; rfl
  have hs_ne : φ_C0 (algebraMap _ _ s.1) ≠ 0 :=
    (RingHom.isUnit_map φ_C0 (IsLocalization.map_units _ s)).ne_zero
  have hm1 := congrArg (ψ_Y.comp stMap) hsp
  have hm2 := congrArg φ_C0 hsp
  rw [map_mul] at hm1
  change ψ_Y (stMap z) * ψ_Y (stMap (algebraMap _ (C0.scheme.left.presheaf.stalk pt₀) s.1)) =
    ψ_Y (stMap (algebraMap _ (C0.scheme.left.presheaf.stalk pt₀) a)) at hm1
  rw [h_alg a, h_alg s.1] at hm1
  rw [map_mul] at hm2
  exact mul_right_cancel₀ hs_ne (hm1.trans hm2.symm)

end StalkProps

end Lib.HilbertModularForms.Geometry.Engine
