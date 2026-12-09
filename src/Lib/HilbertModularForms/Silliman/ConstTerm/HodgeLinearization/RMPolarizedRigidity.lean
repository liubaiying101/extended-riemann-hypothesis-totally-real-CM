module

public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaStructure
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OddMinkowski
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.UniformisationLift
import Mathlib.Tactic.TypeStar

/-!
# Polarized Rigidity for RM Abelian Fibers over `ℂ`

1. Level-torsion lemmas (`inv_nat_smul_mem_rmDualLattice_of_dvd`,
   `rm_fiberSection_eq_expMap_rmLevelLift`, `rm_dualLevelSection_eq_expMap_rmLevelLift`,
   `rm_expMap_inv_smul_eq_rmLevelLift_base`).
2. `rm_aut_eq_id_of_picPow_and_rTorsion`, `rm_aut_eq_id_of_picPow_and_baseLevel`, and
   `rm_aut_eq_id_of_picPow_and_level`: any additive endomorphism `j : X.fiber (X.ηU τ) ⟶ X.fiber (X.ηU τ)`
   preserving a positive power of `(X.fiberBundle (X.ηU τ)).picClass` and fixing the level
   sections (or the `r * r * n`-torsion / `r`-torsion) equals `𝟙 (X.fiber (X.ηU τ))`.
3. `rm_iso_unique_of_picPow_and_level_of_comp_add`, `rm_iso_unique_of_picPow_and_level`, and
   `rm_iso_unique_of_picPow_and_fiberSections`: isomorphism-uniqueness corollaries for two
   `Spec ℂ`-isomorphisms `f₁, f₂ : B ≅ X.fiber (X.ηU τ)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

section RMLevelTorsionBridge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- For `d ∣ M` (`d ≠ 0`) and any lattice vector `l ∈ rmLattice P τ`, the `d`-torsion lift
`(d : ℝ)⁻¹ • l` lies in `rmDualLattice P e M τ`. -/
theorem inv_nat_smul_mem_rmDualLattice_of_dvd (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {d M : ℕ} (hd : d ≠ 0) (hdM : d ∣ M)
    (τ : HilbertHalfSpace F) {l : RMComplexSpace F} (hl : l ∈ rmLattice P τ) :
    (d : ℝ)⁻¹ • l ∈ rmDualLattice P e M τ := by
  obtain ⟨q, rfl⟩ := hdM
  intro m hm
  obtain ⟨c, hc⟩ := (rmIsAppellHumbert P he.1 1 τ).le_dualLattice hl m hm
  refine ⟨(q : ℤ) * c, ?_⟩
  have hform : rmAutomorphyForm e (d * q) τ = (d * q) • rmAutomorphyForm e 1 τ := by
    rw [nsmul_rmAutomorphyForm, mul_one]
  rw [hform, map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply, nsmul_eq_mul,
    LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, hc]
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  push_cast
  field_simp [hdR]

variable {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

/-- Evaluation of `X.fiberSections (X.ηU τ) ω` through the complex uniformisation `X.u τ`. -/
theorem rm_fiberSection_eq_expMap_rmLevelLift (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) (ω : RMLevelIndex P e (r ^ i * (r * r * n))) :
    X.fiberSections (X.ηU τ) ω =
      (X.u τ).expMap (rmLevelLift P e (r ^ i * (r * r * n)) τ ω) := by
  apply (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pointEquiv.injective
  rw [← X.σ_at ω τ]
  apply OverMorphism.ext
  simpa [IsGroupBaseChange.pointEquiv_apply, RMConcreteFamily.fiberSections] using
    (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pullSection_comp (X.σ ω)

/-- Evaluation of `X.dualLevelSections ω` on `X.fiber (X.ηU τ)` through `X.u τ`. -/
theorem rm_dualLevelSection_eq_expMap_rmLevelLift (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) (ω : RMLevelIndex P e (r * r * n)) :
    (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pullSection
        (X.dualLevelSections ω) =
      (X.u τ).expMap (rmLevelLift P e (r * r * n) τ ω) := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hM0 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  let ι_lvl := (exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0).choose
  have hdiff : rmLevelLift P e (r ^ i * (r * r * n)) τ (ι_lvl ω) -
      rmLevelLift P e (r * r * n) τ ω ∈ (X.u τ).lattice := by
    rw [X.u_lattice τ,
      (exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0).choose_spec.1]
    exact rmLevelLift_rmLevelIndexMap_sub_mem P e (dvd_mul_left _ _) hM0 τ ω
  have hexp : (X.u τ).expMap (rmLevelLift P e (r ^ i * (r * r * n)) τ (ι_lvl ω)) =
      (X.u τ).expMap (rmLevelLift P e (r * r * n) τ ω) :=
    sub_eq_zero.mp (by rw [← map_sub, ← (X.u τ).eq_zero_iff]; exact hdiff)
  rw [← hexp, ← rm_fiberSection_eq_expMap_rmLevelLift X τ (ι_lvl ω)]
  rfl

/-- Every base-level point `(X.u τ).expMap (rmLevelLift P e (r * r * n) τ ω)` is one of the full
level sections `X.fiberSections (X.ηU τ) ω'`. -/
theorem rm_expMap_rmLevelLift_base_eq_fiberSection (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) (ω : RMLevelIndex P e (r * r * n)) :
    ∃ ω' : RMLevelIndex P e (r ^ i * (r * r * n)),
      X.fiberSections (X.ηU τ) ω' = (X.u τ).expMap (rmLevelLift P e (r * r * n) τ ω) := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hM0 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  let ι_lvl := (exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0).choose
  exact ⟨ι_lvl ω, rm_dualLevelSection_eq_expMap_rmLevelLift X τ ω⟩

/-- Every `d`-torsion point `(X.u τ).expMap ((d : ℝ)⁻¹ • l)` (`d ∣ r * r * n`, `d ≠ 0`) is realized
by a base-level lift `rmLevelLift P e (r * r * n) τ ω`. -/
theorem rm_expMap_inv_smul_eq_rmLevelLift_base (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) {d : ℕ} (hd : d ≠ 0) (hdN : d ∣ r * r * n)
    {l : RMComplexSpace F} (hl : l ∈ (X.u τ).lattice) :
    ∃ ω : RMLevelIndex P e (r * r * n),
      (X.u τ).expMap (rmLevelLift P e (r * r * n) τ ω) = (X.u τ).expMap ((d : ℝ)⁻¹ • l) := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hl' : l ∈ rmLattice P τ := X.u_lattice τ ▸ hl
  have hdual : (d : ℝ)⁻¹ • l ∈ rmDualLattice P e (r * r * n) τ :=
    inv_nat_smul_mem_rmDualLattice_of_dvd P he hd hdN τ hl'
  obtain ⟨ω, hω⟩ := exists_rmLevelLift_sub_mem P he hN0 τ hdual
  refine ⟨ω, ?_⟩
  exact sub_eq_zero.mp (by rw [← map_sub, ← (X.u τ).eq_zero_iff, X.u_lattice τ]; exact hω)

end RMLevelTorsionBridge

section RMPolarizedRigidity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

/-- Polarized rigidity for `X.fiber (X.ηU τ)` assuming only `r`-torsion fixing and preservation
of a positive power of `(X.fiberBundle (X.ηU τ)).picClass`. -/
theorem rm_aut_eq_id_of_picPow_and_rTorsion (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) {j : X.fiber (X.ηU τ) ⟶ X.fiber (X.ηU τ)} [IsAdditive j]
    {K : ℕ} (hK : 0 < K)
    (h_pic : K • (X.fiberBundle (X.ηU τ)).picClass.pull j.left =
      K • (X.fiberBundle (X.ηU τ)).picClass)
    (h_tors : ∀ l ∈ (X.u τ).lattice,
      (X.u τ).expMap ((r : ℝ)⁻¹ • l) ≫ j = (X.u τ).expMap ((r : ℝ)⁻¹ • l)) :
    j = 𝟙 (X.fiber (X.ηU τ)) := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have : IsPosRiemann (rmAutomorphyForm e (r * r * n) τ) :=
    rmAutomorphyForm_isPosRiemann he.2.1 hN0 τ
  exact uniformisation_aut_eq_id_of_picPow_and_torsion (X.u τ) (X.u_theta τ) hK h_pic hr hr1 h_tors

/-- Polarized rigidity for `X.fiber (X.ηU τ)` assuming fixing of the base level-`r * r * n`
torsion points `(X.u τ).expMap (rmLevelLift P e (r * r * n) τ ω)`. -/
theorem rm_aut_eq_id_of_picPow_and_baseLevel (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) {j : X.fiber (X.ηU τ) ⟶ X.fiber (X.ηU τ)} [IsAdditive j]
    {K : ℕ} (hK : 0 < K)
    (h_pic : K • (X.fiberBundle (X.ηU τ)).picClass.pull j.left =
      K • (X.fiberBundle (X.ηU τ)).picClass)
    (h_sec : ∀ ω : RMLevelIndex P e (r * r * n),
      (X.u τ).expMap (rmLevelLift P e (r * r * n) τ ω) ≫ j =
        (X.u τ).expMap (rmLevelLift P e (r * r * n) τ ω)) :
    j = 𝟙 (X.fiber (X.ηU τ)) := by
  refine rm_aut_eq_id_of_picPow_and_rTorsion X τ hK h_pic fun l hl ↦ ?_
  have hr_dvd : r ∣ r * r * n := ⟨r * n, by ring⟩
  obtain ⟨ω, hω⟩ := rm_expMap_inv_smul_eq_rmLevelLift_base X τ hr.pos.ne' hr_dvd hl
  rw [← hω]
  exact h_sec ω

/-- **Polarized Rigidity for RM Abelian Fibers over `ℂ`**:
any additive endomorphism `j : X.fiber (X.ηU τ) ⟶ X.fiber (X.ηU τ)` preserving a positive power
of `(X.fiberBundle (X.ηU τ)).picClass` (`K • j^* [N] = K • [N]`, `0 < K`) and fixing every level
section `X.fiberSections (X.ηU τ) ω` equals `𝟙 (X.fiber (X.ηU τ))`. -/
theorem rm_aut_eq_id_of_picPow_and_level (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) {j : X.fiber (X.ηU τ) ⟶ X.fiber (X.ηU τ)} [IsAdditive j]
    {K : ℕ} (hK : 0 < K)
    (h_pic : K • (X.fiberBundle (X.ηU τ)).picClass.pull j.left =
      K • (X.fiberBundle (X.ηU τ)).picClass)
    (h_sec : ∀ ω : RMLevelIndex P e (r ^ i * (r * r * n)),
      X.fiberSections (X.ηU τ) ω ≫ j = X.fiberSections (X.ηU τ) ω) :
    j = 𝟙 (X.fiber (X.ηU τ)) := by
  refine rm_aut_eq_id_of_picPow_and_baseLevel X τ hK h_pic fun ω ↦ ?_
  obtain ⟨ω', hω'⟩ := rm_expMap_rmLevelLift_base_eq_fiberSection X τ ω
  rw [← hω']
  exact h_sec ω'

/-- Isomorphism uniqueness assuming `[IsAdditive (f₁.inv ≫ f₂.hom)]` (does not require an
`AddObj` instance on the source `B`). -/
theorem rm_iso_unique_of_picPow_and_level_of_comp_add (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) {B : Over (Spec (CommRingCat.of ℂ))}
    (f₁ f₂ : B ≅ X.fiber (X.ηU τ)) [IsAdditive (f₁.inv ≫ f₂.hom)]
    {K : ℕ} (hK : 0 < K)
    (h_pic : K • (X.fiberBundle (X.ηU τ)).picClass.pull f₁.hom.left =
      K • (X.fiberBundle (X.ηU τ)).picClass.pull f₂.hom.left)
    {ι_pt : Type*} (pts : ι_pt → (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ B))
    (h_agree : ∀ a : ι_pt, pts a ≫ f₁.hom = pts a ≫ f₂.hom)
    (h_cover : ∀ ω : RMLevelIndex P e (r * r * n),
      ∃ a : ι_pt, pts a ≫ f₁.hom = (X.u τ).expMap (rmLevelLift P e (r * r * n) τ ω)) :
    f₁ = f₂ := by
  let j : X.fiber (X.ηU τ) ⟶ X.fiber (X.ηU τ) := f₁.inv ≫ f₂.hom
  have hj_pic : K • (X.fiberBundle (X.ηU τ)).picClass.pull j.left =
      K • (X.fiberBundle (X.ηU τ)).picClass := by
    have hpull := congrArg (Pic.pull f₁.inv.left) h_pic
    simp only [map_nsmul, ← Pic.pull_comp] at hpull
    have h1 : f₁.inv.left ≫ f₁.hom.left = 𝟙 (X.fiber (X.ηU τ)).left := by
      rw [← Over.comp_left, f₁.inv_hom_id]; rfl
    rw [h1, Pic.pull_id] at hpull
    exact hpull.symm
  have hj_sec : ∀ ω : RMLevelIndex P e (r * r * n),
      (X.u τ).expMap (rmLevelLift P e (r * r * n) τ ω) ≫ j =
        (X.u τ).expMap (rmLevelLift P e (r * r * n) τ ω) := fun ω ↦ by
    obtain ⟨a, ha⟩ := h_cover ω
    rw [← ha, Category.assoc, ← Category.assoc f₁.hom f₁.inv, f₁.hom_inv_id, Category.id_comp,
      h_agree a]
  have hj_id : f₁.inv ≫ f₂.hom = 𝟙 (X.fiber (X.ηU τ)) :=
    rm_aut_eq_id_of_picPow_and_baseLevel X τ hK hj_pic hj_sec
  apply Iso.ext
  calc f₁.hom = f₁.hom ≫ 𝟙 (X.fiber (X.ηU τ)) := (Category.comp_id _).symm
    _ = f₁.hom ≫ (f₁.inv ≫ f₂.hom) := by rw [hj_id]
    _ = (f₁.hom ≫ f₁.inv) ≫ f₂.hom := (Category.assoc _ _ _).symm
    _ = f₂.hom := by rw [f₁.hom_inv_id, Category.id_comp]

/-- **Isomorphism Uniqueness for RM Abelian Fibers over `ℂ`**:
given two additive `Spec ℂ`-isomorphisms `f₁, f₂ : B ≅ X.fiber (X.ηU τ)` agreeing on a family of
points mapping onto all `r * r * n`-torsion of `X.fiber (X.ηU τ)` and satisfying
`K • f₁^* [N] = K • f₂^* [N]` (`0 < K`), we have `f₁ = f₂`. -/
theorem rm_iso_unique_of_picPow_and_level (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) {B : Over (Spec (CommRingCat.of ℂ))} [AddObj B]
    (f₁ f₂ : B ≅ X.fiber (X.ηU τ)) [IsAdditive f₁.hom] [IsAdditive f₂.hom]
    {K : ℕ} (hK : 0 < K)
    (h_pic : K • (X.fiberBundle (X.ηU τ)).picClass.pull f₁.hom.left =
      K • (X.fiberBundle (X.ηU τ)).picClass.pull f₂.hom.left)
    {ι_pt : Type*} (pts : ι_pt → (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ B))
    (h_agree : ∀ a : ι_pt, pts a ≫ f₁.hom = pts a ≫ f₂.hom)
    (h_cover : ∀ ω : RMLevelIndex P e (r * r * n),
      ∃ a : ι_pt, pts a ≫ f₁.hom = (X.u τ).expMap (rmLevelLift P e (r * r * n) τ ω)) :
    f₁ = f₂ := by
  have : IsAdditive f₁.inv := isAdditive_iso_inv f₁
  have : IsAdditive (f₁.inv ≫ f₂.hom) := isAdditive_comp f₁.inv f₂.hom
  exact rm_iso_unique_of_picPow_and_level_of_comp_add X τ f₁ f₂ hK h_pic pts h_agree h_cover

/-- Convenience form of `rm_iso_unique_of_picPow_and_level` when `f₁, f₂` map a full level-section
family `s : RMLevelIndex P e (r ^ i * (r * r * n)) → (𝟙_ _ ⟶ B)` onto
`X.fiberSections (X.ηU τ)`. -/
theorem rm_iso_unique_of_picPow_and_fiberSections (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) {B : Over (Spec (CommRingCat.of ℂ))} [AddObj B]
    (f₁ f₂ : B ≅ X.fiber (X.ηU τ)) [IsAdditive f₁.hom] [IsAdditive f₂.hom]
    {K : ℕ} (hK : 0 < K)
    (h_pic : K • (X.fiberBundle (X.ηU τ)).picClass.pull f₁.hom.left =
      K • (X.fiberBundle (X.ηU τ)).picClass.pull f₂.hom.left)
    (s : RMLevelIndex P e (r ^ i * (r * r * n)) → (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ B))
    (hs₁ : ∀ ω, s ω ≫ f₁.hom = X.fiberSections (X.ηU τ) ω)
    (hs₂ : ∀ ω, s ω ≫ f₂.hom = X.fiberSections (X.ηU τ) ω) :
    f₁ = f₂ := by
  refine rm_iso_unique_of_picPow_and_level X τ f₁ f₂ hK h_pic s
    (fun ω ↦ (hs₁ ω).trans (hs₂ ω).symm) fun ω ↦ ?_
  obtain ⟨ω', hω'⟩ := rm_expMap_rmLevelLift_base_eq_fiberSection X τ ω
  exact ⟨ω', (hs₁ ω').trans hω'⟩

end RMPolarizedRigidity

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
