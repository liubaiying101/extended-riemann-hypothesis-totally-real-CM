module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ProjectiveQuotientBaseChange
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.FiberOrbits
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.Artinian.Ring
public import TauCeti.RingTheory.AdicCompletion.CofinalLimit
public import TauCeti.RingTheory.AdicCompletion.Coprime
public import TauCeti.RingTheory.AdicCompletion.Extended
public import TauCeti.RingTheory.AdicCompletion.Localization
public import TauCeti.RingTheory.Ideal.Quotient.Semilocal
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Finite Fiber and Semilocal Nilpotency Over Quotient Points

For any `L : S7LevelCoverInput p F 𝔫`, `Q : S7QuotientProjModel L`, and point
`y : quotient L.σY'` lying in an affine open `V ∋ y` with `W := projection L.σY' Q.hσ ⁻¹ᵁ V`:
1. `finite_projFiber`: `ProjFiber L Q y := { z : L.Y' // π z = y }` is finite.
2. `projFiberEquivMaximalSpectrum`: `ProjFiber L Q y` bijects with `MaximalSpectrum S_y` for
   `S_y := Localization (Algebra.algebraMapSubmonoid Γ(L.Y', W) (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl)`.
3. `finite_maximalSpectrum_and_pow_le`: `MaximalSpectrum S_y` is finite and
   `(⨅ M : MaximalSpectrum S_y, M.asIdeal) ^ k ≤ (maximalIdeal R_y).map (algebraMap R_y S_y)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Opposite TauCeti
  TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman.ConstTerm
open scoped nonZeroDivisors NumberField TensorProduct Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section RingFiberLoc

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

lemma exists_isAffineOpen_mem (Y : Scheme.{0}) (y : Y) :
    ∃ V : Y.Opens, y ∈ V ∧ IsAffineOpen V := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open trivial (⊤ : Y.Opens).isOpen
  exact ⟨V, hyV, hV⟩

lemma isLocallyNoetherian_quotient_base (L : S7LevelCoverInput p F 𝔫) (Q : S7QuotientProjModel L) :
    IsLocallyNoetherian (quotient L.σY') :=
  haveI : IsProper Q.sBase := Q.instProperBase
  LocallyOfFiniteType.isLocallyNoetherian Q.sBase

lemma finite_app_of_isFinite {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    (V : Y.Opens) (hV : IsAffineOpen V) :
    (f.app V).hom.Finite := by
  have : IsAffine V.toScheme := hV
  have : IsFinite (f ∣_ V) := inferInstance
  have hfin : (f ∣_ V).appTop.hom.Finite := Scheme.Hom.finite_appTop (f ∣_ V)
  have htop : V.topIso.inv ≫ (f ∣_ V).appTop ≫ (f ⁻¹ᵁ V).topIso.hom = f.app V := by
    rw [morphismRestrict_appTop, Scheme.Opens.topIso_inv, Scheme.Opens.topIso_hom]
    have hnat := f.naturality (eqToHom V.ι_image_top : V.ι ''ᵁ ⊤ ⟶ V).op
    erw [Category.assoc (f.app (V.ι ''ᵁ ⊤)), ← Category.assoc (Y.presheaf.map _), hnat,
      Category.assoc, ← X.presheaf.map_comp, ← X.presheaf.map_comp]
    have hid : ∀ α : op (f ⁻¹ᵁ V) ⟶ op (f ⁻¹ᵁ V), X.presheaf.map α = 𝟙 _ := fun α ↦ by
      rw [Subsingleton.elim α (𝟙 _), X.presheaf.map_id]
    erw [hid, Category.comp_id]
  have hfinite_of_surj : ∀ {R T : CommRingCat} (g : R ⟶ T), Function.Surjective g → g.hom.Finite := by
    intro R T g hg
    let : Algebra R T := g.hom.toAlgebra
    exact RingHom.finite_algebraMap.mpr
      (Module.Finite.of_surjective (Algebra.ofId R T).toLinearMap hg)
  rw [← htop, CommRingCat.hom_comp, CommRingCat.hom_comp]
  exact ((hfinite_of_surj _ (ConcreteCategory.bijective_of_isIso (f ⁻¹ᵁ V).topIso.hom).2).comp
    hfin).comp (hfinite_of_surj _ (ConcreteCategory.bijective_of_isIso V.topIso.inv).2)

/-- Fiber point type over `y : quotient L.σY'`. -/
abbrev ProjFiber (L : S7LevelCoverInput p F 𝔫) (Q : S7QuotientProjModel L)
    (y : quotient L.σY') : Type :=
  { z : L.Y' // projection L.σY' Q.hσ z = y }

lemma projFiber_mem_preimage {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    {V : (quotient L.σY').Opens} {y : quotient L.σY'} (hyV : y ∈ V) (z : ProjFiber L Q y) :
    z.1 ∈ projection L.σY' Q.hσ ⁻¹ᵁ V := by
  change projection L.σY' Q.hσ z.1 ∈ V
  rw [z.2]; exact hyV

section FiberAnalysis

variable {L : S7LevelCoverInput p F 𝔫}

lemma isAffineOpen_preimage_proj (Q : S7QuotientProjModel L) {V : (quotient L.σY').Opens}
    (hV : IsAffineOpen V) :
    IsAffineOpen (projection L.σY' Q.hσ ⁻¹ᵁ V) :=
  haveI : IsFinite (projection L.σY' Q.hσ) := Q.instFiniteProj
  hV.preimage (projection L.σY' Q.hσ)

/-- Base `R_y := O_{Y_base, y}` algebra structure on `S_y := Localization (algebraMapSubmonoid S 𝔭')`
matching `R_y ≃ₐ[A] Localization 𝔭'`. -/
def stalkToLocFiberHom (Q : S7QuotientProjModel L) {V : (quotient L.σY').Opens}
    (hV : IsAffineOpen V) {y : quotient L.σY'} (hyV : y ∈ V) :
    (quotient L.σY').presheaf.stalk y →+*
      letI := ((projection L.σY' Q.hσ).app V).hom.toAlgebra
      Localization (Algebra.algebraMapSubmonoid
        Γ(L.Y', projection L.σY' Q.hσ ⁻¹ᵁ V) (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl) :=
  let π := projection L.σY' Q.hσ
  let : Algebra Γ(quotient L.σY', V) Γ(L.Y', π ⁻¹ᵁ V) := (π.app V).hom.toAlgebra
  let 𝔭 := (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
  let : Algebra Γ(quotient L.σY', V) ((quotient L.σY').presheaf.stalk y) :=
    (quotient L.σY').presheaf.algebra_section_stalk ⟨y, hyV⟩
  let : IsLocalization.AtPrime ((quotient L.σY').presheaf.stalk y) 𝔭 :=
    hV.isLocalization_stalk ⟨y, hyV⟩
  let eLoc := IsLocalization.algEquiv 𝔭.primeCompl
    ((quotient L.σY').presheaf.stalk y) (Localization 𝔭.primeCompl)
  (algebraMap (Localization 𝔭.primeCompl)
    (Localization (Algebra.algebraMapSubmonoid Γ(L.Y', π ⁻¹ᵁ V) 𝔭.primeCompl))).comp eLoc.toRingHom

lemma stalkToLocFiberHom_comp_algebraMap (Q : S7QuotientProjModel L) {V : (quotient L.σY').Opens}
    (hV : IsAffineOpen V) {y : quotient L.σY'} (hyV : y ∈ V) :
    let π := projection L.σY' Q.hσ
    letI : Algebra Γ(quotient L.σY', V) Γ(L.Y', π ⁻¹ᵁ V) := (π.app V).hom.toAlgebra
    letI : Algebra Γ(quotient L.σY', V) ((quotient L.σY').presheaf.stalk y) :=
      (quotient L.σY').presheaf.algebra_section_stalk ⟨y, hyV⟩
    (stalkToLocFiberHom Q hV hyV).comp (algebraMap Γ(quotient L.σY', V) _) =
      algebraMap Γ(quotient L.σY', V)
        (Localization (Algebra.algebraMapSubmonoid Γ(L.Y', π ⁻¹ᵁ V)
          (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl)) := by
  let π := projection L.σY' Q.hσ
  let : Algebra Γ(quotient L.σY', V) Γ(L.Y', π ⁻¹ᵁ V) := (π.app V).hom.toAlgebra
  let 𝔭 := (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
  let : Algebra Γ(quotient L.σY', V) ((quotient L.σY').presheaf.stalk y) :=
    (quotient L.σY').presheaf.algebra_section_stalk ⟨y, hyV⟩
  let : IsLocalization.AtPrime ((quotient L.σY').presheaf.stalk y) 𝔭 :=
    hV.isLocalization_stalk ⟨y, hyV⟩
  apply RingHom.ext; intro a
  simp only [stalkToLocFiberHom, RingHom.comp_apply]
  change algebraMap (Localization 𝔭.primeCompl) _
      ((IsLocalization.algEquiv 𝔭.primeCompl ((quotient L.σY').presheaf.stalk y)
          (Localization 𝔭.primeCompl))
        (algebraMap Γ(quotient L.σY', V) _ a)) = _
  rw [AlgEquiv.commutes]
  exact (IsScalarTower.algebraMap_apply Γ(quotient L.σY', V) (Localization 𝔭.primeCompl) _ a).symm

/-- `R_y ⊗[A] S ≃ₐ[R_y] S_y`. -/
def stalkTensorBaseAlgEquiv (Q : S7QuotientProjModel L) {V : (quotient L.σY').Opens}
    (hV : IsAffineOpen V) {y : quotient L.σY'} (hyV : y ∈ V) :
    let π := projection L.σY' Q.hσ
    letI : Algebra Γ(quotient L.σY', V) Γ(L.Y', π ⁻¹ᵁ V) := (π.app V).hom.toAlgebra
    let R_y := (quotient L.σY').presheaf.stalk y
    letI : Algebra Γ(quotient L.σY', V) R_y :=
      (quotient L.σY').presheaf.algebra_section_stalk ⟨y, hyV⟩
    let S_y := Localization (Algebra.algebraMapSubmonoid Γ(L.Y', π ⁻¹ᵁ V)
      (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl)
    letI : Algebra R_y S_y := (stalkToLocFiberHom Q hV hyV).toAlgebra
    R_y ⊗[Γ(quotient L.σY', V)] Γ(L.Y', π ⁻¹ᵁ V) ≃ₐ[R_y] S_y :=
  let π := projection L.σY' Q.hσ
  let A := Γ(quotient L.σY', V)
  let S := Γ(L.Y', π ⁻¹ᵁ V)
  letI : Algebra A S := (π.app V).hom.toAlgebra
  let 𝔭 := (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
  let R_y := (quotient L.σY').presheaf.stalk y
  letI : Algebra A R_y := (quotient L.σY').presheaf.algebra_section_stalk ⟨y, hyV⟩
  letI : IsLocalization.AtPrime R_y 𝔭 := hV.isLocalization_stalk ⟨y, hyV⟩
  let eLoc : R_y ≃ₐ[A] Localization 𝔭.primeCompl :=
    IsLocalization.algEquiv 𝔭.primeCompl R_y (Localization 𝔭.primeCompl)
  let S_y := Localization (Algebra.algebraMapSubmonoid S 𝔭.primeCompl)
  letI : Algebra R_y S_y := (stalkToLocFiberHom Q hV hyV).toAlgebra
  let e1 := Algebra.TensorProduct.congr eLoc (AlgEquiv.refl : S ≃ₐ[A] S)
  let e2 := Localization.tensorRightAlgEquiv 𝔭.primeCompl S
  { e1.toRingEquiv.trans e2.toRingEquiv with
    commutes' := fun r ↦ by
      change e2 (eLoc r ⊗ₜ[A] 1) = algebraMap R_y S_y r
      rw [Localization.tensorRightAlgEquiv_apply_tmul_one]; rfl }

lemma fiber_prime_comap_eq (Q : S7QuotientProjModel L) {V : (quotient L.σY').Opens}
    (hV : IsAffineOpen V) {y : quotient L.σY'} (hyV : y ∈ V) (z : ProjFiber L Q y) :
    let π := projection L.σY' Q.hσ
    let W := π ⁻¹ᵁ V
    let hW : IsAffineOpen W := isAffineOpen_preimage_proj Q hV
    letI : Algebra Γ(quotient L.σY', V) Γ(L.Y', W) := (π.app V).hom.toAlgebra
    (hW.primeIdealOf ⟨z.1, projFiber_mem_preimage hyV z⟩).asIdeal.comap
        (algebraMap Γ(quotient L.σY', V) Γ(L.Y', W)) =
      (hV.primeIdealOf ⟨y, hyV⟩).asIdeal := by
  let π := projection L.σY' Q.hσ
  let W := π ⁻¹ᵁ V
  let hW : IsAffineOpen W := isAffineOpen_preimage_proj Q hV
  have h := IsAffineOpen.comap_primeIdealOf_appLE V hV W hW (le_refl W)
    (projFiber_mem_preimage hyV z)
  rw [show π.appLE V W (le_refl W) = π.app V from (Scheme.Hom.app_eq_appLE (f := π)).symm] at h
  change ((hW.primeIdealOf _).comap (π.app V).hom).asIdeal = _
  rw [congrArg PrimeSpectrum.asIdeal h]; congr 2; exact Subtype.ext z.2

/-- Prime-to-maximal correspondence between `ProjFiber L Q y` and `MaximalSpectrum S_y`. -/
def projFiberEquivMaximalSpectrum (Q : S7QuotientProjModel L) {V : (quotient L.σY').Opens}
    (hV : IsAffineOpen V) {y : quotient L.σY'} (hyV : y ∈ V) :
    let π := projection L.σY' Q.hσ
    letI : Algebra Γ(quotient L.σY', V) Γ(L.Y', π ⁻¹ᵁ V) := (π.app V).hom.toAlgebra
    ProjFiber L Q y ≃
      MaximalSpectrum (Localization (Algebra.algebraMapSubmonoid Γ(L.Y', π ⁻¹ᵁ V)
        (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl)) := by
  let π := projection L.σY' Q.hσ
  let W := π ⁻¹ᵁ V
  let hW : IsAffineOpen W := isAffineOpen_preimage_proj Q hV
  let A := Γ(quotient L.σY', V)
  let S := Γ(L.Y', W)
  letI : Algebra A S := (π.app V).hom.toAlgebra
  let 𝔭 := (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
  let R_y := (quotient L.σY').presheaf.stalk y
  letI : Algebra A R_y := (quotient L.σY').presheaf.algebra_section_stalk ⟨y, hyV⟩
  letI : IsLocalization.AtPrime R_y 𝔭 := hV.isLocalization_stalk ⟨y, hyV⟩
  let S_y := Localization (Algebra.algebraMapSubmonoid S 𝔭.primeCompl)
  letI : Algebra R_y S_y := (stalkToLocFiberHom Q hV hyV).toAlgebra
  haveI : IsScalarTower A R_y S_y := IsScalarTower.of_algebraMap_eq'
    (stalkToLocFiberHom_comp_algebraMap Q hV hyV).symm
  haveI : IsFinite π := Q.instFiniteProj
  haveI : Module.Finite A S := RingHom.finite_algebraMap.mp (finite_app_of_isFinite π V hV)
  haveI : Module.Finite R_y S_y :=
    Module.Finite.equiv (stalkTensorBaseAlgEquiv Q hV hyV).toLinearEquiv
  haveI : Algebra.IsIntegral R_y S_y := Algebra.IsIntegral.of_finite R_y S_y
  have hS_int : ∀ (M : Ideal S_y) [M.IsMaximal], M.comap (algebraMap R_y S_y) = maximalIdeal R_y :=
    fun M _ ↦ by
      have := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R_y S_y)
        (Algebra.isIntegral_def.mp ‹_›) (I := M)
      exact eq_maximalIdeal this
  have hdisj_z : ∀ z : ProjFiber L Q y, Disjoint (Algebra.algebraMapSubmonoid S 𝔭.primeCompl : Set S)
      (hW.primeIdealOf ⟨z.1, projFiber_mem_preimage hyV z⟩).asIdeal := fun z ↦ by
    rw [Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩ hs
    exact ha (by
      change a ∈ (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
      rw [← fiber_prime_comap_eq Q hV hyV z]
      exact Ideal.mem_comap.mpr hs)
  have hprime_map : ∀ z : ProjFiber L Q y,
      ((hW.primeIdealOf ⟨z.1, projFiber_mem_preimage hyV z⟩).asIdeal.map (algebraMap S S_y)).IsPrime :=
    fun z ↦ IsLocalization.isPrime_of_isPrime_disjoint (Algebra.algebraMapSubmonoid S 𝔭.primeCompl)
      S_y _ (hW.primeIdealOf _).isPrime (hdisj_z z)
  refine
    { toFun := fun z ↦
        let 𝔮 := hW.primeIdealOf ⟨z.1, projFiber_mem_preimage hyV z⟩
        haveI := hprime_map z
        have hcomap_Ry : (𝔮.asIdeal.map (algebraMap S S_y)).comap (algebraMap R_y S_y) =
            maximalIdeal R_y := by
          have hsub : ((𝔮.asIdeal.map (algebraMap S S_y)).comap (algebraMap R_y S_y)).comap
              (algebraMap A R_y) = 𝔭 := by
            rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq A R_y S_y,
              IsScalarTower.algebraMap_eq A S S_y, ← Ideal.comap_comap]
            change ((Ideal.map (algebraMap S S_y) 𝔮.asIdeal).under S).comap (algebraMap A S) = 𝔭
            rw [IsLocalization.under_map_of_isPrime_disjoint _ S_y 𝔮.isPrime (hdisj_z z),
              fiber_prime_comap_eq Q hV hyV z]
          have hu : ((𝔮.asIdeal.map (algebraMap S S_y)).comap (algebraMap R_y S_y)).under A = 𝔭 :=
            hsub
          exact (IsLocalization.map_under 𝔭.primeCompl R_y _).symm.trans
            (by rw [hu, IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭 R_y])
        ⟨𝔮.asIdeal.map (algebraMap S S_y),
          Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap R_y S_y)
            (Algebra.isIntegral_def.mp ‹_›) _
            (hcomap_Ry ▸ maximalIdeal.isMaximal R_y)⟩
      invFun := fun M ↦
        let 𝔮 : PrimeSpectrum S := ⟨M.asIdeal.comap (algebraMap S S_y), Ideal.IsPrime.comap _⟩
        have hcomap : 𝔮.asIdeal.comap (algebraMap A S) = 𝔭 := by
          change (M.asIdeal.comap (algebraMap S S_y)).comap (algebraMap A S) = 𝔭
          rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq A S S_y,
            IsScalarTower.algebraMap_eq A R_y S_y, ← Ideal.comap_comap, hS_int M.asIdeal]
          exact IsLocalization.AtPrime.under_maximalIdeal R_y 𝔭
        ⟨hW.fromSpec 𝔮, by
          have h1 : π (hW.fromSpec 𝔮) = (hW.fromSpec ≫ π) 𝔮 := rfl
          rw [h1, ← IsAffineOpen.SpecMap_appLE_fromSpec π hV hW (le_refl W)]
          change hV.fromSpec (PrimeSpectrum.comap (π.appLE V W (le_refl W)).hom 𝔮) = y
          rw [← Scheme.Hom.app_eq_appLE (f := π),
            show 𝔮.comap (π.app V).hom = hV.primeIdealOf ⟨y, hyV⟩ from PrimeSpectrum.ext hcomap,
            hV.fromSpec_primeIdealOf]⟩
      left_inv := fun z ↦ Subtype.ext <| by
        have := hprime_map z
        have hq : (⟨Ideal.comap (algebraMap S S_y) (Ideal.map (algebraMap S S_y)
              (hW.primeIdealOf ⟨z.1, projFiber_mem_preimage hyV z⟩).asIdeal),
            Ideal.IsPrime.comap _⟩ : PrimeSpectrum S) =
            hW.primeIdealOf ⟨z.1, projFiber_mem_preimage hyV z⟩ :=
          PrimeSpectrum.ext (IsLocalization.under_map_of_isPrime_disjoint _ S_y
            (hW.primeIdealOf _).isPrime (hdisj_z z))
        dsimp only; rw [hq, hW.fromSpec_primeIdealOf]
      right_inv := fun M ↦ MaximalSpectrum.ext <| by
        dsimp only
        let 𝔮 : PrimeSpectrum S := ⟨M.asIdeal.comap (algebraMap S S_y), Ideal.IsPrime.comap _⟩
        have hzW : hW.fromSpec 𝔮 ∈ W := hW.range_fromSpec.le ⟨_, rfl⟩
        have hpi : hW.primeIdealOf ⟨hW.fromSpec 𝔮, hzW⟩ = 𝔮 := by
          dsimp only [IsAffineOpen.primeIdealOf, IsAffineOpen.fromSpec]
          exact congrArg (fun φ : Spec Γ(L.Y', W) ⟶ Spec Γ(L.Y', W) ↦ φ 𝔮) hW.isoSpec.inv_hom_id
        rw [hpi]
        exact IsLocalization.map_under (Algebra.algebraMapSubmonoid S 𝔭.primeCompl) S_y M.asIdeal }

lemma finite_maximalSpectrum_and_pow_le (Q : S7QuotientProjModel L) {V : (quotient L.σY').Opens}
    (hV : IsAffineOpen V) {y : quotient L.σY'} (hyV : y ∈ V) :
    let π := projection L.σY' Q.hσ
    letI : Algebra Γ(quotient L.σY', V) Γ(L.Y', π ⁻¹ᵁ V) := (π.app V).hom.toAlgebra
    let 𝔭 := (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
    let R_y := (quotient L.σY').presheaf.stalk y
    let S_y := Localization (Algebra.algebraMapSubmonoid Γ(L.Y', π ⁻¹ᵁ V) 𝔭.primeCompl)
    letI : Algebra R_y S_y := (stalkToLocFiberHom Q hV hyV).toAlgebra
    Finite (MaximalSpectrum S_y) ∧
      ∃ k : ℕ, (⨅ M : MaximalSpectrum S_y, M.asIdeal) ^ k ≤
        (maximalIdeal R_y).map (algebraMap R_y S_y) := by
  let π := projection L.σY' Q.hσ
  let A := Γ(quotient L.σY', V)
  let S := Γ(L.Y', π ⁻¹ᵁ V)
  let : Algebra A S := (π.app V).hom.toAlgebra
  let 𝔭 := (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
  let R_y := (quotient L.σY').presheaf.stalk y
  let : Algebra A R_y := (quotient L.σY').presheaf.algebra_section_stalk ⟨y, hyV⟩
  let : IsLocalization.AtPrime R_y 𝔭 := hV.isLocalization_stalk ⟨y, hyV⟩
  let S_y := Localization (Algebra.algebraMapSubmonoid S 𝔭.primeCompl)
  let : Algebra R_y S_y := (stalkToLocFiberHom Q hV hyV).toAlgebra
  have : IsFinite π := Q.instFiniteProj
  have : Module.Finite A S := RingHom.finite_algebraMap.mp (finite_app_of_isFinite π V hV)
  have : Module.Finite R_y S_y :=
    Module.Finite.equiv (stalkTensorBaseAlgEquiv Q hV hyV).toLinearEquiv
  have : Algebra.IsIntegral R_y S_y := Algebra.IsIntegral.of_finite R_y S_y
  let I₀ : Ideal S_y := (maximalIdeal R_y).map (algebraMap R_y S_y)
  let Q₀ := S_y ⧸ I₀
  let κ := R_y ⧸ maximalIdeal R_y
  let : Algebra κ Q₀ :=
    (Ideal.quotientMap I₀ (algebraMap R_y S_y) Ideal.le_comap_map).toAlgebra
  have : IsScalarTower R_y κ Q₀ := IsScalarTower.of_algebraMap_eq' <| by ext r; rfl
  have : Module.Finite R_y Q₀ := Module.Finite.of_surjective
    (IsScalarTower.toAlgHom R_y S_y Q₀).toLinearMap Ideal.Quotient.mk_surjective
  have : Module.Finite κ Q₀ := Module.Finite.of_restrictScalars_finite R_y κ Q₀
  let : Field κ := Ideal.Quotient.field (maximalIdeal R_y)
  have : IsArtinianRing Q₀ := IsArtinianRing.of_finite κ Q₀
  have : Finite (MaximalSpectrum Q₀) :=
    Set.finite_univ_iff.mp ((IsArtinianRing.setOfPred_isMaximal_finite Q₀).preimage
      (f := MaximalSpectrum.asIdeal) (fun _ _ _ _ h ↦ MaximalSpectrum.ext h)
      |>.subset fun M _ ↦ M.isMaximal)
  have hI₀_le : ∀ M : MaximalSpectrum S_y, I₀ ≤ M.asIdeal := fun M ↦ by
    have := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R_y S_y)
      (Algebra.isIntegral_def.mp ‹_›) (I := M.asIdeal)
    exact Ideal.map_le_iff_le_comap.mpr (eq_maximalIdeal this).ge
  refine ⟨Set.finite_univ_iff.mp ((Ideal.finite_setOfPred_isMaximal_and_le I₀).preimage
    (f := MaximalSpectrum.asIdeal) (fun _ _ _ _ h ↦ MaximalSpectrum.ext h)
    |>.subset (fun M _ ↦ ⟨M.isMaximal, hI₀_le M⟩)), ?_⟩
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson (R := Q₀)
  refine ⟨k, fun x hx ↦ ?_⟩
  have hjac : (⨅ M : MaximalSpectrum S_y, M.asIdeal).map (Ideal.Quotient.mk I₀) ≤
      Ideal.jacobson (⊥ : Ideal Q₀) := by
    change _ ≤ sInf { J : Ideal Q₀ | (⊥ : Ideal Q₀) ≤ J ∧ J.IsMaximal }
    refine le_sInf fun N ⟨_, hN⟩ ↦ Ideal.map_le_iff_le_comap.mpr ?_
    have : (N.comap (Ideal.Quotient.mk I₀)).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    exact iInf_le (fun M : MaximalSpectrum S_y ↦ M.asIdeal) ⟨_, this⟩
  have hpow := Ideal.pow_right_mono hjac k
  rw [← Ideal.map_pow, Ideal.jacobson_bot, hk] at hpow
  exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp (hpow (Ideal.mem_map_of_mem _ hx)))

/-- Finiteness of the fiber `{ z : L.Y' // projection L.σY' Q.hσ z = y }` over any point `y`. -/
theorem finite_projFiber (L : S7LevelCoverInput p F 𝔫) (Q : S7QuotientProjModel L)
    (y : quotient L.σY') : Finite (ProjFiber L Q y) := by
  obtain ⟨V, hyV, hV⟩ := exists_isAffineOpen_mem (quotient L.σY') y
  have := (finite_maximalSpectrum_and_pow_le Q hV hyV).1
  exact Finite.of_equiv _ (projFiberEquivMaximalSpectrum Q hV hyV).symm

def adicMapOfComap {R S : Type} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S)
    (f : R →+* S) (hf : I ≤ J.comap f) :
    AdicCompletion I R →+* AdicCompletion J S :=
  letI : Algebra R S := f.toAlgebra
  (AdicCompletion.ofPowLe (I := I.map f) (J := J)
    ⟨1, by simpa using Ideal.map_le_iff_le_comap.mpr hf⟩).toRingHom.comp
    (AdicCompletion.mapₐ (Algebra.ofId R S) Ideal.le_comap_map).toRingHom

lemma adicMapOfComap_of {R S : Type} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S)
    (f : R →+* S) (hf : I ≤ J.comap f) (r : R) :
    adicMapOfComap I J f hf (AdicCompletion.of I R r) = AdicCompletion.of J S (f r) := by
  let : Algebra R S := f.toAlgebra
  change AdicCompletion.ofPowLe _ (AdicCompletion.mapₐ (Algebra.ofId R S) _
    (AdicCompletion.of I R r)) = _
  erw [AdicCompletion.mapₐ_of, AdicCompletion.ofPowLe_of]; rfl

lemma stalkMap_maximalIdeal_le (Q : S7QuotientProjModel L) {y : quotient L.σY'}
    (z : ProjFiber L Q y) :
    maximalIdeal ((quotient L.σY').presheaf.stalk y) ≤
      (maximalIdeal (L.Y'.presheaf.stalk z.1)).comap
        (eqToHom (congrArg (quotient L.σY').presheaf.stalk z.2.symm) ≫
          (projection L.σY' Q.hσ).stalkMap z.1).hom := fun a ha ↦ by
  rcases z with ⟨z, rfl⟩
  change (projection L.σY' Q.hσ).stalkMap z a ∈ maximalIdeal (L.Y'.presheaf.stalk z)
  rw [mem_maximalIdeal, mem_nonunits_iff]
  exact fun hu ↦ (mem_maximalIdeal a).mp ha
    (isUnit_of_map_unit ((projection L.σY' Q.hσ).stalkMap z).hom a hu)

end FiberAnalysis

end RingFiberLoc

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
