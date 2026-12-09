module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
public import TauCeti.Algebra.Module.Torsion.TateModule
import Lib.Adelic.Adeles.Basic
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.FiniteEtale.Splitting

/-!
# Tate modules of the generic fibre of the RM family along a generic arc

For `γ : RMGenericArc X z₀` this file defines the points `rmAbVarPoints γ` of `γ.abelianVariety` over
`AlgebraicClosure γ.E` with their `𝓞 F`- and Galois actions, the Tate modules `rmTateModule`,
`rmRatTateModule` and the representation `rmGaloisRep`. Comparing with the complex uniformisation
`X.u X.τ₀` (`rmComplexCmp`), it proves that `T_ℓ` is free of rank `2 [F : ℚ]` over `ℤ_[ℓ]`, that `V_ℓ` is
free of rank two over `ℚ_[ℓ] ⊗ F`, that `rmGaloisRep` is continuous, and that it is trivial modulo `ℓ ^ 2`
for `ℓ ∣ r`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety New.Variety.ThetaNull Lib.HilbertModularForms.Geometry.Engine
open TauCeti (TateModule TateModuleLevel)
open TauCeti.TateModule (proj proj_map proj_eq_zero_iff proj_surjective mapLinearMap mapLinearMap_apply
  levelMap_apply)
open TauCeti.HilbertModular
open scoped nonZeroDivisors NumberField CategoryTheory.Obj TensorProduct Pointwise
  TauCeti.AlgebraicGeometry.AbelianVariety.Hom

attribute [local instance] CategoryTheory.Hom.monoid CategoryTheory.Hom.group CategoryTheory.Hom.commGroup

namespace Lib.NumberTheory.SemistableReduction

/-- A finite étale scheme over a field `E` splits over a finite Galois extension `L`: every point with values in a field `Ω ⊇ L` comes from an `L`-point. -/
theorem exists_factor_of_isFinite_of_etale {E : Type} [Field E] {K : Scheme.{0}} (q : K ⟶ Spec (.of E)) [IsFinite q] [Etale q] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra E L) (_ : Module.Finite E L) (_ : IsGalois E L), ∀ (Ω : Type) [Field Ω] (j : L →+* Ω) (t : Spec (.of Ω) ⟶ K), t ≫ q = Spec.map (CommRingCat.ofHom (j.comp (algebraMap E L))) →
        ∃ s : Spec (.of L) ⟶ K, s ≫ q = Spec.map (CommRingCat.ofHom (algebraMap E L)) ∧ Spec.map (CommRingCat.ofHom j) ≫ s = t := by
  obtain ⟨L, _, _, _, _, n, -, ⟨iso⟩⟩ := Scheme.Hom.exists_split_of_isFinite_of_etale q; refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, fun Ω _ j t ht ↦ ?_⟩
  let t' : Spec (.of Ω) ⟶ pullback q (Spec.algebraMap E L) := pullback.lift t (Spec.map (CommRingCat.ofHom j)) (by rw [ht, CommRingCat.ofHom_comp, Spec.map_comp]); let ψ : (Fin n → L) →+* Ω := (Spec.preimage (t' ≫ iso.hom.left)).hom
  have hψ : Spec.map (CommRingCat.ofHom ψ) = t' ≫ iso.hom.left := Spec.map_preimage _; have hw : iso.hom.left ≫ Spec.algebraMap L (Fin n → L) = pullback.snd q (Spec.algebraMap E L) := Over.w iso.hom
  have hwi : iso.inv.left ≫ pullback.snd q (Spec.algebraMap E L) = Spec.algebraMap L (Fin n → L) := Over.w iso.inv; have hψj : ψ.comp (algebraMap L (Fin n → L)) = j := by
    have : Spec.map (CommRingCat.ofHom (ψ.comp (algebraMap L (Fin n → L)))) = Spec.map (CommRingCat.ofHom j) := by rw [CommRingCat.ofHom_comp, Spec.map_comp, hψ, Category.assoc, hw, pullback.lift_snd]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  have hid (k : Fin n) : ψ (Pi.single k 1) = 0 ∨ ψ (Pi.single k 1) = 1 := IsIdempotentElem.iff_eq_zero_or_one.mp (by rw [IsIdempotentElem, ← map_mul, ← Pi.single_mul, mul_one]); obtain ⟨k, hk⟩ : ∃ k, ψ (Pi.single k 1) = 1 := by
    by_contra h; push Not at h; have : ψ 1 = 0 := by rw [← Finset.univ_sum_single (1 : Fin n → L), map_sum]; exact Finset.sum_eq_zero fun k _ ↦ by simpa using (hid k).resolve_right (h k)
    exact one_ne_zero ((map_one ψ).symm.trans this)
  have hev : ψ = j.comp (Pi.evalRingHom (fun _ ↦ L) k) := RingHom.ext fun f ↦ by
    have hf : f * Pi.single k 1 = algebraMap L (Fin n → L) (f k) * Pi.single k 1 := by ext l; by_cases hl : l = k <;> simp [hl]
    exact (by rw [map_mul, hk, mul_one] : ψ f = ψ (f * Pi.single k 1)).trans (by rw [hf, map_mul, hk, mul_one, ← hψj]; rfl)
  refine ⟨Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ ↦ L) k)) ≫ iso.inv.left ≫ pullback.fst _ _, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hwi, ← Spec.map_comp_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]; congr 2
  · rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← hev, hψ, Category.assoc, ← Over.comp_left_assoc, iso.hom_inv_id, Over.id_left, Category.id_comp, pullback.lift_fst]
private lemma inv_mul_mem_dual {F : Type*} [Field F] [NumberField F] {J : FractionalIdeal (𝓞 F)⁰ F} {e : F} (k : ℕ) {c : ℕ} {b : F} (hb : b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((c : F) * e))⁻¹ * J) :
    (k : F)⁻¹ * b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (((k * c : ℕ) : F) * e))⁻¹ * J := by
  rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hb ⊢; obtain ⟨y, hy, rfl⟩ := hb; exact ⟨y, hy, by push_cast; simp only [mul_inv, mul_assoc]⟩


variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ} [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure P he hn hr hr1 i ιO}
  {X : RMConcreteFamily P he hn hr hr1 i ιO C} {z₀ : C.scheme.left} (γ : RMGenericArc X z₀)

local notation "Ē" => AlgebraicClosure (RMGenericArc.E γ)
local notation "TĒ" => Over.mk (Spec.algebraMap (RMGenericArc.E γ) (AlgebraicClosure (RMGenericArc.E γ)))
local notation "Gal" => Field.absoluteGaloisGroup (RMGenericArc.E γ)
local notation "𝔏" => polarizationLattice (P : FractionalIdeal (𝓞 F)⁰ F)

/-- The `T`-points of `γ.abelianVariety` are the points of `X.A_U` over `γ.genPoint`. -/
def rmPtsAddEquiv (T : Over (Spec (.of γ.E))) : Additive (T ⟶ γ.abelianVariety.toOver) ≃+ ((Over.map γ.genPoint).obj T ⟶ X.A_U) := AddEquiv.symm
    { toEquiv := ((Over.mapPullbackAdj γ.genPoint).homEquiv T X.A_U).trans Additive.ofMul,
      map_add' := fun u v ↦ by let : GrpObj X.A_U := X.abelianScheme.grpObj; change Additive.ofMul ((Over.mapPullbackAdj γ.genPoint).homEquiv T X.A_U (u * v)) = _; rw [Adjunction.homEquiv_unit, Functor.map_mul, MonObj.comp_mul]; rfl }
lemma rmPtsAddEquiv_apply (T : Over (Spec (.of γ.E))) (x : Additive (T ⟶ γ.abelianVariety.toOver)) : rmPtsAddEquiv γ T x = ((Over.mapPullbackAdj γ.genPoint).homEquiv T X.A_U).symm x.toMul := rfl

/-- The group of `AlgebraicClosure γ.E`-points of `γ.abelianVariety`, written additively. -/
abbrev rmAbVarPoints : Type := Additive (TĒ ⟶ γ.abelianVariety.toOver)
/-- `𝓞 F` acts on the points through `γ.rmEnd` (`rmAbVarPoints_smul_def`). -/
instance : Module (𝓞 F) (rmAbVarPoints γ) := (rmPtsAddEquiv γ _).module (𝓞 F)

/-- The points of `γ.abelianVariety` as points of `X.A_U` over `γ.genPoint`, `𝓞 F`-linearly. -/
def rmPtsLinearEquiv : rmAbVarPoints γ ≃ₗ[𝓞 F] ((Over.map γ.genPoint).obj (TĒ) ⟶ X.A_U) := (rmPtsAddEquiv γ _).linearEquiv (𝓞 F)
lemma rmPtsLinearEquiv_apply (x : rmAbVarPoints γ) : rmPtsLinearEquiv γ x = ((Over.mapPullbackAdj γ.genPoint).homEquiv _ X.A_U).symm x.toMul := rfl
lemma rmAbVarPoints_smul_def (d : 𝓞 F) (x : rmAbVarPoints γ) : (d • x).toMul = x.toMul ≫ γ.rmEnd d := by
  refine ((Over.mapPullbackAdj γ.genPoint).homEquiv _ X.A_U).symm.injective ?_; have h1 : rmPtsLinearEquiv γ (d • x) = d • rmPtsLinearEquiv γ x := map_smul _ d x
  have h2 := Adjunction.homEquiv_naturality_right_symm (Over.mapPullbackAdj γ.genPoint) x.toMul (d • 𝟙 X.A_U)
  exact h1.trans (((congrArg (d • ·) (Category.comp_id _).symm).trans (ModuleObj.comp_smul (rmPtsLinearEquiv γ x) d (𝟙 X.A_U)).symm).trans h2.symm)

/-- `Spec` of an element of the absolute Galois group, as a morphism over `Spec γ.E`. -/
def rmGalSpec (g : Gal) : TĒ ⟶ TĒ := Over.homMk (Spec.map (CommRingCat.ofHom
    (g : Ē ≃ₐ[γ.E] Ē).toAlgHom.toRingHom)) (by change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (g : Ē ≃ₐ[γ.E] Ē).toAlgHom.comp_algebraMap)

/-- The Galois action on the points of `γ.abelianVariety`: `g • x = Spec g ≫ x`. -/
def rmPointsGaloisAction : Gal →* (rmAbVarPoints γ →ₗ[𝓞 F] rmAbVarPoints γ) where
  toFun g :=
    { toFun := fun x ↦ .ofMul (rmGalSpec γ g ≫ x.toMul), map_add' := fun x y ↦ congrArg Additive.ofMul (MonObj.comp_mul _ x.toMul y.toMul),
      map_smul' := fun d x ↦ Additive.toMul.injective (by rw [rmAbVarPoints_smul_def, RingHom.id_apply, rmAbVarPoints_smul_def]; exact (Category.assoc (rmGalSpec γ g) x.toMul (γ.rmEnd d)).symm) }
  map_one' := LinearMap.ext fun x ↦ congrArg Additive.ofMul (by change rmGalSpec γ 1 ≫ x.toMul = x.toMul; rw [show rmGalSpec γ 1 = 𝟙 _ from Over.OverMorphism.ext (Spec.map_id _), Category.id_comp])
  map_mul' g h := LinearMap.ext fun x ↦ congrArg Additive.ofMul ((congrArg (· ≫ x.toMul)
    (show rmGalSpec γ (g * h) = rmGalSpec γ g ≫ rmGalSpec γ h from Over.OverMorphism.ext (by change Spec.map _ = Spec.map _ ≫ Spec.map _; rw [← Spec.map_comp]; rfl))).trans (Category.assoc _ _ _))
lemma rmPtsLinearEquiv_galois (g : Gal) (x : rmAbVarPoints γ) : rmPtsLinearEquiv γ (rmPointsGaloisAction γ g x) = (Over.map γ.genPoint).map (rmGalSpec γ g) ≫ rmPtsLinearEquiv γ x :=
  Adjunction.homEquiv_naturality_left_symm (Over.mapPullbackAdj γ.genPoint) (rmGalSpec γ g) x.toMul

/-- If `Φ : V → Q` is onto with kernel a free lattice `L` of rank `d` in a `ℚ`-vector space, then `Q[m]` has `m ^ d` elements. -/
theorem natCard_torsionBy_of_lattice {V Q : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup Q] (L : Submodule ℤ V) [Module.Free ℤ L] [Module.Finite ℤ L] (Φ : V →+ Q)
    (hΦ : Function.Surjective Φ) (hker : ∀ z, z ∈ L ↔ Φ z = 0) {m : ℕ} (hm : m ≠ 0) : Nat.card (AddSubgroup.torsionBy Q (m : ℤ)) = m ^ Module.finrank ℤ L := by
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm; have hmul (z : V) : m • ((m : ℚ)⁻¹ • z) = z := by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hm', one_smul]
  have hmul' (z : V) : (m : ℚ)⁻¹ • (m • z) = z := by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hm', one_smul]
  let θ : L →+ AddSubgroup.torsionBy Q (m : ℤ) :=
    { toFun := fun l ↦ ⟨Φ ((m : ℚ)⁻¹ • (l : V)), AddSubgroup.torsionBy.nsmul_iff.mpr (by rw [← map_nsmul, hmul, (hker _).mp l.2])⟩, map_zero' := (by ext; simp), map_add' := fun a b ↦ (by ext; simp [smul_add]) }
  have hsurj : Function.Surjective θ := fun y ↦ by
    obtain ⟨z, hz⟩ := hΦ y; have hzL : m • z ∈ L := (hker _).mpr (by rw [map_nsmul, hz]; exact_mod_cast congrArg Subtype.val (AddSubgroup.torsionBy.nsmul y)); exact ⟨⟨m • z, hzL⟩, Subtype.ext ((congrArg Φ (hmul' z)).trans hz)⟩
  have hkerθ : θ.ker = (nsmulAddMonoidHom (α := L) m).range := by
    ext l; rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]; refine ⟨fun h ↦ ⟨⟨_, (hker _).mpr (congrArg Subtype.val h)⟩, Subtype.ext (hmul _)⟩, ?_⟩; rintro ⟨l', rfl⟩
    exact Subtype.ext ((congrArg Φ (hmul' (l' : V))).trans ((hker _).mp l'.2))
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective θ hsurj).toEquiv, hkerθ]; exact AddSubgroup.index_range_nsmul L m

/-- The `ℓ`-adic Tate module of `γ.abelianVariety`. -/
abbrev rmTateModule (ℓ : ℕ) : Type := TateModule ℓ (rmAbVarPoints γ)

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The action of `𝓞 F` on the Tate module by `ℤ_[ℓ]`-linear endomorphisms. -/
def rmTateEnd : 𝓞 F →+* Module.End ℤ_[ℓ] (rmTateModule γ ℓ) where
  toFun d := mapLinearMap (DistribSMul.toAddMonoidHom (rmAbVarPoints γ) d)
  map_one' := LinearMap.ext fun x ↦ TauCeti.TateModule.ext fun k ↦ Subtype.ext (by simp)
  map_mul' a b := LinearMap.ext fun x ↦ TauCeti.TateModule.ext fun k ↦ Subtype.ext (by simp [mul_smul])
  map_zero' := LinearMap.ext fun x ↦ TauCeti.TateModule.ext fun k ↦ Subtype.ext (by simp)
  map_add' a b := LinearMap.ext fun x ↦ TauCeti.TateModule.ext fun k ↦ Subtype.ext (by simp [add_smul])
instance : Module (𝓞 F) (rmTateModule γ ℓ) := Module.compHom _ (rmTateEnd γ ℓ)
instance : SMulCommClass (𝓞 F) ℤ_[ℓ] (rmTateModule γ ℓ) := ⟨fun d a x ↦ (rmTateEnd γ ℓ d).map_smul a x⟩
lemma coe_proj_smul_rmTateModule (d : 𝓞 F) (x : rmTateModule γ ℓ) (k : ℕ) : (proj k (d • x) : rmAbVarPoints γ) = d • (proj k x : rmAbVarPoints γ) := by
  change (proj k (mapLinearMap (DistribSMul.toAddMonoidHom (rmAbVarPoints γ) d) x) : rmAbVarPoints γ) = _; rw [mapLinearMap_apply, proj_map, levelMap_apply]; rfl

/-- The `ℓ`-adic Galois representation on the Tate module of `γ.abelianVariety`. -/
def rmGaloisRep : Representation ℤ_[ℓ] (Gal) (rmTateModule γ ℓ) where
  toFun g := mapLinearMap (rmPointsGaloisAction γ g).toAddMonoidHom
  map_one' := LinearMap.ext fun x ↦ TauCeti.TateModule.ext fun k ↦ Subtype.ext (by simp)
  map_mul' g h := LinearMap.ext fun x ↦ TauCeti.TateModule.ext fun k ↦ Subtype.ext (by simp)
lemma coe_proj_rmGaloisRep (g : Gal) (x : rmTateModule γ ℓ) (k : ℕ) : (proj k (rmGaloisRep γ ℓ g x) : rmAbVarPoints γ) = rmPointsGaloisAction γ g (proj k x : rmAbVarPoints γ) := by
  change (proj k (mapLinearMap (rmPointsGaloisAction γ g).toAddMonoidHom x) : rmAbVarPoints γ) = _; rw [mapLinearMap_apply, proj_map, levelMap_apply]; rfl

/-- The Galois representation commutes with the action of `𝓞 F`. -/
theorem rmGaloisRep_smul (g : Gal) (d : 𝓞 F) (x : rmTateModule γ ℓ) : rmGaloisRep γ ℓ g (d • x) = d • rmGaloisRep γ ℓ g x :=
  TauCeti.TateModule.ext fun k ↦ Subtype.ext (by rw [coe_proj_rmGaloisRep, coe_proj_smul_rmTateModule, coe_proj_smul_rmTateModule, coe_proj_rmGaloisRep, map_smul])

/-- An extension of `γ.ι` to the algebraic closure of `γ.E`. -/
def rmEmbBar : Ē →+* ℂ := letI := γ.ι.toAlgebra; (IsAlgClosed.lift (R := γ.E) (S := Ē) (M := ℂ)).toRingHom
lemma rmEmbBar_comp : (rmEmbBar γ).comp (algebraMap γ.E Ē) = γ.ι := by let := γ.ι.toAlgebra; exact RingHom.ext fun x ↦ (IsAlgClosed.lift (R := γ.E) (S := Ē) (M := ℂ)).commutes x
/-- The complex point `Spec ℂ ⟶ Spec γ.E ⟶ X.U_ab` of `γ` is `X.ηU X.τ₀`. -/
lemma specMap_ι_comp_genPoint : Spec.map (CommRingCat.ofHom γ.ι) ≫ γ.genPoint = X.ηU X.τ₀ := (cancel_mono X.U_ab.ι).1 (by rw [Category.assoc, γ.genPoint_comp_ι, γ.compat, X.ηU_eq])

/-- `Spec ℂ ⟶ Spec (AlgebraicClosure γ.E)` as a morphism over `X.U_ab`. -/
def rmCmpHom : (Over.map (X.ηU X.τ₀)).obj (𝟙_ (Over (Spec (.of ℂ)))) ⟶ (Over.map γ.genPoint).obj (TĒ) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (rmEmbBar γ))) (by change Spec.map _ ≫ Spec.map _ ≫ γ.genPoint = 𝟙 _ ≫ X.ηU X.τ₀; rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, rmEmbBar_comp, specMap_ι_comp_genPoint, Category.id_comp])

/-- Comparison of the `AlgebraicClosure γ.E`-points of `γ.abelianVariety` with the complex points of the fibre of `X.A_U` at `X.ηU X.τ₀`, which `X.u X.τ₀` uniformises. -/
def rmComplexCmp : rmAbVarPoints γ →ₗ[𝓞 F] (𝟙_ (Over (Spec (.of ℂ))) ⟶ (Over.pullback (X.ηU X.τ₀)).obj X.A_U) := (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU X.τ₀)).pointEquiv.symm.toLinearMap ∘ₗ
    ({ toFun := fun u ↦ rmCmpHom γ ≫ u, map_add' := fun u v ↦ AddMonObj.comp_add _ u v, map_smul' := fun d u ↦ ModuleObj.comp_smul _ d u } :
      ((Over.map γ.genPoint).obj (TĒ) ⟶ X.A_U) →ₗ[𝓞 F] ((Over.map (X.ηU X.τ₀)).obj (𝟙_ (Over (Spec (.of ℂ)))) ⟶ X.A_U)) ∘ₗ (rmPtsLinearEquiv γ).toLinearMap
lemma pointEquiv_rmComplexCmp (x : rmAbVarPoints γ) : (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU X.τ₀)).pointEquiv (rmComplexCmp γ x) = rmCmpHom γ ≫ rmPtsLinearEquiv γ x := LinearEquiv.apply_symm_apply _ _

/-- Algebraic points inject into complex points. -/
theorem rmComplexCmp_injective : Function.Injective (rmComplexCmp γ) := fun x y h ↦ by
  have hflat : Flat (Spec.map (CommRingCat.ofHom (rmEmbBar γ))) := Flat.SpecMap_iff.mpr (by let := (rmEmbBar γ).toAlgebra; exact (inferInstance : Module.Flat Ē ℂ))
  have hsurj : Surjective (Spec.map (CommRingCat.ofHom (rmEmbBar γ))) := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩⟩
  have hepi : Epi (rmCmpHom γ) := (Over.forget _).epi_of_epi_map (Flat.epi_of_flat_of_surjective (Spec.map (CommRingCat.ofHom (rmEmbBar γ)))); have h' := congrArg (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU X.τ₀)).pointEquiv h
  rw [pointEquiv_rmComplexCmp, pointEquiv_rmComplexCmp] at h'; exact (rmPtsLinearEquiv γ).injective ((cancel_epi _).1 h')
private lemma left_comp_nsmul_of_nsmul_eq_zero {T : Over X.U_ab.toScheme} (u : T ⟶ X.A_U) {m : ℕ} (h : m • u = 0) : u.left ≫ (m • 𝟙 X.A_U : X.A_U ⟶ X.A_U).left = T.hom ≫ (0 : 𝟙_ (Over X.U_ab.toScheme) ⟶ X.A_U).left := by
  have h1 : u ≫ (m • 𝟙 X.A_U) = toUnit T ≫ (0 : 𝟙_ (Over X.U_ab.toScheme) ⟶ X.A_U) := by rw [AddMonObj.comp_nsmul, Category.comp_id, h, AddMonObj.comp_zero]
  exact congrArg CommaMorphism.left h1


/-- **Torsion points are defined over a finite Galois extension.** The kernel of multiplication by `m ≠ 0` on the generic fibre is finite étale over `γ.E` (`hMulE`), hence split by a finite Galois extension `L`: every `m`-torsion point with values in a field `Ω ⊇ L` comes from an `L`-point. -/
theorem exists_rmPts_factor (hMulE : MulByDegree γ.E γ.abelianVariety) {m : ℕ} (hm : m ≠ 0) : ∃ (L : Type) (_ : Field L) (_ : Algebra γ.E L) (_ : Module.Finite γ.E L) (_ : IsGalois γ.E L),
      ∀ (Ω : Type) [Field Ω] (j : L →+* Ω) (t : Spec (.of Ω) ⟶ X.A_U.left), t ≫ X.A_U.hom = Spec.map (CommRingCat.ofHom (j.comp (algebraMap γ.E L))) ≫ γ.genPoint →
        t ≫ (m • 𝟙 X.A_U : X.A_U ⟶ X.A_U).left = (t ≫ X.A_U.hom) ≫ (0 : 𝟙_ (Over X.U_ab.toScheme) ⟶ X.A_U).left →
        ∃ s : Spec (.of L) ⟶ X.A_U.left, s ≫ X.A_U.hom = Spec.map (CommRingCat.ofHom (algebraMap γ.E L)) ≫ γ.genPoint ∧ Spec.map (CommRingCat.ofHom j) ≫ s = t := by
  obtain ⟨hfin, het, -⟩ := hMulE m (Nat.cast_ne_zero.mpr hm); set f₀ : X.A_U ⟶ X.A_U := m • 𝟙 X.A_U; set z : X.U_ab.toScheme ⟶ X.A_U.left := (0 : 𝟙_ (Over X.U_ab.toScheme) ⟶ X.A_U).left
  let φ : γ.abelianVariety.toOver ⟶ γ.abelianVariety.toOver := ((γ.abelianVariety.mulBy (m : ℤ)).hom.hom).hom.hom; let φl : pullback X.A_U.hom γ.genPoint ⟶ pullback X.A_U.hom γ.genPoint := φ.left
  let c : (Over.map γ.genPoint).obj γ.abelianVariety.toOver ⟶ X.A_U := (Over.mapPullbackAdj γ.genPoint).counit.app X.A_U; have hφ : φ = 𝟙 γ.abelianVariety.toOver ^ (m : ℤ) := by
    have h1 := congrArg (TauCeti.AlgebraicGeometry.AbelianVariety.Hom.homMulEquiv _ _) (TauCeti.AlgebraicGeometry.AbelianVariety.mulBy_eq_zpow γ.abelianVariety (m : ℤ))
    rw [map_zpow, TauCeti.AlgebraicGeometry.AbelianVariety.Hom.homMulEquiv_apply, TauCeti.AlgebraicGeometry.AbelianVariety.Hom.homMulEquiv_apply] at h1; have h2 := congrArg (fun f ↦ f.hom.hom) h1; simp only [Grp.Hom.hom_hom_zpow] at h2
    exact h2
  have hfst : φl ≫ pullback.fst X.A_U.hom γ.genPoint = pullback.fst X.A_U.hom γ.genPoint ≫ f₀.left := by
    have h : rmPtsAddEquiv γ _ (Additive.ofMul φ) = m • rmPtsAddEquiv γ _ (Additive.ofMul (𝟙 _)) := by rw [hφ, ofMul_zpow, map_zsmul, natCast_zsmul]
    have h' : (Over.map γ.genPoint).map φ ≫ c = m • ((Over.map γ.genPoint).map (𝟙 γ.abelianVariety.toOver) ≫ c) := h; rw [CategoryTheory.Functor.map_id, Category.id_comp] at h'
    have h2 : m • c = c ≫ f₀ := by rw [AddMonObj.comp_nsmul, Category.comp_id]
    exact congrArg CommaMorphism.left (h'.trans h2)
  have hsnd : φl ≫ pullback.snd X.A_U.hom γ.genPoint = pullback.snd X.A_U.hom γ.genPoint := Over.w φ
  have hR : IsPullback (pullback.fst X.A_U.hom γ.genPoint) φl f₀.left (pullback.fst X.A_U.hom γ.genPoint) := .of_bot (by rw [hsnd, Over.w f₀]; exact IsPullback.of_hasPullback _ _) hfst.symm (IsPullback.of_hasPullback _ _)
  have hzw : z ≫ X.A_U.hom = 𝟙 _ := Over.w (0 : 𝟙_ (Over X.U_ab.toScheme) ⟶ X.A_U)
  have hK : pullback.fst f₀.left (γ.genPoint ≫ z) ≫ X.A_U.hom = pullback.snd f₀.left (γ.genPoint ≫ z) ≫ γ.genPoint := by rw [← Over.w f₀, pullback.condition_assoc, Category.assoc, hzw, Category.comp_id]
  let zE : Spec (.of γ.E) ⟶ pullback X.A_U.hom γ.genPoint := pullback.lift (γ.genPoint ≫ z) (𝟙 _) (by rw [Category.assoc, hzw, Category.comp_id, Category.id_comp])
  have hzE1 : zE ≫ pullback.fst X.A_U.hom γ.genPoint = γ.genPoint ≫ z := pullback.lift_fst _ _ _; have hzE2 : zE ≫ pullback.snd X.A_U.hom γ.genPoint = 𝟙 _ := pullback.lift_snd _ _ _
  have hP : IsPullback (pullback.lift _ _ hK) (pullback.snd f₀.left (γ.genPoint ≫ z)) φl zE := .of_right (by rw [pullback.lift_fst, hzE1]; exact IsPullback.of_hasPullback _ _)
      (pullback.hom_ext (by rw [Category.assoc, hfst, pullback.lift_fst_assoc, pullback.condition, Category.assoc, hzE1]) (by rw [Category.assoc, hsnd, pullback.lift_snd, Category.assoc, hzE2, Category.comp_id])) hR
  have : IsFinite (pullback.snd f₀.left (γ.genPoint ≫ z)) := MorphismProperty.of_isPullback hP hfin; have : Etale (pullback.snd f₀.left (γ.genPoint ≫ z)) := MorphismProperty.of_isPullback hP het
  obtain ⟨L, _, _, _, _, hL⟩ := exists_factor_of_isFinite_of_etale (pullback.snd f₀.left (γ.genPoint ≫ z)); refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, fun Ω _ j t ht htor ↦ ?_⟩
  obtain ⟨s, hs1, hs2⟩ := hL Ω j (pullback.lift t (Spec.map (CommRingCat.ofHom (j.comp (algebraMap γ.E L)))) (by rw [htor, ht, Category.assoc])) (pullback.lift_snd _ _ _)
  exact ⟨s ≫ pullback.fst _ _, by rw [Category.assoc, hK, reassoc_of% hs1], by rw [reassoc_of% hs2, pullback.lift_fst]⟩

/-- **Every complex torsion point of the fibre comes from an `AlgebraicClosure γ.E`-point.** -/
theorem exists_rmComplexCmp_eq (hMulE : MulByDegree γ.E γ.abelianVariety) {m : ℕ} (hm : m ≠ 0) (y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (Over.pullback (X.ηU X.τ₀)).obj X.A_U) (hy : m • y = 0) : ∃ x : rmAbVarPoints γ, rmComplexCmp γ x = y := by
  obtain ⟨L, _, _, _, _, hL⟩ := exists_rmPts_factor γ hMulE hm; set gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU X.τ₀); let jL : L →ₐ[γ.E] Ē := IsAlgClosed.lift
  have hjL : jL.toRingHom.comp (algebraMap γ.E L) = algebraMap γ.E Ē := jL.comp_algebraMap; have hy' : m • gbc.pointEquiv y = 0 := by rw [← map_nsmul, hy, map_zero]
  have hj : ((rmEmbBar γ).comp jL.toRingHom).comp (algebraMap γ.E L) = γ.ι := by rw [RingHom.comp_assoc, hjL, rmEmbBar_comp]
  have hw : (gbc.pointEquiv y).left ≫ X.A_U.hom = 𝟙 _ ≫ X.ηU X.τ₀ := Over.w (gbc.pointEquiv y)
  obtain ⟨s, hs1, hs2⟩ := hL ℂ ((rmEmbBar γ).comp jL.toRingHom) (gbc.pointEquiv y).left (by rw [hj, specMap_ι_comp_genPoint, hw, Category.id_comp]) ((left_comp_nsmul_of_nsmul_eq_zero _ hy').trans (congrArg (· ≫ _) hw.symm))
  refine ⟨(rmPtsLinearEquiv γ).symm (Over.homMk (Spec.map (CommRingCat.ofHom jL.toRingHom) ≫ s) ?_), ?_⟩
  · change (Spec.map _ ≫ s) ≫ X.A_U.hom = Spec.map _ ≫ γ.genPoint; rw [Category.assoc, hs1, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hjL]
  · refine gbc.pointEquiv.injective ?_; rw [pointEquiv_rmComplexCmp, LinearEquiv.apply_symm_apply]; refine Over.OverMorphism.ext ?_; change Spec.map _ ≫ Spec.map _ ≫ s = _; rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hs2]

/-- **Each torsion point is fixed by an open neighbourhood of `1` in the Galois group.** -/
theorem exists_isOpen_fixing_rmAbVarPoints (hMulE : MulByDegree γ.E γ.abelianVariety) {m : ℕ} (hm : m ≠ 0) (x : rmAbVarPoints γ) (hx : m • x = 0) : ∃ U : Set (Gal), IsOpen U ∧ 1 ∈ U ∧ ∀ g ∈ U, rmPointsGaloisAction γ g x = x := by
  obtain ⟨L, _, _, _, _, hL⟩ := exists_rmPts_factor γ hMulE hm; let jL : L →ₐ[γ.E] Ē := IsAlgClosed.lift; have hjL : jL.toRingHom.comp (algebraMap γ.E L) = algebraMap γ.E Ē := jL.comp_algebraMap
  have hx' : m • rmPtsLinearEquiv γ x = 0 := by rw [← map_nsmul, hx, map_zero]
  have hw : (rmPtsLinearEquiv γ x).left ≫ X.A_U.hom = Spec.map (CommRingCat.ofHom (algebraMap γ.E Ē)) ≫ γ.genPoint := Over.w (rmPtsLinearEquiv γ x)
  obtain ⟨s, -, hs⟩ := hL Ē jL.toRingHom (rmPtsLinearEquiv γ x).left (by rw [hjL, hw]) ((left_comp_nsmul_of_nsmul_eq_zero _ hx').trans (congrArg (· ≫ _) hw.symm))
  have : FiniteDimensional γ.E jL.fieldRange := (AlgEquiv.ofInjectiveField jL).toLinearEquiv.finiteDimensional
  refine ⟨(jL.fieldRange.fixingSubgroup : Set (Ē ≃ₐ[γ.E] Ē)), jL.fieldRange.fixingSubgroup_isOpen, one_mem jL.fieldRange.fixingSubgroup, fun g hg ↦ (rmPtsLinearEquiv γ).injective ?_⟩; rw [rmPtsLinearEquiv_galois]
  refine Over.OverMorphism.ext ?_; change Spec.map _ ≫ (rmPtsLinearEquiv γ x).left = _; rw [← hs, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]; congr 3
  exact RingHom.ext fun l ↦ (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _ ⟨l, rfl⟩

/-- **The `m`-torsion of `γ.abelianVariety (AlgebraicClosure γ.E)` has `m ^ (2 [F : ℚ])` points.** -/
theorem natCard_torsionBy_rmAbVarPoints (hMulE : MulByDegree γ.E γ.abelianVariety) {m : ℕ} (hm : m ≠ 0) : Nat.card (AddSubgroup.torsionBy (rmAbVarPoints γ) (m : ℤ)) = m ^ (2 * Module.finrank ℚ F) := by
  have hrank : Module.finrank ℤ (X.u X.τ₀).lattice = 2 * Module.finrank ℚ F := by
    rw [X.u_lattice, ← finrank_int_polarizationLattice (c := (P : FractionalIdeal (𝓞 F)⁰ F)) P.ne_zero]; exact (Submodule.equivMapOfInjective (rmPeriodMap X.τ₀) (rmPeriodMap_injective X.τ₀) _).symm.finrank_eq
  rw [← hrank, ← natCard_torsionBy_of_lattice (X.u X.τ₀).lattice (X.u X.τ₀).expMap (X.u X.τ₀).surjective (X.u X.τ₀).eq_zero_iff hm]
  refine Nat.card_congr (Equiv.ofBijective (fun x ↦ ⟨rmComplexCmp γ x.1, AddSubgroup.torsionBy.nsmul_iff.mpr (by rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero])⟩)
    ⟨fun x y h ↦ Subtype.ext (rmComplexCmp_injective γ (congrArg Subtype.val h)), fun y ↦ ?_⟩)
  obtain ⟨x, hx⟩ := exists_rmComplexCmp_eq γ hMulE hm y.1 (AddSubgroup.torsionBy.nsmul_iff.mp y.2)
  exact ⟨⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr (rmComplexCmp_injective γ (by rw [map_nsmul, hx, AddSubgroup.torsionBy.nsmul_iff.mp y.2, map_zero]))⟩, Subtype.ext hx⟩

/-- The `ℓ ^ k`-torsion of `γ.abelianVariety` has `(ℓ ^ k) ^ (2 [F : ℚ])` points. -/
theorem natCard_rmTateModuleLevel (hMulE : MulByDegree γ.E γ.abelianVariety) (k : ℕ) : Nat.card (TateModuleLevel ℓ (rmAbVarPoints γ) k) = (ℓ ^ k) ^ (2 * Module.finrank ℚ F) :=
  natCard_torsionBy_rmAbVarPoints γ hMulE (pow_ne_zero k (Fact.out : ℓ.Prime).ne_zero)

/-- The Tate module of `γ.abelianVariety` is free over `ℤ_[ℓ]`. -/
theorem free_rmTateModule (hMulE : MulByDegree γ.E γ.abelianVariety) : Module.Free ℤ_[ℓ] (rmTateModule γ ℓ) := TauCeti.TateModule.free_of_natCard (natCard_rmTateModuleLevel γ ℓ hMulE)

/-- The Tate module of `γ.abelianVariety` is finite over `ℤ_[ℓ]`. -/
theorem finite_rmTateModule (hMulE : MulByDegree γ.E γ.abelianVariety) : Module.Finite ℤ_[ℓ] (rmTateModule γ ℓ) := TauCeti.TateModule.finite_of_natCard (natCard_rmTateModuleLevel γ ℓ hMulE)

/-- The Tate module of `γ.abelianVariety` has rank `2 [F : ℚ]` over `ℤ_[ℓ]`. -/
theorem finrank_rmTateModule (hMulE : MulByDegree γ.E γ.abelianVariety) : Module.finrank ℤ_[ℓ] (rmTateModule γ ℓ) = 2 * Module.finrank ℚ F := TauCeti.TateModule.finrank_eq_of_natCard (natCard_rmTateModuleLevel γ ℓ hMulE)

variable (X) in
/-- The uniformisation `X.u X.τ₀` on `F²` through the period map: `F² ⟶ ℂ^g ⟶ A_{τ₀}(ℂ)`. -/
def rmExpF : (Fin 2 → F) →+ (𝟙_ (Over (Spec (.of ℂ))) ⟶ (Over.pullback (X.ηU X.τ₀)).obj X.A_U) := (X.u X.τ₀).expMap.comp (rmPeriodMap X.τ₀).toAddMonoidHom
variable (X) in
lemma rmExpF_smul (d : 𝓞 F) (w : Fin 2 → F) : rmExpF X (fun i ↦ (d : F) * w i) = d • rmExpF X w := by
  change (X.u X.τ₀).expMap (rmPeriodMap X.τ₀ (fun i ↦ (d : F) * w i)) = d • (X.u X.τ₀).expMap (rmPeriodMap X.τ₀ w); rw [← rmIntAction_rmPeriodMap, X.u_smul]
variable (X) in
lemma rmExpF_eq_zero {w : Fin 2 → F} (hw : w ∈ 𝔏) : rmExpF X w = 0 := ((X.u X.τ₀).eq_zero_iff _).mp (X.u_lattice X.τ₀ ▸ ⟨w, hw, rfl⟩)

/-- An `m`-torsion point of `γ.abelianVariety` is the image of a point of `m⁻¹ L / L`. -/
theorem exists_rmExpF_eq {m : ℕ} (hm : m ≠ 0) (x : rmAbVarPoints γ) (hx : m • x = 0) : ∃ v ∈ 𝔏, rmComplexCmp γ x = rmExpF X ((m : F)⁻¹ • v) := by
  obtain ⟨z, hz⟩ := (X.u X.τ₀).surjective (rmComplexCmp γ x); have hzL : m • z ∈ rmLattice P X.τ₀ := X.u_lattice X.τ₀ ▸ ((X.u X.τ₀).eq_zero_iff _).mpr (by rw [map_nsmul, hz, ← map_nsmul, hx, map_zero]); obtain ⟨v, hv, hvz⟩ := hzL
  refine ⟨v, hv, hz.symm.trans (congrArg _ ?_)⟩
  have h : (m : ℂ) • z = (m : ℂ) • rmPeriodMap X.τ₀ ((m : F)⁻¹ • v) := by rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← hvz, ← map_nsmul, ← Nat.cast_smul_eq_nsmul F, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm), one_smul]
  exact smul_right_injective _ (Nat.cast_ne_zero.mpr hm : (m : ℂ) ≠ 0) h
/-- The kernel of the projection of a Tate module to level `k` is `p ^ k • ⊤`. -/
private lemma mem_pow_smul_top_iff {A : Type*} [AddCommGroup A] (p : ℕ) [Fact p.Prime] (k : ℕ) (s : TateModule p A) : s ∈ ((p : ℤ_[p]) ^ k • (⊤ : Submodule ℤ_[p] (TateModule p A))) ↔ proj k s = 0 := by
  rw [proj_eq_zero_iff, Submodule.mem_smul_pointwise_iff_exists]; simp only [Submodule.mem_top, true_and, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, eq_comm]

/-- **The `m`-torsion of `γ.abelianVariety` is generated by two points over `𝓞 F`**, as `m⁻¹ L / L ≅ 𝓞_F / m ⊕ P⁻¹𝔡⁻¹ / m P⁻¹𝔡⁻¹` and invertible ideals are cyclic modulo `m`. -/
theorem exists_two_generators_torsionBy (hMulE : MulByDegree γ.E γ.abelianVariety) {m : ℕ} (hm : m ≠ 0) :
    ∃ x₁ x₂ : AddSubgroup.torsionBy (rmAbVarPoints γ) (m : ℤ), ∀ x : AddSubgroup.torsionBy (rmAbVarPoints γ) (m : ℤ), ∃ d₁ d₂ : 𝓞 F, (x : rmAbVarPoints γ) = d₁ • (x₁ : rmAbVarPoints γ) + d₂ • (x₂ : rmAbVarPoints γ) := by
  set I : FractionalIdeal (𝓞 F)⁰ F := (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1 with hI; have hI0 : I ≠ 0 := by rw [hI, ← coe_polarizationCoordinateIdeal]; exact Units.ne_zero _
  have hmF : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ (m : F) * I ≤ I := fun b hb ↦ by obtain ⟨b', hb', rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hb; simpa [Algebra.smul_def] using (I : Submodule (𝓞 F) F).smul_mem (m : 𝓞 F) hb'
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_add_spanSingleton_mul_eq hle (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hmF) hI0) (one_ne_zero (α := FractionalIdeal (𝓞 F)⁰ F)); rw [mul_one] at hy
  have hyI : y ∈ I := by rw [← hy, ← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_add]; exact Submodule.mem_sup_right (FractionalIdeal.mem_spanSingleton_self _ y)
  have hdec : ∀ b ∈ I, ∃ b' ∈ I, ∃ c : 𝓞 F, b = (m : F) * b' + (c : F) * y := fun b hb ↦ by
    rw [← hy, ← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_add] at hb; obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb; obtain ⟨b', hb', rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hp
    obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp hq; exact ⟨b', hb', c, by rw [Algebra.smul_def]⟩
  have hpt (w : Fin 2 → F) (hw : m • w ∈ 𝔏) : ∃ x : AddSubgroup.torsionBy (rmAbVarPoints γ) (m : ℤ), rmComplexCmp γ x = rmExpF X w := by
    have h0 : m • rmExpF X w = 0 := by rw [← map_nsmul]; exact rmExpF_eq_zero X hw
    obtain ⟨x, hx⟩ := exists_rmComplexCmp_eq γ hMulE hm _ h0; exact ⟨⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr (rmComplexCmp_injective γ (by rw [map_nsmul, hx, h0, map_zero]))⟩, hx⟩
  obtain ⟨x₁, hx₁⟩ := hpt ![(m : F)⁻¹, 0] (mem_polarizationLattice.mpr ⟨by simp [hmF], by simpa using I.zero_mem⟩); obtain ⟨x₂, hx₂⟩ := hpt ![0, (m : F)⁻¹ * y] (mem_polarizationLattice.mpr ⟨by simp, by simpa [hmF] using hyI⟩)
  refine ⟨x₁, x₂, fun x ↦ ?_⟩; obtain ⟨v, hv, hxv⟩ := exists_rmExpF_eq γ hm (x : rmAbVarPoints γ) (AddSubgroup.torsionBy.nsmul_iff.mp x.2); have hv' := mem_polarizationLattice.mp hv
  obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff _).mp hv'.1; obtain ⟨b', hb', c, hc⟩ := hdec _ hv'.2; have hsum : (m : F)⁻¹ • v = (fun i ↦ (a : F) * ![(m : F)⁻¹, 0] i) + (fun i ↦ (c : F) * ![0, (m : F)⁻¹ * y] i) + ![0, b'] := by
    ext j; fin_cases j
    · simp [← ha, mul_comm]
    · simp [hc]; field_simp; ring
  refine ⟨a, c, rmComplexCmp_injective γ ?_⟩; rw [hxv, map_add (rmComplexCmp γ), map_smul (rmComplexCmp γ), map_smul (rmComplexCmp γ), hx₁, hx₂, ← rmExpF_smul, ← rmExpF_smul, hsum, map_add, map_add,
    rmExpF_eq_zero X (w := ![0, b']) (mem_polarizationLattice.mpr ⟨by simp, by simpa using hb'⟩), add_zero]

/-- The rational Tate module `V_ℓ = ℚ_ℓ ⊗ T_ℓ` of `γ.abelianVariety`. -/
abbrev rmRatTateModule : Type := ℚ_[ℓ] ⊗[ℤ_[ℓ]] rmTateModule γ ℓ

/-- The action of `ℚ_ℓ ⊗ F` on the rational Tate module, extending that of `𝓞 F`. -/
def rmRatEnd : (ℚ_[ℓ] ⊗[ℚ] F) →ₐ[ℚ_[ℓ]] Module.End ℚ_[ℓ] (rmRatTateModule γ ℓ) :=
  (Algebra.TensorProduct.lift (Algebra.ofId ℚ_[ℓ] (Module.End ℚ_[ℓ] (rmRatTateModule γ ℓ))) (((Module.End.baseChangeHom ℤ_[ℓ] ℚ_[ℓ] (rmTateModule γ ℓ)).toRingHom.comp (rmTateEnd γ ℓ)).toIntAlgHom) (fun a _ ↦ Algebra.commutes a _)).comp
    (Algebra.TensorProduct.lift (Algebra.ofId ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ] 𝓞 F)) ((IsLocalization.lift (M := Algebra.algebraMapSubmonoid (𝓞 F) ℤ⁰) (S := F) (g := (Algebra.TensorProduct.includeRight : 𝓞 F →ₐ[ℤ] ℚ_[ℓ] ⊗[ℤ] 𝓞 F).toRingHom) (fun y ↦ by
          obtain ⟨k, hk, hy⟩ := y.2; rw [← hy, eq_intCast, map_intCast, ← map_intCast (algebraMap ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ] 𝓞 F))]; exact (IsUnit.mk0 _ (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hk))).map _)).toRatAlgHom)
      (fun _ _ ↦ Commute.all _ _))
instance : Module (ℚ_[ℓ] ⊗[ℚ] F) (rmRatTateModule γ ℓ) := Module.compHom _ (rmRatEnd γ ℓ).toRingHom
instance : IsScalarTower ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℚ] F) (rmRatTateModule γ ℓ) := ⟨fun a r v ↦ (congrArg (· v) (map_smul (rmRatEnd γ ℓ) a r) :)⟩
lemma rmRat_smul_tmul (d : 𝓞 F) (t : rmTateModule γ ℓ) : ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] (d : F) : ℚ_[ℓ] ⊗[ℚ] F) • ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] t : rmRatTateModule γ ℓ) = (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] (d • t) := by
  change rmRatEnd γ ℓ ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] (d : F)) ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] t) = _; have h1 : (d : F) = algebraMap (𝓞 F) F d := rfl
  simp only [rmRatEnd, AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul, h1, RingHom.toRatAlgHom_apply, IsLocalization.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply, RingHom.toIntAlgHom_apply, RingHom.comp_apply]
  exact LinearMap.baseChange_tmul (A := ℚ_[ℓ]) (rmTateEnd γ ℓ d) 1 t

/-- **`V_ℓ` is free of rank two over `ℚ_ℓ ⊗ F`.** -/
theorem nonempty_linearEquiv_rmRatTateModule (hMulE : MulByDegree γ.E γ.abelianVariety) : Nonempty (rmRatTateModule γ ℓ ≃ₗ[ℚ_[ℓ] ⊗[ℚ] F] (Fin 2 → (ℚ_[ℓ] ⊗[ℚ] F))) := by
  have hℓ := (Fact.out : ℓ.Prime); have := finite_rmTateModule γ ℓ hMulE; have := free_rmTateModule γ ℓ hMulE; obtain ⟨x₁, x₂, hgen⟩ := exists_two_generators_torsionBy γ hMulE (pow_ne_zero 1 hℓ.ne_zero)
  have hsurj := proj_surjective (TauCeti.TateModule.tateModuleTransition_surjective_of_natCard hℓ.ne_zero (natCard_rmTateModuleLevel γ ℓ hMulE)) 1; obtain ⟨t₁, ht₁⟩ := hsurj x₁; obtain ⟨t₂, ht₂⟩ := hsurj x₂
  have hN : Submodule.span ℤ_[ℓ] (Set.range fun q : 𝓞 F × Fin 2 ↦ q.1 • ![t₁, t₂] q.2) = ⊤ :=
    eq_top_iff.mpr (Submodule.le_of_le_smul_of_le_jacobson (I := Ideal.span {(ℓ : ℤ_[ℓ])}) Module.Finite.fg_top (by rw [← PadicInt.maximalIdeal_eq_span_p, IsLocalRing.ringJacobson_eq_maximalIdeal]) fun t _ ↦ by
        obtain ⟨d₁, d₂, hd⟩ := hgen (proj 1 t); obtain ⟨y, hy⟩ := proj_eq_zero_iff.mp (show proj 1
          (t - (d₁ • t₁ + d₂ • t₂)) = 0 from Subtype.ext (by rw [map_sub, map_add, AddSubgroup.coe_sub, AddSubgroup.coe_add, coe_proj_smul_rmTateModule, coe_proj_smul_rmTateModule, ht₁, ht₂, hd, sub_self]; rfl))
        refine Submodule.mem_sup.mpr ⟨d₁ • t₁ + d₂ • t₂, add_mem (Submodule.subset_span ⟨(d₁, 0), rfl⟩) (Submodule.subset_span ⟨(d₂, 1), rfl⟩), ℓ ^ 1 • y, ?_, by rw [← hy]; abel⟩; rw [pow_one, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ]]
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top)
  let v : Fin 2 → rmRatTateModule γ ℓ := fun j ↦ (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] (![t₁, t₂] j); have hS (t : rmTateModule γ ℓ) : ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] t : rmRatTateModule γ ℓ) ∈ Submodule.span (ℚ_[ℓ] ⊗[ℚ] F) (Set.range v) := by
    have ht : t ∈ Submodule.span ℤ_[ℓ] (Set.range fun q : 𝓞 F × Fin 2 ↦ q.1 • ![t₁, t₂] q.2) := hN ▸ Submodule.mem_top; induction ht using Submodule.span_induction with
    | mem _ h => obtain ⟨q, rfl⟩ := h; exact rmRat_smul_tmul γ ℓ q.1 _ ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨q.2, rfl⟩)
    | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [TensorProduct.tmul_add]; exact add_mem h₁ h₂
    | smul a _ _ h => rw [TensorProduct.tmul_smul, ← algebraMap_smul ℚ_[ℓ] a, ← algebraMap_smul (ℚ_[ℓ] ⊗[ℚ] F)]; exact Submodule.smul_mem _ _ h
  have hsurjφ : Function.Surjective (Fintype.linearCombination (ℚ_[ℓ] ⊗[ℚ] F) v) := LinearMap.range_eq_top.mp (by
      rw [Fintype.range_linearCombination]; refine Submodule.eq_top_iff'.mpr fun z ↦ ?_; induction z using TensorProduct.inductionOn with
      | tmul a t => rw [show a ⊗ₜ[ℤ_[ℓ]] t = a • ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] t : rmRatTateModule γ ℓ) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], ← algebraMap_smul (ℚ_[ℓ] ⊗[ℚ] F)]; exact Submodule.smul_mem _ _ (hS t)
      | add _ _ h₁ h₂ => exact add_mem h₁ h₂)
  have hfin : Module.finrank ℚ_[ℓ] (Fin 2 → ℚ_[ℓ] ⊗[ℚ] F) = Module.finrank ℚ_[ℓ] (rmRatTateModule γ ℓ) := by
    rw [Module.finrank_pi_fintype, Fin.sum_univ_two, Module.finrank_baseChange, Module.finrank_baseChange, finrank_rmTateModule γ ℓ hMulE, two_mul]
  exact ⟨(LinearEquiv.ofBijective (Fintype.linearCombination (ℚ_[ℓ] ⊗[ℚ] F) v)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin (f := (Fintype.linearCombination (ℚ_[ℓ] ⊗[ℚ] F) v).restrictScalars ℚ_[ℓ])).mpr hsurjφ, hsurjφ⟩).symm⟩

/-- **Continuity of the Galois representation**: the congruence subgroups modulo `ℓ ^ k` are open. -/
theorem isOpen_stabilizer_mod_pow (hMulE : MulByDegree γ.E γ.abelianVariety) (k : ℕ) (t : rmTateModule γ ℓ) : IsOpen {g : Gal | rmGaloisRep γ ℓ g t - t ∈ ((ℓ : ℤ_[ℓ]) ^ k • (⊤ : Submodule ℤ_[ℓ] (rmTateModule γ ℓ)))} := by
  have hS (g : Gal) : rmGaloisRep γ ℓ g t - t ∈ ((ℓ : ℤ_[ℓ]) ^ k • (⊤ : Submodule ℤ_[ℓ] (rmTateModule γ ℓ))) ↔ rmPointsGaloisAction γ g (proj k t : rmAbVarPoints γ) = proj k t := by
    rw [mem_pow_smul_top_iff, map_sub, sub_eq_zero, Subtype.ext_iff, coe_proj_rmGaloisRep]
  obtain ⟨U, hU, h1, hfix⟩ := exists_isOpen_fixing_rmAbVarPoints γ hMulE (pow_ne_zero k (Fact.out : ℓ.Prime).ne_zero) (proj k t : rmAbVarPoints γ) (AddSubgroup.torsionBy.nsmul_iff.mp (proj k t).2)
  refine isOpen_iff_mem_nhds.mpr fun g₀ hg₀ ↦ Filter.mem_of_superset ((hU.preimage (continuous_const.mul continuous_id : Continuous fun g ↦ g₀⁻¹ * g)).mem_nhds (by simpa using h1)) fun g hg ↦ (hS g).mpr ?_
  have hg' : g = g₀ * (g₀⁻¹ * g) := by rw [mul_inv_cancel_left]
  rw [hg', map_mul]; change rmPointsGaloisAction γ g₀ (rmPointsGaloisAction γ (g₀⁻¹ * g) _) = _; rw [hfix _ (show g₀⁻¹ * g ∈ U from hg), (hS g₀).mp hg₀]

/-- **Level-`ℓ²` congruence**: for `ℓ ∣ r` all `ℓ²`-torsion points of `γ.abelianVariety` are the level sections `X.σ ω`, which are `γ.E`-rational, so Galois acts trivially modulo `ℓ²`. -/
theorem rmGaloisRep_congruence_sq (hℓr : ℓ ∣ r) (g : Gal) (t : rmTateModule γ ℓ) : rmGaloisRep γ ℓ g t - t ∈ ((ℓ : ℤ_[ℓ]) ^ 2 • (⊤ : Submodule ℤ_[ℓ] (rmTateModule γ ℓ))) := by
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1; have hM : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  obtain ⟨c, hc⟩ : ℓ ^ 2 ∣ r ^ i * (r * r * n) := by rw [sq]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (mul_dvd_mul hℓr hℓr) n) _
  have hc0 : c ≠ 0 := by rintro rfl; exact hM (by rw [hc, mul_zero])
  set gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU X.τ₀); have hx2 : ℓ ^ 2 • (proj 2 t : rmAbVarPoints γ) = 0 := AddSubgroup.torsionBy.nsmul_iff.mp (proj 2 t).2
  obtain ⟨v, hv, hxv⟩ := exists_rmExpF_eq γ (pow_ne_zero 2 (Fact.out : ℓ.Prime).ne_zero) _ hx2; have hv' := mem_polarizationLattice.mp hv
  have hv1 : v 1 ∈ (polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) := by rw [coe_polarizationCoordinateIdeal]; exact hv'.2
  have h0 : (((ℓ ^ 2 : ℕ) : F)⁻¹ • v) 0 ∈ rmDualIdeal0 P e (r ^ i * (r * r * n)) := hc ▸ inv_mul_mem_dual (ℓ ^ 2) (rmLatIdeal0_le_rmDualIdeal0 P he.1 he0 hc0 hv'.1)
  have h1 : (((ℓ ^ 2 : ℕ) : F)⁻¹ • v) 1 ∈ rmDualIdeal1 e (r ^ i * (r * r * n)) := hc ▸ inv_mul_mem_dual (ℓ ^ 2) (rmLatIdeal1_le_rmDualIdeal1 P he.1 he0 hc0 hv1)
  obtain ⟨ω, hω⟩ := exists_rmLevelLift_sub_mem P he hM X.τ₀ ((mem_rmDualLattice_periodMap_iff P he0 hM X.τ₀ _).mpr ⟨h0, h1⟩)
  have hE : rmComplexCmp γ (proj 2 t : rmAbVarPoints γ) = (X.u X.τ₀).expMap (rmLevelLift P e (r ^ i * (r * r * n)) X.τ₀ ω) :=
    hxv.trans (sub_eq_zero.mp ((map_sub _ _ _).symm.trans (((X.u X.τ₀).eq_zero_iff _).mp (X.u_lattice X.τ₀ ▸ hω)))).symm
  have hrat : rmPtsLinearEquiv γ (proj 2 t : rmAbVarPoints γ) = toUnit _ ≫ X.σ ω := by
    have h : rmComplexCmp γ ((rmPtsLinearEquiv γ).symm (toUnit _ ≫ X.σ ω)) = rmComplexCmp γ (proj 2 t : rmAbVarPoints γ) := gbc.pointEquiv.injective (by
      rw [pointEquiv_rmComplexCmp, LinearEquiv.apply_symm_apply, hE]; exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.σ ω) (toUnit_unique _ _)).trans (X.σ_at ω X.τ₀)))
    exact ((rmPtsLinearEquiv γ).symm_apply_eq.mp (rmComplexCmp_injective γ h)).symm
  have hfix : rmPointsGaloisAction γ g (proj 2 t : rmAbVarPoints γ) = proj 2 t := (rmPtsLinearEquiv γ).injective (by rw [rmPtsLinearEquiv_galois, hrat, ← Category.assoc]; exact congrArg (· ≫ X.σ ω) (toUnit_unique _ _))
  rw [mem_pow_smul_top_iff, map_sub, sub_eq_zero]; exact Subtype.ext ((coe_proj_rmGaloisRep γ ℓ g t 2).trans hfix)

end Lib.NumberTheory.SemistableReduction
