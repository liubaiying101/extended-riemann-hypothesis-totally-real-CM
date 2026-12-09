module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.CompositumExtension
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.DisjointCompositumField
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitQExpDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionQExpEquiv
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.SplitIfs

/-!
# Global Cyclotomic Compositum Field `K_ext(c)` and Galois Action

For `M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) ...` and `c : NarrowClassGroup F`, builds:
1. `K1_qExp M c`, `E_cyc_qExp M c`, and `K_ext M c := K1_qExp M c ⊔ E_cyc_qExp M c` inside
   `Frac(FormalQSeries F (M_lev M c) (E_cyc M))`.
2. `K_ext_galAct M c : Gal(E_cyc M / M.KGlob) →* (↥(K_ext M c) ≃ₐ[M.KGlob] ↥(K_ext M c))`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  New
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section GlobCompositumField

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- Base `M.KGlob`-algebra structure on `(U_1 M 𝔫 c).functionField`. -/
@[instance_reducible]
def kGlobAlgKU1 (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
    Algebra M.KGlob (U_1 M 𝔫 c).functionField :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  let : IsDominant (u1ToUab M 𝔫 c) := isDominant_u1ToUab M 𝔫 c
  (((dominantFunctionFieldMap (u1ToUab M 𝔫 c)).hom.comp (ψ_Y_to_Uab M c)).comp
    (φK_Y_glob M c)).toAlgebra

/-- Base `M.KGlob`-algebra structure on `Frac(FormalQSeries F M_lev (E_cyc M))`. -/
@[instance_reducible]
def kGlobAlgFQEcyc (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) :=
  (constKGlobEcycHom M c).toAlgebra

/-- `M.KGlob`-algebra embedding `K(U_1 c) →ₐ[M.KGlob] Frac(FormalQSeries F M_lev (E_cyc M))`. -/
def qExpU1AlgHom (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
    letI : Algebra M.KGlob (U_1 M 𝔫 c).functionField := kGlobAlgKU1 M c
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
    (U_1 M 𝔫 c).functionField →ₐ[M.KGlob] FractionRing (FormalQSeries F M_lev (E_cyc M)) :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  let : IsDominant (u1ToUab M 𝔫 c) := isDominant_u1ToUab M 𝔫 c
  let : Algebra M.KGlob (U_1 M 𝔫 c).functionField := kGlobAlgKU1 M c
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
  { toRingHom := qExp_U1 M c
    commutes' := fun k ↦
      RingHom.congr_fun (kGlobToEcyc_comp_qExp_Y_glob_φK M c) k }

/-- `M.KGlob`-algebra embedding `E_cyc M →ₐ[M.KGlob] Frac(FormalQSeries F M_lev (E_cyc M))`. -/
def constEcycAlgHom (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
    E_cyc M →ₐ[M.KGlob] FractionRing (FormalQSeries F M_lev (E_cyc M)) :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
  { toRingHom := constEcycHom M c
    commutes' := fun _ ↦ rfl }

/-- Subfield `qExp_U1(K(U_1 c))` inside `Frac(FormalQSeries F M_lev (E_cyc M))`. -/
def K1_qExp (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
    IntermediateField M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : Algebra M.KGlob (U_1 M 𝔫 c).functionField := kGlobAlgKU1 M c
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
  (qExpU1AlgHom M c).fieldRange

/-- Subfield `constEcycHom(E_cyc M)` inside `Frac(FormalQSeries F M_lev (E_cyc M))`. -/
def E_cyc_qExp (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
    IntermediateField M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
  (constEcycAlgHom M c).fieldRange

/-- Compositum `K_ext(c) := K1_qExp(c) ⊔ E_cyc_qExp(c)` inside `Frac(FormalQSeries F M_lev (E_cyc M))`. -/
def K_ext (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
    IntermediateField M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
  K1_qExp M c ⊔ E_cyc_qExp M c

lemma isGalois_E_cyc_qExp
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
    IsGalois M.KGlob ↥(E_cyc_qExp M c) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
  have : IsGalois M.KGlob (E_cyc M) := isGalois_E_cyc M
  let e : E_cyc M ≃ₐ[M.KGlob] ↥(E_cyc_qExp M c) :=
    (AlgEquiv.ofInjectiveField (constEcycAlgHom M c)).trans
      (Subalgebra.equivOfEq _ _ rfl)
  exact IsGalois.of_algEquiv e

lemma finiteDimensional_E_cyc_qExp
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
    FiniteDimensional M.KGlob ↥(E_cyc_qExp M c) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
  have : FiniteDimensional M.KGlob (E_cyc M) := finiteDimensional_E_cyc M
  let e : E_cyc M ≃ₐ[M.KGlob] ↥(E_cyc_qExp M c) :=
    (AlgEquiv.ofInjectiveField (constEcycAlgHom M c)).trans
      (Subalgebra.equivOfEq _ _ rfl)
  exact Module.Finite.equiv e.toLinearEquiv

lemma K1_qExp_inf_E_cyc_qExp
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
    K1_qExp M c ⊓ E_cyc_qExp M c = ⊥ := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
  let : Algebra M.KGlob (U_1 M 𝔫 c).functionField := kGlobAlgKU1 M c
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
  rw [eq_bot_iff]
  rintro x ⟨hx₁, hx₂⟩
  change x ∈ (qExpU1AlgHom M c).fieldRange at hx₁
  change x ∈ (constEcycAlgHom M c).fieldRange at hx₂
  rw [AlgHom.mem_fieldRange] at hx₁ hx₂
  obtain ⟨y, hy⟩ := hx₁
  obtain ⟨e, he⟩ := hx₂
  have hq : (muTorsQExpData M c).qExp_U1 y = constEcycHom M c e :=
    (hy : qExp_U1 M c y = x).trans he.symm
  obtain ⟨k, hk⟩ := qExp_U1_fieldRange_inter_const_Ecyc M c hq
  rw [IntermediateField.mem_bot]
  refine ⟨k, ?_⟩
  change constKGlobEcycHom M c k = x
  rw [← he, constKGlobEcycHom, RingHom.comp_apply, hk]; rfl

lemma K_ext_algEquiv_ext
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F)
    {φ₁ φ₂ : letI : IsDomain M.OGlob := M.isDomain_OGlob
      let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
      letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
      letI : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
      ↥(K_ext M c) ≃ₐ[M.KGlob] ↥(K_ext M c)}
    (h1 : ∀ x : K1_qExp M c, φ₁ ⟨x.1, (le_sup_left : K1_qExp M c ≤ K_ext M c) x.2⟩ =
        φ₂ ⟨x.1, (le_sup_left : K1_qExp M c ≤ K_ext M c) x.2⟩)
    (h2 : ∀ e : E_cyc_qExp M c, φ₁ ⟨e.1, (le_sup_right : E_cyc_qExp M c ≤ K_ext M c) e.2⟩ =
        φ₂ ⟨e.1, (le_sup_right : E_cyc_qExp M c ≤ K_ext M c) e.2⟩) :
    φ₁ = φ₂ := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
  ext ⟨z, hz⟩
  let S_eq : IntermediateField M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) :=
    { carrier := {w | ∃ hw : w ∈ K_ext M c, φ₁ ⟨w, hw⟩ = φ₂ ⟨w, hw⟩}
      mul_mem' := fun {u v} ⟨hu, hfu⟩ ⟨hv, hfv⟩ ↦ ⟨(K_ext M c).mul_mem hu hv, by
        change φ₁ (⟨u, hu⟩ * ⟨v, hv⟩) = φ₂ (⟨u, hu⟩ * ⟨v, hv⟩)
        rw [map_mul, map_mul, hfu, hfv]⟩
      one_mem' := ⟨(K_ext M c).one_mem, by
        change φ₁ 1 = φ₂ 1
        rw [map_one, map_one]⟩
      add_mem' := fun {u v} ⟨hu, hfu⟩ ⟨hv, hfv⟩ ↦ ⟨(K_ext M c).add_mem hu hv, by
        change φ₁ (⟨u, hu⟩ + ⟨v, hv⟩) = φ₂ (⟨u, hu⟩ + ⟨v, hv⟩)
        rw [map_add, map_add, hfu, hfv]⟩
      zero_mem' := ⟨(K_ext M c).zero_mem, by
        change φ₁ 0 = φ₂ 0
        rw [map_zero, map_zero]⟩
      algebraMap_mem' := fun a ↦ ⟨(K_ext M c).algebraMap_mem a, by
        change φ₁ (algebraMap M.KGlob ↥(K_ext M c) a) = φ₂ (algebraMap M.KGlob ↥(K_ext M c) a)
        rw [φ₁.commutes, φ₂.commutes]⟩
      inv_mem' := fun {u} ⟨hu, hfu⟩ ↦ ⟨(K_ext M c).inv_mem hu, by
        change φ₁ (⟨u, hu⟩⁻¹) = φ₂ (⟨u, hu⟩⁻¹)
        rw [map_inv₀, map_inv₀, hfu]⟩ }
  have hle : K_ext M c ≤ S_eq := sup_le
    (fun w hw ↦ ⟨(le_sup_left : K1_qExp M c ≤ K_ext M c) hw, h1 ⟨w, hw⟩⟩)
    (fun w hw ↦ ⟨(le_sup_right : E_cyc_qExp M c ≤ K_ext M c) hw, h2 ⟨w, hw⟩⟩)
  obtain ⟨_, hEq⟩ := hle hz
  exact congrArg Subtype.val hEq

/-- Galois action of `Gal(E_cyc M / M.KGlob)` on `K_ext(c)` induced by coefficientwise
`mapFracFormalQSeries`. -/
def K_ext_galAct (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
    (E_cyc M ≃ₐ[M.KGlob] E_cyc M) →* (↥(K_ext M c) ≃ₐ[M.KGlob] ↥(K_ext M c)) := by
  classical
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : Algebra M.KGlob (U_1 M 𝔫 c).functionField := kGlobAlgKU1 M c
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) := kGlobAlgFQEcyc M c
  have hconst_fix (σ : E_cyc M ≃ₐ[M.KGlob] E_cyc M) (k : M.KGlob) :
      mapFracFormalQSeries M_lev σ.toRingEquiv.toRingHom.injective (constKGlobEcycHom M c k) =
        constKGlobEcycHom M c k := by
    dsimp only [constKGlobEcycHom, constEcycHom]
    simp only [RingHom.comp_apply]
    rw [mapFracFormalQSeries_algebraMap]
    refine congrArg (algebraMap _ _) (FormalQSeries.ext (funext fun ν ↦ ?_))
    change σ (if ν = PosSupport.zero _ then kGlobToEcyc M k else 0) =
      if ν = PosSupport.zero _ then kGlobToEcyc M k else 0
    split_ifs
    · exact σ.commutes k
    · exact map_zero σ
  have hmem (σ : E_cyc M ≃ₐ[M.KGlob] E_cyc M) {z : FractionRing (FormalQSeries F M_lev (E_cyc M))}
      (hz : z ∈ K_ext M c) :
      mapFracFormalQSeries M_lev σ.toRingEquiv.toRingHom.injective z ∈ K_ext M c := by
    let σ_alg : FractionRing (FormalQSeries F M_lev (E_cyc M)) →ₐ[M.KGlob]
        FractionRing (FormalQSeries F M_lev (E_cyc M)) :=
      { toRingHom := mapFracFormalQSeries M_lev σ.toRingEquiv.toRingHom.injective
        commutes' := hconst_fix σ }
    let S_st : IntermediateField M.KGlob (FractionRing (FormalQSeries F M_lev (E_cyc M))) :=
      (K_ext M c).comap σ_alg
    have hK₁ : K1_qExp M c ≤ S_st := by
      rintro w hw
      change w ∈ (qExpU1AlgHom M c).fieldRange at hw
      rw [AlgHom.mem_fieldRange] at hw
      obtain ⟨y, rfl⟩ := hw
      obtain ⟨u_σ, hσ⟩ := sigma_qExp_U1 M c σ
      have h1 := RingHom.congr_fun hσ y
      simp only [RingHom.comp_apply] at h1
      change mapFracFormalQSeries M_lev σ.toRingEquiv.toRingHom.injective (qExp_U1 M c y) ∈ K_ext M c
      rw [h1]
      exact (le_sup_left : K1_qExp M c ≤ K_ext M c) ⟨dominantFunctionFieldMap _ y, rfl⟩
    have hE' : E_cyc_qExp M c ≤ S_st := by
      rintro w hw
      change w ∈ (constEcycAlgHom M c).fieldRange at hw
      rw [AlgHom.mem_fieldRange] at hw
      obtain ⟨e, rfl⟩ := hw
      change mapFracFormalQSeries M_lev σ.toRingEquiv.toRingHom.injective (constEcycHom M c e) ∈ K_ext M c
      have he_eq : mapFracFormalQSeries M_lev σ.toRingEquiv.toRingHom.injective (constEcycHom M c e) =
          constEcycHom M c (σ e) := by
        dsimp only [constEcycHom]
        rw [RingHom.comp_apply, mapFracFormalQSeries_algebraMap]
        refine congrArg (algebraMap _ _) (FormalQSeries.ext (funext fun ν ↦ ?_))
        change σ (if ν = PosSupport.zero _ then e else 0) = if ν = PosSupport.zero _ then σ e else 0
        split_ifs <;> simp
      rw [he_eq]
      exact (le_sup_right : E_cyc_qExp M c ≤ K_ext M c) ⟨σ e, rfl⟩
    exact (sup_le hK₁ hE' : K_ext M c ≤ S_st) hz
  have hcomp (σ₁ σ₂ : E_cyc M ≃ₐ[M.KGlob] E_cyc M)
      (z : FractionRing (FormalQSeries F M_lev (E_cyc M))) :
      mapFracFormalQSeries M_lev σ₁.toRingEquiv.toRingHom.injective
        (mapFracFormalQSeries M_lev σ₂.toRingEquiv.toRingHom.injective z) =
      mapFracFormalQSeries M_lev (σ₁ * σ₂).toRingEquiv.toRingHom.injective z := by
    have h1 : (mapFracFormalQSeries M_lev σ₁.toRingEquiv.toRingHom.injective).comp
        (mapFracFormalQSeries M_lev σ₂.toRingEquiv.toRingHom.injective) =
        mapFracFormalQSeries M_lev (σ₁ * σ₂).toRingEquiv.toRingHom.injective :=
      IsFractionRing.ringHom_ext (A := FormalQSeries F M_lev (E_cyc M)) fun s ↦ by
        simp only [RingHom.comp_apply, mapFracFormalQSeries_algebraMap]
        exact congrArg (algebraMap _ _) (FormalQSeries.ext (funext fun ν ↦ rfl))
    exact RingHom.congr_fun h1 z
  have hid (z : FractionRing (FormalQSeries F M_lev (E_cyc M))) :
      mapFracFormalQSeries M_lev (1 : E_cyc M ≃ₐ[M.KGlob] E_cyc M).toRingEquiv.toRingHom.injective z = z := by
    have h1 : mapFracFormalQSeries M_lev
        (1 : E_cyc M ≃ₐ[M.KGlob] E_cyc M).toRingEquiv.toRingHom.injective = RingHom.id _ :=
      IsFractionRing.ringHom_ext (A := FormalQSeries F M_lev (E_cyc M)) fun s ↦ by
        simp only [mapFracFormalQSeries_algebraMap, RingHom.id_apply]
        exact congrArg (algebraMap _ _) (FormalQSeries.ext (funext fun ν ↦ rfl))
    exact RingHom.congr_fun h1 z
  refine
    { toFun := fun σ ↦
        { toFun := fun z ↦ ⟨mapFracFormalQSeries M_lev σ.toRingEquiv.toRingHom.injective z.1, hmem σ z.2⟩
          invFun := fun z ↦ ⟨mapFracFormalQSeries M_lev σ⁻¹.toRingEquiv.toRingHom.injective z.1, hmem σ⁻¹ z.2⟩
          left_inv := fun ⟨z, _⟩ ↦ Subtype.ext <| by
            dsimp only; rw [hcomp σ⁻¹ σ z]; simp only [inv_mul_cancel]; exact hid z
          right_inv := fun ⟨z, _⟩ ↦ Subtype.ext <| by
            dsimp only; rw [hcomp σ σ⁻¹ z]; simp only [mul_inv_cancel]; exact hid z
          map_mul' := fun u v ↦ Subtype.ext
            ((mapFracFormalQSeries M_lev σ.toRingEquiv.toRingHom.injective).map_mul u.1 v.1)
          map_add' := fun u v ↦ Subtype.ext
            ((mapFracFormalQSeries M_lev σ.toRingEquiv.toRingHom.injective).map_add u.1 v.1)
          commutes' := fun k ↦ Subtype.ext (hconst_fix σ k) }
      map_one' := AlgEquiv.ext fun ⟨z, _⟩ ↦ Subtype.ext (hid z)
      map_mul' := fun σ₁ σ₂ ↦ AlgEquiv.ext fun ⟨z, _⟩ ↦ Subtype.ext (hcomp σ₁ σ₂ z).symm }

end GlobCompositumField

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
