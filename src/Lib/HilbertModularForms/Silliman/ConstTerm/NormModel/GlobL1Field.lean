module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalQSeriesAlgClosed
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.DPrinGroup
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.GlobLU1Field
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.GlobLU1Finite
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.HaveI

/-!
# Global Descended Field `L₁_glob(c)` (`GlobL1Field`)

Builds:
1. `L1_glob_sub M c := fixedField (im(h1UnitSubgroup))` inside `L_u1_glob M c`, and `L1_glob M c`.
2. `finiteDimensional_L1_glob` over `(M.Y c).functionField`.
3. `isAlgClosedIn_L1_glob`: `M.KGlob` is algebraically closed in `L1_glob M c`.
4. `L1_glob_dPrinAct : D_prin(𝔓) →* Aut_{K(M.Y c)}(L1_glob M c)`.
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

section GlobL1Field

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- Fixed subfield `(L_u1_glob M c)^{im((𝓞 F)ˣ_+ → (𝓞 F / 𝔓)ˣ)}` inside `L_u1_glob M c`. -/
def L1_glob_sub
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : Algebra (M.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
      yGlobAlgFQGlob M c
    IntermediateField (M.Y c).functionField ↥(L_u1_glob M c) :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : Algebra (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
    yGlobAlgFQGlob M c
  IntermediateField.fixedField ((h1UnitSubgroup F (pPartIdeal p 𝔫)).map (L_u1_glob_unitAct M c))

/-- Global `Y₁^p(𝔫)_μ` function field `L₁_glob(c) := L_u1_glob(c)^{im((𝓞 F)ˣ_+ → (𝓞 F / 𝔓)ˣ)}`
inside `Frac(FormalQSeries F (M_lev_glob M c) M.KGlob)`. -/
def L1_glob
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : Algebra (M.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
      yGlobAlgFQGlob M c
    IntermediateField (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : Algebra (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
    yGlobAlgFQGlob M c
  (L1_glob_sub M c).map (L_u1_glob M c).val

lemma L1_glob_le_L_u1_glob
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : Algebra (M.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
      yGlobAlgFQGlob M c
    L1_glob M c ≤ L_u1_glob M c := by
  rintro _ ⟨u, _, rfl⟩
  exact u.2

theorem finiteDimensional_L1_glob
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : Algebra (M.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
      yGlobAlgFQGlob M c
    FiniteDimensional (M.Y c).functionField ↥(L1_glob M c) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : Algebra (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
    yGlobAlgFQGlob M c
  have : FiniteDimensional (M.Y c).functionField ↥(L_u1_glob M c) :=
    finiteDimensional_L_u1_glob M c
  exact Module.Finite.of_injective
    (IntermediateField.inclusion (L1_glob_le_L_u1_glob M c)).toLinearMap
    (IntermediateField.inclusion (L1_glob_le_L_u1_glob M c)).injective

/-- Canonical `M.KGlob`-algebra structure on `L1_glob M c`. -/
@[instance_reducible]
def kGlobAlgL1Glob
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : Algebra (M.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
      yGlobAlgFQGlob M c
    Algebra M.KGlob ↥(L1_glob M c) :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : Algebra (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
    yGlobAlgFQGlob M c
  ((algebraMap (M.Y c).functionField ↥(L1_glob M c)).comp (φK_Y_glob M c)).toAlgebra

/-- `M.KGlob` is algebraically closed inside `L1_glob M c`. -/
theorem isAlgClosedIn_L1_glob
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : Algebra (M.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
      yGlobAlgFQGlob M c
    letI : Algebra M.KGlob ↥(L1_glob M c) := kGlobAlgL1Glob M c
    ∀ x : ↥(L1_glob M c), IsIntegral M.KGlob x → x ∈ Set.range (algebraMap M.KGlob ↥(L1_glob M c)) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : Algebra (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
    yGlobAlgFQGlob M c
  let : Algebra M.KGlob ↥(L1_glob M c) := kGlobAlgL1Glob M c
  let : Algebra M.KGlob (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
    ((algebraMap (FormalQSeries F (M_lev_glob M c) M.KGlob) _).comp FormalQSeries.constHom).toAlgebra
  intro x ⟨p_x, hp_monic, hp_eval⟩
  have hcompat (k : M.KGlob) : (algebraMap M.KGlob ↥(L1_glob M c) k).1 =
      algebraMap M.KGlob (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) k :=
    qExp_Y_glob_φK M c k
  let valHom : ↥(L1_glob M c) →+* FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob) :=
    (L1_glob M c).val.toRingHom
  have hcompat' : valHom.comp (algebraMap M.KGlob ↥(L1_glob M c)) =
      algebraMap M.KGlob (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
    RingHom.ext hcompat
  have hx_int : IsIntegral M.KGlob x.1 := by
    refine ⟨p_x, hp_monic, ?_⟩
    change Polynomial.eval₂ (algebraMap M.KGlob _) (valHom x) p_x = 0
    rw [← hcompat', ← Polynomial.hom_eval₂ p_x (algebraMap M.KGlob ↥(L1_glob M c)) valHom x]
    exact (congrArg valHom hp_eval).trans (map_zero valHom)
  obtain ⟨k, hk⟩ := isAlgClosedIn_fractionRing_formalQSeries (M_lev_glob M c) M.KGlob x.1 hx_int
  exact ⟨k, Subtype.ext ((hcompat k).trans hk)⟩

lemma mem_L1_glob_sub_of_unitAct
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ)
    {u : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
      letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
      letI : Algebra (M.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
        yGlobAlgFQGlob M c
      ↥(L_u1_glob M c)}
    (hu : u ∈ L1_glob_sub M c) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : Algebra (M.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
      yGlobAlgFQGlob M c
    L_u1_glob_unitAct M c a u ∈ L1_glob_sub M c := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : Algebra (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
    yGlobAlgFQGlob M c
  change L_u1_glob_unitAct M c a u ∈ IntermediateField.fixedField _
  rw [IntermediateField.mem_fixedField_iff]
  intro g hg
  obtain ⟨h, hh, hgh⟩ := Subgroup.mem_map.mp hg
  rw [← hgh]
  have hmul1 : L_u1_glob_unitAct M c h (L_u1_glob_unitAct M c a u) =
      L_u1_glob_unitAct M c a (L_u1_glob_unitAct M c h u) := by
    have hm1 := congrArg (fun φ ↦ φ u) ((L_u1_glob_unitAct M c).map_mul h a).symm
    have hm2 := congrArg (fun φ ↦ φ u) ((L_u1_glob_unitAct M c).map_mul a h).symm
    rw [mul_comm h a] at hm1
    exact hm1.trans hm2.symm
  have hfix : L_u1_glob_unitAct M c h u = u := by
    have hu' : u ∈ IntermediateField.fixedField _ := hu
    rw [IntermediateField.mem_fixedField_iff] at hu'
    exact hu' (L_u1_glob_unitAct M c h) ⟨h, hh, rfl⟩
  exact hmul1.trans (congrArg (L_u1_glob_unitAct M c a) hfix)

/-- Action of `(𝓞 F / 𝔓)ˣ` on `L1_glob_sub M c`. -/
def L1_glob_sub_unitAct
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : Algebra (M.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
      yGlobAlgFQGlob M c
    (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ →*
      (↥(L1_glob_sub M c) ≃ₐ[(M.Y c).functionField] ↥(L1_glob_sub M c)) :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : Algebra (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
    yGlobAlgFQGlob M c
  { toFun := fun a ↦
      { toFun := fun u ↦ ⟨L_u1_glob_unitAct M c a u.1, mem_L1_glob_sub_of_unitAct M c a u.2⟩
        invFun := fun u ↦ ⟨L_u1_glob_unitAct M c a⁻¹ u.1, mem_L1_glob_sub_of_unitAct M c a⁻¹ u.2⟩
        left_inv := fun u ↦ Subtype.ext <| by
          change (L_u1_glob_unitAct M c a⁻¹ * L_u1_glob_unitAct M c a) u.1 =
            (1 : ↥(L_u1_glob M c) ≃ₐ[(M.Y c).functionField] ↥(L_u1_glob M c)) u.1
          rw [← (L_u1_glob_unitAct M c).map_mul, inv_mul_cancel, (L_u1_glob_unitAct M c).map_one]
        right_inv := fun u ↦ Subtype.ext <| by
          change (L_u1_glob_unitAct M c a * L_u1_glob_unitAct M c a⁻¹) u.1 =
            (1 : ↥(L_u1_glob M c) ≃ₐ[(M.Y c).functionField] ↥(L_u1_glob M c)) u.1
          rw [← (L_u1_glob_unitAct M c).map_mul, mul_inv_cancel, (L_u1_glob_unitAct M c).map_one]
        map_mul' := fun u v ↦ Subtype.ext ((L_u1_glob_unitAct M c a).map_mul' u.1 v.1)
        map_add' := fun u v ↦ Subtype.ext ((L_u1_glob_unitAct M c a).map_add' u.1 v.1)
        commutes' := fun y ↦ Subtype.ext ((L_u1_glob_unitAct M c a).commutes y) }
    map_one' := AlgEquiv.ext fun u ↦ Subtype.ext <|
      congrArg (fun φ ↦ φ u.1) (L_u1_glob_unitAct M c).map_one
    map_mul' := fun a b ↦ AlgEquiv.ext fun u ↦ Subtype.ext <|
      congrArg (fun φ ↦ φ u.1) ((L_u1_glob_unitAct M c).map_mul a b) }

/-- Equivalence `L1_glob_sub M c ≃ₐ[K(M.Y c)] L1_glob M c`. -/
def L1_glob_eSub
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : Algebra (M.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
      yGlobAlgFQGlob M c
    ↥(L1_glob_sub M c) ≃ₐ[(M.Y c).functionField] ↥(L1_glob M c) :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : Algebra (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
    yGlobAlgFQGlob M c
  let φSub : ↥(L1_glob_sub M c) →ₐ[(M.Y c).functionField] ↥(L1_glob M c) :=
    { toFun := fun u ↦ ⟨u.1.1, ⟨u, u.2, rfl⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  AlgEquiv.ofBijective φSub
    ⟨fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : ↥(L1_glob M c) ↦ z.1) h)),
     fun x ↦ by obtain ⟨u, hu, heq⟩ := x.2; exact ⟨⟨u, hu⟩, Subtype.ext heq⟩⟩

/-- Pure Galois-deck action of `D_prin(𝔓)` on `L1_glob M c` over `K(M.Y c)`. -/
def L1_glob_dPrinAct
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : Algebra (M.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
      yGlobAlgFQGlob M c
    (narrowRayToNarrowClass (pPartIdeal p 𝔫)).ker →*
      (↥(L1_glob M c) ≃ₐ[(M.Y c).functionField] ↥(L1_glob M c)) :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : Algebra (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
    yGlobAlgFQGlob M c
  let eSub := L1_glob_eSub M c
  let actUnit : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ →*
      (↥(L1_glob M c) ≃ₐ[(M.Y c).functionField] ↥(L1_glob M c)) :=
    { toFun := fun a ↦ (eSub.symm.trans (L1_glob_sub_unitAct M c a)).trans eSub
      map_one' := AlgEquiv.ext fun x ↦ by
        change eSub ((L1_glob_sub_unitAct M c 1) (eSub.symm x)) = x
        rw [(L1_glob_sub_unitAct M c).map_one]; exact eSub.apply_symm_apply x
      map_mul' := fun a b ↦ AlgEquiv.ext fun x ↦ by
        change eSub ((L1_glob_sub_unitAct M c (a * b)) (eSub.symm x)) =
          eSub ((L1_glob_sub_unitAct M c a) (eSub.symm (eSub ((L1_glob_sub_unitAct M c b) (eSub.symm x)))))
        rw [(L1_glob_sub_unitAct M c).map_mul, eSub.symm_apply_apply]; rfl }
  have hker : h1UnitSubgroup F (pPartIdeal p 𝔫) ≤ actUnit.ker := fun h hh ↦ by
    rw [MonoidHom.mem_ker]
    refine AlgEquiv.ext fun x ↦ ?_
    change eSub ((L1_glob_sub_unitAct M c h) (eSub.symm x)) = x
    have hsub1 : L1_glob_sub_unitAct M c h = 1 := AlgEquiv.ext fun u ↦ Subtype.ext <| by
      have hu' : u.1 ∈ IntermediateField.fixedField _ := u.2
      rw [IntermediateField.mem_fixedField_iff] at hu'
      exact hu' (L_u1_glob_unitAct M c h) ⟨h, hh, rfl⟩
    rw [hsub1]; exact eSub.apply_symm_apply x
  (QuotientGroup.lift (h1UnitSubgroup F (pPartIdeal p 𝔫)) actUnit hker).comp
    (dPrinEquivQuot F (pPartIdeal p 𝔫)).symm.toMonoidHom

end GlobL1Field

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
