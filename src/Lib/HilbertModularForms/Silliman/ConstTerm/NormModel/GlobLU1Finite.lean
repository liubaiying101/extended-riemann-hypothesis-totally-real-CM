module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.GlobLU1Field
import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionFinite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Finite Dimensionality of `L_u1_glob(c)` over `K(M.Y c)` (`GlobLU1Finite`)

Proves `finiteDimensional_L_u1_glob` via `K1_Y` (`≃ K(U_1 c)`) and the linear span of a finite
`M.KGlob`-basis of `E_cyc M`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section GlobLU1Finite

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- `K(M.Y c)`-algebra structure on `Frac(FormalQSeries F (M_lev_glob M c) (E_cyc M))`. -/
@[instance_reducible]
def yGlobAlgFQEcyc
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
    Algebra (M.Y c).functionField (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
  ((qExpGlobToEcyc M c).comp (qExp_Y_glob M c)).toAlgebra

/-- `K1_qExp M c` viewed as an intermediate field over `(M.Y c).functionField`. -/
def K1_Y
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra (M.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
      yGlobAlgFQEcyc M c
    IntermediateField (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  let : IsDominant (u1ToUab M 𝔫 c) := isDominant_u1ToUab M 𝔫 c
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
    kGlobAlgFQEcyc M c
  let : Algebra (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
    yGlobAlgFQEcyc M c
  { carrier := K1_qExp M c
    mul_mem' := fun hx hy ↦ (K1_qExp M c).mul_mem hx hy
    one_mem' := (K1_qExp M c).one_mem
    add_mem' := fun hx hy ↦ (K1_qExp M c).add_mem hx hy
    zero_mem' := (K1_qExp M c).zero_mem
    algebraMap_mem' := fun y ↦ by
      change ((qExpGlobToEcyc M c).comp (qExp_Y_glob M c)) y ∈ K1_qExp M c
      rw [RingHom.comp_apply, qExpGlobToEcyc_comp_qExp_Y_glob]
      exact ⟨_, rfl⟩
    inv_mem' := fun {z} hz ↦ (K1_qExp M c).inv_mem hz }

lemma finiteDimensional_K1_Y
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra (M.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
      yGlobAlgFQEcyc M c
    FiniteDimensional (M.Y c).functionField ↥(K1_Y M c) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  let : IsDominant (u1ToUab M 𝔫 c) := isDominant_u1ToUab M 𝔫 c
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
    kGlobAlgFQEcyc M c
  let : Algebra (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
    yGlobAlgFQEcyc M c
  let : Algebra (M.Y c).functionField (U_1 M 𝔫 c).functionField :=
    ((dominantFunctionFieldMap (u1ToUab M 𝔫 c)).hom.comp (ψ_Y_to_Uab M c)).toAlgebra
  have : FiniteDimensional (M.Y c).functionField (U_1 M 𝔫 c).functionField :=
    finiteDimensional_U_1_over_Y M 𝔫 c
  let qY_alg : (U_1 M 𝔫 c).functionField →ₐ[(M.Y c).functionField] ↥(K1_Y M c) :=
    { toFun := fun u ↦ ⟨qExp_U1 M c u, ⟨u, rfl⟩⟩
      map_one' := Subtype.ext (qExp_U1 M c).map_one
      map_mul' := fun a b ↦ Subtype.ext ((qExp_U1 M c).map_mul a b)
      map_zero' := Subtype.ext (qExp_U1 M c).map_zero
      map_add' := fun a b ↦ Subtype.ext ((qExp_U1 M c).map_add a b)
      commutes' := fun y ↦ Subtype.ext (qExpGlobToEcyc_comp_qExp_Y_glob M c y).symm }
  let e1 := AlgEquiv.ofBijective qY_alg ⟨fun a b h ↦ (qExp_U1 M c).injective (congrArg Subtype.val h),
    fun ⟨_, u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩⟩
  exact Module.Finite.equiv e1.toLinearEquiv

private def spanMap_K1_E_cyc
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) {ι : Type*} [Fintype ι]
    (bE : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
      Module.Basis ι M.KGlob (E_cyc M)) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra (M.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
      yGlobAlgFQEcyc M c
    (ι → ↥(K1_Y M c)) →ₗ[(M.Y c).functionField]
      FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M)) :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
  let : Algebra (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
    yGlobAlgFQEcyc M c
  { toFun := fun v ↦ ∑ i, (v i).1 * constEcycHom M c (bE i)
    map_add' := fun u v ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (u i + v i).1 * _ = _
      rw [IntermediateField.coe_add, add_mul]
    map_smul' := fun y v ↦ by
      change (∑ i, (y • v i).1 * constEcycHom M c (bE i)) =
        algebraMap (M.Y c).functionField _ y * ∑ i, (v i).1 * constEcycHom M c (bE i)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (algebraMap (M.Y c).functionField (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) y *
          (v i).1) * constEcycHom M c (bE i) = _
      rw [mul_assoc] }

private lemma K_ext_subset_range_spanMap
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) {ι : Type*} [Fintype ι]
    (bE : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
      Module.Basis ι M.KGlob (E_cyc M)) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
      kGlobAlgFQEcyc M c
    letI : Algebra (M.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
      yGlobAlgFQEcyc M c
    ∀ z, z ∈ K_ext M c → z ∈ LinearMap.range (spanMap_K1_E_cyc M c bE) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
    kGlobAlgFQEcyc M c
  let : Algebra (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
    yGlobAlgFQEcyc M c
  let V := LinearMap.range (spanMap_K1_E_cyc M c bE)
  have hE_mem (e : E_cyc M) : constEcycHom M c e ∈ V := by
    refine ⟨fun i ↦ ⟨constKGlobEcycHom M c (bE.repr e i), (K1_qExp M c).algebraMap_mem _⟩, ?_⟩
    dsimp only [spanMap_K1_E_cyc]
    have he : e = ∑ i, kGlobToEcyc M (bE.repr e i) * bE i := by
      conv_lhs => rw [← bE.sum_repr e]
      rfl
    conv_rhs => rw [he, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul]; rfl
  have hK1_mul {u : FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))}
      (hu : u ∈ K1_qExp M c) {v} (hv : v ∈ V) : u * v ∈ V := by
    obtain ⟨c_v, rfl⟩ := hv
    refine ⟨fun i ↦ ⟨u * (c_v i).1, (K1_qExp M c).mul_mem hu (c_v i).2⟩, ?_⟩
    dsimp only [spanMap_K1_E_cyc]
    change (∑ i, (u * (c_v i).1) * constEcycHom M c (bE i)) =
      u * ∑ i, (c_v i).1 * constEcycHom M c (bE i)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
  have hK1_mem {u} (hu : u ∈ K1_qExp M c) : u ∈ V := by
    have h1 : (1 : FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) ∈ V := by
      simpa only [map_one] using hE_mem 1
    simpa only [mul_one] using hK1_mul hu h1
  have hV_mul {x y} (hx : x ∈ V) (hy : y ∈ V) : x * y ∈ V := by
    obtain ⟨cx, rfl⟩ := hx
    obtain ⟨cy, rfl⟩ := hy
    simp only [spanMap_K1_E_cyc, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_mul]
    refine V.sum_mem fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine V.sum_mem fun j _ ↦ ?_
    have hmul : ((cx i).1 * constEcycHom M c (bE i)) * ((cy j).1 * constEcycHom M c (bE j)) =
        ((cx i).1 * (cy j).1) * constEcycHom M c (bE i * bE j) := by
      rw [map_mul]; ring
    rw [hmul]
    exact hK1_mul ((K1_qExp M c).mul_mem (cx i).2 (cy j).2) (hE_mem _)
  have : FiniteDimensional (M.Y c).functionField ↥(K1_Y M c) := finiteDimensional_K1_Y M c
  have : FiniteDimensional (M.Y c).functionField (ι → ↥(K1_Y M c)) := Module.Finite.pi
  have : FiniteDimensional (M.Y c).functionField ↥V := Module.Finite.range (spanMap_K1_E_cyc M c bE)
  have hV_inv {x} (hx : x ∈ V) : x⁻¹ ∈ V := by
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]; exact V.zero_mem
    let mulX : ↥V →ₗ[(M.Y c).functionField] ↥V :=
      { toFun := fun v ↦ ⟨x * v.1, hV_mul hx v.2⟩
        map_add' := fun u v ↦ Subtype.ext (mul_add x u.1 v.1)
        map_smul' := fun r v ↦ Subtype.ext (mul_left_comm x _ v.1) }
    have hinj : Function.Injective mulX := fun u v huv ↦ Subtype.ext <|
      mul_left_cancel₀ hx0 (congrArg Subtype.val huv)
    have hsurj : Function.Surjective mulX := LinearMap.surjective_of_injective hinj
    have h1 : (1 : FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) ∈ V := by
      simpa only [map_one] using hE_mem 1
    obtain ⟨w, hw⟩ := hsurj ⟨1, h1⟩
    have hxw : x * w.1 = 1 := congrArg Subtype.val hw
    have hwinv : x⁻¹ = w.1 := inv_eq_of_mul_eq_one_right hxw
    rw [hwinv]; exact w.2
  let V_K : IntermediateField M.KGlob (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
    { carrier := V
      mul_mem' := hV_mul
      one_mem' := show (1 : FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) ∈ V by
        simpa only [map_one] using hE_mem 1
      add_mem' := fun hx hy ↦ V.add_mem hx hy
      zero_mem' := V.zero_mem
      algebraMap_mem' := fun k ↦ hK1_mem ((K1_qExp M c).algebraMap_mem k)
      inv_mem' := fun {x} hx ↦ hV_inv hx }
  exact fun z hz ↦ (sup_le (fun _ h ↦ hK1_mem h) (fun _ ⟨e, he⟩ ↦ he ▸ hE_mem e) :
    K_ext M c ≤ V_K) hz

theorem finiteDimensional_L_u1_glob
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : Algebra (M.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
      yGlobAlgFQGlob M c
    FiniteDimensional (M.Y c).functionField ↥(L_u1_glob M c) := by
  classical
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
  let : Algebra (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
    yGlobAlgFQGlob M c
  let : Algebra M.KGlob (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
    kGlobAlgFQEcyc M c
  let : Algebra (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
    yGlobAlgFQEcyc M c
  have : FiniteDimensional (M.Y c).functionField ↥(K1_Y M c) := finiteDimensional_K1_Y M c
  have : FiniteDimensional M.KGlob (E_cyc M) := finiteDimensional_E_cyc M
  let bE := Module.finBasis M.KGlob (E_cyc M)
  have : FiniteDimensional (M.Y c).functionField
      (Fin (Module.finrank M.KGlob (E_cyc M)) → ↥(K1_Y M c)) := Module.Finite.pi
  have : FiniteDimensional (M.Y c).functionField ↥(LinearMap.range (spanMap_K1_E_cyc M c bE)) :=
    Module.Finite.range (spanMap_K1_E_cyc M c bE)
  have hmem := K_ext_subset_range_spanMap M c bE
  let f : ↥(L_u1_glob M c) →ₗ[(M.Y c).functionField] ↥(LinearMap.range (spanMap_K1_E_cyc M c bE)) :=
    { toFun := fun x ↦ ⟨qExpGlobToEcyc M c x.1, hmem _ x.2⟩
      map_add' := fun x y ↦ Subtype.ext ((qExpGlobToEcyc M c).map_add x.1 y.1)
      map_smul' := fun y x ↦ Subtype.ext ((qExpGlobToEcyc M c).map_mul _ x.1) }
  exact Module.Finite.of_injective f fun x y hxy ↦
    Subtype.ext ((qExpGlobToEcyc M c).injective (congrArg Subtype.val hxy))

end GlobLU1Finite

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
