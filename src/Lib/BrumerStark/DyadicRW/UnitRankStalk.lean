module

public import Lib.BrumerStark.DyadicRW.ConeCompare
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.TypeStar

/-!
# Fibre-dimension count for `DyadicPresentationData`

For any characteristic-zero field `K` receiving `ℤ[G]`, `K` is flat over `ℤ[G]` (through the
semisimple ring `ℚ[G]`), and the presentation `0 → U_{H,S,T} → V^θ → B^θ → ∇ → 0` together with
`0 → Cl_S^T(H) → ∇ → X_{H,S_∞ ∪ S} → 0` (`Cl` finite) gives
`dim (K ⊗ V^θ) + dim (K ⊗ X) = rank + dim (K ⊗ U_{H,S,T})` and `dim (K ⊗ B^θ) = rank`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.DyadicRW.UnitRankStalk

/-- A characteristic-zero field receiving `ℤ[G]` (`G` finite abelian) is flat over `ℤ[G]`. -/
theorem flat_of_charZero {G : Type} [CommGroup G] [Finite G] (K : Type*) [Field K] [CharZero K]
    [Algebra (MonoidAlgebra ℤ G) K] : Module.Flat (MonoidAlgebra ℤ G) K := by
  let f : G →* K := (algebraMap (MonoidAlgebra ℤ G) K : MonoidAlgebra ℤ G →* K).comp
    (MonoidAlgebra.of ℤ G)
  let _ : Algebra (MonoidAlgebra ℚ G) K := (MonoidAlgebra.lift ℚ K G f).toRingHom.toAlgebra
  have : IsScalarTower (MonoidAlgebra ℤ G) (MonoidAlgebra ℚ G) K := by
    refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
    have h : algebraMap (MonoidAlgebra ℤ G) K =
        (algebraMap (MonoidAlgebra ℚ G) K).comp (algebraMap (MonoidAlgebra ℤ G) (MonoidAlgebra ℚ G)) := by
      refine MonoidAlgebra.ringHom_ext (fun r ↦ ?_) (fun g ↦ ?_)
      · have h1 : MonoidAlgebra.single (1 : G) r = ((r : ℤ) : MonoidAlgebra ℤ G) := by
          rw [MonoidAlgebra.intCast_def, Int.cast_id]
        rw [h1, map_intCast, map_intCast]
      · simp [f, RingHom.algebraMap_toAlgebra, MonoidAlgebra.lift_single]
    exact congrArg (· x) h
  have : Module.Flat (MonoidAlgebra ℤ G) (MonoidAlgebra ℚ G) :=
    Module.Flat.isBaseChange ℤ (MonoidAlgebra ℤ G) ℚ (MonoidAlgebra ℚ G)
      (Algebra.IsPushout.out (R := ℤ) (S := MonoidAlgebra ℤ G) (R' := ℚ) (S' := MonoidAlgebra ℚ G))
  have : Module.Projective (MonoidAlgebra ℚ G) K := Module.projective_of_isSemisimpleRing _ _
  have : Module.Flat (MonoidAlgebra ℚ G) K := Module.Flat.of_projective
  exact Module.Flat.trans (MonoidAlgebra ℤ G) (MonoidAlgebra ℚ G) K

/-- A `ℤ[G]`-module which is finitely generated over `ℤ` is finitely generated over `ℤ[G]`. -/
theorem finite_asModule_of_V {G : Type} [Group G] (M : Rep ℤ G) [h : Module.Finite ℤ M.V] :
    Module.Finite (MonoidAlgebra ℤ G) M.ρ.asModule := by
  have hfg : AddGroup.FG M.V := by
    convert (@Module.Finite.iff_addGroup_fg M.V _).mp (by convert h; exact Subsingleton.elim _ _)
  have : Module.Finite ℤ M.ρ.asModule := Module.Finite.iff_addGroup_fg.mpr
    (AddGroup.fg_of_surjective (f := M.ρ.asModuleEquiv.symm.toAddMonoidHom)
      M.ρ.asModuleEquiv.symm.surjective)
  exact Module.Finite.of_restrictScalars_finite ℤ (MonoidAlgebra ℤ G) M.ρ.asModule

/-- If `A → B → C → 0` is exact and `K ⊗ A = 0`, then `K ⊗ B ≃ K ⊗ C`. -/
def linearEquiv_baseChange_of_exact_subsingleton
    {R A B C : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (K : Type*) [CommRing K] [Algebra R K]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hA : Subsingleton (K ⊗[R] A)) :
    (K ⊗[R] B) ≃ₗ[K] (K ⊗[R] C) := by
  have hex := lTensor_exact K hfg hg
  refine LinearEquiv.ofBijective (g.baseChange K) ⟨?_, LinearMap.lTensor_surjective K hg⟩
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := (hex x).mp hx
  rw [Subsingleton.elim y 0, map_zero]
  exact Submodule.zero_mem ⊥

/-- Dimension count along a four-term exact sequence `0 → A → B → C → D → 0` of vector spaces. -/
theorem finrank_exact4 {K A B C D : Type*} [Field K]
    [AddCommGroup A] [Module K A] [Module.Finite K A]
    [AddCommGroup B] [Module K B] [Module.Finite K B]
    [AddCommGroup C] [Module K C] [Module.Finite K C]
    [AddCommGroup D] [Module K D] [Module.Finite K D]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C) (h : C →ₗ[K] D)
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hgh : Function.Exact g h) (hh : Function.Surjective h) :
    Module.finrank K B + Module.finrank K D = Module.finrank K A + Module.finrank K C := by
  have h1 := (LinearMap.ker g).finrank_quotient_add_finrank
  have h2 := (LinearMap.ker h).finrank_quotient_add_finrank
  have hkf : LinearMap.ker g = LinearMap.range f := Submodule.ext hfg
  have hkg : LinearMap.ker h = LinearMap.range g := Submodule.ext hgh
  rw [LinearEquiv.finrank_eq g.quotKerEquivRange, hkf, f.finrank_range_of_inj hf] at h1
  rw [LinearEquiv.finrank_eq h.quotKerEquivRange, LinearMap.range_eq_top.mpr hh,
    finrank_top, hkg] at h2
  omega

/-- Torsion modules die after base change to a characteristic-zero field. -/
theorem subsingleton_tensor_of_torsion (K : Type*) [Field K] [CharZero K] {R M : Type*}
    [CommRing R] [Algebra R K] [AddCommGroup M] [Module R M]
    (hM : ∀ m : M, ∃ n : ℕ, n ≠ 0 ∧ n • m = 0) : Subsingleton (K ⊗[R] M) := by
  refine ⟨fun x y ↦ ?_⟩
  suffices h0 : ∀ z : K ⊗[R] M, z = 0 by rw [h0 x, h0 y]
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul k m =>
    obtain ⟨n, hn, hnm⟩ := hM m
    have hkill : (n : K) • (k ⊗ₜ[R] m) = 0 := by
      rw [Nat.cast_smul_eq_nsmul, ← TensorProduct.tmul_smul, hnm, TensorProduct.tmul_zero]
    exact (smul_eq_zero.mp hkill).resolve_left (Nat.cast_ne_zero.mpr hn)
  | add a b ha hb => rw [ha, hb, add_zero]

section Core

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- **Fibre-dimension count.** For a characteristic-zero field `K` receiving `ℤ[G]`:
`dim (K ⊗ B^θ) = rank` and `dim (K ⊗ V^θ) + dim (K ⊗ X) = rank + dim (K ⊗ U_{H,S,T})`. -/
theorem finrank_presentation (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (C : DyadicPlaceChoice F H) (P : DyadicPresentationData F H S T C)
    (K : Type*) [Field K] [CharZero K] [Algebra (MonoidAlgebra ℤ (GalG F H)) K] :
    Module.finrank K (K ⊗[MonoidAlgebra ℤ (GalG F H)] P.Bθ.ρ.asModule) = P.rank ∧
    Module.finrank K (K ⊗[MonoidAlgebra ℤ (GalG F H)] P.Vθ.ρ.asModule) +
        Module.finrank K (K ⊗[MonoidAlgebra ℤ (GalG F H)]
          degreeZeroPlacesModule F H Finset.univ S) =
      P.rank + Module.finrank K (K ⊗[MonoidAlgebra ℤ (GalG F H)]
        (smoothSUnitsRep F H S T).ρ.asModule) := by
  let ZG := MonoidAlgebra ℤ (GalG F H)
  have : Module.Flat ZG K := flat_of_charZero K
  have hu_inj : Function.Injective (P.uToV.baseChange K) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ P.uToV_injective
  have hEx_uv : Function.Exact (P.uToV.baseChange K) (P.vToB.baseChange K) :=
    Module.Flat.lTensor_exact K P.exact_uV_vB
  have hEx_vb : Function.Exact (P.vToB.baseChange K) (P.bToNablaFull.baseChange K) :=
    Module.Flat.lTensor_exact K P.exact_vB_bN
  have hb_surj : Function.Surjective (P.bToNablaFull.baseChange K) :=
    LinearMap.lTensor_surjective K P.bToNablaFull_surjective
  let eB0_1 : ((K ⊗[ZG] P.Bθ.ρ.asModule) × K) ≃ₗ[K] (K ⊗[ZG] (P.Bθ.ρ.asModule × ZG)) :=
    ((LinearEquiv.refl K _).prodCongr (TensorProduct.AlgebraTensorModule.rid ZG K K).symm).trans
      (TensorProduct.prodRight ZG K K P.Bθ.ρ.asModule ZG).symm
  let eB0_2 : (K ⊗[ZG] (P.Bθ.ρ.asModule × ZG)) ≃ₗ[K] (K ⊗[ZG] (Fin (P.rank + 1) → ZG)) :=
    P.Bθ_stablyFree.baseChange ZG K _ _
  let eB0_3 : (K ⊗[ZG] (Fin (P.rank + 1) → ZG)) ≃ₗ[K] (Fin (P.rank + 1) → K) :=
    TensorProduct.piScalarRight ZG K K (Fin (P.rank + 1))
  let eB : ((K ⊗[ZG] P.Bθ.ρ.asModule) × K) ≃ₗ[K] (Fin (P.rank + 1) → K) :=
    eB0_1.trans (eB0_2.trans eB0_3)
  have : Module.Finite K (K ⊗[ZG] P.Bθ.ρ.asModule) :=
    Module.Finite.of_surjective (LinearMap.fst K _ K ∘ₗ eB.symm.toLinearMap)
      ((LinearMap.fst_surjective (R := K) (M := K ⊗[ZG] P.Bθ.ρ.asModule) (M₂ := K)).comp
        eB.symm.surjective)
  have hB : Module.finrank K (K ⊗[ZG] P.Bθ.ρ.asModule) = P.rank := by
    have h := eB.finrank_eq
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] at h
    omega
  have : Module.Finite ℤ P.Vθ.V := P.fg_Vθ
  have : Module.Finite ZG P.Vθ.ρ.asModule := finite_asModule_of_V P.Vθ
  have : Module.Finite K (K ⊗[ZG] P.Vθ.ρ.asModule) := inferInstance
  have : Module.Finite K (K ⊗[ZG] (smoothSUnitsRep F H S T).ρ.asModule) :=
    Module.Finite.of_injective (P.uToV.baseChange K) hu_inj
  have : Module.Finite K (K ⊗[ZG] P.nablaFull) :=
    Module.Finite.of_surjective (P.bToNablaFull.baseChange K) hb_surj
  have hsum := finrank_exact4 (P.uToV.baseChange K) (P.vToB.baseChange K)
    (P.bToNablaFull.baseChange K) hu_inj hEx_uv hEx_vb hb_surj
  have : Finite (RayClassGroupS F H S T) := Quotient.finite _
  have hCl : Subsingleton (K ⊗[ZG] rayClassSModule F H S T) := by
    refine subsingleton_tensor_of_torsion K fun m ↦ ⟨Nat.card (RayClassGroupS F H S T),
      Nat.card_pos.ne', ?_⟩
    have : Fintype (RayClassGroupS F H S T) := Fintype.ofFinite _
    apply (rayClassSRep F H S T).asModuleEquiv.injective
    rw [map_nsmul, map_zero]
    apply Additive.toMul.injective
    change (Additive.toMul ((rayClassSRep F H S T).asModuleEquiv m)) ^
      Nat.card (RayClassGroupS F H S T) = 1
    simp only [Nat.card_eq_fintype_card, pow_card_eq_one]
  have eNX : (K ⊗[ZG] P.nablaFull) ≃ₗ[K] (K ⊗[ZG] degreeZeroPlacesModule F H Finset.univ S) :=
    linearEquiv_baseChange_of_exact_subsingleton K P.clToNablaFull P.nablaFullToX
      P.exact_cl_nablaFull_X P.nablaFullToX_surjective hCl
  refine ⟨hB, ?_⟩
  rw [← eNX.finrank_eq]
  dsimp only [ZG] at hsum hB ⊢
  omega

end Core

end Lib.BrumerStark.DyadicRW.UnitRankStalk
