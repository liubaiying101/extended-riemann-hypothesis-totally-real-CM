module

public import Lib.BrumerStark.DyadicRW.ConeCompare
public import Lib.BrumerStark.Interface.RitterWeissDatum
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.RepresentationTheory.Homological.TateCohomology.Projective.Basic

/-!
# Freeness of `U_{H,S,T}`, projectivity of `V^θ`, and semilocality of `ℤ_2[G]⁻`

Auxiliary proofs for `Lib.BrumerStark.DyadicRW.UnitRank`:

* `moduleFree_smoothSUnits_aux`: under Condition (1) the `(S, T)`-units are free over `ℤ`.
* `projective_Vθ_of_presentationData_aux`: `V^θ` is projective over `ℤ[G]` (Nakayama–Rim).
* `finite_maximalSpectrum_twoMinusGroupRing_aux`: `ℤ_2[G]⁻` has finitely many maximal ideals.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.DyadicRW

section GeneralRank

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsAbelianGalois F H]

omit [IsAbelianGalois F H] in
/-- Under Condition (1), a torsion element of `U_{H,S,T}` is trivial. -/
theorem smoothSUnits_eq_one_of_pow_eq_one {S T : Finset (HeightOneSpectrum (𝓞 F))}
    (hC : NoRootsOfUnityCongOne F H T) (u₀ : smoothSUnits F H S T) {n : ℕ} (hn : n ≠ 0)
    (hpow : u₀.1 ^ n = 1) : u₀ = 1 := by
  have hpowH : (u₀.1 : H) ^ n = 1 := congrArg Units.val hpow
  have hζ_int : IsIntegral ℤ (u₀.1 : H) :=
    ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C _ hn, by simp [hpowH]⟩
  have hζinv_int : IsIntegral ℤ ((u₀.1⁻¹ : Hˣ) : H) :=
    ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C _ hn, by simp [inv_pow, hpowH]⟩
  let hζ_mem : (u₀.1 : H) ∈ integralClosure ℤ H := hζ_int
  let hζinv_mem : ((u₀.1⁻¹ : Hˣ) : H) ∈ integralClosure ℤ H := hζinv_int
  let ζ₀ : 𝓞 H := ⟨(u₀.1 : H), hζ_mem⟩
  let ζ₀_inv : 𝓞 H := ⟨((u₀.1⁻¹ : Hˣ) : H), hζinv_mem⟩
  let ζ : (𝓞 H)ˣ :=
    ⟨ζ₀, ζ₀_inv,
      RingOfIntegers.ext (by
        rw [RingOfIntegers.coe_eq_algebraMap, map_mul, RingOfIntegers.coe_eq_algebraMap, map_one]
        simp [ζ₀, ζ₀_inv]),
      RingOfIntegers.ext (by
        rw [RingOfIntegers.coe_eq_algebraMap, map_mul, RingOfIntegers.coe_eq_algebraMap, map_one]
        simp [ζ₀, ζ₀_inv])⟩
  have hfin : IsOfFinOrder ζ :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, Units.ext (Subtype.ext (by
      change (u₀.1 : H) ^ n = 1; exact hpowH))⟩
  have hcong : ∀ v ∈ T, ∀ w : HeightOneSpectrum (𝓞 H),
      w.under (𝓞 F) = v → (ζ : 𝓞 H) - 1 ∈ w.asIdeal := by
    intro v hv w hw
    have hdvd : w.asIdeal ∣ (smoothingModulusT F H T).finitePart := by
      refine dvd_trans (Ideal.dvd_iff_le.mpr ?_) (Finset.dvd_prod_of_mem _ hv)
      rw [rayIdeal, ← hw]
      exact Ideal.map_comap_le
    have hlt := (mem_congruenceSubgroup.mp u₀.2.2).valuation_sub_one_lt_one hdvd
    exact (w.valuation_lt_one_iff_mem (K := H) ((ζ : 𝓞 H) - 1)).1
      (show w.valuation H (algebraMap (𝓞 H) H ((ζ : 𝓞 H) - 1)) < 1 by
        change w.valuation H ((u₀.1 : H) - 1) < 1; exact hlt)
  have hζ1 : ζ = 1 := hC ζ hfin hcong
  exact Subtype.ext (Units.ext (by
    change (u₀.1 : H) = 1
    exact congrArg (fun a : (𝓞 H)ˣ ↦ ((a : 𝓞 H) : H)) hζ1))

omit [IsAbelianGalois F H] in
/-- Under Condition (1), `n • u = 0` with `n ≠ 0` forces `u = 0` in `U_{H,S,T}`. -/
theorem smoothSUnitsRep_eq_zero_of_nsmul_eq_zero {S T : Finset (HeightOneSpectrum (𝓞 F))}
    (hC : NoRootsOfUnityCongOne F H T) (u : (smoothSUnitsRep F H S T).V) {n : ℕ} (hn : n ≠ 0)
    (hnu : n • u = 0) : u = 0 := by
  let u₀ : smoothSUnits F H S T := Additive.toMul u
  have hpow : u₀.1 ^ n = 1 :=
    congrArg (fun y : smoothSUnits F H S T ↦ y.1) (congrArg Additive.toMul hnu)
  exact Additive.toMul.injective (smoothSUnits_eq_one_of_pow_eq_one F H hC u₀ hn hpow)

omit [IsAbelianGalois F H] in
/-- `U_{H,S,T}` is finitely generated over `ℤ`. -/
theorem moduleFinite_smoothSUnitsRep (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    Module.Finite ℤ (smoothSUnitsRep F H S T).V := by
  let _ : Finite ↥(primesAbove (𝓞 F) (𝓞 H) (S : Set _)) :=
    (primesAbove_finite (𝓞 F) (𝓞 H) (Set.toFinite _)).to_subtype
  have : AddGroup.FG (Additive ↥((primesAbove (𝓞 F) (𝓞 H) (S : Set _)).unit H)) :=
    AddGroup.fg_iff_mul_fg.mpr inferInstance
  have : Module.Finite ℤ (Additive ↥((primesAbove (𝓞 F) (𝓞 H) (S : Set _)).unit H)) :=
    Module.Finite.iff_addGroup_fg.mpr this
  let f := (Subgroup.inclusion (inf_le_left : smoothSUnits F H S T ≤ _)).toAdditive
  have hf : Function.Injective f := fun a b hab ↦ Additive.toMul.injective (Subtype.ext
    (congrArg (fun x : Additive ↥((primesAbove (𝓞 F) (𝓞 H) (S : Set _)).unit H) ↦
      (x.toMul : Hˣ)) hab))
  have h : AddGroup.FG (smoothSUnitsRep F H S T).V :=
    Module.Finite.iff_addGroup_fg.mp (Module.Finite.of_injective f.toIntLinearMap hf)
  convert (@Module.Finite.iff_addGroup_fg (smoothSUnitsRep F H S T).V _).mpr h
  exact Subsingleton.elim _ _

omit [IsAbelianGalois F H] in
/-- Under Condition (1) (`NoRootsOfUnityCongOne F H T`), the `(S, T)`-units `U_{H, S, T}` are
torsion-free, hence free over `ℤ`. -/
theorem moduleFree_smoothSUnits_aux (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hC : NoRootsOfUnityCongOne F H T) :
    Module.Free ℤ (smoothSUnitsRep F H S T).V := by
  have := moduleFinite_smoothSUnitsRep F H S T
  have hdiv : HasUniqueDiv (smoothSUnitsRep F H S T).V :=
    ⟨fun n hn a b hab ↦ sub_eq_zero.mp (smoothSUnitsRep_eq_zero_of_nsmul_eq_zero F H hC _ hn
      (by rw [smul_sub]; exact sub_eq_zero.mpr hab))⟩
  have : Module.IsTorsionFree ℤ (smoothSUnitsRep F H S T).V := by
    convert (inferInstance :
      @Module.IsTorsionFree ℤ (smoothSUnitsRep F H S T).V _ _ (AddCommGroup.toIntModule _))
    exact Subsingleton.elim _ _
  exact Module.free_of_finite_type_torsion_free'

omit [IsAbelianGalois F H] in
/-- A stably free `ℤ[G]`-module has unique division by nonzero naturals. -/
theorem nsmul_eq_zero_of_stablyFree {G M : Type} [Group G] [AddCommGroup M]
    [Module (MonoidAlgebra ℤ G) M] {r : ℕ}
    (e : (M × MonoidAlgebra ℤ G) ≃ₗ[MonoidAlgebra ℤ G] (Fin r → MonoidAlgebra ℤ G))
    (b : M) {n : ℕ} (hn : n ≠ 0) (hb : n • b = 0) : b = 0 := by
  have h1 : n • e (b, 0) = 0 := by rw [← map_nsmul, Prod.smul_mk, hb, smul_zero, Prod.mk_zero_zero,
    map_zero]
  have := HasUniqueDiv.of_isTorsionFree ℤ (Fin r → MonoidAlgebra ℤ G)
  have h2 : e (b, 0) = 0 := nsmul_right_injective hn (by simp only [h1, smul_zero])
  have h3 : ((b, 0) : M × MonoidAlgebra ℤ G) = 0 := e.injective (by rw [h2, map_zero])
  exact congrArg Prod.fst h3

/-- `V^θ` is torsion-free over `ℤ` under Condition (1). -/
theorem eq_zero_of_nsmul_eq_zero_Vθ {S T : Finset (HeightOneSpectrum (𝓞 F))}
    (hC : NoRootsOfUnityCongOne F H T) {C : DyadicPlaceChoice F H}
    (P : DyadicPresentationData F H S T C) (x : P.Vθ.ρ.asModule) {n : ℕ} (hn : n ≠ 0)
    (hx : n • x = 0) : x = 0 := by
  have hBx : P.vToB x = 0 := nsmul_eq_zero_of_stablyFree P.Bθ_stablyFree _ hn
    (by rw [← map_nsmul, hx, map_zero])
  obtain ⟨u, hu⟩ := (P.exact_uV_vB x).1 hBx
  have hnu : n • u = 0 := P.uToV_injective (by rw [map_nsmul, hu, hx, map_zero])
  have hu0 : u = 0 := ((smoothSUnitsRep F H S T).ρ.asModuleEquiv.map_eq_zero_iff).mp
    (smoothSUnitsRep_eq_zero_of_nsmul_eq_zero F H hC _ hn (by rw [← map_nsmul, hnu, map_zero]))
  rw [← hu, hu0, map_zero]

/-- By Nakayama–Rim (`Rep.projective_of_isZero_res`), under Condition (1) the module `P.Vθ` is
projective over `ℤ[G]`. -/
theorem projective_Vθ_of_presentationData_aux (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hC : NoRootsOfUnityCongOne F H T) (C : DyadicPlaceChoice F H)
    (P : DyadicPresentationData F H S T C) :
    Module.Projective (MonoidAlgebra ℤ (GalG F H)) P.Vθ.ρ.asModule := by
  have : Module.Finite ℤ P.Vθ.V := P.fg_Vθ
  have hdiv : HasUniqueDiv P.Vθ.V :=
    ⟨fun n hn a b hab ↦ sub_eq_zero.mp ((P.Vθ.ρ.asModuleEquiv.symm.map_eq_zero_iff).mp
      (eq_zero_of_nsmul_eq_zero_Vθ F H hC P _ hn
        (by rw [← map_nsmul, smul_sub, sub_eq_zero.mpr hab, map_zero])))⟩
  have : Module.IsTorsionFree ℤ P.Vθ.V := by
    convert (inferInstance : @Module.IsTorsionFree ℤ P.Vθ.V _ _ (AddCommGroup.toIntModule _))
    exact Subsingleton.elim _ _
  have : Module.Free ℤ P.Vθ.V := Module.free_of_finite_type_torsion_free'
  exact Rep.projective_of_isZero_res
    (fun _p hp ↦ Or.inr (PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp hp).irreducible))
    P.Vθ P.ct_Vθ

end GeneralRank

section DyadicRank

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- `ℤ_2[G]⁻` is a finite `ℤ_2`-module. -/
theorem finite_padicInt_twoMinusGroupRing :
    Module.Finite ℤ_[2] (twoMinusGroupRing F H) := by
  have : Module.Finite ℤ_[2] (MonoidAlgebra ℤ_[2] (H ≃ₐ[F] H)) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (H ≃ₐ[F] H) ℤ_[2])
  exact Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ ℤ_[2] _).toLinearMap Ideal.Quotient.mk_surjective

/-- The dyadic minus group ring `ℤ_2[G]⁻` is finite over the local ring `ℤ_2`, hence has finitely
many maximal ideals. -/
theorem finite_maximalSpectrum_twoMinusGroupRing_aux :
    Finite (MaximalSpectrum (twoMinusGroupRing F H)) := by
  let R := twoMinusGroupRing F H
  have : Module.Finite ℤ_[2] R := finite_padicInt_twoMinusGroupRing F H
  let 𝔪 := IsLocalRing.maximalIdeal ℤ_[2]
  let I : Ideal R := 𝔪.map (algebraMap ℤ_[2] R)
  have hI_le : ∀ M : MaximalSpectrum R, I ≤ M.asIdeal := by
    intro M
    have hcomap_max : (M.asIdeal.comap (algebraMap ℤ_[2] R)).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap ℤ_[2] R)
        (IsIntegral.of_finite ℤ_[2]) M.asIdeal
    rw [Ideal.map_le_iff_le_comap, IsLocalRing.eq_maximalIdeal hcomap_max]
  let : Algebra (ℤ_[2] ⧸ 𝔪) (R ⧸ I) :=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.le_comap_map : 𝔪 ≤ I.comap (algebraMap ℤ_[2] R))
  have : IsScalarTower ℤ_[2] (ℤ_[2] ⧸ 𝔪) (R ⧸ I) :=
    IsScalarTower.of_algebraMap_smul fun r x ↦ Quotient.inductionOn x fun _ ↦ rfl
  have : Module.Finite ℤ_[2] (R ⧸ I) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ_[2] I).toLinearMap Ideal.Quotient.mk_surjective
  have : Module.Finite (ℤ_[2] ⧸ 𝔪) (R ⧸ I) :=
    Module.Finite.of_restrictScalars_finite ℤ_[2] (ℤ_[2] ⧸ 𝔪) (R ⧸ I)
  have : Finite (ℤ_[2] ⧸ 𝔪) :=
    Finite.of_equiv (ZMod 2) PadicInt.residueField.symm.toEquiv
  have : Finite (R ⧸ I) := Module.finite_of_finite (ℤ_[2] ⧸ 𝔪)
  have : Finite (Ideal (R ⧸ I)) := Finite.of_injective SetLike.coe SetLike.coe_injective
  refine Finite.of_injective (fun M : MaximalSpectrum R ↦ M.asIdeal.map (Ideal.Quotient.mk I)) ?_
  intro M₁ M₂ hM
  apply MaximalSpectrum.ext
  have hrestore (M : MaximalSpectrum R) :
      (M.asIdeal.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = M.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    change M.asIdeal ⊔ RingHom.ker (Ideal.Quotient.mk I) = M.asIdeal
    rw [Ideal.mk_ker]
    exact sup_eq_left.mpr (hI_le M)
  rw [← hrestore M₁, ← hrestore M₂]
  exact congrArg (Ideal.comap (Ideal.Quotient.mk I)) hM

end DyadicRank

end Lib.BrumerStark.DyadicRW
