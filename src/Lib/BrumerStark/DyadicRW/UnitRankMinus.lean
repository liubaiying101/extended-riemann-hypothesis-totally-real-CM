module

public import Lib.BrumerStark.RitterWeiss.Module
import Lib.Adelic.Adeles.Basic
import Lib.BrumerStark.DyadicRW.UnitRankStalk
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.ClassFieldTheory.Global.OrdinaryUnits
import TauCeti.NumberTheory.ClassFieldTheory.Global.SUnitsValuation

/-!
# Minus part of `U_{H,S,T}` over a field

For a characteristic-zero field `K` receiving `ℤ[G]` on which complex conjugation `c` acts as `-1`
(an "odd" fibre), `K ⊗ U_{H,S,T} ≃ K ⊗ ℤ[S_H]`: `(𝓞 H)ˣ` dies (for a CM field `u / c(u)` is a root
of unity), `U_{H,S,T} ⊆ U_{H,S}` has finite index (`S ∩ T = ∅`), and the valuation map
`U_{H,S} → ℤ[S_H]` has finite cokernel (class group).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.DyadicRW.UnitRankStalk

/-- If `c` acts as `-1` on `K` and `M` is killed by `n (1 - c)`, then `K ⊗ M = 0`. -/
theorem subsingleton_tensor_of_conj_torsion {G : Type} [CommGroup G] (c : G)
    (K : Type*) [Field K] [CharZero K] [Algebra (MonoidAlgebra ℤ G) K]
    (hcK : algebraMap (MonoidAlgebra ℤ G) K (MonoidAlgebra.single c (1 : ℤ)) = -1)
    {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    (hM : ∀ m : M, ∃ n : ℕ, n ≠ 0 ∧
      n • (m - MonoidAlgebra.single c (1 : ℤ) • m) = 0) :
    Subsingleton (K ⊗[MonoidAlgebra ℤ G] M) := by
  refine ⟨fun x y ↦ ?_⟩
  suffices h0 : ∀ z : K ⊗[MonoidAlgebra ℤ G] M, z = 0 by rw [h0 x, h0 y]
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul k m =>
    obtain ⟨n, hn, hnm⟩ := hM m
    have hcm : k ⊗ₜ[MonoidAlgebra ℤ G]
        (MonoidAlgebra.single c (1 : ℤ) • m) =
        -(k ⊗ₜ[MonoidAlgebra ℤ G] m) := by
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, hcK, neg_one_mul, TensorProduct.neg_tmul]
    have hsub : (2 : ℕ) • (k ⊗ₜ[MonoidAlgebra ℤ G] m) =
        k ⊗ₜ[MonoidAlgebra ℤ G]
          (m - MonoidAlgebra.single c (1 : ℤ) • m) := by
      rw [TensorProduct.tmul_sub, hcm, sub_neg_eq_add, two_nsmul]
    have hkill : ((n * 2 : ℕ) : K) • (k ⊗ₜ[MonoidAlgebra ℤ G] m) = 0 := by
      rw [Nat.cast_smul_eq_nsmul, mul_smul, hsub, ← TensorProduct.tmul_smul, hnm,
        TensorProduct.tmul_zero]
    exact (smul_eq_zero.mp hkill).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hn two_ne_zero))
  | add a b ha hb => rw [ha, hb, add_zero]

/-- An injection with cokernel killed by `m ≠ 0` becomes an isomorphism over a char-0 field. -/
def linearEquiv_baseChange_of_finiteCokernel
    (K : Type*) [Field K] [CharZero K] {R A B : Type*} [CommRing R] [Algebra R K]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (hf : Function.Injective f)
    {m : ℕ} (hm0 : m ≠ 0) (hm : ∀ b : B, m • b ∈ LinearMap.range f) :
    (K ⊗[R] A) ≃ₗ[K] (K ⊗[R] B) := by
  let gFun : B → A := fun b ↦ (hm b).choose
  let g : B →ₗ[R] A :=
    { toFun := gFun
      map_add' := fun b₁ b₂ ↦ hf (by
        rw [map_add, (hm (b₁ + b₂)).choose_spec, (hm b₁).choose_spec, (hm b₂).choose_spec,
          smul_add])
      map_smul' := fun r b ↦ hf (by
        rw [map_smul, (hm (r • b)).choose_spec, (hm b).choose_spec, smul_comm]; rfl) }
  have hfg : ∀ b, f (g b) = m • b := fun b ↦ (hm b).choose_spec
  have hgf : ∀ a, g (f a) = m • a := fun a ↦ hf (by rw [hfg, map_nsmul])
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  refine LinearEquiv.ofLinearMap (f.baseChange K) ((m : K)⁻¹ • g.baseChange K) ?_ ?_
  · apply LinearMap.restrictScalars_injective R
    apply TensorProduct.ext
    apply LinearMap.ext₂
    intro k b
    change (f.baseChange K) (((m : K)⁻¹ • g.baseChange K) (k ⊗ₜ[R] b)) = k ⊗ₜ[R] b
    simp only [LinearMap.smul_apply, LinearMap.baseChange_tmul, map_smul, hfg,
      TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hmK,
      one_smul]
  · apply LinearMap.restrictScalars_injective R
    apply TensorProduct.ext
    apply LinearMap.ext₂
    intro k a
    change ((m : K)⁻¹ • g.baseChange K) ((f.baseChange K) (k ⊗ₜ[R] a)) = k ⊗ₜ[R] a
    simp only [LinearMap.smul_apply, LinearMap.baseChange_tmul, hgf,
      TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hmK,
      one_smul]

section MinusUnits

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- On an odd characteristic-zero fibre `K` (`c ↦ -1`), `K ⊗ U_{H,S,T}` and `K ⊗ ℤ[S_H]` have the
same dimension. -/
theorem finrank_smoothSUnits_eq_finrank_perm (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hST : Disjoint S T)
    (K : Type*) [Field K] [CharZero K] [Algebra (MonoidAlgebra ℤ (GalG F H)) K]
    (hcK : algebraMap (MonoidAlgebra ℤ (GalG F H)) K
      (MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) = -1) :
    Module.finrank K (K ⊗[MonoidAlgebra ℤ (GalG F H)] (smoothSUnitsRep F H S T).ρ.asModule) =
      Module.finrank K (K ⊗[MonoidAlgebra ℤ (GalG F H)] (Rep.ofMulAction ℤ (GalG F H)
        ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F))))).ρ.asModule) := by
  let G := GalG F H
  let ZG := MonoidAlgebra ℤ G
  let SramSet : Set (HeightOneSpectrum (𝓞 F)) := S
  let SramH := ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) SramSet)
  let PermSram := Rep.ofMulAction ℤ G SramH
  let SramHSet := HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) SramSet
  have hSubPrimeTo : SramHSet.unit H ≤ primeToSubgroup (smoothingModulusT F H T) := by
    classical
    intro u hu w hw
    rw [Set.mem_compl_iff, not_not, Finset.mem_coe, Modulus.mem_support_iff] at hw
    change w.asIdeal ∣ ∏ t ∈ T, rayIdeal F H t at hw
    apply (Set.mem_unit_iff SramHSet H).mp hu w; intro hwS
    have hvS : HeightOneSpectrum.under (𝓞 F) w ∈ S :=
      (mem_primesAbove_iff (𝓞 F) (𝓞 H) SramSet w).1 hwS
    have hvT : HeightOneSpectrum.under (𝓞 F) w ∈ T := by
      have hprod : ∀ U : Finset (HeightOneSpectrum (𝓞 F)),
          (∏ t ∈ U, rayIdeal F H t) ≤ w.asIdeal → ∃ t ∈ U, rayIdeal F H t ≤ w.asIdeal := by
        intro U hU
        induction U using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty, Ideal.one_eq_top, top_le_iff] at hU
          exact absurd hU w.isPrime.ne_top
        | @insert t U ht ih =>
          rw [Finset.prod_insert ht] at hU
          rcases w.isPrime.mul_le.mp hU with ht' | hU'
          · exact ⟨t, Finset.mem_insert_self t U, ht'⟩
          · obtain ⟨t', ht'U, ht'⟩ := ih hU'
            exact ⟨t', Finset.mem_insert_of_mem ht'U, ht'⟩
      obtain ⟨t, htT, hle_ray⟩ := hprod T (Ideal.dvd_iff_le.mp hw)
      have hle : t.asIdeal ≤ (HeightOneSpectrum.under (𝓞 F) w).asIdeal :=
        Ideal.map_le_iff_le_comap.mp hle_ray
      have hvt : t = HeightOneSpectrum.under (𝓞 F) w :=
        HeightOneSpectrum.ext (t.isMaximal.eq_of_le
          (HeightOneSpectrum.under (𝓞 F) w).isPrime.ne_top hle)
      exact hvt ▸ htT
    exact Finset.disjoint_left.mp hST hvS hvT
  let mIdx := ((congruenceSubgroup (smoothingModulusT F H T)).subgroupOf
    (primeToSubgroup (smoothingModulusT F H T))).index
  have hmIdx_pos : mIdx ≠ 0 := by
    have := congruenceSubgroup_finiteIndex (smoothingModulusT F H T)
    exact Subgroup.index_ne_zero_of_finite
  let uToSLin : (smoothSUnitsRep F H S T).ρ.asModule →ₗ[ZG] (sUnitsRep H SramSet).ρ.asModule :=
    (Rep.equivalenceModuleMonoidAlgebra.functor.map (Rep.ofHom
      (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
        (Subgroup.inclusion (inf_le_left : smoothSUnits F H S T ≤
          SramHSet.unit H)).toAdditive.toIntLinearMap
        fun _ _ ↦ rfl))).hom
  have eUS : (K ⊗[ZG] (smoothSUnitsRep F H S T).ρ.asModule) ≃ₗ[K]
      (K ⊗[ZG] (sUnitsRep H SramSet).ρ.asModule) := by
    refine linearEquiv_baseChange_of_finiteCokernel K uToSLin
      (fun a b hab ↦ (smoothSUnitsRep F H S T).ρ.asModuleEquiv.injective <|
        Additive.toMul.injective <| Subtype.ext <|
          congrArg (fun z : (sUnitsRep H SramSet).ρ.asModule ↦
            ((Additive.toMul ((sUnitsRep H SramSet).ρ.asModuleEquiv z) : SramHSet.unit H) : Hˣ)) hab)
      hmIdx_pos fun b ↦ ?_
    let u : SramHSet.unit H := Additive.toMul ((sUnitsRep H SramSet).ρ.asModuleEquiv b)
    have hpow : (⟨u.1, hSubPrimeTo u.2⟩ : primeToSubgroup (smoothingModulusT F H T)) ^ mIdx ∈
        (congruenceSubgroup (smoothingModulusT F H T)).subgroupOf
          (primeToSubgroup (smoothingModulusT F H T)) := Subgroup.pow_index_mem _ _
    refine ⟨(smoothSUnitsRep F H S T).ρ.asModuleEquiv.symm
      (Additive.ofMul ⟨u.1 ^ mIdx, pow_mem u.2 mIdx, hpow⟩), ?_⟩
    apply (sUnitsRep H SramSet).ρ.asModuleEquiv.injective
    apply Additive.toMul.injective
    apply Subtype.ext
    rfl
  let valLin : (sUnitsRep H SramSet).ρ.asModule →ₗ[ZG] PermSram.ρ.asModule :=
    (Rep.equivalenceModuleMonoidAlgebra.functor.map
      (TauCeti.ClassFieldTheory.sUnitsValuation (K := F) (L := H) S)).hom
  let u0ToULin : (sUnitsRep H (∅ : Set (HeightOneSpectrum (𝓞 F)))).ρ.asModule →ₗ[ZG]
      (sUnitsRep H SramSet).ρ.asModule :=
    (Rep.equivalenceModuleMonoidAlgebra.functor.map (Rep.ofHom
      (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
        (Subgroup.inclusion (Set.unit_mono H
          (primesAbove_mono (𝓞 F) (𝓞 H) (Set.empty_subset SramSet)))).toAdditive.toIntLinearMap
        fun _ _ ↦ rfl))).hom
  have hU0_sub : Subsingleton (K ⊗[ZG] (sUnitsRep H (∅ : Set (HeightOneSpectrum (𝓞 F)))).ρ.asModule) := by
    refine subsingleton_tensor_of_conj_torsion (cmConjAut F H) K hcK fun m ↦ ?_
    let iso := (TauCeti.ClassFieldTheory.sUnitsEmptyIsoUnits (K := F) (L := H)).hom
    let u₀ : (𝓞 H)ˣ := Additive.toMul (iso.hom ((sUnitsRep H (∅ : Set (HeightOneSpectrum (𝓞 F)))).ρ.asModuleEquiv m))
    let cu₀ : (𝓞 H)ˣ := Units.mapEquiv
      (RingOfIntegers.mapRingEquiv (cmConjAut F H).toRingEquiv).toMulEquiv u₀
    let ζ : (𝓞 H)ˣ := u₀ * cu₀⁻¹
    have hζ_fin : IsOfFinOrder ζ := (NumberField.Units.mem_torsion (K := H)).mpr fun w ↦ by
      change w ((ζ : 𝓞 H) : H) = 1
      have h1 : algebraMap (𝓞 H) H (u₀ : 𝓞 H) = (u₀ : H) := rfl
      have h2 : algebraMap (𝓞 H) H (cu₀ : 𝓞 H) = cmConjAut F H (u₀ : H) := rfl
      have hinv : algebraMap (𝓞 H) H ((cu₀⁻¹ : (𝓞 H)ˣ) : 𝓞 H) = (cmConjAut F H (u₀ : H))⁻¹ :=
        eq_inv_of_mul_eq_one_left (by
          rw [← h2, ← map_mul]; change algebraMap (𝓞 H) H ((cu₀⁻¹ * cu₀ : (𝓞 H)ˣ) : 𝓞 H) = 1
          rw [inv_mul_cancel, Units.val_one, map_one])
      change w (algebraMap (𝓞 H) H ((u₀ : 𝓞 H) * (cu₀⁻¹ : (𝓞 H)ˣ))) = 1
      rw [map_mul, h1, hinv]
      rw [map_mul, map_inv₀]
      have hwc : w (cmConjAut F H (u₀ : H)) = w (u₀ : H) :=
        NumberField.IsCMField.infinitePlace_complexConj H w (u₀ : H)
      have hu0_ne : algebraMap (𝓞 H) H (u₀ : 𝓞 H) ≠ 0 := by
        simp [Units.ne_zero]
      rw [hwc, mul_inv_cancel₀ ((map_ne_zero w).mpr hu0_ne)]
    obtain ⟨n, hn, hζn⟩ := isOfFinOrder_iff_pow_eq_one.mp hζ_fin
    refine ⟨n, hn.ne', ?_⟩
    apply (sUnitsRep H (∅ : Set (HeightOneSpectrum (𝓞 F)))).ρ.asModuleEquiv.injective
    rw [map_nsmul, map_sub, map_zero]
    apply (Rep.mono_iff_injective iso).1 inferInstance
    rw [map_nsmul, map_sub, map_zero]
    have hm_hom : iso.hom ((sUnitsRep H (∅ : Set (HeightOneSpectrum (𝓞 F)))).ρ.asModuleEquiv m) =
        Additive.ofMul u₀ := rfl
    have hc_hom : iso.hom ((sUnitsRep H (∅ : Set (HeightOneSpectrum (𝓞 F)))).ρ.asModuleEquiv
        (MonoidAlgebra.single (cmConjAut F H) (1 : ℤ) • m)) = Additive.ofMul cu₀ := by
      rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one]
      rw [Rep.hom_comm_apply iso (cmConjAut F H)]; rfl
    rw [hc_hom, hm_hom]
    apply Additive.toMul.injective
    change Additive.toMul (n • (Additive.ofMul u₀ - Additive.ofMul cu₀ : Additive (𝓞 H)ˣ)) =
      Additive.toMul (0 : Additive (𝓞 H)ˣ)
    rw [toMul_nsmul, toMul_sub, toMul_ofMul, toMul_ofMul, toMul_zero]
    exact hζn
  have eSRange : (K ⊗[ZG] (sUnitsRep H SramSet).ρ.asModule) ≃ₗ[K]
      (K ⊗[ZG] LinearMap.range valLin) := by
    refine linearEquiv_baseChange_of_exact_subsingleton K u0ToULin valLin.rangeRestrict
      (fun x ↦ ?_) valLin.surjective_rangeRestrict hU0_sub
    constructor
    · intro hx
      let ux : Additive (SramHSet.unit H) := (sUnitsRep H SramSet).ρ.asModuleEquiv x
      have hker : ux.toMul ∈ (Set.unitValuation (primesAbove (𝓞 F) (𝓞 H) SramSet) H).ker := by
        rw [MonoidHom.mem_ker]; ext w
        have hw := congrArg (fun z : MonoidAlgebra ℤ SramH ↦ z.coeff w)
          (congrArg PermSram.ρ.asModuleEquiv (congrArg Subtype.val hx))
        change ((TauCeti.ClassFieldTheory.sUnitsValuation (K := F) (L := H) S).hom ux).coeff w = 0 at hw
        rw [TauCeti.ClassFieldTheory.coeff_sUnitsValuation] at hw
        exact Multiplicative.toAdd.injective hw
      rw [Set.unitValuation_ker, Subgroup.mem_subgroupOf] at hker
      rw [← primesAbove_empty (𝓞 F) (𝓞 H)] at hker
      refine ⟨(sUnitsRep H (∅ : Set (HeightOneSpectrum (𝓞 F)))).ρ.asModuleEquiv.symm
        (Additive.ofMul ⟨ux.toMul.1, hker⟩), ?_⟩
      apply (sUnitsRep H SramSet).ρ.asModuleEquiv.injective; rfl
    · rintro ⟨a, rfl⟩; apply Subtype.ext
      apply PermSram.ρ.asModuleEquiv.injective
      refine MonoidAlgebra.ext (Finsupp.ext fun w ↦ ?_)
      let ua : Additive (SramHSet.unit H) := (sUnitsRep H SramSet).ρ.asModuleEquiv (u0ToULin a)
      have ha : (ua.toMul : Hˣ) ∈ (∅ : Set (HeightOneSpectrum (𝓞 H))).unit H := by
        rw [← primesAbove_empty (𝓞 F) (𝓞 H)]
        let aa : Additive ((primesAbove (𝓞 F) (𝓞 H) ∅).unit H) :=
          (sUnitsRep H (∅ : Set (HeightOneSpectrum (𝓞 F)))).ρ.asModuleEquiv a
        exact aa.toMul.2
      have hker : ua.toMul ∈ (Set.unitValuation (primesAbove (𝓞 F) (𝓞 H) SramSet) H).ker := by
        rw [Set.unitValuation_ker, Subgroup.mem_subgroupOf]; exact ha
      rw [MonoidHom.mem_ker] at hker
      simp only [ZeroMemClass.coe_zero, map_zero, MonoidAlgebra.coeff_zero]
      change ((TauCeti.ClassFieldTheory.sUnitsValuation (K := F) (L := H) S).hom ua).coeff w = 0
      rw [TauCeti.ClassFieldTheory.coeff_sUnitsValuation]
      exact congrArg (fun f ↦ Multiplicative.toAdd (f w)) hker
  have eRangeS : (K ⊗[ZG] LinearMap.range valLin) ≃ₗ[K] (K ⊗[ZG] PermSram.ρ.asModule) := by
    have : Finite SramH := (primesAbove_finite (𝓞 F) (𝓞 H) S.finite_toSet).to_subtype
    let hH := Nat.card (ClassGroup (𝓞 H))
    refine linearEquiv_baseChange_of_finiteCokernel K (LinearMap.range valLin).subtype
      (LinearMap.range valLin).injective_subtype (Nat.card_pos (α := ClassGroup (𝓞 H))).ne'
      fun y ↦ ?_
    let f : SramH → Multiplicative ℤ := fun w ↦
      Multiplicative.ofAdd ((PermSram.ρ.asModuleEquiv y).coeff w)
    obtain ⟨u, hu⟩ := TauCeti.pow_mem_range_unitValuation (𝓞 H) H SramHSet hH
      (fun _ ↦ pow_card_eq_one') f
    let uRep : (sUnitsRep H SramSet).ρ.asModule :=
      (sUnitsRep H SramSet).ρ.asModuleEquiv.symm (Additive.ofMul u)
    refine ⟨⟨valLin uRep, ⟨uRep, rfl⟩⟩, ?_⟩
    apply PermSram.ρ.asModuleEquiv.injective
    refine MonoidAlgebra.ext (Finsupp.ext fun w ↦ ?_)
    have huw := congrArg Multiplicative.toAdd (congrFun hu w)
    let u' : Additive ((primesAbove (𝓞 F) (𝓞 H) (↑S : Set _)).unit H) := Additive.ofMul u
    change ((TauCeti.ClassFieldTheory.sUnitsValuation (K := F) (L := H) S).hom u').coeff w =
      hH • (PermSram.ρ.asModuleEquiv y).coeff w
    rw [TauCeti.ClassFieldTheory.coeff_sUnitsValuation, nsmul_eq_mul]
    simpa [u', f] using huw
  exact (eUS ≪≫ₗ eSRange ≪≫ₗ eRangeS).finrank_eq

end MinusUnits

end Lib.BrumerStark.DyadicRW.UnitRankStalk
