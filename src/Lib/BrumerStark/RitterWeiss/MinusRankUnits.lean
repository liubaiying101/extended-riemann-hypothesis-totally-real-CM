module

public import Lib.BrumerStark.RitterWeiss.RichData
public import Lib.BrumerStark.Statement.OddTarget
import Lib.Adelic.Adeles.Basic
import Lib.BrumerStark.RitterWeiss.MinusRankField
import Lib.BrumerStark.RitterWeiss.MinusRing
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.NumberTheory.ClassFieldTheory.Global.OrdinaryUnits
import TauCeti.NumberTheory.ClassFieldTheory.Global.SUnitsValuation

/-!
# `S`-Units versus `∇` over Characteristic-Zero Fields (DK Lemma A.4)

Proves `finrank_sUnits_eq_finrank_nabla_over_field`: for a characteristic-zero field `K` over
`R = ℤ_ℓ[G]⁻`, the base changes `K ⊗ U_{H,Sram,T}` and `K ⊗ ∇` have the same `K`-dimension.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.RitterWeiss

variable (ℓ : ℕ) [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- For any characteristic-zero field `K` receiving `R = ℤ_ℓ[G]⁻`, `K ⊗ U_{H,Sram,T}` and
`K ⊗ ∇` have the same `K`-dimension (both isomorphic to `K ⊗ ℤ[Sram_H]`, since `(𝓞 H)ˣ` vanishes
on the minus part of a CM field and `Cl_{Sram}^T(H)` is finite). -/
theorem finrank_sUnits_eq_finrank_nabla_over_field (hℓ_odd : ℓ ≠ 2)
    {C : PlaceChoice F H}
    (Sram T : Finset (HeightOneSpectrum (𝓞 F))) (rd : RichDiagram F H Sram T C)
    (K : Type) [Field K] [CharZero K] [Algebra (ellMinusGroupRing F H ℓ) K]
    [Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) K]
    [IsScalarTower (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ) K] :
    Module.finrank K (K ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
        (smoothSUnitsRep F H Sram T).ρ.asModule) =
      Module.finrank K (K ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] rd.rw.nabla.ρ.asModule) := by
  let G := H ≃ₐ[F] H
  let ZG := MonoidAlgebra ℤ G
  let R := ellMinusGroupRing F H ℓ
  let SramSet : Set (HeightOneSpectrum (𝓞 F)) := Sram
  let SramH := ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) SramSet)
  let PermSram := Rep.ofMulAction ℤ G SramH
  -- Part 1: `K ⊗[ZG] ∇ ≃ₗ[K] K ⊗[ZG] PermSram`
  have hCl_sub : Subsingleton (K ⊗[ZG] (Rep.of (rayClassSRep F H Sram T)).ρ.asModule) := by
    refine subsingleton_tensor_of_cmConjAut_torsion ℓ F H K fun m ↦ ?_
    let n := Nat.card (RayClassGroupS F H Sram T)
    have : Fintype (RayClassGroupS F H Sram T) := Fintype.ofFinite _
    have hkill : n • (m : (Rep.of (rayClassSRep F H Sram T)).ρ.asModule) = 0 := by
      apply (rayClassSRep F H Sram T).asModuleEquiv.injective
      rw [map_nsmul, map_zero]
      apply Additive.toMul.injective
      change (Additive.toMul ((rayClassSRep F H Sram T).asModuleEquiv m)) ^ n = 1
      simp only [n, Nat.card_eq_fintype_card, pow_card_eq_one]
    exact ⟨n, Nat.card_pos.ne', by rw [smul_sub, hkill, smul_comm, hkill, smul_zero, sub_self]⟩
  have eNablaX : (K ⊗[ZG] rd.rw.nabla.ρ.asModule) ≃ₗ[K]
      (K ⊗[ZG] (degreeZeroPlacesRep F H Sram).ρ.asModule) :=
    linearEquiv_baseChange_of_exact_subsingleton K
      (Rep.equivalenceModuleMonoidAlgebra.functor.map rd.rw.clToNabla).hom
      (Rep.equivalenceModuleMonoidAlgebra.functor.map rd.rw.nablaToX).hom
      ((Rep.exact_iff_function_exact _).1 rd.rw.p1_shortExact.exact)
      ((Rep.epi_iff_surjective rd.rw.nablaToX).1 rd.rw.p1_shortExact.epi_g) hCl_sub
  let θY := TauCeti.permutationAugmentation ℤ G (PlacesAbove F H Finset.univ Sram)
  have hPlacesNE : Nonempty (PlacesAbove F H Finset.univ Sram) :=
    ⟨.inl ⟨Classical.arbitrary (InfinitePlace H), Finset.mem_univ _⟩⟩
  have hEpiθY : Epi θY := TauCeti.permutationAugmentation_epi ℤ G _
  have hFlatR : Module.Flat ZG R := flat_ellMinusGroupRing ℓ F H hℓ_odd
  let kι := (Rep.equivalenceModuleMonoidAlgebra.functor.map (kernel.ι θY)).hom
  let θYLin := (Rep.equivalenceModuleMonoidAlgebra.functor.map θY).hom
  have hR_triv_sub : Subsingleton (R ⊗[ZG] (Rep.trivial ℤ G ℤ).ρ.asModule) :=
    subsingleton_ellMinusGroupRing_tensor_trivial ℓ F H hℓ_odd
  have eKerY_R : (R ⊗[ZG] (kernel θY).ρ.asModule) ≃ₗ[R]
      (R ⊗[ZG] (placeLatticeRep F H Sram).ρ.asModule) := by
    have hex_rep : Function.Exact kι θYLin :=
      (Rep.exact_iff_function_exact (ShortComplex.mk (kernel.ι θY) θY (kernel.condition θY))).1
        (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk (kernel.ι θY) θY (kernel.condition θY))
          (kernelIsKernel θY))
    refine LinearEquiv.ofBijective (kι.baseChange R)
      ⟨Module.Flat.lTensor_preserves_injective_linearMap kι
        ((Rep.mono_iff_injective (kernel.ι θY)).1 inferInstance),
       fun y ↦ ?_⟩
    have hy0 : θYLin.lTensor R y = 0 := @Subsingleton.elim _ hR_triv_sub _ 0
    obtain ⟨a, ha⟩ := (lTensor_exact R hex_rep ((Rep.epi_iff_surjective θY).1 hEpiθY) y).mp hy0
    exact ⟨a, ha⟩
  have eXY : (K ⊗[ZG] (degreeZeroPlacesRep F H Sram).ρ.asModule) ≃ₗ[K]
      (K ⊗[ZG] (placeLatticeRep F H Sram).ρ.asModule) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K)
      (Rep.equivalenceModuleMonoidAlgebra.functor.mapIso rd.bot.ker_θY_iso.symm).toLinearEquiv ≪≫ₗ
      (TensorProduct.AlgebraTensorModule.cancelBaseChange ZG R K K (kernel θY).ρ.asModule).symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) eKerY_R ≪≫ₗ
      TensorProduct.AlgebraTensorModule.cancelBaseChange ZG R K K (placeLatticeRep F H Sram).ρ.asModule
  let InfH := ↥(infPlacesAbove F H Finset.univ)
  let PermInf := Rep.ofMulAction ℤ G InfH
  let inlLin : PermInf.ρ.asModule →ₗ[ZG] (placeLatticeRep F H Sram).ρ.asModule :=
    (Rep.equivalenceModuleMonoidAlgebra.functor.map (Rep.ofHom
      (LinearMap.intertwiningMap_of_isIntertwiningMap PermInf.ρ (placeLatticeRep F H Sram).ρ
        { toFun := MonoidAlgebra.mapDomain Sum.inl
          map_add' := fun x y ↦ MonoidAlgebra.mapDomain_add Sum.inl x y
          map_smul' := fun r x ↦ MonoidAlgebra.mapDomain_smul Sum.inl r x }
        fun σ x ↦ by
          induction x using MonoidAlgebra.induction_linear with
          | zero => simp
          | add a b ha hb => simp [map_add, ha, hb]
          | single w r =>
            change MonoidAlgebra.mapDomain Sum.inl
                (Representation.ofMulAction ℤ G InfH σ (MonoidAlgebra.single w r)) =
              Representation.ofMulAction ℤ G (PlacesAbove F H Finset.univ Sram) σ
                (MonoidAlgebra.mapDomain Sum.inl (MonoidAlgebra.single w r))
            rw [Representation.ofMulAction_single, MonoidAlgebra.mapDomain_single,
              MonoidAlgebra.mapDomain_single, Representation.ofMulAction_single]
            rfl))).hom
  let sndMap : MonoidAlgebra ℤ (PlacesAbove F H Finset.univ Sram) →ₗ[ℤ] MonoidAlgebra ℤ SramH :=
    (Finsupp.linearCombination ℤ (fun x : PlacesAbove F H Finset.univ Sram ↦
      match x with | .inl _ => (0 : MonoidAlgebra ℤ SramH) | .inr w => MonoidAlgebra.single w 1)).comp
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
  have hcoeff_single {X : Type} (a : X) (b : ℤ) :
      (MonoidAlgebra.coeffLinearEquiv ℤ) (MonoidAlgebra.single a b) = Finsupp.single a b := by
    ext x; simp [MonoidAlgebra.coeff_single]
  have hsndMap_inl (w : InfH) (r : ℤ) : sndMap (MonoidAlgebra.single (Sum.inl w) r) = 0 := by
    simp only [sndMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hcoeff_single,
      Finsupp.linearCombination_single, smul_zero]
  have hsndMap_inr (w : SramH) (r : ℤ) :
      sndMap (MonoidAlgebra.single (Sum.inr w) r) = MonoidAlgebra.single w r := by
    simp only [sndMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hcoeff_single,
      Finsupp.linearCombination_single]
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  let sndLin : (placeLatticeRep F H Sram).ρ.asModule →ₗ[ZG] PermSram.ρ.asModule :=
    (Rep.equivalenceModuleMonoidAlgebra.functor.map (Rep.ofHom
      (LinearMap.intertwiningMap_of_isIntertwiningMap (placeLatticeRep F H Sram).ρ PermSram.ρ
        sndMap fun σ x ↦ by
          induction x using MonoidAlgebra.induction_linear with
          | zero => simp
          | add a b ha hb => simp [map_add, ha, hb]
          | single w r =>
            rcases w with w | w
            · change sndMap (Representation.ofMulAction ℤ G _ σ (MonoidAlgebra.single (.inl w) r)) =
                PermSram.ρ σ (sndMap (MonoidAlgebra.single (.inl w) r))
              rw [Representation.ofMulAction_single]
              change sndMap (MonoidAlgebra.single (Sum.inl (σ • w)) r) =
                PermSram.ρ σ (sndMap (MonoidAlgebra.single (.inl w) r))
              rw [hsndMap_inl, hsndMap_inl, map_zero]
            · change sndMap (Representation.ofMulAction ℤ G _ σ (MonoidAlgebra.single (.inr w) r)) =
                PermSram.ρ σ (sndMap (MonoidAlgebra.single (.inr w) r))
              rw [Representation.ofMulAction_single, hsndMap_inr]
              change sndMap (MonoidAlgebra.single (Sum.inr (σ • w)) r) =
                Representation.ofMulAction ℤ G SramH σ (MonoidAlgebra.single w r)
              rw [hsndMap_inr, Representation.ofMulAction_single]))).hom
  have hInf_sub : Subsingleton (K ⊗[ZG] PermInf.ρ.asModule) :=
    subsingleton_tensor_ofMulAction_infPlacesAbove ℓ F H K
  have eYSram : (K ⊗[ZG] (placeLatticeRep F H Sram).ρ.asModule) ≃ₗ[K]
      (K ⊗[ZG] PermSram.ρ.asModule) := by
    refine linearEquiv_baseChange_of_exact_subsingleton K inlLin sndLin (fun f ↦ ?_) (fun g ↦ ?_)
      hInf_sub
    · let pInf : MonoidAlgebra ℤ (PlacesAbove F H Finset.univ Sram) →ₗ[ℤ] MonoidAlgebra ℤ InfH :=
        (Finsupp.linearCombination ℤ (fun x : PlacesAbove F H Finset.univ Sram ↦
          match x with | .inl w => MonoidAlgebra.single w (1 : ℤ) | .inr _ => 0)).comp
          (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
      have hpInf_inl (w : InfH) (r : ℤ) :
          pInf (MonoidAlgebra.single (Sum.inl w) r) = MonoidAlgebra.single w r := by
        simp only [pInf, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hcoeff_single,
          Finsupp.linearCombination_single]
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      have hpInf_inr (w : SramH) (r : ℤ) :
          pInf (MonoidAlgebra.single (Sum.inr w) r) = 0 := by
        simp only [pInf, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hcoeff_single,
          Finsupp.linearCombination_single, smul_zero]
      have hdecomp (y : MonoidAlgebra ℤ (PlacesAbove F H Finset.univ Sram)) :
          MonoidAlgebra.mapDomain Sum.inl (pInf y) + MonoidAlgebra.mapDomain Sum.inr (sndMap y) = y := by
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb =>
          rw [map_add, map_add, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add,
            add_add_add_comm, ha, hb]
        | single x r =>
          rcases x with w | w
          · rw [hpInf_inl, hsndMap_inl, MonoidAlgebra.mapDomain_zero, add_zero,
              MonoidAlgebra.mapDomain_single]
          · rw [hpInf_inr, hsndMap_inr, MonoidAlgebra.mapDomain_zero, zero_add,
              MonoidAlgebra.mapDomain_single]
      constructor
      · intro hf
        refine ⟨PermInf.ρ.asModuleEquiv.symm (pInf ((placeLatticeRep F H Sram).ρ.asModuleEquiv f)), ?_⟩
        apply (placeLatticeRep F H Sram).ρ.asModuleEquiv.injective
        change MonoidAlgebra.mapDomain Sum.inl (pInf ((placeLatticeRep F H Sram).ρ.asModuleEquiv f)) = _
        have hsnd0 : sndMap ((placeLatticeRep F H Sram).ρ.asModuleEquiv f) = 0 := hf
        have hd := hdecomp ((placeLatticeRep F H Sram).ρ.asModuleEquiv f)
        rw [hsnd0, MonoidAlgebra.mapDomain_zero, add_zero] at hd
        exact hd
      · rintro ⟨a, rfl⟩
        change sndMap (MonoidAlgebra.mapDomain Sum.inl (PermInf.ρ.asModuleEquiv a)) = 0
        generalize PermInf.ρ.asModuleEquiv a = y
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add u v hu hv => rw [MonoidAlgebra.mapDomain_add, map_add, hu, hv, add_zero]
        | single w r => rw [MonoidAlgebra.mapDomain_single, hsndMap_inl]
    · refine ⟨(placeLatticeRep F H Sram).ρ.asModuleEquiv.symm
        (MonoidAlgebra.mapDomain Sum.inr (PermSram.ρ.asModuleEquiv g)), ?_⟩
      apply PermSram.ρ.asModuleEquiv.injective
      change sndMap (MonoidAlgebra.mapDomain Sum.inr (PermSram.ρ.asModuleEquiv g)) =
        PermSram.ρ.asModuleEquiv g
      generalize PermSram.ρ.asModuleEquiv g = y
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv => rw [MonoidAlgebra.mapDomain_add, map_add, hu, hv]
      | single w r => rw [MonoidAlgebra.mapDomain_single, hsndMap_inr]
  -- Part 2: `K ⊗[ZG] smoothSUnitsRep ≃ₗ[K] K ⊗[ZG] PermSram`
  have hSramT : Disjoint Sram T := Finset.disjoint_of_subset_left rd.top.hSS' rd.top.hS'T
  let SramHSet := HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) SramSet
  have hSubPrimeTo : SramHSet.unit H ≤ primeToSubgroup (smoothingModulusT F H T) := by
    classical
    intro u hu w hw
    rw [Set.mem_compl_iff, not_not, Finset.mem_coe, Modulus.mem_support_iff] at hw
    change w.asIdeal ∣ ∏ t ∈ T, rayIdeal F H t at hw
    apply (Set.mem_unit_iff SramHSet H).mp hu w; intro hwS
    have hvS : HeightOneSpectrum.under (𝓞 F) w ∈ Sram :=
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
    exact Finset.disjoint_left.mp hSramT hvS hvT
  let mIdx := ((congruenceSubgroup (smoothingModulusT F H T)).subgroupOf
    (primeToSubgroup (smoothingModulusT F H T))).index
  have hmIdx_pos : mIdx ≠ 0 := by
    have := congruenceSubgroup_finiteIndex (smoothingModulusT F H T)
    exact Subgroup.index_ne_zero_of_finite
  let uToSLin : (smoothSUnitsRep F H Sram T).ρ.asModule →ₗ[ZG] (sUnitsRep H SramSet).ρ.asModule :=
    (Rep.equivalenceModuleMonoidAlgebra.functor.map (Rep.ofHom
      (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
        (Subgroup.inclusion (inf_le_left : smoothSUnits F H Sram T ≤
          SramHSet.unit H)).toAdditive.toIntLinearMap
        fun _ _ ↦ rfl))).hom
  have eUS : (K ⊗[ZG] (smoothSUnitsRep F H Sram T).ρ.asModule) ≃ₗ[K]
      (K ⊗[ZG] (sUnitsRep H SramSet).ρ.asModule) := by
    refine linearEquiv_baseChange_of_finiteCokernel K uToSLin
      (fun a b hab ↦ (smoothSUnitsRep F H Sram T).ρ.asModuleEquiv.injective <|
        Additive.toMul.injective <| Subtype.ext <|
          congrArg (fun z : (sUnitsRep H SramSet).ρ.asModule ↦
            ((Additive.toMul ((sUnitsRep H SramSet).ρ.asModuleEquiv z) : SramHSet.unit H) : Hˣ)) hab)
      hmIdx_pos fun b ↦ ?_
    let u : SramHSet.unit H := Additive.toMul ((sUnitsRep H SramSet).ρ.asModuleEquiv b)
    have hpow : (⟨u.1, hSubPrimeTo u.2⟩ : primeToSubgroup (smoothingModulusT F H T)) ^ mIdx ∈
        (congruenceSubgroup (smoothingModulusT F H T)).subgroupOf
          (primeToSubgroup (smoothingModulusT F H T)) := Subgroup.pow_index_mem _ _
    refine ⟨(smoothSUnitsRep F H Sram T).ρ.asModuleEquiv.symm
      (Additive.ofMul ⟨u.1 ^ mIdx, pow_mem u.2 mIdx, hpow⟩), ?_⟩
    apply (sUnitsRep H SramSet).ρ.asModuleEquiv.injective
    apply Additive.toMul.injective
    apply Subtype.ext
    rfl
  let valLin : (sUnitsRep H SramSet).ρ.asModule →ₗ[ZG] PermSram.ρ.asModule :=
    (Rep.equivalenceModuleMonoidAlgebra.functor.map
      (TauCeti.ClassFieldTheory.sUnitsValuation (K := F) (L := H) Sram)).hom
  let u0ToULin : (sUnitsRep H (∅ : Set (HeightOneSpectrum (𝓞 F)))).ρ.asModule →ₗ[ZG]
      (sUnitsRep H SramSet).ρ.asModule :=
    (Rep.equivalenceModuleMonoidAlgebra.functor.map (Rep.ofHom
      (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
        (Subgroup.inclusion (Set.unit_mono H
          (primesAbove_mono (𝓞 F) (𝓞 H) (Set.empty_subset SramSet)))).toAdditive.toIntLinearMap
        fun _ _ ↦ rfl))).hom
  have hU0_sub : Subsingleton (K ⊗[ZG] (sUnitsRep H (∅ : Set (HeightOneSpectrum (𝓞 F)))).ρ.asModule) := by
    refine subsingleton_tensor_of_cmConjAut_torsion ℓ F H K fun m ↦ ?_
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
        change ((TauCeti.ClassFieldTheory.sUnitsValuation (K := F) (L := H) Sram).hom ux).coeff w = 0 at hw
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
      change ((TauCeti.ClassFieldTheory.sUnitsValuation (K := F) (L := H) Sram).hom ua).coeff w = 0
      rw [TauCeti.ClassFieldTheory.coeff_sUnitsValuation]
      exact congrArg (fun f ↦ Multiplicative.toAdd (f w)) hker
  have eRangeSram : (K ⊗[ZG] LinearMap.range valLin) ≃ₗ[K] (K ⊗[ZG] PermSram.ρ.asModule) := by
    have : Finite SramH := (primesAbove_finite (𝓞 F) (𝓞 H) Sram.finite_toSet).to_subtype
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
    let u' : Additive ((primesAbove (𝓞 F) (𝓞 H) (↑Sram : Set _)).unit H) := Additive.ofMul u
    change ((TauCeti.ClassFieldTheory.sUnitsValuation (K := F) (L := H) Sram).hom u').coeff w =
      hH • (PermSram.ρ.asModuleEquiv y).coeff w
    rw [TauCeti.ClassFieldTheory.coeff_sUnitsValuation, nsmul_eq_mul]
    simpa [u', f] using huw
  exact (eUS ≪≫ₗ eSRange ≪≫ₗ eRangeSram ≪≫ₗ eYSram.symm ≪≫ₗ eXY.symm ≪≫ₗ eNablaX.symm).finrank_eq

end Lib.BrumerStark.RitterWeiss
