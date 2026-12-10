module

public import Lib.BrumerStark.DyadicRW.ConeCompare
public import Lib.BrumerStark.DyadicRW.UnitRankMinus
public import Lib.BrumerStark.DyadicRW.UnitRankMinusRing
public import Lib.BrumerStark.DyadicRW.UnitRankStalk
public import Lib.BrumerStark.Interface.RitterWeissDatum
import Lib.Adelic.Adeles.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.RingTheory.Flat.Rank
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.Tactic.TypeStar

/-!
# Constant stalk rank of `ℤ_2[G]⁻ ⊗ V^θ`

* `UnitRankStalk.finrank_smoothSUnits_eq_finrank_degreeZero`: on an odd characteristic-zero fibre
  `K` (`c ↦ -1`), `dim K ⊗ U_{H,S,T} = dim K ⊗ X_{H,S_∞ ∪ S}` (both equal `dim K ⊗ ℤ[S_H]`: `c` fixes
  every archimedean place of the CM field `H`, and `y - c y ∈ X` for `y ∈ Y`).
* `rankAtStalk_twoMinus_Vθ_eq_aux`: localizing at a minimal prime `𝔭 ⊆ 𝔪` of `ℤ_2[G]⁻` (residue
  field of characteristic zero since `ℤ_2[G]⁻` is `ℤ`-torsion-free), the fibre count
  `UnitRankStalk.finrank_presentation` gives stalk rank `P.rank`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.DyadicRW

namespace UnitRankStalk

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- On an odd characteristic-zero fibre, `K ⊗ X_{H,S_∞ ∪ S} ≃ K ⊗ Y_{H,S_∞ ∪ S}`
(`y = ½ (y - c y)` in `K ⊗ Y`, and `y - c y` has degree zero). -/
def degreeZeroEquivPlaceLattice (S : Finset (HeightOneSpectrum (𝓞 F)))
    (K : Type*) [Field K] [CharZero K] [Algebra (MonoidAlgebra ℤ (GalG F H)) K]
    (hcK : algebraMap (MonoidAlgebra ℤ (GalG F H)) K
      (MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) = -1) :
    (K ⊗[MonoidAlgebra ℤ (GalG F H)] degreeZeroPlacesModule F H Finset.univ S) ≃ₗ[K]
      (K ⊗[MonoidAlgebra ℤ (GalG F H)] (placeLatticeRep F H S).ρ.asModule) := by
  let G := GalG F H
  let ZG := MonoidAlgebra ℤ G
  let P := PlacesAbove F H Finset.univ S
  let A := TauCeti.augmentationSubrepresentation ℤ G P
  let ι : degreeZeroPlacesModule F H Finset.univ S →ₗ[ZG] (placeLatticeRep F H S).ρ.asModule :=
    repHomAsLinear (Rep.ofHom A.subtype)
  have hι_inj : Function.Injective ι := by
    intro x₁ x₂ h
    apply A.toRepresentation.asModuleEquiv.injective
    apply Subtype.ext
    have h' := congrArg (Representation.ofMulAction ℤ G P).asModuleEquiv h
    dsimp only [ι] at h'
    erw [repHomAsLinear_apply, repHomAsLinear_apply] at h'
    exact (congrFun (Subrepresentation.coe_subtype _) _).symm.trans
      (h'.trans (congrFun (Subrepresentation.coe_subtype _) _))
  have hpre : ∀ y : (placeLatticeRep F H S).ρ.asModule,
      ∃ x, ι x = y - MonoidAlgebra.single (cmConjAut F H) (1 : ℤ) • y := by
    intro y
    let v : MonoidAlgebra ℤ P := (placeLatticeRep F H S).ρ.asModuleEquiv y
    have hv : v - Representation.ofMulAction ℤ G P (cmConjAut F H) v ∈ A := by
      rw [TauCeti.mem_augmentationSubrepresentation_iff, map_sub,
        TauCeti.sumCoords_basis_ofMulAction, sub_self]
    refine ⟨A.toRepresentation.asModuleEquiv.symm ⟨_, hv⟩, ?_⟩
    apply (placeLatticeRep F H S).ρ.asModuleEquiv.injective
    erw [repHomAsLinear_apply]
    rw [map_sub, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one]
    erw [LinearEquiv.apply_symm_apply]
    exact (congrFun (Subrepresentation.coe_subtype _) _).trans rfl
  have : Module.Flat ZG K := flat_of_charZero K
  refine LinearEquiv.ofBijective (ι.baseChange K)
    ⟨Module.Flat.lTensor_preserves_injective_linearMap ι hι_inj, fun z ↦ ?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul k y =>
    obtain ⟨x, hx⟩ := hpre y
    refine ⟨(2 : K)⁻¹ • (k ⊗ₜ x), ?_⟩
    rw [map_smul, LinearMap.baseChange_tmul, hx, TensorProduct.tmul_sub,
      ← TensorProduct.smul_tmul, Algebra.smul_def, hcK, neg_one_mul, TensorProduct.neg_tmul,
      sub_neg_eq_add, ← two_smul K, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  | add a b ha hb =>
    obtain ⟨xa, rfl⟩ := ha
    obtain ⟨xb, rfl⟩ := hb
    exact ⟨xa + xb, map_add _ _ _⟩

/-- On an odd characteristic-zero fibre `K` (`c ↦ -1`), `K ⊗ U_{H,S,T}` and
`K ⊗ X_{H,S_∞ ∪ S}` have the same dimension. -/
theorem finrank_smoothSUnits_eq_finrank_degreeZero (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hST : Disjoint S T)
    (K : Type*) [Field K] [CharZero K] [Algebra (MonoidAlgebra ℤ (GalG F H)) K]
    (hcK : algebraMap (MonoidAlgebra ℤ (GalG F H)) K
      (MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) = -1) :
    Module.finrank K (K ⊗[MonoidAlgebra ℤ (GalG F H)] (smoothSUnitsRep F H S T).ρ.asModule) =
      Module.finrank K (K ⊗[MonoidAlgebra ℤ (GalG F H)]
        degreeZeroPlacesModule F H Finset.univ S) := by
  let G := GalG F H
  let ZG := MonoidAlgebra ℤ G
  let SramSet : Set (HeightOneSpectrum (𝓞 F)) := S
  let SramH := ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) SramSet)
  let PermSram := Rep.ofMulAction ℤ G SramH
  let InfH := ↥(infPlacesAbove F H Finset.univ)
  let PermInf := Rep.ofMulAction ℤ G InfH
  let inlLin : PermInf.ρ.asModule →ₗ[ZG] (placeLatticeRep F H S).ρ.asModule :=
    (Rep.equivalenceModuleMonoidAlgebra.functor.map (Rep.ofHom
      (LinearMap.intertwiningMap_of_isIntertwiningMap PermInf.ρ (placeLatticeRep F H S).ρ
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
              Representation.ofMulAction ℤ G (PlacesAbove F H Finset.univ S) σ
                (MonoidAlgebra.mapDomain Sum.inl (MonoidAlgebra.single w r))
            rw [Representation.ofMulAction_single, MonoidAlgebra.mapDomain_single,
              MonoidAlgebra.mapDomain_single, Representation.ofMulAction_single]
            rfl))).hom
  let sndMap : MonoidAlgebra ℤ (PlacesAbove F H Finset.univ S) →ₗ[ℤ] MonoidAlgebra ℤ SramH :=
    (Finsupp.linearCombination ℤ (fun x : PlacesAbove F H Finset.univ S ↦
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
  let sndLin : (placeLatticeRep F H S).ρ.asModule →ₗ[ZG] PermSram.ρ.asModule :=
    (Rep.equivalenceModuleMonoidAlgebra.functor.map (Rep.ofHom
      (LinearMap.intertwiningMap_of_isIntertwiningMap (placeLatticeRep F H S).ρ PermSram.ρ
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
  have hInf_sub : Subsingleton (K ⊗[ZG] PermInf.ρ.asModule) := by
    refine subsingleton_tensor_of_conj_torsion (cmConjAut F H) K hcK fun m ↦ ⟨1, one_ne_zero, ?_⟩
    rw [one_smul, sub_eq_zero, eq_comm]
    apply PermInf.ρ.asModuleEquiv.injective
    rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one]
    change PermInf.ρ (cmConjAut F H) (PermInf.ρ.asModuleEquiv m) = PermInf.ρ.asModuleEquiv m
    generalize PermInf.ρ.asModuleEquiv m = y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb]
    | single w r =>
      rw [Representation.ofMulAction_single]
      congr 1; apply Subtype.ext; apply InfinitePlace.ext; intro x
      have hinv : (cmConjAut F H)⁻¹ = cmConjAut F H :=
        inv_eq_iff_mul_eq_one.mpr (cmConjAut_mul_self F H)
      change w.1 ((cmConjAut F H)⁻¹ x) = w.1 x
      rw [hinv]
      exact NumberField.IsCMField.infinitePlace_complexConj H w.1 x
  have eYS : (K ⊗[ZG] (placeLatticeRep F H S).ρ.asModule) ≃ₗ[K]
      (K ⊗[ZG] PermSram.ρ.asModule) := by
    refine linearEquiv_baseChange_of_exact_subsingleton K inlLin sndLin (fun f ↦ ?_) (fun g ↦ ?_)
      hInf_sub
    · let pInf : MonoidAlgebra ℤ (PlacesAbove F H Finset.univ S) →ₗ[ℤ] MonoidAlgebra ℤ InfH :=
        (Finsupp.linearCombination ℤ (fun x : PlacesAbove F H Finset.univ S ↦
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
      have hdecomp (y : MonoidAlgebra ℤ (PlacesAbove F H Finset.univ S)) :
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
        refine ⟨PermInf.ρ.asModuleEquiv.symm (pInf ((placeLatticeRep F H S).ρ.asModuleEquiv f)), ?_⟩
        apply (placeLatticeRep F H S).ρ.asModuleEquiv.injective
        change MonoidAlgebra.mapDomain Sum.inl (pInf ((placeLatticeRep F H S).ρ.asModuleEquiv f)) = _
        have hsnd0 : sndMap ((placeLatticeRep F H S).ρ.asModuleEquiv f) = 0 := hf
        have hd := hdecomp ((placeLatticeRep F H S).ρ.asModuleEquiv f)
        rw [hsnd0, MonoidAlgebra.mapDomain_zero, add_zero] at hd
        exact hd
      · rintro ⟨a, rfl⟩
        change sndMap (MonoidAlgebra.mapDomain Sum.inl (PermInf.ρ.asModuleEquiv a)) = 0
        generalize PermInf.ρ.asModuleEquiv a = y
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add u v hu hv => rw [MonoidAlgebra.mapDomain_add, map_add, hu, hv, add_zero]
        | single w r => rw [MonoidAlgebra.mapDomain_single, hsndMap_inl]
    · refine ⟨(placeLatticeRep F H S).ρ.asModuleEquiv.symm
        (MonoidAlgebra.mapDomain Sum.inr (PermSram.ρ.asModuleEquiv g)), ?_⟩
      apply PermSram.ρ.asModuleEquiv.injective
      change sndMap (MonoidAlgebra.mapDomain Sum.inr (PermSram.ρ.asModuleEquiv g)) =
        PermSram.ρ.asModuleEquiv g
      generalize PermSram.ρ.asModuleEquiv g = y
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv => rw [MonoidAlgebra.mapDomain_add, map_add, hu, hv]
      | single w r => rw [MonoidAlgebra.mapDomain_single, hsndMap_inr]
  rw [finrank_smoothSUnits_eq_finrank_perm F H S T hST K hcK,
    (degreeZeroEquivPlaceLattice F H S K hcK).finrank_eq, eYS.finrank_eq]

end UnitRankStalk

section DyadicRank

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- For every characteristic-zero field `K` receiving `ℤ_2[G]⁻`, the fibre
`K ⊗ (ℤ_2[G]⁻ ⊗ V^θ)` has dimension `P.rank`. -/
theorem finrank_fiber_twoMinus_Vθ (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hST : Disjoint S T) (C : DyadicPlaceChoice F H) (P : DyadicPresentationData F H S T C)
    (K : Type*) [Field K] [CharZero K] [Algebra (twoMinusGroupRing F H) K] :
    Module.finrank K (K ⊗[twoMinusGroupRing F H]
        (twoMinusGroupRing F H ⊗[MonoidAlgebra ℤ (GalG F H)] P.Vθ.ρ.asModule)) = P.rank := by
  let ZG := MonoidAlgebra ℤ (GalG F H)
  let R := twoMinusGroupRing F H
  let _ : Algebra ZG K := ((algebraMap R K).comp (algebraMap ZG R)).toAlgebra
  have : IsScalarTower ZG R K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hcK : algebraMap ZG K (MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) = -1 := by
    rw [IsScalarTower.algebraMap_apply ZG R K, UnitRankStalk.algebraMap_cmConj_twoMinus,
      map_neg, map_one]
  rw [(TensorProduct.AlgebraTensorModule.cancelBaseChange ZG R K K P.Vθ.ρ.asModule).finrank_eq]
  obtain ⟨_, hsum⟩ := UnitRankStalk.finrank_presentation F H S T C P K
  have hUX := UnitRankStalk.finrank_smoothSUnits_eq_finrank_degreeZero F H S T hST K hcK
  dsimp only [ZG] at hsum hUX ⊢
  omega

/-- At every maximal ideal `𝔪` of `ℤ_2[G]⁻`, the stalk rank of `ℤ_2[G]⁻ ⊗_{ℤ[G]} P.Vθ` equals
`P.rank`, given that `P.Vθ` is projective over `ℤ[G]`. -/
theorem rankAtStalk_twoMinus_Vθ_eq_aux (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hST : Disjoint S T) (hC : NoRootsOfUnityCongOne F H T) (C : DyadicPlaceChoice F H)
    (P : DyadicPresentationData F H S T C)
    (hproj : Module.Projective (MonoidAlgebra ℤ (GalG F H)) P.Vθ.ρ.asModule)
    (𝔪 : MaximalSpectrum (twoMinusGroupRing F H)) :
    Module.rankAtStalk
        (twoMinusGroupRing F H ⊗[MonoidAlgebra ℤ (GalG F H)] P.Vθ.ρ.asModule)
        𝔪.toPrimeSpectrum =
      P.rank := by
  let _ := hC
  let ZG := MonoidAlgebra ℤ (GalG F H)
  let R := twoMinusGroupRing F H
  have : Module.Finite ℤ P.Vθ.V := P.fg_Vθ
  have : Module.Finite ZG P.Vθ.ρ.asModule := UnitRankStalk.finite_asModule_of_V P.Vθ
  have : Module.Flat ZG P.Vθ.ρ.asModule := Module.Flat.of_projective
  have : Module.Flat R (R ⊗[ZG] P.Vθ.ρ.asModule) := inferInstance
  have : Module.Finite R (R ⊗[ZG] P.Vθ.ρ.asModule) := inferInstance
  obtain ⟨𝔭, h𝔭min, h𝔭m⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ 𝔪.asIdeal)
  have : 𝔭.IsPrime := h𝔭min.isPrime
  let 𝔭Spec : PrimeSpectrum R := ⟨𝔭, this⟩
  rw [← Module.rankAtStalk_eq_of_le_of_finite_of_flat (R ⊗[ZG] P.Vθ.ρ.asModule)
    (p := 𝔭Spec) (q := 𝔪.toPrimeSpectrum) h𝔭m, Module.rankAtStalk_eq 𝔭Spec]
  have : CharZero 𝔭.ResidueField := UnitRankStalk.charZero_residueField_twoMinus F H 𝔭 h𝔭min
  exact finrank_fiber_twoMinus_Vθ F H S T hST C P 𝔭.ResidueField

end DyadicRank

end Lib.BrumerStark.DyadicRW
