module

public import Lib.BrumerStark.RitterWeiss.RichData
public import Lib.BrumerStark.Statement.OddTarget
import Lib.BrumerStark.RitterWeiss.MinusRankField
import Lib.BrumerStark.RitterWeiss.MinusRankUnits
import Lib.BrumerStark.RitterWeiss.MinusRing
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Constant Stalk Rank of `(Vθ)_ℓ⁻` over `ℤ_ℓ[G]⁻` (DK Lemma A.4)

Proves that `R ⊗ Vθ` has constant stalk rank `rd.bot.rankB` at every maximal ideal of
`R = ℤ_ℓ[G]⁻` by localizing at minimal primes `𝔭` of `R` (where `R_𝔭` is a characteristic-zero
field, `(𝓞 H)ˣ` vanishes on the minus part, and `R_𝔭 ⊗ U_{H,Sram,T} ≃ R_𝔭 ⊗ ℤ[Sram_H] ≃ R_𝔭 ⊗ ∇`).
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

private structure FieldWrap (K : Type) where
  val : K

/-- `R ⊗ Vθ` has constant stalk rank `rd.bot.rankB` at every maximal ideal of `R = ℤ_ℓ[G]⁻`
(DK Lemma A.4). -/
theorem rankAtStalk_Vθ_minus_eq (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    {C : PlaceChoice F H}
    (hSram : IsRamifiedPrimeSet F H Sram) (rd : RichDiagram F H Sram D.T C)
    (hproj : Module.Projective (MonoidAlgebra ℤ (H ≃ₐ[F] H)) rd.rw.Vθ.ρ.asModule)
    (𝔪 : MaximalSpectrum (ellMinusGroupRing F H ℓ)) :
    Module.rankAtStalk
      (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] rd.rw.Vθ.ρ.asModule)
      𝔪.toPrimeSpectrum = rd.bot.rankB := by
  let _ := hSram
  let G := H ≃ₐ[F] H
  let ZG := MonoidAlgebra ℤ G
  let R := ellMinusGroupRing F H ℓ
  have : Module.Finite ℤ rd.rw.Vθ.V := rd.rw.fg_Vθ
  have : Module.Finite ZG rd.rw.Vθ.ρ.asModule := finite_asModule_of_V rd.rw.Vθ
  have : Module.Flat ZG rd.rw.Vθ.ρ.asModule := inferInstance
  have : Module.Flat R (R ⊗[ZG] rd.rw.Vθ.ρ.asModule) := inferInstance
  have : Module.Finite R (R ⊗[ZG] rd.rw.Vθ.ρ.asModule) := inferInstance
  obtain ⟨𝔭, h𝔭min, h𝔭m⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ 𝔪.asIdeal)
  have : 𝔭.IsPrime := h𝔭min.isPrime
  let 𝔭Spec : PrimeSpectrum R := ⟨𝔭, this⟩
  rw [← Module.rankAtStalk_eq_of_le_of_finite_of_flat (R ⊗[ZG] rd.rw.Vθ.ρ.asModule)
    (p := 𝔭Spec) (q := 𝔪.toPrimeSpectrum) h𝔭m]
  rw [Module.rankAtStalk_eq_finrank_tensorProduct]
  let K₀ := Localization.AtPrime 𝔭Spec.asIdeal
  obtain ⟨hField, hCharZero⟩ :=
    isField_charZero_localization_minimalPrime ℓ F H D.hℓ_odd 𝔭Spec h𝔭min
  let : Field (Localization.AtPrime 𝔭Spec.asIdeal) := hField.toField
  let K := FieldWrap K₀
  let eWrap : K ≃ K₀ := ⟨FieldWrap.val, FieldWrap.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
  let : Field K := eWrap.field
  let eRing : K ≃+* K₀ := eWrap.ringEquiv
  let : Algebra R K := Algebra.compHom K (eRing.symm.toRingHom.comp (algebraMap R K₀))
  let : Algebra ZG K := Algebra.compHom K (algebraMap ZG R)
  have : IsScalarTower ZG R K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hCharZeroK : CharZero K := ⟨fun m n h ↦ by
    have h' := congrArg eRing h
    rw [map_natCast, map_natCast] at h'
    exact CharZero.cast_injective (R := K₀) h'⟩
  let eK : K₀ ≃ₐ[R] K := { toRingEquiv := eRing.symm, commutes' := fun _ ↦ rfl }
  have hFlatR : Module.Flat ZG R := flat_ellMinusGroupRing ℓ F H D.hℓ_odd
  have hFlatK₀_R : Module.Flat R K₀ := IsLocalization.flat K₀ 𝔭Spec.asIdeal.primeCompl
  have hFlatK_R : Module.Flat R K := Module.Flat.of_linearEquiv eK.symm.toLinearEquiv
  have hFlatK : Module.Flat ZG K := Module.Flat.trans ZG R K
  let uToV : (smoothSUnitsRep F H Sram D.T).ρ.asModule →ₗ[ZG] rd.rw.Vθ.ρ.asModule :=
    (Rep.equivalenceModuleMonoidAlgebra.functor.map rd.rw.uToV).hom
  let vToB : rd.rw.Vθ.ρ.asModule →ₗ[ZG] rd.rw.Bθ.ρ.asModule :=
    (Rep.equivalenceModuleMonoidAlgebra.functor.map rd.rw.vToB).hom
  let bToN : rd.rw.Bθ.ρ.asModule →ₗ[ZG] rd.rw.nabla.ρ.asModule :=
    (Rep.equivalenceModuleMonoidAlgebra.functor.map rd.rw.bToNabla).hom
  have hu_inj : Function.Injective (uToV.baseChange K) :=
    Module.Flat.lTensor_preserves_injective_linearMap uToV
      ((Rep.mono_iff_injective rd.rw.uToV).1 rd.rw.mono_uToV)
  have hb_surj : Function.Surjective (bToN.baseChange K) :=
    LinearMap.lTensor_surjective K ((Rep.epi_iff_surjective rd.rw.bToNabla).1 rd.rw.epi_bToNabla)
  have hEx_vb : Function.Exact (vToB.baseChange K) (bToN.baseChange K) :=
    lTensor_exact K ((Rep.exact_iff_function_exact _).1 rd.rw.exact_vB_bN)
      ((Rep.epi_iff_surjective rd.rw.bToNabla).1 rd.rw.epi_bToNabla)
  have hEx_uv : Function.Exact (uToV.baseChange K) (vToB.baseChange K) := by
    have hex_rep : Function.Exact uToV vToB.rangeRestrict := fun x ↦ by
      change vToB.rangeRestrict x = 0 ↔ x ∈ LinearMap.range uToV
      rw [Subtype.ext_iff, ZeroMemClass.coe_zero]
      have hx := ((Rep.exact_iff_function_exact _).1 rd.rw.exact_uV_vB)
        (rd.rw.Vθ.ρ.asModuleEquiv x)
      constructor
      · intro h0
        have hx0 : rd.rw.vToB.hom (rd.rw.Vθ.ρ.asModuleEquiv x) = 0 := by
          change rd.rw.Bθ.ρ.asModuleEquiv (vToB.rangeRestrict x).1 = 0
          rw [h0, map_zero]
        obtain ⟨y, hy⟩ := hx.mp hx0
        refine ⟨(smoothSUnitsRep F H Sram D.T).ρ.asModuleEquiv.symm y, ?_⟩
        apply rd.rw.Vθ.ρ.asModuleEquiv.injective
        exact hy
      · rintro ⟨y, rfl⟩
        have hy : rd.rw.vToB.hom (rd.rw.Vθ.ρ.asModuleEquiv (uToV y)) = 0 :=
          hx.mpr ⟨(smoothSUnitsRep F H Sram D.T).ρ.asModuleEquiv y, rfl⟩
        change vToB (uToV y) = 0
        apply rd.rw.Bθ.ρ.asModuleEquiv.injective
        rw [map_zero]
        exact hy
    have hex1 := lTensor_exact K hex_rep vToB.surjective_rangeRestrict
    have him_inj : Function.Injective ((LinearMap.range vToB).subtype.baseChange K) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ (LinearMap.range vToB).injective_subtype
    intro y
    have hcomp : (LinearMap.range vToB).subtype.comp vToB.rangeRestrict = vToB := by ext; rfl
    have h1 := hex1 y
    rw [← him_inj.eq_iff, map_zero] at h1
    change ((LinearMap.range vToB).subtype.baseChange K)
        ((vToB.rangeRestrict.baseChange K) y) = 0 ↔ _ at h1
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hcomp] at h1
    exact h1
  have : Module.Finite K (K ⊗[ZG] rd.rw.Bθ.ρ.asModule) :=
    Module.Finite.of_basis (Algebra.TensorProduct.basis K rd.basisBθ)
  have : Module.Finite K (K ⊗[ZG] rd.rw.nabla.ρ.asModule) :=
    Module.Finite.of_surjective (bToN.baseChange K) hb_surj
  have : Module.Finite K (K ⊗[ZG] rd.rw.Vθ.ρ.asModule) := inferInstance
  have : Module.Finite K (K ⊗[ZG] (smoothSUnitsRep F H Sram D.T).ρ.asModule) :=
    Module.Finite.of_injective (uToV.baseChange K) hu_inj
  have hsum := finrank_exact4 (uToV.baseChange K) (vToB.baseChange K) (bToN.baseChange K)
    hu_inj hEx_uv hEx_vb hb_surj
  have hUN := finrank_sUnits_eq_finrank_nabla_over_field ℓ F H D.hℓ_odd Sram D.T rd K
  have hB : Module.finrank K (K ⊗[ZG] rd.rw.Bθ.ρ.asModule) = rd.bot.rankB := by
    rw [Module.finrank_eq_card_basis (Algebra.TensorProduct.basis K rd.basisBθ), Fintype.card_fin]
  have hV : Module.finrank K₀ (K₀ ⊗[R] (R ⊗[ZG] rd.rw.Vθ.ρ.asModule)) =
      Module.finrank K (K ⊗[ZG] rd.rw.Vθ.ρ.asModule) := by
    let : Algebra K₀ K := eK.toRingHom.toAlgebra
    have : IsScalarTower R K₀ K := IsScalarTower.of_algebraMap_eq fun r ↦ (eK.commutes r).symm
    have he1 : (K ⊗[R] (R ⊗[ZG] rd.rw.Vθ.ρ.asModule)) ≃ₗ[K] (K ⊗[ZG] rd.rw.Vθ.ρ.asModule) :=
      TensorProduct.AlgebraTensorModule.cancelBaseChange ZG R K K rd.rw.Vθ.ρ.asModule
    have he2 : (K ⊗[K₀] (K₀ ⊗[R] (R ⊗[ZG] rd.rw.Vθ.ρ.asModule))) ≃ₗ[K]
        (K ⊗[R] (R ⊗[ZG] rd.rw.Vθ.ρ.asModule)) :=
      TensorProduct.AlgebraTensorModule.cancelBaseChange R K₀ K K (R ⊗[ZG] rd.rw.Vθ.ρ.asModule)
    have hfr : Module.finrank K (K ⊗[K₀] (K₀ ⊗[R] (R ⊗[ZG] rd.rw.Vθ.ρ.asModule))) =
        Module.finrank K₀ (K₀ ⊗[R] (R ⊗[ZG] rd.rw.Vθ.ρ.asModule)) :=
      Module.finrank_baseChange
    rw [← hfr, he2.finrank_eq, he1.finrank_eq]
  dsimp only [K₀, ZG, G] at hsum hUN hB hV ⊢
  omega

end Lib.BrumerStark.RitterWeiss
