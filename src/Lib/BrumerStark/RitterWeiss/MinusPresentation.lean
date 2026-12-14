module

public import Lib.BrumerStark.RitterWeiss.RichData
public import Lib.BrumerStark.Statement.OddTarget
import Lib.BrumerStark.RitterWeiss.MinusRank
import Lib.BrumerStark.RitterWeiss.MinusRing
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import TauCeti.RepresentationTheory.Homological.TateCohomology.Projective.Basic

/-!
# Quadratic Presentation of `∇_ℓ⁻` over `ℤ_ℓ[G]⁻` (DK Lemmas A.4–A.5, Remark A.7)

Proves that `Vθ` is finitely generated projective over `ℤ[G]` (via Condition (1) and Nakayama–Rim),
deduces freeness of `R ⊗ Vθ` of rank `rd.bot.rankB` over `R = ℤ_ℓ[G]⁻` via `rankAtStalk_Vθ_minus_eq`
and `FreeLocus`, and constructs the explicit `QuadraticPresentation R (R ⊗ ∇)`.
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

/-- The `ℤ[G]`-linear presentation arrow `Vθ → Bθ` of a `RichDiagram`. -/
def vToBLin {S T : Finset (HeightOneSpectrum (𝓞 F))} {C : PlaceChoice F H}
    (rd : RichDiagram F H S T C) :
    rd.rw.Vθ.ρ.asModule →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] rd.rw.Bθ.ρ.asModule :=
  (Rep.equivalenceModuleMonoidAlgebra.functor.map rd.rw.vToB).hom

/-- The `ℤ[G]`-linear surjection `Bθ ↠ ∇` of a `RichDiagram`. -/
def bToNablaLin {S T : Finset (HeightOneSpectrum (𝓞 F))} {C : PlaceChoice F H}
    (rd : RichDiagram F H S T C) :
    rd.rw.Bθ.ρ.asModule →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] rd.rw.nabla.ρ.asModule :=
  (Rep.equivalenceModuleMonoidAlgebra.functor.map rd.rw.bToNabla).hom

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] in
/-- Exactness of `Vθ → Bθ → ∇` as `ℤ[G]`-linear maps. -/
theorem exact_vToBLin_bToNablaLin {S T : Finset (HeightOneSpectrum (𝓞 F))} {C : PlaceChoice F H}
    (rd : RichDiagram F H S T C) :
    Function.Exact (vToBLin F H rd) (bToNablaLin F H rd) :=
  (Rep.exact_iff_function_exact _).1 rd.rw.exact_vB_bN

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] in
/-- Surjectivity of `Bθ ↠ ∇` as a `ℤ[G]`-linear map. -/
theorem surjective_bToNablaLin {S T : Finset (HeightOneSpectrum (𝓞 F))} {C : PlaceChoice F H}
    (rd : RichDiagram F H S T C) :
    Function.Surjective (bToNablaLin F H rd) :=
  (Rep.epi_iff_surjective rd.rw.bToNabla).1 rd.rw.epi_bToNabla

private lemma isTorsionFree_Vθ (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    {C : PlaceChoice F H} (rd : RichDiagram F H Sram D.T C) :
    Module.IsTorsionFree ℤ rd.rw.Vθ.V := by
  have hBf : Module.Free (MonoidAlgebra ℤ (H ≃ₐ[F] H)) rd.rw.Bθ.ρ.asModule :=
    Module.Free.of_basis rd.basisBθ
  have hB_as : Module.Free ℤ rd.rw.Bθ.ρ.asModule :=
    Module.Free.trans (S := MonoidAlgebra ℤ (H ≃ₐ[F] H))
  have hB_div_as : HasUniqueDiv rd.rw.Bθ.ρ.asModule :=
    HasUniqueDiv.of_isTorsionFree ℤ rd.rw.Bθ.ρ.asModule
  have hB_div : HasUniqueDiv rd.rw.Bθ.V := by
    refine ⟨fun n hn a b hab ↦ ?_⟩
    dsimp only at hab
    apply rd.rw.Bθ.ρ.asModuleEquiv.symm.injective
    apply hB_div_as.nsmul_right_injective hn
    simpa only [map_nsmul] using congrArg rd.rw.Bθ.ρ.asModuleEquiv.symm hab
  have hV_div : HasUniqueDiv rd.rw.Vθ.V := by
    refine ⟨fun n hn a b hab ↦ sub_eq_zero.mp ?_⟩
    dsimp only at hab
    set x := a - b
    have hnx : n • x = 0 := by rw [smul_sub, hab, sub_self]
    have hBx : rd.rw.vToB.hom x = 0 :=
      hB_div.nsmul_right_injective hn
        (show n • rd.rw.vToB.hom x = n • 0 by rw [← map_nsmul, hnx, map_zero, nsmul_zero])
    obtain ⟨u, hu⟩ := ((Rep.exact_iff_function_exact _).1 rd.rw.exact_uV_vB x).1 hBx
    have hnu : n • u = 0 :=
      (Rep.mono_iff_injective rd.rw.uToV).1 rd.rw.mono_uToV (by rw [map_nsmul, hu, hnx, map_zero])
    let u₀ : smoothSUnits F H Sram D.T := Additive.toMul u
    have hpow : u₀.1 ^ n = 1 :=
      congrArg (fun y : smoothSUnits F H Sram D.T ↦ y.1) (congrArg Additive.toMul hnu)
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
    have hcong : ∀ v ∈ D.T, ∀ w : HeightOneSpectrum (𝓞 H),
        w.under (𝓞 F) = v → (ζ : 𝓞 H) - 1 ∈ w.asIdeal := by
      intro v hv w hw
      have hdvd : w.asIdeal ∣ (smoothingModulusT F H D.T).finitePart := by
        refine dvd_trans (Ideal.dvd_iff_le.mpr ?_) (Finset.dvd_prod_of_mem _ hv)
        rw [rayIdeal, ← hw]
        exact Ideal.map_comap_le
      have hlt := (mem_congruenceSubgroup.mp u₀.2.2).valuation_sub_one_lt_one hdvd
      exact (w.valuation_lt_one_iff_mem (K := H) ((ζ : 𝓞 H) - 1)).1
        (show w.valuation H (algebraMap (𝓞 H) H ((ζ : 𝓞 H) - 1)) < 1 by
          change w.valuation H ((u₀.1 : H) - 1) < 1; exact hlt)
    have hζ1 : ζ = 1 := D.hT_cond1 ζ hfin hcong
    have hu1 : u₀ = 1 := Subtype.ext (Units.ext (by
      change (u₀.1 : H) = 1
      exact congrArg (fun a : (𝓞 H)ˣ ↦ ((a : 𝓞 H) : H)) hζ1))
    have hu0 : u = 0 := Additive.toMul.injective hu1
    rw [← hu, hu0, map_zero]
  convert (inferInstance : @Module.IsTorsionFree ℤ rd.rw.Vθ.V _ _ (AddCommGroup.toIntModule _))
  exact Subsingleton.elim _ _

/-- Under Condition (1) (`D.hT_cond1`), `Vθ` is projective over `ℤ[G]` (DK Lemma A.4,
via `Rep.projective_of_isZero_res`). -/
theorem projective_Vθ (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    {C : PlaceChoice F H} (rd : RichDiagram F H Sram D.T C) :
    Module.Projective (MonoidAlgebra ℤ (H ≃ₐ[F] H)) rd.rw.Vθ.ρ.asModule := by
  have : Module.Finite ℤ rd.rw.Vθ.V := rd.rw.fg_Vθ
  have : Module.IsTorsionFree ℤ rd.rw.Vθ.V := isTorsionFree_Vθ ℓ F H D Sram rd
  have : Module.Free ℤ rd.rw.Vθ.V := Module.free_of_finite_type_torsion_free'
  exact Rep.projective_of_isZero_res
    (fun _p hp ↦ Or.inr (PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp hp).irreducible))
    rd.rw.Vθ rd.rw.ct_Vθ

/-- `R ⊗ Vθ` is free of rank `rd.bot.rankB` over `R = ℤ_ℓ[G]⁻` (DK Remark A.7). -/
theorem nonempty_basis_Vθ_minus (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    {C : PlaceChoice F H} (hSram : IsRamifiedPrimeSet F H Sram) (rd : RichDiagram F H Sram D.T C) :
    Nonempty (Module.Basis (Fin rd.bot.rankB) (ellMinusGroupRing F H ℓ)
      (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] rd.rw.Vθ.ρ.asModule)) := by
  have : Finite (MaximalSpectrum (ellMinusGroupRing F H ℓ)) :=
    finite_maximalSpectrum_ellMinusGroupRing ℓ F H
  have hproj : Module.Projective (MonoidAlgebra ℤ (H ≃ₐ[F] H)) rd.rw.Vθ.ρ.asModule :=
    projective_Vθ ℓ F H D Sram rd
  have : AddGroup.FG rd.rw.Vθ.V := (@Module.Finite.iff_addGroup_fg rd.rw.Vθ.V _).mp
    (by convert rd.rw.fg_Vθ; exact Subsingleton.elim _ _)
  have : Module.Finite ℤ rd.rw.Vθ.ρ.asModule :=
    Module.Finite.iff_addGroup_fg.mpr
      (AddGroup.fg_of_surjective (f := rd.rw.Vθ.ρ.asModuleEquiv.symm.toAddMonoidHom)
        rd.rw.Vθ.ρ.asModuleEquiv.symm.surjective)
  have : Module.Finite (MonoidAlgebra ℤ (H ≃ₐ[F] H)) rd.rw.Vθ.ρ.asModule :=
    Module.Finite.of_restrictScalars_finite ℤ (MonoidAlgebra ℤ (H ≃ₐ[F] H)) rd.rw.Vθ.ρ.asModule
  refine Module.nonempty_basis_of_flat_of_finrank_eq (ellMinusGroupRing F H ℓ) _ rd.bot.rankB
    fun 𝔪 ↦ (Module.finrank_quotient_tensorProduct_eq_rankAtStalk _ 𝔪).trans
      (rankAtStalk_Vθ_minus_eq ℓ F H D Sram hSram rd hproj 𝔪)

/-- Chosen `R`-basis of `R ⊗ Vθ` of size `rd.bot.rankB`. -/
def basisVθMinus (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    {C : PlaceChoice F H} (hSram : IsRamifiedPrimeSet F H Sram) (rd : RichDiagram F H Sram D.T C) :
    Module.Basis (Fin rd.bot.rankB) (ellMinusGroupRing F H ℓ)
      (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] rd.rw.Vθ.ρ.asModule) :=
  Classical.choice (nonempty_basis_Vθ_minus ℓ F H D Sram hSram rd)

/-- Base-changed `R`-basis of `R ⊗ Bθ` of size `rd.bot.rankB`. -/
def basisBθMinus (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    {C : PlaceChoice F H} (rd : RichDiagram F H Sram D.T C) :
    Module.Basis (Fin rd.bot.rankB) (ellMinusGroupRing F H ℓ)
      (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] rd.rw.Bθ.ρ.asModule) :=
  Algebra.TensorProduct.basis (ellMinusGroupRing F H ℓ) rd.basisBθ

/-- **DK `(P4)`**: the explicit quadratic presentation of `∇_ℓ⁻ = R ⊗ ∇` over `R = ℤ_ℓ[G]⁻`
obtained from `R ⊗ Vθ → R ⊗ Bθ → R ⊗ ∇ → 0` in the bases `basisVθMinus` and `basisBθMinus`. -/
def minusQuadraticPresentation (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    {C : PlaceChoice F H} (hSram : IsRamifiedPrimeSet F H Sram) (rd : RichDiagram F H Sram D.T C) :
    QuadraticPresentation (ellMinusGroupRing F H ℓ)
      (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] rd.rw.nabla.ρ.asModule) :=
  QuadraticPresentation.ofExact rd.bot.rankB_pos
    (basisVθMinus ℓ F H D Sram hSram rd)
    (basisBθMinus ℓ F H D Sram rd)
    (f := (vToBLin F H rd).baseChange (ellMinusGroupRing F H ℓ))
    (π := (bToNablaLin F H rd).baseChange (ellMinusGroupRing F H ℓ))
    (lTensor_exact (ellMinusGroupRing F H ℓ)
      (exact_vToBLin_bToNablaLin F H rd) (surjective_bToNablaLin F H rd))
    (LinearMap.lTensor_surjective (ellMinusGroupRing F H ℓ) (surjective_bToNablaLin F H rd))

end Lib.BrumerStark.RitterWeiss
