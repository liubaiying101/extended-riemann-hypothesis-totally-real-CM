module

public import Lib.BrumerStark.Ribet.CocycleDefs
import Lib.BrumerStark.Ribet.SurjectionMaps

/-!
# Surjection from `∇_Σ^T(H)_{R_Ψ^#}` onto `B^p` (DK §9.4, Thm 9.8)

Combines `exists_alpha`, `exists_gamma`, and `RitterWeissDatum.extensionClass` with a Short Five
Lemma diagram chase over `R_Ψ` to obtain the `R_Ψ`-linear surjection
`β : R_Ψ^# ⊗_{ℤ_ℓ[G]⁻} ∇_ℓ⁻ ↠ B^p` (Dasgupta–Kakde (2023), Thm 9.8).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.Ribet

section Surjection

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DKSData ℓ F H} {Sram : Finset (HeightOneSpectrum (𝓞 F))}
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  {G' : Subgroup (H ≃ₐ[F] H)} {χ : G' →* Oˣ} {θ : chiComponent O (H ≃ₐ[F] H) G' χ} {m : ℕ}
  {E : EisensteinCongruenceDatum ℓ F H D Sram O G' χ θ m}
  [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω]
  {G : OrdinaryHilbertGaloisRepDatum E}

/-- **Dasgupta–Kakde Theorem 9.8** (Dasgupta–Kakde (2023)): combining `exists_alpha`, `exists_gamma`,
and `RW.extensionClass` yields a surjective `R_Ψ`-linear map `R_Ψ^# ⊗_{ℤ_ℓ[G]⁻} ∇_ℓ⁻ ↠ B^p`. -/
theorem exists_surj_nabla_to_Bp
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    (RW : RitterWeissDatum ℓ F H D Sram) :
    letI : Algebra (ellMinusGroupRing F H ℓ)
        (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) :=
      (minusToRΨSharp D.hℓ_odd hG'_index χ hχ_odd θ).toAlgebra
    ∃ β : (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) ⊗[ellMinusGroupRing F H ℓ]
        (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla)
        →ₗ[trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ] Bp W hSram,
      Function.Surjective β := by
  let : Algebra (ellMinusGroupRing F H ℓ)
      (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) :=
    (minusToRΨSharp D.hℓ_odd hG'_index χ hχ_odd θ).toAlgebra
  have : IsGalois F (kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram) :=
    isGalois_kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  obtain ⟨α, hα_surj, hα_frob⟩ := exists_alpha hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  obtain ⟨γ, hγ_surj, hγ_loc⟩ := exists_gamma hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  obtain ⟨β₀, hβ_incl, hβ_proj⟩ := RW.extensionClass
    (B0Twist W hSram hG'_index hχ_odd)
    (BpTwist W hSram hG'_index hχ_odd)
    (B1Twist W hSram hG'_index hχ_odd)
    (ιTwist W hSram hG'_index hχ_odd)
    (πTwist W hSram hG'_index hχ_odd)
    (ιTwist_injective W hSram hG'_index hχ_odd)
    (πTwist_surjective W hSram hG'_index hχ_odd)
    (exact_ιTwist_πTwist W hSram hG'_index hχ_odd)
    α γ
    (kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram)
    (kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram)
    (kappaOnField_mul hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram)
    hα_frob hγ_loc
  refine ⟨TwistMod.extendLinear β₀, fun x ↦ ?_⟩
  obtain ⟨z, hz⟩ := hγ_surj ((B0Sub W hSram).mkQ x)
  have hproj_surj : Function.Surjective
      ((RW.proj.baseChange (ellMinusGroupRing F H ℓ)).baseChange
        (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ)) :=
    LinearMap.lTensor_surjective _ (LinearMap.lTensor_surjective _ RW.proj_surjective)
  obtain ⟨n, hn⟩ := hproj_surj z
  have hπ_comm : ∀ u,
      (B0Sub W hSram).mkQ (TwistMod.extendLinear β₀ u) =
        TwistMod.extendLinear γ
          (((RW.proj.baseChange (ellMinusGroupRing F H ℓ)).baseChange
            (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ)) u) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul r m =>
      simp only [TwistMod.extendLinear_tmul, LinearMap.baseChange_tmul, map_smul]
      congr 1
      exact congrArg (fun f ↦ (f m).val) hβ_proj
    | add u₁ u₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have hsub_mem : x - TwistMod.extendLinear β₀ n ∈ B0Sub W hSram := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (B0Sub W hSram).mkQ (x - TwistMod.extendLinear β₀ n) = 0
    rw [map_sub, hπ_comm n, hn, hz, sub_self]
  obtain ⟨c, hc⟩ := hα_surj ⟨x - TwistMod.extendLinear β₀ n, hsub_mem⟩
  have hι_comm : ∀ u,
      TwistMod.extendLinear β₀
          (((RW.incl.baseChange (ellMinusGroupRing F H ℓ)).baseChange
            (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ)) u) =
        (TwistMod.extendLinear α u : Bp W hSram) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul r m =>
      simp only [TwistMod.extendLinear_tmul, LinearMap.baseChange_tmul]
      change r • (β₀ (RW.incl.baseChange _ m)).val = r • ((α m).val : Bp W hSram)
      congr 1
      exact congrArg (fun f ↦ (f m).val) hβ_incl
    | add u₁ u₂ h₁ h₂ => simp [map_add, h₁, h₂]
  refine ⟨n + ((RW.incl.baseChange (ellMinusGroupRing F H ℓ)).baseChange
      (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ)) c, ?_⟩
  rw [map_add, hι_comm c, hc]
  simp

end Surjection

end Lib.BrumerStark.Ribet
