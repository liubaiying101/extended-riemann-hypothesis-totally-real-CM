module

public import Lib.BrumerStark.Interface.DyadicCongruenceDatum
import Lib.BrumerStark.DyadicRibet.Cor72GaloisSetupHelper2
import Lib.BrumerStark.DyadicRibet.Cor72GaloisSetupHelper3
import Lib.BrumerStark.DyadicRibet.Cor72GaloisSetupHelper4

/-!
# BS2 Corollary 7.2: Verifying `IndistinguishableRibetProp` Hypotheses for `(E, G)`

Given a `DyadicCongruenceDatum E` and `DyadicGaloisRepDatum E`, defines the Eisenstein ideal
`I = ker E.φ`, the characters `χ = ε₂^{k-1}` and `ψ = tautological character`, the chosen places
`A_v` over `v ∈ D.S` and their decomposition groups, and verifies every hypothesis of
`IndistinguishableRibetProp` (`BS2` Cor. 7.2, `L530–532`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra Matrix IsMulCommutative

namespace Lib.BrumerStark.DyadicRibet

section GaloisSetupDefs

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DyadicData F H} {Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)}

/-- The Eisenstein ideal `I := ker(φ : 𝕋 ↠ R / (x))` (`BS2` L531). -/
def dyadicEisensteinIdeal (E : DyadicCongruenceDatum F H D Θ_sharp) : Ideal E.Hecke :=
  RingHom.ker E.φ.toRingHom

/-- Structure map `ℤ_[2] →+* E.Hecke` factoring through `E.O₀`. -/
def padicIntToHecke (E : DyadicCongruenceDatum F H D Θ_sharp) : ℤ_[2] →+* E.Hecke :=
  (algebraMap E.O₀ E.Hecke).comp (algebraMap ℤ_[2] E.O₀)

/-- Structure map `ℤ[Gal(H/F)] →+* E.Hecke` factoring through `R = dyadicHiRingOver F H E.O₀ D.τ`. -/
def groupRingToHecke (E : DyadicCongruenceDatum F H D Θ_sharp) :
    MonoidAlgebra ℤ (H ≃ₐ[F] H) →+* E.Hecke :=
  (algebraMap (dyadicHiRingOver F H E.O₀ D.τ) E.Hecke).comp
    (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRingOver F H E.O₀ D.τ))

/-- The character `χ = ε₂^{k-1} : Gal(Ω/F) →* E.Heckeˣ` (`BS2` L531). -/
def dyadicCycChar (E : DyadicCongruenceDatum F H D Θ_sharp) [Algebra F New.Ω] :
    Gal(New.Ω/F) →* E.Heckeˣ where
  toFun g :=
    (Units.map (padicIntToHecke E).toMonoidHom (New.cyclotomicChar New.Ω 2 g)) ^ (E.k - 1)
  map_one' := by simp
  map_mul' g h := by simp [mul_pow]

/-- The tautological character `ψ : Gal(Ω/F) →* E.Heckeˣ` (`g ↦ [g|_H]`, `BS2` L531). -/
def dyadicTautChar (E : DyadicCongruenceDatum F H D Θ_sharp)
    [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω] :
    Gal(New.Ω/F) →* E.Heckeˣ where
  toFun g :=
    let σ : H ≃ₐ[F] H := AlgEquiv.restrictNormalHom H g
    { val := groupRingToHecke E (MonoidAlgebra.single σ (1 : ℤ))
      inv := groupRingToHecke E (MonoidAlgebra.single σ⁻¹ (1 : ℤ))
      val_inv := by rw [← map_mul, MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one]; exact map_one _
      inv_val := by rw [← map_mul, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one]; exact map_one _ }
  map_one' := by
    ext
    change groupRingToHecke E (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H (1 : Gal(New.Ω/F))) (1 : ℤ)) = 1
    rw [map_one, ← MonoidAlgebra.one_def, map_one]
  map_mul' g h := by
    ext
    change groupRingToHecke E (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H (g * h)) (1 : ℤ)) =
      groupRingToHecke E (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ)) *
      groupRingToHecke E (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H h) (1 : ℤ))
    rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one, map_mul]

/-- Every finite prime `v` of `F` lifts to a valuation subring `A` of `New.Ω` lying over `v`. -/
theorem exists_placeOver_omega [Algebra F New.Ω] (v : HeightOneSpectrum (𝓞 F)) :
    ∃ A : ValuationSubring New.Ω, New.IsPlaceOver A v :=
  Cor72GaloisSetupHelper.exists_placeOver_omega v

/-- Index type `ι = {v // v ∈ D.S}` of primes above `2`. -/
abbrev DyadicPlaceIdx (D : DyadicData F H) : Type := { v : HeightOneSpectrum (𝓞 F) // v ∈ D.S }

/-- Chosen place `A_v` of `New.Ω` lying over `v ∈ D.S`. -/
def dyadicChosenPlace [Algebra F New.Ω] (v : DyadicPlaceIdx D) : ValuationSubring New.Ω :=
  (exists_placeOver_omega (F := F) v.1).choose

theorem dyadicChosenPlace_isPlaceOver [Algebra F New.Ω] (v : DyadicPlaceIdx D) :
    New.IsPlaceOver (dyadicChosenPlace v) v.1 :=
  (exists_placeOver_omega (F := F) v.1).choose_spec

/-- Decomposition group `𝒢_v = decompGroup Gal(Ω/F) A_v` at the chosen place over `v ∈ D.S`. -/
def dyadicDecompGroup [Algebra F New.Ω] (v : DyadicPlaceIdx D) : Subgroup Gal(New.Ω/F) :=
  New.decompGroup Gal(New.Ω/F) (dyadicChosenPlace v)

end GaloisSetupDefs

section HypothesisVerification

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DyadicData F H} {Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)}

/-- `D.S = S_2(F)` is nonempty (`2` is a nonzero non-unit in `𝓞 F`). -/
theorem dyadicS_nonempty (D : DyadicData F H) : D.S.Nonempty :=
  Cor72GaloisSetupHelper.dyadicS_nonempty D

/-- `E.Hecke` is Noetherian (finite over `R_hi(E.O₀)`, which is finite over the DVR `E.O₀`). -/
theorem dyadicHecke_isNoetherian (E : DyadicCongruenceDatum F H D Θ_sharp) :
    IsNoetherianRing E.Hecke :=
  Cor72GaloisSetupHelper.dyadicHecke_isNoetherian E

/-- Every nonzero natural number is a non-zerodivisor in `E.Hecke` (`CharZero E.O₀` + `E.torsionFree`). -/
theorem dyadicHecke_charZero_nonZeroDivisors (E : DyadicCongruenceDatum F H D Θ_sharp) :
    ∀ n : ℕ, n ≠ 0 → (n : E.Hecke) ∈ nonZeroDivisors E.Hecke :=
  Cor72GaloisSetupHelper.dyadicHecke_charZero_nonZeroDivisors E

/-- `I = ker E.φ` is a proper ideal of `E.Hecke` (since `¬ IsUnit E.x`). -/
theorem dyadicEisensteinIdeal_ne_top (E : DyadicCongruenceDatum F H D Θ_sharp) :
    dyadicEisensteinIdeal E ≠ ⊤ :=
  Cor72GaloisSetupHelper.dyadicEisensteinIdeal_ne_top E

/-- Residual indistinguishability `χ ≡ ψ (mod 𝔪_𝕋)` (`BS2` L531: `G` is a `2`-group and
`char(𝕋/𝔪) = 2`). -/
theorem dyadicHecke_res_indistinguishable (E : DyadicCongruenceDatum F H D Θ_sharp)
    [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω] :
    ∀ g : Gal(New.Ω/F),
      ((dyadicCycChar E g : E.Heckeˣ) : E.Hecke) - ((dyadicTautChar E g : E.Heckeˣ) : E.Hecke) ∈
        IsLocalRing.maximalIdeal E.Hecke :=
  Cor72GaloisSetupHelper.dyadicHecke_res_indistinguishable E

/-- Global trace and determinant congruences mod `I` for `G.ρ` via Chebotarev density (`BS2` L531). -/
theorem dyadicGalois_trace_det_congr (E : DyadicCongruenceDatum F H D Θ_sharp)
    [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω] (G : DyadicGaloisRepDatum E) :
    (∀ g : Gal(New.Ω/F), ∃ t : E.Hecke,
      algebraMap E.Hecke (FractionRing E.Hecke) t =
          Matrix.trace (G.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) ∧
        t - (((dyadicCycChar E g : E.Heckeˣ) : E.Hecke) +
            ((dyadicTautChar E g : E.Heckeˣ) : E.Hecke)) ∈ dyadicEisensteinIdeal E) ∧
    (∀ g : Gal(New.Ω/F), ∃ d : E.Hecke,
      algebraMap E.Hecke (FractionRing E.Hecke) d =
          (G.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)).det ∧
        d - ((dyadicCycChar E g : E.Heckeˣ) : E.Hecke) *
            ((dyadicTautChar E g : E.Heckeˣ) : E.Hecke) ∈ dyadicEisensteinIdeal E) :=
  Cor72GaloisSetupHelper.dyadicGalois_trace_det_congr E G

/-- Local lower-triangularity with `ξ_v ≡ ψ (mod I)` at every `v ∈ D.S` (`BS2` Lemma 6.4(1), L531). -/
theorem dyadicGalois_local_triangular (E : DyadicCongruenceDatum F H D Θ_sharp)
    [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω] (G : DyadicGaloisRepDatum E) :
    ∃ (M : DyadicPlaceIdx D → GL (Fin 2) (FractionRing E.Hecke))
      (η ξ : ∀ v : DyadicPlaceIdx D, dyadicDecompGroup v →* E.Heckeˣ),
      (∀ (v : DyadicPlaceIdx D) (σ : dyadicDecompGroup v),
        (((M v)⁻¹ * G.ρ σ * M v : GL (Fin 2) (FractionRing E.Hecke)) :
            Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 0 0 =
          algebraMap E.Hecke (FractionRing E.Hecke) ((η v σ : E.Heckeˣ) : E.Hecke) ∧
        (((M v)⁻¹ * G.ρ σ * M v : GL (Fin 2) (FractionRing E.Hecke)) :
            Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 0 1 = 0 ∧
        (((M v)⁻¹ * G.ρ σ * M v : GL (Fin 2) (FractionRing E.Hecke)) :
            Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 1 1 =
          algebraMap E.Hecke (FractionRing E.Hecke) ((ξ v σ : E.Heckeˣ) : E.Hecke)) ∧
      (∀ (v : DyadicPlaceIdx D) (σ : dyadicDecompGroup v),
        ((ξ v σ : E.Heckeˣ) : E.Hecke) - ((dyadicTautChar E σ : E.Heckeˣ) : E.Hecke) ∈
          dyadicEisensteinIdeal E) :=
  Cor72GaloisSetupHelper.dyadicGalois_local_triangular E G

/-- `span_𝕋 ρ(Gal(Ω/F))` is a finitely generated `𝕋`-module (submodule of `G.lattice`). -/
theorem dyadicGalois_span_finite (E : DyadicCongruenceDatum F H D Θ_sharp)
    [Algebra F New.Ω] (G : DyadicGaloisRepDatum E) :
    Module.Finite E.Hecke (Submodule.span E.Hecke (Set.range fun g : Gal(New.Ω/F) ↦
      (G.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)))) :=
  Cor72GaloisSetupHelper.dyadicGalois_span_finite E G

end HypothesisVerification

end Lib.BrumerStark.DyadicRibet
