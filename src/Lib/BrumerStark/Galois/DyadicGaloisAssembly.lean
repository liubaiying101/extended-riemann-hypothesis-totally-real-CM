module

public import Lib.BrumerStark.Assembly.Pillars
public import Lib.BrumerStark.Galois.CharZeroDescent
public import Lib.BrumerStark.Galois.Irreducibility
public import Lib.BrumerStark.Galois.MinimalPrimes
public import Lib.HilbertGalois.Interface.CarayolShimura
public import Lib.HilbertGalois.Interface.WildOrdinarity
public import Lib.HilbertModularForms.Interface.HilbertNewforms
import Lib.BrumerStark.Galois.DVRClosure
import Lib.BrumerStark.Galois.DetCyclotomic
import Lib.BrumerStark.GroupRingForms.Conductor
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.HilbertModularForms.FiniteDim.IntegralLatticeFG

/-!
# Dyadic (`ℓ = 2`) Galois Pillar Assembly

Proves `dyadicGaloisPillar_of_seams` (`DyadicGaloisPillarFor .goodBase`) from `HilbertNewformProp`,
`HilbertGalRepExistenceProp`, and `WildOrdinarityProp`:
1. Splits `FractionRing E.Hecke ≃ₐ[E.O₀] ∏_{p ∈ minPrimes} FractionRing (E.Hecke ⧸ p)` via
   `minimalPrimes_fractionRingEquiv` (`MinimalPrimes`).
2. For each minimal prime `p`, forms the finite `E.O₀`-DVR `O_p := integralClosure E.O₀ K_p`
   (`integralClosure_isDVR_and_finite`, `DVRClosure`), lifts `λ_p : E.Hecke →ₐ[E.O₀] O_p` along
   `heckeAlgebraOn →+* E.Hecke` to a nonzero `2`-ordinary cuspidal eigenform via
   `hNewf.exists_eigenform_of_heckeAlgHom`, constructs `ρ_p : Gal(New.Ω/F) →* GL₂(O_p)` via
   `hExist + hWild`, proves irreducibility via `irreducible_of_ordinary_eigenform`,
   converts upper-triangular ordinarity to lower-triangular ordinarity via
   `isOrdinaryTriangularAt_of_isOrdinaryBasisAt`, and glues into `DyadicGaloisRepDatum` via
   `assembleDyadicGaloisRepDatum` (`CharZeroDescent`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertModularForms
  Lib.HilbertGalois
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra Matrix nonZeroDivisors IsMulCommutative

namespace Lib.BrumerStark.Galois

/-- Extracts the canonical quotient homomorphism from the global dyadic Hecke algebra
`heckeAlgebraOn ... I.M I.hM` to `I.toDatum.Hecke`, matching `T`, `diamondChar`, `U`, and `k`. -/
private lemma dyadic_quotHom {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]
    (D : DyadicData F H) (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (I : ConcreteDyadicHeckeInput D Θ_sharp) :
    let R := dyadicHiRingOver F H I.O₀ D.τ
    letI : CommRing (heckeAlgebraOn (I.k : ℤ) (dyadicFullLevel D I.𝔠)
        (dyadicFullChar D I.O₀ I.𝔠 I.hadm) (dyadicHeckePrimes D) I.M I.hM) :=
      commRing_heckeAlgebraOn (I.k : ℤ) (dyadicFullLevel D I.𝔠)
        (dyadicFullChar D I.O₀ I.𝔠 I.hadm) (dyadicHeckePrimes D) I.M I.hM
    ∃ π : heckeAlgebraOn (I.k : ℤ) (dyadicFullLevel D I.𝔠)
        (dyadicFullChar D I.O₀ I.𝔠 I.hadm) (dyadicHeckePrimes D) I.M I.hM →+* I.toDatum.Hecke,
      (∀ v (hv : v ∈ dyadicHeckePrimes D),
        π (heckeAlgGen (I.k : ℤ) (dyadicFullLevel D I.𝔠) (dyadicFullChar D I.O₀ I.𝔠 I.hadm)
          (dyadicHeckePrimes D) I.M I.hM ⟨v, hv⟩) = I.toDatum.T v) ∧
      (∀ v : HeightOneSpectrum (𝓞 F),
        π (algebraMap R _ (diamondChar F H R v)) =
          algebraMap (dyadicHiRingOver F H I.toDatum.O₀ D.τ) I.toDatum.Hecke
            (diamondChar F H (dyadicHiRingOver F H I.toDatum.O₀ D.τ) v)) ∧
      (∀ v, I.toDatum.U v = I.toDatum.T v) ∧
      I.toDatum.k = I.k := by
  classical
  let Tglob := heckeAlgebraOn (I.k : ℤ) (dyadicFullLevel D I.𝔠)
    (dyadicFullChar D I.O₀ I.𝔠 I.hadm) (dyadicHeckePrimes D) I.M I.hM
  let _ : CommRing Tglob := commRing_heckeAlgebraOn (I.k : ℤ) (dyadicFullLevel D I.𝔠)
    (dyadicFullChar D I.O₀ I.𝔠 I.hadm) (dyadicHeckePrimes D) I.M I.hM
  have h1 : ∀ (v : HeightOneSpectrum (𝓞 F)) (hv : v ∈ dyadicHeckePrimes D),
      Ideal.Quotient.mk (R := Tglob) _ (heckeAlgGen (I.k : ℤ) (dyadicFullLevel D I.𝔠)
        (dyadicFullChar D I.O₀ I.𝔠 I.hadm) (dyadicHeckePrimes D) I.M I.hM ⟨v, hv⟩) = I.toDatum.T v :=
    fun v hv ↦ by
      have hgen : (if hv' : v ∈ dyadicHeckePrimes D then
        (⟨(heckeQ (I.k : ℤ) (dyadicFullLevel D I.𝔠) (dyadicFullChar D I.O₀ I.𝔠 I.hadm)
          (primeIdeal0 v)).restrict (I.hM v hv'), Algebra.subset_adjoin ⟨⟨v, hv'⟩, rfl⟩⟩ : Tglob) else 0) =
        heckeAlgGen (I.k : ℤ) (dyadicFullLevel D I.𝔠) (dyadicFullChar D I.O₀ I.𝔠 I.hadm)
          (dyadicHeckePrimes D) I.M I.hM ⟨v, hv⟩ := by simp only [heckeAlgGen, hv, ↓reduceDIte]
      exact (congrArg (Ideal.Quotient.mk _) hgen).symm
  exact ⟨Ideal.Quotient.mk _, h1, fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩

/-- Prime divisibility characterization of `dyadicFullLevel D 𝔠`: `v ∣ 𝔫 ↔ v ∈ D.S ∨ v ∈ D.T`. -/
private lemma dvd_dyadicFullLevel_iff {F H : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (D : DyadicData F H) {𝔠 : (Ideal (𝓞 F))⁰}
    (h𝔠 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔠.1 ↔ v ∈ D.S)
    (v : HeightOneSpectrum (𝓞 F)) :
    v.asIdeal ∣ (dyadicFullLevel D 𝔠).1 ↔ v ∈ D.S ∨ v ∈ D.T := by
  change v.asIdeal ∣ 𝔠.1 * (prodIdeal D.T).1 ↔ _
  rw [Ideal.dvd_iff_le, v.isPrime.mul_le, ← Ideal.dvd_iff_le, ← Ideal.dvd_iff_le,
    h𝔠 v, prime_dvd_prodIdeal_iff]

/-- Per-factor construction of the `2`-ordinary irreducible representation `ρ : Gal(New.Ω/F) →* GL₂(Op)`
for an abstract finite `ℤ_[2]`-DVR `Op` with fraction field `Kp` and eigensystem `eig : I.toDatum.Hecke →ₐ Op`. -/
private lemma dyadic_factor_rep
    (hNewf : HilbertNewformProp) (hExist : HilbertGalRepExistenceProp) (hWild : WildOrdinarityProp)
    {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]
    (hGood : GoodBase F) (D : DyadicData F H) (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (I : ConcreteDyadicHeckeInput D Θ_sharp) [Algebra F New.Ω]
    (ιp : ℂ ≃+* PadicAlgCl 2)
    (Op Kp : Type) [CommRing Op] [IsDomain Op] [IsDiscreteValuationRing Op]
    [Algebra ℤ_[2] Op] [Module.Finite ℤ_[2] Op]
    [Field Kp] [Algebra Op Kp] [IsFractionRing Op Kp]
    (eig : I.toDatum.Hecke →+* Op)
    (hM_fin : Module.Finite (dyadicHiRingOver F H I.O₀ D.τ) I.M)
    (hR_fin2 : Module.Finite ℤ_[2] (dyadicHiRingOver F H I.O₀ D.τ))
    (hR_finO : Module.Finite I.O₀ (dyadicHiRingOver F H I.O₀ D.τ))
    (hR_tf : Module.IsTorsionFree I.O₀ (dyadicHiRingOver F H I.O₀ D.τ))
    (hR_red : IsReduced (dyadicHiRingOver F H I.O₀ D.τ))
    (hO_char0 : CharZero I.O₀)
    (hπ : letI : CommRing (heckeAlgebraOn (I.k : ℤ) (dyadicFullLevel D I.𝔠)
            (dyadicFullChar D I.O₀ I.𝔠 I.hadm) (dyadicHeckePrimes D) I.M I.hM) :=
          commRing_heckeAlgebraOn (I.k : ℤ) (dyadicFullLevel D I.𝔠)
            (dyadicFullChar D I.O₀ I.𝔠 I.hadm) (dyadicHeckePrimes D) I.M I.hM
          heckeAlgebraOn (I.k : ℤ) (dyadicFullLevel D I.𝔠)
            (dyadicFullChar D I.O₀ I.𝔠 I.hadm) (dyadicHeckePrimes D) I.M I.hM →+* I.toDatum.Hecke)
    (hπ_gen : ∀ v (hv : v ∈ dyadicHeckePrimes D),
      hπ (heckeAlgGen (I.k : ℤ) (dyadicFullLevel D I.𝔠) (dyadicFullChar D I.O₀ I.𝔠 I.hadm)
        (dyadicHeckePrimes D) I.M I.hM ⟨v, hv⟩) = I.toDatum.T v)
    (hπ_diam : ∀ v : HeightOneSpectrum (𝓞 F),
      hπ (algebraMap (dyadicHiRingOver F H I.O₀ D.τ) _
        (diamondChar F H (dyadicHiRingOver F H I.O₀ D.τ) v)) =
        algebraMap (dyadicHiRingOver F H I.toDatum.O₀ D.τ) I.toDatum.Hecke
          (diamondChar F H (dyadicHiRingOver F H I.toDatum.O₀ D.τ) v))
    (hU_eq_T : ∀ v, I.toDatum.U v = I.toDatum.T v)
    (hEk : I.toDatum.k = I.k) :
    ∃ ρ : Gal(New.Ω/F) →* GL (Fin 2) Op,
      IsAdicContinuousRep ρ ∧
      (∀ v : HeightOneSpectrum (𝓞 F), v ∉ D.S → v ∉ D.T →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, ρ g = 1) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), v ∉ D.S → v ∉ D.T →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
            Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) Op) = eig (I.toDatum.T v)) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), v ∉ D.S → v ∉ D.T →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
            (ρ σ : Matrix (Fin 2) (Fin 2) Op).det =
              eig (algebraMap (dyadicHiRingOver F H I.toDatum.O₀ D.τ) I.toDatum.Hecke
                (diamondChar F H (dyadicHiRingOver F H I.toDatum.O₀ D.τ) v) *
                (Ideal.absNorm v.asIdeal : I.toDatum.Hecke) ^ (I.toDatum.k - 1))) ∧
      (∀ w : Fin 2 → Kp, w ≠ 0 →
        ∃ g : Gal(New.Ω/F), ∀ c : Kp,
          ((ρ g : Matrix (Fin 2) (Fin 2) Op).map (algebraMap Op Kp)) *ᵥ w ≠ c • w) ∧
      (∀ v ∈ D.S, ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
        ∃ M : GL (Fin 2) Kp,
          IsOrdinaryTriangularAt ((mapGL (algebraMap Op Kp)).comp ρ) A
            (Ideal.absNorm v.asIdeal) (algebraMap Op Kp (eig (I.toDatum.U v))) M) := by
  classical
  rcases I.hvalid with ⟨hfinO_I, h𝔠, _, _, _, hk_odd, hk3, _, hM_le, hU_bij, _, _, _, _, _⟩
  let R := dyadicHiRingOver F H I.O₀ D.τ
  let _ : CommRing (heckeAlgebraOn (I.k : ℤ) (dyadicFullLevel D I.𝔠)
      (dyadicFullChar D I.O₀ I.𝔠 I.hadm) (dyadicHeckePrimes D) I.M I.hM) :=
    commRing_heckeAlgebraOn (I.k : ℤ) (dyadicFullLevel D I.𝔠)
      (dyadicFullChar D I.O₀ I.𝔠 I.hadm) (dyadicHeckePrimes D) I.M I.hM
  have : Module.Finite ℤ_[2] I.O₀ := hfinO_I
  have : Module.Finite ℤ_[2] R := hR_fin2
  have : Module.Finite I.O₀ R := hR_finO
  have : Module.IsTorsionFree I.O₀ R := hR_tf
  have : IsReduced R := hR_red
  have : CharZero I.O₀ := hO_char0
  have : Module.Finite R I.M := hM_fin
  have h2_dvd : ∀ v : HeightOneSpectrum (𝓞 F), (2 : 𝓞 F) ∈ v.asIdeal →
      v.asIdeal ∣ (dyadicFullLevel D I.𝔠).1 := fun v hv ↦
    (dvd_dyadicFullLevel_iff D h𝔠 v).mpr (Or.inl (D.hS_all v hv))
  obtain ⟨jOp, hjOp_inj, _⟩ := exists_padicAlgCl_hom_of_finite_padicInt 2 Op
  let ι : Op →+* ℂ := ιp.symm.toRingHom.comp jOp
  have hι_inj : Function.Injective ι := ιp.symm.injective.comp hjOp_inj
  let lamGlob : heckeAlgebraOn (I.k : ℤ) (dyadicFullLevel D I.𝔠)
      (dyadicFullChar D I.O₀ I.𝔠 I.hadm) (dyadicHeckePrimes D) I.M I.hM →+* Op :=
    eig.comp hπ
  let lamR : R →+* Op := lamGlob.comp (algebraMap R _)
  let φC : heckeAlgebraOn (I.k : ℤ) (dyadicFullLevel D I.𝔠)
      (dyadicFullChar D I.O₀ I.𝔠 I.hadm) (dyadicHeckePrimes D) I.M I.hM →+* ℂ := ι.comp lamGlob
  let ψO : NarrowRayClassGroup (dyadicFullLevel D I.𝔠) →* Opˣ :=
    (Units.map lamR.toMonoidHom).comp (dyadicFullChar D I.O₀ I.𝔠 I.hadm)
  obtain ⟨g_p, hg_p, hg_p0, hhecke⟩ := hNewf.exists_eigenform_of_heckeAlgHom F I.P (I.k : ℤ)
    (by omega) (dyadicFullLevel D I.𝔠) I.O₀ R (dyadicFullChar D I.O₀ I.𝔠 I.hadm)
    (dyadicHeckePrimes D) I.M hM_le I.hM φC
  have hg_p' : g_p ∈ CuspFormsChar (I.k : ℤ) (dyadicFullLevel D I.𝔠) ((Units.map ι.toMonoidHom).comp ψO) :=
    hg_p
  let a_p : HeightOneSpectrum (𝓞 F) → Op := fun v ↦ eig (I.toDatum.T v)
  let α_p : HeightOneSpectrum (𝓞 F) → Op := fun v ↦ eig (I.toDatum.U v)
  have ha_p : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ (dyadicFullLevel D I.𝔠).1 →
      heckeT (I.k : ℤ) (dyadicFullLevel D I.𝔠) (primeIdeal0 v) g_p = ι (a_p v) • g_p := fun v hv ↦ by
    have hv_good : v ∉ D.S ∧ v ∉ D.T := by simpa [dvd_dyadicFullLevel_iff D h𝔠 v, not_or] using hv
    have hvS : v ∈ dyadicHeckePrimes D := Or.inl hv_good
    simpa [φC, lamGlob, a_p, hπ_gen v hvS] using hhecke ⟨v, hvS⟩
  have hα_p : ∀ v : HeightOneSpectrum (𝓞 F), (2 : 𝓞 F) ∈ v.asIdeal →
      heckeU (I.k : ℤ) (dyadicFullLevel D I.𝔠) (primeIdeal0 v) g_p = ι (α_p v) • g_p := fun v hv ↦ by
    have hvS : v ∈ dyadicHeckePrimes D := Or.inr (D.hS_all v hv)
    simpa [heckeU, φC, lamGlob, α_p, hU_eq_T v, hπ_gen v hvS] using hhecke ⟨v, hvS⟩
  have hα_unit : ∀ v : HeightOneSpectrum (𝓞 F), (2 : 𝓞 F) ∈ v.asIdeal → IsUnit (α_p v) := fun v hv ↦ by
    have hu := isUnit_heckeAlgGen_of_bijOn (I.k : ℤ) (dyadicFullLevel D I.𝔠)
      (dyadicFullChar D I.O₀ I.𝔠 I.hadm) (dyadicHeckePrimes D) D.S (fun _ h ↦ Or.inr h)
      I.M I.hM hU_bij v (D.hS_all v hv)
    simpa [lamGlob, α_p, hU_eq_T v, hπ_gen v (Or.inr (D.hS_all v hv))] using hu.map lamGlob
  obtain ⟨ρ, hcont, hss, hunr, htr, hdt, -⟩ := hExist 2 F hGood I.k hk_odd hk3
    (dyadicFullLevel D I.𝔠) h2_dvd Op ι hι_inj ψO g_p hg_p' hg_p0 a_p α_p ha_p hα_p hα_unit
  have hord := hWild 2 F hGood I.k hk_odd hk3 (dyadicFullLevel D I.𝔠) h2_dvd Op ι hι_inj ψO
    g_p hg_p' hg_p0 a_p α_p ha_p hα_p hα_unit ρ hcont hss hunr htr hdt
  have hirr := irreducible_of_ordinary_eigenform hk3 ι hg_p' hg_p0 a_p ha_p ρ hcont hunr htr hdt
    (fun v hv A hA ↦ let ⟨M, hM⟩ := hord v hv A hA; ⟨α_p v, M, hM⟩)
    (fun P ↦ hNewf.siegel_coeff_bound F P (I.k : ℤ) (by omega) (dyadicFullLevel D I.𝔠) _ g_p hg_p')
  let eFrac : FractionRing Op ≃ₐ[Op] Kp := IsLocalization.algEquiv Op⁰ (FractionRing Op) Kp
  have hψ_diam : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ D.S → v ∉ D.T →
      charOnIdeal ψO v.asIdeal =
        eig (algebraMap (dyadicHiRingOver F H I.toDatum.O₀ D.τ) I.toDatum.Hecke
          (diamondChar F H (dyadicHiRingOver F H I.toDatum.O₀ D.τ) v)) := fun v hvS hvT ↦ by
    have hvc : ¬ v.asIdeal ∣ I.𝔠.1 := fun hd ↦ hvS ((h𝔠 v).mp hd)
    rw [← charOnIdeal_map lamR, charOnIdeal_wkChar_eq_diamondChar I.hadm R D.T ∅ .one hvc hvT (by simp)]
    exact congrArg eig (hπ_diam v)
  refine ⟨ρ, hcont,
    fun v hvS hvT ↦ hunr v (by simp [dvd_dyadicFullLevel_iff D h𝔠 v, hvS, hvT]) (fun h2 ↦ hvS (D.hS_all v h2)),
    fun v hvS hvT ↦ htr v (by simp [dvd_dyadicFullLevel_iff D h𝔠 v, hvS, hvT]) (fun h2 ↦ hvS (D.hS_all v h2)),
    fun v hvS hvT A hA σ hσ ↦ by
      rw [hdt v (by simp [dvd_dyadicFullLevel_iff D h𝔠 v, hvS, hvT]) (fun h2 ↦ hvS (D.hS_all v h2)) A hA σ hσ,
        hψ_diam v hvS hvT, hEk, map_mul, map_pow, map_natCast],
    fun w hw0 ↦ ?_,
    fun v hvS A hA ↦ ?_⟩
  · let w' : Fin 2 → FractionRing Op := fun i ↦ eFrac.symm (w i)
    have hw'0 : w' ≠ 0 := fun h0 ↦ hw0 (funext fun i ↦ by
      have := congrArg eFrac (congrFun h0 i); simpa [w'] using this)
    obtain ⟨g, hg⟩ := hirr w' hw'0
    refine ⟨g, fun c hc ↦ hg (eFrac.symm c) (funext fun i ↦ ?_)⟩
    have hi := congrArg eFrac.symm (congrFun hc i)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Pi.smul_apply,
      smul_eq_mul, map_add, map_mul, repMatrixK] at hi ⊢
    simpa [w', AlgEquiv.commutes] using hi
  · obtain ⟨M, hM⟩ := hord v (D.hS_two v hvS) A hA
    let M' : GL (Fin 2) (FractionRing Op) := M * swapGL (FractionRing Op)
    have hM' := isOrdinaryTriangularAt_of_isOrdinaryBasisAt hM
    let MK : GL (Fin 2) Kp := mapGL eFrac.toRingHom M'
    refine ⟨MK, fun g hg ↦ ?_⟩
    obtain ⟨h01, h00_in, h00_fr⟩ := hM' g hg
    have hconj_e : ∀ a b,
        ((MK⁻¹ * ((mapGL (algebraMap Op Kp)).comp ρ) g * MK : GL (Fin 2) Kp) :
          Matrix (Fin 2) (Fin 2) Kp) a b =
          eFrac ((((M'⁻¹ * ((mapGL (algebraMap Op (FractionRing Op))).comp ρ) g * M' :
            GL (Fin 2) (FractionRing Op)) :
            Matrix (Fin 2) (Fin 2) (FractionRing Op)) a b)) := fun a b ↦ by
      have hcomp : (mapGL (algebraMap Op Kp)).comp ρ =
          (mapGL eFrac.toRingHom).comp ((mapGL (algebraMap Op (FractionRing Op))).comp ρ) := by
        ext x i j; simp [mapGL, AlgEquiv.commutes]
      rw [hcomp]; simp only [MK, MonoidHom.comp_apply, ← map_inv, ← map_mul]; rfl
    refine ⟨by rw [hconj_e, h01, map_zero],
      fun hi ↦ by rw [hconj_e, h00_in hi, map_one],
      fun hf ↦ by rw [hconj_e, h00_fr hf, AlgEquiv.commutes]⟩

/-- **Dyadic (`ℓ = 2`) Galois Pillar** over `GoodBase` fields, assembled from the frozen seams. -/
theorem dyadicGaloisPillar_of_seams
    (hNewf : HilbertNewformProp)
    (hExist : HilbertGalRepExistenceProp)
    (hWild : WildOrdinarityProp) :
    DyadicGaloisPillarFor .goodBase := by
  classical
  intro F H _ _ _ _ _ _ _ _ hGood D Θ_sharp _ I _
  set E := I.toDatum
  rcases I.hvalid with ⟨hfinO_I, _, _, _, _, _, _, _, hM_le, _, _, _, _, _, _⟩
  let R := dyadicHiRingOver F H I.O₀ D.τ
  have hfinO_I' : Module.Finite ℤ_[2] I.O₀ := hfinO_I
  have hR_fin2 : Module.Finite ℤ_[2] R := moduleFinite_dyadicHiRingOver_padicInt (F := F) (H := H) I.O₀ D.τ
  have : IsNoetherianRing R := isNoetherianRing_of_finite_padicInt (p := 2) R
  have hR_finO : Module.Finite I.O₀ R := moduleFinite_dyadicHiRingOver_O (F := F) (H := H) I.O₀ D.τ
  have hR_tf : Module.IsTorsionFree I.O₀ R := isTorsionFree_dyadicHiRingOver_O D I.O₀
  have hR_red : IsReduced R := isReduced_dyadicHiRingOver D I.O₀
  have hO_char0 : CharZero I.O₀ := charZero_of_injective_algebraMap
    (Ribet.algebraMap_padicInt_injective_of_dvr (ℓ := 2) (O := I.O₀))
  have hM_fin : Module.Finite R I.M :=
    Module.Finite.of_injective (Submodule.inclusion hM_le) (Submodule.inclusion_injective hM_le)
  have : Module.Finite ℤ_[2] E.O₀ := E.finiteO
  have : Module.Finite E.O₀ (dyadicHiRingOver F H E.O₀ D.τ) :=
    moduleFinite_dyadicHiRingOver_O (F := F) (H := H) E.O₀ D.τ
  have : Module.Finite (dyadicHiRingOver F H E.O₀ D.τ) E.Hecke := E.finite
  have : Module.Finite E.O₀ E.Hecke := Module.Finite.trans (dyadicHiRingOver F H E.O₀ D.τ) E.Hecke
  have : IsReduced E.Hecke := E.isReduced
  have : Module.IsTorsionFree E.O₀ E.Hecke := E.torsionFree
  have : IsNoetherianRing E.O₀ := IsNoetherianRing.of_finite ℤ_[2] E.O₀
  have : IsNoetherianRing E.Hecke := IsNoetherianRing.of_finite E.O₀ E.Hecke
  have : Fintype (minimalPrimes E.Hecke) := (minimalPrimes.finite_of_isNoetherianRing E.Hecke).fintype
  let e := minimalPrimes_fractionRingEquiv E.O₀ E.Hecke
  let _ : CommRing (heckeAlgebraOn (I.k : ℤ) (dyadicFullLevel D I.𝔠)
      (dyadicFullChar D I.O₀ I.𝔠 I.hadm) (dyadicHeckePrimes D) I.M I.hM) :=
    commRing_heckeAlgebraOn (I.k : ℤ) (dyadicFullLevel D I.𝔠)
      (dyadicFullChar D I.O₀ I.𝔠 I.hadm) (dyadicHeckePrimes D) I.M I.hM
  obtain ⟨π, hπ_gen, hπ_diam, hU_eq_T, hEk⟩ := dyadic_quotHom D Θ_sharp I
  obtain ⟨ιp⟩ := nonempty_complex_ringEquiv_padicAlgCl 2
  let K_p : minimalPrimes E.Hecke → Type := fun p ↦
    let _ : p.1.IsPrime := p.2.1.1; FractionRing (E.Hecke ⧸ p.1)
  let O_p : minimalPrimes E.Hecke → Type := fun p ↦
    let _ : p.1.IsPrime := p.2.1.1; integralClosure E.O₀ (K_p p)
  have hO_p_props : ∀ p : minimalPrimes E.Hecke,
      let _ : p.1.IsPrime := p.2.1.1
      IsDiscreteValuationRing (O_p p) ∧ Module.Finite E.O₀ (O_p p) ∧
        IsFractionRing (O_p p) (K_p p) := fun p ↦ by
    let _ : p.1.IsPrime := p.2.1.1
    let _ : Algebra (FractionRing E.O₀) (K_p p) := (fracToMinimalPrimeFrac E.O₀ p).toAlgebra
    have : IsScalarTower E.O₀ (FractionRing E.O₀) (K_p p) :=
      IsScalarTower.of_algebraMap_eq fun r ↦ (fracToMinimalPrimeFrac_algebraMap E.O₀ p r).symm
    have : FiniteDimensional (FractionRing E.O₀) (K_p p) :=
      finiteDimensional_fractionRing_quot_minimalPrime E.O₀ p
    obtain ⟨hDVR, hfin, _, hfrac⟩ := integralClosure_isDVR_and_finite 2 E.O₀ (K_p p)
    exact ⟨hDVR, hfin, hfrac⟩
  let eig_p : ∀ p : minimalPrimes E.Hecke,
      let _ : p.1.IsPrime := p.2.1.1; E.Hecke →ₐ[E.O₀] O_p p := fun p ↦
    let _ : p.1.IsPrime := p.2.1.1
    let fK : E.Hecke →ₐ[E.O₀] K_p p :=
      (IsScalarTower.toAlgHom E.O₀ (E.Hecke ⧸ p.1) (K_p p)).comp (Ideal.Quotient.mkₐ E.O₀ p.1)
    AlgHom.codRestrict fK (integralClosure E.O₀ (K_p p)) fun t ↦
      (Algebra.IsIntegral.isIntegral (R := E.O₀) t).map fK
  have heig_compat : ∀ (p : minimalPrimes E.Hecke) (t : E.Hecke),
      let _ : p.1.IsPrime := p.2.1.1
      e (algebraMap E.Hecke (FractionRing E.Hecke) t) p =
        algebraMap (O_p p) (K_p p) (eig_p p t) := fun p t ↦ by
    let _ : p.1.IsPrime := p.2.1.1
    dsimp only [e, minimalPrimes_fractionRingEquiv]
    exact congrFun (IsLocalization.lift_eq (M := E.Hecke⁰) (S := FractionRing E.Hecke)
      (P := ∀ q : minimalPrimes E.Hecke, letI : q.1.IsPrime := q.2.1.1; FractionRing (E.Hecke ⧸ q.1))
      _ t) p
  let _ : ∀ p : minimalPrimes E.Hecke, p.1.IsPrime := fun p ↦ p.2.1.1
  let _ : ∀ p : minimalPrimes E.Hecke, IsDiscreteValuationRing (O_p p) := fun p ↦ (hO_p_props p).1
  have _ : ∀ p : minimalPrimes E.Hecke, Module.Finite E.O₀ (O_p p) := fun p ↦ (hO_p_props p).2.1
  have _ : ∀ p : minimalPrimes E.Hecke, IsFractionRing (O_p p) (K_p p) := fun p ↦ (hO_p_props p).2.2
  let _ : ∀ p : minimalPrimes E.Hecke, Algebra ℤ_[2] (O_p p) :=
    fun p ↦ Algebra.compHom (O_p p) (algebraMap ℤ_[2] E.O₀)
  have _ : ∀ p : minimalPrimes E.Hecke, IsScalarTower ℤ_[2] E.O₀ (O_p p) :=
    fun _ ↦ IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : ∀ p : minimalPrimes E.Hecke, Module.Finite ℤ_[2] (O_p p) :=
    fun p ↦ Module.Finite.trans E.O₀ (O_p p)
  have hrep := fun p : minimalPrimes E.Hecke ↦
    dyadic_factor_rep hNewf hExist hWild hGood D Θ_sharp I ιp (O_p p) (K_p p) (eig_p p).toRingHom
      hM_fin hR_fin2 hR_finO hR_tf hR_red hO_char0 π hπ_gen hπ_diam hU_eq_T hEk
  choose ρ_i hcont hunr htr hdt hirr hord using hrep
  exact ⟨assembleDyadicGaloisRepDatum E K_p O_p e eig_p heig_compat ρ_i hcont hunr htr hdt hirr hord⟩

end Lib.BrumerStark.Galois
