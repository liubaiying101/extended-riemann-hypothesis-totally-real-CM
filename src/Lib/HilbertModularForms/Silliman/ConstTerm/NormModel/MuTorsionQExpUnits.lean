module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionApprox
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionUabChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitQExpDescent
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cyclotomic-Unit Lifts and `q`-Series Lattice Helpers (`MuTorsionQExpUnits`)

Arithmetic lifts `sigmaUnit` from `(c_σ : ℕ)` with `Nat.Coprime c_σ (M_big M)` to
`(𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ`, matching `muTorsAct (crtRep p 𝔫 u_σ) t = c_σ • t`, together with
`rmPeriodMap_torsIdxRep_eq_muTorsRep` and `mapFracFormalQSeries_comp_kGlob`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField NumberField.InfinitePlace Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section MuTorsQExpUnits

variable {F : Type} [Field F] [NumberField F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

lemma absNorm_pPart_dvd_torsNorm (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    Ideal.absNorm (pPartIdeal p 𝔫).1 ∣ torsNorm 𝔫 := by
  have h := congrArg (fun x : (Ideal (𝓞 F))⁰ ↦ Ideal.absNorm x.1) (ideal_eq_primeToP_mul_pPart p 𝔫).1
  rw [Submonoid.coe_mul, map_mul] at h
  exact ⟨Ideal.absNorm (primeToPPartIdeal p 𝔫).1, by simpa [torsNorm, mul_comm] using h⟩

lemma absNorm_primeToP_dvd_primeToPNorm (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    Ideal.absNorm (primeToPPartIdeal p 𝔫).1 ∣ primeToPNorm p 𝔫 := by
  have h : Ideal.absNorm (primeToPPartIdeal p 𝔫).1 ∣ pPartNorm p 𝔫 * primeToPNorm p 𝔫 := by
    rw [pPartNorm_mul_primeToPNorm]
    have hm := congrArg (fun x : (Ideal (𝓞 F))⁰ ↦ Ideal.absNorm x.1) (ideal_eq_primeToP_mul_pPart p 𝔫).1
    rw [Submonoid.coe_mul, map_mul] at hm
    exact ⟨Ideal.absNorm (pPartIdeal p 𝔫).1, by simpa [torsNorm] using hm⟩
  have hcop : Nat.Coprime (Ideal.absNorm (primeToPPartIdeal p 𝔫).1) (pPartNorm p 𝔫) := by
    dsimp only [pPartNorm]; exact (ideal_eq_primeToP_mul_pPart p 𝔫).2.1.pow_right _
  exact hcop.dvd_of_dvd_mul_left h

/-- Unit in `(𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ` lifting `c_σ : ℕ` when
`Nat.Coprime c_σ (Ideal.absNorm (pPartIdeal p 𝔫).1)`. -/
def sigmaUnit (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) (c_σ : ℕ)
    (hcop : Nat.Coprime c_σ (Ideal.absNorm (pPartIdeal p 𝔫).1)) :
    (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ :=
  let N := Ideal.absNorm (pPartIdeal p 𝔫).1
  let q := Ideal.Quotient.mk (pPartIdeal p 𝔫).1
  have hbez : (c_σ : ℤ) * Nat.gcdA c_σ N + (N : ℤ) * Nat.gcdB c_σ N = 1 := by
    have h1 := (Nat.gcd_eq_gcd_ab c_σ N).symm
    have hgcd : c_σ.gcd N = 1 := hcop
    rwa [hgcd, Nat.cast_one] at h1
  have hinv_mem : (c_σ : 𝓞 F) * (Nat.gcdA c_σ N : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 := by
    have hdiff : (c_σ : 𝓞 F) * (Nat.gcdA c_σ N : 𝓞 F) - 1 =
        -((N : 𝓞 F) * (Nat.gcdB c_σ N : 𝓞 F)) := by
      have hcast := congrArg (Int.cast : ℤ → 𝓞 F) hbez
      push_cast at hcast
      linear_combination hcast
    rw [hdiff]
    exact (pPartIdeal p 𝔫).1.neg_mem ((pPartIdeal p 𝔫).1.mul_mem_right _ (Ideal.absNorm_mem _))
  have hmul1 : q (c_σ : 𝓞 F) * q (Nat.gcdA c_σ N : 𝓞 F) = 1 := by
    rw [← map_mul, ← map_one q]
    exact Ideal.Quotient.eq.mpr hinv_mem
  ⟨q (c_σ : 𝓞 F), q (Nat.gcdA c_σ N : 𝓞 F), hmul1, by rw [mul_comm, hmul1]⟩

lemma sigmaUnit_coe (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) (c_σ : ℕ)
    (hcop : Nat.Coprime c_σ (Ideal.absNorm (pPartIdeal p 𝔫).1)) :
    ((sigmaUnit p 𝔫 c_σ hcop : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) : 𝓞 F ⧸ (pPartIdeal p 𝔫).1) =
      Ideal.Quotient.mk (pPartIdeal p 𝔫).1 (c_σ : 𝓞 F) :=
  rfl

variable [NumberField.IsTotallyReal F]

lemma absNorm_pPart_dvd_M_big
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) :
    Ideal.absNorm (pPartIdeal p 𝔫).1 ∣ M_big M := by
  have h1 : Ideal.absNorm (pPartIdeal p 𝔫).1 ∣ pPartNorm p 𝔫 * primeToPNorm p 𝔫 :=
    (absNorm_pPart_dvd_torsNorm p 𝔫).trans (pPartNorm_mul_primeToPNorm p 𝔫 ▸ dvd_refl _)
  have h2 : pPartNorm p 𝔫 * primeToPNorm p 𝔫 ∣ M_big M := by
    rw [M_big_eq_D_glob_mul_pPartNorm]
    change pPartNorm p 𝔫 * primeToPNorm p 𝔫 ∣ (M.M_glob * primeToPNorm p 𝔫) * pPartNorm p 𝔫
    exact ⟨M.M_glob, by ring⟩
  exact h1.trans h2

lemma crtRep_sigmaUnit_sub_mem
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c_σ : ℕ) (hc_congr : (D_glob M : ℤ) ∣ (c_σ : ℤ) - 1)
    (hcop : Nat.Coprime c_σ (Ideal.absNorm (pPartIdeal p 𝔫).1)) :
    crtRep p 𝔫 (sigmaUnit p 𝔫 c_σ hcop) - (c_σ : 𝓞 F) ∈ 𝔫.1 := by
  have hp : crtRep p 𝔫 (sigmaUnit p 𝔫 c_σ hcop) - (c_σ : 𝓞 F) ∈ (pPartIdeal p 𝔫).1 :=
    Ideal.Quotient.eq.mp ((crtRep_mk p 𝔫 _).trans (sigmaUnit_coe p 𝔫 c_σ hcop))
  have hd_prime : (Ideal.absNorm (primeToPPartIdeal p 𝔫).1 : ℤ) ∣ (c_σ : ℤ) - 1 := by
    have hd1 : Ideal.absNorm (primeToPPartIdeal p 𝔫).1 ∣ D_glob M :=
      (absNorm_primeToP_dvd_primeToPNorm p 𝔫).trans ⟨M.M_glob, by dsimp only [D_glob]; ring⟩
    exact (Int.natCast_dvd_natCast.mpr hd1).trans hc_congr
  obtain ⟨k, hk⟩ := hd_prime
  have hc_sub_one : (c_σ : 𝓞 F) - 1 ∈ (primeToPPartIdeal p 𝔫).1 := by
    have hcast : (c_σ : 𝓞 F) - 1 = (Ideal.absNorm (primeToPPartIdeal p 𝔫).1 : 𝓞 F) * (k : 𝓞 F) := by
      have := congrArg (Int.cast : ℤ → 𝓞 F) hk
      push_cast at this; exact this
    rw [hcast]
    exact (primeToPPartIdeal p 𝔫).1.mul_mem_right _ (Ideal.absNorm_mem _)
  have hp' : crtRep p 𝔫 (sigmaUnit p 𝔫 c_σ hcop) - (c_σ : 𝓞 F) ∈ (primeToPPartIdeal p 𝔫).1 := by
    have h1 := crtRep_sub_one_mem_primeToP p 𝔫 (sigmaUnit p 𝔫 c_σ hcop)
    rw [show crtRep p 𝔫 (sigmaUnit p 𝔫 c_σ hcop) - (c_σ : 𝓞 F) =
        (crtRep p 𝔫 (sigmaUnit p 𝔫 c_σ hcop) - 1) - ((c_σ : 𝓞 F) - 1) by ring]
    exact (primeToPPartIdeal p 𝔫).1.sub_mem h1 hc_sub_one
  exact mem_ideal_of_mem_primeToP_of_mem_pPart p 𝔫 hp' hp

lemma muTorsAct_crtRep_sigmaUnit
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (c_σ : ℕ) (hc_congr : (D_glob M : ℤ) ∣ (c_σ : ℤ) - 1)
    (hcop : Nat.Coprime c_σ (Ideal.absNorm (pPartIdeal p 𝔫).1)) (t : MuTorsIdx P 𝔫 c) :
    muTorsAct (crtRep p 𝔫 (sigmaUnit p 𝔫 c_σ hcop)) t = c_σ • t := by
  rw [muTorsAct_eq_of_sub_mem (crtRep_sigmaUnit_sub_mem M c_σ hc_congr hcop), muTorsAct_natCast]

lemma rmPeriodMap_torsIdxRep_eq_muTorsRep
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (t : MuTorsIdx P 𝔫 c) (τ : HilbertHalfSpace F) :
    ((M.X c).u τ).expMap (rmPeriodMap τ (torsIdxRep (muTorsToTorsIdx P 𝔫 c t))) =
      ((M.X c).u τ).expMap (rmPeriodMap τ ![0, muTorsRep t]) := by
  have hmem_tors : ![0, muTorsRep t] ∈ torsSubmod P 𝔫 c := by
    rw [torsSubmod, Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply,
      Submodule.restrictScalars_mem, mem_polarizationLattice]
    refine ⟨by simp, ?_⟩
    rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast]
    exact muTorsRep_torsNorm_mem P 𝔫 c t
  have hmk : (Submodule.Quotient.mk ⟨torsIdxRep (muTorsToTorsIdx P 𝔫 c t), by
        simpa [torsSubmod] using torsIdxRep_mem P 𝔫 c (muTorsToTorsIdx P 𝔫 c t)⟩ : TorsIdx P 𝔫 c) =
      Submodule.Quotient.mk ⟨![0, muTorsRep t], hmem_tors⟩ := by
    have h1 := (Submodule.Quotient.mk_surjective _ (muTorsToTorsIdx P 𝔫 c t)).choose_spec
    have h2 : muTorsToTorsIdx P 𝔫 c t = Submodule.Quotient.mk ⟨![0, muTorsRep t], hmem_tors⟩ := by
      have hm := muTorsRep_mk_sub_mem P 𝔫 c t
      conv_lhs => rw [← hm]
      rfl
    exact h1.trans h2
  have hsub : torsIdxRep (muTorsToTorsIdx P 𝔫 c t) - ![0, muTorsRep t] ∈
      polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) :=
    (Submodule.Quotient.eq (torsSubmodQuotKer P 𝔫 c)).mp hmk
  have hlat : rmPeriodMap τ (torsIdxRep (muTorsToTorsIdx P 𝔫 c t) - ![0, muTorsRep t]) ∈
      ((M.X c).u τ).lattice := by
    rw [(M.X c).u_lattice τ]
    exact ⟨_, hsub, rfl⟩
  rw [map_sub] at hlat
  have heq : ((M.X c).u τ).expMap (rmPeriodMap τ (torsIdxRep (muTorsToTorsIdx P 𝔫 c t)) -
      rmPeriodMap τ ![0, muTorsRep t]) = 0 := ((M.X c).u τ).eq_zero_iff _ |>.mp hlat
  rw [map_sub, sub_eq_zero] at heq
  exact heq

lemma mapFracFormalQSeries_comp_kGlob
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (σ : E_cyc M ≃+* E_cyc M)
    (hσ : ∀ x : M.KGlob, σ (kGlobToEcyc M x) = kGlobToEcyc M x) :
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsDomain (FormalQSeries F M_lev M.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    (mapFracFormalQSeries M_lev σ.toRingHom.injective).comp (qExpGlobToEcyc M c) =
      qExpGlobToEcyc M c := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev M.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  refine IsFractionRing.ringHom_ext (A := FormalQSeries F M_lev M.KGlob) fun S ↦ ?_
  change mapFracFormalQSeries M_lev σ.toRingHom.injective
      (qExpGlobToEcyc M c (algebraMap (FormalQSeries F M_lev M.KGlob) _ S)) =
    qExpGlobToEcyc M c (algebraMap (FormalQSeries F M_lev M.KGlob) _ S)
  dsimp only [qExpGlobToEcyc]
  erw [IsFractionRing.lift_algebraMap (A := FormalQSeries F M_lev M.KGlob)]
  dsimp only [RingHom.comp_apply]
  erw [mapFracFormalQSeries_algebraMap]
  congr 1
  ext ν
  change σ ((kGlobToEcyc M) (S.coeff ν)) = (kGlobToEcyc M) (S.coeff ν)
  exact hσ (S.coeff ν)

end MuTorsQExpUnits
end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
