module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.OrbitCyclotomic
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.GeneralCuspGalCong
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1Chart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpGen
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ThetaBridgeGeneral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Formal `q`-Series & Congruence Helpers for `OrbitK1QExp` (`OrbitK1QExpHelpers`)

Provides reusable helper definitions and lemmas for constructing `OrbitK1GenQData` and
`OrbitK1QExp`:
1. `coeffInSubring`, `constHom_mem_coeffInSubring`, `mapFormalQSeries_comp`;
2. `isConvergentQSeries_finset_sum`, `isConvergentQSeries_finset_prod`, `isConvergentQSeries_pow`,
   `analyticOnNhd_finset_prod`;
3. `homogEval`, `map_homogEval`, `homogEval_eq_pow_mul_eval₂`, `isConvergentQSeries_homogEval`,
   `analyticOnNhd_homogEval`;
4. `orbitMOdd_dvd_orbitDGlob` and `cSigma_sub_crtRep_mem`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain NumberField
  NumberField.InfinitePlace Submodule TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  New New.PointFn
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section QSeriesHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Subring of `FormalQSeries F M K` consisting of series whose coefficients all lie in `S`. -/
def coeffInSubring {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {K : Type*} [CommRing K]
    (S : Subring K) : Subring (FormalQSeries F M K) where
  carrier := {f | ∀ ν, f.coeff ν ∈ S}
  zero_mem' _ := S.zero_mem
  one_mem' ν := by
    change (if ν = PosSupport.zero M then (1 : K) else 0) ∈ S
    split_ifs <;> [exact S.one_mem; exact S.zero_mem]
  add_mem' ha hb ν := S.add_mem (ha ν) (hb ν)
  neg_mem' ha ν := S.neg_mem (ha ν)
  mul_mem' ha hb ν := S.sum_mem fun p _ ↦ S.mul_mem (ha p.1) (hb p.2)

lemma constHom_mem_coeffInSubring {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {K : Type*} [CommRing K]
    {S : Subring K} {c : K} (hc : c ∈ S) :
    FormalQSeries.constHom (M := M) c ∈ coeffInSubring S := fun ν ↦ by
  change (if ν = PosSupport.zero M then c else 0) ∈ S
  split_ifs <;> [exact hc; exact S.zero_mem]

lemma mapFormalQSeries_comp {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R S T : Type*}
    [CommRing R] [CommRing S] [CommRing T] (g : S →+* T) (f : R →+* S) (q : FormalQSeries F M R) :
    TateCuspData.mapFormalQSeries g (TateCuspData.mapFormalQSeries f q) =
      TateCuspData.mapFormalQSeries (g.comp f) q :=
  FormalQSeries.ext (funext fun _ ↦ rfl)

lemma isConvergentQSeries_finset_sum {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {ι : Type*} (s : Finset ι)
    {f : ι → FormalQSeries F M ℂ} {Ffn : ι → HilbertHalfSpace F → ℂ}
    (hf : ∀ i ∈ s, IsConvergentQSeries (f i) (Ffn i)) :
    IsConvergentQSeries (∑ i ∈ s, f i) (fun τ ↦ ∑ i ∈ s, Ffn i τ) := by
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using
      (by simpa [map_zero] using isConvergentQSeries_constHom (M := M) (0 : ℂ))
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    intro τ
    refine ⟨((h1 τ).1.add (h2 τ).1).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ by
        change ‖((f a).coeff ν + (∑ i ∈ s, f i).coeff ν) * eF ν.1 τ‖ ≤ _
        rw [add_mul]; exact norm_add_le _ _),
      ((h1 τ).2.add (h2 τ).2).congr_fun fun ν ↦ by
        change ((f a).coeff ν + (∑ i ∈ s, f i).coeff ν) * eF ν.1 τ =
          (f a).coeff ν * eF ν.1 τ + (∑ i ∈ s, f i).coeff ν * eF ν.1 τ
        rw [add_mul]⟩

lemma isConvergentQSeries_finset_prod {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {ι : Type*} (s : Finset ι)
    {f : ι → FormalQSeries F M ℂ} {Ffn : ι → HilbertHalfSpace F → ℂ}
    (hf : ∀ i ∈ s, IsConvergentQSeries (f i) (Ffn i)) :
    IsConvergentQSeries (∏ i ∈ s, f i) (fun τ ↦ ∏ i ∈ s, Ffn i τ) := by
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.prod_empty] using
      (by simpa [map_one] using isConvergentQSeries_constHom (M := M) (1 : ℂ))
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.prod_insert ha] using hasSum_formalQSeries_mul h1 h2

lemma isConvergentQSeries_pow {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {f : FormalQSeries F M ℂ}
    {Ffn : HilbertHalfSpace F → ℂ} (hf : IsConvergentQSeries f Ffn) (k : ℕ) :
    IsConvergentQSeries (f ^ k) (fun τ ↦ Ffn τ ^ k) := by
  induction k with
  | zero =>
    simpa only [pow_zero] using (by simpa [map_one] using isConvergentQSeries_constHom (M := M) (1 : ℂ))
  | succ k ih => simpa only [pow_succ] using hasSum_formalQSeries_mul ih hf

/-- Homogenized evaluation `D^d * Q(N / D)` in a commutative ring `R`. -/
def homogEval {ι A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R) (d : ℕ)
    (D : R) (N : ι → R) (Q : MvPolynomial ι A) : R :=
  ∑ m ∈ Q.support, φ (Q.coeff m) * (∏ g ∈ m.support, N g ^ m g) * D ^ (d - m.sum fun _ e ↦ e)

lemma map_homogEval {ι A R S : Type*} [CommRing A] [CommRing R] [CommRing S] (ψ : R →+* S)
    (φ : A →+* R) (d : ℕ) (D : R) (N : ι → R) (Q : MvPolynomial ι A) :
    ψ (homogEval φ d D N Q) = homogEval (ψ.comp φ) d (ψ D) (fun g ↦ ψ (N g)) Q := by
  simp only [homogEval, map_sum, map_mul, map_prod, map_pow, RingHom.comp_apply]

lemma homogEval_eq_pow_mul_eval₂ {ι A K : Type*} [CommRing A] [Field K] (φ : A →+* K)
    {d : ℕ} {D : K} (hD : D ≠ 0) (N : ι → K) {Q : MvPolynomial ι A} (hdeg : Q.totalDegree ≤ d) :
    homogEval φ d D N Q = D ^ d * MvPolynomial.eval₂ φ (fun g ↦ N g / D) Q := by
  rw [homogEval, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : (m.sum fun _ e ↦ e) ≤ d := le_trans (MvPolynomial.le_totalDegree hm) hdeg
  have hprod : (∏ g ∈ m.support, (N g / D) ^ m g) =
      (∏ g ∈ m.support, N g ^ m g) / D ^ (m.sum fun _ e ↦ e) := by
    simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]; rfl
  rw [show (∏ i ∈ m.support, (N i / D) ^ m i) = (∏ g ∈ m.support, N g ^ m g) / D ^ (m.sum fun _ e ↦ e) from hprod]
  have hpow : D ^ d = D ^ (m.sum fun _ e ↦ e) * D ^ (d - m.sum fun _ e ↦ e) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hDpow : D ^ (m.sum fun _ e ↦ e) ≠ 0 := pow_ne_zero _ hD
  rw [hpow]; field_simp [hDpow]

lemma isConvergentQSeries_homogEval {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {ι A : Type*} [CommRing A]
    (φ : A →+* ℂ) (d : ℕ) {D : FormalQSeries F M ℂ} {N : ι → FormalQSeries F M ℂ}
    {fD : HilbertHalfSpace F → ℂ} {fN : ι → HilbertHalfSpace F → ℂ}
    (hD : IsConvergentQSeries D fD) (hN : ∀ g, IsConvergentQSeries (N g) (fN g))
    (Q : MvPolynomial ι A) :
    IsConvergentQSeries (homogEval (FormalQSeries.constHom.comp φ) d D N Q)
      (fun τ ↦ homogEval φ d (fD τ) (fun g ↦ fN g τ) Q) := by
  refine isConvergentQSeries_finset_sum Q.support fun m _ ↦ ?_
  refine hasSum_formalQSeries_mul (hasSum_formalQSeries_mul (isConvergentQSeries_constHom _) ?_)
    (isConvergentQSeries_pow hD _)
  exact isConvergentQSeries_finset_prod m.support fun g _ ↦ isConvergentQSeries_pow (hN g) _

omit [NumberField.IsTotallyReal F] in
lemma analyticOnNhd_homogEval {ι A : Type*} [CommRing A] (φ : A →+* ℂ) (d : ℕ)
    {fD : HilbertHalfSpace F → ℂ} {fN : ι → HilbertHalfSpace F → ℂ}
    (hD : AnalyticOnNhd ℂ (fun z ↦ fD (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F))
    (hN : ∀ g, AnalyticOnNhd ℂ (fun z ↦ fN g (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F))
    (Q : MvPolynomial ι A) :
    AnalyticOnNhd ℂ (fun z ↦ homogEval φ d (fD (fun w ↦ UpperHalfPlane.ofComplex (z w)))
      (fun g ↦ fN g (fun w ↦ UpperHalfPlane.ofComplex (z w))) Q) (halfSpaceSet F) := by
  intro z₀ hz₀
  refine (Finset.analyticAt_sum Q.support (f := fun m z ↦
      φ (Q.coeff m) * (∏ g ∈ m.support, fN g (fun w ↦ UpperHalfPlane.ofComplex (z w)) ^ m g) *
        fD (fun w ↦ UpperHalfPlane.ofComplex (z w)) ^ (d - m.sum fun _ e ↦ e)) fun m _ ↦ ?_).congr
    (Filter.Eventually.of_forall fun z ↦ by simp [homogEval, Finset.sum_apply])
  have hprod : AnalyticAt ℂ (fun z ↦ ∏ g ∈ m.support, fN g (fun w ↦ UpperHalfPlane.ofComplex (z w)) ^ m g) z₀ :=
    (Finset.analyticAt_prod m.support fun g _ ↦ (hN g z₀ hz₀).pow (m g)).congr
      (Filter.Eventually.of_forall fun z ↦ by simp [Finset.prod_apply])
  exact ((analyticAt_const (v := φ (Q.coeff m))).mul hprod).mul ((hD z₀ hz₀).pow _)

omit [NumberField.IsTotallyReal F] in
lemma analyticOnNhd_finset_prod {ι : Type*} (s : Finset ι)
    {f : ι → HilbertHalfSpace F → ℂ}
    (hf : ∀ i ∈ s, AnalyticOnNhd ℂ (fun z ↦ f i (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F)) :
    AnalyticOnNhd ℂ (fun z ↦ ∏ i ∈ s, f i (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) :=
  fun z₀ hz₀ ↦ (Finset.analyticAt_prod s fun i hi ↦ hf i hi z₀ hz₀).congr
    (Filter.Eventually.of_forall fun z ↦ by simp [Finset.prod_apply])

end QSeriesHelpers

section CongruenceHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma orbitMOdd_dvd_orbitDGlob (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) : orbitMOdd M c ∣ orbitDGlob M := by
  let L_lev := M.r c ^ M.i c * (M.r c * M.r c * 1)
  have hL0 : L_lev ≠ 0 := mul_ne_zero (pow_ne_zero _ (M.hr c).pos.ne') (by simp [(M.hr c).pos.ne'])
  have hsq := card_rmLevelIndex (P.t c) (M.he c) hL0
  have h1 : orbitMOdd M c ∣ L_lev ^ Module.finrank ℚ F * polDegree (P.t c) (M.e c) :=
    mul_dvd_mul_right (dvd_pow_self _ Module.finrank_pos.ne') _
  exact ((h1.trans (dvd_pow_self _ two_ne_zero)).trans (hsq ▸ M.hM_dvd_lev c)).trans (dvd_mul_right _ _)

omit [NumberField.IsTotallyReal F] in
lemma cSigma_sub_crtRep_mem (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    {c_σ : ℕ} (hc1 : 1 ≤ c_σ) (hPc : primeToPNorm p 𝔫 ∣ (c_σ - 1))
    {a_σ : (ZMod (pPartNorm p 𝔫))ˣ} (hchar : (c_σ : ZMod (pPartNorm p 𝔫)) = (a_σ : ZMod (pPartNorm p 𝔫))) :
    (c_σ : 𝓞 F) - crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a_σ) ∈ 𝔫.1 := by
  refine mem_ideal_of_mem_primeToP_of_mem_pPart p 𝔫 ?_ ?_
  · have hnorm_pr : (primeToPNorm p 𝔫 : 𝓞 F) ∈ (primeToPPartIdeal p 𝔫).1 := by
      have hm := congrArg (fun x : (Ideal (𝓞 F))⁰ ↦ Ideal.absNorm x.1) (ideal_eq_primeToP_mul_pPart p 𝔫).1
      rw [Submonoid.coe_mul, map_mul] at hm
      have hcop : Nat.Coprime (Ideal.absNorm (primeToPPartIdeal p 𝔫).1) (pPartNorm p 𝔫) :=
        (ideal_eq_primeToP_mul_pPart p 𝔫).2.1.pow_right _
      have hdvd : Ideal.absNorm (primeToPPartIdeal p 𝔫).1 ∣ primeToPNorm p 𝔫 :=
        hcop.dvd_of_dvd_mul_left (by
          rw [pPartNorm_mul_primeToPNorm]; exact ⟨Ideal.absNorm (pPartIdeal p 𝔫).1, by simpa [torsNorm] using hm⟩)
      obtain ⟨k, hk⟩ := hdvd; rw [hk, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    obtain ⟨q, hq⟩ := hPc
    have hc_sub : (c_σ : 𝓞 F) - 1 ∈ (primeToPPartIdeal p 𝔫).1 := by
      rw [show (c_σ : 𝓞 F) - 1 = ((c_σ - 1 : ℕ) : 𝓞 F) by rw [Nat.cast_sub hc1, Nat.cast_one],
        hq, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ hnorm_pr
    rw [show (c_σ : 𝓞 F) - crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a_σ) =
        ((c_σ : 𝓞 F) - 1) - (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a_σ) - 1) by ring]
    exact Ideal.sub_mem _ hc_sub (crtRep_sub_one_mem_primeToP p 𝔫 _)
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, crtRep_mk, sub_eq_zero,
      ← zmodToQuot_natCast p 𝔫 c_σ, hchar]; rfl

/-- Shared evaluation lemma for `OrbitK1GenQData` (both unshifted `a = 1` and Galois-shifted `a_σ`). -/
lemma orbitK1Gen_eval_core (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (ch : OrbitK1ChartData M 𝔫 c₀) {g : GL (Fin 2) F}
    {MWg : ℂ} (hMWg_ne : MWg ≠ 0) (a : (ZMod (pPartNorm p 𝔫))ˣ) (τ : HilbertHalfSpace F)
    (hlands : LandsIn (((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left ≫
      (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom) ch.W_K1)
    (γ_ev : (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) → GL (Fin 2) F)
    (hγ_pos : ∀ k, γ_ev k ∈ GL2Plus F) (hγ_00 : ∀ k, ((γ_ev k : Matrix (Fin 2) (Fin 2) F) 0 0) ≠ 0)
    (hfib : ∀ k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
        (M.X (orbitClass 𝔫 c₀ k.2)).ηU (γ_ev k • τ) =
          (M.X (orbitClass 𝔫 c₀ k.2)).ηU ((orbitElem M 𝔫 c₀ k.1 k.2 * g) • τ) ∧
        ∀ t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2),
          rmTorsionComplexPt M 𝔫 (orbitClass 𝔫 c₀ k.2) (muTorsToTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2) t) (γ_ev k • τ) =
            rmTorsionComplexPt M 𝔫 (orbitClass 𝔫 c₀ k.2) (muTorsToTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2) t)
              ((orbitElem M 𝔫 c₀ k.1 k.2 * g) • τ)) :
    let fLev (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (ω : OrbitΩ M (orbitClass 𝔫 c₀ k.2))
        (s : OrbitT M (orbitClass 𝔫 c₀ k.2)) :=
      let c_k := orbitClass 𝔫 c₀ k.2
      MWg * ((bruhatAutomorphy (hγ_pos k) (hγ_00 k) τ)⁻¹ *
      rmShiftScaleFactor (M.e c_k) (M.r c_k * M.r c_k * 1)
        (rmLevelU0 (P.t c_k) (M.e c_k) (M.r c_k ^ M.i c_k * (M.r c_k * M.r c_k * 1)) ω)
        (rmLevelU1 (P.t c_k) (M.e c_k) (M.r c_k ^ M.i c_k * (M.r c_k * M.r c_k * 1)) ω) (γ_ev k • τ) *
      rmLevelThetaCoord (P.t c_k) (M.e c_k) 1 (M.r c_k) (γ_ev k • τ) s
        (rmPeriodMap (γ_ev k • τ) ![rmLevelU0 (P.t c_k) (M.e c_k) (M.r c_k ^ M.i c_k * (M.r c_k * M.r c_k * 1)) ω,
          rmLevelU1 (P.t c_k) (M.e c_k) (M.r c_k ^ M.i c_k * (M.r c_k * M.r c_k * 1)) ω]))
    let fTors (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2))
        (s : OrbitT M (orbitClass 𝔫 c₀ k.2)) :=
      let c_k := orbitClass 𝔫 c₀ k.2
      MWg * ((bruhatAutomorphy (hγ_pos k) (hγ_00 k) τ)⁻¹ *
      rmShiftScaleFactor (M.e c_k) (M.r c_k * M.r c_k * 1) 0 (muTorsRep (muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a)) t)) (γ_ev k • τ) *
      rmLevelThetaCoord (P.t c_k) (M.e c_k) 1 (M.r c_k) (γ_ev k • τ) s
        (rmPeriodMap (γ_ev k • τ) ![0, muTorsRep (muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a)) t)]))
    ∀ idx : OrbitK1GenIdx M 𝔫 c₀,
      match idx with
      | .ab j fg => (∏ ω, fLev j ω ((ch.uab j).s₀ ω)) ≠ 0 ∧
          (∏ ω, fLev j ω (fg ω)) = (∏ ω, fLev j ω ((ch.uab j).s₀ ω)) * orbitK1GenVal M 𝔫 c₀ ch.uab ch.tors a (g • τ) (.ab j fg)
      | .abInv j => homogEval M.ιO (ch.uab j).P_r.totalDegree (∏ ω, fLev j ω ((ch.uab j).s₀ ω))
            (fun fg ↦ ∏ ω, fLev j ω (fg ω)) (ch.uab j).P_r ≠ 0 ∧
          (∏ ω, fLev j ω ((ch.uab j).s₀ ω)) ^ (ch.uab j).P_r.totalDegree =
            homogEval M.ιO (ch.uab j).P_r.totalDegree (∏ ω, fLev j ω ((ch.uab j).s₀ ω))
              (fun fg ↦ ∏ ω, fLev j ω (fg ω)) (ch.uab j).P_r * orbitK1GenVal M 𝔫 c₀ ch.uab ch.tors a (g • τ) (.abInv j)
      | .tors j t s => fTors j t (ch.tors j t).s₀ ≠ 0 ∧
          fTors j t s = fTors j t (ch.tors j t).s₀ * orbitK1GenVal M 𝔫 c₀ ch.uab ch.tors a (g • τ) (.tors j t s) := by
  intro fLev fTors idx
  obtain ⟨huab_all, htors_all⟩ := (ch.hW_K1_iff_scale a (g • τ)).mp hlands
  have hsm (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) : orbitElem M 𝔫 c₀ j.1 j.2 • (g • τ) = (orbitElem M 𝔫 c₀ j.1 j.2 * g) • τ :=
    (gl2_mul_smul _ _ _).symm
  have hpre_lev (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (ω : OrbitΩ M (orbitClass 𝔫 c₀ j.2)) :
      let c_j := orbitClass 𝔫 c₀ j.2
      MWg * ((bruhatAutomorphy (hγ_pos j) (hγ_00 j) τ)⁻¹ *
      rmShiftScaleFactor (M.e c_j) (M.r c_j * M.r c_j * 1)
        (rmLevelU0 (P.t c_j) (M.e c_j) (M.r c_j ^ M.i c_j * (M.r c_j * M.r c_j * 1)) ω)
        (rmLevelU1 (P.t c_j) (M.e c_j) (M.r c_j ^ M.i c_j * (M.r c_j * M.r c_j * 1)) ω) (γ_ev j • τ)) ≠ 0 :=
    mul_ne_zero hMWg_ne (mul_ne_zero (inv_ne_zero (bruhatAutomorphy_ne_zero _ _ _)) (by
      simp only [rmShiftScaleFactor, rmGaussFactor, ne_eq, mul_eq_zero, inv_eq_zero,
        Complex.exp_ne_zero, or_self, not_false_eq_true]))
  have hab_den (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) : (∏ ω, fLev j ω ((ch.uab j).s₀ ω)) ≠ 0 ∧
      ∀ fg, (∏ ω, fLev j ω (fg ω)) / (∏ ω, fLev j ω ((ch.uab j).s₀ ω)) =
        orbitAbRatio M (orbitClass 𝔫 c₀ j.2) (ch.uab j).s₀ (orbitElem M 𝔫 c₀ j.1 j.2 • (g • τ)) fg := by
    let c_j := orbitClass 𝔫 c₀ j.2
    have hlands_j : LandsIn ((M.X c_j).ηU (γ_ev j • τ)) (ch.uab j).W_Uab := by
      rw [(hfib j).1, ← hsm j]; exact huab_all j
    have hprod_ne : (∏ ω, rmLevelThetaCoord (P.t c_j) (M.e c_j) 1 (M.r c_j) (γ_ev j • τ) ((ch.uab j).s₀ ω)
        (rmLevelLift (P.t c_j) (M.e c_j) (M.r c_j ^ M.i c_j * (M.r c_j * M.r c_j * 1)) (γ_ev j • τ) ω)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ω _ ↦ (((ch.uab j).hW_Uab_iff _).mp hlands_j).1 ω
    have hden_ne : (∏ ω, fLev j ω ((ch.uab j).s₀ ω)) ≠ 0 := by
      have hfac : (∏ ω, fLev j ω ((ch.uab j).s₀ ω)) =
          (∏ ω, MWg * ((bruhatAutomorphy (hγ_pos j) (hγ_00 j) τ)⁻¹ *
            rmShiftScaleFactor (M.e c_j) (M.r c_j * M.r c_j * 1)
              (rmLevelU0 (P.t c_j) (M.e c_j) (M.r c_j ^ M.i c_j * (M.r c_j * M.r c_j * 1)) ω)
              (rmLevelU1 (P.t c_j) (M.e c_j) (M.r c_j ^ M.i c_j * (M.r c_j * M.r c_j * 1)) ω) (γ_ev j • τ))) *
          (∏ ω, rmLevelThetaCoord (P.t c_j) (M.e c_j) 1 (M.r c_j) (γ_ev j • τ) ((ch.uab j).s₀ ω)
            (rmLevelLift (P.t c_j) (M.e c_j) (M.r c_j ^ M.i c_j * (M.r c_j * M.r c_j * 1)) (γ_ev j • τ) ω)) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun ω _ ↦ ?_
        dsimp only [fLev, rmLevelLift, c_j]; rw [← mul_assoc MWg]; rfl
      rw [hfac]; exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun ω _ ↦ hpre_lev j ω) hprod_ne
    refine ⟨hden_ne, fun fg ↦ ?_⟩
    have hrat : (∏ ω, fLev j ω (fg ω)) / (∏ ω, fLev j ω ((ch.uab j).s₀ ω)) =
        orbitAbRatio M (orbitClass 𝔫 c₀ j.2) (ch.uab j).s₀ (γ_ev j • τ) fg := by
      rw [orbitAbRatio, ← div_eq_mul_inv, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun ω _ ↦ ?_
      dsimp only [fLev, rmLevelLift]
      rw [← mul_assoc MWg ((bruhatAutomorphy (hγ_pos j) (hγ_00 j) τ)⁻¹ * _),
        ← mul_assoc MWg ((bruhatAutomorphy (hγ_pos j) (hγ_00 j) τ)⁻¹ * _)]
      exact mul_div_mul_left _ _ (hpre_lev j ω)
    rw [hrat]
    exact (orbitAbRatio_eq_of_etaU_eq M (orbitClass 𝔫 c₀ j.2) (ch.uab j)
      ((hfib j).1.trans (congrArg (M.X _).ηU (hsm j).symm)) hlands_j).1 fg
  cases idx with
  | ab j fg =>
    obtain ⟨hd, hr⟩ := hab_den j
    exact ⟨hd, ((div_eq_iff hd).mp (hr fg)).trans (mul_comm _ _)⟩
  | abInv j =>
    dsimp only
    obtain ⟨hd, hr⟩ := hab_den j
    rw [homogEval_eq_pow_mul_eval₂ M.ιO hd _ le_rfl]
    have hev_eq : MvPolynomial.eval₂ M.ιO (fun fg ↦ (∏ ω, fLev j ω (fg ω)) / (∏ ω, fLev j ω ((ch.uab j).s₀ ω))) (ch.uab j).P_r =
        MvPolynomial.eval₂ M.ιO (orbitAbRatio M (orbitClass 𝔫 c₀ j.2) (ch.uab j).s₀ (orbitElem M 𝔫 c₀ j.1 j.2 • (g • τ))) (ch.uab j).P_r :=
      congrArg (fun f ↦ MvPolynomial.eval₂ M.ιO f (ch.uab j).P_r) (funext hr)
    have hPr_ne : MvPolynomial.eval₂ M.ιO (orbitAbRatio M (orbitClass 𝔫 c₀ j.2) (ch.uab j).s₀ (orbitElem M 𝔫 c₀ j.1 j.2 • (g • τ))) (ch.uab j).P_r ≠ 0 :=
      ((ch.uab j).hW_Uab_iff _).mp (huab_all j) |>.2
    rw [hev_eq]; refine ⟨mul_ne_zero (pow_ne_zero _ hd) hPr_ne, ?_⟩
    simp only [orbitK1GenVal]; rw [mul_assoc, mul_inv_cancel₀ hPr_ne, mul_one]
  | tors j t s =>
    dsimp only
    let t' := muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a)) t
    have htr := torsRatio_eq_of_pt_eq M 𝔫 (orbitClass 𝔫 c₀ j.2) (ch.tors j t) t'
      ((hsm j).symm ▸ (hfib j).1.symm) ((hsm j).symm ▸ ((hfib j).2 t').symm) (huab_all j) (htors_all j t)
    have hpre_t : MWg * ((bruhatAutomorphy (hγ_pos j) (hγ_00 j) τ)⁻¹ *
        rmShiftScaleFactor (M.e (orbitClass 𝔫 c₀ j.2))
          (M.r (orbitClass 𝔫 c₀ j.2) * M.r (orbitClass 𝔫 c₀ j.2) * 1) 0 (muTorsRep t') (γ_ev j • τ)) ≠ 0 :=
      mul_ne_zero hMWg_ne (mul_ne_zero (inv_ne_zero (bruhatAutomorphy_ne_zero _ _ _)) (by
        simp only [rmShiftScaleFactor, rmGaussFactor, ne_eq, mul_eq_zero, inv_eq_zero,
          Complex.exp_ne_zero, or_self, not_false_eq_true]))
    refine ⟨by dsimp only [fTors]; rw [← mul_assoc MWg]; exact mul_ne_zero hpre_t htr.1, ?_⟩
    dsimp only [fTors, orbitK1GenVal]
    rw [htr.2 s]; dsimp only [t'] at htr ⊢; field_simp [htr.1]

end CongruenceHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
