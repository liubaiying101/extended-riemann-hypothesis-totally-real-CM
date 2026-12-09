module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionQExpChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitQExpDescent
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionQSeriesConv
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Algebraic `q`-Expansion on `U_1(c)` (`MuTorsionQExp`)
Injective `qExp_U1 M c : (U_1 M 𝔫 c).functionField →+* Frac(FormalQSeries F (M_lev M c) (E_cyc M))`
compatible with `qExp_Uab_glob M c` along `u1ToUab M 𝔫 c`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex NumberField NumberField.InfinitePlace Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  New New.PointFn New.Variety
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section MuTorsQExp

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

private lemma clear_denom_eval₂_u1 {σ R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a : σ → S) (u uinv : S) (hu : u * uinv = 1) (P : MvPolynomial σ R) :
    u ^ P.totalDegree * MvPolynomial.eval₂ φ (fun i ↦ a i * uinv) P =
      ∑ s ∈ P.support, φ (P.coeff s) * u ^ (P.totalDegree - s.sum fun _ k ↦ k) * ∏ i ∈ s.support, a i ^ s i := by
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hpow : u ^ P.totalDegree = u ^ (P.totalDegree - s.sum fun _ k ↦ k) * ∏ i ∈ s.support, u ^ s i := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]; congr 1; exact (Nat.sub_add_cancel (MvPolynomial.le_totalDegree hs)).symm
  change u ^ P.totalDegree * (φ (P.coeff s) * ∏ i ∈ s.support, (a i * uinv) ^ s i) = _
  rw [hpow, show u ^ (P.totalDegree - s.sum fun _ k ↦ k) * (∏ i ∈ s.support, u ^ s i) *
      (φ (P.coeff s) * ∏ i ∈ s.support, (a i * uinv) ^ s i) = φ (P.coeff s) *
      u ^ (P.totalDegree - s.sum fun _ k ↦ k) * ((∏ i ∈ s.support, u ^ s i) * ∏ i ∈ s.support, (a i * uinv) ^ s i) by ring]
  congr 1; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_pow, mul_left_comm, ← mul_pow, hu, one_pow, mul_one]

/-- Bundled `E_cyc M`-valued `q`-expansion data on `U_1 M 𝔫 c`. -/
structure MuTorsQExpData (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) where
  ch : MuTorsQExpChartData M c
  qExp_U1 : letI : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
    letI : IsDomain (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) (E_cyc M)) := isDomain_formalQSeries
    (U_1 M 𝔫 c).functionField →+* FractionRing (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) (E_cyc M))
  qExp_U1_comp_u1ToUab : letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
    letI : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
    letI : IsDominant (u1ToUab M 𝔫 c) := isDominant_u1ToUab M 𝔫 c
    letI : IsDomain (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) (E_cyc M)) := isDomain_formalQSeries
    qExp_U1.comp (dominantFunctionFieldMap (u1ToUab M 𝔫 c)).hom = (qExpGlobToEcyc M c).comp (qExp_Uab_glob M c)
  qExp_U1_g_tors : ∀ (t : MuTorsIdx P 𝔫 c) (j : RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)),
    letI : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
    letI : Nonempty ch.W_U1 := ⟨⟨((muTorsClosure M 𝔫 c).point ch.uab.τ₀).left (IsLocalRing.closedPoint ℂ), ch.hW_U1_pt trivial⟩⟩
    letI : IsDomain (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) (E_cyc M)) := isDomain_formalQSeries
    qExp_U1 ((U_1 M 𝔫 c).germToFunctionField ch.W_U1 (ch.π_U1 (MvPolynomial.X (t, j)))) =
      algebraMap _ _ (muTorsThetaQSeries P c 𝔫 (M.he c) (M.hr c) (M.i c) (M_big M) t j (zetaBigEcyc M)) /
        algebraMap _ _ (muTorsThetaQSeries P c 𝔫 (M.he c) (M.hr c) (M.i c) (M_big M) t (ch.s₀ t) (zetaBigEcyc M))
  denom_t_ne_zero : ∀ t : MuTorsIdx P 𝔫 c,
    muTorsThetaQSeries P c 𝔫 (M.he c) (M.hr c) (M.i c) (M_big M) t (ch.s₀ t) (zetaBigEcyc M) ≠ 0

/-- Existence of `MuTorsQExpData M c`. -/
theorem exists_muTorsQExpData (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) : Nonempty (MuTorsQExpData M c) := by
  classical
  obtain ⟨ch⟩ := exists_muTorsQExpChartData M c
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  let : IsDominant (u1ToUab M 𝔫 c) := isDominant_u1ToUab M 𝔫 c
  let : Nonempty ch.W_U1 := ⟨⟨((muTorsClosure M 𝔫 c).point ch.uab.τ₀).left (IsLocalRing.closedPoint ℂ), ch.hW_U1_pt trivial⟩⟩
  let : Nonempty ch.uab.W_Uab := ⟨⟨(M.X c).ηU ch.uab.τ₀ (IsLocalRing.closedPoint ℂ), ch.uab.hW_Uab_pt trivial⟩⟩
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev M.OGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M_lev M.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let Q_E := FormalQSeries F M_lev (E_cyc M)
  let FQ_E := FractionRing Q_E
  let R₀ := Γ((M.X c).U_ab.toScheme, ch.uab.W_Uab)
  let : Fintype (MuTorsIdx P 𝔫 c) := Fintype.ofFinite _
  let num_t (t) (j) : Q_E := muTorsThetaQSeries P c 𝔫 (M.he c) (M.hr c) (M.i c) (M_big M) t j (zetaBigEcyc M)
  let denom_t (t) : Q_E := num_t t (ch.s₀ t)
  let numCleared_E (k : MuTorsIdx P 𝔫 c × _) : Q_E := num_t k.1 k.2 * ∏ t ∈ Finset.univ.erase k.1, denom_t t
  let denomProd_E : Q_E := ∏ t : MuTorsIdx P 𝔫 c, denom_t t
  let A_ℂ (t : MuTorsIdx P 𝔫 c) (j : RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)) (τ : HilbertHalfSpace F) : ℂ :=
    muTorsScaleFactor (M.e c) (M.r c) (muTorsRep t) τ * rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ j (rmPeriodMap τ ![0, muTorsRep t])
  let numCleared_ℂ (k : MuTorsIdx P 𝔫 c × _) (τ : HilbertHalfSpace F) : ℂ := A_ℂ k.1 k.2 τ * ∏ t ∈ Finset.univ.erase k.1, A_ℂ t (ch.s₀ t) τ
  let denomProd_ℂ (τ : HilbertHalfSpace F) : ℂ := ∏ t : MuTorsIdx P 𝔫 c, A_ℂ t (ch.s₀ t) τ
  have hζ_map : Units.map (eCycToComplex M).toMonoidHom (zetaBigEcyc M) = zetaBigComplex (M_big M) := Units.ext (eCycToComplex_zetaBigEcyc M)
  have hA_conv (t) (j) : IsConvergentQSeries (TateCuspData.mapFormalQSeries (eCycToComplex M) (num_t t j)) (A_ℂ t j) := by
    dsimp only [num_t]; rw [muTorsThetaQSeries_map, hζ_map]
    exact isConvergentQSeries_muTorsThetaQSeries P c 𝔫 (M.he c) (M.hr c) (M.i c) (M_big M) (odd_card_rmLevelIndex_base M c)
      ((card_rmLevelIndex_dvd_D_glob M c).trans (M_big_eq_D_glob_mul_pPartNorm M ▸ dvd_mul_right _ _)) (dvd_mul_left _ _)
      ((r_dvd_D_glob M c).trans (M_big_eq_D_glob_mul_pPartNorm M ▸ dvd_mul_right _ _)) (M_big_ne_zero M) t j
  have hnumCleared_conv (k) : IsConvergentQSeries (TateCuspData.mapFormalQSeries (eCycToComplex M) (numCleared_E k)) (numCleared_ℂ k) := by
    simp only [numCleared_E, map_mul, map_prod]
    exact hasSum_formalQSeries_mul (hA_conv k.1 k.2) (isConvergentQSeries_prod _ fun t _ ↦ hA_conv t (ch.s₀ t))
  have hdenomProd_conv : IsConvergentQSeries (TateCuspData.mapFormalQSeries (eCycToComplex M) denomProd_E) denomProd_ℂ := by
    simp only [denomProd_E, map_prod]; exact isConvergentQSeries_prod _ fun t _ ↦ hA_conv t (ch.s₀ t)
  have hA_an (t) (j) (τ₀ : InfinitePlace F → ℂ) (hτ₀ : τ₀ ∈ halfSpaceSet F) :
      AnalyticAt ℂ (fun z ↦ A_ℂ t j (fun w ↦ UpperHalfPlane.ofComplex (z w))) τ₀ :=
    muTorsScaleFactor_mul_analyticAt_tau (P.t c) (M.he c) (M.r c) (muTorsRep t) j hτ₀
  have hdenom_ℂ_ne (τ : HilbertHalfSpace F) (hτ : ∀ t, rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (ch.s₀ t) (rmPeriodMap τ ![0, muTorsRep t]) ≠ 0) :
      denomProd_ℂ τ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ ↦ mul_ne_zero (muTorsScaleFactor_ne_zero _ _ _ _) (hτ t)
  have hdenomProd_E_ne : denomProd_E ≠ 0 := fun h0 ↦ by
    have hs1 : HasSum (fun ν : PosSupport M_lev ↦ (0 : FormalQSeries F M_lev ℂ).coeff ν * eF ν.1 ch.uab.τ₀)
        (denomProd_ℂ ch.uab.τ₀) := by simpa [h0] using (hdenomProd_conv ch.uab.τ₀).2
    have hs0 : HasSum (fun ν : PosSupport M_lev ↦ (0 : FormalQSeries F M_lev ℂ).coeff ν * eF ν.1 ch.uab.τ₀) 0 := by
      have h0 : (fun ν : PosSupport M_lev ↦ (0 : FormalQSeries F M_lev ℂ).coeff ν * eF ν.1 ch.uab.τ₀) = 0 :=
        funext fun _ ↦ zero_mul _
      rw [h0]; exact hasSum_zero
    exact hdenom_ℂ_ne ch.uab.τ₀ ch.hs₀_ne (hs1.unique hs0)
  have hdenomFQ_ne : algebraMap Q_E FQ_E denomProd_E ≠ 0 :=
    fun h ↦ hdenomProd_E_ne (IsFractionRing.injective Q_E FQ_E (h.trans (map_zero _).symm))
  let denomInv_E : FQ_E := (algebraMap Q_E FQ_E denomProd_E)⁻¹
  have hdenom_mul : algebraMap Q_E FQ_E denomProd_E * denomInv_E = 1 := mul_inv_cancel₀ hdenomFQ_ne
  let const_E : R₀ →+* FQ_E :=
    (qExpGlobToEcyc M c).comp ((qExp_Uab_glob M c).comp ((M.X c).U_ab.toScheme.germToFunctionField ch.uab.W_Uab).hom)
  let ratio_E (k : MuTorsIdx P 𝔫 c × _) : FQ_E := algebraMap Q_E FQ_E (numCleared_E k) * denomInv_E
  let toE_O : FormalQSeries F M_lev M.OGlob →+* Q_E :=
    TateCuspData.mapFormalQSeries (M := M_lev) ((kGlobToEcyc M).comp (algebraMap M.OGlob M.KGlob))
  have h_eCyc_toE_O (S : FormalQSeries F M_lev M.OGlob) :
      TateCuspData.mapFormalQSeries (eCycToComplex M) (toE_O S) = TateCuspData.mapFormalQSeries M.ιO S := by
    ext ν; change eCycToComplex M (kGlobToEcyc M (algebraMap M.OGlob M.KGlob (S.coeff ν))) = M.ιO (S.coeff ν)
    rw [← RingHom.comp_apply (eCycToComplex M), eCycToComplex_comp_kGlobToEcyc]; exact IsFractionRing.lift_algebraMap M.hιO _
  have h_qExpGlob_toE (S : FormalQSeries F M_lev M.OGlob) :
      qExpGlobToEcyc M c (algebraMap (FormalQSeries F M_lev M.KGlob) _
          (TateCuspData.mapFormalQSeries (algebraMap M.OGlob M.KGlob) S)) =
        algebraMap Q_E FQ_E (toE_O S) := by
    dsimp only [qExpGlobToEcyc]
    rw [IsFractionRing.lift_algebraMap (A := FormalQSeries F M_lev M.KGlob)]
    exact congrArg (algebraMap Q_E FQ_E) (FormalQSeries.ext (funext fun _ ↦ rfl))
  let w_uab (b : R₀) := ch.uab.eval_W_Uab b
  let N_uab (b : R₀) : FormalQSeries F M_lev M.OGlob := (w_uab b).choose
  let D_uab (b : R₀) : FormalQSeries F M_lev M.OGlob := (w_uab b).choose_spec.choose
  let fN_uab (b : R₀) : HilbertHalfSpace F → ℂ := (w_uab b).choose_spec.choose_spec.choose
  let fD_uab (b : R₀) : HilbertHalfSpace F → ℂ := (w_uab b).choose_spec.choose_spec.choose_spec.choose
  have hw_spec (b : R₀) := (w_uab b).choose_spec.choose_spec.choose_spec.choose_spec
  have hq_uab (b : R₀) : qExp_Uab_glob M c ((M.X c).U_ab.toScheme.germToFunctionField ch.uab.W_Uab b) =
      algebraMap (FormalQSeries F M_lev M.KGlob) _ (TateCuspData.mapFormalQSeries (algebraMap M.OGlob M.KGlob) (N_uab b)) /
        algebraMap (FormalQSeries F M_lev M.KGlob) _ (TateCuspData.mapFormalQSeries (algebraMap M.OGlob M.KGlob) (D_uab b)) :=
    (hw_spec b).2.1
  have hev_uab (b : R₀) (τ : HilbertHalfSpace F) (hτ : LandsIn ((M.X c).ηU τ) ch.uab.W_Uab) :
      fD_uab b τ ≠ 0 ∧ fD_uab b τ * evalAtComplexPoint ((M.X c).ηU τ) hτ b = fN_uab b τ :=
    ⟨((hw_spec b).2.2.2.2.2.2 τ hτ).1, ((hw_spec b).2.2.2.2.2.2 τ hτ).2.symm⟩
  have hker_and_inj (Q_poly : MvPolynomial _ R₀) :
      let D_base_O : FormalQSeries F M_lev M.OGlob := ∏ s ∈ Q_poly.support, D_uab (Q_poly.coeff s)
      let N_cl_O (s : _ →₀ ℕ) : FormalQSeries F M_lev M.OGlob :=
        N_uab (Q_poly.coeff s) * ∏ s' ∈ Q_poly.support.erase s, D_uab (Q_poly.coeff s')
      let PolyNum_E : Q_E := ∑ s ∈ Q_poly.support, toE_O (N_cl_O s) *
        denomProd_E ^ (Q_poly.totalDegree - s.sum fun _ k ↦ k) * ∏ k ∈ s.support, numCleared_E k ^ s k
      let G_ℂ (τ : HilbertHalfSpace F) : ℂ := ∑ s ∈ Q_poly.support,
        (fN_uab (Q_poly.coeff s) τ * ∏ s' ∈ Q_poly.support.erase s, fD_uab (Q_poly.coeff s') τ) *
          denomProd_ℂ τ ^ (Q_poly.totalDegree - s.sum fun _ k ↦ k) * ∏ k ∈ s.support, numCleared_ℂ k τ ^ s k
      (MvPolynomial.eval₂ const_E ratio_E Q_poly = 0 ↔ PolyNum_E = 0) ∧
      IsConvergentQSeries (TateCuspData.mapFormalQSeries (eCycToComplex M) PolyNum_E) G_ℂ ∧
      AnalyticOnNhd ℂ (fun z ↦ G_ℂ (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) ∧
      ∀ τ, LandsIn ((muTorsClosure M 𝔫 c).point τ).left ch.W_U1 →
        (∏ s ∈ Q_poly.support, fD_uab (Q_poly.coeff s) τ) * denomProd_ℂ τ ^ Q_poly.totalDegree ≠ 0 ∧
        G_ℂ τ = ((∏ s ∈ Q_poly.support, fD_uab (Q_poly.coeff s) τ) * denomProd_ℂ τ ^ Q_poly.totalDegree) *
          ofSection (ch.π_U1 Q_poly) (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left := by
    intro D_base_O N_cl_O PolyNum_E G_ℂ
    have hD_base_ne : D_base_O ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ (hw_spec _).1
    have hD_base_E_ne : algebraMap Q_E FQ_E (toE_O D_base_O) ≠ 0 := fun h0 ↦ hD_base_ne <|
      FormalQSeries.ext <| funext fun ν ↦ IsFractionRing.injective M.OGlob M.KGlob <|
        kGlobToEcyc_injective M <| (congrArg (fun f : Q_E ↦ f.coeff ν)
          (IsFractionRing.injective Q_E FQ_E (h0.trans (map_zero _).symm))).trans
          (map_zero ((kGlobToEcyc M).comp (algebraMap M.OGlob M.KGlob))).symm
    have heq : algebraMap Q_E FQ_E (toE_O D_base_O) * (algebraMap Q_E FQ_E denomProd_E) ^ Q_poly.totalDegree *
        MvPolynomial.eval₂ const_E ratio_E Q_poly = algebraMap Q_E FQ_E PolyNum_E := by
      rw [mul_assoc, clear_denom_eval₂_u1 const_E (fun k ↦ algebraMap Q_E FQ_E (numCleared_E k))
        (algebraMap Q_E FQ_E denomProd_E) denomInv_E hdenom_mul Q_poly, Finset.mul_sum]
      rw [show algebraMap Q_E FQ_E PolyNum_E = ∑ s ∈ Q_poly.support,
          algebraMap Q_E FQ_E (toE_O (N_cl_O s)) *
            (algebraMap Q_E FQ_E denomProd_E) ^ (Q_poly.totalDegree - s.sum fun _ k ↦ k) *
            ∏ k ∈ s.support, (algebraMap Q_E FQ_E (numCleared_E k)) ^ s k from by
        simp only [PolyNum_E, map_sum, map_mul, map_pow, map_prod]]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_rel : algebraMap Q_E FQ_E (toE_O D_base_O) * const_E (Q_poly.coeff s) =
          algebraMap Q_E FQ_E (toE_O (N_cl_O s)) := by
        dsimp only [const_E, RingHom.comp_apply]
        rw [hq_uab (Q_poly.coeff s), map_div₀, h_qExpGlob_toE, h_qExpGlob_toE]
        have hDs_ne : algebraMap Q_E FQ_E (toE_O (D_uab (Q_poly.coeff s))) ≠ 0 := fun h0 ↦
          (hw_spec (Q_poly.coeff s)).1 <| FormalQSeries.ext <| funext fun ν ↦
            IsFractionRing.injective M.OGlob M.KGlob <| kGlobToEcyc_injective M <|
              (congrArg (fun f : Q_E ↦ f.coeff ν) (IsFractionRing.injective Q_E FQ_E
                (h0.trans (map_zero _).symm))).trans
                (map_zero ((kGlobToEcyc M).comp (algebraMap M.OGlob M.KGlob))).symm
        have h_base_fac : D_base_O = D_uab (Q_poly.coeff s) * ∏ s' ∈ Q_poly.support.erase s, D_uab (Q_poly.coeff s') :=
          (Finset.mul_prod_erase Q_poly.support (fun x ↦ D_uab (Q_poly.coeff x)) hs).symm
        rw [h_base_fac, map_mul, map_mul, show N_cl_O s = N_uab (Q_poly.coeff s) *
          ∏ s' ∈ Q_poly.support.erase s, D_uab (Q_poly.coeff s') from rfl, map_mul, map_mul]
        field_simp [hDs_ne]
      rw [← hs_rel]; ring
    have hiff : MvPolynomial.eval₂ const_E ratio_E Q_poly = 0 ↔ PolyNum_E = 0 := by
      constructor
      · intro h0; rw [h0, mul_zero] at heq; exact IsFractionRing.injective Q_E FQ_E (heq.symm.trans (map_zero _).symm)
      · intro h0; rw [h0, map_zero] at heq
        exact (mul_eq_zero.mp heq).resolve_left (mul_ne_zero hD_base_E_ne (pow_ne_zero _ hdenomFQ_ne))
    have hconv : IsConvergentQSeries (TateCuspData.mapFormalQSeries (eCycToComplex M) PolyNum_E) G_ℂ := by
      rw [show TateCuspData.mapFormalQSeries (eCycToComplex M) PolyNum_E =
          ∑ s ∈ Q_poly.support, (TateCuspData.mapFormalQSeries M.ιO (N_cl_O s)) *
            (TateCuspData.mapFormalQSeries (eCycToComplex M) denomProd_E) ^ (Q_poly.totalDegree - s.sum fun _ k ↦ k) *
            ∏ k ∈ s.support, (TateCuspData.mapFormalQSeries (eCycToComplex M) (numCleared_E k)) ^ s k from by
        simp only [PolyNum_E, map_sum, map_mul, map_pow, map_prod, h_eCyc_toE_O]]
      refine isConvergentQSeries_sum Q_poly.support fun s _ ↦ hasSum_formalQSeries_mul
        (hasSum_formalQSeries_mul (by
          simp only [N_cl_O, map_mul, map_prod]
          exact hasSum_formalQSeries_mul (hw_spec _).2.2.1 (isConvergentQSeries_prod _ fun s' _ ↦ (hw_spec _).2.2.2.1))
          (hdenomProd_conv.pow _))
        (isConvergentQSeries_prod s.support fun k _ ↦ (hnumCleared_conv k).pow _)
    have han : AnalyticOnNhd ℂ (fun z ↦ G_ℂ (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) :=
      fun z₀ hz₀ ↦ (Finset.analyticAt_sum Q_poly.support fun s _ ↦
        (((hw_spec (Q_poly.coeff s)).2.2.2.2.1 z₀ hz₀).mul
            (Finset.analyticAt_prod (Q_poly.support.erase s) fun s' _ ↦
              (hw_spec (Q_poly.coeff s')).2.2.2.2.2.1 z₀ hz₀) |>.mul
          ((Finset.analyticAt_prod Finset.univ fun t _ ↦ hA_an t (ch.s₀ t) z₀ hz₀).pow
            (Q_poly.totalDegree - s.sum fun _ k ↦ k))).mul
          (Finset.analyticAt_prod s.support fun k _ ↦
            ((hA_an k.1 k.2 z₀ hz₀).mul
              (Finset.analyticAt_prod (Finset.univ.erase k.1) fun t _ ↦ hA_an t (ch.s₀ t) z₀ hz₀)).pow (s k))).congr
        (Filter.Eventually.of_forall fun z ↦ by
          simp only [G_ℂ, numCleared_ℂ, denomProd_ℂ, Finset.sum_apply, Finset.prod_apply,
            Pi.mul_apply, Pi.pow_apply]; rfl)
    refine ⟨hiff, hconv, han, fun τ hlands ↦ ?_⟩
    obtain ⟨hτ_uab, hτ_s, hτ_ev⟩ := ch.hπ_U1_eval τ hlands
    have hfD_ne : ∏ s ∈ Q_poly.support, fD_uab (Q_poly.coeff s) τ ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ ↦ (hev_uab _ τ hτ_uab).1
    have hdp_ne := hdenom_ℂ_ne τ hτ_s
    refine ⟨mul_ne_zero hfD_ne (pow_ne_zero _ hdp_ne), ?_⟩
    rw [hτ_ev Q_poly, MvPolynomial.eval₂_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hcoeff_s : fN_uab (Q_poly.coeff s) τ * ∏ s' ∈ Q_poly.support.erase s, fD_uab (Q_poly.coeff s') τ =
        (∏ s' ∈ Q_poly.support, fD_uab (Q_poly.coeff s') τ) * evalAtComplexPoint ((M.X c).ηU τ) hτ_uab (Q_poly.coeff s) := by
      have hfac := Finset.mul_prod_erase Q_poly.support (fun x ↦ fD_uab (Q_poly.coeff x) τ) hs
      calc fN_uab (Q_poly.coeff s) τ * ∏ s' ∈ Q_poly.support.erase s, fD_uab (Q_poly.coeff s') τ
        _ = (fD_uab (Q_poly.coeff s) τ * evalAtComplexPoint ((M.X c).ηU τ) hτ_uab (Q_poly.coeff s)) *
              ∏ s' ∈ Q_poly.support.erase s, fD_uab (Q_poly.coeff s') τ := by rw [(hev_uab _ τ hτ_uab).2]
        _ = (∏ s' ∈ Q_poly.support, fD_uab (Q_poly.coeff s') τ) *
              evalAtComplexPoint ((M.X c).ηU τ) hτ_uab (Q_poly.coeff s) := by rw [← hfac]; ring
    have hpow_d : denomProd_ℂ τ ^ Q_poly.totalDegree =
        denomProd_ℂ τ ^ (Q_poly.totalDegree - s.sum fun _ k ↦ k) * ∏ k ∈ s.support, denomProd_ℂ τ ^ s k := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add]; congr 1
      exact (Nat.sub_add_cancel (MvPolynomial.le_totalDegree hs)).symm
    have hprod_k : (∏ k ∈ s.support, denomProd_ℂ τ ^ s k) *
        ∏ k ∈ s.support, (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ k.2 (rmPeriodMap τ ![0, muTorsRep k.1]) *
          (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (ch.s₀ k.1)
            (rmPeriodMap τ ![0, muTorsRep k.1]))⁻¹) ^ s k =
        ∏ k ∈ s.support, numCleared_ℂ k τ ^ s k := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← mul_pow]; congr 1
      have hfac : denomProd_ℂ τ = A_ℂ k.1 (ch.s₀ k.1) τ * ∏ t ∈ Finset.univ.erase k.1, A_ℂ t (ch.s₀ t) τ :=
        (Finset.mul_prod_erase Finset.univ (fun t ↦ A_ℂ t (ch.s₀ t) τ) (Finset.mem_univ k.1)).symm
      dsimp only [numCleared_ℂ]; rw [hfac]
      have hsc : muTorsScaleFactor (M.e c) (M.r c) (muTorsRep k.1) τ ≠ 0 := muTorsScaleFactor_ne_zero _ _ _ _
      have hth : rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (ch.s₀ k.1)
          (rmPeriodMap τ ![0, muTorsRep k.1]) ≠ 0 := hτ_s k.1
      dsimp only [A_ℂ]; field_simp [hsc, hth]
    calc (fN_uab (Q_poly.coeff s) τ * ∏ s' ∈ Q_poly.support.erase s, fD_uab (Q_poly.coeff s') τ) *
          denomProd_ℂ τ ^ (Q_poly.totalDegree - s.sum fun _ k ↦ k) * ∏ k ∈ s.support, numCleared_ℂ k τ ^ s k
      _ = ((∏ s' ∈ Q_poly.support, fD_uab (Q_poly.coeff s') τ) *
            evalAtComplexPoint ((M.X c).ηU τ) hτ_uab (Q_poly.coeff s)) *
          denomProd_ℂ τ ^ (Q_poly.totalDegree - s.sum fun _ k ↦ k) *
          ((∏ k ∈ s.support, denomProd_ℂ τ ^ s k) *
            ∏ k ∈ s.support, (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ k.2 (rmPeriodMap τ ![0, muTorsRep k.1]) *
              (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (ch.s₀ k.1)
                (rmPeriodMap τ ![0, muTorsRep k.1]))⁻¹) ^ s k) := by rw [hcoeff_s, hprod_k]
      _ = (∏ s' ∈ Q_poly.support, fD_uab (Q_poly.coeff s') τ) * denomProd_ℂ τ ^ Q_poly.totalDegree *
          (evalAtComplexPoint ((M.X c).ηU τ) hτ_uab (Q_poly.coeff s) *
            ∏ k ∈ s.support, (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ k.2 (rmPeriodMap τ ![0, muTorsRep k.1]) *
              (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (ch.s₀ k.1)
                (rmPeriodMap τ ![0, muTorsRep k.1]))⁻¹) ^ s k) := by rw [hpow_d]; ring
  have hker : RingHom.ker ch.π_U1 ≤ RingHom.ker (MvPolynomial.eval₂Hom const_E ratio_E) := fun Q_poly hQ ↦ by
    obtain ⟨hiff, hconv, han, heval⟩ := hker_and_inj Q_poly
    rw [RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, hiff]
    let τI_c : InfinitePlace F → ℂ := fun w ↦ (ch.uab.τ₀ w : ℂ)
    have hτI_mem : τI_c ∈ halfSpaceSet F := fun w ↦ (ch.uab.τ₀ w).im_pos
    have hG_ev : ∀ᶠ z in 𝓝 τI_c,
        (∑ s ∈ Q_poly.support,
          (fN_uab (Q_poly.coeff s) (fun w ↦ UpperHalfPlane.ofComplex (z w)) *
            ∏ s' ∈ Q_poly.support.erase s, fD_uab (Q_poly.coeff s') (fun w ↦ UpperHalfPlane.ofComplex (z w))) *
            denomProd_ℂ (fun w ↦ UpperHalfPlane.ofComplex (z w)) ^ (Q_poly.totalDegree - s.sum fun _ k ↦ k) *
            ∏ k ∈ s.support, numCleared_ℂ k (fun w ↦ UpperHalfPlane.ofComplex (z w)) ^ s k) = 0 := by
      filter_upwards [ch.hW_U1_nhd] with z hlands
      have hz0 : ofSection (0 : Γ(U_1 M 𝔫 c, ch.W_U1)) (.of ℂ)
          ((muTorsClosure M 𝔫 c).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left = 0 :=
        map_zero (evalAtComplexPoint _ hlands)
      have h_ev := (heval (fun w ↦ UpperHalfPlane.ofComplex (z w)) hlands).2
      dsimp only at h_ev
      rw [h_ev, RingHom.mem_ker.mp hQ, hz0, mul_zero]
    have hG_zero := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isConnected_halfSpaceSet.isPreconnected hτI_mem hG_ev
    have hfn0 : (fun τ ↦ ∑ s ∈ Q_poly.support,
        (fN_uab (Q_poly.coeff s) τ * ∏ s' ∈ Q_poly.support.erase s, fD_uab (Q_poly.coeff s') τ) *
          denomProd_ℂ τ ^ (Q_poly.totalDegree - s.sum fun _ k ↦ k) * ∏ k ∈ s.support, numCleared_ℂ k τ ^ s k) = 0 :=
      funext fun τ ↦ by
        have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
          funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
        simpa only [hτ_eq, Pi.zero_apply] using hG_zero (fun w ↦ (τ w).im_pos)
    rw [hfn0] at hconv
    exact FormalQSeries.ext (funext fun ν ↦ (eCycToComplex M).injective
      ((congrArg (fun f : FormalQSeries F M_lev ℂ ↦ f.coeff ν)
        (formalQSeries_eq_zero_of_isConvergentQSeries_zero hconv)).trans (map_zero _).symm))
  let chartHom : Γ(U_1 M 𝔫 c, ch.W_U1) →+* FQ_E :=
    RingHom.liftOfRightInverse ch.π_U1 (Function.surjInv ch.hπ_U1_surj)
      (Function.rightInverse_surjInv ch.hπ_U1_surj) ⟨MvPolynomial.eval₂Hom const_E ratio_E, hker⟩
  have hchart_apply (Q_poly) : chartHom (ch.π_U1 Q_poly) = MvPolynomial.eval₂ const_E ratio_E Q_poly :=
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ Q_poly
  have hchart_inj : Function.Injective chartHom := by
    rw [injective_iff_map_eq_zero]; intro b hb
    obtain ⟨Q_poly, rfl⟩ := ch.hπ_U1_surj b
    obtain ⟨hiff, hconv, _, heval⟩ := hker_and_inj Q_poly
    rw [hchart_apply, hiff] at hb
    have hF0 (τ : HilbertHalfSpace F) :
        (∑ s ∈ Q_poly.support, (fN_uab (Q_poly.coeff s) τ * ∏ s' ∈ Q_poly.support.erase s, fD_uab (Q_poly.coeff s') τ) *
          denomProd_ℂ τ ^ (Q_poly.totalDegree - s.sum fun _ k ↦ k) * ∏ k ∈ s.support, numCleared_ℂ k τ ^ s k) = 0 := by
      have hs1 := (hconv τ).2
      rw [hb, map_zero] at hs1
      have hs0 : HasSum (fun ν : PosSupport M_lev ↦ (0 : FormalQSeries F M_lev ℂ).coeff ν * eF ν.1 τ) 0 := by
        have h0 : (fun ν : PosSupport M_lev ↦ (0 : FormalQSeries F M_lev ℂ).coeff ν * eF ν.1 τ) = 0 := funext fun _ ↦ zero_mul _
        rw [h0]; exact hasSum_zero
      exact hs1.unique hs0
    have hagree (τ : HilbertHalfSpace F) (hlands : LandsIn ((muTorsClosure M 𝔫 c).point τ).left ch.W_U1) :
        ofSection (ch.π_U1 Q_poly) (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left =
          ofSection (0 : Γ(U_1 M 𝔫 c, ch.W_U1)) (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left := by
      have hz0 : ofSection (0 : Γ(U_1 M 𝔫 c, ch.W_U1)) (.of ℂ) _ = 0 :=
        map_zero (evalAtComplexPoint _ hlands)
      rw [hz0]
      exact (mul_eq_zero.mp ((heval τ hlands).2.symm.trans (hF0 τ))).resolve_left (heval τ hlands).1
    have h_ext := (muTorsClosure M 𝔫 c).isSeparatingFamily.pointFn_ext
      (isRegularOn_ofSection (ch.π_U1 Q_poly)) (isRegularOn_ofSection (0 : Γ(U_1 M 𝔫 c, ch.W_U1)))
      hagree Γ(U_1 M 𝔫 c, ch.W_U1) ch.hW_U1_aff.fromSpec (landsIn_fromSpec ch.hW_U1_aff (𝟙 _))
    rwa [← Category.id_comp ch.hW_U1_aff.fromSpec, ← Spec.map_id,
      ofSection_map_fromSpec, ofSection_map_fromSpec] at h_ext
  have : IsFractionRing Γ(U_1 M 𝔫 c, ch.W_U1) (U_1 M 𝔫 c).functionField :=
    functionField_isFractionRing_of_isAffineOpen (U_1 M 𝔫 c) ch.W_U1 ch.hW_U1_aff
  let qExp_U1 : (U_1 M 𝔫 c).functionField →+* FQ_E := IsFractionRing.lift hchart_inj
  have hqExp_comp : qExp_U1.comp (dominantFunctionFieldMap (u1ToUab M 𝔫 c)).hom =
      (qExpGlobToEcyc M c).comp (qExp_Uab_glob M c) := by
    have : IsFractionRing R₀ (M.X c).U_ab.toScheme.functionField :=
      functionField_isFractionRing_of_isAffineOpen (M.X c).U_ab.toScheme ch.uab.W_Uab ch.uab.hW_Uab_aff
    refine IsFractionRing.ringHom_ext (A := R₀) fun b ↦ ?_
    change qExp_U1 (dominantFunctionFieldMap (u1ToUab M 𝔫 c)
        ((M.X c).U_ab.toScheme.germToFunctionField ch.uab.W_Uab b)) = const_E b
    have hg := ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap (u1ToUab M 𝔫 c) ch.uab.W_Uab) b
    have hres : (U_1 M 𝔫 c).germToFunctionField (u1ToUab M 𝔫 c ⁻¹ᵁ ch.uab.W_Uab) ((u1ToUab M 𝔫 c).app ch.uab.W_Uab b) =
        (U_1 M 𝔫 c).germToFunctionField ch.W_U1 ((u1ToUab M 𝔫 c).appLE ch.uab.W_Uab ch.W_U1 ch.hW_U1_le_u1ToUab b) :=
      (ConcreteCategory.congr_hom ((U_1 M 𝔫 c).presheaf.germ_res (homOfLE ch.hW_U1_le_u1ToUab)
        (genericPoint (U_1 M 𝔫 c)) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem ch.W_U1))
        ((u1ToUab M 𝔫 c).app ch.uab.W_Uab b)).symm
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hg
    rw [hg, hres, ← ch.hπ_U1_C b]
    change qExp_U1 (algebraMap Γ(U_1 M 𝔫 c, ch.W_U1) (U_1 M 𝔫 c).functionField (ch.π_U1 (MvPolynomial.C b))) = _
    rw [IsFractionRing.lift_algebraMap, hchart_apply, MvPolynomial.eval₂_C]
  have hqExp_g (t) (j) : qExp_U1 ((U_1 M 𝔫 c).germToFunctionField ch.W_U1 (ch.π_U1 (MvPolynomial.X (t, j)))) =
      algebraMap Q_E FQ_E (num_t t j) / algebraMap Q_E FQ_E (denom_t t) := by
    change qExp_U1 (algebraMap Γ(U_1 M 𝔫 c, ch.W_U1) (U_1 M 𝔫 c).functionField (ch.π_U1 (MvPolynomial.X (t, j)))) = _
    rw [IsFractionRing.lift_algebraMap, hchart_apply, MvPolynomial.eval₂_X]
    dsimp only [ratio_E, numCleared_E, denomInv_E]
    have hfac : denomProd_E = denom_t t * ∏ t' ∈ Finset.univ.erase t, denom_t t' := by
      dsimp only [denomProd_E]; exact (Finset.mul_prod_erase Finset.univ denom_t (Finset.mem_univ t)).symm
    have hden_ne : algebraMap Q_E FQ_E (denom_t t) ≠ 0 := fun h0 ↦ hdenomFQ_ne (by rw [hfac, map_mul, h0, zero_mul])
    have hprod_ne : algebraMap Q_E FQ_E (∏ t' ∈ Finset.univ.erase t, denom_t t') ≠ 0 :=
      fun h0 ↦ hdenomFQ_ne (by rw [hfac, map_mul, h0, mul_zero])
    rw [hfac]; simp only [map_mul]; field_simp [hden_ne, hprod_ne]
  exact ⟨⟨ch, qExp_U1, hqExp_comp, hqExp_g, fun t h0 ↦ hdenomFQ_ne (by
    have hfac : denomProd_E = denom_t t * ∏ t' ∈ Finset.univ.erase t, denom_t t' := by
      dsimp only [denomProd_E]; exact (Finset.mul_prod_erase Finset.univ denom_t (Finset.mem_univ t)).symm
    rw [hfac, show denom_t t = 0 from h0, zero_mul, map_zero])⟩⟩

def muTorsQExpData (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) (c : NarrowClassGroup F) :
    MuTorsQExpData M c := Classical.choice (exists_muTorsQExpData M c)

/-- Algebraic `E_cyc M`-valued `q`-expansion on `(U_1 M 𝔫 c).functionField`. -/
def qExp_U1 (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
    letI : IsDomain (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) (E_cyc M)) := isDomain_formalQSeries
    (U_1 M 𝔫 c).functionField →+* FractionRing (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) (E_cyc M)) :=
  (muTorsQExpData M c).qExp_U1

lemma qExp_U1_comp_u1ToUab (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
    letI : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
    letI : IsDominant (u1ToUab M 𝔫 c) := isDominant_u1ToUab M 𝔫 c
    letI : IsDomain (FormalQSeries F (rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)) (E_cyc M)) := isDomain_formalQSeries
    (qExp_U1 M c).comp (dominantFunctionFieldMap (u1ToUab M 𝔫 c)).hom = (qExpGlobToEcyc M c).comp (qExp_Uab_glob M c) :=
  (muTorsQExpData M c).qExp_U1_comp_u1ToUab
end MuTorsQExp
end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
