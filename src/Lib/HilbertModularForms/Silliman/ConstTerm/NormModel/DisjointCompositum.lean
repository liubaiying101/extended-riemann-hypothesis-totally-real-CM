module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionQExpEquiv
import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionQSeriesConv
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Complex Evaluation of Constant `qExp_U1` Elements (`DisjointCompositum`)
Convergence of `qExp_U1` on affine chart sections and complex evaluation for constant elements.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField NumberField.InfinitePlace Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  New New.PointFn New.Variety
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section QExpDisjointness

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

private lemma clear_denom_eval₂_disjoint {σ R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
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

/-- Constant embedding `E_cyc M →+* Frac(FormalQSeries F M_lev (E_cyc M))`. -/
def constEcycHom (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    E_cyc M →+* FractionRing (FormalQSeries F M_lev (E_cyc M)) :=
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  (algebraMap (FormalQSeries F M_lev (E_cyc M)) _).comp FormalQSeries.constHom

/-- Constant embedding `M.KGlob →+* Frac(FormalQSeries F M_lev (E_cyc M))`. -/
def constKGlobEcycHom (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    M.KGlob →+* FractionRing (FormalQSeries F M_lev (E_cyc M)) :=
  (constEcycHom M c).comp (kGlobToEcyc M)

lemma qExp_U1_section_converges
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (s_sec : Γ(U_1 M 𝔫 c, (muTorsQExpData M c).ch.W_U1)) :
    let d := muTorsQExpData M c
    let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
    letI : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
    letI : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
    letI : Nonempty d.ch.W_U1 := ⟨⟨((muTorsClosure M 𝔫 c).point d.ch.uab.τ₀).left
      (IsLocalRing.closedPoint ℂ), d.ch.hW_U1_pt trivial⟩⟩
    ∃ (N D : FormalQSeries F M_lev (E_cyc M)) (fN fD : HilbertHalfSpace F → ℂ),
      D ≠ 0 ∧
      d.qExp_U1 ((U_1 M 𝔫 c).germToFunctionField d.ch.W_U1 s_sec) =
        algebraMap _ _ N / algebraMap _ _ D ∧
      IsConvergentQSeries (TateCuspData.mapFormalQSeries (eCycToComplex M) N) fN ∧
      IsConvergentQSeries (TateCuspData.mapFormalQSeries (eCycToComplex M) D) fD ∧
      ∀ τ : HilbertHalfSpace F, LandsIn ((muTorsClosure M 𝔫 c).point τ).left d.ch.W_U1 →
        fD τ ≠ 0 ∧ fN τ = fD τ * ofSection s_sec (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left := by
  classical
  let d := muTorsQExpData M c
  let ch := d.ch
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  let : IsDominant (u1ToUab M 𝔫 c) := isDominant_u1ToUab M 𝔫 c
  let : Nonempty ch.W_U1 := ⟨⟨((muTorsClosure M 𝔫 c).point ch.uab.τ₀).left
    (IsLocalRing.closedPoint ℂ), ch.hW_U1_pt trivial⟩⟩
  let : Nonempty ch.uab.W_Uab := ⟨⟨(M.X c).ηU ch.uab.τ₀ (IsLocalRing.closedPoint ℂ),
    ch.uab.hW_Uab_pt trivial⟩⟩
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev M.OGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M_lev M.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let Q_E := FormalQSeries F M_lev (E_cyc M)
  let FQ_E := FractionRing Q_E
  let R₀ := Γ((M.X c).U_ab.toScheme, ch.uab.W_Uab)
  obtain ⟨Q_poly, rfl⟩ := ch.hπ_U1_surj s_sec
  let : Fintype (MuTorsIdx P 𝔫 c) := Fintype.ofFinite _
  let num_t (t : MuTorsIdx P 𝔫 c) (j : RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)) : Q_E :=
    muTorsThetaQSeries P c 𝔫 (M.he c) (M.hr c) (M.i c) (M_big M) t j (zetaBigEcyc M)
  let denom_t (t : MuTorsIdx P 𝔫 c) : Q_E := num_t t (ch.s₀ t)
  let numCleared_E (k : MuTorsIdx P 𝔫 c × _) : Q_E := num_t k.1 k.2 * ∏ t ∈ Finset.univ.erase k.1, denom_t t
  let denomProd_E : Q_E := ∏ t : MuTorsIdx P 𝔫 c, denom_t t
  let A_ℂ (t : MuTorsIdx P 𝔫 c) (j : RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1))
      (τ : HilbertHalfSpace F) : ℂ := muTorsScaleFactor (M.e c) (M.r c) (muTorsRep t) τ *
    rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ j (rmPeriodMap τ ![0, muTorsRep t])
  let numCleared_ℂ (k : MuTorsIdx P 𝔫 c × _) (τ : HilbertHalfSpace F) : ℂ :=
    A_ℂ k.1 k.2 τ * ∏ t ∈ Finset.univ.erase k.1, A_ℂ t (ch.s₀ t) τ
  let denomProd_ℂ (τ : HilbertHalfSpace F) : ℂ := ∏ t : MuTorsIdx P 𝔫 c, A_ℂ t (ch.s₀ t) τ
  have hζ_map : Units.map (eCycToComplex M).toMonoidHom (zetaBigEcyc M) = zetaBigComplex (M_big M) :=
    Units.ext (eCycToComplex_zetaBigEcyc M)
  have hA_conv (t : MuTorsIdx P 𝔫 c) (j : RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)) :
      IsConvergentQSeries (TateCuspData.mapFormalQSeries (eCycToComplex M) (num_t t j)) (A_ℂ t j) := by
    dsimp only [num_t]; rw [muTorsThetaQSeries_map, hζ_map]
    exact isConvergentQSeries_muTorsThetaQSeries P c 𝔫 (M.he c) (M.hr c) (M.i c) (M_big M)
      (odd_card_rmLevelIndex_base M c)
      ((card_rmLevelIndex_dvd_D_glob M c).trans (M_big_eq_D_glob_mul_pPartNorm M ▸ dvd_mul_right _ _))
      (dvd_mul_left _ _)
      ((r_dvd_D_glob M c).trans (M_big_eq_D_glob_mul_pPartNorm M ▸ dvd_mul_right _ _))
      (M_big_ne_zero M) t j
  have hnumCleared_conv (k) : IsConvergentQSeries
      (TateCuspData.mapFormalQSeries (eCycToComplex M) (numCleared_E k)) (numCleared_ℂ k) := by
    simp only [numCleared_E, map_mul, map_prod]
    exact hasSum_formalQSeries_mul (hA_conv k.1 k.2) (isConvergentQSeries_prod _ fun t _ ↦ hA_conv t (ch.s₀ t))
  have hdenomProd_conv : IsConvergentQSeries (TateCuspData.mapFormalQSeries (eCycToComplex M) denomProd_E)
      denomProd_ℂ := by
    simp only [denomProd_E, map_prod]; exact isConvergentQSeries_prod _ fun t _ ↦ hA_conv t (ch.s₀ t)
  have hdenomProd_E_ne : denomProd_E ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ ↦ d.denom_t_ne_zero t
  have hdenomFQ_ne : algebraMap Q_E FQ_E denomProd_E ≠ 0 :=
    fun h ↦ hdenomProd_E_ne (IsFractionRing.injective Q_E FQ_E (h.trans (map_zero _).symm))
  let denomInv_E : FQ_E := (algebraMap Q_E FQ_E denomProd_E)⁻¹
  have hdenom_mul : algebraMap Q_E FQ_E denomProd_E * denomInv_E = 1 := mul_inv_cancel₀ hdenomFQ_ne
  let const_E : R₀ →+* FQ_E :=
    (qExpGlobToEcyc M c).comp ((qExp_Uab_glob M c).comp ((M.X c).U_ab.toScheme.germToFunctionField ch.uab.W_Uab).hom)
  let ratio_E (k : MuTorsIdx P 𝔫 c × _) : FQ_E := algebraMap Q_E FQ_E (numCleared_E k) * denomInv_E
  have h_poly_eval : d.qExp_U1 ((U_1 M 𝔫 c).germToFunctionField ch.W_U1 (ch.π_U1 Q_poly)) =
      MvPolynomial.eval₂ const_E ratio_E Q_poly := by
    induction Q_poly using MvPolynomial.induction_on with
    | C b =>
      have hres : (U_1 M 𝔫 c).germToFunctionField ch.W_U1 (ch.π_U1 (MvPolynomial.C b)) =
          dominantFunctionFieldMap (u1ToUab M 𝔫 c) ((M.X c).U_ab.toScheme.germToFunctionField ch.uab.W_Uab b) := by
        rw [ch.hπ_U1_C b]
        have hg := ConcreteCategory.congr_hom
          (germToFunctionField_comp_dominantFunctionFieldMap (u1ToUab M 𝔫 c) ch.uab.W_Uab) b
        have hres' : (U_1 M 𝔫 c).germToFunctionField (u1ToUab M 𝔫 c ⁻¹ᵁ ch.uab.W_Uab)
              ((u1ToUab M 𝔫 c).app ch.uab.W_Uab b) =
            (U_1 M 𝔫 c).germToFunctionField ch.W_U1
              ((u1ToUab M 𝔫 c).appLE ch.uab.W_Uab ch.W_U1 ch.hW_U1_le_u1ToUab b) :=
          (ConcreteCategory.congr_hom ((U_1 M 𝔫 c).presheaf.germ_res (homOfLE ch.hW_U1_le_u1ToUab)
            (genericPoint (U_1 M 𝔫 c)) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem ch.W_U1))
            ((u1ToUab M 𝔫 c).app ch.uab.W_Uab b)).symm
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hg
        exact hres'.symm.trans hg.symm
      rw [hres, MvPolynomial.eval₂_C]
      exact RingHom.congr_fun d.qExp_U1_comp_u1ToUab _
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, MvPolynomial.eval₂_add]
      rw [hp₁, hp₂]
    | mul_X p₁ k ih =>
      simp only [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] at ih ⊢
      rw [ih]; congr 1
      have hg := d.qExp_U1_g_tors k.1 k.2
      change d.qExp_U1 ((U_1 M 𝔫 c).germToFunctionField ch.W_U1 (ch.π_U1 (MvPolynomial.X k))) =
          algebraMap Q_E FQ_E (num_t k.1 k.2) / algebraMap Q_E FQ_E (denom_t k.1) at hg
      rw [hg]
      dsimp only [ratio_E, numCleared_E, denomInv_E]
      have hfac : denomProd_E = denom_t k.1 * ∏ t' ∈ Finset.univ.erase k.1, denom_t t' := by
        dsimp only [denomProd_E]; exact (Finset.mul_prod_erase Finset.univ denom_t (Finset.mem_univ k.1)).symm
      have hden_ne : algebraMap Q_E FQ_E (denom_t k.1) ≠ 0 :=
        fun h0 ↦ d.denom_t_ne_zero k.1 (IsFractionRing.injective Q_E FQ_E (h0.trans (map_zero _).symm))
      have hprod_ne : algebraMap Q_E FQ_E (∏ t' ∈ Finset.univ.erase k.1, denom_t t') ≠ 0 :=
        fun h0 ↦ hdenomFQ_ne (by rw [hfac, map_mul, h0, mul_zero])
      rw [hfac]; simp only [map_mul]; field_simp [hden_ne, hprod_ne]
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
  let D_base_O : FormalQSeries F M_lev M.OGlob := ∏ s ∈ Q_poly.support, D_uab (Q_poly.coeff s)
  let N_cl_O (s : _ →₀ ℕ) : FormalQSeries F M_lev M.OGlob :=
    N_uab (Q_poly.coeff s) * ∏ s' ∈ Q_poly.support.erase s, D_uab (Q_poly.coeff s')
  let PolyNum_E : Q_E := ∑ s ∈ Q_poly.support, toE_O (N_cl_O s) *
    denomProd_E ^ (Q_poly.totalDegree - s.sum fun _ k ↦ k) * ∏ k ∈ s.support, numCleared_E k ^ s k
  let PolyDen_E : Q_E := toE_O D_base_O * denomProd_E ^ Q_poly.totalDegree
  let G_ℂ (τ : HilbertHalfSpace F) : ℂ := ∑ s ∈ Q_poly.support,
    (fN_uab (Q_poly.coeff s) τ * ∏ s' ∈ Q_poly.support.erase s, fD_uab (Q_poly.coeff s') τ) *
      denomProd_ℂ τ ^ (Q_poly.totalDegree - s.sum fun _ k ↦ k) * ∏ k ∈ s.support, numCleared_ℂ k τ ^ s k
  let D_ℂ (τ : HilbertHalfSpace F) : ℂ :=
    (∏ s ∈ Q_poly.support, fD_uab (Q_poly.coeff s) τ) * denomProd_ℂ τ ^ Q_poly.totalDegree
  have hD_base_ne : D_base_O ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ (hw_spec _).1
  have htoE_D_ne : toE_O D_base_O ≠ 0 := fun h0 ↦ hD_base_ne <|
    FormalQSeries.ext <| funext fun ν ↦ IsFractionRing.injective M.OGlob M.KGlob <|
      kGlobToEcyc_injective M <| (congrArg (fun f : Q_E ↦ f.coeff ν) h0).trans
        (map_zero ((kGlobToEcyc M).comp (algebraMap M.OGlob M.KGlob))).symm
  have hPolyDen_ne : PolyDen_E ≠ 0 := mul_ne_zero htoE_D_ne (pow_ne_zero _ hdenomProd_E_ne)
  have hPolyDen_FQ_ne : algebraMap Q_E FQ_E PolyDen_E ≠ 0 :=
    fun h ↦ hPolyDen_ne (IsFractionRing.injective Q_E FQ_E (h.trans (map_zero _).symm))
  have heq : algebraMap Q_E FQ_E PolyDen_E * MvPolynomial.eval₂ const_E ratio_E Q_poly =
      algebraMap Q_E FQ_E PolyNum_E := by
    rw [show PolyDen_E = toE_O D_base_O * denomProd_E ^ Q_poly.totalDegree from rfl,
      map_mul, map_pow, mul_assoc,
      clear_denom_eval₂_disjoint const_E (fun k ↦ algebraMap Q_E FQ_E (numCleared_E k))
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
      have h_base_fac : D_base_O = D_uab (Q_poly.coeff s) *
          ∏ s' ∈ Q_poly.support.erase s, D_uab (Q_poly.coeff s') :=
        (Finset.mul_prod_erase Q_poly.support (fun x ↦ D_uab (Q_poly.coeff x)) hs).symm
      rw [h_base_fac, map_mul, map_mul, show N_cl_O s = N_uab (Q_poly.coeff s) *
        ∏ s' ∈ Q_poly.support.erase s, D_uab (Q_poly.coeff s') from rfl, map_mul, map_mul]
      field_simp [hDs_ne]
    rw [← hs_rel]; ring
  have hconv_num : IsConvergentQSeries (TateCuspData.mapFormalQSeries (eCycToComplex M) PolyNum_E) G_ℂ := by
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
  have hconv_den : IsConvergentQSeries (TateCuspData.mapFormalQSeries (eCycToComplex M) PolyDen_E) D_ℂ := by
    rw [show TateCuspData.mapFormalQSeries (eCycToComplex M) PolyDen_E =
        (∏ s ∈ Q_poly.support, TateCuspData.mapFormalQSeries M.ιO (D_uab (Q_poly.coeff s))) *
          (TateCuspData.mapFormalQSeries (eCycToComplex M) denomProd_E) ^ Q_poly.totalDegree from by
      simp only [PolyDen_E, D_base_O, map_mul, map_pow, map_prod, h_eCyc_toE_O]]
    exact hasSum_formalQSeries_mul (isConvergentQSeries_prod _ fun s _ ↦ (hw_spec _).2.2.2.1)
      (hdenomProd_conv.pow _)
  refine ⟨PolyNum_E, PolyDen_E, G_ℂ, D_ℂ, hPolyDen_ne,
    h_poly_eval.trans (eq_div_of_mul_eq hPolyDen_FQ_ne ((mul_comm _ _).trans heq)),
    hconv_num, hconv_den, fun τ hlands ↦ ?_⟩
  obtain ⟨hτ_uab, hτ_s, hτ_ev⟩ := ch.hπ_U1_eval τ hlands
  have hfD_ne : ∏ s ∈ Q_poly.support, fD_uab (Q_poly.coeff s) τ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s _ ↦ (hev_uab _ τ hτ_uab).1
  have hdp_ne : denomProd_ℂ τ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ ↦ mul_ne_zero (muTorsScaleFactor_ne_zero _ _ _ _) (hτ_s t)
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
    have hdp_fac : denomProd_ℂ τ = A_ℂ k.1 (ch.s₀ k.1) τ * ∏ t ∈ Finset.univ.erase k.1, A_ℂ t (ch.s₀ t) τ := by
      dsimp only [denomProd_ℂ]; exact (Finset.mul_prod_erase Finset.univ (fun t ↦ A_ℂ t (ch.s₀ t) τ) (Finset.mem_univ k.1)).symm
    have hA_ne : A_ℂ k.1 (ch.s₀ k.1) τ ≠ 0 := mul_ne_zero (muTorsScaleFactor_ne_zero _ _ _ _) (hτ_s k.1)
    have hθ_ne : rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (ch.s₀ k.1) (rmPeriodMap τ ![0, muTorsRep k.1]) ≠ 0 := hτ_s k.1
    rw [hdp_fac]; dsimp only [numCleared_ℂ, A_ℂ]; field_simp [hθ_ne]
  calc (fN_uab (Q_poly.coeff s) τ * ∏ s' ∈ Q_poly.support.erase s, fD_uab (Q_poly.coeff s') τ) *
        denomProd_ℂ τ ^ (Q_poly.totalDegree - s.sum fun _ k ↦ k) * ∏ k ∈ s.support, numCleared_ℂ k τ ^ s k
    _ = ((∏ s' ∈ Q_poly.support, fD_uab (Q_poly.coeff s') τ) * evalAtComplexPoint ((M.X c).ηU τ) hτ_uab (Q_poly.coeff s)) *
          denomProd_ℂ τ ^ (Q_poly.totalDegree - s.sum fun _ k ↦ k) *
          ((∏ k ∈ s.support, denomProd_ℂ τ ^ s k) *
            ∏ k ∈ s.support, (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ k.2 (rmPeriodMap τ ![0, muTorsRep k.1]) *
              (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (ch.s₀ k.1)
                (rmPeriodMap τ ![0, muTorsRep k.1]))⁻¹) ^ s k) := by rw [hcoeff_s, hprod_k]
    _ = D_ℂ τ * (evalAtComplexPoint ((M.X c).ηU τ) hτ_uab (Q_poly.coeff s) *
          ∏ k ∈ s.support, (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ k.2 (rmPeriodMap τ ![0, muTorsRep k.1]) *
            (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ (ch.s₀ k.1)
              (rmPeriodMap τ ![0, muTorsRep k.1]))⁻¹) ^ s k) := by dsimp only [D_ℂ]; rw [hpow_d]; ring

lemma qExp_U1_eq_const_eval
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (s₁ s₂ : Γ(U_1 M 𝔫 c, (muTorsQExpData M c).ch.W_U1))
    (hs₂ : s₂ ≠ 0) (e : E_cyc M)
    (heq : let d := muTorsQExpData M c
      letI : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
      letI : Nonempty d.ch.W_U1 := ⟨⟨((muTorsClosure M 𝔫 c).point d.ch.uab.τ₀).left
        (IsLocalRing.closedPoint ℂ), d.ch.hW_U1_pt trivial⟩⟩
      d.qExp_U1 ((U_1 M 𝔫 c).germToFunctionField d.ch.W_U1 s₁ /
        (U_1 M 𝔫 c).germToFunctionField d.ch.W_U1 s₂) = constEcycHom M c e)
    (τ : HilbertHalfSpace F) (hτ : LandsIn ((muTorsClosure M 𝔫 c).point τ).left (muTorsQExpData M c).ch.W_U1) :
    ofSection s₁ (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left =
      eCycToComplex M e * ofSection s₂ (.of ℂ) ((muTorsClosure M 𝔫 c).point τ).left := by
  let d := muTorsQExpData M c
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : Nonempty d.ch.W_U1 := ⟨⟨((muTorsClosure M 𝔫 c).point d.ch.uab.τ₀).left
    (IsLocalRing.closedPoint ℂ), d.ch.hW_U1_pt trivial⟩⟩
  let M_lev := rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)
  let : IsDomain (FormalQSeries F M_lev (E_cyc M)) := isDomain_formalQSeries
  let Q_E := FormalQSeries F M_lev (E_cyc M)
  let FQ_E := FractionRing Q_E
  obtain ⟨N₁, D₁, fN₁, fD₁, hD₁_ne, hq₁, hcn₁, hcd₁, hev₁⟩ := qExp_U1_section_converges M c s₁
  obtain ⟨N₂, D₂, fN₂, fD₂, hD₂_ne, hq₂, hcn₂, hcd₂, hev₂⟩ := qExp_U1_section_converges M c s₂
  have hs₂_ne : (U_1 M 𝔫 c).germToFunctionField d.ch.W_U1 s₂ ≠ 0 := by
    have : IsFractionRing Γ(U_1 M 𝔫 c, d.ch.W_U1) (U_1 M 𝔫 c).functionField :=
      functionField_isFractionRing_of_isAffineOpen (U_1 M 𝔫 c) d.ch.W_U1 d.ch.hW_U1_aff
    exact fun h0 ↦ hs₂ (IsFractionRing.injective Γ(U_1 M 𝔫 c, d.ch.W_U1) _ (h0.trans (map_zero _).symm))
  have hD₁_E : algebraMap Q_E FQ_E D₁ ≠ 0 :=
    fun h ↦ hD₁_ne (IsFractionRing.injective Q_E FQ_E (h.trans (map_zero _).symm))
  have hD₂_E : algebraMap Q_E FQ_E D₂ ≠ 0 :=
    fun h ↦ hD₂_ne (IsFractionRing.injective Q_E FQ_E (h.trans (map_zero _).symm))
  have hN₂_E : algebraMap Q_E FQ_E N₂ ≠ 0 := fun h ↦ by
    have hq0 : d.qExp_U1 ((U_1 M 𝔫 c).germToFunctionField d.ch.W_U1 s₂) = 0 := by rw [hq₂, h, zero_div]
    exact hs₂_ne (d.qExp_U1.injective (hq0.trans (map_zero _).symm))
  have hrel : N₁ * D₂ = FormalQSeries.constHom e * (N₂ * D₁) := by
    apply IsFractionRing.injective Q_E FQ_E
    rw [map_mul, map_mul, map_mul]
    dsimp only at heq
    rw [map_div₀, hq₁, hq₂] at heq
    change (algebraMap Q_E FQ_E N₁ / algebraMap Q_E FQ_E D₁) /
        (algebraMap Q_E FQ_E N₂ / algebraMap Q_E FQ_E D₂) = constEcycHom M c e at heq
    field_simp [hD₁_E, hD₂_E, hN₂_E] at heq
    change algebraMap Q_E FQ_E N₁ * algebraMap Q_E FQ_E D₂ =
      constEcycHom M c e * (algebraMap Q_E FQ_E N₂ * algebraMap Q_E FQ_E D₁)
    rw [heq]; ring
  have hrel_ℂ := congrArg (TateCuspData.mapFormalQSeries (eCycToComplex M)) hrel
  rw [map_mul, map_mul, map_mul, show TateCuspData.mapFormalQSeries (eCycToComplex M) (FormalQSeries.constHom e) =
    FormalQSeries.constHom (eCycToComplex M e) from by
      classical
      ext ν
      change eCycToComplex M (if ν = PosSupport.zero M_lev then e else 0) =
        if ν = PosSupport.zero M_lev then eCycToComplex M e else 0
      split_ifs <;> simp] at hrel_ℂ
  have hsL : IsConvergentQSeries (TateCuspData.mapFormalQSeries (eCycToComplex M) N₁ *
      TateCuspData.mapFormalQSeries (eCycToComplex M) D₂) (fun τ ↦ fN₁ τ * fD₂ τ) :=
    hasSum_formalQSeries_mul hcn₁ hcd₂
  have hsR : IsConvergentQSeries (FormalQSeries.constHom (eCycToComplex M e) *
      (TateCuspData.mapFormalQSeries (eCycToComplex M) N₂ *
        TateCuspData.mapFormalQSeries (eCycToComplex M) D₁)) (fun τ ↦ eCycToComplex M e * (fN₂ τ * fD₁ τ)) :=
    hasSum_formalQSeries_mul (isConvergentQSeries_constHom _) (hasSum_formalQSeries_mul hcn₂ hcd₁)
  rw [hrel_ℂ] at hsL
  have hsum_eq : fN₁ τ * fD₂ τ = eCycToComplex M e * (fN₂ τ * fD₁ τ) :=
    (hsL τ).2.unique (hsR τ).2
  obtain ⟨hD₁τ_ne, hN₁τ⟩ := hev₁ τ hτ
  obtain ⟨hD₂τ_ne, hN₂τ⟩ := hev₂ τ hτ
  rw [hN₁τ, hN₂τ] at hsum_eq
  have hprod_ne : fD₁ τ * fD₂ τ ≠ 0 := mul_ne_zero hD₁τ_ne hD₂τ_ne
  apply mul_left_cancel₀ hprod_ne
  linear_combination hsum_eq

end QExpDisjointness
end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
