module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ConstHom
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.TwistedFieldDef
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpFrac
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpGen
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpGenBuild
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpParamsBuild
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitQExpDescent
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.SplitIfs

/-!
# Core General-`γ` Cyclotomic `q`-Expansion on `K(orbitK1Scheme)` (`OrbitK1QExpCore`)

Constructs `OrbitK1QExpCoreData` & `exists_orbitK1QExpCoreData`:
`qExp : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField →+* Frac(FormalQSeries F cp.M_big K_D)`
with `hqExp_const`, `hqExp_eval_W`, `hqExp_int`, and cleared-denominator polynomials `(P_num, P_den)`.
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

section OrbitK1QExpCore

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Cleared-denominator polynomial helpers and constructed `qExp` map on `K(orbitK1Scheme)`. -/
structure OrbitK1QExpCoreData (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F} (cp : OrbitCuspParams M 𝔫 c₀ g) where
  ch : OrbitK1ChartData M 𝔫 c₀
  gq : OrbitK1GenQData M 𝔫 c₀ ch cp
  qExp :
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField →+*
      FractionRing (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ))
  P_num : MvPolynomial (OrbitK1GenIdx M 𝔫 c₀) M.OGlob → FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)
  P_den : MvPolynomial (OrbitK1GenIdx M 𝔫 c₀) M.OGlob → FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)
  fP_num : MvPolynomial (OrbitK1GenIdx M 𝔫 c₀) M.OGlob → HilbertHalfSpace F → ℂ
  fP_den : MvPolynomial (OrbitK1GenIdx M 𝔫 c₀) M.OGlob → HilbertHalfSpace F → ℂ
  hP_num_def :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    let oGlobF : M.OGlob →+* FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ) :=
      FormalQSeries.constHom.comp (oGlobToBigCyc M 𝔫 cp.D cp.hD_div)
    ∀ Q, P_num Q = homogEval oGlobF Q.totalDegree (∏ idx ∈ Q.vars, gq.genDen idx)
      (fun idx ↦ if idx ∈ Q.vars then gq.genNum idx * ∏ j ∈ Q.vars.erase idx, gq.genDen j else 0) Q
  hP_den_def : ∀ Q, P_den Q = (∏ idx ∈ Q.vars, gq.genDen idx) ^ Q.totalDegree
  hP_den_ne0 : ∀ Q, P_den Q ≠ 0
  hqExp_poly :
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    letI : Nonempty ch.W_K1 := ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point ch.τ₀).left (IsLocalRing.closedPoint ℂ),
      ch.hW_K1_pt trivial⟩⟩
    ∀ Q, qExp ((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField ch.W_K1 (ch.π_K1 Q)) =
      algebraMap _ _ (P_num Q) / algebraMap _ _ (P_den Q)
  hfP_conv :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    ∀ Q, IsConvergentQSeries (TateCuspData.mapFormalQSeries (bigCycToComplex M 𝔫 cp.D cp.hD_div) (P_num Q)) (fP_num Q) ∧
      IsConvergentQSeries (TateCuspData.mapFormalQSeries (bigCycToComplex M 𝔫 cp.D cp.hD_div) (P_den Q)) (fP_den Q)
  hfP_an : ∀ Q, AnalyticOnNhd ℂ (fun z ↦ fP_num Q (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) ∧
    AnalyticOnNhd ℂ (fun z ↦ fP_den Q (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F)
  hfP_eval : ∀ Q (τ : HilbertHalfSpace F),
    LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left ch.W_K1 →
    fP_den Q τ ≠ 0 ∧ fP_num Q τ = fP_den Q τ *
      ofSection (ch.π_K1 Q) (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left
  hW_nhd_g : ∀ τ : HilbertHalfSpace F,
    LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left ch.W_K1 →
    ∀ᶠ z in 𝓝 (fun w ↦ (τ w : ℂ)),
      LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • fun w ↦ UpperHalfPlane.ofComplex (z w))).left ch.W_K1
  hqExp_const :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    ∀ k : M.KGlob, qExp (orbitK1ConstHom M 𝔫 c₀ (muLine P 𝔫) k) =
      algebraMap (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) _
        (FormalQSeries.constHom (kGlobToBigCyc M 𝔫 cp.D cp.hD_div k))
  hqExp_eval_W :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    letI : Algebra M.OGlob (CyclotomicField cp.D ℚ) := (oGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
    letI : Nonempty ch.W_K1 := ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point ch.τ₀).left (IsLocalRing.closedPoint ℂ),
      ch.hW_K1_pt trivial⟩⟩
    ∀ b : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), ch.W_K1),
      ∃ N D : FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ),
        D ≠ 0 ∧ (∀ ν, IsIntegral M.OGlob (N.coeff ν)) ∧ (∀ ν, IsIntegral M.OGlob (D.coeff ν)) ∧
        qExp ((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField ch.W_K1 b) =
          algebraMap _ _ N / algebraMap _ _ D ∧
        ∃ fN fD : HilbertHalfSpace F → ℂ,
          IsConvergentQSeries (TateCuspData.mapFormalQSeries (bigCycToComplex M 𝔫 cp.D cp.hD_div) N) fN ∧
          IsConvergentQSeries (TateCuspData.mapFormalQSeries (bigCycToComplex M 𝔫 cp.D cp.hD_div) D) fD ∧
          ∀ τ : HilbertHalfSpace F,
            LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left ch.W_K1 →
            fD τ ≠ 0 ∧ fN τ = fD τ * ofSection b (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left
  hqExp_int :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    letI : Algebra M.OGlob (CyclotomicField cp.D ℚ) := (oGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
    ∀ x : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField,
      ∃ N D : FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ),
        D ≠ 0 ∧ (∀ ν, IsIntegral M.OGlob (N.coeff ν)) ∧ (∀ ν, IsIntegral M.OGlob (D.coeff ν)) ∧
        qExp x = algebraMap _ _ N / algebraMap _ _ D

/-- Constructs `OrbitK1QExpCoreData M 𝔫 c₀ cp` unconditionally from `cp`. -/
theorem exists_orbitK1QExpCoreData (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F)
    (cp : OrbitCuspParams M 𝔫 c₀ g) : Nonempty (OrbitK1QExpCoreData M 𝔫 c₀ cp) := by
  classical
  obtain ⟨ch⟩ := exists_orbitK1ChartData M 𝔫 c₀
  obtain ⟨gq⟩ := exists_orbitK1GenQData M 𝔫 c₀ ch cp
  let : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.OGlob (CyclotomicField cp.D ℚ) := (oGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
  let K_D := CyclotomicField cp.D ℚ
  let Q_D := FormalQSeries F cp.M_big K_D
  let : IsDomain Q_D := isDomain_formalQSeries
  let FQ_D := FractionRing Q_D
  let ιℂ : K_D →+* ℂ := bigCycToComplex M 𝔫 cp.D cp.hD_div
  let S_int : Subring Q_D := coeffInSubring (integralClosure M.OGlob K_D).toSubring
  let oGlobF : M.OGlob →+* Q_D := FormalQSeries.constHom.comp (oGlobToBigCyc M 𝔫 cp.D cp.hD_div)
  let constFQ : M.OGlob →+* FQ_D := (algebraMap Q_D FQ_D).comp oGlobF
  let ratioFQ (idx : OrbitK1GenIdx M 𝔫 c₀) : FQ_D :=
    algebraMap Q_D FQ_D (gq.genNum idx) / algebraMap Q_D FQ_D (gq.genDen idx)
  let evalFQ : MvPolynomial (OrbitK1GenIdx M 𝔫 c₀) M.OGlob →+* FQ_D :=
    MvPolynomial.eval₂Hom constFQ ratioFQ
  let τ_g : HilbertHalfSpace F := g⁻¹ • ch.τ₀
  have hgtg : g • τ_g = ch.τ₀ := by dsimp only [τ_g]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
  have hW_nhd_g (τ : HilbertHalfSpace F)
      (hl : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left ch.W_K1) :
      ∀ᶠ z in 𝓝 (fun w ↦ (τ w : ℂ)),
        LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • fun w ↦ UpperHalfPlane.ofComplex (z w))).left ch.W_K1 := by
    let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
      fun z w ↦ ((g • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
    have hcont : ContinuousAt mob (fun w ↦ (τ w : ℂ)) :=
      (analyticAt_gl2Plus_mobius hg (fun w ↦ (τ w).im_pos)).continuousAt
    have hmob_eq : mob (fun w ↦ (τ w : ℂ)) = fun w ↦ ((g • τ) w : ℂ) := by
      ext w; dsimp only [mob]
      rw [show (fun v ↦ UpperHalfPlane.ofComplex (τ v : ℂ)) = τ from
        funext fun v ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ v).im_pos]
    have hnhd := hcont.eventually (hmob_eq.symm ▸ ch.hW_K1_nhd (g • τ) hl)
    filter_upwards [hnhd] with z hz
    have heq : (fun w ↦ UpperHalfPlane.ofComplex (mob z w)) = g • fun w ↦ UpperHalfPlane.ofComplex (z w) :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos ((g • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos
    rwa [heq] at hz
  have hDen_ne0 (idx : OrbitK1GenIdx M 𝔫 c₀) : gq.genDen idx ≠ 0 := fun h0 ↦ by
    have h1 := (gq.hGen_eval idx τ_g (hgtg ▸ ch.hW_K1_pt)).1
    have hs1 := (gq.hDen_conv idx τ_g).2; rw [h0, map_zero] at hs1
    have hs0 : HasSum (fun ν : PosSupport cp.M_big ↦ (0 : FormalQSeries F cp.M_big ℂ).coeff ν * eF ν.1 τ_g) 0 := by
      have heq : (fun ν : PosSupport cp.M_big ↦ (0 : FormalQSeries F cp.M_big ℂ).coeff ν * eF ν.1 τ_g) = fun _ ↦ 0 :=
        funext fun _ ↦ zero_mul _
      rw [heq]; exact hasSum_zero
    exact h1 (hs1.unique hs0)
  let D_base (Q : MvPolynomial (OrbitK1GenIdx M 𝔫 c₀) M.OGlob) : Q_D := ∏ idx ∈ Q.vars, gq.genDen idx
  let N_cl (Q : MvPolynomial (OrbitK1GenIdx M 𝔫 c₀) M.OGlob) (idx : OrbitK1GenIdx M 𝔫 c₀) : Q_D :=
    if idx ∈ Q.vars then gq.genNum idx * ∏ j ∈ Q.vars.erase idx, gq.genDen j else 0
  let P_num (Q : MvPolynomial (OrbitK1GenIdx M 𝔫 c₀) M.OGlob) : Q_D :=
    homogEval oGlobF Q.totalDegree (D_base Q) (N_cl Q) Q
  let P_den (Q : MvPolynomial (OrbitK1GenIdx M 𝔫 c₀) M.OGlob) : Q_D := (D_base Q) ^ Q.totalDegree
  have hD_base_ne0 (Q) : D_base Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun idx _ ↦ hDen_ne0 idx
  have hP_den_ne0 (Q) : P_den Q ≠ 0 := pow_ne_zero _ (hD_base_ne0 Q)
  have hP_num_int (Q) : P_num Q ∈ S_int := by
    refine S_int.sum_mem fun m _ ↦ S_int.mul_mem (S_int.mul_mem ?_ ?_) ?_
    · exact constHom_mem_coeffInSubring isIntegral_algebraMap
    · refine S_int.prod_mem fun idx _ ↦ S_int.pow_mem ?_ _
      dsimp only [N_cl]; split_ifs
      · exact S_int.mul_mem (gq.hNum_int idx) (S_int.prod_mem fun j _ ↦ gq.hDen_int j)
      · exact S_int.zero_mem
    · exact S_int.pow_mem (S_int.prod_mem fun idx _ ↦ gq.hDen_int idx) _
  have hP_den_int (Q) : P_den Q ∈ S_int := S_int.pow_mem (S_int.prod_mem fun idx _ ↦ gq.hDen_int idx) _
  have hevalFQ_eq (Q : MvPolynomial (OrbitK1GenIdx M 𝔫 c₀) M.OGlob) :
      evalFQ Q = algebraMap Q_D FQ_D (P_num Q) / algebraMap Q_D FQ_D (P_den Q) := by
    have hD_ne : algebraMap Q_D FQ_D (D_base Q) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Q_D FQ_D)).mpr (hD_base_ne0 Q)
    have hPd_ne : algebraMap Q_D FQ_D (P_den Q) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Q_D FQ_D)).mpr (hP_den_ne0 Q)
    rw [eq_div_iff hPd_ne, show algebraMap Q_D FQ_D (P_den Q) = algebraMap Q_D FQ_D (D_base Q) ^ Q.totalDegree from map_pow _ _ _,
      show algebraMap Q_D FQ_D (P_num Q) = homogEval constFQ Q.totalDegree (algebraMap Q_D FQ_D (D_base Q))
        (fun idx ↦ algebraMap Q_D FQ_D (N_cl Q idx)) Q from map_homogEval (algebraMap Q_D FQ_D) oGlobF _ _ _ Q,
      homogEval_eq_pow_mul_eval₂ constFQ hD_ne _ le_rfl, mul_comm]
    congr 1; dsimp only [evalFQ]; rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun m hm ↦ congrArg _ (Finset.prod_congr rfl fun idx hidx ↦ congrArg (· ^ m idx) ?_)
    have hmem : idx ∈ Q.vars := (MvPolynomial.mem_vars_iff_mem_support idx).mpr ⟨m, hm, hidx⟩
    dsimp only [N_cl, ratioFQ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, map_mul]
    have hfac : D_base Q = gq.genDen idx * ∏ j ∈ Q.vars.erase idx, gq.genDen j :=
      (Finset.mul_prod_erase Q.vars gq.genDen hmem).symm
    have h1 : algebraMap Q_D FQ_D (gq.genDen idx) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Q_D FQ_D)).mpr (hDen_ne0 idx)
    have h2 : algebraMap Q_D FQ_D (∏ j ∈ Q.vars.erase idx, gq.genDen j) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Q_D FQ_D)).mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hDen_ne0 j)
    rw [hfac, map_mul]; field_simp [h1, h2]
  let fD_base (Q : MvPolynomial (OrbitK1GenIdx M 𝔫 c₀) M.OGlob) (τ : HilbertHalfSpace F) : ℂ :=
    ∏ idx ∈ Q.vars, gq.genDenFn idx τ
  let fN_cl (Q : MvPolynomial (OrbitK1GenIdx M 𝔫 c₀) M.OGlob) (idx : OrbitK1GenIdx M 𝔫 c₀) (τ : HilbertHalfSpace F) : ℂ :=
    if idx ∈ Q.vars then gq.genNumFn idx τ * ∏ j ∈ Q.vars.erase idx, gq.genDenFn j τ else 0
  let fP_num (Q : MvPolynomial (OrbitK1GenIdx M 𝔫 c₀) M.OGlob) (τ : HilbertHalfSpace F) : ℂ :=
    homogEval M.ιO Q.totalDegree (fD_base Q τ) (fun idx ↦ fN_cl Q idx τ) Q
  let fP_den (Q : MvPolynomial (OrbitK1GenIdx M 𝔫 c₀) M.OGlob) (τ : HilbertHalfSpace F) : ℂ :=
    (fD_base Q τ) ^ Q.totalDegree
  have hcomp_ι : (TateCuspData.mapFormalQSeries (M := cp.M_big) ιℂ).comp oGlobF = FormalQSeries.constHom.comp M.ιO := by
    ext o ν
    change ιℂ (if ν = PosSupport.zero _ then oGlobToBigCyc M 𝔫 cp.D cp.hD_div o else 0) =
      if ν = PosSupport.zero _ then M.ιO o else 0
    split_ifs
    · exact RingHom.congr_fun (bigCycToComplex_comp_oGlobToBigCyc M 𝔫 cp.D cp.hD_div) o
    · exact map_zero ιℂ
  have hfP_conv (Q) : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ (P_num Q)) (fP_num Q) ∧
      IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ (P_den Q)) (fP_den Q) := by
    have hDb : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ (D_base Q)) (fD_base Q) := by
      rw [map_prod]; exact isConvergentQSeries_finset_prod Q.vars fun idx _ ↦ gq.hDen_conv idx
    have hNc (idx) : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ (N_cl Q idx)) (fN_cl Q idx) := by
      dsimp only [N_cl, fN_cl]; split_ifs
      · rw [map_mul, map_prod]
        exact hasSum_formalQSeries_mul (gq.hNum_conv idx) (isConvergentQSeries_finset_prod _ fun j _ ↦ gq.hDen_conv j)
      · rw [map_zero]; simpa [map_zero] using isConvergentQSeries_constHom (M := cp.M_big) (0 : ℂ)
    refine ⟨?_, by rw [map_pow]; exact isConvergentQSeries_pow hDb _⟩
    dsimp only [P_num, fP_num]; rw [map_homogEval, hcomp_ι]
    exact isConvergentQSeries_homogEval M.ιO _ hDb hNc Q
  have hfP_an (Q) : AnalyticOnNhd ℂ (fun z ↦ fP_num Q (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) ∧
      AnalyticOnNhd ℂ (fun z ↦ fP_den Q (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) := by
    have hDb : AnalyticOnNhd ℂ (fun z ↦ fD_base Q (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) :=
      analyticOnNhd_finset_prod Q.vars fun idx _ ↦ gq.hDen_an idx
    have hNc (idx) : AnalyticOnNhd ℂ (fun z ↦ fN_cl Q idx (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) := by
      dsimp only [fN_cl]; split_ifs
      · exact fun z₀ hz₀ ↦ (gq.hNum_an idx z₀ hz₀).mul
          (analyticOnNhd_finset_prod _ (fun j _ ↦ gq.hDen_an j) z₀ hz₀)
      · exact fun _ _ ↦ analyticAt_const
    exact ⟨analyticOnNhd_homogEval M.ιO _ hDb hNc Q, fun z₀ hz₀ ↦ (hDb z₀ hz₀).pow _⟩
  have hfP_eval (Q) (τ : HilbertHalfSpace F)
      (hl : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left ch.W_K1) :
      fP_den Q τ ≠ 0 ∧ fP_num Q τ = fP_den Q τ *
        ofSection (ch.π_K1 Q) (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left := by
    have hDb_ne : fD_base Q τ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun idx _ ↦ (gq.hGen_eval idx τ hl).1
    refine ⟨pow_ne_zero _ hDb_ne, ?_⟩
    dsimp only [fP_num, fP_den]
    rw [ch.hπ_K1_eval_one (g • τ) hl Q, homogEval_eq_pow_mul_eval₂ M.ιO hDb_ne _ le_rfl]
    congr 1; rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun m hm ↦ congrArg _ (Finset.prod_congr rfl fun idx hidx ↦ congrArg (· ^ m idx) ?_)
    have hmem : idx ∈ Q.vars := (MvPolynomial.mem_vars_iff_mem_support idx).mpr ⟨m, hm, hidx⟩
    dsimp only [fN_cl]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    have hfac : fD_base Q τ = gq.genDenFn idx τ * ∏ j ∈ Q.vars.erase idx, gq.genDenFn j τ :=
      (Finset.mul_prod_erase Q.vars (fun j ↦ gq.genDenFn j τ) hmem).symm
    have h1 := (gq.hGen_eval idx τ hl).1; have h2 := (gq.hGen_eval idx τ hl).2
    have h3 : (∏ j ∈ Q.vars.erase idx, gq.genDenFn j τ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ (gq.hGen_eval j τ hl).1
    rw [hfac, h2]; field_simp [h1, h3]
  have hker : RingHom.ker ch.π_K1 ≤ RingHom.ker evalFQ := fun Q hQ ↦ by
    rw [RingHom.mem_ker, hevalFQ_eq Q]
    have hev : ∀ᶠ z in 𝓝 (fun w ↦ (τ_g w : ℂ)), fP_num Q (fun w ↦ UpperHalfPlane.ofComplex (z w)) = 0 := by
      filter_upwards [hW_nhd_g τ_g (hgtg ▸ ch.hW_K1_pt)] with z hz
      rw [(hfP_eval Q _ hz).2, RingHom.mem_ker.mp hQ, New.PointFn.ofSection_eq hz, map_zero, mul_zero]
    have h0 : P_num Q = 0 := formalQSeries_eq_zero_of_analytic_nhd ιℂ.injective (hfP_conv Q).1 (hfP_an Q).1 hev
    rw [h0, map_zero, zero_div]
  obtain ⟨chartHom, hchart_apply, hchart_inj⟩ :
      ∃ chartHom : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), ch.W_K1) →+* FQ_D,
        (∀ Q, chartHom (ch.π_K1 Q) = evalFQ Q) ∧ Function.Injective chartHom := by
    let chartHom : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), ch.W_K1) →+* FQ_D :=
      RingHom.liftOfRightInverse ch.π_K1 (Function.surjInv ch.hπ_K1_surj)
        (Function.rightInverse_surjInv ch.hπ_K1_surj) ⟨evalFQ, hker⟩
    have hchart_apply (Q) : chartHom (ch.π_K1 Q) = evalFQ Q :=
      RingHom.liftOfRightInverse_comp_apply _ _ _ _ Q
    refine ⟨chartHom, hchart_apply, ?_⟩
    rw [injective_iff_map_eq_zero]; intro b hb
    obtain ⟨Q, rfl⟩ := ch.hπ_K1_surj b
    rw [hchart_apply, hevalFQ_eq Q, div_eq_zero_iff] at hb
    have hP0 : P_num Q = 0 := IsFractionRing.injective Q_D FQ_D (by
      rw [map_zero]; exact hb.resolve_right ((map_ne_zero_iff _ (IsFractionRing.injective Q_D FQ_D)).mpr (hP_den_ne0 Q)))
    have hF0 (τ : HilbertHalfSpace F) : fP_num Q τ = 0 := by
      have hs1 := ((hfP_conv Q).1 τ).2; rw [hP0, map_zero] at hs1
      have hs0 : HasSum (fun ν : PosSupport cp.M_big ↦ (0 : FormalQSeries F cp.M_big ℂ).coeff ν * eF ν.1 τ) 0 := by
        have heq : (fun ν : PosSupport cp.M_big ↦ (0 : FormalQSeries F cp.M_big ℂ).coeff ν * eF ν.1 τ) = fun _ ↦ 0 :=
          funext fun _ ↦ zero_mul _
        rw [heq]; exact hasSum_zero
      exact hs1.unique hs0
    have hagree (τ : HilbertHalfSpace F) (hl : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left ch.W_K1) :
        ofSection (ch.π_K1 Q) (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left =
          ofSection (0 : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), ch.W_K1)) (.of ℂ)
            ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left := by
      have hgt : g • (g⁻¹ • τ) = τ := by rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
      have hl' : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • (g⁻¹ • τ))).left ch.W_K1 := by rwa [hgt]
      have hev := hfP_eval Q (g⁻¹ • τ) hl'; rw [hgt, hF0] at hev
      have h0 : ofSection (0 : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), ch.W_K1)) (.of ℂ)
          ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left = 0 := by
        rw [New.PointFn.ofSection_eq hl, map_zero]
      rw [h0]
      exact (mul_eq_zero.mp hev.2.symm).resolve_left hev.1
    have h_ext := (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).isSeparatingFamily.pointFn_ext
      (isRegularOn_ofSection (ch.π_K1 Q)) (isRegularOn_ofSection (0 : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), ch.W_K1)))
      hagree Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), ch.W_K1) ch.hW_K1_aff.fromSpec (landsIn_fromSpec ch.hW_K1_aff (𝟙 _))
    rwa [← Category.id_comp ch.hW_K1_aff.fromSpec, ← Spec.map_id, ofSection_map_fromSpec, ofSection_map_fromSpec] at h_ext
  have : Nonempty ch.W_K1 := ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point ch.τ₀).left (IsLocalRing.closedPoint ℂ),
    ch.hW_K1_pt trivial⟩⟩
  let _ : Algebra Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), ch.W_K1) (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    ((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField ch.W_K1).hom.toAlgebra
  have : IsFractionRing Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), ch.W_K1) (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    functionField_isFractionRing_of_isAffineOpen (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) ch.W_K1 ch.hW_K1_aff
  obtain ⟨qExp, hqExp_germ⟩ :
      ∃ qExp : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField →+* FQ_D,
        ∀ b : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), ch.W_K1),
          qExp ((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField ch.W_K1 b) = chartHom b :=
    ⟨IsFractionRing.lift hchart_inj, IsFractionRing.lift_algebraMap hchart_inj⟩
  have hqExp_const (k : M.KGlob) :
      qExp (orbitK1ConstHom M 𝔫 c₀ (muLine P 𝔫) k) =
        algebraMap Q_D FQ_D (FormalQSeries.constHom (kGlobToBigCyc M 𝔫 cp.D cp.hD_div k)) := by
    refine RingHom.congr_fun (IsFractionRing.ringHom_ext (A := M.OGlob)
      (f1 := qExp.comp (orbitK1ConstHom M 𝔫 c₀ (muLine P 𝔫)))
      (f2 := ((algebraMap Q_D FQ_D).comp FormalQSeries.constHom).comp (kGlobToBigCyc M 𝔫 cp.D cp.hD_div))
      fun o ↦ ?_) k
    change qExp (orbitK1ConstHom M 𝔫 c₀ (muLine P 𝔫) (algebraMap M.OGlob M.KGlob o)) = constFQ o
    rw [orbitK1ConstHom, schemeConstFieldHom_algebraMap]
    have hgerm : schemeConstRingHom M (orbitK1Base M 𝔫 c₀ (muLine P 𝔫)) o =
        (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField ch.W_K1 (ch.π_K1 (MvPolynomial.C o)) := by
      rw [ch.hπ_K1_C o]; dsimp only [schemeConstRingHom]
      exact (ConcreteCategory.congr_hom ((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).presheaf.germ_res
        (homOfLE le_top) (genericPoint _) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem ch.W_K1)) _).symm
    rw [hgerm, hqExp_germ, hchart_apply]; exact MvPolynomial.eval₂Hom_C _ _ o
  have hqExp_eval_W (b : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), ch.W_K1)) :
      ∃ N D : Q_D, D ≠ 0 ∧ (∀ ν, IsIntegral M.OGlob (N.coeff ν)) ∧ (∀ ν, IsIntegral M.OGlob (D.coeff ν)) ∧
        qExp ((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField ch.W_K1 b) =
          algebraMap Q_D FQ_D N / algebraMap Q_D FQ_D D ∧
        ∃ fN fD : HilbertHalfSpace F → ℂ,
          IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ N) fN ∧
          IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ D) fD ∧
          ∀ τ : HilbertHalfSpace F,
            LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left ch.W_K1 →
            fD τ ≠ 0 ∧ fN τ = fD τ * ofSection b (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left := by
    obtain ⟨Q, rfl⟩ := ch.hπ_K1_surj b
    exact ⟨P_num Q, P_den Q, hP_den_ne0 Q, hP_num_int Q, hP_den_int Q,
      (hqExp_germ _).trans ((hchart_apply Q).trans (hevalFQ_eq Q)),
      fP_num Q, fP_den Q, (hfP_conv Q).1, (hfP_conv Q).2, hfP_eval Q⟩
  have hqExp_int (x : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField) :
      ∃ N D : Q_D, D ≠ 0 ∧ (∀ ν, IsIntegral M.OGlob (N.coeff ν)) ∧ (∀ ν, IsIntegral M.OGlob (D.coeff ν)) ∧
        qExp x = algebraMap Q_D FQ_D N / algebraMap Q_D FQ_D D := by
    obtain ⟨b₁, b₂, hb₂, rfl⟩ := IsFractionRing.div_surjective (A := Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), ch.W_K1)) x
    obtain ⟨N₁, D₁, hD1, hN1i, hD1i, h1, -⟩ := hqExp_eval_W b₁
    obtain ⟨N₂, D₂, hD2, hN2i, hD2i, h2, -⟩ := hqExp_eval_W b₂
    have hN2_ne0 : N₂ ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hb₂ (hchart_inj (by
      rw [← hqExp_germ b₂, h2, h0, map_zero, zero_div, map_zero]))
    refine ⟨N₁ * D₂, D₁ * N₂, mul_ne_zero hD1 hN2_ne0, S_int.mul_mem hN1i hD2i, S_int.mul_mem hD1i hN2i, ?_⟩
    rw [map_div₀, show algebraMap Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), ch.W_K1) _ b₁ =
        (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField ch.W_K1 b₁ from rfl,
      show algebraMap Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), ch.W_K1) _ b₂ =
        (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField ch.W_K1 b₂ from rfl,
      h1, h2, map_mul, map_mul, div_div_div_eq]
  exact ⟨⟨ch, gq, qExp, P_num, P_den, fP_num, fP_den, fun _ ↦ rfl, fun _ ↦ rfl, hP_den_ne0,
    fun Q ↦ (hqExp_germ _).trans ((hchart_apply Q).trans (hevalFQ_eq Q)),
    hfP_conv, hfP_an, hfP_eval, hW_nhd_g, hqExp_const, hqExp_eval_W, hqExp_int⟩⟩

end OrbitK1QExpCore

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
