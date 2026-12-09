module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.TwistedFieldDef
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpCore
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpFrac
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpGen
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitQExpDescent
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic

/-!
# General-`γ` Cyclotomic `q`-Expansion on `K(orbitK1Scheme)` (`OrbitK1QExp`)

Combines `OrbitK1QExpCoreData` with Galois equivariance (`hqExp_gal`) and congruence-unit
invariance (`hqExp_unit`) to build `OrbitK1QExpData M 𝔫 c₀ cp` unconditionally at any
`p`-unramified cusp `g ∈ GL2Plus F`.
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

section OrbitK1QExp

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Bundled general-`γ` cyclotomic `q`-expansion on `K(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫))`. -/
structure OrbitK1QExpData (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F} (cp : OrbitCuspParams M 𝔫 c₀ g) where
  ch : OrbitK1ChartData M 𝔫 c₀
  qExp :
    letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField →+*
      FractionRing (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ))
  hqExp_const :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩; letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    ∀ k : M.KGlob, qExp (orbitK1ConstHom M 𝔫 c₀ (muLine P 𝔫) k) =
      algebraMap (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) _
        (FormalQSeries.constHom (kGlobToBigCyc M 𝔫 cp.D cp.hD_div k))
  hqExp_eval_W :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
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
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩; letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    letI : Algebra M.OGlob (CyclotomicField cp.D ℚ) := (oGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
    ∀ x : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField,
      ∃ N D : FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ),
        D ≠ 0 ∧ (∀ ν, IsIntegral M.OGlob (N.coeff ν)) ∧ (∀ ν, IsIntegral M.OGlob (D.coeff ν)) ∧
        qExp x = algebraMap _ _ N / algebraMap _ _ D
  hqExp_gal :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩; letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (CyclotomicField cp.D ℚ) := (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
    primeToPNorm p 𝔫 ∣ orbitDGlob M →
    ∀ (σ : CyclotomicField cp.D ℚ ≃ₐ[M.KGlob] CyclotomicField cp.D ℚ)
      (x : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField),
      mapFracFormalQSeries cp.M_big σ.toRingHom.injective (qExp x) =
        qExp (orbitK1ScaleAut M 𝔫 c₀ (orbitCycChar M 𝔫 (restrictBigCycGal M 𝔫 cp.D cp.hD_div σ)) x)
  hqExp_unit :
    letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    ∀ (u : (𝓞 F)ˣ), (u : 𝓞 F) - 1 ∈ Ideal.span {(cp.C_unit : 𝓞 F)} →
    ∀ x : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField,
      smulUnitFrac cp.M_big (u ^ 2) (unitSq_mem_totallyPositive u) (qExp x) = qExp x

/-- Constructs `OrbitK1QExpData M 𝔫 c₀ cp` unconditionally from `cp`. -/
theorem exists_orbitK1QExpData (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F)
    (cp : OrbitCuspParams M 𝔫 c₀ g) : Nonempty (OrbitK1QExpData M 𝔫 c₀ cp) := by
  classical
  obtain ⟨cd⟩ := exists_orbitK1QExpCoreData M 𝔫 c₀ hg cp
  let : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (CyclotomicField cp.D ℚ) := (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
  let U' := orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let K_D := CyclotomicField cp.D ℚ
  let Q_D := FormalQSeries F cp.M_big K_D
  let : IsDomain Q_D := isDomain_formalQSeries
  let FQ_D := FractionRing Q_D
  let ιℂ : K_D →+* ℂ := bigCycToComplex M 𝔫 cp.D cp.hD_div
  let oGlobF : M.OGlob →+* Q_D := FormalQSeries.constHom.comp (oGlobToBigCyc M 𝔫 cp.D cp.hD_div)
  let τ_g : HilbertHalfSpace F := g⁻¹ • cd.ch.τ₀
  have hgtg : g • τ_g = cd.ch.τ₀ := by dsimp only [τ_g]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
  have : Nonempty cd.ch.W_K1 := ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point cd.ch.τ₀).left (IsLocalRing.closedPoint ℂ),
    cd.ch.hW_K1_pt trivial⟩⟩
  let _ : Algebra Γ(U', cd.ch.W_K1) U'.functionField := (U'.germToFunctionField cd.ch.W_K1).hom.toAlgebra
  have : IsFractionRing Γ(U', cd.ch.W_K1) U'.functionField :=
    functionField_isFractionRing_of_isAffineOpen U' cd.ch.W_K1 cd.ch.hW_K1_aff
  -- 1. `hqExp_gal`
  have hqExp_gal (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob M) (σ : K_D ≃ₐ[M.KGlob] K_D) :
      ∀ x : U'.functionField,
        mapFracFormalQSeries cp.M_big σ.toRingHom.injective (cd.qExp x) =
          cd.qExp (orbitK1ScaleAut M 𝔫 c₀ (orbitCycChar M 𝔫 (restrictBigCycGal M 𝔫 cp.D cp.hD_div σ)) x) := by
    let a_σ := orbitCycChar M 𝔫 (restrictBigCycGal M 𝔫 cp.D cp.hD_div σ)
    refine RingHom.congr_fun (IsFractionRing.ringHom_ext (A := Γ(U', cd.ch.W_K1))
      (f1 := (mapFracFormalQSeries cp.M_big σ.toRingHom.injective).comp cd.qExp)
      (f2 := cd.qExp.comp (orbitK1ScaleAut M 𝔫 c₀ a_σ).toRingHom) fun b ↦ ?_)
    obtain ⟨Q, rfl⟩ := cd.ch.hπ_K1_surj b
    let act := (orbitK1ScaleAct M 𝔫 c₀ a_σ).asIso.hom
    obtain ⟨b₁, b₂, hb₂, hrat⟩ := IsFractionRing.div_surjective (A := Γ(U', cd.ch.W_K1))
      (orbitK1ScaleAut M 𝔫 c₀ a_σ (U'.germToFunctionField cd.ch.W_K1 (cd.ch.π_K1 Q)))
    obtain ⟨Q₁, rfl⟩ := cd.ch.hπ_K1_surj b₁; obtain ⟨Q₂, rfl⟩ := cd.ch.hπ_K1_surj b₂
    have hcomp_σ : (TateCuspData.mapFormalQSeries (M := cp.M_big) ιℂ).comp
        ((TateCuspData.mapFormalQSeries σ.toRingHom).comp oGlobF) = FormalQSeries.constHom.comp M.ιO := by
      ext o ν
      change ιℂ (σ (if ν = PosSupport.zero _ then oGlobToBigCyc M 𝔫 cp.D cp.hD_div o else 0)) =
        if ν = PosSupport.zero _ then M.ιO o else 0
      split_ifs
      · rw [show σ (oGlobToBigCyc M 𝔫 cp.D cp.hD_div o) = oGlobToBigCyc M 𝔫 cp.D cp.hD_div o from
          σ.commutes (algebraMap M.OGlob M.KGlob o)]
        exact RingHom.congr_fun (bigCycToComplex_comp_oGlobToBigCyc M 𝔫 cp.D cp.hD_div) o
      · rw [map_zero, map_zero]
    let gex (idx : OrbitK1GenIdx M 𝔫 c₀) := cd.gq.hGen_gal hpr σ idx
    let fNg (idx) := (gex idx).choose; let fDg (idx) := (gex idx).choose_spec.choose
    have hgsp (idx) := (gex idx).choose_spec.choose_spec
    let fDbσ (τ) := ∏ idx ∈ Q.vars, fDg idx τ
    let fNcσ (idx) (τ) := if idx ∈ Q.vars then fNg idx τ * ∏ j ∈ Q.vars.erase idx, fDg j τ else 0
    let fNσ (τ) := homogEval M.ιO Q.totalDegree (fDbσ τ) (fun idx ↦ fNcσ idx τ) Q
    let fDσ (τ) := (fDbσ τ) ^ Q.totalDegree
    have hDbσ_c : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ
        (TateCuspData.mapFormalQSeries σ.toRingHom (∏ idx ∈ Q.vars, cd.gq.genDen idx))) fDbσ := by
      rw [map_prod, map_prod]; exact isConvergentQSeries_finset_prod Q.vars fun idx _ ↦ (hgsp idx).2.1
    have hNcσ_c (idx) : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ
        (TateCuspData.mapFormalQSeries σ.toRingHom
          (if idx ∈ Q.vars then cd.gq.genNum idx * ∏ j ∈ Q.vars.erase idx, cd.gq.genDen j else 0))) (fNcσ idx) := by
      dsimp only [fNcσ]; split_ifs
      · rw [map_mul, map_mul, map_prod, map_prod]
        exact hasSum_formalQSeries_mul (hgsp idx).1 (isConvergentQSeries_finset_prod _ fun j _ ↦ (hgsp j).2.1)
      · rw [map_zero, map_zero]; simpa [map_zero] using isConvergentQSeries_constHom (M := cp.M_big) (0 : ℂ)
    have hNσ_c : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ
        (TateCuspData.mapFormalQSeries σ.toRingHom (cd.P_num Q))) fNσ := by
      rw [cd.hP_num_def Q, map_homogEval, map_homogEval, hcomp_σ]
      exact isConvergentQSeries_homogEval M.ιO _ hDbσ_c hNcσ_c Q
    have hDσ_c : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ
        (TateCuspData.mapFormalQSeries σ.toRingHom (cd.P_den Q))) fDσ := by
      rw [cd.hP_den_def Q, map_pow, map_pow]; exact isConvergentQSeries_pow hDbσ_c _
    have hDbσ_a : AnalyticOnNhd ℂ (fun z ↦ fDbσ (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) :=
      analyticOnNhd_finset_prod Q.vars fun idx _ ↦ (hgsp idx).2.2.2.1
    have hNσ_a : AnalyticOnNhd ℂ (fun z ↦ fNσ (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) :=
      analyticOnNhd_homogEval M.ιO _ hDbσ_a (fun idx ↦ by
        dsimp only [fNcσ]; split_ifs
        · exact fun z₀ hz₀ ↦ ((hgsp idx).2.2.1 z₀ hz₀).mul
            (analyticOnNhd_finset_prod _ (fun j _ ↦ (hgsp j).2.2.2.1) z₀ hz₀)
        · exact fun _ _ ↦ analyticAt_const) Q
    have hDσ_a : AnalyticOnNhd ℂ (fun z ↦ fDσ (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) :=
      fun z₀ hz₀ ↦ (hDbσ_a z₀ hz₀).pow _
    let W' : U'.Opens := cd.ch.W_K1 ⊓ act ⁻¹ᵁ cd.ch.W_K1
    have hsec_eq : act.appLE cd.ch.W_K1 W' inf_le_right (cd.ch.π_K1 Q) *
        U'.presheaf.map (homOfLE inf_le_left).op (cd.ch.π_K1 Q₂) =
        U'.presheaf.map (homOfLE inf_le_left).op (cd.ch.π_K1 Q₁) := by
      have : Nonempty W' := ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point cd.ch.τ₀).left (IsLocalRing.closedPoint ℂ),
        cd.ch.hW_K1_pt trivial, cd.ch.hW_K1_pt_scale a_σ trivial⟩⟩
      apply U'.germToFunctionField_injective W'
      rw [map_mul]
      have hres (x : Γ(U', cd.ch.W_K1)) : U'.germToFunctionField W' (U'.presheaf.map (homOfLE inf_le_left).op x) =
          U'.germToFunctionField cd.ch.W_K1 x :=
        ConcreteCategory.congr_hom (U'.presheaf.germ_res (homOfLE inf_le_left) (genericPoint U')
          (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W')) x
      have hact_g : U'.germToFunctionField W' (act.appLE cd.ch.W_K1 W' inf_le_right (cd.ch.π_K1 Q)) =
          orbitK1ScaleAut M 𝔫 c₀ a_σ (U'.germToFunctionField cd.ch.W_K1 (cd.ch.π_K1 Q)) :=
        (ConcreteCategory.congr_hom (U'.presheaf.germ_res (homOfLE inf_le_right) (genericPoint U')
          (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W')) (act.app cd.ch.W_K1 (cd.ch.π_K1 Q))).trans
          (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap act cd.ch.W_K1).symm (cd.ch.π_K1 Q))
      rw [hres, hres, hact_g, ← hrat]
      exact div_mul_cancel₀ _ ((map_ne_zero_iff _ (U'.germToFunctionField_injective cd.ch.W_K1)).mpr (nonZeroDivisors.ne_zero hb₂))
    have hnhd_act : ∀ᶠ z in 𝓝 (fun w ↦ (τ_g w : ℂ)),
        LandsIn (((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • fun w ↦ UpperHalfPlane.ofComplex (z w))).left ≫ act) cd.ch.W_K1 := by
      let γ_sc : GL (Fin 2) F := (orbitScaleGamma0 M 𝔫 c₀ a_σ)⁻¹ * g
      have hγ₀_pos : orbitScaleGamma0 M 𝔫 c₀ a_σ ∈ GL2Plus F := mem_GL2Plus_iff.mpr (by
        dsimp only [orbitScaleGamma0]
        rw [(exists_orbitScaleGamma0 M 𝔫 c₀ a_σ).choose_spec.1, Units.val_one]
        exact NumberField.isTotallyPositive_one)
      have hγ_sc : γ_sc ∈ GL2Plus F := mul_mem (inv_mem hγ₀_pos) hg
      let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
        fun z w ↦ ((γ_sc • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
      have hpt_eq (τ : HilbertHalfSpace F) :
          ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left ≫ act =
            ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (γ_sc • τ)).left := by
        change ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ) ≫ orbitK1ScaleActOver M 𝔫 c₀ a_σ).left = _
        rw [orbitK1ScaleActOver_point, ← gl2_mul_smul]
      have hcont := (analyticAt_gl2Plus_mobius hγ_sc (fun w ↦ (τ_g w).im_pos)).continuousAt
      have hmob0 : mob (fun w ↦ (τ_g w : ℂ)) = fun w ↦ ((γ_sc • τ_g) w : ℂ) := by
        ext w; dsimp only [mob]
        rw [show (fun v ↦ UpperHalfPlane.ofComplex (τ_g v : ℂ)) = τ_g from
          funext fun v ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ_g v).im_pos]
      have hnhd := hcont.eventually (hmob0.symm ▸ cd.ch.hW_K1_nhd (γ_sc • τ_g) (hpt_eq τ_g ▸ (hgtg ▸ cd.ch.hW_K1_pt_scale a_σ)))
      filter_upwards [hnhd] with z hz
      rw [hpt_eq]
      have heq : (fun w ↦ UpperHalfPlane.ofComplex (mob z w)) = γ_sc • fun w ↦ UpperHalfPlane.ofComplex (z w) :=
        funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos ((γ_sc • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos
      rwa [heq] at hz
    let diffS : Q_D := TateCuspData.mapFormalQSeries σ.toRingHom (cd.P_num Q) * cd.P_num Q₂ * cd.P_den Q₁ -
      TateCuspData.mapFormalQSeries σ.toRingHom (cd.P_den Q) * cd.P_den Q₂ * cd.P_num Q₁
    have hdiff_c : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ diffS)
        (fun τ ↦ fNσ τ * cd.fP_num Q₂ τ * cd.fP_den Q₁ τ - fDσ τ * cd.fP_den Q₂ τ * cd.fP_num Q₁ τ) := by
      dsimp only [diffS]; simp only [map_sub, map_mul]
      exact (hasSum_formalQSeries_mul (hasSum_formalQSeries_mul hNσ_c (cd.hfP_conv Q₂).1) (cd.hfP_conv Q₁).2).sub
        (hasSum_formalQSeries_mul (hasSum_formalQSeries_mul hDσ_c (cd.hfP_conv Q₂).2) (cd.hfP_conv Q₁).1)
    have hdiff_a : AnalyticOnNhd ℂ (fun z ↦
        let τ := fun w ↦ UpperHalfPlane.ofComplex (z w)
        fNσ τ * cd.fP_num Q₂ τ * cd.fP_den Q₁ τ - fDσ τ * cd.fP_den Q₂ τ * cd.fP_num Q₁ τ) (halfSpaceSet F) :=
      fun z₀ hz₀ ↦ (((hNσ_a z₀ hz₀).mul ((cd.hfP_an Q₂).1 z₀ hz₀)).mul ((cd.hfP_an Q₁).2 z₀ hz₀)).sub
        (((hDσ_a z₀ hz₀).mul ((cd.hfP_an Q₂).2 z₀ hz₀)).mul ((cd.hfP_an Q₁).1 z₀ hz₀))
    have hdiff_ev : ∀ᶠ z in 𝓝 (fun w ↦ (τ_g w : ℂ)),
        let τ := fun w ↦ UpperHalfPlane.ofComplex (z w)
        fNσ τ * cd.fP_num Q₂ τ * cd.fP_den Q₁ τ - fDσ τ * cd.fP_den Q₂ τ * cd.fP_num Q₁ τ = 0 := by
      filter_upwards [cd.hW_nhd_g τ_g (hgtg ▸ cd.ch.hW_K1_pt), hnhd_act] with z h1 h2
      set τ := fun w ↦ UpperHalfPlane.ofComplex (z w)
      have hDbσ_ne : fDbσ τ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun idx _ ↦ ((hgsp idx).2.2.2.2 τ h2).1
      have hNσ_ev : fNσ τ = fDσ τ * ofSection (cd.ch.π_K1 Q) (.of ℂ)
          (((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left ≫ act) := by
        dsimp only [fNσ, fDσ]
        rw [cd.ch.hπ_K1_eval_scale a_σ (g • τ) h2 Q, homogEval_eq_pow_mul_eval₂ M.ιO hDbσ_ne _ le_rfl]
        apply congrArg (fDbσ τ ^ Q.totalDegree * ·); rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
        refine Finset.sum_congr rfl fun d hd ↦ congrArg _ (Finset.prod_congr rfl fun idx hidx ↦ congrArg (· ^ d idx) ?_)
        have hmem : idx ∈ Q.vars := (MvPolynomial.mem_vars_iff_mem_support idx).mpr ⟨d, hd, hidx⟩
        dsimp only [fNcσ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
        have hfac : fDbσ τ = fDg idx τ * ∏ j ∈ Q.vars.erase idx, fDg j τ :=
          (Finset.mul_prod_erase Q.vars (fun j ↦ fDg j τ) hmem).symm
        have ha1 : fDg idx τ ≠ 0 := ((hgsp idx).2.2.2.2 τ h2).1
        have ha2 : fNg idx τ = fDg idx τ * orbitK1GenVal M 𝔫 c₀ cd.ch.uab cd.ch.tors a_σ (g • τ) idx :=
          ((hgsp idx).2.2.2.2 τ h2).2
        have ha3 : (∏ j ∈ Q.vars.erase idx, fDg j τ) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ ↦ ((hgsp j).2.2.2.2 τ h2).1
        rw [hfac, ha2]; field_simp [ha1, ha3]
      have hW'_l : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left W' := fun x _ ↦ ⟨h1 trivial, h2 trivial⟩
      have hmul_ev : ofSection (cd.ch.π_K1 Q) (.of ℂ) (((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left ≫ act) *
          ofSection (cd.ch.π_K1 Q₂) (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left =
          ofSection (cd.ch.π_K1 Q₁) (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left := by
        have hres_ev (x : Γ(U', cd.ch.W_K1)) : ofSection (U'.presheaf.map (homOfLE (show W' ≤ cd.ch.W_K1 from inf_le_left)).op x) (.of ℂ)
            ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left = ofSection x (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left :=
          (show Scheme.Hom.appLE (𝟙 U') cd.ch.W_K1 W' (show W' ≤ (𝟙 U') ⁻¹ᵁ cd.ch.W_K1 from inf_le_left) x =
              U'.presheaf.map (homOfLE (show W' ≤ cd.ch.W_K1 from inf_le_left)).op x from
            by rw [Scheme.Hom.appLE]; exact ConcreteCategory.congr_hom (Category.id_comp _) x) ▸
            ofSection_appLE (𝟙 U') (show W' ≤ (𝟙 U') ⁻¹ᵁ cd.ch.W_K1 from inf_le_left) x hW'_l
        have h1' := congrArg (evalAtComplexPoint ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left hW'_l) hsec_eq
        rw [map_mul] at h1'
        change ofSection (act.appLE cd.ch.W_K1 W' inf_le_right (cd.ch.π_K1 Q)) (.of ℂ) _ *
            ofSection (U'.presheaf.map (homOfLE (show W' ≤ cd.ch.W_K1 from inf_le_left)).op (cd.ch.π_K1 Q₂)) (.of ℂ) _ =
          ofSection (U'.presheaf.map (homOfLE (show W' ≤ cd.ch.W_K1 from inf_le_left)).op (cd.ch.π_K1 Q₁)) (.of ℂ) _ at h1'
        rwa [ofSection_appLE act inf_le_right _ hW'_l, hres_ev, hres_ev] at h1'
      dsimp only
      rw [hNσ_ev, (cd.hfP_eval Q₂ τ h1).2, (cd.hfP_eval Q₁ τ h1).2]
      linear_combination (fDσ τ * cd.fP_den Q₂ τ * cd.fP_den Q₁ τ) * hmul_ev
    have hdiff0 : diffS = 0 := formalQSeries_eq_zero_of_analytic_nhd ιℂ.injective hdiff_c hdiff_a hdiff_ev
    have hrat_fq : mapFracFormalQSeries cp.M_big σ.toRingHom.injective (cd.qExp (U'.germToFunctionField cd.ch.W_K1 (cd.ch.π_K1 Q))) =
        cd.qExp (U'.germToFunctionField cd.ch.W_K1 (cd.ch.π_K1 Q₁)) / cd.qExp (U'.germToFunctionField cd.ch.W_K1 (cd.ch.π_K1 Q₂)) := by
      rw [cd.hqExp_poly Q, cd.hqExp_poly Q₁, cd.hqExp_poly Q₂, map_div₀, mapFracFormalQSeries_algebraMap,
        mapFracFormalQSeries_algebraMap]
      have hdσ : algebraMap Q_D FQ_D (TateCuspData.mapFormalQSeries σ.toRingHom (cd.P_den Q)) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective Q_D FQ_D)).mpr fun h0 ↦ cd.hP_den_ne0 Q
          (FormalQSeries.ext (funext fun ν ↦ σ.injective ((congrArg (fun q : Q_D ↦ q.coeff ν) h0).trans (map_zero σ).symm)))
      have hd1 : algebraMap Q_D FQ_D (cd.P_den Q₁) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective Q_D FQ_D)).mpr (cd.hP_den_ne0 Q₁)
      have hd2 : algebraMap Q_D FQ_D (cd.P_den Q₂) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective Q_D FQ_D)).mpr (cd.hP_den_ne0 Q₂)
      have hn2 : algebraMap Q_D FQ_D (cd.P_num Q₂) ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hb₂ (by
        have hq0 : cd.qExp (U'.germToFunctionField cd.ch.W_K1 (cd.ch.π_K1 Q₂)) = 0 := by rw [cd.hqExp_poly Q₂, h0, zero_div]
        exact U'.germToFunctionField_injective cd.ch.W_K1 (cd.qExp.injective (hq0.trans (map_zero _).symm) |>.trans (map_zero _).symm))
      have hmul0 := congrArg (algebraMap Q_D FQ_D) (sub_eq_zero.mp hdiff0)
      simp only [map_mul] at hmul0
      change algebraMap Q_D FQ_D _ / algebraMap Q_D FQ_D _ =
        (algebraMap Q_D FQ_D _ / algebraMap Q_D FQ_D _) / (algebraMap Q_D FQ_D _ / algebraMap Q_D FQ_D _)
      rw [div_div_div_eq, div_eq_div_iff hdσ (mul_ne_zero hd1 hn2)]; linear_combination hmul0
    change mapFracFormalQSeries cp.M_big σ.toRingHom.injective (cd.qExp (U'.germToFunctionField cd.ch.W_K1 (cd.ch.π_K1 Q))) =
      cd.qExp (orbitK1ScaleAut M 𝔫 c₀ a_σ (U'.germToFunctionField cd.ch.W_K1 (cd.ch.π_K1 Q)))
    rw [hrat_fq, ← map_div₀ cd.qExp]; exact congrArg cd.qExp hrat
  -- 2. `hqExp_unit`
  have hqExp_unit (u : (𝓞 F)ˣ) (hu : (u : 𝓞 F) - 1 ∈ Ideal.span {(cp.C_unit : 𝓞 F)}) :
      ∀ x : U'.functionField, smulUnitFrac cp.M_big (u ^ 2) (unitSq_mem_totallyPositive u) (cd.qExp x) = cd.qExp x := by
    let uF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom u
    let hu2 := unitSq_mem_totallyPositive u
    refine RingHom.congr_fun (IsFractionRing.ringHom_ext (A := Γ(U', cd.ch.W_K1))
      (f1 := (smulUnitFrac cp.M_big (u ^ 2) hu2).comp cd.qExp) (f2 := cd.qExp) fun b ↦ ?_)
    obtain ⟨Q, rfl⟩ := cd.ch.hπ_K1_surj b
    let diffU : Q_D := FormalQSeries.smulUnit (u ^ 2) hu2 (cd.P_num Q) * cd.P_den Q -
      FormalQSeries.smulUnit (u ^ 2) hu2 (cd.P_den Q) * cd.P_num Q
    have hsm_fn (τ : HilbertHalfSpace F) :
        diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 • τ = diagGLF (uF ^ 2) 1 • τ := by
      rw [map_pow]
    have hN_c : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ (FormalQSeries.smulUnit (u ^ 2) hu2 (cd.P_num Q)))
        (fun τ ↦ cd.fP_num Q (diagGLF (uF ^ 2) 1 • τ)) := by
      rw [mapFormalQSeries_smulUnit]; simpa only [hsm_fn] using isConvergentQSeries_smulUnit hu2 (cd.hfP_conv Q).1
    have hD_c : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ (FormalQSeries.smulUnit (u ^ 2) hu2 (cd.P_den Q)))
        (fun τ ↦ cd.fP_den Q (diagGLF (uF ^ 2) 1 • τ)) := by
      rw [mapFormalQSeries_smulUnit]; simpa only [hsm_fn] using isConvergentQSeries_smulUnit hu2 (cd.hfP_conv Q).2
    have hdiag_pos : diagGLF (uF ^ 2) 1 ∈ GL2Plus F := by
      rw [mem_GL2Plus_iff]; simpa [diagGLF, Matrix.det_fin_two, uF] using NumberField.mem_totallyPositiveIntegerUnits.mp hu2
    have han_comp {f : HilbertHalfSpace F → ℂ}
        (hf : AnalyticOnNhd ℂ (fun z ↦ f (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F)) :
        AnalyticOnNhd ℂ (fun z ↦ f (diagGLF (uF ^ 2) 1 • fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) := by
      intro z₀ hz₀
      let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
        fun z w ↦ ((diagGLF (uF ^ 2) 1 • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
      refine ((hf (mob z₀) (fun w ↦ ((diagGLF (uF ^ 2) 1 • fun v ↦ UpperHalfPlane.ofComplex (z₀ v)) w).im_pos)).comp
        (analyticAt_gl2Plus_mobius hdiag_pos hz₀)).congr (Filter.Eventually.of_forall fun z ↦ ?_)
      simp only [Function.comp_apply]; congr 1
      exact funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos
        ((diagGLF (uF ^ 2) 1 • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos
    have hdiff_c : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ diffU)
        (fun τ ↦ cd.fP_num Q (diagGLF (uF ^ 2) 1 • τ) * cd.fP_den Q τ -
          cd.fP_den Q (diagGLF (uF ^ 2) 1 • τ) * cd.fP_num Q τ) := by
      dsimp only [diffU]; simp only [map_sub, map_mul]
      exact (hasSum_formalQSeries_mul hN_c (cd.hfP_conv Q).2).sub (hasSum_formalQSeries_mul hD_c (cd.hfP_conv Q).1)
    have hdiff_a : AnalyticOnNhd ℂ (fun z ↦
        let τ := fun w ↦ UpperHalfPlane.ofComplex (z w)
        cd.fP_num Q (diagGLF (uF ^ 2) 1 • τ) * cd.fP_den Q τ -
          cd.fP_den Q (diagGLF (uF ^ 2) 1 • τ) * cd.fP_num Q τ) (halfSpaceSet F) :=
      fun z₀ hz₀ ↦ ((han_comp (cd.hfP_an Q).1 z₀ hz₀).mul ((cd.hfP_an Q).2 z₀ hz₀)).sub
        ((han_comp (cd.hfP_an Q).2 z₀ hz₀).mul ((cd.hfP_an Q).1 z₀ hz₀))
    have hdiff_ev : ∀ᶠ z in 𝓝 (fun w ↦ (τ_g w : ℂ)),
        let τ := fun w ↦ UpperHalfPlane.ofComplex (z w)
        cd.fP_num Q (diagGLF (uF ^ 2) 1 • τ) * cd.fP_den Q τ -
          cd.fP_den Q (diagGLF (uF ^ 2) 1 • τ) * cd.fP_num Q τ = 0 := by
      filter_upwards [cd.hW_nhd_g τ_g (hgtg ▸ cd.ch.hW_K1_pt)] with z h1
      set τ := fun w ↦ UpperHalfPlane.ofComplex (z w)
      have hfib (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := cp.hunit_inv j u hu τ
      have h1' : LandsIn (((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left ≫
          (orbitK1ScaleAct M 𝔫 c₀ 1).asIso.hom) cd.ch.W_K1 := by
        rwa [show (orbitK1ScaleAct M 𝔫 c₀ 1).asIso.hom = 𝟙 _ from by rw [map_one]; rfl, Category.comp_id]
      obtain ⟨huab1, htors1⟩ := (cd.ch.hW_K1_iff_scale 1 (g • τ)).mp h1'
      have hη_eq (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
          (M.X (orbitClass 𝔫 c₀ j.2)).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • (g • (diagGLF (uF ^ 2) 1 • τ))) =
            (M.X (orbitClass 𝔫 c₀ j.2)).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • (g • τ)) := by
        rw [← gl2_mul_smul, ← gl2_mul_smul, ← gl2_mul_smul]
        exact (hfib j).1
      have hpt_eq (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t' : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ j.2)) :
          rmTorsionComplexPt M 𝔫 (orbitClass 𝔫 c₀ j.2) (muTorsToTorsIdx P 𝔫 _ t')
              (orbitElem M 𝔫 c₀ j.1 j.2 • (g • (diagGLF (uF ^ 2) 1 • τ))) =
            rmTorsionComplexPt M 𝔫 (orbitClass 𝔫 c₀ j.2) (muTorsToTorsIdx P 𝔫 _ t')
              (orbitElem M 𝔫 c₀ j.1 j.2 • (g • τ)) := by
        rw [← gl2_mul_smul, ← gl2_mul_smul, ← gl2_mul_smul]
        exact (hfib j).2 t'
      have hlands2 : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • (diagGLF (uF ^ 2) 1 • τ))).left cd.ch.W_K1 := by
        have hone : (orbitK1ScaleAct M 𝔫 c₀ 1).asIso.hom = 𝟙 _ := by rw [map_one]; rfl
        rw [← Category.comp_id ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point _).left, ← hone, cd.ch.hW_K1_iff_scale 1]
        refine ⟨fun j ↦ (hη_eq j).symm ▸ huab1 j, fun j t ↦ ?_⟩
        let t' := muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 1)) t
        exact (torsRatio_eq_of_pt_eq M 𝔫 _ (cd.ch.tors j t) t' (hη_eq j).symm (hpt_eq j t').symm (huab1 j) (htors1 j t)).1
      have hval_eq : ofSection (cd.ch.π_K1 Q) (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • (diagGLF (uF ^ 2) 1 • τ))).left =
          ofSection (cd.ch.π_K1 Q) (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left := by
        rw [cd.ch.hπ_K1_eval_one _ hlands2 Q, cd.ch.hπ_K1_eval_one _ h1 Q]
        congr 1; funext idx; cases idx with
        | ab j fg => exact (orbitAbRatio_eq_of_etaU_eq M _ (cd.ch.uab j) (hη_eq j) ((hη_eq j).symm ▸ huab1 j)).1 fg
        | abInv j => exact congrArg Inv.inv (orbitAbRatio_eq_of_etaU_eq M _ (cd.ch.uab j) (hη_eq j) ((hη_eq j).symm ▸ huab1 j)).2
        | tors j t s =>
          let t' := muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 1)) t
          exact ((torsRatio_eq_of_pt_eq M 𝔫 _ (cd.ch.tors j t) t' (hη_eq j).symm (hpt_eq j t').symm (huab1 j) (htors1 j t)).2 s).symm
      dsimp only
      rw [(cd.hfP_eval Q (diagGLF (uF ^ 2) 1 • τ) hlands2).2, (cd.hfP_eval Q τ h1).2, hval_eq]; ring
    have hdiff0 := formalQSeries_eq_zero_of_analytic_nhd ιℂ.injective hdiff_c hdiff_a hdiff_ev
    change smulUnitFrac cp.M_big (u ^ 2) hu2 (cd.qExp (U'.germToFunctionField cd.ch.W_K1 (cd.ch.π_K1 Q))) =
      cd.qExp (U'.germToFunctionField cd.ch.W_K1 (cd.ch.π_K1 Q))
    rw [cd.hqExp_poly Q, map_div₀, smulUnitFrac_algebraMap, smulUnitFrac_algebraMap]
    have hd1 : algebraMap Q_D FQ_D (cd.P_den Q) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective Q_D FQ_D)).mpr (cd.hP_den_ne0 Q)
    have hd2 : algebraMap Q_D FQ_D (FormalQSeries.smulUnit (u ^ 2) hu2 (cd.P_den Q)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Q_D FQ_D)).mpr
        ((map_ne_zero_iff _ (smulUnit_injective cp.M_big (u ^ 2) hu2)).mpr (cd.hP_den_ne0 Q))
    have hmul0 := congrArg (algebraMap Q_D FQ_D) (sub_eq_zero.mp hdiff0)
    simp only [map_mul] at hmul0
    change algebraMap Q_D FQ_D _ / algebraMap Q_D FQ_D _ = algebraMap Q_D FQ_D _ / algebraMap Q_D FQ_D _
    rw [div_eq_div_iff hd2 hd1]; exact hmul0.trans (mul_comm _ _)
  exact ⟨⟨cd.ch, cd.qExp, cd.hqExp_const, cd.hqExp_eval_W, cd.hqExp_int, hqExp_gal, hqExp_unit⟩⟩

end OrbitK1QExp

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
