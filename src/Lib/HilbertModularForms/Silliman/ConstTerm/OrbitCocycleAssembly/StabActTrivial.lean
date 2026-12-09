module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GeneralSiegelPkgAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.BorelQExpAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.StabNormalize
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GenChartLift
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ChartQExpInj
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.GammaCoreIdeal
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Group
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Triviality of `pkg.Γ_stab` Action and Normalizer Closure

Proves:
1. `orbitK1ActOver_eq_id_of_mem_stab`, `yOrbActμ_eq_one_of_mem_stab`,
   `yOrbUnrAct_eq_one_of_mem_stab`: any `β ∈ diamondOrbitSubgroup P 𝔫 c₀` with
   `C.g_q⁻¹ * β * C.g_q ∈ pkg.Γ_stab` acts trivially on `orbitK1Scheme`, `yOrbμ`, and `yOrbUnr`.
2. `conj_mem_Γ_stab`: `C.g_q⁻¹ * (diamondOrbitSubgroup P 𝔫 c₀) * C.g_q` normalizes `pkg.Γ_stab`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Over TauCeti
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge New New.PointFn
open scoped Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly

section StabTriv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private theorem isSeparated_orbitTorsionTarget (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (k : OrbitTorsIdx M 𝔫 c₀) :
    IsSeparated (orbitTorsionTarget M 𝔫 c₀ k).hom := by
  rcases k with j | ⟨j, _⟩
  · have : IsProper (M.C (orbitClass 𝔫 c₀ j.2)).scheme.hom :=
      (rmLevelClosure_proper_and_noetherian _ _ _ _ _ _ _ _).1
    exact MorphismProperty.comp_mem @IsSeparated _ _ inferInstance inferInstance
  · have : IsProper (M.C (orbitClass 𝔫 c₀ j.2)).scheme.hom :=
      (rmLevelClosure_proper_and_noetherian _ _ _ _ _ _ _ _).1
    have : IsFinite (rmMTorsion (M.X (orbitClass 𝔫 c₀ j.2)) (torsNorm_ne_zero 𝔫)).structureMap :=
      (rmMTorsion _ _).finite
    exact MorphismProperty.comp_mem @IsSeparated _ _ inferInstance
      (MorphismProperty.comp_mem @IsSeparated _ _ inferInstance inferInstance)

private theorem isSeparated_orbitK1Target (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) (k : OrbitK1Idx M 𝔫 c₀ T) :
    IsSeparated (orbitK1Target M 𝔫 c₀ T k).hom := by
  rcases k with j | ⟨j, t⟩
  · exact isSeparated_orbitTorsionTarget M 𝔫 c₀ (Sum.inl j)
  · exact isSeparated_orbitTorsionTarget M 𝔫 c₀ (Sum.inr ⟨j, t.1⟩)

/-- Any `β ∈ diamondOrbitSubgroup P 𝔫 c₀` with `C.g_q⁻¹ * β * C.g_q ∈ pkg.Γ_stab` acts as the
identity on `orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)`. -/
theorem orbitK1ActOver_eq_id_of_mem_stab (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {o : OrbitIndex 𝔫}
    {D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)}
    {C : GenOrbitChartCompat U 𝔫 o D} {φ : FracHomℂ U.S.OUnr} (hφ : ExtendsιO U φ)
    (pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ)
    (β : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 o))
    (hα : C.g_q⁻¹ * (β : GL (Fin 2) F) * C.g_q ∈ pkg.Γ_stab) :
    orbitK1ActOver U.G 𝔫 (orbitBaseClass 𝔫 o) (muLine P 𝔫) (QuotientGroup.mk β) = 𝟙 _ := by
  classical
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
  let _ : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
  let _ : IsDomain (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) := pkg.hdom
  let _ : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
  let c₀ := orbitBaseClass 𝔫 o
  let _ : AlgebraicGeometry.IsIntegral (orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
  have hφ' : (complexOUnrHom U φ).comp U.S.toUnr = U.G.ιO := (extendsιO_iff U φ).mp hφ
  let α : GL (Fin 2) F := C.g_q⁻¹ * (β : GL (Fin 2) F) * C.g_q
  have hα_pos : α ∈ GL2Plus F := mul_mem (mul_mem ((GL2Plus F).inv_mem C.hg_pos) β.2.1) C.hg_pos
  let ch := C.td.qd.ch
  obtain ⟨M_core, -, hcore⟩ := exists_gammaCore_ideal U 𝔫 c₀ c₀
    (fun k ↦ E12 (C.cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * C.g_q))
    (fun k ↦ (C.cp.hγ'_pu k).1) 1
  obtain ⟨mf⟩ := exists_orbitK1ModFormData hg U 𝔫 c₀ ch C.cp M_core c₀ hcore
  have hΔ_ne : pkg.S.Δ ≠ 0 := by
    obtain ⟨P_c⟩ := exists_primitiveConductorData pkg.S.ι_poly pkg.S.hι_inj pkg.S.hfin_poly
    obtain ⟨z₁, hz₁, -, -⟩ := pkg.S.exists_nonvanish_of_poly P_c (isHolomorphic_const 1)
      (fun h0 ↦ one_ne_zero (congrFun h0 default)) pkg.S.hG₀_ne
    exact fun h0 ↦ hz₁ (congrFun h0 z₁)
  have hmf_inv (idx : OrbitK1GenIdx U.G 𝔫 c₀) (z : HilbertHalfSpace F) :
      mf.numFn idx (α • z) * mf.denFn idx z = mf.numFn idx z * mf.denFn idx (α • z) := by
    obtain ⟨b_n, b_d, hbd_ne, hcl⟩ := gen_orbitK1Gen_exists_b_num_den U 𝔫 o D C mf φ hφ' idx
    obtain ⟨N_n, D_n, fN_n, fD_n, -, hcNn, hcDn, hq_n, hfDn_ne, hfNn_eq⟩ := pkg.hqExp_cleared b_n
    obtain ⟨N_d, D_d, fN_d, fD_d, hDd_ne, hcNd, hcDd, hq_d, hfDd_ne, hfNd_eq⟩ := pkg.hqExp_cleared b_d
    let denS := formalQSeriesOfLe C.hM_le ℂ (mf.denS idx)
    let numS := formalQSeriesOfLe C.hM_le ℂ (mf.numS idx)
    have hS_eq : D_d * N_n * denS = D_n * N_d * numS := by
      rw [← hq_n, ← hq_d]
      calc D_d * (D_n * (chartQExpℂ D φ b_n).1.1) * denS
          = D_d * D_n * ((chartQExpℂ D φ b_n).1.1 * denS) := by ring
        _ = D_d * D_n * ((chartQExpℂ D φ b_d).1.1 * numS) := by rw [hcl]
        _ = D_n * (D_d * (chartQExpℂ D φ b_d).1.1) * numS := by ring
    have hcL := hasSum_formalQSeries_mul (hasSum_formalQSeries_mul hcDd hcNn)
      (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe C.hM_le (mf.hden_conv idx))
    have hcR := hasSum_formalQSeries_mul (hasSum_formalQSeries_mul hcDn hcNd)
      (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe C.hM_le (mf.hnum_conv idx))
    have hrel (w : HilbertHalfSpace F) (hw : pkg.S.Δ w ≠ 0) :
        pkg.S.η w b_n * mf.denFn idx w = pkg.S.η w b_d * mf.numFn idx w := by
      have hw_eq : fD_d w * fN_n w * mf.denFn idx w = fD_n w * fN_d w * mf.numFn idx w :=
        (hcL w).2.unique (hS_eq.symm ▸ (hcR w).2)
      rw [hfNn_eq w hw, hfNd_eq w hw] at hw_eq
      exact mul_left_cancel₀ (mul_ne_zero (hfDd_ne w hw) (hfDn_ne w hw)) (by linear_combination hw_eq)
    let Φ (w : HilbertHalfSpace F) : ℂ :=
      mf.numFn idx (α • w) * mf.denFn idx w - mf.numFn idx w * mf.denFn idx (α • w)
    have hΦ_hol : IsHolomorphic Φ :=
      ((isHolomorphic_comp_smul hα_pos (mf.hnum_mod idx).1).mul (mf.hden_mod idx).1).sub
        ((mf.hnum_mod idx).1.mul (isHolomorphic_comp_smul hα_pos (mf.hden_mod idx).1))
    have hfNd_hol : IsHolomorphic fN_d := isHolomorphic_of_isConvergentQSeries hcNd
    have hqbd_ne : (chartQExpℂ D φ b_d).1.1 ≠ 0 := fun h0 ↦
      hbd_ne (chartQExpℂ_injective D φ D.genericChartHom_injective
        ((Subtype.ext (Subtype.ext h0)).trans (map_zero (chartQExpℂ D φ)).symm))
    have hfNd_ne : fN_d ≠ 0 :=
      fn_ne_zero_of_series_ne_zero hcNd (hq_d ▸ mul_ne_zero hDd_ne hqbd_ne)
    have hzero (w : HilbertHalfSpace F) : pkg.S.Δ w * (fN_d w * Φ w) = 0 := by
      by_cases hw : pkg.S.Δ w = 0
      · rw [hw, zero_mul]
      · obtain ⟨hw', hηw⟩ := pkg.hη_inv α hα w hw
        have hr1 := hrel w hw
        have hr2 := hrel (α • w) hw'
        rw [hηw] at hr2
        have hηΦ : pkg.S.η w b_d * Φ w = 0 := by
          dsimp only [Φ]; linear_combination mf.denFn idx (α • w) * hr1 - mf.denFn idx w * hr2
        rw [hfNd_eq w hw, mul_assoc, hηΦ, mul_zero, mul_zero]
    have h1 : (fun w ↦ fN_d w * Φ w) = 0 :=
      (mul_eq_zero_of_isHolomorphic pkg.S.hΔ.1 (hfNd_hol.mul hΦ_hol) hzero).resolve_left hΔ_ne
    have h2 : Φ = 0 :=
      (mul_eq_zero_of_isHolomorphic hfNd_hol hΦ_hol (congrFun h1)).resolve_left hfNd_ne
    exact sub_eq_zero.mp (congrFun h2 z)
  let h : OrbitG0 U.G 𝔫 c₀ := QuotientGroup.mk β
  let U' := orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
  let σ := (orbitK1Act U.G 𝔫 c₀ (muLine P 𝔫) h).asIso
  let z₀ : HilbertHalfSpace F := C.g_q⁻¹ • ch.τ₀
  have hz0 : C.g_q • z₀ = ch.τ₀ := by dsimp only [z₀]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
  have hαz0 : C.g_q • (α • z₀) = (β : GL (Fin 2) F) • ch.τ₀ := by
    dsimp only [α, z₀]; simp only [← gl2_mul_smul]; congr 1; group
  have hpt_act : ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point ch.τ₀).left ≫ σ.hom =
      ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point ((β : GL (Fin 2) F) • ch.τ₀)).left := by
    change ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point ch.τ₀ ≫
      orbitK1ActOver U.G 𝔫 c₀ (muLine P 𝔫) h).left = _
    rw [orbitK1ActOver_point,
      orbitK1Closure_point_eq_of_mk_eq U.G 𝔫 c₀ (mk_orbitG0Rep U.G 𝔫 c₀ h) ch.τ₀]
  have hgen_mem : genericPoint U' ∈ ch.W_K1 := by
    have hm : ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point ch.τ₀).left (closedPoint ℂ) ∈ ch.W_K1 :=
      ch.hW_K1_pt trivial
    rwa [ch.hτ₀_gen] at hm
  have hL_β : LandsIn ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point
      ((β : GL (Fin 2) F) • ch.τ₀)).left ch.W_K1 := by
    intro x _
    change ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point ((β : GL (Fin 2) F) • ch.τ₀)).left x ∈ ch.W_K1
    have hx : x = (closedPoint ℂ : PrimeSpectrum ℂ) := Subsingleton.elim (α := PrimeSpectrum ℂ) x _
    rw [hx, ← hpt_act]
    change σ.hom (((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point ch.τ₀).left (closedPoint ℂ)) ∈ ch.W_K1
    rw [ch.hτ₀_gen]
    exact (genericPoint_specializes (σ.inv (genericPoint U'))).mem_open
      (σ.hom ⁻¹ᵁ ch.W_K1).isOpen (by
        change (σ.inv ≫ σ.hom) (genericPoint U') ∈ ch.W_K1
        simpa [σ.inv_hom_id] using hgen_mem)
  have hone : (orbitK1ScaleAct U.G 𝔫 c₀ 1).asIso.hom = 𝟙 _ := by rw [map_one]; rfl
  have hval_eq (idx : OrbitK1GenIdx U.G 𝔫 c₀) :
      orbitK1GenVal U.G 𝔫 c₀ ch.uab ch.tors 1 ((β : GL (Fin 2) F) • ch.τ₀) idx =
        orbitK1GenVal U.G 𝔫 c₀ ch.uab ch.tors 1 ch.τ₀ idx := by
    have he1 := mf.heval idx (α • z₀) (by rwa [hαz0])
    have he2 := mf.heval idx z₀ (by rw [hz0]; exact ch.hW_K1_pt)
    rw [hαz0] at he1; rw [hz0] at he2
    have hm := hmf_inv idx z₀
    rw [he1.2, he2.2] at hm
    exact mul_left_cancel₀ (mul_ne_zero he1.1 he2.1) (by linear_combination hm)
  have hpt_eq : ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point ch.τ₀).left ≫ σ.hom =
      ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point ch.τ₀).left := by
    rw [hpt_act]
    refine point_eq_of_ofSection_eq ch.hW_K1_aff hL_β ch.hW_K1_pt fun s ↦ ?_
    obtain ⟨Q, rfl⟩ := ch.hπ_K1_surj s
    have hs1 := ch.hπ_K1_eval_scale 1 ((β : GL (Fin 2) F) • ch.τ₀)
      (by rwa [hone, Category.comp_id]) Q
    have hs2 := ch.hπ_K1_eval_scale 1 ch.τ₀ (by rw [hone, Category.comp_id]; exact ch.hW_K1_pt) Q
    rw [hone, Category.comp_id] at hs1 hs2
    rw [hs1, hs2, funext hval_eq]
  have hdom_pt : IsDominant ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point ch.τ₀).left :=
    ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset
      (closure_mono (Set.singleton_subset_iff.mpr ⟨closedPoint ℂ, ch.hτ₀_gen⟩))
      (genericPoint_spec (α := U')))⟩
  refine (orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).hom_ext fun k ↦ OverMorphism.ext ?_
  have _ : IsSeparated (orbitK1Target U.G 𝔫 c₀ (muLine P 𝔫) k).hom :=
    isSeparated_orbitK1Target U.G 𝔫 c₀ (muLine P 𝔫) k
  refine ext_of_isDominant_of_isSeparated (orbitK1Target U.G 𝔫 c₀ (muLine P 𝔫) k).hom ?_
    ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point ch.τ₀).left ?_
  · exact (Over.w (orbitK1ActOver U.G 𝔫 c₀ (muLine P 𝔫) h ≫
      (orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).proj k)).trans
      (Over.w (𝟙 _ ≫ (orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).proj k)).symm
  · change ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point ch.τ₀).left ≫
        (σ.hom ≫ ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).proj k).left) =
      ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point ch.τ₀).left ≫
        (𝟙 _ ≫ ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).proj k).left)
    rw [← Category.assoc, hpt_eq, Category.id_comp]

/-- If `orbitK1ActOver M 𝔫 c₀ (muLine P 𝔫) h = 𝟙 _`, then `yOrbActμ M 𝔫 c₀ h = 1`. -/
theorem yOrbActμ_eq_one_of_orbitK1ActOver_eq_id (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {h : OrbitG0 M 𝔫 c₀}
    (hh : orbitK1ActOver M 𝔫 c₀ (muLine P 𝔫) h = 𝟙 _) :
    yOrbActμ M 𝔫 c₀ h = 1 := by
  let _ : IsDomain M.OGlob := M.isDomain_OGlob
  let _ : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let _ : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let _ : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let _ : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  have hK1_id : ∀ x : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField,
      orbitK1G0Aut M 𝔫 c₀ h x = x := fun x ↦ by
    change (dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h).asIso.hom).hom x = x
    have hhom : (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h).asIso.hom = 𝟙 _ := congrArg Over.Hom.left hh
    rw [dominantFunctionFieldMap_congr' hhom, dominantFunctionFieldMap_id]; rfl
  have hcomp_id : ∀ z : OrbitCompositumRing M 𝔫 c₀, orbitCompositumG0Aut M 𝔫 c₀ h z = z := by
    intro z; induction z using TensorProduct.inductionOn with
    | add a b iha ihb => rw [map_add, iha, ihb]
    | tmul a b =>
      change orbitK1G0Aut M 𝔫 c₀ h a ⊗ₜ[M.KGlob] b = a ⊗ₜ[M.KGlob] b
      rw [hK1_id a]
  have htw_id : ∀ x : OrbitTwistedField M 𝔫 c₀, orbitTwistedFieldAct M 𝔫 c₀ h x = x :=
    fun x ↦ OrbitTwistedField.ext (hcomp_id x.val.1)
  let Y := yOrbμ M 𝔫 c₀
  let _ : AlgebraicGeometry.IsIntegral Y := isIntegral_yOrbμ M 𝔫 c₀
  let _ : IsDominant (yOrbToBaseμ M 𝔫 c₀) := isDominant_yOrbToBaseμ M 𝔫 c₀
  let _ : Algebra (orbitBaseScheme M 𝔫 c₀).functionField (OrbitTwistedField M 𝔫 c₀) :=
    (kZToTwistedField M 𝔫 c₀).toAlgebra
  let _ : Algebra (orbitBaseScheme M 𝔫 c₀).functionField (yOrbμ M 𝔫 c₀).functionField :=
    (dominantFunctionFieldMap (yOrbToBaseμ M 𝔫 c₀)).hom.toAlgebra
  let _ : IsProper (yOrbBaseμ M 𝔫 c₀) := isProper_yOrbBaseμ M 𝔫 c₀
  let _ : IsDominant (Y.fromSpecStalk (genericPoint Y)) := isDominant_fromSpecStalk_genericPoint
  let σ : Y ⟶ Y := (yOrbActμ M 𝔫 c₀ h).asIso.hom
  have hff : dominantFunctionFieldMap σ = 𝟙 _ := by
    ext x
    apply (yOrbμFunctionFieldEquiv M 𝔫 c₀).injective
    exact (yOrbμFunctionFieldEquiv_act M 𝔫 c₀ h x).trans (htw_id _)
  have hsp : Y.fromSpecStalk (genericPoint Y) ≫ σ = Y.fromSpecStalk (genericPoint Y) ≫ 𝟙 Y := by
    rw [Category.comp_id, ← specMap_dominantFunctionFieldMap_comp_fromSpecStalk σ, hff,
      Spec.map_id, Category.id_comp]
  apply Aut.ext; apply Iso.ext
  exact ext_of_isDominant_of_isSeparated (yOrbBaseμ M 𝔫 c₀)
    ((yOrbActμ_over M 𝔫 c₀ h).trans (Category.id_comp _).symm)
    (Y.fromSpecStalk (genericPoint Y)) hsp

/-- Any `β ∈ diamondOrbitSubgroup P 𝔫 c₀` with `C.g_q⁻¹ * β * C.g_q ∈ pkg.Γ_stab` acts as `1`
on `yOrbμ U.G 𝔫 c₀`. -/
theorem yOrbActμ_eq_one_of_mem_stab (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {o : OrbitIndex 𝔫}
    {D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)}
    {C : GenOrbitChartCompat U 𝔫 o D} {φ : FracHomℂ U.S.OUnr} (hφ : ExtendsιO U φ)
    (pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ)
    (β : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 o))
    (hα : C.g_q⁻¹ * (β : GL (Fin 2) F) * C.g_q ∈ pkg.Γ_stab) :
    yOrbActμ U.G 𝔫 (orbitBaseClass 𝔫 o) (QuotientGroup.mk β) = 1 :=
  yOrbActμ_eq_one_of_orbitK1ActOver_eq_id U.G 𝔫 (orbitBaseClass 𝔫 o)
    (orbitK1ActOver_eq_id_of_mem_stab hg hφ pkg β hα)

/-- Any `β ∈ diamondOrbitSubgroup P 𝔫 c₀` with `C.g_q⁻¹ * β * C.g_q ∈ pkg.Γ_stab` acts as `1`
on `yOrbUnr U 𝔫 o`. -/
theorem yOrbUnrAct_eq_one_of_mem_stab (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {o : OrbitIndex 𝔫}
    {D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)}
    {C : GenOrbitChartCompat U 𝔫 o D} {φ : FracHomℂ U.S.OUnr} (hφ : ExtendsιO U φ)
    (pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ)
    (β : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 o))
    (hα : C.g_q⁻¹ * (β : GL (Fin 2) F) * C.g_q ∈ pkg.Γ_stab) :
    yOrbUnrAct U 𝔫 o (QuotientGroup.mk β) = 1 := by
  have hμ := yOrbActμ_eq_one_of_mem_stab hg hφ pkg β hα
  apply Aut.ext; apply Iso.ext
  change (yOrbUnrAct U 𝔫 o (QuotientGroup.mk β)).asIso.hom = 𝟙 _
  refine pullback.hom_ext ?_ ?_
  · have hfst : (yOrbUnrAct U 𝔫 o (QuotientGroup.mk β)).asIso.hom ≫ yOrbUnrToGlobal U 𝔫 o =
        yOrbUnrToGlobal U 𝔫 o ≫
          (yOrbActμ U.G 𝔫 (orbitBaseClass 𝔫 o) (QuotientGroup.mk β)).asIso.hom :=
      pullback.lift_fst _ _ _
    exact hfst.trans (by rw [hμ]; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  · exact (yOrbUnrAct_over U 𝔫 o (QuotientGroup.mk β)).trans (Category.id_comp _).symm

private lemma fixesOrbitMuAt_of_orbitK1_point_eq
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g_q γ : GL (Fin 2) F} {τ : HilbertHalfSpace F}
    (hpt : (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g_q • (γ • τ)) =
      (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g_q • τ)) :
    FixesOrbitMuAt M 𝔫 c₀ g_q γ τ := by
  intro k
  refine ⟨?_, fun t ↦ ?_⟩
  · have h := congrArg (fun f ↦ (f ≫ (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj (Sum.inl k)).left) hpt
    rw [(orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point_comp_proj,
      (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point_comp_proj] at h
    change (M.X (orbitClass 𝔫 c₀ k.2)).ηU (orbitElem M 𝔫 c₀ k.1 k.2 • (g_q • (γ • τ))) =
      (M.X (orbitClass 𝔫 c₀ k.2)).ηU (orbitElem M 𝔫 c₀ k.1 k.2 • (g_q • τ)) at h
    rwa [← gl2_mul_smul (orbitElem M 𝔫 c₀ k.1 k.2) g_q (γ • τ),
      ← gl2_mul_smul (orbitElem M 𝔫 c₀ k.1 k.2) g_q τ] at h
  · let t' : ↥(muLine P 𝔫 (orbitClass 𝔫 c₀ k.2)) := ⟨muTorsToTorsIdx P 𝔫 _ t, t, rfl⟩
    have h := congrArg (fun f ↦
      (f ≫ (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj (Sum.inr ⟨k, t'⟩)).left ≫
        (rmMTorsionι (M.X (orbitClass 𝔫 c₀ k.2)) (torsNorm_ne_zero 𝔫)).left) hpt
    rw [(orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point_comp_proj,
      (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point_comp_proj] at h
    change (rmTorsionComplexPt M 𝔫 _ (muTorsToTorsIdx P 𝔫 _ t) _).left ≫ _ =
      (rmTorsionComplexPt M 𝔫 _ (muTorsToTorsIdx P 𝔫 _ t) _).left ≫ _ at h
    rw [rmTorsionComplexPt_comp_ι, rmTorsionComplexPt_comp_ι,
      expMap_torsIdxRep_muTors, expMap_torsIdxRep_muTors,
      ← gl2_mul_smul (orbitElem M 𝔫 c₀ k.1 k.2) g_q (γ • τ),
      ← gl2_mul_smul (orbitElem M 𝔫 c₀ k.1 k.2) g_q τ] at h
    exact h

/-- `C.g_q⁻¹ * (diamondOrbitSubgroup P 𝔫 c₀) * C.g_q` normalizes `pkg.Γ_stab`. -/
theorem conj_mem_Γ_stab (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {o : OrbitIndex 𝔫}
    {D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)}
    {C : GenOrbitChartCompat U 𝔫 o D} {φ : FracHomℂ U.S.OUnr} (hφ : ExtendsιO U φ)
    (pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ)
    (γ : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 o))
    {α : GL (Fin 2) F} (hα : α ∈ pkg.Γ_stab) :
    (C.g_q⁻¹ * (γ : GL (Fin 2) F) * C.g_q) * α * (C.g_q⁻¹ * (γ : GL (Fin 2) F) * C.g_q)⁻¹ ∈
      pkg.Γ_stab := by
  let c₀ := orbitBaseClass 𝔫 o
  let δ := C.g_q⁻¹ * (γ : GL (Fin 2) F) * C.g_q
  obtain ⟨r, -, -, hβ'_gam, hα'_stab⟩ := normalize_mem_stab pkg hα
  let β' := scalarUnitGL r⁻¹ * (C.g_q * α * C.g_q⁻¹)
  let βs : diamondOrbitSubgroup P 𝔫 c₀ := ⟨β', Gamma_le_diamondOrbitSubgroup P 𝔫 c₀ hβ'_gam⟩
  have hact_β : orbitK1ActOver U.G 𝔫 c₀ (muLine P 𝔫) (QuotientGroup.mk βs) = 𝟙 _ :=
    orbitK1ActOver_eq_id_of_mem_stab hg hφ pkg βs hα'_stab
  have hact_conj : orbitK1ActOver U.G 𝔫 c₀ (muLine P 𝔫) (QuotientGroup.mk (γ * βs * γ⁻¹)) = 𝟙 _ := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      orbitK1ActOver_mul, orbitK1ActOver_mul, hact_β, Category.id_comp,
      ← orbitK1ActOver_mul, mul_inv_cancel, orbitK1ActOver_one]
  refine pkg.hstab_bwd _ ?_ fun τ ↦ ?_
  · change C.g_q * (δ * α * δ⁻¹) * C.g_q⁻¹ ∈ GammaPrincipal P 1 c₀
    have heq : C.g_q * (δ * α * δ⁻¹) * C.g_q⁻¹ =
        (γ : GL (Fin 2) F) * (C.g_q * α * C.g_q⁻¹) * (γ : GL (Fin 2) F)⁻¹ := by
      dsimp only [δ]; group
    rw [heq]
    exact diamondOrbitSubgroup_conj_mem_gammaPrincipal_one P 𝔫 c₀ γ (pkg.hle_one hα)
  · refine fixesOrbitMuAt_of_orbitK1_point_eq U.G 𝔫 c₀ ?_
    have hpt := orbitK1ActOver_point U.G 𝔫 c₀ (muLine P 𝔫)
      (QuotientGroup.mk (γ * βs * γ⁻¹)) (C.g_q • τ)
    rw [hact_conj, Category.comp_id,
      orbitK1Closure_point_eq_of_mk_eq U.G 𝔫 c₀ (mk_orbitG0Rep U.G 𝔫 c₀ _)] at hpt
    have hsm : ((γ * βs * γ⁻¹ : diamondOrbitSubgroup P 𝔫 c₀) : GL (Fin 2) F) • (C.g_q • τ) =
        C.g_q • ((δ * α * δ⁻¹) • τ) := by
      have hmat : ((γ * βs * γ⁻¹ : diamondOrbitSubgroup P 𝔫 c₀) : GL (Fin 2) F) * C.g_q =
          scalarUnitGL r⁻¹ * (C.g_q * (δ * α * δ⁻¹)) := by
        change (γ : GL (Fin 2) F) * (scalarUnitGL r⁻¹ * (C.g_q * α * C.g_q⁻¹)) *
          (γ : GL (Fin 2) F)⁻¹ * C.g_q = _
        dsimp only [δ, scalarUnitGL]
        rw [← mul_assoc (γ : GL (Fin 2) F), ← scalarGLF_mul_comm]
        group
      rw [← gl2_mul_smul, hmat, gl2_mul_smul, scalarUnitGL, scalarGLF_smul, gl2_mul_smul]
    exact hsm ▸ hpt.symm

end StabTriv

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
