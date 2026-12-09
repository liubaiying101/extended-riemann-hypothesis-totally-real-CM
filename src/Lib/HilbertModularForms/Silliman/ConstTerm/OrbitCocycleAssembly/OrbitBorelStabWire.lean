module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.StabBorelAct
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.BorelActCompleted
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.OrbitBorelStabHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.StabCuspSep
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.TightenedOrbitSiegel
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.Main
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.SplitStabArithmetic
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.StabActTrivial
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.StabNormalize
import Lib.HilbertModularForms.Silliman.ConstTerm.PrimeToPDiamond
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Unconditional `OrbitBorelStabData` and `S7TateStabData`

Constructs:
1. `orbitBorelStabData_unconditional`: unconditional `OrbitBorelStabData` on every tightened orbit
   chart `(orbitIn_unconditional P p 𝔫 hg hsqf).chartOrb q` and Siegel bundle
   `(siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q`, for any `φO : OUnr →+* ℂ` extending `ιO`.
2. `s7TateStabData_unconditional`, `hstab_ring_cl_unconditional`, `hstab_ring_gen_unconditional`:
   unconditional stabilizer-ring data and closed/generic-point invariant characterizations via
   `StabilizerCocycle.{mkS7TateStabData, hstab_ring_cl, hstab_ring_gen}`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly

section UnconditionalStab

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Unconditional `OrbitBorelStabData` on every orbit `q : Quotient (cuspDiaSetoid p 𝔫)` for
`orbitIn_unconditional` and `siegelIn_unconditional`. -/
def orbitBorelStabData_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    OrbitBorelStabData (mkTrueSetup P p 𝔫) 𝔫
      (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)
      ((orbitIn_unconditional P p 𝔫 hg hsqf).chartOrb q)
      ((siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q) φO := by
  let U := mkTrueSetup P p 𝔫
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let o := orbIdx (mkPrimeToPCuspPackage p 𝔫) q
  let c₀ := orbitBaseClass 𝔫 o
  let ch := splitChoice_unconditional P p 𝔫 q
  let I_raw := rawSplitOrbitIn P p 𝔫 hg
  let I' := orbitIn_unconditional P p 𝔫 hg hsqf
  let D := I_raw.chartOrb q
  let D' := I'.chartOrb q
  let B := (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q
  let C := rawCompat_unconditional P p 𝔫 hg q
  let C' := compat_unconditional P p 𝔫 hg hsqf q
  let pkg := siegelPkg_unconditional P p 𝔫 hg q
  let sp := tightenSpec_unconditional P p 𝔫 hg hsqf q
  let E := exactCuspStab_unconditional P p 𝔫 hg hsqf q
  have hφ := siegelPhi_extendsιO P p 𝔫
  have haug_D' : CuspChartAugLocus D' :=
    fun Q hQ hQc ↦ I'.haug_locus q D'.section_ D'.section_closedPoint (I'.hsec_cusp q) Q hQ
      (hQc.trans (ker_sectionCompletedEvalHom_self D').symm)
  have hU_grp_tp : gammaDiagUnitGroup P 𝔫 c₀ C.g_q ≤
      NumberField.totallyPositiveIntegerUnits (K := F) := by
    rintro _ ⟨a, d, rfl, hgam⟩
    refine unit_ratio_mem_tp ?_
    have hpos := mul_mem (mul_mem ((GL2Plus F).inv_mem C.hg_pos) hgam.1) C.hg_pos
    rwa [show C.g_q⁻¹ * (C.g_q * diagUnitGL a d * C.g_q⁻¹) * C.g_q = diagUnitGL a d by group] at hpos
  have hfix_of_borel : ∀ {γ : diamondOrbitSubgroup P 𝔫 c₀} {b : GL (Fin 2) F},
      b ∈ BorelPlus F → (γ : GL (Fin 2) F) * C.g_q = C.g_q * b →
      D'.section_ ≫ (yOrbUnrAct U 𝔫 o (QuotientGroup.mk γ)).asIso.hom = D'.section_ :=
    fun hb hγg ↦ chartOrbOfChoice_section_comp_act_eq_of_borel U hg 𝔫 ch hb hγg
  refine
    { U_grp := gammaDiagUnitGroup P 𝔫 c₀ C.g_q
      hU_le := by
        intro u hu
        obtain ⟨α, hα, hα10, hrat⟩ := hu
        obtain ⟨v, hv_rat, hdiag⟩ := split_upper_tri_mem_stab hsqf pkg hα hα10
        have huv : u = v ^ 2 := Units.ext <| IsFractionRing.injective (𝓞 F) F <| by
          simpa [Units.val_pow_eq_pow_val, map_pow] using hrat.symm.trans hv_rat
        obtain ⟨r, -, -, hgam, -⟩ := normalize_mem_stab pkg hdiag
        refine ⟨r⁻¹ * v, r⁻¹ * v⁻¹, by
          rw [huv, sq, mul_inv_rev, inv_inv]
          calc v * v = (r⁻¹ * r) * (v * v) := by rw [inv_mul_cancel, one_mul]
            _ = r⁻¹ * v * (v * r) := by ac_rfl, ?_⟩
        have hmat : scalarUnitGL r⁻¹ * (C.g_q * diagUnitGL v v⁻¹ * C.g_q⁻¹) =
            C.g_q * diagUnitGL (r⁻¹ * v) (r⁻¹ * v⁻¹) * C.g_q⁻¹ := by
          rw [← scalarUnitGL_mul_diagUnitGL]
          dsimp only [scalarUnitGL]
          let rF := Units.map (algebraMap (𝓞 F) F).toMonoidHom r⁻¹
          calc scalarGLF rF * (C.g_q * diagUnitGL v v⁻¹ * C.g_q⁻¹)
              = (scalarGLF rF * C.g_q) * diagUnitGL v v⁻¹ * C.g_q⁻¹ := by group
            _ = (C.g_q * scalarGLF rF) * diagUnitGL v v⁻¹ * C.g_q⁻¹ := by rw [scalarGLF_mul_comm]
            _ = C.g_q * (scalarGLF rF * diagUnitGL v v⁻¹) * C.g_q⁻¹ := by group
        exact hmat ▸ hgam
      hU_grp := hU_grp_tp
      hUL_big := by
        rintro _ ⟨a, d, rfl, hgam⟩ ν ⟨hνM, hνt⟩
        refine ⟨unit_mul_mem_fracIdeal (a * d⁻¹) D.M_hi ν hνM, fun α hα h10 h00 ↦ ?_⟩
        let γd : diamondOrbitSubgroup P 𝔫 c₀ :=
          ⟨C.g_q * diagUnitGL a d * C.g_q⁻¹, Gamma_le_diamondOrbitSubgroup P 𝔫 c₀ hgam⟩
        have hδ_eq : C.g_q⁻¹ * (γd : GL (Fin 2) F) * C.g_q = diagUnitGL a d := by
          change C.g_q⁻¹ * (C.g_q * diagUnitGL a d * C.g_q⁻¹) * C.g_q = _; group
        let α' := diagUnitGL a d * α * (diagUnitGL a d)⁻¹
        have hα' : α' ∈ pkg.Γ_stab := by
          have hc := conj_mem_Γ_stab hg hφ pkg γd hα
          rwa [hδ_eq] at hc
        have h10' : (α' : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
          dsimp only [α']; rw [← diagUnitGL_inv]
          simp [diagUnitGL, diagGLF, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h10]
        have h00' : (α' : Matrix (Fin 2) (Fin 2) F) 0 0 = (α : Matrix (Fin 2) (Fin 2) F) 0 0 := by
          dsimp only [α']; rw [← diagUnitGL_inv]
          simp only [diagUnitGL, diagGLF, unitToF, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
          simp [mul_right_comm _ _ (algebraMap (𝓞 F) F a)⁻¹]
        have h11' : (α' : Matrix (Fin 2) (Fin 2) F) 1 1 = (α : Matrix (Fin 2) (Fin 2) F) 1 1 := by
          dsimp only [α']; rw [← diagUnitGL_inv]
          simp only [diagUnitGL, diagGLF, unitToF, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
          simp [mul_right_comm _ _ (algebraMap (𝓞 F) F d)⁻¹]
        have h01' : (α' : Matrix (Fin 2) (Fin 2) F) 0 1 =
            (((a * d⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * (α : Matrix (Fin 2) (Fin 2) F) 0 1 := by
          dsimp only [α']; rw [← diagUnitGL_inv]
          simp [diagUnitGL, diagGLF, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, map_mul,
            mul_comm, mul_assoc]
        obtain ⟨m, hm⟩ := hνt α' hα' h10' (h00'.trans (h00.trans h11'.symm))
        rw [h01', h11'] at hm
        exact ⟨m, by rwa [show (((a * d⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ν *
          ((α : Matrix (Fin 2) (Fin 2) F) 0 1 / (α : Matrix (Fin 2) (Fin 2) F) 1 1) =
          ν * ((((a * d⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * (α : Matrix (Fin 2) (Fin 2) F) 0 1 /
            (α : Matrix (Fin 2) (Fin 2) F) 1 1) by ring]⟩
      N_lat := gammaTransAddGroup P 𝔫 c₀ C.g_q
      hUN := by
        rintro _ ⟨a, d, rfl, hgam⟩ t ht
        change C.g_q * E12 ((((a * d⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * t) * C.g_q⁻¹ ∈ Gamma P 𝔫 c₀
        rw [← diagUnitGL_conj_E12 a d t,
          show C.g_q * (diagUnitGL a d * E12 t * (diagUnitGL a d)⁻¹) * C.g_q⁻¹ =
            (C.g_q * diagUnitGL a d * C.g_q⁻¹) * (C.g_q * E12 t * C.g_q⁻¹) *
              (C.g_q * diagUnitGL a d * C.g_q⁻¹)⁻¹ by group]
        exact mul_mem (mul_mem hgam ht) ((Gamma P 𝔫 c₀).inv_mem hgam)
      hact := by
        intro h hproj hfix
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective h
        have hx_ker : x ∈ MonoidHom.ker (diamondOrbitProj P 𝔫 c₀) := hproj
        obtain ⟨s, hs, g, hg_gam, hx_eq⟩ := (mem_ker_diamondOrbitProj_iff P 𝔫 c₀ x).mp hx_ker
        let gs : diamondOrbitSubgroup P 𝔫 c₀ := ⟨g, Gamma_le_diamondOrbitSubgroup P 𝔫 c₀ hg_gam⟩
        have hmk_eq : (QuotientGroup.mk x : OrbitG0 U.G 𝔫 c₀) = QuotientGroup.mk gs := by
          refine (QuotientGroup.eq).mpr ?_
          have hinv : x⁻¹ * gs = (⟨s, posCongrScalarSubgroup_le_diamondOrbitSubgroup P 𝔫 c₀ hs⟩ :
              diamondOrbitSubgroup P 𝔫 c₀)⁻¹ := by
            apply Subtype.ext; change (x : GL (Fin 2) F)⁻¹ * g = s⁻¹
            have hsc : s * g = g * s := by
              rcases hs with ⟨a_s, rfl⟩
              apply Units.ext; apply Matrix.ext; intro i j
              fin_cases i <;> fin_cases j <;>
                simp [Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
            rw [hx_eq, hsc, mul_inv_rev]; group
          rw [hinv]
          exact (orbitCore U.G 𝔫 c₀).inv_mem
            (posCongrScalarSubgroup_le_orbitCoreSubgroup P 𝔫 c₀ (orbitPrincipalSubgroup U.G 𝔫) hs)
        have hfix_g : D'.section_ ≫ (yOrbUnrAct U 𝔫 o (QuotientGroup.mk gs)).asIso.hom = D'.section_ :=
          hmk_eq ▸ hfix
        obtain ⟨β', hβ'_gam, γ_s, -, -, -, -, hact_β, hgs_eq, hb⟩ :=
          exists_norm_stab_mul_borel_of_section_fix hg hφ pkg sp (I'.hU_fin_orb q) haug_D' E
            (I'.hL_ne_orb q) gs hfix_g
        let b : GL (Fin 2) F := C.g_q⁻¹ * (γ_s : GL (Fin 2) F) * C.g_q
        have hγs_gam : C.g_q * b * C.g_q⁻¹ ∈ Gamma P 𝔫 c₀ := by
          have heq : C.g_q * b * C.g_q⁻¹ = β'⁻¹ * g := by
            have h1 : (γ_s : GL (Fin 2) F) = β'⁻¹ * g := by
              have h2 : g = β' * (γ_s : GL (Fin 2) F) := congrArg Subtype.val hgs_eq
              rw [h2]; group
            dsimp only [b]; rw [h1]; group
          rw [heq]; exact mul_mem ((Gamma P 𝔫 c₀).inv_mem hβ'_gam) hg_gam
        obtain ⟨a, d, hb00, hb11, hdiag_gam, hE12_gam⟩ :=
          split_upper_tri_mem_Gamma hsqf (compat_isSplit P p 𝔫 hg hsqf q) hb hγs_gam
        let u : (𝓞 F)ˣ := a * d⁻¹
        have hu_mem : u ∈ gammaDiagUnitGroup P 𝔫 c₀ C.g_q := ⟨a, d, rfl, hdiag_gam⟩
        let t : F := (b : Matrix (Fin 2) (Fin 2) F) 0 1 / (b : Matrix (Fin 2) (Fin 2) F) 1 1
        have hσ_eq : (yOrbUnrAct U 𝔫 o (QuotientGroup.mk x)).asIso.hom =
            (yOrbUnrAct U 𝔫 o (QuotientGroup.mk γ_s)).asIso.hom := by
          rw [hmk_eq, hgs_eq, QuotientGroup.mk_mul, map_mul, hact_β, one_mul]
        have hγg : (γ_s : GL (Fin 2) F) * C'.g_q = C'.g_q * b := by
          change (γ_s : GL (Fin 2) F) * C.g_q = C.g_q * (C.g_q⁻¹ * (γ_s : GL (Fin 2) F) * C.g_q)
          group
        have hu_eq : ((u : 𝓞 F) : F) =
            (b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1 := by
          rw [hb00, hb11, div_eq_mul_inv]
          change algebraMap (𝓞 F) F ((a * d⁻¹ : (𝓞 F)ˣ) : 𝓞 F) = _
          rw [Units.val_mul, map_mul]; congr 1
          exact eq_inv_of_mul_eq_one_right (by exact_mod_cast Units.mul_inv d)
        exact ⟨u, hu_mem, t, hE12_gam, orbitActMatchesBorel_congr D' B φO (oUnr_hom_injective U φO)
          hσ_eq (orbitActMatchesBorel_of_compat U 𝔫 o D' C' B φO hφO hb hγg
            (hσ_eq ▸ hfix) u (hU_grp_tp hu_mem) hu_eq)⟩
      htrans := by
        intro t ht
        let g := C.g_q * E12 t * C.g_q⁻¹
        let γ : diamondOrbitSubgroup P 𝔫 c₀ := ⟨g, Gamma_le_diamondOrbitSubgroup P 𝔫 c₀ ht⟩
        have hb : E12 t ∈ BorelPlus F := ⟨E12_mem_GL2Plus t, by simp [E12]⟩
        have hγg : (γ : GL (Fin 2) F) * C.g_q = C.g_q * E12 t := by
          change (C.g_q * E12 t * C.g_q⁻¹) * C.g_q = _; group
        have hfix := hfix_of_borel hb hγg
        refine ⟨QuotientGroup.mk γ, orbitG0Proj_mk_of_mem_Gamma U.G 𝔫 c₀ ht, hfix, ?_⟩
        have ht_eq : ((E12 t : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 /
            ((E12 t : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 = t := by simp [E12]
        have hu_eq : (((1 : (𝓞 F)ˣ) : 𝓞 F) : F) =
            ((E12 t : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 /
            ((E12 t : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 := by simp [E12]
        exact ht_eq ▸ orbitActMatchesBorel_of_compat U 𝔫 o D' C' B φO hφO hb hγg hfix 1
          (hU_grp_tp (one_mem _)) hu_eq
      hunit := by
        rintro _ ⟨a, d, rfl, hgam⟩
        let g := C.g_q * diagUnitGL a d * C.g_q⁻¹
        let γ : diamondOrbitSubgroup P 𝔫 c₀ := ⟨g, Gamma_le_diamondOrbitSubgroup P 𝔫 c₀ hgam⟩
        have hd_pos : diagUnitGL a d ∈ GL2Plus F := by
          have hp := mul_mem (mul_mem ((GL2Plus F).inv_mem C.hg_pos) hgam.1) C.hg_pos
          rwa [show C.g_q⁻¹ * g * C.g_q = diagUnitGL a d by dsimp only [g]; group] at hp
        have hb : diagUnitGL a d ∈ BorelPlus F := ⟨hd_pos, by simp [diagUnitGL, diagGLF]⟩
        have hγg : (γ : GL (Fin 2) F) * C.g_q = C.g_q * diagUnitGL a d := by
          change (C.g_q * diagUnitGL a d * C.g_q⁻¹) * C.g_q = _; group
        have hfix := hfix_of_borel hb hγg
        refine ⟨0, zero_mem _, QuotientGroup.mk γ, orbitG0Proj_mk_of_mem_Gamma U.G 𝔫 c₀ hgam,
          hfix, ?_⟩
        have ht_eq : (diagUnitGL a d : Matrix (Fin 2) (Fin 2) F) 0 1 /
            (diagUnitGL a d : Matrix (Fin 2) (Fin 2) F) 1 1 = 0 := by simp [diagUnitGL, diagGLF]
        have hu_eq : (((a * d⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) =
            (diagUnitGL a d : Matrix (Fin 2) (Fin 2) F) 0 0 /
            (diagUnitGL a d : Matrix (Fin 2) (Fin 2) F) 1 1 := by
          simp [diagUnitGL, diagGLF, unitToF, div_eq_mul_inv, map_mul]
        exact ht_eq ▸ orbitActMatchesBorel_of_compat U 𝔫 o D' C' B φO hφO hb hγg hfix (a * d⁻¹)
          (hU_grp_tp ⟨a, d, rfl, hgam⟩) hu_eq }

/-- Unconditional `S7TateStabData` for `orbitIn_unconditional` and `siegelIn_unconditional`. -/
def s7TateStabData_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    {H_lin : TrueCoverHodgeLinInput (mkTrueSetup P p 𝔫).G 𝔫}
    (pkgHT : TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫 H_lin)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO) :
    S7TateStabData
      (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q (orbitIn_unconditional P p 𝔫 hg hsqf)) :=
  mkS7TateStabData
    (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q (orbitIn_unconditional P p 𝔫 hg hsqf))
    (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb φO
    (orbitBorelStabData_unconditional P p 𝔫 hg hsqf φO hφO)

/-- Unconditional closed-point `hstab_ring_cl` for `s7TateStabData_unconditional`. -/
theorem hstab_ring_cl_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    {H_lin : TrueCoverHodgeLinInput (mkTrueSetup P p 𝔫).G 𝔫}
    (pkgHT : TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫 H_lin)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (c : CuspPUnramFin p 𝔫)
    (f : CuspFormalRing
      (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q (orbitIn_unconditional P p 𝔫 hg hsqf)) c
      (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O') :
    let U := mkTrueSetup P p 𝔫
    let OC := mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q (orbitIn_unconditional P p 𝔫 hg hsqf)
    let B_true := completedStalkHFracBundle_trueCover_of_orbit OC
      (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb c
    let S := s7TateStabData_unconditional P p 𝔫 hg hsqf pkgHT φO hφO
    (∀ (h : (levelCoverTrue U 𝔫).H₁)
        (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
          (OC.chart c).section_),
        formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
          (cuspClosedPt_act_eq OC hfix) B_true.e_cl B_true.e_cl f = f) ↔
      (∀ u : S.U_grp c, FormalQSeries.smulUnit u.1 (S.hU_grp c u.2) f.1.1 = f.1.1) ∧
      (∀ ν : PosSupport (OC.chart c).M_hi, ν.1 ∉ S.Lat c → f.1.1.coeff ν = 0) :=
  hstab_ring_cl
    (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q (orbitIn_unconditional P p 𝔫 hg hsqf))
    (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb φO
    (orbitBorelStabData_unconditional P p 𝔫 hg hsqf φO hφO) c f

/-- Unconditional generic-point `hstab_ring_gen` for `s7TateStabData_unconditional`. -/
theorem hstab_ring_gen_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    {H_lin : TrueCoverHodgeLinInput (mkTrueSetup P p 𝔫).G 𝔫}
    (pkgHT : TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫 H_lin)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (c : CuspPUnramFin p 𝔫)
    (f : CuspFormalRing
      (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q (orbitIn_unconditional P p 𝔫 hg hsqf)) c
      (FractionRing (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O')) :
    let U := mkTrueSetup P p 𝔫
    let OC := mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q (orbitIn_unconditional P p 𝔫 hg hsqf)
    let B_true := completedStalkHFracBundle_trueCover_of_orbit OC
      (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb c
    let S := s7TateStabData_unconditional P p 𝔫 hg hsqf pkgHT φO hφO
    (∀ (h : (levelCoverTrue U 𝔫).H₁)
        (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
          (OC.chart c).section_),
        formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
          (cuspGenericPt_act_eq OC hfix) B_true.e_gen B_true.e_gen f = f) ↔
      (∀ u : S.U_grp c, FormalQSeries.smulUnit u.1 (S.hU_grp c u.2) f.1.1 = f.1.1) ∧
      (∀ ν : PosSupport (OC.chart c).M_hi, ν.1 ∉ S.Lat c → f.1.1.coeff ν = 0) :=
  hstab_ring_gen
    (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q (orbitIn_unconditional P p 𝔫 hg hsqf))
    (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb φO
    (orbitBorelStabData_unconditional P p 𝔫 hg hsqf φO hφO) c f

end UnconditionalStab

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
