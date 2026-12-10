module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.ComplexLiftWire
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.OrbitComplexCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.TranscendentalPoint
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.HolomorphicFracAction
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.StabCocycleEvalGen
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.StabNormalize
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.TateAnalyticInstantiations
import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.BorelAutomorphy
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases

/-!
# Closed-Point Orbit-Stabilizer Cocycle Construction

Derives on `orbitIn_unconditional` + `siegelIn_unconditional`:
1. `hcocycle_orbit_stab_wt1_unconditional`: per-orbit weight-1 stabilizer cocycle from
   consecutive-weight `hasConvCuspSection` at `k₀` and `k₀ + 1`, extending
   `evalViaTriv₁_cusp_stab_act_gen` from transcendental `τ` to all `τ ∈ ℍ^F` by continuity.
2. `transportTrivClOfCtx` & `orbComplexTriv₁`: orbit-level transport and complex weight-1
   trivializations.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing MonoidalCategory NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateCuspData
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly

section OrbitCocycleWire

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma eq_of_isHolomorphic_of_transcendental (w₀ : InfinitePlace F)
    {f₁ f₂ : HilbertHalfSpace F → ℂ} (h₁ : IsHolomorphic f₁) (h₂ : IsHolomorphic f₂)
    (htr : ∀ τ : HilbertHalfSpace F, ¬ IsAlgebraic ℚ (τ w₀ : ℂ) → f₁ τ = f₂ τ)
    (τ₀ : HilbertHalfSpace F) : f₁ τ₀ = f₂ τ₀ := by
  by_contra hne
  let g : (InfinitePlace F → ℂ) → ℂ := fun z ↦
    f₁ (fun w ↦ UpperHalfPlane.ofComplex (z w)) - f₂ (fun w ↦ UpperHalfPlane.ofComplex (z w))
  have hg_cont : ContinuousOn g (halfSpaceSet F) := (h₁.sub h₂).continuousOn
  let U : Set (InfinitePlace F → ℂ) := halfSpaceSet F ∩ g ⁻¹' {0}ᶜ
  have hU_open : IsOpen U := hg_cont.isOpen_inter_preimage isOpen_halfSpaceSet isOpen_compl_singleton
  have hof (τ : HilbertHalfSpace F) : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
  have hz₀ : (fun w ↦ (τ₀ w : ℂ)) ∈ U :=
    ⟨fun w ↦ (τ₀ w).im_pos, by change g _ ≠ 0; dsimp only [g]; rw [hof]; exact sub_ne_zero.mpr hne⟩
  obtain ⟨τ, ⟨-, hτ_ne⟩, hτ_tr⟩ :=
    exists_transcendental_in_open w₀ hU_open Set.inter_subset_left ⟨_, hz₀⟩
  exact hτ_ne (by dsimp only [g]; rw [hof, htr τ hτ_tr, sub_self]; rfl)

private lemma borelPlus_smul_eq_borelMat_unit' {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    {u : (𝓞 F)ˣ} (hu_eq : ((u : 𝓞 F) : F) =
      (b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1)
    (τ : HilbertHalfSpace F) :
    b • τ = borelMat ((u : 𝓞 F) : F)
      ((b : Matrix (Fin 2) (Fin 2) F) 0 1 / (b : Matrix (Fin 2) (Fin 2) F) 1 1)
      (RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero) • τ := by
  rw [borelPlus_smul_eq_borelMat hb τ]; congr 1
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [borelMat_coe, hu_eq]

/-- Abbreviated per-orbit embedded chart on `orbitIn_unconditional`. -/
abbrev embOrbChart (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :=
  chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫
    (orbIdx (mkPrimeToPCuspPackage p 𝔫) q) (compQ (mkPrimeToPCuspPackage p 𝔫) q)
    ((orbitIn_unconditional P p 𝔫 hg hsqf).chartOrb q)

section AbstractOC
variable {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
  {hg : 2 ≤ Module.finrank ℚ F}
  {pkgHT : TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫
    (trueCoverHodgeLinInput_trueSetup P p 𝔫)}

/-- Per-orbit embedded chart on an arbitrary `TrueOrbitCuspChartInput`. -/
abbrev embOrbChartOf (OC : TrueOrbitCuspChartInput (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :=
  chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)

/-- Factorization condition for a per-orbit punctured-cusp morphism `ι_q` on `(OC, B_orb)`. -/
abbrev orbIotaCompat (OC : TrueOrbitCuspChartInput (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q)
    (B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q))
    (q : Quotient (cuspDiaSetoid p 𝔫))
    (ι_q : (formalPuncturedCusp (embOrbChartOf OC q).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O')).toScheme ⟶
      (hodgeOfPkg pkgHT).U'.toScheme) : Prop :=
  ι_q ≫ (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).ι =
    (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom
      ((orbitEmbeddedBundle OC B_orb q).e_cl.toRingHom.comp
        (algebraMap ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y'.presheaf.stalk
          (embOrbChartOf OC q).c) _))) ≫
      (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y'.fromSpecStalk (embOrbChartOf OC q).c

/-- `transportTrivClFromOrbit` paired with `ι_cl_eq_ι_orb_comp_step` over an abstract `C`. -/
abbrev transportTrivClOfCtx (OC : TrueOrbitCuspChartInput (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q)
    (B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q))
    (ι_orb : ∀ q, (formalPuncturedCusp (embOrbChartOf OC q).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O')).toScheme ⟶
      (hodgeOfPkg pkgHT).U'.toScheme)
    (hι_orb : ∀ q, orbIotaCompat OC B_orb q (ι_orb q))
    (triv_orb : ∀ q, (InvertibleSheaf.pullback (ι_orb q)).obj (hodgeOfPkg pkgHT).ω ≅
      InvertibleSheaf.trivial _)
    (C : S7TateCoreCtx hg (mkTrueSetup P p 𝔫) 𝔫 (trueCoverHodgeLinInput_trueSetup P p 𝔫) pkgHT
      OC (hodgeOfPkg pkgHT))
    (he_cl : C.e_cl = fun c ↦ (completedStalkHFracBundle_trueCover_of_orbit OC B_orb c).e_cl)
    (c : CuspPUnramFin p 𝔫) :=
  transportTrivClFromOrbit OC ι_orb triv_orb C.ι_cl
    (fun c₀ ↦ ι_cl_eq_ι_orb_comp_step OC B_orb c₀ (ι_orb ⟦c₀⟧) (hι_orb ⟦c₀⟧)
      (C.ι_cl c₀) (congrFun he_cl c₀ ▸ C.hι_cl c₀)) c

private lemma cocycle_wt1_of_hasConv_tr
    (D : FormalCuspChartData (F := F) (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'
      (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).sY')
    (B : CompletedStalkHFracBundle D) (hL_ne : D.L ≠ ⊥) (hU_fin : D.U.FiniteIndex)
    (ι : (formalPuncturedCusp D.T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O')).toScheme ⟶
      (hodgeOfPkg pkgHT).U'.toScheme)
    (hι : ι ≫ (hodgeOfPkg pkgHT).U'.ι =
      (formalPuncturedCusp D.T _).ι ≫ Spec.map (CommRingCat.ofHom
        (B.e_cl.toRingHom.comp
          (algebraMap ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y'.presheaf.stalk D.c) _))) ≫
        (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y'.fromSpecStalk D.c)
    (triv : (InvertibleSheaf.pullback ι).obj (hodgeOfPkg pkgHT).ω ≅ InvertibleSheaf.trivial _)
    (φO : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ) (hφO : Function.Injective φO)
    (η : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ (hodgeOfPkg pkgHT).U'.toScheme))
    (t₁ : ∀ τ, (InvertibleSheaf.pullback (η τ)).obj (hodgeOfPkg pkgHT).ω ≅
      𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (g_s : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).G)
    (hz : ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' g_s⁻¹).asIso.hom D.c = D.c)
    (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'
      (formalCuspRingEquivOfAut ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' g_s⁻¹).asIso.hom
        hz B.e_cl B.e_cl x) =
      FormalRingQ0Lat.constCoeffHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' x)
    (k₀ : ℕ) (d : NarrowRayClassGroup 𝔫) (c₀ : CuspPUnramFin p 𝔫)
    {u : (𝓞 F)ˣ} (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) (t : F)
    {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    (hsmul : ∀ τ : HilbertHalfSpace F, b • τ =
      borelMat ((u : 𝓞 F) : F) t (RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero) • τ)
    (hσ : ∀ f : D.T, mapFormalQSeries φO
        (formalCuspRingEquivOfAut ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' g_s⁻¹).asIso.hom
          hz B.e_cl B.e_cl f).1.1 =
      borelQSeriesHom (NumberField.mem_totallyPositiveIntegerUnits.mp hu) t
        (unit_mul_mem_fracIdeal u D.M_hi) (mapFormalQSeries φO f.1.1))
    (hconv : ∀ k, (k = k₀ ∨ k = k₀ + 1) →
      hasConvCuspSection (hodgeOfPkg pkgHT) hg D B hL_ne hU_fin ι hι triv φO η t₁ k)
    (w₀ : InfinitePlace F)
    (hact_tr : ∀ (k : ℕ) (s : Γ((TauCeti.tensorPow (hodgeOfPkg pkgHT).ω k).obj, ⊤))
      (τ : HilbertHalfSpace F), ¬ IsAlgebraic ℚ (τ w₀ : ℂ) →
      evalViaTriv₁ (η τ) (t₁ τ) k (linSectionsAct ((hodgeOfPkg pkgHT).linω.tensorPow k) g_s s) =
        φO ((cuspDiaRaySign (O := (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O') p 1 d c₀) ^ k) *
        evalViaTriv₁ (η (b • τ)) (t₁ (b • τ)) k s) :
    evalUnitEndTop (formalCuspCocycleEnd (hodgeOfPkg pkgHT).linω 1 g_s ι ι
      (formalPuncturedCuspIsoOfRingEquiv _ _ hconst)
      (formalPuncturedCuspIsoOfAut_comp_ι (hodgeOfPkg pkgHT) g_s hz _ B.e_cl B.e_cl hconst
        ι ι hι hι) triv triv) =
    puncturedCuspGlobalRingHom D.T (FormalRingQ0Lat.augIdeal _)
      (FormalRingQ0Lat.constHom _ (cuspDiaRaySign p 1 d c₀)) := by
  let _ : D.U.FiniteIndex := hU_fin
  let u_sign := puncturedSignUnit (L := D.L) (M := D.M_hi) (hL := D.hL) (U := D.U)
    (hU := D.hU) (hUL := D.hUL) (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' p 1 d c₀
  have hwt (k : ℕ) (hk : k = k₀ ∨ k = k₀ + 1) :
      (evalUnitEndTop (formalCuspCocycleEnd (hodgeOfPkg pkgHT).linω 1 g_s ι ι
        (formalPuncturedCuspIsoOfRingEquiv _ _ hconst)
        (formalPuncturedCuspIsoOfAut_comp_ι (hodgeOfPkg pkgHT) g_s hz _ B.e_cl B.e_cl hconst
          ι ι hι hι) triv triv)) ^ k = u_sign.1 ^ k := by
    obtain ⟨C_k, s, hs_ne, hconv_s, hconv_gs⟩ := hconv k hk
    have hCk : C_k ≠ 0 := by
      intro h0
      have hcz := hconv_s; rw [h0] at hcz; simp only [zero_mul] at hcz
      have hQ0 := formalQSeries_eq_zero_of_isConvergentQSeries_zero hcz
      apply hs_ne; apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
      exact hφO ((congrArg (fun Q ↦ Q.coeff ν) hQ0).trans (map_zero φO).symm)
    let sc : ℂ :=
      φO ((cuspDiaRaySign (O := (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O') p 1 d c₀) ^ k)
    have hhol_l := isHolomorphic_of_isConvergentQSeries (hconv_gs g_s)
    have hhol_r := (isHolomorphic_comp_gl2Smul hb.1
      (isHolomorphic_of_isConvergentQSeries hconv_s)).smul sc
    have hact_all (τ : HilbertHalfSpace F) :
        evalViaTriv₁ (η τ) (t₁ τ) k (linSectionsAct ((hodgeOfPkg pkgHT).linω.tensorPow k) g_s s) =
          sc * evalViaTriv₁
            (η (borelMat ((u : 𝓞 F) : F) t (RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero) • τ))
            (t₁ _) k s := by
      have hmul := eq_of_isHolomorphic_of_transcendental w₀ hhol_l hhol_r (fun τ' hτ' ↦
        (congrArg (C_k * ·) (hact_tr k s τ' hτ')).trans (mul_left_comm _ _ _)) τ
      exact (mul_left_cancel₀ hCk (hmul.trans (mul_left_comm _ _ _))).trans
        (congrArg (fun x ↦ sc * evalViaTriv₁ (η x) (t₁ x) k s) (hsmul τ))
    rw [← evalUnitEndTop_formalCuspCocycleEnd_pow]
    exact (formalCuspCocycleEnd_eq_constHom_of_convergent (hodgeOfPkg pkgHT) hg hU_fin hL_ne
      isIntegrallyClosed_formalRingQ0Lat_of_dvr B.e_cl ι hι triv g_s hz hconst φO hφO k
      ((cuspDiaRaySign (O := (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O') p 1 d c₀) ^ k) hu t
      C_k (fun τ ↦ evalViaTriv₁ (η τ) (t₁ τ) k s)
      (fun τ ↦ evalViaTriv₁ (η τ) (t₁ τ) k
        (linSectionsAct ((hodgeOfPkg pkgHT).linω.tensorPow k) g_s s))
      hact_all s hconv_s (hconv_gs g_s) (hσ _) hs_ne).trans (by rw [map_pow, map_pow]; rfl)
  exact eq_of_consec_pow_eq u_sign k₀ (hwt k₀ (Or.inl rfl)) (hwt (k₀ + 1) (Or.inr rfl))
end AbstractOC

/-- Abbreviated per-orbit complex weight-1 fiber trivialization along `η_unr_unconditional`. -/
def orbComplexTriv₁ (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (q : Quotient (cuspDiaSetoid p 𝔫)) (τ : HilbertHalfSpace F) :=
  liftTriv₁
    (levelCoverOfFieldOpenProj (mkTrueSetup P p 𝔫) 𝔫 (orbitFieldFamμ (mkTrueSetup P p 𝔫).G 𝔫))
    (trueCoverGluedHodgeSheaf P p 𝔫)
    (hη_p_unconditional P p 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)
      (compQ (mkPrimeToPCuspPackage p 𝔫) q) (compat_unconditional P p 𝔫 hg hsqf q).g_q φO hφO τ)
    (cuspGlobTriv₁ P p 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)
      (compQ (mkPrimeToPCuspPackage p 𝔫) q) (compat_unconditional P p 𝔫 hg hsqf q).g_q τ)

/-- Per-orbit weight-1 stabilizer cocycle for `orbitIn_unconditional` + `siegelIn_unconditional`
from consecutive-weight `hasConvCuspSection` at `k₀` and `k₀ + 1`. -/
theorem hcocycle_orbit_stab_wt1_unconditional
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (pkgHT : TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫
      (trueCoverHodgeLinInput_trueSetup P p 𝔫))
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (q : Quotient (cuspDiaSetoid p 𝔫))
    (ι_q : (formalPuncturedCusp
        (embOrbChartOf (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q
          (orbitIn_unconditional P p 𝔫 hg hsqf)) q).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O')).toScheme ⟶
      (hodgeOfPkg pkgHT).U'.toScheme)
    (hι_q : orbIotaCompat
      (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q (orbitIn_unconditional P p 𝔫 hg hsqf))
      (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q ι_q)
    (triv_q : (InvertibleSheaf.pullback ι_q).obj (hodgeOfPkg pkgHT).ω ≅ InvertibleSheaf.trivial _)
    (k₀ : ℕ)
    (hconv : ∀ k : ℕ, (k = k₀ ∨ k = k₀ + 1) →
      hasConvCuspSection (hodgeOfPkg pkgHT) hg
        (embOrbChartOf (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q
          (orbitIn_unconditional P p 𝔫 hg hsqf)) q)
        (orbitEmbeddedBundle
          (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q
            (orbitIn_unconditional P p 𝔫 hg hsqf))
          (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q)
        ((orbitIn_unconditional P p 𝔫 hg hsqf).hL_ne_orb q)
        ((orbitIn_unconditional P p 𝔫 hg hsqf).hU_fin_orb q)
        ι_q hι_q triv_q (φO : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ)
        (η_unr_unconditional P p 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)
          (compQ (mkPrimeToPCuspPackage p 𝔫) q)
          (compat_unconditional P p 𝔫 hg hsqf q).g_q φO hφO)
        (orbComplexTriv₁ P p 𝔫 hg hsqf φO hφO q) k)
    (hpos : HPosProp F p 𝔫)
    (g_s : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).G)
    (hfix_q : (embOrbChartOf (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q
          (orbitIn_unconditional P p 𝔫 hg hsqf)) q).section_ ≫
        ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' g_s⁻¹).asIso.hom =
      (embOrbChartOf (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q
        (orbitIn_unconditional P p 𝔫 hg hsqf)) q).section_)
    (hconst_s : ∀ x, FormalRingQ0Lat.constCoeffHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'
      (formalCuspRingEquivOfAut ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' g_s⁻¹).asIso.hom
        (orbClosedPt_act_eq _ hfix_q)
        (orbitEmbeddedBundle
          (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q
            (orbitIn_unconditional P p 𝔫 hg hsqf))
          (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q).e_cl
        (orbitEmbeddedBundle
          (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q
            (orbitIn_unconditional P p 𝔫 hg hsqf))
          (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q).e_cl x) =
      FormalRingQ0Lat.constCoeffHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' x) :
    evalUnitEndTop (formalCuspCocycleEnd (hodgeOfPkg pkgHT).linω 1 g_s ι_q ι_q
        (formalPuncturedCuspIsoOfRingEquiv (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' _ hconst_s)
        (formalPuncturedCuspIsoOfAut_comp_ι (hodgeOfPkg pkgHT) g_s (orbClosedPt_act_eq _ hfix_q)
          (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' _ _ hconst_s ι_q ι_q hι_q hι_q)
        triv_q triv_q) =
      puncturedCuspGlobalRingHom _ _
        (FormalRingQ0Lat.constHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'
          (cuspDiaRaySign p 1 ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).eDia (QuotientGroup.mk g_s))
            (Quotient.out q))) := by
  let o := orbIdx (mkPrimeToPCuspPackage p 𝔫) q
  let q₀ := compQ (mkPrimeToPCuspPackage p 𝔫) q
  let I' := orbitIn_unconditional P p 𝔫 hg hsqf
  let OC := mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I'
  let C' := compat_unconditional P p 𝔫 hg hsqf q
  let η := η_unr_unconditional P p 𝔫 o q₀ C'.g_q φO hφO
  let d := (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).eDia (QuotientGroup.mk g_s)
  obtain ⟨hq, βs, γ_s, hfac, hdet, hgp, hβ_act, hd_eq, hb, hσ_all⟩ :=
    hstab_lift_unconditional P p 𝔫 hg hsqf pkgHT φO hφO q g_s hfix_q
  let b := C'.g_q⁻¹ * (γ_s : GL (Fin 2) F) * C'.g_q
  obtain ⟨u, hu, hu_eq⟩ := borel_of_diamondOrbitSubgroup_ratio_unit C'.g_q γ_s hb
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  exact cocycle_wt1_of_hasConv_tr (embOrbChartOf OC q)
    (orbitEmbeddedBundle OC (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q)
    (I'.hL_ne_orb q) (I'.hU_fin_orb q) ι_q hι_q triv_q
    (φO : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ)
    (oUnr_hom_injective (mkTrueSetup P p 𝔫) φO) η (orbComplexTriv₁ P p 𝔫 hg hsqf φO hφO q)
    g_s (orbClosedPt_act_eq _ hfix_q) hconst_s k₀ d (Quotient.out q) hu
    ((b : Matrix (Fin 2) (Fin 2) F) 0 1 / (b : Matrix (Fin 2) (Fin 2) F) 1 1) hb
    (borelPlus_smul_eq_borelMat_unit' hb hu_eq) (hσ_all u hu hu_eq) hconv w₀ fun k s τ hτ ↦ by
      have hsign_k : borelSign (k : ℤ) (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' b =
          (cuspDiaRaySign (O := (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O') p 1 d
            (Quotient.out q)) ^ k :=
        (borelSign_eq_cuspDiaRaySign_of_choice (O := (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O')
          (splitChoice_unconditional P p 𝔫 q) (k : ℤ) hpos γ_s hb).trans
          ((congrArg (fun x ↦ cuspDiaRaySign p (k : ℤ) x (Quotient.out q)) hd_eq).trans
            (by rw [← cuspDiaRaySign_pow_eq p k]))
      have hsc := (map_borelSign (φO : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ) b).symm.trans
        (congrArg _ hsign_k)
      have hg_ev := evalViaTriv₁_cusp_stab_act_gen P p 𝔫 pkgHT.Q.toPow.toQuot pkgHT.m pkgHT.hm
        o q₀ C'.hg_pos φO η (hη_p_unconditional P p 𝔫 o q₀ C'.g_q φO hφO)
        (hη_over_unconditional P p 𝔫 o q₀ C'.g_q φO hφO) g_s hq βs γ_s hfac hdet hgp hβ_act hb
        k s w₀ hτ
      exact hg_ev.trans (congrArg (· * _) hsc)

end OrbitCocycleWire

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
