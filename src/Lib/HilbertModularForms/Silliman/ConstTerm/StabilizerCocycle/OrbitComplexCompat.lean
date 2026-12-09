module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.TateAnalyticInstantiations
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.CocycleComplexEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.CocycleQExpCancel
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.OrbitStepTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.StabOrbitGroup
import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.BorelAutomorphy
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI

/-!
# Per-Orbit Complex Trivialization Compatibility

1. `OrbitTrivComplexCompat`: per-orbit complex `dlog` and `q`-expansion compatibility bundle
   linking `triv_orb q` to `cuspGlobTriv₁` on `mkTrueSetup P p 𝔫`.
2. `hcocycle_orbit_stab_wt1`: proves the per-orbit weight-1 stabilizer cocycle under `HPosProp F p 𝔫`
   from `evalViaTriv₁_cusp_stab_act`, `formalCuspCocycleEnd_eq_constHom_of_convergent`, and
   consecutive-weight cancellation `eq_of_consec_pow_eq`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory NumberField TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateCuspData
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle

section OrbitComplexCocycle

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Weight-`k` nonzero global section whose formal `q`-expansion and `G`-translates converge to
`C_k * evalViaTriv₁ (η τ) (t₁ τ) k ·` on `HilbertHalfSpace F`. -/
def hasConvCuspSection {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
    [IsAdicComplete (IsLocalRing.maximalIdeal L.E.O') L.E.O']
    (hg : 2 ≤ Module.finrank ℚ F)
    (D : FormalCuspChartData (F := F) L.E.O' L.sY')
    (B : CompletedStalkHFracBundle D)
    (hL_ne : D.L ≠ ⊥) (hU_fin : D.U.FiniteIndex)
    (ι : (formalPuncturedCusp D.T (FormalRingQ0Lat.augIdeal L.E.O')).toScheme ⟶ H.U'.toScheme)
    (hι : ι ≫ H.U'.ι = (formalPuncturedCusp D.T (FormalRingQ0Lat.augIdeal L.E.O')).ι ≫
      Spec.map (CommRingCat.ofHom (B.e_cl.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk D.c) _))) ≫
      L.Y'.fromSpecStalk D.c)
    (triv : (InvertibleSheaf.pullback ι).obj H.ω ≅ InvertibleSheaf.trivial _)
    (φO : L.E.O' →+* ℂ)
    (η : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ H.U'.toScheme))
    (t₁ : ∀ τ, (InvertibleSheaf.pullback (η τ)).obj H.ω ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (k : ℕ) : Prop :=
  letI : D.U.FiniteIndex := hU_fin
  let hIC : IsIntegrallyClosed D.T := isIntegrallyClosed_formalRingQ0Lat_of_dvr
  let qExp (t : Γ((TauCeti.tensorPow H.ω k).obj, ⊤)) : D.T :=
    pullCuspFormalSeries H hg hU_fin hL_ne L.E.O' hIC
      (show D.c ∈ (⊤ : L.Y'.Opens) from trivial) B.e_cl ι hι triv k
      (topToPreimageTop H.U'.ι (TauCeti.tensorPow H.ω k).obj t)
  ∃ (C_k : ℂ) (s : Γ((TauCeti.tensorPow H.ω k).obj, ⊤)),
    qExp s ≠ 0 ∧
    IsConvergentQSeries (mapFormalQSeries φO (qExp s).1.1)
      (fun τ ↦ C_k * evalViaTriv₁ (η τ) (t₁ τ) k s) ∧
    ∀ (g_s : L.G),
      IsConvergentQSeries
        (mapFormalQSeries φO (qExp (linSectionsAct (H.linω.tensorPow k) g_s s)).1.1)
        (fun τ ↦ C_k * evalViaTriv₁ (η τ) (t₁ τ) k (linSectionsAct (H.linω.tensorPow k) g_s s))

private lemma cocycle_wt1_eq_of_hasConvCuspSection {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
    [IsAdicComplete (IsLocalRing.maximalIdeal L.E.O') L.E.O']
    (hg : 2 ≤ Module.finrank ℚ F)
    (D : FormalCuspChartData (F := F) L.E.O' L.sY')
    (B : CompletedStalkHFracBundle D)
    (hL_ne : D.L ≠ ⊥) (hU_fin : D.U.FiniteIndex)
    (ι : (formalPuncturedCusp D.T (FormalRingQ0Lat.augIdeal L.E.O')).toScheme ⟶ H.U'.toScheme)
    (hι : ι ≫ H.U'.ι = (formalPuncturedCusp D.T (FormalRingQ0Lat.augIdeal L.E.O')).ι ≫
      Spec.map (CommRingCat.ofHom (B.e_cl.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk D.c) _))) ≫
      L.Y'.fromSpecStalk D.c)
    (triv : (InvertibleSheaf.pullback ι).obj H.ω ≅ InvertibleSheaf.trivial _)
    (φO : L.E.O' →+* ℂ) (hφO : Function.Injective φO)
    (η : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ H.U'.toScheme))
    (t₁ : ∀ τ, (InvertibleSheaf.pullback (η τ)).obj H.ω ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (g_s : L.G) (hz : (L.σY' g_s⁻¹).asIso.hom D.c = D.c)
    (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom L.E.O'
      (formalCuspRingEquivOfAut (L.σY' g_s⁻¹).asIso.hom hz B.e_cl B.e_cl x) =
      FormalRingQ0Lat.constCoeffHom L.E.O' x)
    (k₀ : ℕ) (d : NarrowRayClassGroup 𝔫) (c₀ : CuspPUnramFin p 𝔫)
    {u : (𝓞 F)ˣ} (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) (t : F)
    (hσ : ∀ f : D.T, mapFormalQSeries φO
        (formalCuspRingEquivOfAut (L.σY' g_s⁻¹).asIso.hom hz B.e_cl B.e_cl f).1.1 =
      borelQSeriesHom (NumberField.mem_totallyPositiveIntegerUnits.mp hu) t
        (unit_mul_mem_fracIdeal u D.M_hi) (mapFormalQSeries φO f.1.1))
    (hconv : ∀ k, (k = k₀ ∨ k = k₀ + 1) →
      hasConvCuspSection H hg D B hL_ne hU_fin ι hι triv φO η t₁ k)
    (hact : ∀ (k : ℕ) (s : Γ((TauCeti.tensorPow H.ω k).obj, ⊤)) (τ : HilbertHalfSpace F),
      evalViaTriv₁ (η τ) (t₁ τ) k (linSectionsAct (H.linω.tensorPow k) g_s s) =
        φO ((cuspDiaRaySign (O := L.E.O') p 1 d c₀) ^ k) * evalViaTriv₁
          (η (borelMat ((u : 𝓞 F) : F) t (RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero) • τ))
          (t₁ _) k s) :
    evalUnitEndTop (formalCuspCocycleEnd H.linω 1 g_s ι ι
      (formalPuncturedCuspIsoOfRingEquiv L.E.O' _ hconst)
      (formalPuncturedCuspIsoOfAut_comp_ι H g_s hz L.E.O' B.e_cl B.e_cl hconst ι ι hι hι)
      triv triv) =
    puncturedCuspGlobalRingHom D.T (FormalRingQ0Lat.augIdeal L.E.O')
      (FormalRingQ0Lat.constHom L.E.O' (cuspDiaRaySign p 1 d c₀)) := by
  let : D.U.FiniteIndex := hU_fin
  let u_sign := puncturedSignUnit (L := D.L) (M := D.M_hi) (hL := D.hL) (U := D.U)
    (hU := D.hU) (hUL := D.hUL) L.E.O' p 1 d c₀
  have hwt (k : ℕ) (hk : k = k₀ ∨ k = k₀ + 1) :
      (evalUnitEndTop (formalCuspCocycleEnd H.linω 1 g_s ι ι
        (formalPuncturedCuspIsoOfRingEquiv L.E.O' _ hconst)
        (formalPuncturedCuspIsoOfAut_comp_ι H g_s hz L.E.O' B.e_cl B.e_cl hconst ι ι hι hι)
        triv triv)) ^ k = u_sign.1 ^ k := by
    obtain ⟨C_k, s, hs_ne, hconv_s, hconv_gs⟩ := hconv k hk
    rw [← evalUnitEndTop_formalCuspCocycleEnd_pow]
    have hcoc := formalCuspCocycleEnd_eq_constHom_of_convergent H hg hU_fin hL_ne
      isIntegrallyClosed_formalRingQ0Lat_of_dvr B.e_cl ι hι triv g_s hz hconst φO hφO k
      ((cuspDiaRaySign (O := L.E.O') p 1 d c₀) ^ k) hu t
      C_k (fun τ ↦ evalViaTriv₁ (η τ) (t₁ τ) k s)
      (fun τ ↦ evalViaTriv₁ (η τ) (t₁ τ) k (linSectionsAct (H.linω.tensorPow k) g_s s))
      (hact k s) s hconv_s (hconv_gs g_s) (hσ _) hs_ne
    exact hcoc.trans (by rw [map_pow, map_pow]; rfl)
  exact eq_of_consec_pow_eq u_sign k₀ (hwt k₀ (Or.inl rfl)) (hwt (k₀ + 1) (Or.inr rfl))

private lemma borelPlus_smul_eq_borelMat_unit {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    {u : (𝓞 F)ˣ} (hu_eq : ((u : 𝓞 F) : F) =
      (b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1)
    (τ : HilbertHalfSpace F) :
    b • τ = borelMat ((u : 𝓞 F) : F)
      ((b : Matrix (Fin 2) (Fin 2) F) 0 1 / (b : Matrix (Fin 2) (Fin 2) F) 1 1)
      (RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero) • τ := by
  rw [borelPlus_smul_eq_borelMat hb τ]; congr 1
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [borelMat_coe, hu_eq]

/-- Abstract per-orbit complex `dlog` / `q`-expansion compatibility bundle over an arbitrary
`S7HodgeSheafOData` and `FormalCuspChartData` (keeps structure recursor/projections tiny). -/
structure OrbitTrivComplexCompatAux {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
    [IsAdicComplete (IsLocalRing.maximalIdeal L.E.O') L.E.O']
    (hg : 2 ≤ Module.finrank ℚ F)
    (D_q : FormalCuspChartData (F := F) L.E.O' L.sY')
    (B_q : CompletedStalkHFracBundle D_q)
    (hL_ne : D_q.L ≠ ⊥) (hU_fin : D_q.U.FiniteIndex)
    (ι_q : (formalPuncturedCusp D_q.T (FormalRingQ0Lat.augIdeal L.E.O')).toScheme ⟶ H.U'.toScheme)
    (hι_q : ι_q ≫ H.U'.ι = (formalPuncturedCusp D_q.T (FormalRingQ0Lat.augIdeal L.E.O')).ι ≫
      Spec.map (CommRingCat.ofHom (B_q.e_cl.toRingHom.comp
        (algebraMap (L.Y'.presheaf.stalk D_q.c) _))) ≫ L.Y'.fromSpecStalk D_q.c)
    (triv_q : (InvertibleSheaf.pullback ι_q).obj H.ω ≅ InvertibleSheaf.trivial _)
    (φO : L.E.O' →+* ℂ)
    (P : PolarizationData F) (c_base : NarrowClassGroup F) (c₀ : CuspPUnramFin p 𝔫)
    {U_glob : Scheme.{0}} (pOpen : H.U'.toScheme ⟶ U_glob)
    (globPt : GL (Fin 2) F → HilbertHalfSpace F → (Spec (.of ℂ) ⟶ U_glob))
    (mkTriv : ∀ (γ_q : GL (Fin 2) F) (η : Spec (.of ℂ) ⟶ H.U'.toScheme) (τ : HilbertHalfSpace F),
      η ≫ pOpen = globPt γ_q τ →
      ((InvertibleSheaf.pullback η).obj H.ω ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))))
    (isLift : L.G → diamondOrbitSubgroup P 𝔫 c_base → Prop) : Type 1 where
  γ_q : GL (Fin 2) F
  hγ_q : γ_q ∈ GL2Plus F
  hcusp_q : mkAdelicCusp 𝔫 (diagEmb γ_q⁻¹ * componentRep P c_base) = c₀.1
  η_unr : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ H.U'.toScheme)
  hη_p : ∀ τ, η_unr τ ≫ pOpen = globPt γ_q τ
  hη_over : ∀ τ, η_unr τ ≫ H.U'.ι ≫ L.sY' = Spec.map (CommRingCat.ofHom φO)
  hstab_lift : ∀ (g_s : L.G)
    (hfix_q : D_q.section_ ≫ (L.σY' g_s⁻¹).asIso.hom = D_q.section_),
    ∃ (γ_s : diamondOrbitSubgroup P 𝔫 c_base),
      isLift g_s γ_s ∧
      γ_q⁻¹ * (γ_s : GL (Fin 2) F) * γ_q ∈ BorelPlus F ∧
      ∀ (u : (𝓞 F)ˣ) (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)),
        ((u : 𝓞 F) : F) =
          ((γ_q⁻¹ * (γ_s : GL (Fin 2) F) * γ_q : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 /
          ((γ_q⁻¹ * (γ_s : GL (Fin 2) F) * γ_q : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 →
        ∀ (f : D_q.T),
          mapFormalQSeries φO
            (formalCuspRingEquivOfAut (L.σY' g_s⁻¹).asIso.hom (orbClosedPt_act_eq D_q hfix_q)
              B_q.e_cl B_q.e_cl f).1.1 =
          borelQSeriesHom (NumberField.mem_totallyPositiveIntegerUnits.mp hu)
            (((γ_q⁻¹ * (γ_s : GL (Fin 2) F) * γ_q : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 /
              ((γ_q⁻¹ * (γ_s : GL (Fin 2) F) * γ_q : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1)
            (unit_mul_mem_fracIdeal u D_q.M_hi)
            (mapFormalQSeries φO f.1.1)
  k₀ : ℕ
  hconv_wt : ∀ (k : ℕ), (k = k₀ ∨ k = k₀ + 1) →
    hasConvCuspSection H hg D_q B_q hL_ne hU_fin ι_q hι_q triv_q φO η_unr
      (fun τ ↦ mkTriv γ_q (η_unr τ) τ (hη_p τ)) k

/-- Per-orbit complex `dlog` / `q`-expansion compatibility linking `triv_orb q` to
`cuspGlobTriv₁` on `mkTrueSetup P p 𝔫` (minimal hypothesis from `OrbitChartInst` + `OptionCBridge`). -/
abbrev OrbitTrivComplexCompat (hg : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (pkgHT : TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫
      (trueCoverHodgeLinInput_trueSetup P p 𝔫))
    (OC : TrueOrbitCuspChartInput (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q)
    (B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q))
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (q : Quotient (cuspDiaSetoid p 𝔫))
    (hL_ne : (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).L ≠ ⊥)
    (hU_fin : (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.compQ q)
      (OC.chartOrb q)).U.FiniteIndex)
    (ι_q : (formalPuncturedCusp
        (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O')).toScheme ⟶
      (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q.toPow.toQuot
        (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫)
        pkgHT.m pkgHT.hm).U'.toScheme)
    (hι_q : ι_q ≫ (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).ι =
      (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom
        ((orbitEmbeddedBundle OC B_orb q).e_cl.toRingHom.comp
          (algebraMap ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y'.presheaf.stalk
            (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).c)
            _))) ≫
        (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y'.fromSpecStalk
          (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).c)
    (triv_q : (InvertibleSheaf.pullback ι_q).obj
      (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q.toPow.toQuot
        (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫)
        pkgHT.m pkgHT.hm).ω ≅ InvertibleSheaf.trivial _) : Type 1 :=
  OrbitTrivComplexCompatAux
    (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q.toPow.toQuot
      (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫) pkgHT.m pkgHT.hm)
    hg (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q))
    (orbitEmbeddedBundle OC B_orb q) hL_ne hU_fin ι_q hι_q triv_q
    (φO : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ)
    P (orbitBaseClass 𝔫 (OC.orbIdx q)) (Quotient.out q)
    (levelCoverOfFieldOpenProj (mkTrueSetup P p 𝔫) 𝔫 (orbitFieldFamμ (mkTrueSetup P p 𝔫).G 𝔫))
    (cuspGlobPt P p 𝔫 (OC.orbIdx q) (OC.compQ q))
    (fun γ_q _ τ h ↦ liftTriv₁
      (levelCoverOfFieldOpenProj (mkTrueSetup P p 𝔫) 𝔫 (orbitFieldFamμ (mkTrueSetup P p 𝔫).G 𝔫))
      (trueCoverGluedHodgeSheaf P p 𝔫) h (cuspGlobTriv₁ P p 𝔫 (OC.orbIdx q) (OC.compQ q) γ_q τ))
    (fun g_s γ_s ↦
      QuotientGroup.mk (s := orbitCore (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx q))) γ_s =
        yTrueActElem (mkTrueSetup P p 𝔫).G 𝔫 (g_s : TrueCoverGroup _ 𝔫)⁻¹ (OC.orbIdx q) (OC.compQ q))

/-- **Per-orbit weight-1 stabilizer cocycle** derived from `OrbitTrivComplexCompat` under
`HPosProp F p 𝔫`. -/
theorem hcocycle_orbit_stab_wt1
    {hg : 2 ≤ Module.finrank ℚ F} {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰}
    {pkgHT : TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫
      (trueCoverHodgeLinInput_trueSetup P p 𝔫)}
    {OC : TrueOrbitCuspChartInput (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q}
    {B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q)}
    {φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ}
    {q : Quotient (cuspDiaSetoid p 𝔫)}
    {hL_ne : (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).L ≠ ⊥}
    {hU_fin : (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.compQ q)
      (OC.chartOrb q)).U.FiniteIndex}
    {ι_q : (formalPuncturedCusp
        (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O')).toScheme ⟶
      (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q.toPow.toQuot
        (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫)
        pkgHT.m pkgHT.hm).U'.toScheme}
    {hι_q : ι_q ≫ (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).ι =
      (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom
        ((orbitEmbeddedBundle OC B_orb q).e_cl.toRingHom.comp
          (algebraMap ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y'.presheaf.stalk
            (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).c)
            _))) ≫
        (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y'.fromSpecStalk
          (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).c}
    {triv_q : (InvertibleSheaf.pullback ι_q).obj
      (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q.toPow.toQuot
        (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫)
        pkgHT.m pkgHT.hm).ω ≅ InvertibleSheaf.trivial _}
    (K : OrbitTrivComplexCompat hg P p 𝔫 pkgHT OC B_orb φO q hL_ne hU_fin ι_q hι_q triv_q)
    (hpos : HPosProp F p 𝔫)
    (g_s : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).G)
    (hfix_q : (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.compQ q)
          (OC.chartOrb q)).section_ ≫
        ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' g_s⁻¹).asIso.hom =
      (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.compQ q)
        (OC.chartOrb q)).section_)
    (hconst_s : ∀ x, FormalRingQ0Lat.constCoeffHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'
      (formalCuspRingEquivOfAut ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' g_s⁻¹).asIso.hom
        (orbClosedPt_act_eq _ hfix_q)
        (orbitEmbeddedBundle OC B_orb q).e_cl
        (orbitEmbeddedBundle OC B_orb q).e_cl x) =
      FormalRingQ0Lat.constCoeffHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' x) :
    evalUnitEndTop (formalCuspCocycleEnd
        (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q.toPow.toQuot
          (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫) pkgHT.m pkgHT.hm).linω
        1 g_s ι_q ι_q
        (formalPuncturedCuspIsoOfRingEquiv (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' _ hconst_s)
        (formalPuncturedCuspIsoOfAut_comp_ι
          (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q.toPow.toQuot
            (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫) pkgHT.m pkgHT.hm)
          g_s (orbClosedPt_act_eq _ hfix_q)
          (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' _ _ hconst_s ι_q ι_q hι_q hι_q)
        triv_q triv_q) =
      puncturedCuspGlobalRingHom _ _
        (FormalRingQ0Lat.constHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'
          (cuspDiaRaySign p 1 ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).eDia (QuotientGroup.mk g_s))
            (Quotient.out q))) := by
  obtain ⟨hq, ⟨_, hproj⟩, -⟩ :=
    orbitStab_of_trueCoverStab (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.compQ q)
      (OC.chartOrb q) g_s hfix_q
  obtain ⟨γ_s, hγ_s, hb, hσ_all⟩ := K.hstab_lift g_s hfix_q
  obtain ⟨u, hu, hu_eq⟩ := borel_of_diamondOrbitSubgroup_ratio_unit K.γ_q γ_s hb
  have hd_eq : (diamondOrbitProj P 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx q)) γ_s).1 =
      (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).eDia (QuotientGroup.mk g_s) := by
    have h1 : diamondOrbitProj P 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx q)) γ_s =
        orbitG0Proj (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx q))
          (yTrueActElem (mkTrueSetup P p 𝔫).G 𝔫 (g_s : TrueCoverGroup _ 𝔫)⁻¹
            (OC.orbIdx q) (OC.compQ q)) := by
      rw [← hγ_s]; rfl
    exact congrArg Subtype.val (h1.trans hproj)
  exact cocycle_wt1_eq_of_hasConvCuspSection
    (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q.toPow.toQuot
      (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫) pkgHT.m pkgHT.hm)
    hg (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q))
    (orbitEmbeddedBundle OC B_orb q) hL_ne hU_fin ι_q hι_q triv_q
    (φO : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ)
    (oUnr_hom_injective (mkTrueSetup P p 𝔫) φO) K.η_unr
    (fun τ ↦ liftTriv₁
      (levelCoverOfFieldOpenProj (mkTrueSetup P p 𝔫) 𝔫 (orbitFieldFamμ (mkTrueSetup P p 𝔫).G 𝔫))
      (trueCoverGluedHodgeSheaf P p 𝔫) (K.hη_p τ)
      (cuspGlobTriv₁ P p 𝔫 (OC.orbIdx q) (OC.compQ q) K.γ_q τ))
    g_s (orbClosedPt_act_eq _ hfix_q) hconst_s K.k₀
    ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).eDia (QuotientGroup.mk g_s)) (Quotient.out q) hu
    (((K.γ_q⁻¹ * (γ_s : GL (Fin 2) F) * K.γ_q : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 /
      ((K.γ_q⁻¹ * (γ_s : GL (Fin 2) F) * K.γ_q : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1)
    (hσ_all u hu hu_eq) K.hconv_wt fun k s τ ↦ by
      have hsign_k : borelSign (k : ℤ) (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'
            (K.γ_q⁻¹ * (γ_s : GL (Fin 2) F) * K.γ_q) =
          (cuspDiaRaySign (O := (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O') p 1
            ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).eDia (QuotientGroup.mk g_s))
            (Quotient.out q)) ^ k := by
        rw [borelSign_eq_cuspDiaRaySign_of_diamondOrbit (k : ℤ) hpos K.hcusp_q γ_s hb, hd_eq,
          ← cuspDiaRaySign_pow_eq p k]
      have hact := evalViaTriv₁_cusp_stab_act P p 𝔫 pkgHT.Q.toPow.toQuot pkgHT.m pkgHT.hm
        (OC.orbIdx q) (OC.compQ q) K.hγ_q φO K.η_unr K.hη_p K.hη_over g_s hq γ_s hγ_s hb k s τ
      have hsc : borelSign (k : ℤ) ℂ (K.γ_q⁻¹ * (γ_s : GL (Fin 2) F) * K.γ_q) =
          (φO : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ)
            ((cuspDiaRaySign (O := (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O') p 1
              ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).eDia (QuotientGroup.mk g_s))
              (Quotient.out q)) ^ k) :=
        (map_borelSign (φO : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ) _).symm.trans
          (congrArg _ hsign_k)
      have hpt := congrArg (fun x ↦ evalViaTriv₁ (K.η_unr x)
          (liftTriv₁
            (levelCoverOfFieldOpenProj (mkTrueSetup P p 𝔫) 𝔫
              (orbitFieldFamμ (mkTrueSetup P p 𝔫).G 𝔫))
            (trueCoverGluedHodgeSheaf P p 𝔫) (K.hη_p x)
            (cuspGlobTriv₁ P p 𝔫 (OC.orbIdx q) (OC.compQ q) K.γ_q x)) k s)
        (borelPlus_smul_eq_borelMat_unit hb hu_eq τ)
      exact hact.trans (congrArg₂ (· * ·) hsc hpt)

end OrbitComplexCocycle

end Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
