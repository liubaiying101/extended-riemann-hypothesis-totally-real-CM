module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelHint
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.StandardCuspHinj
public import Lib.HilbertModularForms.Silliman.ConstTerm.ClosedBoundary
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.EnlargedMAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.FormalCuspChartTransfer
public import Lib.HilbertModularForms.Silliman.ConstTerm.OLevelBoundary
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.FormalRingQ0LatKrullDim
import Mathlib.Tactic.HaveI

/-!
# Multi-Cusp Tate `q`-Series Charts and `O_unr`-Sections at All `p`-Unramified Cusps

1. `FormalCuspChartData.ofPkgStandardCuspData` & `ringKrullDim_stalk_le_ofPkgStandardCuspData`:
   unconditional instantiation on `pkg.Y_unr` from `HigherLevelHint` and `StandardCuspHinj`.
2. `MultiCuspTateModel`:
   parameterizes an abstract normal projective `O`-model `Y` with quotient `π_quot : Y ⟶ Y_base`
   and `FormalCuspChartData` across all `c : CuspPUnramFin p 𝔫`, producing `O`-sections `sec c`,
   `hsec_over`, `hsec_dia`, `S7ClosedBoundaryO`, and `FormalRingQ0Lat` cusp charts (`hinj` + `hint`)
   at every `p`-unramified cusp.
3. `MultiCuspTateModel.ofLevelCover`:
   specialization to `S7LevelCoverInput` + `S7QuotientProjModel` (`Y_base = quotient L.σY'`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsLocalRing Limits NumberField New.Variety.ThetaNull TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp

section PkgInstantiation

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Unconditional `FormalCuspChartData` from `rc-s2-cusp`'s `PkgStandardCuspData` (using
`HigherLevelHint.isIntegral_pkgStandardCuspAdicLift` and
`StandardCuspHinj.injective_pkgStandardCuspAdicLift`). -/
def FormalCuspChartData.ofPkgStandardCuspData
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} {hpad : RMHasPadding F r 1} {i : ℕ}
    {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
    {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
    {hpD : ¬ p ∣ Nat.card (RMLevelIndex P e (r * r * n)) * M * m}
    [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
    {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD}
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (hpb :
      letI : IsDomain (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) :=
        isDomain_cycAway (M * m) _
      letI : IsNoetherianRing (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) :=
        isNoetherianRing_cycAway (M * m) _
      IsPullback pkg.p_unr pkg.toBase_unr (rmMinCompactAugBase G.X G.C_aug)
        (Spec.map (CommRingCat.ofHom S.toUnr)))
    (d : PkgStandardCuspData pkg)
    (ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ)
    (hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r) :
    FormalCuspChartData (F := F) S.OUnr pkg.toBase_unr where
  L := rmLevelTorsionQSubmodule P he hn hr i
  M_hi := rmLevelTorsionQLattice P he hn hr i
  hL := le_rfl
  U := rmLevelTorsionUnitSubgroup P e n r i
  hU := rmLevelTorsionUnitSubgroup_le_totPos P e n r i
  hUL := rmLevelTorsionQSubmodule_smul P he hn hr i
  W := pkg.p_unr ⁻¹ᵁ ((rmMinCompactAugToNull G.X G.C_aug) ⁻¹ᵁ
    ((rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)))
  hW := d.hW₀_unr
  φ := d.φ_unr
  hφ_inj := d.hφ_inj
  hφ_base := d.hφ_base
  c := d.c
  hc_mem := d.hc_mem
  ψ := d.ψ
  hψ_inj := d.hψ_inj
  hψ_germ := d.hψ_germ
  hϖ_compat := d.hϖ_compat
  hint := isIntegral_pkgStandardCuspAdicLift pkg d ζ_T hζ_T
  hinj := injective_pkgStandardCuspAdicLift pkg hpb d ζ_T hζ_T

/-- Krull-dimension bound `ringKrullDim 𝒪_{pkg.Y_unr, d.c} ≤ ringKrullDim T` feeding directly into
`FormalCuspChartData.ofFiniteCover`. -/
theorem FormalCuspChartData.ringKrullDim_stalk_le_ofPkgStandardCuspData
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} {hpad : RMHasPadding F r 1} {i : ℕ}
    {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
    {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
    {hpD : ¬ p ∣ Nat.card (RMLevelIndex P e (r * r * n)) * M * m}
    [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
    {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD}
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (hpb :
      letI : IsDomain (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) :=
        isDomain_cycAway (M * m) _
      letI : IsNoetherianRing (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) :=
        isNoetherianRing_cycAway (M * m) _
      IsPullback pkg.p_unr pkg.toBase_unr (rmMinCompactAugBase G.X G.C_aug)
        (Spec.map (CommRingCat.ofHom S.toUnr)))
    (d : PkgStandardCuspData pkg)
    (ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ)
    (hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r) :
    ringKrullDim (pkg.Y_unr.presheaf.stalk
        (FormalCuspChartData.ofPkgStandardCuspData pkg hpb d ζ_T hζ_T).c) ≤
      ringKrullDim (FormalCuspChartData.ofPkgStandardCuspData pkg hpb d ζ_T hζ_T).T :=
  (ringKrullDim_stalk_le_finrank_add_one pkg hpb d).trans
    finrank_add_one_le_ringKrullDim_rmLevelTorsionQ0Lat

end PkgInstantiation

section MultiCuspModel

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Abstract multi-cusp Tate `q`-series model across ALL `p`-unramified cusps `CuspPUnramFin p 𝔫`
on a normal projective `O`-model `Y` with quotient `π_quot : Y ⟶ Y_base` (cleanly parameterized so
both `rc-s7-d2-norm` and `rc-s7-d2-isog` plug directly in). -/
structure MultiCuspTateModel (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] : Type 2 where
  Y : Scheme.{0}
  toBase : Y ⟶ Spec (.of O)
  Y_base : Scheme.{0}
  sBase : Y_base ⟶ Spec (.of O)
  π_quot : Y ⟶ Y_base
  hπ_over : π_quot ≫ sBase = toBase
  T_proj : Type
  [instFinT : Finite T_proj]
  j_proj : Y_base ⟶ New.ProjSpace T_proj ⨯ Spec (.of O)
  [instClosedJ : IsClosedImmersion j_proj]
  hj_snd : j_proj ≫ Limits.prod.snd = sBase
  chart : CuspPUnramFin p 𝔫 → FormalCuspChartData (F := F) O toBase
  hsec_dia : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
    (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
    (chart ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩).section_ ≫ π_quot =
      (chart ⟨mkAdelicCusp 𝔫 g, hg⟩).section_ ≫ π_quot

attribute [instance] MultiCuspTateModel.instFinT MultiCuspTateModel.instClosedJ

namespace MultiCuspTateModel

variable {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

/-- `O`-section `Spec O ⟶ Y_base` at every `p`-unramified cusp `c : CuspPUnramFin p 𝔫`. -/
def sec (M : MultiCuspTateModel P p 𝔫 O) (c : CuspPUnramFin p 𝔫) : Spec (.of O) ⟶ M.Y_base :=
  (M.chart c).section_ ≫ M.π_quot

theorem hsec_over (M : MultiCuspTateModel P p 𝔫 O) (c : CuspPUnramFin p 𝔫) :
    M.sec c ≫ M.sBase = 𝟙 (Spec (.of O)) := by
  dsimp only [sec]
  rw [Category.assoc, M.hπ_over, (M.chart c).section_over]

theorem sec_closedPoint (M : MultiCuspTateModel P p 𝔫 O) (c : CuspPUnramFin p 𝔫) :
    M.sec c (closedPoint O) = M.π_quot (M.chart c).c := by
  change M.π_quot ((M.chart c).section_ (closedPoint O)) = _
  rw [(M.chart c).section_closedPoint]

/-- Closed cusp boundary subscheme `S7ClosedBoundaryO` built from `M.sec`. -/
def closedBoundary (M : MultiCuspTateModel P p 𝔫 O) :
    S7ClosedBoundaryO O M.sBase p 𝔫 M.sec :=
  letI : Finite (CuspPUnramFin p 𝔫) := finite_cuspPUnramFin P p 𝔫
  mkClosedBoundaryOfSections M.j_proj M.hj_snd M.sec M.hsec_over M.hsec_dia

theorem chart_hint (M : MultiCuspTateModel P p 𝔫 O) (c : CuspPUnramFin p 𝔫) :
    (formalRingQ0LatAdicLiftHom (M.chart c).ψ).IsIntegral :=
  (M.chart c).hint

theorem chart_hinj (M : MultiCuspTateModel P p 𝔫 O) (c : CuspPUnramFin p 𝔫) :
    Function.Injective (formalRingQ0LatAdicLiftHom (M.chart c).ψ) :=
  (M.chart c).hinj

/-- Specialization to `L : S7LevelCoverInput p F 𝔫` and `Q : S7QuotientProjModel L`
(where `Y_base = quotient L.σY'`), given `FormalCuspChartData` at every `c : CuspPUnramFin p 𝔫`
with `G_dia`-invariant quotient sections. -/
def ofLevelCover {L : S7LevelCoverInput p F 𝔫} (Q : S7QuotientProjModel L)
    [IsAdicComplete (maximalIdeal L.E.O') L.E.O']
    (hπ_over : projection L.σY' Q.hσ ≫ Q.sBase = L.sY')
    (chart : CuspPUnramFin p 𝔫 → FormalCuspChartData (F := F) L.E.O' L.sY')
    (hsec_dia : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      (chart ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩).section_ ≫
          projection L.σY' Q.hσ =
        (chart ⟨mkAdelicCusp 𝔫 g, hg⟩).section_ ≫ projection L.σY' Q.hσ) :
    MultiCuspTateModel P p 𝔫 L.E.O' where
  Y := L.Y'
  toBase := L.sY'
  Y_base := quotient L.σY'
  sBase := Q.sBase
  π_quot := projection L.σY' Q.hσ
  hπ_over := hπ_over
  T_proj := Q.T_Ver
  j_proj := Q.j_Ver
  hj_snd := Q.hj_Ver_snd
  chart := chart
  hsec_dia := hsec_dia

end MultiCuspTateModel

end MultiCuspModel

end Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
