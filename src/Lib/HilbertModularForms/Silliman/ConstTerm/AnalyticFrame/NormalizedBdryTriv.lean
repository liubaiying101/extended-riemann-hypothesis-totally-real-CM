module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.BdryTrivTwist
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueCuspCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueCuspMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.TateConstTermNorm
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Prime-to-`p` Cusp Package and Normalized Boundary Trivialization `htrivO₀`

1. `trueCuspPkg`, `trueCuspBdryUnit`: prime-to-`p` cusp representative package
   `mkPrimeToPCuspPackage p 𝔫` and the `cuspB`-only step-`2m` boundary unit `tateBOnlyU₀ pkg m O`
   (`N(J)^{-2m}`, valid for all `p` including `p = 2`).
2. `htriv_bdry_any`, `htriv_bdry_renormalized`, `htrivO₀_of_trueCover`:
   - constructs an initial boundary trivialization `htriv_any` via
     `nonempty_invertibleSheaf_iso_trivial_of_isFinite_over_localRing`;
   - renormalizes `htriv_any` by any `G_dia`-invariant cusp unit family `w : CuspPUnramFin p 𝔫 → Oˣ`
     via `exists_bdryRing_unit_lift_of_diaInvariant` (`BdryTrivTwist.lean`) + mod-`p` cusp
     separation `OC.hsep`;
   - aligns `htrivO₀` to any `G_dia`-invariant family of per-cusp trivializations of `Q.ℒ_even`
     at every `p`-unramified cusp `c`, matching `uBdry := tateBOnlyU₀ OC.pkg m O'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits MonoidalCategory NumberField Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame

/-! ### 1. Prime-to-`p` Cusp Package and `cuspB`-Only Boundary Unit -/

section CuspPackageP0

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Unconditional prime-to-`p` polarization + `p`-unit normalized cusp representative package
(`P0`). -/
def trueCuspPkg (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) : PrimeToPCuspPackage F p 𝔫 :=
  mkPrimeToPCuspPackage p 𝔫

/-- Step-`2m` `cuspB`-only boundary unit `N(J)^{-2m} ∈ Oˣ` (`uBdry`, valid for all `p` incl. `2`). -/
abbrev trueCuspBdryUnit {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (pkg : PrimeToPCuspPackage F p 𝔫) (m : ℕ) (O : Type*) [CommRing O] [Algebra ℤ_[p] O] :
    CuspPUnramFin p 𝔫 → Oˣ :=
  tateBOnlyU₀ pkg m O

theorem trueCuspBdryUnit_diaSetoid {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (pkg : PrimeToPCuspPackage F p 𝔫) (m : ℕ) (O : Type*) [CommRing O] [Algebra ℤ_[p] O]
    {c₁ c₂ : CuspPUnramFin p 𝔫} (hrel : (cuspDiaSetoid p 𝔫).r c₁ c₂) :
    trueCuspBdryUnit pkg m O c₁ = trueCuspBdryUnit pkg m O c₂ := by
  change tateBOnlyWeightU₀Quot pkg (2 * m) O ⟦c₁⟧ = tateBOnlyWeightU₀Quot pkg (2 * m) O ⟦c₂⟧
  rw [Quotient.sound hrel]

end CuspPackageP0

/-! ### 2. Initial and Renormalized Boundary Trivialization `htrivO₀` -/

section NormalizedBdryTriv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- The closed-boundary structure morphism `Spec CB.A_O ⟶ Spec O` is finite. -/
theorem isFinite_bdrySpecMap {O : Type} [CommRing O] {Y_O : Scheme.{0}}
    {s_O : Y_O ⟶ Spec (.of O)} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap O CB.A_O))) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

omit [NumberField.IsTotallyReal F] in
/-- Existence of an initial boundary trivialization of any invertible sheaf `ℒ` on `Y_O` over a
local ring `O`, via `nonempty_invertibleSheaf_iso_trivial_of_isFinite_over_localRing`. -/
theorem nonempty_htriv_bdry_any {O : Type} [CommRing O] [IsLocalRing O] {Y_O : Scheme.{0}}
    {s_O : Y_O ⟶ Spec (.of O)} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) (ℒ : InvertibleSheaf Y_O) :
    Nonempty ((InvertibleSheaf.pullback CB.iBdry_O).obj ℒ ≅ InvertibleSheaf.trivial _) := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap O CB.A_O))) :=
    isFinite_bdrySpecMap CB
  exact nonempty_invertibleSheaf_iso_trivial_of_isFinite_over_localRing
    (Spec.map (CommRingCat.ofHom (algebraMap O CB.A_O))) _

/-- Chosen initial boundary trivialization `htriv_any` on `Spec CB.A_O`. -/
def htriv_bdry_any {O : Type} [CommRing O] [IsLocalRing O] {Y_O : Scheme.{0}}
    {s_O : Y_O ⟶ Spec (.of O)} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) (ℒ : InvertibleSheaf Y_O) :
    (InvertibleSheaf.pullback CB.iBdry_O).obj ℒ ≅ InvertibleSheaf.trivial _ :=
  (nonempty_htriv_bdry_any CB ℒ).some

/-- Restriction of a boundary trivialization `htriv` on `Spec CB.A_O` to the cusp section `sec c`. -/
def pullbackTrivAtCusp {O : Type} [CommRing O] {Y_O : Scheme.{0}}
    {s_O : Y_O ⟶ Spec (.of O)} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) {ℒ : InvertibleSheaf Y_O}
    (htriv : (InvertibleSheaf.pullback CB.iBdry_O).obj ℒ ≅ InvertibleSheaf.trivial _)
    (c : CuspPUnramFin p 𝔫) :
    (InvertibleSheaf.pullback (sec c)).obj ℒ ≅ InvertibleSheaf.trivial (Spec (.of O)) :=
  let g_c : Spec (.of O) ⟶ Spec (.of CB.A_O) :=
    Spec.map (CommRingCat.ofHom (bdryEvalHom CB c))
  let w : CommSq g_c (sec c) CB.iBdry_O (𝟙 Y_O) :=
    ⟨(CB.hsec_factor c).trans (Category.comp_id _).symm⟩
  (InvertibleSheaf.pullback (sec c)).mapIso ((InvertibleSheaf.pullbackId Y_O).symm.app ℒ) ≪≫
    pullbackTrivializationOfCommSq w ℒ htriv

/-- Unit ratio in `Oˣ` comparing the restriction `pullbackTrivAtCusp CB htriv c` against a target
cusp trivialization `htriv_c c : (sec c)^* ℒ ≅ trivial (Spec O)`. -/
def cuspTrivRatioUnit {O : Type} [CommRing O] {Y_O : Scheme.{0}}
    {s_O : Y_O ⟶ Spec (.of O)} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) {ℒ : InvertibleSheaf Y_O}
    (htriv : (InvertibleSheaf.pullback CB.iBdry_O).obj ℒ ≅ InvertibleSheaf.trivial _)
    (htriv_c : ∀ c : CuspPUnramFin p 𝔫,
      (InvertibleSheaf.pullback (sec c)).obj ℒ ≅ InvertibleSheaf.trivial (Spec (.of O)))
    (c : CuspPUnramFin p 𝔫) : Oˣ :=
  Units.map (Scheme.ΓSpecIso (.of O)).hom.hom.toMonoidHom
    (trivAutUnit ((pullbackTrivAtCusp CB htriv c).symm ≪≫ htriv_c c))

omit [NumberField.IsTotallyReal F] in
theorem bdryEvalHom_eq_of_cuspDiaSetoid {O : Type} [CommRing O] {Y_O : Scheme.{0}}
    {s_O : Y_O ⟶ Spec (.of O)} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) {c₁ c₂ : CuspPUnramFin p 𝔫}
    (hrel : (cuspDiaSetoid p 𝔫).r c₁ c₂) :
    bdryEvalHom CB c₁ = bdryEvalHom CB c₂ := by
  ext a
  exact S7ClosedBoundaryO.σ_O_eq_of_cuspDiaSetoid CB a hrel

/-- Renormalizes an initial boundary trivialization `htriv₀` by any `G_dia`-invariant cusp unit
family `w : CuspPUnramFin p 𝔫 → Oˣ` via `exists_bdryRing_unit_lift_of_diaInvariant`. -/
def htriv_bdry_renormalized {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    [Finite (CuspPUnramFin p 𝔫)] {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec)
    (hsep : ∀ c₁ c₂ : CuspPUnramFin p 𝔫, ¬ (cuspDiaSetoid p 𝔫).r c₁ c₂ →
      sec c₁ (closedPoint O) ≠ sec c₂ (closedPoint O))
    {ℒ : InvertibleSheaf Y_O}
    (htriv₀ : (InvertibleSheaf.pullback CB.iBdry_O).obj ℒ ≅ InvertibleSheaf.trivial _)
    (w : CuspPUnramFin p 𝔫 → Oˣ)
    (hw : ∀ c₁ c₂, (cuspDiaSetoid p 𝔫).r c₁ c₂ → w c₁ = w c₂) :
    (InvertibleSheaf.pullback CB.iBdry_O).obj ℒ ≅ InvertibleSheaf.trivial _ :=
  let u_A := (exists_bdryRing_unit_lift_of_diaInvariant CB hsep w hw).choose
  htriv₀ ≪≫ trivialAutOfUnit u_A

/-- Pointwise twist formula for `htriv_bdry_renormalized` on `bdryEvalO`. -/
theorem bdryEvalO_htriv_renormalized {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) [Finite (CuspPUnramFin p 𝔫)]
    (hsep : ∀ c₁ c₂ : CuspPUnramFin p 𝔫, ¬ (cuspDiaSetoid p 𝔫).r c₁ c₂ →
      D.sec c₁ (closedPoint L.E.O') ≠ D.sec c₂ (closedPoint L.E.O'))
    (htriv₀ : (InvertibleSheaf.pullback D.closedBoundary.iBdry_O).obj Q.ℒ_even ≅
      InvertibleSheaf.trivial _)
    (w : CuspPUnramFin p 𝔫 → L.E.O'ˣ)
    (hw : ∀ c₁ c₂, (cuspDiaSetoid p 𝔫).r c₁ c₂ → w c₁ = w c₂)
    (hpos : HPosProp F p 𝔫) (q : ℕ) (r : Fin D.hodge.m)
    (s₀ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤)) :
    bdryEvalO D hpos (htriv_bdry_renormalized D.closedBoundary hsep htriv₀ w hw) q r s₀ =
      cuspPointwiseAct (2 * r.1 + 1 : ℤ) (fun c ↦ (w c : L.E.O') ^ q)
        (bdryEvalO D hpos htriv₀ q r s₀) := by
  have hu_spec := (exists_bdryRing_unit_lift_of_diaInvariant D.closedBoundary hsep w hw).choose_spec
  rw [htriv_bdry_renormalized, bdryEvalO_comp_trivialAutOfUnit D hpos htriv₀ _ q r s₀]
  refine congrArg (fun f ↦ cuspPointwiseAct (2 * r.1 + 1 : ℤ) f _) (funext fun c ↦ ?_)
  exact congrArg (· ^ q) (hu_spec c)

/-- Renormalized boundary trivialization on `levelCoverTrue U 𝔫` built from `htriv_bdry_any` and
a `G_dia`-invariant cusp ratio unit `w` (discharging `hsep` via `OC.hsep`). -/
def htrivO₀_of_trueCover {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux]
    {hpm : ¬ p ∣ m_aux} (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {M_key : ℕ} (Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key)
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (w : CuspPUnramFin p 𝔫 → (levelCoverTrue U 𝔫).E.O'ˣ)
    (hw : ∀ c₁ c₂, (cuspDiaSetoid p 𝔫).r c₁ c₂ → w c₁ = w c₂) :
    (InvertibleSheaf.pullback
      (trueClosedBoundary U 𝔫 OC.toS7OrbitCuspChartData).iBdry_O).obj Q.toPow.toQuot.ℒ_even ≅
    InvertibleSheaf.trivial _ :=
  letI : Finite (CuspPUnramFin p 𝔫) := finite_cuspPUnramFin P p 𝔫
  let CB := trueClosedBoundary U 𝔫 OC.toS7OrbitCuspChartData
  htriv_bdry_renormalized CB (fun _ _ hne ↦ OC.hsep hne)
    (htriv_bdry_any CB Q.toPow.toQuot.ℒ_even) w hw

theorem bdryEvalO_htrivO₀_of_trueCover {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {M_key : ℕ} (Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key)
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot)
    (E : ∀ hpos : HPosProp F p 𝔫,
      S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC.toS7OrbitCuspChartData) H hpos)
    (w : CuspPUnramFin p 𝔫 → (levelCoverTrue U 𝔫).E.O'ˣ)
    (hw : ∀ c₁ c₂, (cuspDiaSetoid p 𝔫).r c₁ c₂ → w c₁ = w c₂)
    (hpos : HPosProp F p 𝔫) (q : ℕ) (r : Fin H.m)
    (s₀ : Γ((TauCeti.tensorPow Q.toPow.toQuot.ℒ_even q).obj ⊗ H.ℰ_O r, ⊤)) :
    let D := mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData H E
    bdryEvalO D hpos (htrivO₀_of_trueCover U 𝔫 Q OC w hw) q r s₀ =
      cuspPointwiseAct (2 * r.1 + 1 : ℤ) (fun c ↦ (w c : (levelCoverTrue U 𝔫).E.O') ^ q)
        (bdryEvalO D hpos (htriv_bdry_any D.closedBoundary Q.toPow.toQuot.ℒ_even) q r s₀) := by
  let _ : Finite (CuspPUnramFin p 𝔫) := finite_cuspPUnramFin P p 𝔫
  intro D
  have hu_spec := (exists_bdryRing_unit_lift_of_diaInvariant D.closedBoundary
    (fun _ _ hne ↦ OC.hsep hne) w hw).choose_spec
  refine (bdryEvalO_comp_trivialAutOfUnit D hpos
    (htriv_bdry_any D.closedBoundary Q.toPow.toQuot.ℒ_even) _ q r s₀).trans ?_
  refine congrArg (fun f ↦ cuspPointwiseAct (2 * r.1 + 1 : ℤ) f _) (funext fun c ↦ ?_)
  exact congrArg (· ^ q) (hu_spec c)

end NormalizedBdryTriv

end Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
