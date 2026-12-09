module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspStalks
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.GenericFiberCuspStalks
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspFiniteFreeStalk
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspSplitBaseChange
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalSectionsConstant
import Mathlib.Tactic.HaveI

/-!
# `O_unr`-Level Cusp Splittings and Proof of `cuspSplit`

Reduces `cuspSplit` on every `Y_{extRing L.E R}` at every boundary point (both closed char `p`
and generic char `0`) to `O_unr`-level formal cusp-chart comparisons:
1. `isProjectiveOver_quotient`: `quotient L.σY'` is projective over `L.E.O'`.
2. `globalSection_map_formalQSeries_domain_eq_const`: for any integral domain `A` over a Noetherian
   domain `O` (covering simultaneously `A = O_unr`, `A = FractionRing O_unr`, and
   `A = ResidueField O_unr`), every global section `a ∈ Γ(Y, ⊤)` of a projective `O`-scheme maps to
   a constant `q`-series under any `O`-compatible ring hom `Γ(Y, ⊤) →+* FormalQSeries F M A`.
3. `S7OLevelCuspChartInput D hpos r y`: `O_unr`-level completed-stalk comparison at a cusp section
   point `y ∈ ⋃ c, Set.range (D.sec c).base` (`heℰ_smul` and `he𝒬_smul` follow automatically
   from `globalSection_map_formalQSeries_domain_eq_const`).
4. `S7OLevelCuspChartInput.cuspSplitO` & `cuspSplit_of_oLevel_charts`: proves `D.CuspSplitO` and
   applies `D.cuspSplit_of_oLevel_unconditional` to establish `cuspSplit` on every `Y_{R'}`.
5. `closedCuspChart_stabInvariants_equiv` & `genericCuspChart_stabInvariants_equiv`:
   adapters from `BaseChange.CuspChartData` and `BaseChange.GenericCuspChartData` with
   `formalRingQ0Lat_stabInvariants_equiv` into `FormalRingQ0Lat` completed-stalk homomorphisms.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing Limits NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
  New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] instAlgebra_O'_extRing instAlgebra_R'_bdryExtRing

section ProjectiveGlobalConstant

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `Y_base = quotient L.σY'` is projective over `L.E.O'`. -/
theorem isProjectiveOver_quotient {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (L : S7LevelCoverInput p F 𝔫) (Q : S7QuotientProjModel L) :
    letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
    (quotient L.σY').IsProjectiveOver L.E.O' := by
  let _ : Fintype Q.T_Ver := Fintype.ofFinite Q.T_Ver
  let _ : Module.Finite L.E.O' (Q.T_Ver →₀ L.E.O') :=
    Module.Finite.equiv (Finsupp.linearEquivFunOnFinite L.E.O' L.E.O' Q.T_Ver).symm
  let _ : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
  let jSym := projSymImmersionExplicit L.E.O' Q.T_Ver Q.j_Ver
  have : jSym.IsOver (Spec (.of L.E.O')) :=
    ⟨(projSymImmersionExplicit_projToSpec L.E.O' Q.T_Ver Q.j_Ver).trans Q.hj_Ver_snd⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion L.E.O' jSym

/-- Extension of `globalSection_map_formalQSeries_eq_const` to ANY integral domain `A` over a
Noetherian domain `O` (covering `A = O_unr`, `A = FractionRing O_unr`, and `A = ResidueField O_unr`
uniformly). -/
theorem globalSection_map_formalQSeries_domain_eq_const
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {O A : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O]
    [CommRing A] [IsDomain A] [Algebra O A]
    (Y : Scheme.{0}) [Y.Over (Spec (.of O))] [Y.IsProjectiveOver O]
    (φ : Γ(Y, ⊤) →+* FormalQSeries F M A)
    (hφO : ∀ r : O, φ (((Y.baseRingToStructurePresheaf O).app (op ⊤)).hom r) =
      FormalQSeries.constHom (algebraMap O A r))
    (a : Γ(Y, ⊤)) :
    φ a = FormalQSeries.constHom (FormalQSeries.constCoeffHom (φ a)) := by
  let _ : Algebra O Γ(Y, ⊤) := ((Y.baseRingToStructurePresheaf O).app (op ⊤)).hom.toAlgebra
  have : Module.Finite O Γ(Y, ⊤) := moduleFinite_globalSections_of_isProjectiveOver O Y
  have hint_a : IsIntegral O a := (Algebra.IsIntegral.of_finite O Γ(Y, ⊤)).isIntegral a
  let _ : Algebra O (FormalQSeries F M A) :=
    ((FormalQSeries.constHom (F := F) (M := M) (R := A)).comp (algebraMap O A)).toAlgebra
  let φAlg : Γ(Y, ⊤) →ₐ[O] FormalQSeries F M A :=
    { φ with commutes' := fun r ↦ hφO r }
  have hintO : IsIntegral O (φ a) := hint_a.map φAlg
  have hintA : IsIntegral A (φ a) := by
    obtain ⟨p, hp_monic, hp_eval⟩ := hintO
    refine ⟨p.map (algebraMap O A), hp_monic.map (algebraMap O A), ?_⟩
    rw [Polynomial.eval₂_map]
    exact hp_eval
  exact isIntegral_formalQSeries_eq_const hintA

end ProjectiveGlobalConstant

section OLevelCuspChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Minimal `O_unr`-level completed-stalk comparison at a cusp section point `y : quotient L.σY'`
(either closed char `p` with `R_i i = L.E.O'`, or generic char `0` with
`R_i i = FractionRing L.E.O'`). Global-section scalar compatibility (`heℰ_smul`, `he𝒬_smul`) is
NOT required as input — it is derived automatically from projectivity of `quotient L.σY'` via
`globalSection_map_formalQSeries_domain_eq_const`. -/
structure S7OLevelCuspChartInput {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q)
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (r : Fin D.hodge.m) (y : ↥(quotient L.σY')) : Type 1 where
  I : Type
  Lat : I → Submodule ℤ F
  M_hi : I → (FractionalIdeal (𝓞 F)⁰ F)ˣ
  hLat : ∀ i, Lat i ≤ ((M_hi i : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ
  U : I → Subgroup (𝓞 F)ˣ
  hU : ∀ i, U i ≤ NumberField.totallyPositiveIntegerUnits (K := F)
  hUL : ∀ i, ∀ u ∈ U i, ∀ ν ∈ Lat i, ((u : (𝓞 F)ˣ) : F) * ν ∈ Lat i
  R_i : I → Type
  [instCommRingRi : ∀ i, CommRing (R_i i)]
  [instDomainRi : ∀ i, IsDomain (R_i i)]
  [instAlgRi : ∀ i, Algebra L.E.O' (R_i i)]
  ρ_ring : ∀ i,
    AdicCompletion (IsLocalRing.maximalIdeal ((quotient L.σY').presheaf.stalk y))
        ((quotient L.σY').presheaf.stalk y) →+*
      FormalRingQ0Lat (Lat i) (M_hi i) (hLat i) (U i) (hU i) (hUL i) (R_i i)
  hρ_ring_O : ∀ i (c : L.E.O'),
    (ρ_ring i (globalToCompletedStalk (quotient L.σY') y
        (Q.sBase.appTop ((Scheme.ΓSpecIso (.of L.E.O')).inv c)))).1.1 =
      FormalQSeries.constHom (algebraMap L.E.O' (R_i i) c)
  ρFR : NarrowRayClassGroup 𝔫 →* AddMonoid.End
    (∀ i, FormalRingQ0Lat (Lat i) (M_hi i) (hLat i) (U i) (hU i) (hUL i) (R_i i))
  ρR : NarrowRayClassGroup 𝔫 →* AddMonoid.End (∀ i, R_i i)
  hconst_eq : ∀ g (x : ∀ i, R_i i) i,
    (ρFR g (fun j ↦ formalRingQ0LatConstSplit (L := Lat j) (M_hi := M_hi j) (hL := hLat j)
      (U := U j) (hU := hU j) (hUL := hUL j) (R_i j) (x j)) i).1.1 =
      FormalQSeries.constHom ((ρR g x) i)
  eℰ : AdicCompletion (IsLocalRing.maximalIdeal ((quotient L.σY').presheaf.stalk y))
      ((D.hodge.ℰ_O r).presheaf.stalk y) ≃+
    (∀ i, FormalRingQ0Lat (Lat i) (M_hi i) (hLat i) (U i) (hU i) (hUL i) (R_i i))
  e𝒬 :
    letI := cuspBdryModule (2 * r.1 + 1 : ℤ) D.closedBoundary.σ_O
    AdicCompletion (IsLocalRing.maximalIdeal ((quotient L.σY').presheaf.stalk y))
      ((cuspSkyscraperSheaf D.closedBoundary.iBdry_O
        (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 L.E.O')).presheaf.stalk y) ≃+ (∀ i, R_i i)
  heℰ_act : ∀ (a : AdicCompletion (IsLocalRing.maximalIdeal ((quotient L.σY').presheaf.stalk y))
      ((quotient L.σY').presheaf.stalk y)) x i,
    (eℰ (a • x) i).1.1 = (ρ_ring i a).1.1 * (eℰ x i).1.1
  he𝒬_act : ∀ (a : AdicCompletion (IsLocalRing.maximalIdeal ((quotient L.σY').presheaf.stalk y))
      ((quotient L.σY').presheaf.stalk y)) x i,
    e𝒬 (a • x) i = FormalQSeries.constCoeffHom (ρ_ring i a).1.1 * e𝒬 x i
  heℰ_eq : ∀ g x,
    eℰ (adicCompletionAction _ (stalkAction y (D.hodge.ρℰ_O r)) g x) = ρFR g (eℰ x)
  he𝒬_eq :
    letI := cuspBdryModule (2 * r.1 + 1 : ℤ) D.closedBoundary.σ_O
    ∀ g x,
      e𝒬 (adicCompletionAction _ (stalkAction y
        (cuspSkyscraperAction D.closedBoundary.iBdry_O
          (cuspBdryDiamondAction (2 * r.1 + 1 : ℤ) D.closedBoundary.σ_O D.closedBoundary.hσ_O_dia)))
        g x) = ρR g (e𝒬 x)
  hcomm :
    letI := cuspBdryModule (2 * r.1 + 1 : ℤ) D.closedBoundary.σ_O
    ∀ x i,
      FormalQSeries.constCoeffHom (eℰ x i).1.1 =
        e𝒬 (AdicCompletion.map _ ((D.cuspMap.φ_O hpos r).stalkₗ y) x) i

attribute [instance] S7OLevelCuspChartInput.instCommRingRi
  S7OLevelCuspChartInput.instDomainRi S7OLevelCuspChartInput.instAlgRi

/-- Automatic discharge of `D.CuspSplitO hpos r y` from `S7OLevelCuspChartInput`:
projectivity of `quotient L.σY'` forces every global section `a ∈ Γ(quotient L.σY', ⊤)` to act by
constant series in `FormalRingQ0Lat ... (R_i i)`. -/
theorem S7OLevelCuspChartInput.cuspSplitO {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    {D : S7OLevelBoundaryData P L Q}
    {hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F)}
    {r : Fin D.hodge.m} {y : ↥(quotient L.σY')}
    (C : S7OLevelCuspChartInput D hpos r y) :
    D.CuspSplitO hpos r y := by
  let _ : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
  have : (quotient L.σY').IsProjectiveOver L.E.O' := isProjectiveOver_quotient L Q
  let _ := cuspBdryModule (2 * r.1 + 1 : ℤ) D.closedBoundary.σ_O
  let valQSeries (i : C.I) :
      FormalRingQ0Lat (C.Lat i) (C.M_hi i) (C.hLat i) (C.U i) (C.hU i) (C.hUL i) (C.R_i i) →+*
        FormalQSeries F (C.M_hi i) (C.R_i i) :=
    (Subring.subtype _).comp (Subring.subtype _)
  let φ_glob (i : C.I) : Γ(quotient L.σY', ⊤) →+* FormalQSeries F (C.M_hi i) (C.R_i i) :=
    ((valQSeries i).comp (C.ρ_ring i)).comp (globalToCompletedStalk (quotient L.σY') y)
  have hφ_const (i : C.I) (a : Γ(quotient L.σY', ⊤)) :
      φ_glob i a = FormalQSeries.constHom (FormalQSeries.constCoeffHom (φ_glob i a)) := by
    refine globalSection_map_formalQSeries_domain_eq_const (O := L.E.O') (quotient L.σY')
      (φ_glob i) (fun c ↦ ?_) a
    have hbase : (((quotient L.σY').baseRingToStructurePresheaf L.E.O').app (op ⊤)).hom c =
        Q.sBase.appTop ((Scheme.ΓSpecIso (.of L.E.O')).inv c) := by
      rw [Scheme.baseRingToStructurePresheaf_app_top]
      exact Scheme.Modules.baseRingToGlobalSections_apply L.E.O' (quotient L.σY') c
    rw [hbase]
    exact C.hρ_ring_O i c
  let σ (i : C.I) : Γ(quotient L.σY', ⊤) →+* C.R_i i :=
    FormalQSeries.constCoeffHom.comp (φ_glob i)
  exact exists_hsplit_at_cusp_of_formalRingQ0Lat D.closedBoundary.iBdry_O (D.hodge.ρℰ_O r)
    (tildeAction (cuspBdryDiamondAction (2 * r.1 + 1 : ℤ) D.closedBoundary.σ_O
      D.closedBoundary.hσ_O_dia))
    (D.cuspMap.φ_O hpos r) y C.Lat C.M_hi C.hLat C.U C.hU C.hUL C.R_i σ C.ρFR C.ρR
    C.hconst_eq C.eℰ C.e𝒬
    (fun a x i ↦ by
      rw [C.heℰ_act]
      exact congrArg (· * (C.eℰ x i).1.1) (hφ_const i a))
    (fun a x i ↦ C.he𝒬_act _ x i)
    C.heℰ_eq C.he𝒬_eq C.hcomm

/-- **Full discharge of `cuspSplit` on every `Y_{extRing L.E R}`** (both closed char `p` and
generic char `0` boundary points) from `O_unr`-level `S7OLevelCuspChartInput` at cusp section
points. -/
theorem cuspSplit_of_oLevel_charts {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q)
    (hCharts : ∀ hpos (r : Fin D.hodge.m) (y : ↥(quotient L.σY')),
      y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (D.sec c).base →
        Nonempty (S7OLevelCuspChartInput D hpos r y))
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (r : Fin D.hodge.m)
    (y' : (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).Y)
    (hy' : y' ∈ Set.range (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).iBdry.base) :
    (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).CuspSplit r y' :=
  D.cuspSplit_of_oLevel_unconditional (fun hpos' r' y hy ↦ (hCharts hpos' r' y hy).some.cuspSplitO)
    R hpos r y' hy'

end OLevelCuspChart

section TrackS2Adapters

def comapEquivTrans {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (e₁ : A ≃+* B) (S : Subring B) (e₂ : S ≃+* C) :
    Subring.comap e₁.toRingHom S ≃+* C where
  toFun x := e₂ ⟨e₁ x.1, x.2⟩
  invFun y := ⟨e₁.symm (e₂.symm y).1, by
    change e₁ (e₁.symm (e₂.symm y).1) ∈ S
    rw [e₁.apply_symm_apply]; exact (e₂.symm y).2⟩
  left_inv x := Subtype.ext <| by
    change e₁.symm (e₂.symm (e₂ ⟨e₁ x.1, x.2⟩)).1 = x.1
    rw [e₂.symm_apply_apply]; exact e₁.symm_apply_apply x.1
  right_inv y := by
    change e₂ ⟨e₁ (e₁.symm (e₂.symm y).1), _⟩ = y
    have h : (⟨e₁ (e₁.symm (e₂.symm y).1), by
      rw [e₁.apply_symm_apply]; exact (e₂.symm y).2⟩ : S) = e₂.symm y :=
      Subtype.ext (e₁.apply_symm_apply _)
    rw [h, e₂.apply_symm_apply]
  map_mul' x₁ x₂ :=
    (congrArg e₂ (Subtype.ext (map_mul e₁ x₁.1 x₂.1))).trans
      (map_mul e₂ ⟨e₁ x₁.1, x₁.2⟩ ⟨e₁ x₂.1, x₂.2⟩)
  map_add' x₁ x₂ :=
    (congrArg e₂ (Subtype.ext (map_add e₁ x₁.1 x₂.1))).trans
      (map_add e₂ ⟨e₁ x₁.1, x₁.2⟩ ⟨e₁ x₂.1, x₂.2⟩)

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Track `S2` closed-cusp adapter: composes `CuspChartData pkg c` (`BaseChange/CuspStalks.lean`)
with `formalRingQ0Lat_stabInvariants_equiv` (`CuspStabilizerInvariants.lean`) to identify the
stabilizer-invariant completed stalk with `FormalRingQ0Lat L_small ... U₁ S.OUnr` (no division by
`|Stab|`). -/
def closedCuspChart_stabInvariants_equiv
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}
    {hpad : RMHasPadding F r 1} {i : ℕ}
    {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
    {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
    {hpD : ¬ p ∣ (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)}
    [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
    {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD}
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (c : pkg.Y_unr) (hc : CuspChartData pkg c)
    {L_small : Submodule ℤ F} (hL_le : L_small ≤ hc.L)
    {U₁ : Subgroup (𝓞 F)ˣ} (hle : hc.U_sub ≤ U₁)
    (hU₁ : U₁ ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL_small : ∀ u ∈ U₁, ∀ ν ∈ L_small, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_small)
    (hUL_big : ∀ u ∈ U₁, ∀ ν ∈ hc.L, ((u : (𝓞 F)ˣ) : F) * ν ∈ hc.L)
    {N : Type*} (χ : N → PosSupport hc.M_hi → S.OUnrˣ)
    (hχ_zero : ∀ t, χ t (PosSupport.zero hc.M_hi) = 1)
    (hχ_add : ∀ t ν₁ ν₂, χ t (PosSupport.add ν₁ ν₂) = χ t ν₁ * χ t ν₂)
    (hχ_triv : ∀ t ν, ν.1 ∈ L_small → χ t ν = 1)
    (hχ_sep : ∀ ν, ν.1 ∈ hc.L → ν.1 ∉ L_small → ∃ t : N, IsUnit ((χ t ν : S.OUnr) - 1)) :
    let eC := cuspStalkEquivFormalRingQ0Lat pkg c hc
    let invSub :=
      formalRingQ0LatTransInvariants (L_big := hc.L) (M_hi := hc.M_hi) (hL_big := hc.hL_hi)
          (U := hc.U_sub) (hU := hle.trans hU₁) (hUL_big := fun u hu ↦ hUL_big u (hle hu))
          χ hχ_zero hχ_add ⊓
        formalRingQ0LatUnitInvariants (L := hc.L) (M_hi := hc.M_hi) (hL := hc.hL_hi) hle
          (hU₁ := hU₁) (hUL₁ := hUL_big) S.OUnr
    Subring.comap eC.toRingHom invSub ≃+*
      FormalRingQ0Lat L_small hc.M_hi (hL_le.trans hc.hL_hi) U₁ hU₁ hUL_small S.OUnr :=
  comapEquivTrans (cuspStalkEquivFormalRingQ0Lat pkg c hc) _
    (formalRingQ0Lat_stabInvariants_equiv hL_le hle (hU₁ := hU₁) (hUL_small := hUL_small)
      (hUL_big := hUL_big) χ hχ_zero hχ_add hχ_triv hχ_sep)

/-- Track `S2` generic-cusp adapter: composes `GenericCuspChartData pkg c`
(`BaseChange/GenericFiberCuspStalks.lean`) with `formalRingQ0Lat_stabInvariants_equiv` over
`FractionRing S.OUnr`. -/
def genericCuspChart_stabInvariants_equiv
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}
    {hpad : RMHasPadding F r 1} {i : ℕ}
    {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
    {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
    {hpD : ¬ p ∣ (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)}
    [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
    {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD}
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (c : GenericFiberBaseChange pkg) (hc : GenericCuspChartData pkg c)
    {L_small : Submodule ℤ F} (hL_le : L_small ≤ hc.L)
    {U₁ : Subgroup (𝓞 F)ˣ} (hle : hc.U_sub ≤ U₁)
    (hU₁ : U₁ ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL_small : ∀ u ∈ U₁, ∀ ν ∈ L_small, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_small)
    (hUL_big : ∀ u ∈ U₁, ∀ ν ∈ hc.L, ((u : (𝓞 F)ˣ) : F) * ν ∈ hc.L)
    {N : Type*} (χ : N → PosSupport hc.M_hi → (FractionRing S.OUnr)ˣ)
    (hχ_zero : ∀ t, χ t (PosSupport.zero hc.M_hi) = 1)
    (hχ_add : ∀ t ν₁ ν₂, χ t (PosSupport.add ν₁ ν₂) = χ t ν₁ * χ t ν₂)
    (hχ_triv : ∀ t ν, ν.1 ∈ L_small → χ t ν = 1)
    (hχ_sep : ∀ ν, ν.1 ∈ hc.L → ν.1 ∉ L_small →
      ∃ t : N, IsUnit ((χ t ν : FractionRing S.OUnr) - 1)) :
    let eC := genericFiberCuspStalkEquivFormalRingQ0Lat pkg c hc
    let invSub :=
      formalRingQ0LatTransInvariants (L_big := hc.L) (M_hi := hc.M_hi) (hL_big := hc.hL_hi)
          (U := hc.U_sub) (hU := hle.trans hU₁) (hUL_big := fun u hu ↦ hUL_big u (hle hu))
          χ hχ_zero hχ_add ⊓
        formalRingQ0LatUnitInvariants (L := hc.L) (M_hi := hc.M_hi) (hL := hc.hL_hi) hle
          (hU₁ := hU₁) (hUL₁ := hUL_big) (FractionRing S.OUnr)
    Subring.comap eC.toRingHom invSub ≃+*
      FormalRingQ0Lat L_small hc.M_hi (hL_le.trans hc.hL_hi) U₁ hU₁ hUL_small
        (FractionRing S.OUnr) :=
  comapEquivTrans (genericFiberCuspStalkEquivFormalRingQ0Lat pkg c hc) _
    (formalRingQ0Lat_stabInvariants_equiv hL_le hle (hU₁ := hU₁) (hUL_small := hUL_small)
      (hUL_big := hUL_big) χ hχ_zero hχ_add hχ_triv hχ_sep)

end TrackS2Adapters

end Lib.HilbertModularForms.Silliman.ConstTerm
