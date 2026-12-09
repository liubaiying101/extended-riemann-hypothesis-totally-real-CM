module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.CodimTwo
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.DeckAction
public import Lib.HilbertModularForms.Silliman.ConstTerm.OLevelBoundary
import Lib.HilbertModularForms.Geometry.Engine.QuotientOverVeroneseProj

/-!
# Finite Deck Quotient `Y_norm / G` and Level-Cover Constructors

1. Finite deck quotient `quotient (deckAut_Y_norm U c L ρ)` over `Y_tame_unr U c` and
   `Spec U.S.OUnr`: `hasInvariantAffineCover_deckAut`, `quotientToTame`,
   `projection_quotientToTame`, `isReduced_quotient_Y_norm`, `isFinite_projection_deckAut`,
   and `isProper_quotientBase`.
2. Level-cover and boundary constructors: `mkLevelCoverInput_Y_norm`, `mkHodgeSheafOData_pureDeck`,
   `mkHodgeSheafOData_Y_norm`, and `mkOLevelBoundaryData_ofMultiCusp`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits MvPolynomial NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.GAGA Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme

attribute [local instance] MvPolynomial.gradedAlgebra funLeftMulAction

section FiniteDeckQuotient

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Unconditional `HasInvariantAffineCover` for any finite deck group `G` on `Y_norm U c L`
(since `π_norm` is integral, hence affine, and strictly `G`-invariant). -/
theorem hasInvariantAffineCover_deckAut (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (L : Type) [Field L] [Algebra (K_tame_unr U c) L]
    {G : Type} [Group G] [Finite G] (ρ : G →* (L ≃ₐ[K_tame_unr U c] L)) :
    HasInvariantAffineCover (deckAut_Y_norm U c L ρ) := by
  have : IsIntegralHom (π_norm U c L) := isIntegralHom_π_norm U c L
  have : IsAffineHom (π_norm U c L) := inferInstance
  exact hasInvariantAffineCover_of_isAffineHom (π_norm U c L)
    (deckAut_Y_norm_comp_π_norm U c L ρ)

/-- Descended morphism `Y_norm / G ⟶ Y_tame_unr U c` from the finite deck quotient. -/
def quotientToTame (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L]
    {G : Type} [Group G] [Finite G] (ρ : G →* (L ≃ₐ[K_tame_unr U c] L)) :
    quotient (deckAut_Y_norm U c L ρ) ⟶ Y_tame_unr U c :=
  desc (deckAut_Y_norm U c L ρ) (π_norm U c L) (deckAut_Y_norm_comp_π_norm U c L ρ)

theorem projection_quotientToTame (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (L : Type) [Field L] [Algebra (K_tame_unr U c) L]
    {G : Type} [Group G] [Finite G] (ρ : G →* (L ≃ₐ[K_tame_unr U c] L)) :
    projection (deckAut_Y_norm U c L ρ) (hasInvariantAffineCover_deckAut U c L ρ) ≫
        quotientToTame U c L ρ =
      π_norm U c L :=
  projection_desc _ _ _

/-- Structure morphism `Y_norm / G ⟶ Spec U.S.OUnr`. -/
def quotientBase (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L]
    {G : Type} [Group G] [Finite G] (ρ : G →* (L ≃ₐ[K_tame_unr U c] L)) :
    quotient (deckAut_Y_norm U c L ρ) ⟶ Spec (.of U.S.OUnr) :=
  quotientToTame U c L ρ ≫ sY_tame_unr U c

theorem projection_quotientBase (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (L : Type) [Field L] [Algebra (K_tame_unr U c) L]
    {G : Type} [Group G] [Finite G] (ρ : G →* (L ≃ₐ[K_tame_unr U c] L)) :
    projection (deckAut_Y_norm U c L ρ) (hasInvariantAffineCover_deckAut U c L ρ) ≫
        quotientBase U c L ρ =
      sY_norm U c L := by
  rw [quotientBase, ← Category.assoc, projection_quotientToTame, sY_norm]

theorem isReduced_quotient_Y_norm (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (L : Type) [Field L] [Algebra (K_tame_unr U c) L]
    {G : Type} [Group G] [Finite G] (ρ : G →* (L ≃ₐ[K_tame_unr U c] L)) :
    IsReduced (quotient (deckAut_Y_norm U c L ρ)) := by
  let _ : Fintype G := Fintype.ofFinite G
  have : IsReduced (Y_norm U c L) := isReduced_Y_norm U c L
  exact isReduced_quotient G (deckAut_Y_norm U c L ρ) (hasInvariantAffineCover_deckAut U c L ρ)

theorem isFinite_projection_deckAut (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (L : Type) [Field L] [Algebra (K_tame_unr U c) L]
    [FiniteDimensional (K_tame_unr U c) L]
    {G : Type} [Group G] [Fintype G] (ρ : G →* (L ≃ₐ[K_tame_unr U c] L)) :
    IsFinite (projection (deckAut_Y_norm U c L ρ) (hasInvariantAffineCover_deckAut U c L ρ)) := by
  have : IsReduced (Y_norm U c L) := isReduced_Y_norm U c L
  have : IsFinite (f_theta_norm U c L) := isFinite_f_theta_norm U c L
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hfin_π, _⟩ :=
    exists_quotient_ample_bundle_and_projSym U.S.OUnr G (σ_tame U c)
      (deckAut_Y_norm U c L ρ) (deckAut_Y_norm_over U c L ρ)
      (f_theta_norm U c L) (f_theta_norm_over U c L)
  exact hfin_π

theorem isProper_quotientBase (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (L : Type) [Field L] [Algebra (K_tame_unr U c) L]
    [FiniteDimensional (K_tame_unr U c) L]
    {G : Type} [Group G] [Fintype G] (ρ : G →* (L ≃ₐ[K_tame_unr U c] L)) :
    IsProper (quotientBase U c L ρ) := by
  have : IsReduced (Y_norm U c L) := isReduced_Y_norm U c L
  have : IsFinite (f_theta_norm U c L) := isFinite_f_theta_norm U c L
  obtain ⟨vg, hσ, qDesc, _, _, _, _, _, _, _, _, _, hprop_q, hcomm, _⟩ :=
    exists_quotient_ample_bundle_and_projSym U.S.OUnr G (σ_tame U c)
      (deckAut_Y_norm U c L ρ) (deckAut_Y_norm_over U c L ρ)
      (f_theta_norm U c L) (f_theta_norm_over U c L)
  let _ := vg.fintypeT
  have heq : quotientBase U c L ρ = qDesc ≫ Proj.toSpecCoeff (homogeneousSubmodule vg.T U.S.OUnr) := by
    apply TauCeti.InvariantQuotient.hom_ext hσ
    rw [projection_quotientBase, ← Category.assoc, hcomm, Category.assoc]
    have h1 : projToVeronese U.S.OUnr (G → σ_tame U c) G vg ≫
        Proj.toSpecCoeff (homogeneousSubmodule vg.T U.S.OUnr) =
        Proj.toSpecCoeff (homogeneousSubmodule (G → σ_tame U c) U.S.OUnr) :=
      projToVeronese_toSpecCoeff U.S.OUnr (G → σ_tame U c) G vg
    rw [h1, orbitSegreHom, Category.assoc, piSegre_toSpecCoeff]
    exact (orbitProdHom U.S.OUnr G (σ_tame U c) (deckAut_Y_norm U c L ρ)
      (deckAut_Y_norm_over U c L ρ) (f_theta_norm U c L) (f_theta_norm_over U c L)).w.symm
  rw [heq]
  exact hprop_q

end FiniteDeckQuotient

section S7Adapters

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Direct `S7LevelCoverInput p F 𝔫` adapter for `Y_norm U c L` with any finite deck group `G`,
normal subgroup `H₁ ◁ G`, and identification `G ⧸ H₁ ≃* NarrowRayClassGroup 𝔫`. -/
def mkLevelCoverInput_Y_norm {𝔫 : (Ideal (𝓞 F))⁰}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] [FiniteDimensional (K_tame_unr U c) L]
    (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (H₁ : Subgroup G) [H₁.Normal] [Fintype H₁]
    (eDia : (G ⧸ H₁) ≃* NarrowRayClassGroup 𝔫)
    (ρ : G →* (L ≃ₐ[K_tame_unr U c] L)) : S7LevelCoverInput p F 𝔫 where
  E := U.E
  G := G
  H₁ := H₁
  eDia := eDia
  σ := σ_tame U c
  Y' := Y_norm U c L
  instReducedY' := isReduced_Y_norm U c L
  sY' := sY_norm U c L
  σY' := deckAut_Y_norm U c L ρ
  hσY'_over := deckAut_Y_norm_over U c L ρ
  f_theta := f_theta_norm U c L
  instFiniteF := isFinite_f_theta_norm U c L
  hf_over := f_theta_norm_over U c L

/-- Generic pure-deck `S7HodgeSheafOData` adapter: works for ANY `Lcov : S7LevelCoverInput p F 𝔫`
(single component `Y_norm U c L` OR finite disjoint union `∐ c, Y_norm U c (L₁ c)`) whose open
locus `U'` maps `G`-invariantly to a base scheme `B` carrying an invertible sheaf `ω_B`. -/
def mkHodgeSheafOData_pureDeck {𝔫 : (Ideal (𝓞 F))⁰}
    {Lcov : S7LevelCoverInput p F 𝔫} (Q : S7QuotientProjModel Lcov)
    (hNormalY' : IsNormalScheme Lcov.Y')
    (U' : Lcov.Y'.Opens) (hU'_inv : U'.IsInvariant Lcov.σY')
    (hU'_dense : Dense (U' : Set Lcov.Y')) (hU'_codim : ∀ x ∉ U', 2 ≤ Order.coheight x)
    {B : Scheme.{0}} (toB : U'.toScheme ⟶ B)
    (htoB : ∀ g : Lcov.G, (restrictAction Lcov.σY' hU'_inv g).asIso.hom ≫ toB = toB)
    (ω_B : InvertibleSheaf B) (m : ℕ) (hm : 0 < m) :
    S7HodgeSheafOData Lcov Q where
  hNormalY' := hNormalY'
  U' := U'
  hU'_inv := hU'_inv
  hU'_dense := hU'_dense
  hU'_codim := hU'_codim
  ω := (InvertibleSheaf.pullback toB).obj ω_B
  linω := pureDeckLinearization (restrictAction Lcov.σY' hU'_inv) toB htoB ω_B.obj
  m := m
  hm := hm

/-- Instant plug-in `S7HodgeSheafOData` for `mkLevelCoverInput_Y_norm` (`g ≥ 2`). -/
def mkHodgeSheafOData_Y_norm {𝔫 : (Ideal (𝓞 F))⁰} (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] [FiniteDimensional (K_tame_unr U c) L]
    (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (H₁ : Subgroup G) [H₁.Normal] [Fintype H₁]
    (eDia : (G ⧸ H₁) ≃* NarrowRayClassGroup 𝔫)
    (ρ : G →* (L ≃ₐ[K_tame_unr U c] L))
    (Q : S7QuotientProjModel (mkLevelCoverInput_Y_norm U c L G H₁ eDia ρ))
    (m : ℕ) (hm : 0 < m) :
    S7HodgeSheafOData (mkLevelCoverInput_Y_norm U c L G H₁ eDia ρ) Q :=
  mkHodgeSheafOData_pureDeck Q
    (isNormalScheme_Y_norm U c L)
    (U_norm U c L)
    (isInvariant_U_norm U c L ρ)
    (dense_U_norm U c L)
    (fun _ hx ↦ two_le_coheight_Y_norm_boundary hg U c L hx)
    (U_norm_to_unramifiedCurve U c L)
    (restrictDeckAut_U_norm_comp_toUnramifiedCurve U c L ρ)
    (ω_tame_unr U c) m hm

/-- Instant plug-in `S7OLevelBoundaryData` from `MultiCuspTateModel` sections + `S7HodgeSheafOData`
+ `S7CuspMapOInput`. -/
def mkOLevelBoundaryData_ofMultiCusp {𝔫 : (Ideal (𝓞 F))⁰}
    {Lcov : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel Lcov}
    [IsAdicComplete (maximalIdeal Lcov.E.O') Lcov.E.O']
    (hπ_over : projection Lcov.σY' Q.hσ ≫ Q.sBase = Lcov.sY')
    (chart : CuspPUnramFin p 𝔫 → FormalCuspChartData (F := F) Lcov.E.O' Lcov.sY')
    (hsec_dia : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      (chart ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩).section_ ≫
          projection Lcov.σY' Q.hσ =
        (chart ⟨mkAdelicCusp 𝔫 g, hg⟩).section_ ≫ projection Lcov.σY' Q.hσ)
    (hodge : S7HodgeSheafOData Lcov Q)
    (cuspMap : S7CuspMapOInput
      (s7ClosedBoundaryOfSections P Q
        (MultiCuspTateModel.ofLevelCover (P := P) Q hπ_over chart hsec_dia).sec
        (MultiCuspTateModel.ofLevelCover (P := P) Q hπ_over chart hsec_dia).hsec_over
        hsec_dia)
      hodge) :
    S7OLevelBoundaryData P Lcov Q where
  sec := (MultiCuspTateModel.ofLevelCover (P := P) Q hπ_over chart hsec_dia).sec
  hsec_over := (MultiCuspTateModel.ofLevelCover (P := P) Q hπ_over chart hsec_dia).hsec_over
  hsec_dia := hsec_dia
  hodge := hodge
  cuspMap := cuspMap

end S7Adapters

end Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
