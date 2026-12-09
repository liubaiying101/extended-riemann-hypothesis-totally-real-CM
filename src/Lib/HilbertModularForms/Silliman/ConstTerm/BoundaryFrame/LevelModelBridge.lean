module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeThetaBaseO
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeThetaIsoO
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.EnlargedMAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.TateConstTermNorm
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.CompositumField
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.DeckAction
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.QuotientAdapter
import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.CodimTwo
import Mathlib.Tactic.HaveI

/-!
# Normalized Model `Y₁^p(𝔫)_μ`, Roots of Unity, Hodge–Theta Comparison, and Tate Norm

Combines `NormModel`, `NormScheme`, `EnlargedMAux`, `TateConstTermNorm`, and `HodgeThetaIsoO` on
`Design2Setup P p 𝔫`:
1. `primeToPNorm_eq_primeToPAbsNorm` & `exists_primitiveRoot_OUnr_of_dvd_primeToPNorm`:
   primitive `d`-th roots of unity in `U.S.OUnrˣ` with `IsUnit (ζ^a - 1)` for all `d ∣ primeToPNorm p 𝔫`.
2. `Y1_norm`, `π1_norm`, `sY1_norm`, `U1_norm`, `ω1_norm`, `ℒ1_even_norm`, `dPrinAct_Y1_norm`,
   `linω1_norm`, `linℒ1_even_norm`: normalized `Y₁^p(𝔫)_μ` scheme over `Y_tame_unr U c` with
   normality, integrality, finiteness, properness, flatness, G-ring stalks, ample `ℒ1_even_norm`,
   boundary codimension `≥ 2`, and pure-deck `D_prin(𝔓)`-linearization.
3. `pullback_f_theta_norm_twistingOne`, `pullback_U_norm_ℒ_even_norm`,
   `exists_hodge_theta_iso_Y_norm_odd`, `pullback_quotient_ℒ_even_hodge_Y_norm_odd`:
   integral Hodge–theta and `f_theta_norm^* 𝒪(1)` / `π^* ℒ_even` comparisons on `U_norm U c L`.
4. `tateU₀_unr`, `tateUNorm_unr` (`_K1`, `_borel`, `_dia`), `htate_norm_unr`:
   `U.S.OUnr`-specialized Tate constant-term `p`-unit normalization.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits MonoidalCategory MvPolynomial NumberField
  TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.GlobalNumberFields
  TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.GAGA Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

attribute [local instance] MvPolynomial.gradedAlgebra

section EnlargedRootsBridge

variable {F : Type} [Field F] [NumberField F]

/-- `NormModel.primeToPNorm` and `MultiCusp.primeToPAbsNorm` are definitionally equal. -/
theorem primeToPNorm_eq_primeToPAbsNorm (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    primeToPNorm p 𝔫 = primeToPAbsNorm p 𝔫 := rfl

theorem primeToPNorm_eq_enlargedMAux_one (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    primeToPNorm p 𝔫 = enlargedMAux p 𝔫 1 :=
  (one_mul _).symm

/-- Every divisor `d ∣ primeToPNorm p 𝔫` admits a primitive `d`-th root of unity `ζ ∈ U.S.OUnrˣ`
with `IsUnit (d : U.S.OUnr)` and `IsUnit (ζ^a - 1)` whenever `¬ d ∣ a`, directly on any
`U : Design2Setup P p 𝔫`. -/
theorem exists_primitiveRoot_OUnr_of_dvd_primeToPNorm [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (U : Design2Setup P p 𝔫) {d : ℕ} (hd : d ∣ primeToPNorm p 𝔫) :
    ∃ ζ : U.S.OUnrˣ,
      IsPrimitiveRoot (ζ : U.S.OUnr) d ∧
      IsUnit (d : U.S.OUnr) ∧
      (∀ (a : ℕ), ¬ d ∣ a → IsUnit ((ζ : U.S.OUnr) ^ a - 1)) ∧
      (∀ (a : ℤ), ¬ (d : ℤ) ∣ a → IsUnit (((ζ ^ a : U.S.OUnrˣ) : U.S.OUnr) - 1)) := by
  have hd_all : d ∣ U.G.M_glob * primeToPNorm p 𝔫 := hd.trans (dvd_mul_left _ _)
  obtain ⟨ζ, hprim, hnat, hz⟩ := exists_primitiveRoot_OUnr_of_dvd U hd_all
  exact ⟨ζ, hprim, isUnit_natCast_OUnr_of_dvd U hd_all, hnat, hz⟩

end EnlargedRootsBridge

section ConcreteY1Norm

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- `Y_tame_unr U c` function-field algebra structure on `L1 U c` matching `K_tame_unr U c`. -/
abbrev L1Field (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) : Type :=
  letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  letI : Algebra (K_tame_unr U c) (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  ↥(L1 U c)

instance instField_L1Field (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    Field (L1Field U c) := by
  dsimp only [L1Field]
  let : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  let : Algebra (K_tame_unr U c) (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  infer_instance

instance instAlgebra_L1Field (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    Algebra (K_tame_unr U c) (L1Field U c) := by
  dsimp only [L1Field]
  let : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  let : Algebra (K_tame_unr U c) (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  infer_instance

instance instFiniteDimensional_L1Field (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    FiniteDimensional (K_tame_unr U c) (L1Field U c) :=
  finiteDimensional_L1 U c

/-- Concrete Design 2 normalized scheme `Y₁^p(𝔫)_μ(c) := Y_norm U c (L1 U c)` over `Spec U.S.OUnr`. -/
abbrev Y1_norm (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) : Scheme.{0} :=
  Y_norm U c (L1Field U c)

/-- Finite normalization morphism `Y1_norm U c ⟶ Y_tame_unr U c`. -/
abbrev π1_norm (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    Y1_norm U c ⟶ Y_tame_unr U c :=
  π_norm U c (L1Field U c)

/-- Proper flat structure morphism `Y1_norm U c ⟶ Spec U.S.OUnr`. -/
abbrev sY1_norm (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    Y1_norm U c ⟶ Spec (.of U.S.OUnr) :=
  sY_norm U c (L1Field U c)

/-- Dense codimension-`≥ 2` abelian open locus `U1_norm U c ⊆ Y1_norm U c`. -/
abbrev U1_norm (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) : (Y1_norm U c).Opens :=
  U_norm U c (L1Field U c)

/-- Pulled-back Hodge line bundle `ω1_norm U c` on `(U1_norm U c).toScheme`. -/
abbrev ω1_norm (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    InvertibleSheaf (U1_norm U c).toScheme :=
  ω_norm U c (L1Field U c)

/-- Ample even-weight theta-null line bundle `ℒ1_even_norm U c` on `Y1_norm U c`. -/
abbrev ℒ1_even_norm (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    InvertibleSheaf (Y1_norm U c) :=
  ℒ_even_norm U c (L1Field U c)

/-- Pure-deck `D_prin(𝔓)`-action on `Y1_norm U c` over `Y_tame_unr U c`. -/
def dPrinAct_Y1_norm (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    (narrowRayToNarrowClass (pPartIdeal p 𝔫)).ker →* Aut (Y1_norm U c) :=
  deckAut_Y_norm U c (L1Field U c) (L1_dPrinAct U c)

/-- Pure-deck `D_prin(𝔓)`-linearization on `ω1_norm U c`. -/
def linω1_norm (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    SheafLinearization
      (restrictAction (dPrinAct_Y1_norm U c) (isInvariant_U_norm U c (L1Field U c) (L1_dPrinAct U c)))
      (ω1_norm U c).obj :=
  linω_norm U c (L1Field U c) (L1_dPrinAct U c)

/-- Pure-deck `D_prin(𝔓)`-linearization on `ℒ1_even_norm U c`. -/
def linℒ1_even_norm (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    SheafLinearization (dPrinAct_Y1_norm U c) (ℒ1_even_norm U c).obj :=
  linℒ_even_norm U c (L1Field U c) (L1_dPrinAct U c)

theorem isNormalScheme_Y1_norm (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    IsNormalScheme (Y1_norm U c) :=
  isNormalScheme_Y_norm U c (L1Field U c)

theorem isIntegral_Y1_norm (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    AlgebraicGeometry.IsIntegral (Y1_norm U c) :=
  isIntegral_Y_norm U c (L1Field U c)

theorem isFinite_π1_norm (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    IsFinite (π1_norm U c) :=
  isFinite_π_norm U c (L1Field U c)

theorem isProper_sY1_norm (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    IsProper (sY1_norm U c) :=
  isProper_sY_norm U c (L1Field U c)

theorem flat_sY1_norm (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    Flat (sY1_norm U c) :=
  flat_sY_norm U c (L1Field U c)

theorem isGRing_stalk_Y1_norm (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F)
    (x : Y1_norm U c) : IsGRing ((Y1_norm U c).presheaf.stalk x) :=
  isGRing_stalk_Y_norm U c (L1Field U c) x

theorem isAmple_ℒ1_even_norm (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    (LineBundleClass.mk (ℒ1_even_norm U c)).IsAmple :=
  isAmple_ℒ_even_norm U c (L1Field U c)

theorem two_le_coheight_Y1_norm_boundary (hg : 2 ≤ Module.finrank ℚ F)
    (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) {x : Y1_norm U c} (hx : x ∉ U1_norm U c) :
    2 ≤ Order.coheight x :=
  two_le_coheight_Y_norm_boundary hg U c (L1Field U c) hx

theorem dense_U1_norm (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    Dense (U1_norm U c : Set (Y1_norm U c)) :=
  dense_U_norm U c (L1Field U c)

end ConcreteY1Norm

section HodgeThetaNormBridge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `unramifiedCurve U c` is unconditionally integral for ANY `U : S7CommonUnramifiedSetup`. -/
theorem isIntegral_unramifiedCurve_unconditional (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : AlgebraicGeometry.IsIntegral (unramifiedCurve U c) :=
  isIntegral_unramifiedCurve U c (geometricallyConnected_Y_glob U c)

/-- Pulling back `mvProjTwistingOne` along `f_theta_norm U c L` recovers `ℒ_even_norm U c L`. -/
theorem pullback_f_theta_norm_twistingOne (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (L : Type) [Field L] [Algebra (K_tame_unr U c) L] :
    LineBundleClass.pullback (f_theta_norm U c L)
        (LineBundleClass.mk (mvProjTwistingOne U.S.OUnr (σ_tame U c))) =
      LineBundleClass.mk (ℒ_even_norm U c L) := by
  let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  rw [mvProjTwistingOne_eq_projSpacePullback U.S.OUnr (σ_tame U c),
    ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]
  have hcomp : f_theta_norm U c L ≫ (projSpaceProdSpecIsoProjMvPoly U.S.OUnr (σ_tame U c)).inv ≫
      Limits.prod.fst =
      π_norm U c L ≫ prY_tame_unr U c ≫ rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c) ≫
        ((U.G.C0_aug c).proj ()).left ≫ Limits.prod.fst := by
    dsimp only [f_theta_norm, f_theta_tame_unr, baseChangeProjImmersion]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Limits.prod.lift_fst]
    simp only [Category.assoc]
  rw [hcomp]
  dsimp only [ℒ_even_norm, rmMinCompactAugThetaLine]
  rw [← LineBundleClass.pullback_mk (π_norm U c L), ← LineBundleClass.pullback_mk (prY_tame_unr U c),
    ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp]
  simp only [Category.assoc]

/-- Restricting `ℒ_even_norm U c L` to `U_norm U c L` agrees with pulling back
`unramifiedThetaLine U c` along `U_norm_to_unramifiedCurve U c L`. -/
theorem pullback_U_norm_ℒ_even_norm (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (L : Type) [Field L] [Algebra (K_tame_unr U c) L] :
    LineBundleClass.pullback (U_norm U c L).ι (LineBundleClass.mk (ℒ_even_norm U c L)) =
      LineBundleClass.pullback (U_norm_to_unramifiedCurve U c L)
        (LineBundleClass.mk (unramifiedThetaLine U c)) := by
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  have hmap : U_norm_to_unramifiedCurve U c L ≫ unramifiedToOpen U c ≫
        (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι =
      (U_norm U c L).ι ≫ π_norm U c L ≫ prY_tame_unr U c := by
    have h1 : (isoUnramifiedCurve U c).hom ≫ unramifiedToOpen U c =
        (prY_tame_unr U c).resLE (augMinCompactOpen (U.G.X c) (U.G.C_aug c)) (U_tame_unr U c)
          (le_rfl) :=
      pullback.lift_fst _ _ _
    dsimp only [U_norm_to_unramifiedCurve]
    rw [Category.assoc, ← Category.assoc (isoUnramifiedCurve U c).hom, h1,
      Scheme.Hom.resLE_comp_ι, ← Category.assoc, U_norm_to_tame, Scheme.Hom.resLE_comp_ι,
      Category.assoc]
  dsimp only [ℒ_even_norm, unramifiedThetaLine, augMinCompactThetaLine, rmMinCompactAugThetaLine]
  rw [← LineBundleClass.pullback_mk (π_norm U c L), ← LineBundleClass.pullback_mk (prY_tame_unr U c),
    ← LineBundleClass.pullback_mk (unramifiedToOpen U c ≫ _),
    ← LineBundleClass.pullback_mk (rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c) ≫ _),
    LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
    LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
    Category.assoc (U_norm U c L).ι, ← hmap]

/-- **Integral Hodge–Theta & `f_theta_norm^* 𝒪(1)` Key Formula on `Y_norm U c L` (`¬ p ∣ 2`):**
transfers Piece A's unconditional integral key formula to `U_norm U c L` and identifies it directly
with `(U_norm U c L).ι ≫ f_theta_norm U c L` (ready for `pullback_quotient_ℒ_even_hodge_iso`). -/
theorem exists_hodge_theta_iso_Y_norm_odd (hg : 2 ≤ Module.finrank ℚ F) (hp2 : ¬ p ∣ 2)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] :
    ∃ expM : ℕ, 0 < expM ∧
      LineBundleClass.mk (ω_norm U c L) ^ (2 * 2 ^ Module.finrank ℚ F * expM) =
        LineBundleClass.pullback ((U_norm U c L).ι ≫ f_theta_norm U c L)
          (LineBundleClass.mk (mvProjTwistingOne U.S.OUnr (σ_tame U c))) ^ expM ∧
      Nonempty ((TauCeti.tensorPow (ω_norm U c L) (2 * 2 ^ Module.finrank ℚ F * expM)).obj ≅
        (TauCeti.tensorPow ((InvertibleSheaf.pullback (U_norm U c L).ι).obj
          (ℒ_even_norm U c L)) expM).obj) := by
  have : AlgebraicGeometry.IsIntegral (unramifiedCurve U c) :=
    isIntegral_unramifiedCurve_unconditional U c
  obtain ⟨expM, hexpM, _, htheta⟩ := exists_integral_hodge_theta_iso_unramified_odd hg hp2 U c
  have hcls0 : LineBundleClass.mk (ω_tame_unr U c) ^ (2 * 2 ^ Module.finrank ℚ F * expM) =
      LineBundleClass.mk (unramifiedThetaLine U c) ^ expM := by
    rw [← LineBundleClass.mk_tensorPow, ← LineBundleClass.mk_tensorPow]
    exact LineBundleClass.mk_eq_mk_iff.mpr htheta
  have hpb := congrArg (LineBundleClass.pullback (U_norm_to_unramifiedCurve U c L)) hcls0
  rw [LineBundleClass.pullback_pow, LineBundleClass.pullback_pow,
    LineBundleClass.pullback_mk (U_norm_to_unramifiedCurve U c L),
    ← pullback_U_norm_ℒ_even_norm U c L] at hpb
  have hf_eq : LineBundleClass.pullback ((U_norm U c L).ι ≫ f_theta_norm U c L)
        (LineBundleClass.mk (mvProjTwistingOne U.S.OUnr (σ_tame U c))) =
      LineBundleClass.pullback (U_norm U c L).ι (LineBundleClass.mk (ℒ_even_norm U c L)) := by
    rw [← LineBundleClass.pullback_comp, pullback_f_theta_norm_twistingOne]
  refine ⟨expM, hexpM, hpb.trans (congrArg (· ^ expM) hf_eq.symm), ?_⟩
  apply LineBundleClass.mk_eq_mk_iff.mp
  rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow,
    ← LineBundleClass.pullback_mk (U_norm U c L).ι]
  exact hpb

end HodgeThetaNormBridge

section TateConstTermUnrBridge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `U.S.OUnr`-specialized orbit-invariant `p`-adic cusp unit `u₀ : CuspPUnramFin p 𝔫 → U.S.OUnrˣ`. -/
def tateU₀_unr {𝔫 : (Ideal (𝓞 F))⁰} (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (pkg : PrimeToPCuspPackage F p 𝔫) (m : ℕ) : CuspPUnramFin p 𝔫 → U.S.OUnrˣ :=
  letI : Algebra ℤ_[p] U.S.OUnr := U.S.algebraPadicInt
  tateU₀ pkg m U.S.OUnr

/-- `U.S.OUnr`-specialized `GL₂(𝔸ᶠ)` lift `uNorm` into any `U.S.OUnr`-algebra `R'`. -/
def tateUNorm_unr {𝔫 : (Ideal (𝓞 F))⁰} (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (pkg : PrimeToPCuspPackage F p 𝔫) (m : ℕ) (R' : Type*) [CommRing R'] [Algebra U.S.OUnr R'] :
    GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R'ˣ :=
  letI : Algebra ℤ_[p] U.S.OUnr := U.S.algebraPadicInt
  tateUNorm pkg m U.S.OUnr R'

theorem tateUNorm_unr_K1 {𝔫 : (Ideal (𝓞 F))⁰} (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (pkg : PrimeToPCuspPackage F p 𝔫) (m : ℕ) (R' : Type*) [CommRing R'] [Algebra U.S.OUnr R']
    (g w : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (hw : w ∈ K1 𝔫) :
    tateUNorm_unr U pkg m R' (g * w) = tateUNorm_unr U pkg m R' g :=
  letI : Algebra ℤ_[p] U.S.OUnr := U.S.algebraPadicInt
  tateUNorm_K1 pkg m U.S.OUnr R' g w hw

theorem tateUNorm_unr_borel {𝔫 : (Ideal (𝓞 F))⁰} (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (pkg : PrimeToPCuspPackage F p 𝔫) (m : ℕ) (R' : Type*) [CommRing R'] [Algebra U.S.OUnr R']
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (b : GL (Fin 2) F) (hb : b ∈ BorelPlus F) :
    tateUNorm_unr U pkg m R' (diagEmb b * g) = tateUNorm_unr U pkg m R' g :=
  letI : Algebra ℤ_[p] U.S.OUnr := U.S.algebraPadicInt
  tateUNorm_borel pkg m U.S.OUnr R' g b hb

theorem tateUNorm_unr_dia {𝔫 : (Ideal (𝓞 F))⁰} (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (pkg : PrimeToPCuspPackage F p 𝔫) (m : ℕ) (R' : Type*) [CommRing R'] [Algebra U.S.OUnr R']
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    tateUNorm_unr U pkg m R' (g * scalarGL (primeToIdele 𝔫 𝔞)) = tateUNorm_unr U pkg m R' g :=
  letI : Algebra ℤ_[p] U.S.OUnr := U.S.algebraPadicInt
  tateUNorm_dia pkg m U.S.OUnr R' 𝔞 g

/-- `U.S.OUnr`-specialized `htate_norm` over any `MultiCuspTateModel P p 𝔫 U.S.OUnr`. -/
theorem htate_norm_unr {𝔫 : (Ideal (𝓞 F))⁰} (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (M : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      MultiCuspTateModel P p 𝔫 U.S.OUnr)
    (pkg : PrimeToPCuspPackage F p 𝔫) (φ : U.S.OUnr →+* ℂ) (m q : ℕ) (k₀ : ℤ) {f : AdelicFn F}
    (hf : f ∈ ModularForms (2 * (m : ℤ) * q + k₀) (K1 𝔫)) (c : CuspPUnramFin p 𝔫)
    (s : Γ(M.Y, (M.chart (Quotient.out (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫)))).W))
    (hraw :
      let c₀ := Quotient.out (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫))
      let g₀ := cuspRepToGL pkg.P' (pkg.rep ⟦c⟧)
      rawConstTerm 𝔫 f g₀ =
        twoPiIPow F (2 * (m : ℤ) * q + k₀) * φ ((M.chart c₀).evalHom s)) :
    let c₀ := Quotient.out (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫))
    let 𝒜 := pkg.rep ⟦c⟧
    let g₀ := cuspRepToGL pkg.P' 𝒜
    M.sec c = M.sec c₀ ∧
    tateUNorm_unr U pkg m U.S.OUnr g₀ = tateU₀_unr U pkg m c ∧
    constTermMap P p (2 * (m : ℤ) * q + k₀) 𝔫 f g₀ =
      twoPiIPow F (2 * (m : ℤ) * q + k₀) *
        (normFactor pkg.P' k₀ 𝒜.cl *
          ((((FractionalIdeal.absNorm (cuspB pkg.P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
            (-(k₀ : ℝ)) : ℝ) : ℂ)) *
        φ (((tateU₀_unr U pkg m c ^ q : U.S.OUnrˣ) : U.S.OUnr) * (M.chart c₀).evalHom s) :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  letI : Algebra ℤ_[p] U.S.OUnr := U.S.algebraPadicInt
  htate_norm M pkg φ m q k₀ hf c s hraw

end TateConstTermUnrBridge

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
