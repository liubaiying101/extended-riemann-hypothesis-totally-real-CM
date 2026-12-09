module

public import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQNormal
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.CongUnitBasics
public import Lib.HilbertModularForms.Silliman.ConstTerm.MuNOrbitCoverGlobal
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CommensurableBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpFrac
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpParamsBuild
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitTwistedQExpDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.PUnramCuspMat
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrStdCompat
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Abstract Ring-Theoretic Helpers for `YOrbUnrCuspChart`

Free-variable algebraic lemmas used by `YOrbUnrCuspChart.lean` so that integral
closure lifting, unit invariance, `RingHom` construction, injectivity, and
`IsFractionRing.lift` run over free ring/field binders without repeated TC
searches over concrete modular schemes.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section YOrbUnrCuspChartAux

theorem exists_integral_lift_in_domain {R_Z R_Y K_Y T_big : Type*}
    [CommRing R_Z] [CommRing R_Y] [CommRing K_Y] [CommRing T_big]
    [IsDomain T_big] [IsIntegrallyClosed T_big]
    (f_app : R_Z →+* R_Y) (germ : R_Y →+* K_Y)
    (Φ : K_Y →+* FractionRing T_big) (ψ_Z : R_Z →+* T_big)
    (hcomp : (algebraMap T_big (FractionRing T_big)).comp ψ_Z = (Φ.comp germ).comp f_app)
    (a : R_Y) (hInt : letI : Algebra R_Z R_Y := f_app.toAlgebra; IsIntegral R_Z a) :
    ∃ f : T_big, algebraMap T_big (FractionRing T_big) f = Φ (germ a) := by
  let _ : Algebra R_Z R_Y := f_app.toAlgebra
  obtain ⟨P_pol, hP_monic, hP_eval⟩ := hInt
  have hint_z : IsIntegral T_big (Φ (germ a)) := by
    refine ⟨P_pol.map ψ_Z, hP_monic.map ψ_Z, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    change Polynomial.eval₂ ((Φ.comp germ).comp f_app) ((Φ.comp germ) a) P_pol = 0
    rw [← Polynomial.hom_eval₂]
    exact (congrArg (Φ.comp germ) hP_eval).trans (map_zero _)
  exact (isIntegrallyClosed_iff (FractionRing T_big)).mp inferInstance hint_z

theorem formalQSeries_smulUnit_eq_of_frac
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {R : Type} [CommRing R] [IsDomain R]
    {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM₁_le : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂)
    [IsDomain (FormalQSeries F M₁ R)] [IsDomain (FormalQSeries F M₂ R)]
    (f : FormalQSeries F M₂ R) (x : FractionRing (FormalQSeries F M₁ R))
    (hf : algebraMap (FormalQSeries F M₂ R) (FractionRing (FormalQSeries F M₂ R)) f =
      formalQSeriesFracOfLe hM₁_le R x)
    (v u : (𝓞 F)ˣ)
    (hv : v ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (hu_pos : u ^ 2 ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (hu2 : u ^ 2 = v)
    (hinv : smulUnitFrac (R := R) M₁ (u ^ 2) hu_pos x = x) :
    FormalQSeries.smulUnit v hv f = f := by
  apply IsFractionRing.injective (FormalQSeries F M₂ R) (FractionRing (FormalQSeries F M₂ R))
  rw [← smulUnitFrac_algebraMap M₂ v hv f, hf,
    formalQSeriesFracOfLe_comm_smulUnitFrac hM₁_le R]
  congr 1
  subst hu2
  exact hinv

def ringHomOfSpecLift {R T K : Type*} [CommRing R] [CommRing T] [CommRing K]
    (ιT : T →+* K) (hinj : Function.Injective ιT)
    (Φ : R →+* K) (h : ∀ a : R, ∃ t : T, ιT t = Φ a) : R →+* T where
  toFun a := (h a).choose
  map_one' := hinj (by rw [(h 1).choose_spec, Φ.map_one, ιT.map_one])
  map_mul' x y := hinj (by rw [(h (x * y)).choose_spec, Φ.map_mul, ιT.map_mul,
    (h x).choose_spec, (h y).choose_spec])
  map_zero' := hinj (by rw [(h 0).choose_spec, Φ.map_zero, ιT.map_zero])
  map_add' x y := hinj (by rw [(h (x + y)).choose_spec, Φ.map_add, ιT.map_add,
    (h x).choose_spec, (h y).choose_spec])

theorem injective_of_comp_spec {R T K₁ K₂ K₃ : Type*}
    (f : R → T) (ιT : T → K₃) (g₁ : R → K₁) (g₂ : K₁ → K₂) (g₃ : K₂ → K₃)
    (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂) (hg₃ : Function.Injective g₃)
    (hspec : ∀ a, ιT (f a) = g₃ (g₂ (g₁ a))) :
    Function.Injective f := fun x y hxy ↦ by
  have h1 := congrArg ιT hxy
  rw [hspec x, hspec y] at h1
  exact hg₁ (hg₂ (hg₃ h1))

def liftToFrac {R K T : Type*} [CommRing R] [Field K] [CommRing T] [IsDomain T]
    (germ : R →+* K) (hfrac : letI := germ.toAlgebra; IsFractionRing R K)
    (sec : R →+* T) (hsec_inj : Function.Injective sec) :
    K →+* FractionRing T :=
  letI : Algebra R K := germ.toAlgebra
  haveI : IsFractionRing R K := hfrac
  IsFractionRing.lift (A := R) (K := K) (g := (algebraMap T (FractionRing T)).comp sec)
    ((IsFractionRing.injective T (FractionRing T)).comp hsec_inj)

theorem liftToFrac_germ {R K T : Type*} [CommRing R] [Field K] [CommRing T] [IsDomain T]
    (germ : R →+* K) (hfrac : letI := germ.toAlgebra; IsFractionRing R K)
    (sec : R →+* T) (hsec_inj : Function.Injective sec) (a : R) :
    liftToFrac germ hfrac sec hsec_inj (germ a) =
      algebraMap T (FractionRing T) (sec a) := by
  let _ : Algebra R K := germ.toAlgebra
  have : IsFractionRing R K := hfrac
  exact IsFractionRing.lift_algebraMap (A := R) (K := K) _ a

theorem subgroupOf_inf_finiteIndex {G : Type*} [Group G] (H₁ H₂ : Subgroup G)
    [H₂.FiniteIndex] : ((H₁ ⊓ H₂).subgroupOf H₁).FiniteIndex := by
  have heq : (H₁ ⊓ H₂).subgroupOf H₁ = H₂.comap H₁.subtype := by
    ext v; simp [Subgroup.mem_subgroupOf]
  rw [heq]; infer_instance

theorem eq_of_frac_eq_and_spec {T S K₂ : Type*}
    [CommRing T] [IsDomain T]
    (val : T → S) (toFracS : S → K₂)
    {t₁ t₂ : T} {y : FractionRing T} {z : K₂}
    (h₁ : algebraMap T (FractionRing T) t₁ = y)
    (h₂ : y = algebraMap T (FractionRing T) t₂)
    (h₃ : toFracS (val t₂) = z) :
    toFracS (val t₁) = z :=
  (congrArg (fun t ↦ toFracS (val t))
    (IsFractionRing.injective T (FractionRing T) (h₁.trans h₂))).trans h₃

end YOrbUnrCuspChartAux

section YOrbUnrChartParams

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Chosen `OrbitCuspParams` at the standard `∞`-cusp `g = (orbitElem U.G 𝔫 c₀ j.1 j.2)⁻¹`. -/
def yOrbUnrStdCuspParams (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) (orbitElem U.G 𝔫 (orbitBaseClass 𝔫 o) j.1 j.2)⁻¹ :=
  (exists_orbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o)
    (fun k ↦ isPUnramCuspMat_orbitElem_mul_inv U.G 𝔫 (orbitBaseClass 𝔫 o) k j)).some

/-- Chosen `OrbitTwistedQExpData` at the standard `∞`-cusp `g = (orbitElem U.G 𝔫 c₀ j.1 j.2)⁻¹`. -/
def yOrbUnrStdTwistedQExp (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G) :
    OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) (yOrbUnrStdCuspParams U 𝔫 o j) :=
  (exists_orbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o)
    (inv_mem (orbitElem_mem_GL2Plus U.G 𝔫 (orbitBaseClass 𝔫 o) j.1 j.2))
    (yOrbUnrStdCuspParams U 𝔫 o j) hpr).some

/-- Automatic divisibility `primeToPNorm p 𝔫 ∣ orbitDGlob U.G` when `m_aux = primeToPNorm p 𝔫`. -/
lemma primeToPNorm_dvd_orbitDGlob_of_mAux {𝔫 : (Ideal (𝓞 F))⁰} {hpm : ¬ p ∣ primeToPNorm p 𝔫}
    (U : S7CommonUnramifiedSetup P p (primeToPNorm p 𝔫) hpm) :
    primeToPNorm p 𝔫 ∣ orbitDGlob U.G :=
  dvd_mul_left _ _

/-- Bundled lattice + unit refinement parameters for `yOrbUnr U 𝔫 o` over `canonYTameUnrChart`. -/
structure YOrbUnrChartRefine (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) where
  d_lat : ℕ
  hd_pos : 0 < d_lat
  M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ
  hM₀_le : let c_q := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
    (rmLevelTorsionQLattice (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q) :
      FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi
  hM₁_le : ((yOrbUnrStdCuspParams U 𝔫 o j).M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi
  hd_mem : let c_q := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
    ∀ x : F, x ∈ (M_hi : FractionalIdeal (𝓞 F)⁰ F) →
      (d_lat : F) * x ∈ (rmLevelTorsionQLattice (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q) :
        FractionalIdeal (𝓞 F)⁰ F)

def yOrbUnrChartRefine (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    YOrbUnrChartRefine U 𝔫 o j :=
  let c_q := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
  let h := exists_commonLatticeRefinement
    (rmLevelTorsionQLattice (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q))
    (yOrbUnrStdCuspParams U 𝔫 o j).M_big
  ⟨h.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose,
    h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2.1, h.choose_spec.choose_spec.2.2.2⟩

abbrev yOrbUnrChartL (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) : Submodule ℤ F :=
  (((yOrbUnrChartRefine U 𝔫 o j).M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ

abbrev yOrbUnrChartU (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) : Subgroup (𝓞 F)ˣ :=
  let c_q := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
  rmLevelTorsionUnitSubgroup (P.t c_q) (U.G.e c_q) 1 (U.G.r c_q) (U.G.i c_q) ⊓
    sqCongUnitSubgroup (F := F) (yOrbUnrStdCuspParams U 𝔫 o j).C_unit

lemma yOrbUnrChartU_le_totPos (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    yOrbUnrChartU U 𝔫 o j ≤ NumberField.totallyPositiveIntegerUnits (K := F) :=
  inf_le_left.trans (rmLevelTorsionUnitSubgroup_le_totPos _ _ _ _ _)

lemma yOrbUnrChartL_smul (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (u : (𝓞 F)ˣ) (_ : u ∈ yOrbUnrChartU U 𝔫 o j) (ν : F) (hν : ν ∈ yOrbUnrChartL U 𝔫 o j) :
    ((u : (𝓞 F)ˣ) : F) * ν ∈ yOrbUnrChartL U 𝔫 o j := by
  simpa [Algebra.smul_def] using
    Submodule.smul_mem ((yOrbUnrChartRefine U 𝔫 o j).M_hi : FractionalIdeal (𝓞 F)⁰ F).1 (u : 𝓞 F) hν

abbrev YOrbUnrChartT (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) : Type :=
  FormalRingQ0Lat (yOrbUnrChartL U 𝔫 o j) (yOrbUnrChartRefine U 𝔫 o j).M_hi le_rfl
    (yOrbUnrChartU U 𝔫 o j) (yOrbUnrChartU_le_totPos U 𝔫 o j) (yOrbUnrChartL_smul U 𝔫 o j) U.S.OUnr

end YOrbUnrChartParams

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
