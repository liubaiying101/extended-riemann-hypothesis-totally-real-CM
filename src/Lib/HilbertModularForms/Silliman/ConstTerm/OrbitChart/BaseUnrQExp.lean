module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspZ0QExpBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.NormUnrFFExt
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitBaseNorm
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.UnrQExpGeneric
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinNormIntegral
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrQExp
import Mathlib.Tactic.HaveI

/-!
# Integral `q`-Expansions on `orbitBaseNormUnr` (`BaseUnrQExp`)

1. `baseUnrQExpO U 𝔫 o td : (orbitBaseNormUnr U 𝔫 o).functionField →+* Frac(FormalQSeries F cp.M_big U.S.OUnr)`
   obtained via `unrQExpO` on `selfNorm (orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o))`.
2. `baseUnrQExpO_toBase` and `baseUnrQExpO_const`.
3. `yOrbUnrQExpO_comp_yOrbUnrToBaseNorm`: compatibility of `yOrbUnrQExpO` with `baseUnrQExpO`
   along `dominantFunctionFieldMap (yOrbUnrToBaseNorm U 𝔫 o)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section BaseUnrQExp

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

def selfNormBaseChart (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    letI := isIntegral_orbitBaseScheme U.G 𝔫 c₀
    { W : (selfNorm (orbitBaseScheme U.G 𝔫 c₀)).Opens //
      IsAffineOpen W ∧ genericPoint (selfNorm (orbitBaseScheme U.G 𝔫 c₀)) ∈ W } :=
  letI := isIntegral_orbitBaseScheme U.G 𝔫 c₀
  let hW := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : (selfNorm (orbitBaseScheme U.G 𝔫 c₀)).Opens))
    (TopologicalSpace.Opens.mem_top (genericPoint (selfNorm (orbitBaseScheme U.G 𝔫 c₀))))
  ⟨hW.choose, hW.choose_spec.1, hW.choose_spec.2.1⟩

def selfNormBasePhiK (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    letI := isIntegral_orbitBaseScheme U.G 𝔫 c₀
    U.G.KGlob →+* (selfNorm (orbitBaseScheme U.G 𝔫 c₀)).functionField :=
  letI := isIntegral_orbitBaseScheme U.G 𝔫 c₀
  (dominantFunctionFieldMap (selfNormTo (orbitBaseScheme U.G 𝔫 c₀))).hom.comp
    (orbitBaseConstHom U.G 𝔫 c₀)

lemma selfNormBasePhiK_spec (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (a : U.G.OGlob) :
    letI := isIntegral_orbitBaseScheme U.G 𝔫 c₀
    let X_b := orbitBaseScheme U.G 𝔫 c₀
    toStalkO (selfNormTo X_b ≫ orbitBaseBase U.G 𝔫 c₀) (genericPoint (selfNorm X_b)) a =
      selfNormBasePhiK U 𝔫 c₀ (algebraMap U.G.OGlob U.G.KGlob a) := by
  have := isIntegral_orbitBaseScheme U.G 𝔫 c₀
  let X_b := orbitBaseScheme U.G 𝔫 c₀
  have hconst : orbitBaseConstHom U.G 𝔫 c₀ (algebraMap U.G.OGlob U.G.KGlob a) =
      toStalkO (orbitBaseBase U.G 𝔫 c₀) (genericPoint X_b) a := by
    rw [orbitBaseConstHom, schemeConstFieldHom_algebraMap]; rfl
  have h := ConcreteCategory.congr_hom
    (germToFunctionField_comp_dominantFunctionFieldMap (selfNormTo X_b) ⊤)
    (toGlobalO (orbitBaseBase U.G 𝔫 c₀) a)
  change toStalkO (selfNormTo X_b ≫ orbitBaseBase U.G 𝔫 c₀) (genericPoint (selfNorm X_b)) a =
    (dominantFunctionFieldMap (selfNormTo X_b)).hom
      (orbitBaseConstHom U.G 𝔫 c₀ (algebraMap U.G.OGlob U.G.KGlob a))
  rw [hconst]
  exact h.symm

def selfNormBaseQExpO (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F}
    {cp : OrbitCuspParams U.G 𝔫 c₀ g} (td : OrbitTwistedQExpData U.G 𝔫 c₀ cp) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI := isIntegral_orbitBaseScheme U.G 𝔫 c₀
    letI : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
    (selfNorm (orbitBaseScheme U.G 𝔫 c₀)).functionField →+*
      FractionRing (FormalQSeries F cp.M_big U.G.OGlob) :=
  letI := isIntegral_orbitBaseScheme U.G 𝔫 c₀
  let X_b := orbitBaseScheme U.G 𝔫 c₀
  (td.qExpO.comp (kZToTwistedField U.G 𝔫 c₀)).comp
    (NormScheme.normFunctionFieldHom X_b X_b.functionField).hom

def selfNormBaseQExpK (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F}
    {cp : OrbitCuspParams U.G 𝔫 c₀ g} (td : OrbitTwistedQExpData U.G 𝔫 c₀ cp) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI := isIntegral_orbitBaseScheme U.G 𝔫 c₀
    letI : IsDomain (FormalQSeries F cp.M_big U.G.KGlob) := isDomain_formalQSeries
    (selfNorm (orbitBaseScheme U.G 𝔫 c₀)).functionField →+*
      FractionRing (FormalQSeries F cp.M_big U.G.KGlob) :=
  letI := isIntegral_orbitBaseScheme U.G 𝔫 c₀
  let X_b := orbitBaseScheme U.G 𝔫 c₀
  (td.qExpK.comp (kZToTwistedField U.G 𝔫 c₀)).comp
    (NormScheme.normFunctionFieldHom X_b X_b.functionField).hom

lemma selfNormBaseQExpO_toK (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F}
    {cp : OrbitCuspParams U.G 𝔫 c₀ g} (td : OrbitTwistedQExpData U.G 𝔫 c₀ cp) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI := isIntegral_orbitBaseScheme U.G 𝔫 c₀
    letI : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big U.G.KGlob) := isDomain_formalQSeries
    (mapFracFormalQSeriesRing cp.M_big (IsFractionRing.injective U.G.OGlob U.G.KGlob)).comp
        (selfNormBaseQExpO U 𝔫 c₀ td) =
      selfNormBaseQExpK U 𝔫 c₀ td := by
  have : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  have := isIntegral_orbitBaseScheme U.G 𝔫 c₀
  have : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
  have : IsDomain (FormalQSeries F cp.M_big U.G.KGlob) := isDomain_formalQSeries
  exact RingHom.ext fun y ↦ td.hqExpO_toK _

lemma selfNormBaseQExpK_const (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F}
    {cp : OrbitCuspParams U.G 𝔫 c₀ g} (td : OrbitTwistedQExpData U.G 𝔫 c₀ cp)
    (k : U.G.KGlob) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI := isIntegral_orbitBaseScheme U.G 𝔫 c₀
    letI : IsDomain (FormalQSeries F cp.M_big U.G.KGlob) := isDomain_formalQSeries
    selfNormBaseQExpK U 𝔫 c₀ td (selfNormBasePhiK U 𝔫 c₀ k) =
      algebraMap (FormalQSeries F cp.M_big U.G.KGlob) _ (FormalQSeries.constHom k) := by
  have : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  have := isIntegral_orbitBaseScheme U.G 𝔫 c₀
  have : IsDomain (FormalQSeries F cp.M_big U.G.KGlob) := isDomain_formalQSeries
  let X_b := orbitBaseScheme U.G 𝔫 c₀
  change td.qExpK (kZToTwistedField U.G 𝔫 c₀
      ((NormScheme.normFunctionFieldHom X_b X_b.functionField).hom
        ((dominantFunctionFieldMap (selfNormTo X_b)).hom (orbitBaseConstHom U.G 𝔫 c₀ k)))) = _
  rw [(NormScheme.normFunctionFieldHom_commutes X_b X_b.functionField _).trans
    (by rw [Algebra.algebraMap_self, RingHom.id_apply])]
  exact td.hqExpK_const k

/-- Integrality of `normUnr U (orbitBaseBase U.G 𝔫 c₀)` for arbitrary `c₀` from `OrbitTwistedQExpData`. -/
theorem isIntegral_normUnr_orbitBase_of_qExp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F}
    {cp : OrbitCuspParams U.G 𝔫 c₀ g} (td : OrbitTwistedQExpData U.G 𝔫 c₀ cp) :
    letI := isIntegral_orbitBaseScheme U.G 𝔫 c₀
    AlgebraicGeometry.IsIntegral (normUnr U (orbitBaseBase U.G 𝔫 c₀)) := by
  have : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  have := isIntegral_orbitBaseScheme U.G 𝔫 c₀
  have : IsProper (orbitBaseBase U.G 𝔫 c₀) := isProper_orbitBaseBase U.G 𝔫 c₀
  have : IsDominant (orbitBaseBase U.G 𝔫 c₀) := by
    have : IsDominant (yOrbToBaseμ U.G 𝔫 c₀ ≫ orbitBaseBase U.G 𝔫 c₀) :=
      isDominant_yOrbBaseμ U.G 𝔫 c₀
    exact IsDominant.of_comp (yOrbToBaseμ U.G 𝔫 c₀) _
  have : IsDomain (FormalQSeries F cp.M_big U.G.KGlob) := isDomain_formalQSeries
  exact isIntegral_normUnr_of_qExp U (orbitBaseBase U.G 𝔫 c₀) cp.M_big
    (orbitBaseConstHom U.G 𝔫 c₀)
    (fun a ↦ by rw [orbitBaseConstHom, schemeConstFieldHom_algebraMap]; rfl)
    (td.qExpK.comp (kZToTwistedField U.G 𝔫 c₀)) td.hqExpK_const

/-- Integral `O_unr`-level function-field `q`-expansion on `normUnr U (orbitBaseBase U.G 𝔫 c₀)`
for arbitrary `c₀ : NarrowClassGroup F`. -/
def baseUnrQExpO' (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 c₀ g}
    (td : OrbitTwistedQExpData U.G 𝔫 c₀ cp) :
    letI := isIntegral_orbitBaseScheme U.G 𝔫 c₀
    letI := isIntegral_normUnr_orbitBase_of_qExp U 𝔫 c₀ td
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    (normUnr U (orbitBaseBase U.G 𝔫 c₀)).functionField →+*
      FractionRing (FormalQSeries F cp.M_big U.S.OUnr) :=
  letI := isIntegral_orbitBaseScheme U.G 𝔫 c₀
  letI := isIntegral_normUnr_orbitBase_of_qExp U 𝔫 c₀ td
  unrQExpO U (selfNormTo (orbitBaseScheme U.G 𝔫 c₀) ≫ orbitBaseBase U.G 𝔫 c₀) cp.M_big
    (selfNormBaseChart U 𝔫 c₀).1 (selfNormBaseChart U 𝔫 c₀).2.1 (selfNormBaseChart U 𝔫 c₀).2.2
    (selfNormBasePhiK U 𝔫 c₀) (selfNormBasePhiK_spec U 𝔫 c₀)
    (selfNormBaseQExpO U 𝔫 c₀ td) (selfNormBaseQExpK U 𝔫 c₀ td)
    (selfNormBaseQExpO_toK U 𝔫 c₀ td) (selfNormBaseQExpK_const U 𝔫 c₀ td)

/-- Compatibility of `baseUnrQExpO'` with the global function field `K(orbitBaseScheme)`. -/
theorem baseUnrQExpO'_toBase (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 c₀ g}
    (td : OrbitTwistedQExpData U.G 𝔫 c₀ cp) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI := isIntegral_orbitBaseScheme U.G 𝔫 c₀
    letI := isIntegral_normUnr_orbitBase_of_qExp U 𝔫 c₀ td
    letI : IsDominant (normUnrToNorm U (orbitBaseBase U.G 𝔫 c₀)) :=
      isDominant_pullbackFst_gUnr U
        (selfNormTo (orbitBaseScheme U.G 𝔫 c₀) ≫ orbitBaseBase U.G 𝔫 c₀)
    letI : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    ∀ z : (orbitBaseScheme U.G 𝔫 c₀).functionField,
      baseUnrQExpO' U 𝔫 c₀ td
          ((dominantFunctionFieldMap (normUnrToNorm U (orbitBaseBase U.G 𝔫 c₀))).hom
            ((dominantFunctionFieldMap (selfNormTo (orbitBaseScheme U.G 𝔫 c₀))).hom z)) =
        mapFracFormalQSeriesRing cp.M_big U.S.toUnr_injective
          (td.qExpO (kZToTwistedField U.G 𝔫 c₀ z)) := by
  have : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  have := isIntegral_orbitBaseScheme U.G 𝔫 c₀
  have := isIntegral_normUnr_orbitBase_of_qExp U 𝔫 c₀ td
  have : IsDominant (normUnrToNorm U (orbitBaseBase U.G 𝔫 c₀)) :=
    isDominant_pullbackFst_gUnr U
      (selfNormTo (orbitBaseScheme U.G 𝔫 c₀) ≫ orbitBaseBase U.G 𝔫 c₀)
  have : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
  have : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  intro z
  let X_b := orbitBaseScheme U.G 𝔫 c₀
  rw [baseUnrQExpO', unrQExpO_toGlobal]
  change mapFracFormalQSeriesRing cp.M_big U.S.toUnr_injective
      (td.qExpO (kZToTwistedField U.G 𝔫 c₀
        ((NormScheme.normFunctionFieldHom X_b X_b.functionField).hom
          ((dominantFunctionFieldMap (selfNormTo X_b)).hom z)))) = _
  rw [(NormScheme.normFunctionFieldHom_commutes X_b X_b.functionField z).trans
    (by rw [Algebra.algebraMap_self, RingHom.id_apply])]

/-- `baseUnrQExpO'` maps `U.S.OUnr`-constants to constant formal `q`-series. -/
theorem baseUnrQExpO'_const (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 c₀ g}
    (td : OrbitTwistedQExpData U.G 𝔫 c₀ cp) (r : U.S.OUnr) :
    letI := isIntegral_orbitBaseScheme U.G 𝔫 c₀
    letI := isIntegral_normUnr_orbitBase_of_qExp U 𝔫 c₀ td
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    baseUnrQExpO' U 𝔫 c₀ td
        (toStalkO (normUnrBase U (orbitBaseBase U.G 𝔫 c₀))
          (genericPoint (normUnr U (orbitBaseBase U.G 𝔫 c₀))) r) =
      algebraMap (FormalQSeries F cp.M_big U.S.OUnr) _ (FormalQSeries.constHom r) := by
  have := isIntegral_orbitBaseScheme U.G 𝔫 c₀
  have := isIntegral_normUnr_orbitBase_of_qExp U 𝔫 c₀ td
  have : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  exact unrQExpO_const U (selfNormTo (orbitBaseScheme U.G 𝔫 c₀) ≫ orbitBaseBase U.G 𝔫 c₀)
    cp.M_big _ _ _ _ _ _ _ _ _ r

/-- Integral `O_unr`-level function-field `q`-expansion on `orbitBaseNormUnr U 𝔫 o`. -/
def baseUnrQExpO (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) {g : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp) :
    letI := isIntegral_orbitBaseNormUnr U 𝔫 o
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    (orbitBaseNormUnr U 𝔫 o).functionField →+*
      FractionRing (FormalQSeries F cp.M_big U.S.OUnr) :=
  baseUnrQExpO' U 𝔫 (orbitBaseClass 𝔫 o) td

/-- Compatibility of `baseUnrQExpO` with the global function field `K(orbitBaseScheme)`. -/
theorem baseUnrQExpO_toBase (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) {g : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp) :
    let c₀ := orbitBaseClass 𝔫 o
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI := isIntegral_orbitBaseScheme U.G 𝔫 c₀
    letI := isIntegral_orbitBaseNormUnr U 𝔫 o
    letI : IsDominant (normUnrToNorm U (orbitBaseBase U.G 𝔫 c₀)) :=
      isDominant_pullbackFst_gUnr U
        (selfNormTo (orbitBaseScheme U.G 𝔫 c₀) ≫ orbitBaseBase U.G 𝔫 c₀)
    letI : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    ∀ z : (orbitBaseScheme U.G 𝔫 c₀).functionField,
      baseUnrQExpO U 𝔫 o td
          ((dominantFunctionFieldMap (normUnrToNorm U (orbitBaseBase U.G 𝔫 c₀))).hom
            ((dominantFunctionFieldMap (selfNormTo (orbitBaseScheme U.G 𝔫 c₀))).hom z)) =
        mapFracFormalQSeriesRing cp.M_big U.S.toUnr_injective
          (td.qExpO (kZToTwistedField U.G 𝔫 c₀ z)) :=
  baseUnrQExpO'_toBase U 𝔫 (orbitBaseClass 𝔫 o) td

/-- `baseUnrQExpO` maps `U.S.OUnr`-constants to constant formal `q`-series. -/
theorem baseUnrQExpO_const (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) {g : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp) (r : U.S.OUnr) :
    letI := isIntegral_orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o)
    letI := isIntegral_orbitBaseNormUnr U 𝔫 o
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    baseUnrQExpO U 𝔫 o td
        (toStalkO (orbitBaseNormUnrBase U 𝔫 o) (genericPoint (orbitBaseNormUnr U 𝔫 o)) r) =
      algebraMap (FormalQSeries F cp.M_big U.S.OUnr) _ (FormalQSeries.constHom r) :=
  baseUnrQExpO'_const U 𝔫 (orbitBaseClass 𝔫 o) td r

/-- `yOrbUnrQExpO` restricts along `yOrbUnrToBaseNorm` to `baseUnrQExpO`. -/
theorem yOrbUnrQExpO_comp_yOrbUnrToBaseNorm (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) {g : GL (Fin 2) F}
    {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp) :
    letI := isIntegral_yOrbUnr U 𝔫 o
    letI := isIntegral_orbitBaseNormUnr U 𝔫 o
    letI : IsDominant (yOrbUnrToBaseNorm U 𝔫 o) := ⟨(surjective_yOrbUnrToBaseNorm U 𝔫 o).denseRange⟩
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    ∀ w : (orbitBaseNormUnr U 𝔫 o).functionField,
      yOrbUnrQExpO U 𝔫 o td ((dominantFunctionFieldMap (yOrbUnrToBaseNorm U 𝔫 o)).hom w) =
        baseUnrQExpO U 𝔫 o td w := by
  let c₀ := orbitBaseClass 𝔫 o
  let X_b := orbitBaseScheme U.G 𝔫 c₀
  have : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  have := isIntegral_orbitBaseScheme U.G 𝔫 c₀
  have := isIntegral_yOrbμ U.G 𝔫 c₀
  have := isIntegral_yOrbUnr U 𝔫 o
  have := isIntegral_orbitBaseNormUnr U 𝔫 o
  have : IsDominant (yOrbToBaseμ U.G 𝔫 c₀) := isDominant_yOrbToBaseμ U.G 𝔫 c₀
  have : IsDominant (yOrbUnrToGlobal U 𝔫 o) := isDominant_yOrbUnrToGlobal U 𝔫 o
  have : IsDominant (yOrbUnrToBaseNorm U 𝔫 o) := ⟨(surjective_yOrbUnrToBaseNorm U 𝔫 o).denseRange⟩
  have : IsDominant (normUnrToNorm U (orbitBaseBase U.G 𝔫 c₀)) :=
    isDominant_pullbackFst_gUnr U (selfNormTo X_b ≫ orbitBaseBase U.G 𝔫 c₀)
  have : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
  have : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let hV := exists_isAffineOpen_mem_and_subset (U := (⊤ : X_b.Opens))
    (TopologicalSpace.Opens.mem_top (genericPoint X_b))
  have : Nonempty hV.choose := ⟨⟨genericPoint X_b, hV.choose_spec.2.1⟩⟩
  let f₁ : (orbitBaseNormUnr U 𝔫 o).functionField →+*
      FractionRing (FormalQSeries F cp.M_big U.S.OUnr) :=
    (yOrbUnrQExpO U 𝔫 o td).comp (dominantFunctionFieldMap (yOrbUnrToBaseNorm U 𝔫 o)).hom
  let f₂ : (orbitBaseNormUnr U 𝔫 o).functionField →+*
      FractionRing (FormalQSeries F cp.M_big U.S.OUnr) :=
    baseUnrQExpO U 𝔫 o td
  have hsq : (yOrbUnrToBaseNorm U 𝔫 o ≫ normUnrToNorm U (orbitBaseBase U.G 𝔫 c₀)) ≫ selfNormTo X_b =
      yOrbUnrToGlobal U 𝔫 o ≫ yOrbToBaseμ U.G 𝔫 c₀ := by
    rw [← (isPullback_yOrbUnrToBaseNorm U 𝔫 o).w, Category.assoc, yOrbToBaseNorm_selfNormTo]
  have hdom_eq :
      dominantFunctionFieldMap (selfNormTo X_b) ≫
        dominantFunctionFieldMap (normUnrToNorm U (orbitBaseBase U.G 𝔫 c₀)) ≫
          dominantFunctionFieldMap (yOrbUnrToBaseNorm U 𝔫 o) =
      dominantFunctionFieldMap (yOrbToBaseμ U.G 𝔫 c₀) ≫
        dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o) := by
    have : IsDominant ((yOrbUnrToBaseNorm U 𝔫 o ≫
        normUnrToNorm U (orbitBaseBase U.G 𝔫 c₀)) ≫ selfNormTo X_b) := inferInstance
    rw [← dominantFunctionFieldMap_comp, ← dominantFunctionFieldMap_comp,
      ← dominantFunctionFieldMap_comp, dominantFunctionFieldMap_congr' hsq]
  have h₁ : ∀ t : Γ(X_b, hV.choose),
      f₁ ((dominantFunctionFieldMap (normUnrToNorm U (orbitBaseBase U.G 𝔫 c₀))).hom
          ((dominantFunctionFieldMap (selfNormTo X_b)).hom
            ((X_b.germToFunctionField hV.choose).hom t))) =
        f₂ ((dominantFunctionFieldMap (normUnrToNorm U (orbitBaseBase U.G 𝔫 c₀))).hom
          ((dominantFunctionFieldMap (selfNormTo X_b)).hom
            ((X_b.germToFunctionField hV.choose).hom t))) := by
    intro t
    let z := (X_b.germToFunctionField hV.choose).hom t
    have hff : (dominantFunctionFieldMap (yOrbUnrToBaseNorm U 𝔫 o)).hom
          ((dominantFunctionFieldMap (normUnrToNorm U (orbitBaseBase U.G 𝔫 c₀))).hom
            ((dominantFunctionFieldMap (selfNormTo X_b)).hom z)) =
        (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom
          ((dominantFunctionFieldMap (yOrbToBaseμ U.G 𝔫 c₀)).hom z) :=
      ConcreteCategory.congr_hom hdom_eq z
    change yOrbUnrQExpO U 𝔫 o td _ = baseUnrQExpO U 𝔫 o td _
    rw [hff, yOrbUnrQExpO_toGlobal, baseUnrQExpO_toBase]
    let _ : Algebra (orbitBaseScheme U.G 𝔫 c₀).functionField (OrbitTwistedField U.G 𝔫 c₀) :=
      (kZToTwistedField U.G 𝔫 c₀).toAlgebra
    let _ : Algebra (orbitBaseScheme U.G 𝔫 c₀).functionField (yOrbμ U.G 𝔫 c₀).functionField :=
      (dominantFunctionFieldMap (yOrbToBaseμ U.G 𝔫 c₀)).hom.toAlgebra
    have hcomm : yOrbμFunctionFieldEquiv U.G 𝔫 c₀
          ((dominantFunctionFieldMap (yOrbToBaseμ U.G 𝔫 c₀)).hom z) =
        kZToTwistedField U.G 𝔫 c₀ z :=
      (yOrbμFunctionFieldEquiv U.G 𝔫 c₀).commutes z
    rw [hcomm]
  have h₂ : ∀ r : U.S.OUnr,
      f₁ (toStalkO (orbitBaseNormUnrBase U 𝔫 o) (genericPoint (orbitBaseNormUnr U 𝔫 o)) r) =
        f₂ (toStalkO (orbitBaseNormUnrBase U 𝔫 o) (genericPoint (orbitBaseNormUnr U 𝔫 o)) r) := by
    intro r
    have hst : (dominantFunctionFieldMap (yOrbUnrToBaseNorm U 𝔫 o)).hom
          (toStalkO (orbitBaseNormUnrBase U 𝔫 o) (genericPoint (orbitBaseNormUnr U 𝔫 o)) r) =
        toStalkO (yOrbUnrBase U 𝔫 o) (genericPoint (yOrbUnr U 𝔫 o)) r := by
      have h := ConcreteCategory.congr_hom
        (germToFunctionField_comp_dominantFunctionFieldMap (yOrbUnrToBaseNorm U 𝔫 o) ⊤)
        (toGlobalO (orbitBaseNormUnrBase U 𝔫 o) r)
      refine h.trans ?_
      change ((yOrbUnr U 𝔫 o).germToFunctionField (yOrbUnrToBaseNorm U 𝔫 o ⁻¹ᵁ ⊤)).hom
          ((yOrbUnrToBaseNorm U 𝔫 o).app ⊤ (toGlobalO (orbitBaseNormUnrBase U 𝔫 o) r)) =
        ((yOrbUnr U 𝔫 o).germToFunctionField ⊤).hom (toGlobalO (yOrbUnrBase U 𝔫 o) r)
      have happ : (yOrbUnrToBaseNorm U 𝔫 o).app ⊤ (toGlobalO (orbitBaseNormUnrBase U 𝔫 o) r) =
          toGlobalO (yOrbUnrBase U 𝔫 o) r := by
        change (yOrbUnrToBaseNorm U 𝔫 o).appTop
            ((orbitBaseNormUnrBase U 𝔫 o).appTop ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv r)) =
          (yOrbUnrBase U 𝔫 o).appTop ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv r)
        rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, yOrbUnrToBaseNorm_base]
      rw [happ]; rfl
    change yOrbUnrQExpO U 𝔫 o td ((dominantFunctionFieldMap (yOrbUnrToBaseNorm U 𝔫 o)).hom _) =
      baseUnrQExpO U 𝔫 o td _
    rw [hst, yOrbUnrQExpO_const, baseUnrQExpO_const]
  exact RingHom.congr_fun
    (normUnr_functionField_ext U (orbitBaseBase U.G 𝔫 c₀) hV.choose_spec.1 hV.choose_spec.2.1
      f₁ f₂ h₁ h₂)

end BaseUnrQExp

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
