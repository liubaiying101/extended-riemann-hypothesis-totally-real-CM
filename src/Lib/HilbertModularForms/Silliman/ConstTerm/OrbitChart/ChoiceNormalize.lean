module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspChoice

/-!
# Normalized General-Cusp Lift Choice (`ChoiceNormalize`)

`GeneralCuspLiftChoice.normalize ch`: the same choice with `o := orbIdx ch.pkg q` and
`c₀ := orbitBaseClass 𝔫 (orbIdx ch.pkg q)` definitionally (`ho`, `hc₀` are `rfl`), transporting
the `c₀`-dependent data `cp_q`, `td_q` along `ch.hc₀`, `ch.ho`. The cusp matrix `g_q`, the class
`c_q` and the representative `𝒜_P` are unchanged.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section ChoiceNormalize

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Transport of `OrbitTwistedQExpData` along an equality of base classes. -/
def castOrbitTwistedQExpData {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ c₀' : NarrowClassGroup F} (h : c₀ = c₀') {g : GL (Fin 2) F}
    {cp : OrbitCuspParams M 𝔫 c₀ g} (td : OrbitTwistedQExpData M 𝔫 c₀ cp) :
    OrbitTwistedQExpData M 𝔫 c₀' (h ▸ cp) := by
  subst h; exact td

/-- The base-class equation of a choice, in terms of `orbIdx ch.pkg q`. -/
theorem GeneralCuspLiftChoice.hc₀' {U : S7CommonUnramifiedSetup P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    ch.c₀ = orbitBaseClass 𝔫 (orbIdx ch.pkg q) :=
  ch.hc₀.trans (congrArg (orbitBaseClass 𝔫) ch.ho)

/-- Normalization of a choice: `o` and `c₀` become definitionally `orbIdx ch.pkg q` and its class. -/
def GeneralCuspLiftChoice.normalize {U : S7CommonUnramifiedSetup P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    GeneralCuspLiftChoice U 𝔫 q where
  pkg := ch.pkg
  o := orbIdx ch.pkg q
  ho := rfl
  c₀ := orbitBaseClass 𝔫 (orbIdx ch.pkg q)
  hc₀ := rfl
  c_q := ch.c_q
  hc_q := ch.hc₀' ▸ ch.hc_q
  𝒜_P := ch.𝒜_P
  h𝒜_cl := ch.h𝒜_cl
  h𝒜_cusp := ch.h𝒜_cusp
  h𝒜_pu := ch.h𝒜_pu
  g_q := ch.g_q
  hg_q := ch.hc₀' ▸ ch.hg_q
  hg_q_gl2 := ch.hg_q_gl2
  hg_pu := ch.hc₀' ▸ ch.hg_pu
  cp_q := ch.hc₀' ▸ ch.cp_q
  td_q := castOrbitTwistedQExpData ch.hc₀' ch.td_q

end ChoiceNormalize

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
