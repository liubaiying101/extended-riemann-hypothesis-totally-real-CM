module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.UnramifiedOrbitCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.OrbitIndexDia
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.GeneralCuspLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitTwistedQExpDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpParamsBuild

/-!
# General-Cusp Lift Choice

For any `q : Quotient (cuspDiaSetoid p 𝔫)` (standard or non-standard `p`-unramified cusp),
constructs `GeneralCuspLiftChoice U 𝔫 q` carrying `(𝒜_P, g_q, cp_q, td_q)` with no
`p`-denominators for all primes `p` (including `p = 2`).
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
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section GeneralCuspChoice

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Chosen `P`-cusp data `(𝒜_P, g_q, cp_q, td_q)` for a `G_dia`-orbit `q`. -/
structure GeneralCuspLiftChoice (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (q : Quotient (cuspDiaSetoid p 𝔫)) where
  pkg : PrimeToPCuspPackage F p 𝔫
  o : OrbitIndex 𝔫
  ho : o = orbIdx pkg q
  c₀ : NarrowClassGroup F
  hc₀ : c₀ = orbitBaseClass 𝔫 o
  c_q : NarrowClassGroup F
  hc_q : c_q = orbitClass 𝔫 c₀ (compQ pkg q)
  𝒜_P : CuspRep F
  h𝒜_cl : 𝒜_P.cl = c_q
  h𝒜_cusp : 𝒜_P.toCusp P 𝔫 = (Quotient.out q).1
  h𝒜_pu : IsPUnramCuspMat P p 𝔫 c_q 𝒜_P.mat
  g_q : GL (Fin 2) F
  hg_q : g_q = (orbitElem U.G 𝔫 c₀ 1 (compQ pkg q))⁻¹ * 𝒜_P.mat
  hg_q_gl2 : g_q ∈ GL2Plus F
  hg_pu : ∀ k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫,
    IsPUnramCuspMat P p 𝔫 (orbitClass 𝔫 c₀ k.2) (orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q)
  cp_q : OrbitCuspParams U.G 𝔫 c₀ g_q
  td_q : OrbitTwistedQExpData U.G 𝔫 c₀ cp_q

omit [IsTotallyReal F] in
lemma mkAdelicCusp_eq_of_leftB_rightK1 {𝔫 : (Ideal (𝓞 F))⁰} (t : F)
    {g₁ g₂ u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫)
    (heq : g₁ = diagEmb (E12 t) * g₂ * u) :
    mkAdelicCusp 𝔫 g₁ = mkAdelicCusp 𝔫 g₂ :=
  (Quotient.sound (s := adelicCuspSetoid F 𝔫)
    ⟨E12 t, mem_BorelPlus_iff.mpr ⟨E12_mem_GL2Plus t, by simp [E12]⟩, u, hu, heq⟩).symm

/-- Constructs `GeneralCuspLiftChoice U 𝔫 q` unconditionally from `primeToPNorm p 𝔫 ∣ orbitDGlob U.G`. -/
def mkGeneralCuspLiftChoice (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G) (q : Quotient (cuspDiaSetoid p 𝔫)) :
    GeneralCuspLiftChoice U 𝔫 q := by
  classical
  let pkg := mkPrimeToPCuspPackage p 𝔫
  let o := orbIdx pkg q
  let c₀ := orbitBaseClass 𝔫 o
  let c_q := orbitClass 𝔫 c₀ (compQ pkg q)
  have hc_q_eq : c_q = (pkg.rep q).cl := hlabel_class_of_pkg pkg q
  have hpu_rep : (pkg.rep q).toCusp pkg.P' 𝔫 ∈ CuspPUnram p 𝔫 := by
    rw [pkg.hrep_cusp q]; exact (Quotient.out q).2
  have hex := exists_pUnramCusp_mat_of_cusp P pkg.P' 𝔫 (pkg.rep q) hpu_rep (pkg.hrep_det q)
  let γ_P := hex.choose
  have hγ_gl2 : γ_P ∈ GL2Plus F := hex.choose_spec.choose_spec.choose_spec.1.1
  let 𝒜_P : CuspRep F := ⟨γ_P, hγ_gl2, c_q⟩
  have h𝒜_pu : IsPUnramCuspMat P p 𝔫 c_q 𝒜_P.mat := by
    dsimp only [𝒜_P, γ_P]; rw [hc_q_eq]; exact hex.choose_spec.choose_spec.choose_spec.1
  have h𝒜_cusp : 𝒜_P.toCusp P 𝔫 = (Quotient.out q).1 := by
    obtain ⟨t, u, -, hu_k1, hcusp_eq⟩ := hex.choose_spec
    rw [← pkg.hrep_cusp q]
    change mkAdelicCusp 𝔫 (cuspRepToGL P 𝒜_P) = mkAdelicCusp 𝔫 (cuspRepToGL pkg.P' (pkg.rep q))
    refine (mkAdelicCusp_eq_of_leftB_rightK1 (-t) hu_k1 ?_).symm
    simpa [𝒜_P, γ_P, cuspRepToGL, hc_q_eq, mul_assoc] using hcusp_eq
  let e₁ := orbitElem U.G 𝔫 c₀ 1 (compQ pkg q)
  let g_q := e₁⁻¹ * 𝒜_P.mat
  have hg_gl2 : g_q ∈ GL2Plus F :=
    (GL2Plus F).mul_mem ((GL2Plus F).inv_mem (orbitElem_mem_GL2Plus U.G 𝔫 c₀ 1 (compQ pkg q))) hγ_gl2
  have hg_pu : ∀ k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫,
      IsPUnramCuspMat P p 𝔫 (orbitClass 𝔫 c₀ k.2) (orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q) := fun k ↦ by
    have h := isPUnramCuspMat_orbitElem_mul U.G 𝔫 c₀ k (1, compQ pkg q) h𝒜_pu
    simpa [e₁, g_q, mul_assoc] using h
  let cp_q := (exists_orbitCuspParams U.G 𝔫 c₀ hg_pu).some
  let td_q := (exists_orbitTwistedQExpData U.G 𝔫 c₀ hg_gl2 cp_q hpr).some
  exact
    { pkg := pkg, o := o, ho := rfl, c₀ := c₀, hc₀ := rfl, c_q := c_q, hc_q := rfl
      𝒜_P := 𝒜_P, h𝒜_cl := rfl, h𝒜_cusp := h𝒜_cusp, h𝒜_pu := h𝒜_pu
      g_q := g_q, hg_q := rfl, hg_q_gl2 := hg_gl2, hg_pu := hg_pu, cp_q := cp_q, td_q := td_q }

end GeneralCuspChoice

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
