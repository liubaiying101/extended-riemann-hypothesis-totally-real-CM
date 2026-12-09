module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1Act
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpCore
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.OrbitBaseChartGen
import Mathlib.Tactic.HaveI

/-!
# Orbit Base Algebraic-Independence Auxiliaries (`OrbitBaseAlgIndepAux`)

Helper lemmas for `OrbitBaseAlgIndep`:
- `holomorphic_den_ne_nhd`: nonvanishing of a non-zero `orbitK1Scheme` section on a complex
  neighborhood of `τ₁`.
- `orbitBase_sec_eq_of_frac`: clearing a denominator in `FunctionField (orbitK1Scheme ...)`
  to an equality of sections on the intersection open `W'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain Limits
  NumberField NumberField.InfinitePlace TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section OrbitBaseAlgIndepAux

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- A nonzero section `den` on `core.ch.W_K1 ⊆ orbitK1Scheme` evaluates non-zero on a complex
neighborhood of `τ₁`, where `g_std • τ₁ = core.ch.τ₀`. -/
lemma holomorphic_den_ne_nhd (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g_std : GL (Fin 2) F} (hg_std : g_std ∈ GL2Plus F)
    (cp : OrbitCuspParams M 𝔫 c₀ g_std) (core : OrbitK1QExpCoreData M 𝔫 c₀ cp)
    {τ₁ : HilbertHalfSpace F} (hgτ₁ : g_std • τ₁ = core.ch.τ₀)
    {den : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), core.ch.W_K1)} (hden : den ≠ 0) :
    ∀ᶠ z in 𝓝 (fun w ↦ (τ₁ w : ℂ)),
      ofSection den (.of ℂ)
        ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point
          (g_std • fun w ↦ UpperHalfPlane.ofComplex (z w))).left ≠ 0 := by
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Nonempty core.ch.W_K1 :=
    ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point core.ch.τ₀).left specCPt, core.ch.hW_K1_pt trivial⟩⟩
  have hden_ev_ne : ofSection den (.of ℂ)
      ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point core.ch.τ₀).left ≠ 0 := by
    rw [ofSection_eq_genericPtFieldMap core.ch.hτ₀_gen core.ch.hW_K1_pt]
    exact (map_ne_zero_iff _ (RingHom.injective _)).mpr
      ((map_ne_zero_iff _ ((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField_injective _)).mpr hden)
  let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
    fun z w ↦ ((g_std • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
  have hτ₁' : (fun v ↦ UpperHalfPlane.ofComplex (τ₁ v : ℂ)) = τ₁ :=
    funext fun v ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₁ v).im_pos
  have hmob_τ₁ : mob (fun w ↦ (τ₁ w : ℂ)) = fun w ↦ (core.ch.τ₀ w : ℂ) := by
    funext w; dsimp only [mob]; rw [hτ₁', hgτ₁]
  have hhol := (holomorphicAt_orbitK1Closure_point M 𝔫 c₀ (muLine P 𝔫)
    (τ₀ := mob fun w ↦ (τ₁ w : ℂ))
    (fun w ↦ by rw [hmob_τ₁]; exact (core.ch.τ₀ w).im_pos)).comp (g := mob)
      (analyticAt_gl2Plus_mobius hg_std fun w ↦ (τ₁ w).im_pos)
  have hτ₀_ofC : (fun w ↦ UpperHalfPlane.ofComplex (core.ch.τ₀ w : ℂ)) = core.ch.τ₀ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (core.ch.τ₀ w).im_pos
  have hlands' : LandsIn ((fun z ↦ ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point
      (fun w ↦ UpperHalfPlane.ofComplex (z w))).left) (mob fun w ↦ (τ₁ w : ℂ))) core.ch.W_K1 := by
    dsimp only; rw [hmob_τ₁, hτ₀_ofC]; exact core.ch.hW_K1_pt
  have han := (hhol (isRegularOn_ofSection den) hlands').2
  have hne0 : ofSection den (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point
      (fun w ↦ UpperHalfPlane.ofComplex (mob (fun v ↦ (τ₁ v : ℂ)) w))).left ≠ 0 := by
    dsimp only [Function.comp_apply]; rw [hmob_τ₁, hτ₀_ofC]; exact hden_ev_ne
  exact (han.continuousAt.eventually_ne hne0).mono fun z hz ↦ by
    have hce : (fun w ↦ UpperHalfPlane.ofComplex (mob z w)) =
        g_std • fun w ↦ UpperHalfPlane.ofComplex (z w) :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos
        ((g_std • fun v ↦ UpperHalfPlane.ofComplex (z v) : HilbertHalfSpace F) w).im_pos
    dsimp only [Function.comp_apply] at hz; rwa [hce] at hz

/-- Given a fraction representation `num / den` in `FunctionField (orbitK1Scheme ...)` of the
pullback of `chZ.s idx`, clear the denominator to obtain an equality of sections on
`core.ch.W_K1 ⊓ π₁ ⁻¹ᵁ chZ.W_Z`. -/
lemma orbitBase_sec_eq_of_frac (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g_std : GL (Fin 2) F} (cp : OrbitCuspParams M 𝔫 c₀ g_std)
    (core : OrbitK1QExpCoreData M 𝔫 c₀ cp) (chZ : OrbitBaseChartGenData M 𝔫 c₀ core.ch.τ₀)
    (idx : Σ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, OrbitBaseFactorType M 𝔫 c₀ j.2)
    (num den : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), core.ch.W_K1)) (hden : den ≠ 0)
    (hfrac :
      letI := isIntegral_orbitBaseScheme M 𝔫 c₀
      letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
      letI : IsDominant (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left := isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
      letI : Nonempty chZ.W_Z := ⟨⟨((orbitBaseClosure M 𝔫 c₀).point core.ch.τ₀).left specCPt, chZ.hW_Z_pt trivial⟩⟩
      letI : Nonempty core.ch.W_K1 := ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point core.ch.τ₀).left specCPt, core.ch.hW_K1_pt trivial⟩⟩
      (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left).hom
          (((orbitBaseScheme M 𝔫 c₀).germToFunctionField chZ.W_Z).hom (chZ.s idx)) =
        ((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField core.ch.W_K1).hom num /
          ((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField core.ch.W_K1).hom den) :
    let π₁ := (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left
    let W' := core.ch.W_K1 ⊓ π₁ ⁻¹ᵁ chZ.W_Z
    (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).presheaf.map (homOfLE (inf_le_left : W' ≤ core.ch.W_K1)).op num =
      (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).presheaf.map (homOfLE (inf_le_left : W' ≤ core.ch.W_K1)).op den *
        π₁.appLE chZ.W_Z W' inf_le_right (chZ.s idx) := by
  let _ : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let U_K1 := orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let _ : AlgebraicGeometry.IsIntegral U_K1 := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  have _ : IsDominant (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left := isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
  let π₁ := (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left
  let W' := core.ch.W_K1 ⊓ π₁ ⁻¹ᵁ chZ.W_Z
  let _ : Nonempty chZ.W_Z := ⟨⟨((orbitBaseClosure M 𝔫 c₀).point core.ch.τ₀).left specCPt, chZ.hW_Z_pt trivial⟩⟩
  let _ : Nonempty core.ch.W_K1 := ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point core.ch.τ₀).left specCPt, core.ch.hW_K1_pt trivial⟩⟩
  let _ : Nonempty W' := ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point core.ch.τ₀).left specCPt,
    core.ch.hW_K1_pt trivial, by
      change π₁ _ ∈ chZ.W_Z
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, orbitK1ToBase_point]
      exact chZ.hW_Z_pt trivial⟩⟩
  apply U_K1.germToFunctionField_injective W'
  have hres (x : Γ(U_K1, core.ch.W_K1)) :
      (U_K1.germToFunctionField W').hom (U_K1.presheaf.map (homOfLE (inf_le_left : W' ≤ core.ch.W_K1)).op x) =
        (U_K1.germToFunctionField core.ch.W_K1).hom x :=
    ConcreteCategory.congr_hom (U_K1.presheaf.germ_res (homOfLE inf_le_left)
      (genericPoint U_K1) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W')) x
  have happ : (U_K1.germToFunctionField W').hom (π₁.appLE chZ.W_Z W' inf_le_right (chZ.s idx)) =
      (dominantFunctionFieldMap π₁).hom (((orbitBaseScheme M 𝔫 c₀).germToFunctionField chZ.W_Z).hom (chZ.s idx)) :=
    (ConcreteCategory.congr_hom (U_K1.presheaf.germ_res (homOfLE (show W' ≤ π₁ ⁻¹ᵁ chZ.W_Z from inf_le_right))
      (genericPoint U_K1) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W'))
      (π₁.app chZ.W_Z (chZ.s idx))).trans
      (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap π₁ chZ.W_Z).symm (chZ.s idx))
  rw [map_mul, hres num, hres den, happ, hfrac, mul_div_cancel₀ _
    ((map_ne_zero_iff _ (U_K1.germToFunctionField_injective core.ch.W_K1)).mpr hden)]

/-- Evaluates a cleared-denominator section equality on `core.ch.W_K1 ⊓ π₁ ⁻¹ᵁ chZ.W_Z` at the
complex point `g_std • τ`. -/
lemma orbitBase_eval_eq_of_sec_eq (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g_std : GL (Fin 2) F} (cp : OrbitCuspParams M 𝔫 c₀ g_std)
    (core : OrbitK1QExpCoreData M 𝔫 c₀ cp) (chZ : OrbitBaseChartGenData M 𝔫 c₀ core.ch.τ₀)
    (idx : Σ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, OrbitBaseFactorType M 𝔫 c₀ j.2)
    (num den : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), core.ch.W_K1))
    (hsec :
      let π₁ := (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left
      let W' := core.ch.W_K1 ⊓ π₁ ⁻¹ᵁ chZ.W_Z
      (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).presheaf.map (homOfLE (inf_le_left : W' ≤ core.ch.W_K1)).op num =
        (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).presheaf.map (homOfLE (inf_le_left : W' ≤ core.ch.W_K1)).op den *
          π₁.appLE chZ.W_Z W' inf_le_right (chZ.s idx))
    (τ : HilbertHalfSpace F)
    (hzK : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g_std • τ)).left core.ch.W_K1)
    (hzZ : LandsIn ((orbitBaseClosure M 𝔫 c₀).point (g_std • τ)).left chZ.W_Z) :
    ofSection num (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g_std • τ)).left =
      ofSection den (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g_std • τ)).left *
        ofSection (chZ.s idx) (.of ℂ) ((orbitBaseClosure M 𝔫 c₀).point (g_std • τ)).left := by
  let U_K1 := orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let π₁ := (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left
  let W' := core.ch.W_K1 ⊓ π₁ ⁻¹ᵁ chZ.W_Z
  have hW' : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g_std • τ)).left W' :=
    fun x hx ↦ ⟨hzK hx, by
      change π₁ _ ∈ chZ.W_Z
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, orbitK1ToBase_point]
      exact hzZ hx⟩
  have hev := congrArg (evalAtComplexPoint
    ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g_std • τ)).left hW') hsec
  rw [map_mul] at hev
  change ofSection (U_K1.presheaf.map (homOfLE (inf_le_left : W' ≤ core.ch.W_K1)).op num) (.of ℂ) _ =
    ofSection (U_K1.presheaf.map (homOfLE (inf_le_left : W' ≤ core.ch.W_K1)).op den) (.of ℂ) _ *
      ofSection (π₁.appLE chZ.W_Z W' inf_le_right (chZ.s idx)) (.of ℂ) _ at hev
  have hres (s : Γ(U_K1, core.ch.W_K1)) :
      ofSection (U_K1.presheaf.map (homOfLE (inf_le_left : W' ≤ core.ch.W_K1)).op s) (.of ℂ)
          ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g_std • τ)).left =
        ofSection s (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g_std • τ)).left :=
    (show Scheme.Hom.appLE (𝟙 U_K1) core.ch.W_K1 W' (show W' ≤ (𝟙 U_K1) ⁻¹ᵁ core.ch.W_K1 from inf_le_left) s =
        U_K1.presheaf.map (homOfLE (inf_le_left : W' ≤ core.ch.W_K1)).op s from
      by rw [Scheme.Hom.appLE]; exact ConcreteCategory.congr_hom (Category.id_comp _) s) ▸
      ofSection_appLE (𝟙 U_K1) (show W' ≤ (𝟙 U_K1) ⁻¹ᵁ core.ch.W_K1 from inf_le_left) s hW'
  rwa [hres num, hres den, ofSection_appLE π₁ inf_le_right _ hW',
    show ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g_std • τ)).left ≫ π₁ =
      ((orbitBaseClosure M 𝔫 c₀).point (g_std • τ)).left from
        congrArg Over.Hom.left (orbitK1ToBase_point M 𝔫 c₀ (muLine P 𝔫) (g_std • τ))] at hev

end OrbitBaseAlgIndepAux

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
