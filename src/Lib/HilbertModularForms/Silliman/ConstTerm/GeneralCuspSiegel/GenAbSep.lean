module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GenChartLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioGen
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.LevelSepPoint
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Lib.HilbertModularForms.Silliman.Rationality.UniformisationOrbit
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# General-`g_q` Analytic Continuation & Moduli/Torsion Separation (`GenAbSep`)

1. `orbitElem_conj_mem_gammaPrincipal_one_iff`: `orbitElem k` conjugates `GammaPrincipal P 1 c₀`
   onto `GammaPrincipal P 1 c_k`.
2. `gen_mf_ab_rel` and `gen_etaU_eq_of_ab_ratios_eq`: equal `.ab k fg` ratios imply equal moduli
   points `(U.G.X c_k).ηU (h_k • τ₁) = (U.G.X c_k).ηU (h_k • τ₂)`.
3. `gen_mf_tors_rel` and `gen_tors_eq_of_tors_ratios_eq`: equal `.tors k t s` ratios (over equal
   `ηU`) imply equal `muLine` torsion points in `(U.G.X c_k).A_U`.
4. `gen_exists_conj_gammaPrincipal_one_of_eta0_eq`: `tb.η₀ τ₁ = tb.η₀ τ₂` outside `.ab (1,1)`
   denominators yields `γ ∈ (GammaPrincipal P 1 c₀).comap (MulAut.conj g_q).toMonoidHom` with
   `γ • τ₁ = τ₂`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing NumberField
  TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
  Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  New New.LineBundle New.PointFn New.ProjSpace
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section AbTorsSep

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

omit [NumberField.IsTotallyReal F] in
private lemma K1_le_principalLevel_one (𝔫 : (Ideal (𝓞 F))⁰) :
    K1 𝔫 ≤ principalLevel F (Fin 2) (1 : Ideal (𝓞 F)) := by
  intro u hu
  obtain ⟨hMint, hMinv, -, -⟩ := mem_level1_iff.mp hu
  exact mem_principalLevel_iff.mpr
    ⟨hMint, hMinv, fun i j ↦ by
      rw [Ideal.one_eq_top, completedIdeal_top]; exact Submodule.mem_top⟩

/-- Conjugation by `orbitElem M 𝔫 c₀ k.1 k.2` carries `GammaPrincipal P 1 c₀` isomorphically onto
`GammaPrincipal P 1 (orbitClass 𝔫 c₀ k.2)`. -/
theorem orbitElem_conj_mem_gammaPrincipal_one_iff (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    (γ : GL (Fin 2) F) :
    orbitElem M 𝔫 c₀ k.1 k.2 * γ * (orbitElem M 𝔫 c₀ k.1 k.2)⁻¹ ∈
        GammaPrincipal P 1 (orbitClass 𝔫 c₀ k.2) ↔
      γ ∈ GammaPrincipal P 1 c₀ := by
  obtain ⟨uk, sk, huk, hdec⟩ := orbitElem_adelic_decomp M 𝔫 c₀ k.1 k.2
  have huk1 : uk ∈ principalLevel F (Fin 2) (1 : Ideal (𝓞 F)) := K1_le_principalLevel_one 𝔫 huk
  have he_pos : orbitElem M 𝔫 c₀ k.1 k.2 ∈ GL2Plus F := orbitElem_mem_GL2Plus M 𝔫 c₀ k.1 k.2
  set e := orbitElem M 𝔫 c₀ k.1 k.2; set c_k := orbitClass 𝔫 c₀ k.2
  have hdec_inv : (componentRep P c₀)⁻¹ * (diagEmb e)⁻¹ =
      scalarGL sk * uk⁻¹ * (componentRep P c_k)⁻¹ := by
    have h := congrArg Inv.inv hdec
    simpa [mul_inv_rev, inv_inv, mul_assoc] using h
  constructor
  · rintro ⟨hGL, w, hw, hw_eq⟩
    have hγGL : γ ∈ GL2Plus F := by
      have := mul_mem (mul_mem (inv_mem he_pos) hGL) he_pos; simpa [mul_assoc] using this
    refine ⟨hγGL, uk⁻¹ * w * uk, mul_mem (mul_mem (inv_mem huk1) hw) huk1, ?_⟩
    change componentRep P c₀ * (uk⁻¹ * w * uk) * (componentRep P c₀)⁻¹ = diagEmb γ
    have hw' : componentRep P c_k * w * (componentRep P c_k)⁻¹ =
        diagEmb e * diagEmb γ * (diagEmb e)⁻¹ := by
      simpa [MulAut.conj_apply, map_mul, map_inv] using hw_eq
    have h1 : diagEmb γ = (diagEmb e)⁻¹ * (componentRep P c_k * w * (componentRep P c_k)⁻¹) *
        diagEmb e := by rw [hw']; group
    have hL : (diagEmb e)⁻¹ * componentRep P c_k = componentRep P c₀ * scalarGL sk * uk⁻¹ := by
      have := congrArg (fun z ↦ (diagEmb e)⁻¹ * z * scalarGL sk * uk⁻¹) hdec
      group at this ⊢; exact this.symm
    have hR : (componentRep P c_k)⁻¹ * diagEmb e = uk * (scalarGL sk)⁻¹ * (componentRep P c₀)⁻¹ := by
      have := congrArg Inv.inv hL; simpa [mul_inv_rev, mul_assoc] using this
    rw [h1]
    calc componentRep P c₀ * (uk⁻¹ * w * uk) * (componentRep P c₀)⁻¹
        = componentRep P c₀ * (scalarGL sk * (uk⁻¹ * w * uk) * (scalarGL sk)⁻¹) *
            (componentRep P c₀)⁻¹ := by
          rw [← scalarGL_comm, mul_assoc (uk⁻¹ * w * uk), mul_inv_cancel, mul_one]
      _ = (componentRep P c₀ * scalarGL sk * uk⁻¹) * w *
            (uk * (scalarGL sk)⁻¹ * (componentRep P c₀)⁻¹) := by group
      _ = _ := by rw [← hL, ← hR]; group
  · rintro ⟨hGL, w, hw, hw_eq⟩
    refine ⟨mul_mem (mul_mem he_pos hGL) (Subgroup.inv_mem _ he_pos), uk * w * uk⁻¹,
      mul_mem (mul_mem huk1 hw) (Subgroup.inv_mem _ huk1), ?_⟩
    change componentRep P c_k * (uk * w * uk⁻¹) * (componentRep P c_k)⁻¹ = diagEmb (e * γ * e⁻¹)
    have hw' : diagEmb γ = componentRep P c₀ * w * (componentRep P c₀)⁻¹ := by
      simpa [MulAut.conj_apply] using hw_eq.symm
    rw [map_mul, map_mul, map_inv, hw']
    calc componentRep P c_k * (uk * w * uk⁻¹) * (componentRep P c_k)⁻¹
        = componentRep P c_k * (uk * ((scalarGL sk)⁻¹ * w * scalarGL sk) * uk⁻¹) *
            (componentRep P c_k)⁻¹ := by
          rw [← map_inv scalarGL, ← scalarGL_comm sk⁻¹ w, mul_assoc w, map_inv,
            inv_mul_cancel, mul_one]
      _ = (componentRep P c_k * uk * (scalarGL sk)⁻¹) * w *
            (scalarGL sk * uk⁻¹ * (componentRep P c_k)⁻¹) := by group
      _ = _ := by rw [← hdec, ← hdec_inv]; group

lemma analyticAt_comp_mobius {h : GL (Fin 2) F} (hh : h ∈ GL2Plus F)
    {f : HilbertHalfSpace F → ℂ}
    (hf : ∀ z ∈ halfSpaceSet F, AnalyticAt ℂ (fun x ↦ f (fun w ↦ UpperHalfPlane.ofComplex (x w))) z)
    {z : InfinitePlace F → ℂ} (hz : z ∈ halfSpaceSet F) :
    AnalyticAt ℂ (fun x ↦ f (h • fun w ↦ UpperHalfPlane.ofComplex (x w))) z := by
  let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
    fun x w ↦ ((h • fun v ↦ UpperHalfPlane.ofComplex (x v)) w : ℂ)
  have hmob_mem : mob z ∈ halfSpaceSet F := fun w ↦
    ((h • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos
  refine ((hf (mob z) hmob_mem).comp (analyticAt_gl2Plus_mobius hh hz)).congr
    (Filter.Eventually.of_forall fun x ↦ congrArg f (funext fun w ↦
      UpperHalfPlane.ofComplex_apply_of_im_pos ((h • fun v ↦ UpperHalfPlane.ofComplex (x v)) w).im_pos))

lemma eventually_landsIn_W_K1
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g_q : GL (Fin 2) F} (hg_pos : g_q ∈ GL2Plus F) (ch : OrbitK1ChartData U.G 𝔫 c₀) :
    ∀ᶠ z in 𝓝 (fun w ↦ ((g_q⁻¹ • ch.τ₀ : HilbertHalfSpace F) w : ℂ)),
      LandsIn ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point
        (g_q • fun w ↦ UpperHalfPlane.ofComplex (z w))).left ch.W_K1 := by
  let τ_g : HilbertHalfSpace F := g_q⁻¹ • ch.τ₀
  have hgtg : g_q • τ_g = ch.τ₀ := by dsimp only [τ_g]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
  let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
    fun z w ↦ ((g_q • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
  have hmob_eq : mob (fun w ↦ (τ_g w : ℂ)) = fun w ↦ (ch.τ₀ w : ℂ) := funext fun w ↦ by
    dsimp only [mob]
    rw [show (fun v ↦ UpperHalfPlane.ofComplex (τ_g v : ℂ)) = τ_g from
      funext fun v ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ_g v).im_pos, hgtg]
  filter_upwards [(analyticAt_gl2Plus_mobius hg_pos (fun w ↦ (τ_g w).im_pos)).continuousAt.eventually
    (hmob_eq.symm ▸ ch.hW_K1_nhd ch.τ₀ ch.hW_K1_pt)] with z hz
  rwa [show (fun w ↦ UpperHalfPlane.ofComplex (mob z w)) =
      g_q • fun w ↦ UpperHalfPlane.ofComplex (z w) from
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos
      ((g_q • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos] at hz

/-- Global analytic relation for `.ab k fg` at ANY cusp `g_q ∈ GL2Plus F` and ALL `τ ∈ ℍ^F`. -/
theorem gen_mf_ab_rel (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg_pos : g_q ∈ GL2Plus F)
    {cp : OrbitCuspParams U.G 𝔫 c₀ g_q} {ch : OrbitK1ChartData U.G 𝔫 c₀}
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    (mf : OrbitK1ModFormData U 𝔫 c₀ ch cp M_core c_star)
    (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫)
    (fg : OrbitΩ U.G (orbitClass 𝔫 c₀ k.2) → OrbitT U.G (orbitClass 𝔫 c₀ k.2))
    (τ : HilbertHalfSpace F) :
    let c_k := orbitClass 𝔫 c₀ k.2
    let h_k := orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q
    let θ (τ' : HilbertHalfSpace F) (ω : OrbitΩ U.G c_k) (s : OrbitT U.G c_k) : ℂ :=
      rmLevelScaleFactor (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (U.G.i c_k) ω τ' *
        rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) τ' s
          (rmLevelLift (P.t c_k) (U.G.e c_k) (U.G.r c_k ^ U.G.i c_k *
            (U.G.r c_k * U.G.r c_k * 1)) τ' ω)
    mf.numFn (.ab k fg) τ * (∏ ω, θ (h_k • τ) ω ((ch.uab k).s₀ ω)) =
      mf.denFn (.ab k fg) τ * (∏ ω, θ (h_k • τ) ω (fg ω)) := by
  classical
  intro c_k h_k θ
  have hh_pos : h_k ∈ GL2Plus F := mul_mem (orbitElem_mem_GL2Plus U.G 𝔫 c₀ k.1 k.2) hg_pos
  have hθ_an (ω s) : AnalyticOnNhd ℂ
      (fun z ↦ θ (h_k • fun w ↦ UpperHalfPlane.ofComplex (z w)) ω s) (halfSpaceSet F) :=
    fun _ hz ↦ analyticAt_comp_mobius (f := fun τ' ↦ θ τ' ω s) hh_pos
      (fun _ h ↦ rmLevelScaleFactor_mul_analyticAt_tau (P.t c_k) (U.G.he c_k) one_ne_zero
        (U.G.i c_k) ω s h) hz
  let s₀ := (ch.uab k).s₀
  let Φ (z : InfinitePlace F → ℂ) : ℂ :=
    let τ' := fun w ↦ UpperHalfPlane.ofComplex (z w)
    mf.numFn (.ab k fg) τ' * (∏ ω, θ (h_k • τ') ω (s₀ ω)) -
      mf.denFn (.ab k fg) τ' * (∏ ω, θ (h_k • τ') ω (fg ω))
  have hΦ_an : AnalyticOnNhd ℂ Φ (halfSpaceSet F) := fun z hz ↦ by
    have hna := (mf.hnum_mod (.ab k fg)).1.analyticAt_of_finiteDimensional
      (isOpen_halfSpaceSet.mem_nhds hz)
    have hda := (mf.hden_mod (.ab k fg)).1.analyticAt_of_finiteDimensional
      (isOpen_halfSpaceSet.mem_nhds hz)
    have hp1 : AnalyticAt ℂ
        (fun x ↦ ∏ ω, θ (h_k • fun w ↦ UpperHalfPlane.ofComplex (x w)) ω (s₀ ω)) z :=
      (Finset.analyticAt_prod Finset.univ fun ω _ ↦ hθ_an ω (s₀ ω) z hz).congr
        (Filter.Eventually.of_forall fun _ ↦ Finset.prod_apply _ _ _)
    have hp2 : AnalyticAt ℂ
        (fun x ↦ ∏ ω, θ (h_k • fun w ↦ UpperHalfPlane.ofComplex (x w)) ω (fg ω)) z :=
      (Finset.analyticAt_prod Finset.univ fun ω _ ↦ hθ_an ω (fg ω) z hz).congr
        (Filter.Eventually.of_forall fun _ ↦ Finset.prod_apply _ _ _)
    exact (hna.mul hp1).sub (hda.mul hp2)
  have hev : Φ =ᶠ[𝓝 (fun w ↦ ((g_q⁻¹ • ch.τ₀ : HilbertHalfSpace F) w : ℂ))] 0 := by
    filter_upwards [eventually_landsIn_W_K1 U 𝔫 c₀ hg_pos ch] with z hz'
    let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    obtain ⟨-, hnum_eq⟩ := mf.heval (.ab k fg) τ' hz'
    have hlands := ((ch.hW_K1_iff_scale 1 (g_q • τ')).mp (by
      have hone : (orbitK1ScaleAct U.G 𝔫 c₀ 1).asIso.hom = 𝟙 _ := by rw [map_one]; rfl
      rwa [hone, Category.comp_id])).1 k
    rw [← gl2_mul_smul] at hlands
    have hprod_ne : (∏ ω, θ (h_k • τ') ω (s₀ ω)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ω _ ↦
        mul_ne_zero (rmLevelScaleFactor_ne_zero _ _ _ _ _ ω _)
          ((((ch.uab k).hW_Uab_iff _).mp hlands).1 ω)
    have hrat : orbitK1GenVal U.G 𝔫 c₀ ch.uab ch.tors 1 (g_q • τ') (.ab k fg) =
        (∏ ω, θ (h_k • τ') ω (fg ω)) / (∏ ω, θ (h_k • τ') ω (s₀ ω)) := by
      change orbitAbRatio U.G c_k s₀ (orbitElem U.G 𝔫 c₀ k.1 k.2 • (g_q • τ')) fg = _
      rw [← gl2_mul_smul]; dsimp only [orbitAbRatio, θ, h_k]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← div_eq_mul_inv,
        mul_div_mul_left _ _ (Finset.prod_ne_zero_iff.mpr fun ω _ ↦
          rmLevelScaleFactor_ne_zero _ _ _ _ _ ω _)]
    dsimp only [Φ, Pi.zero_apply]
    rw [hnum_eq, hrat, mul_assoc, div_mul_cancel₀ _ hprod_ne, sub_self]
  have hzero := hΦ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isConnected_halfSpaceSet.isPreconnected (fun w ↦ ((g_q⁻¹ • ch.τ₀) w).im_pos) hev
    (fun w ↦ (τ w).im_pos)
  have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
  simpa only [Φ, hτ_eq, Pi.zero_apply, sub_eq_zero] using hzero

/-- Equal `.ab k fg` modular-form ratios (outside denominators) give equal moduli points `ηU`. -/
theorem gen_etaU_eq_of_ab_ratios_eq (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg_pos : g_q ∈ GL2Plus F)
    {cp : OrbitCuspParams U.G 𝔫 c₀ g_q} {ch : OrbitK1ChartData U.G 𝔫 c₀}
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    (mf : OrbitK1ModFormData U 𝔫 c₀ ch cp M_core c_star)
    (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) {τ₁ τ₂ : HilbertHalfSpace F}
    (hden₁ : ∀ fg, mf.denFn (.ab k fg) τ₁ ≠ 0)
    (hden₂ : ∀ fg, mf.denFn (.ab k fg) τ₂ ≠ 0)
    (heq : ∀ fg, mf.numFn (.ab k fg) τ₁ / mf.denFn (.ab k fg) τ₁ =
      mf.numFn (.ab k fg) τ₂ / mf.denFn (.ab k fg) τ₂) :
    (U.G.X (orbitClass 𝔫 c₀ k.2)).ηU ((orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q) • τ₁) =
      (U.G.X (orbitClass 𝔫 c₀ k.2)).ηU ((orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q) • τ₂) := by
  classical
  let c_k := orbitClass 𝔫 c₀ k.2
  let h_k := orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q
  let s₀ := (ch.uab k).s₀
  let θ (τ' : HilbertHalfSpace F) (ω : OrbitΩ U.G c_k) (s : OrbitT U.G c_k) : ℂ :=
    rmLevelScaleFactor (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (U.G.i c_k) ω τ' *
      rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) τ' s
        (rmLevelLift (P.t c_k) (U.G.e c_k) (U.G.r c_k ^ U.G.i c_k *
          (U.G.r c_k * U.G.r c_k * 1)) τ' ω)
  have hprod_ne (τ : HilbertHalfSpace F) (hd : ∀ fg, mf.denFn (.ab k fg) τ ≠ 0) :
      (∏ ω, θ (h_k • τ) ω (s₀ ω)) ≠ 0 := by
    have hgood (ω : OrbitΩ U.G c_k) : ∃ s, θ (h_k • τ) ω s ≠ 0 := by
      obtain ⟨s, hs⟩ := exists_rmLevelThetaCoord_apply_ne_zero (P.t c_k) (U.G.he c_k) odd_one
        (U.G.hr c_k) (h_k • τ) (by have := U.G.hr3 c_k; omega) _
      exact ⟨s, mul_ne_zero (rmLevelScaleFactor_ne_zero _ _ _ _ _ ω _) hs⟩
    choose fg_g hfg_g using hgood
    have hrhs := mul_ne_zero (hd fg_g)
      ((Finset.prod_ne_zero_iff (s := Finset.univ)).mpr fun ω _ ↦ hfg_g ω)
    rw [← gen_mf_ab_rel U 𝔫 c₀ hg_pos mf k fg_g τ] at hrhs
    exact right_ne_zero_of_mul hrhs
  have hs0₁ := hprod_ne τ₁ hden₁; have hs0₂ := hprod_ne τ₂ hden₂
  refine ηU_eq_of_levelCoord_proportional (U.G.X c_k) fun ω₀ ↦ ?_
  have hs1ω := Finset.prod_ne_zero_iff.mp hs0₁ ω₀ (Finset.mem_univ ω₀)
  have hs2ω := Finset.prod_ne_zero_iff.mp hs0₂ ω₀ (Finset.mem_univ ω₀)
  have hsc1 := rmLevelScaleFactor_ne_zero (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (U.G.i c_k) ω₀ (h_k • τ₁)
  have hsc2 := rmLevelScaleFactor_ne_zero (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (U.G.i c_k) ω₀ (h_k • τ₂)
  refine ⟨(θ (h_k • τ₂) ω₀ (s₀ ω₀) / θ (h_k • τ₁) ω₀ (s₀ ω₀)) *
      (rmLevelScaleFactor (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (U.G.i c_k) ω₀ (h_k • τ₁) /
       rmLevelScaleFactor (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (U.G.i c_k) ω₀ (h_k • τ₂)),
    mul_ne_zero (div_ne_zero hs2ω hs1ω) (div_ne_zero hsc1 hsc2), fun s ↦ ?_⟩
  have hrat : (∏ ω, θ (h_k • τ₁) ω (Function.update s₀ ω₀ s ω)) / (∏ ω, θ (h_k • τ₁) ω (s₀ ω)) =
      (∏ ω, θ (h_k • τ₂) ω (Function.update s₀ ω₀ s ω)) / (∏ ω, θ (h_k • τ₂) ω (s₀ ω)) := by
    have h1 : mf.numFn (.ab k (Function.update s₀ ω₀ s)) τ₁ /
        mf.denFn (.ab k (Function.update s₀ ω₀ s)) τ₁ = _ :=
      (div_eq_div_iff (hden₁ _) hs0₁).mpr
        ((gen_mf_ab_rel U 𝔫 c₀ hg_pos mf k _ τ₁).trans (mul_comm _ _))
    have h2 : mf.numFn (.ab k (Function.update s₀ ω₀ s)) τ₂ /
        mf.denFn (.ab k (Function.update s₀ ω₀ s)) τ₂ = _ :=
      (div_eq_div_iff (hden₂ _) hs0₂).mpr
        ((gen_mf_ab_rel U 𝔫 c₀ hg_pos mf k _ τ₂).trans (mul_comm _ _))
    exact h1.symm.trans ((heq _).trans h2)
  have hupd (τ' : HilbertHalfSpace F) (hs0 : (∏ ω, θ τ' ω (s₀ ω)) ≠ 0) :
      (∏ ω, θ τ' ω (Function.update s₀ ω₀ s ω)) / (∏ ω, θ τ' ω (s₀ ω)) =
        θ τ' ω₀ s / θ τ' ω₀ (s₀ ω₀) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun ω ↦ θ τ' ω (Function.update s₀ ω₀ s ω)) (Finset.mem_univ ω₀),
      ← Finset.mul_prod_erase Finset.univ (fun ω ↦ θ τ' ω (s₀ ω)) (Finset.mem_univ ω₀),
      Function.update_self, Finset.prod_congr rfl fun ω hω ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hω)]]
    exact mul_div_mul_right _ _ fun h0 ↦ hs0 (by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ω₀), h0, mul_zero])
  rw [hupd _ hs0₁, hupd _ hs0₂] at hrat
  have hθ2 : θ (h_k • τ₂) ω₀ s = (θ (h_k • τ₂) ω₀ (s₀ ω₀) / θ (h_k • τ₁) ω₀ (s₀ ω₀)) *
      θ (h_k • τ₁) ω₀ s := by
    have := (div_eq_div_iff hs1ω hs2ω).mp hrat
    field_simp [hs1ω, hs2ω]; linear_combination -this
  have h1 := hθ2; dsimp only [θ] at h1
  refine mul_left_cancel₀ hsc2 ?_
  rw [show (orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q) = h_k from rfl, h1]
  have hs1' : rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (h_k • τ₁) (s₀ ω₀) _ ≠ 0 :=
    right_ne_zero_of_mul hs1ω
  dsimp only [θ]; field_simp [hsc1, hsc2, hs1']

/-- General-`g_q` orbit separation: equal `.ab (1,1)` ratios give
`γ ∈ (GammaPrincipal P 1 c₀).comap (MulAut.conj g_q).toMonoidHom` with `γ • τ₁ = τ₂`. -/
theorem gen_exists_conj_gammaPrincipal_one_of_ab_ratios_eq
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g_q : GL (Fin 2) F} (hg_pos : g_q ∈ GL2Plus F)
    {cp : OrbitCuspParams U.G 𝔫 c₀ g_q} {ch : OrbitK1ChartData U.G 𝔫 c₀}
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    (mf : OrbitK1ModFormData U 𝔫 c₀ ch cp M_core c_star)
    {τ₁ τ₂ : HilbertHalfSpace F}
    (hden₁ : ∀ fg, mf.denFn (.ab (1, 1) fg) τ₁ ≠ 0)
    (hden₂ : ∀ fg, mf.denFn (.ab (1, 1) fg) τ₂ ≠ 0)
    (heq : ∀ fg, mf.numFn (.ab (1, 1) fg) τ₁ / mf.denFn (.ab (1, 1) fg) τ₁ =
      mf.numFn (.ab (1, 1) fg) τ₂ / mf.denFn (.ab (1, 1) fg) τ₂) :
    ∃ γ ∈ (GammaPrincipal P 1 c₀).comap (MulAut.conj g_q).toMonoidHom, γ • τ₁ = τ₂ := by
  have hη := gen_etaU_eq_of_ab_ratios_eq U 𝔫 c₀ hg_pos mf (1, 1) hden₁ hden₂ heq
  let e₀ := orbitElem U.G 𝔫 c₀ 1 1
  obtain ⟨β, hβ, hβτ⟩ := exists_gammaPrincipal_one_smul_eq_of_ηU_eq P (orbitClass 𝔫 c₀ 1)
    (U.G.X (orbitClass 𝔫 c₀ 1)) hη.symm
  let γ := (e₀ * g_q)⁻¹ * β * (e₀ * g_q)
  refine ⟨γ, ?_, ?_⟩
  · change g_q * γ * g_q⁻¹ ∈ GammaPrincipal P 1 c₀
    rw [← orbitElem_conj_mem_gammaPrincipal_one_iff U.G 𝔫 c₀ (1, 1)]
    have hconj : e₀ * (g_q * γ * g_q⁻¹) * e₀⁻¹ = β := by dsimp only [γ]; group
    rwa [hconj]
  · dsimp only [γ]
    rw [gl2_mul_smul, gl2_mul_smul, hβτ, ← gl2_mul_smul, inv_mul_cancel, one_smul]

end AbTorsSep

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
