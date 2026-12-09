module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.SiegelChartComplex
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.AugBaseCoords
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexChartNoether
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.SiegelChartBuild
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.UncondDimBoundAux
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.GammaCoreIdeal
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.NormProductForms
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.SiegelChartBuildAux
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.SiegelChartSurj
import Lib.HilbertModularForms.Silliman.Rationality.ComplexGAGAEngine
import Lib.HilbertModularForms.Silliman.Rationality.GammaPrincipalLevels
import Lib.HilbertModularForms.Silliman.Rationality.HolomorphicRootBranches
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj

/-!
# Conjugated-Ambient `SiegelChartComplexData` Assembly (`GenSiegelBuild`)

Generalizes `exists_siegelChartComplexData_abstract` from `G₁ = GammaPrincipal P 1 c₀` to
`G₁ = (GammaPrincipal P 1 c₀).comap (MulAut.conj g_q).toMonoidHom` for any `g_q ∈ GL2Plus F`, using
the three-step congruence sandwich
`GammaPrincipal P M_sub c₀ ≤ Γ_norm ≤ GammaPrincipal P M_core c₀` with `Γ_norm ◁ G₁`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Metric MvPolynomial
  NumberField NumberField.InfinitePlace TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
  Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.Rationality
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section ConjBuild

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- For any `g ∈ GL2Plus F` and nonzero ideal `M`, some `GammaPrincipal P M' c₀` conjugates under
`g` into `GammaPrincipal P M c₀`. -/
lemma exists_gammaPrincipal_conj_le (P : PolarizationData F) (c₀ : NarrowClassGroup F)
    {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F) (M : (Ideal (𝓞 F))⁰) :
    ∃ M' : (Ideal (𝓞 F))⁰, ∀ δ ∈ GammaPrincipal P M' c₀,
      g * δ * g⁻¹ ∈ GammaPrincipal P M c₀ := by
  have hM0 : M.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero M.2
  let h := (componentRep P c₀)⁻¹ * diagEmb g * componentRep P c₀
  obtain ⟨M', hM'0, hle⟩ := exists_map_conj_principalLevel_le F h⁻¹ hM0
  refine ⟨⟨M', mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hM'0)⟩,
    fun δ ⟨hδ_pos, w, hw, hw_eq⟩ ↦ ?_⟩
  refine ⟨mul_mem (mul_mem hg hδ_pos) (Subgroup.inv_mem _ hg), h * w * h⁻¹,
    hle ⟨w, hw, by simp [MulAut.conj_apply]⟩, ?_⟩
  have hw' : componentRep P c₀ * w * (componentRep P c₀)⁻¹ = diagEmb δ := hw_eq
  change componentRep P c₀ * (h * w * h⁻¹) * (componentRep P c₀)⁻¹ = diagEmb (g * δ * g⁻¹)
  rw [map_mul, map_mul, map_inv, ← hw']
  dsimp only [h]; group

omit [NumberField.IsTotallyReal F] in
/-- Three-step congruence sandwich around `g_q⁻¹ · GammaPrincipal P M_norm c₀ · g_q`. -/
lemma exists_gammaPrincipal_sandwich (P : PolarizationData F) (c₀ : NarrowClassGroup F)
    {g_q : GL (Fin 2) F} (hg_pos : g_q ∈ GL2Plus F) (M_core : (Ideal (𝓞 F))⁰) :
    ∃ M_norm M_sub : (Ideal (𝓞 F))⁰,
      GammaPrincipal P M_sub c₀ ≤
        (GammaPrincipal P M_norm c₀).comap (MulAut.conj g_q).toMonoidHom ∧
      (GammaPrincipal P M_norm c₀).comap (MulAut.conj g_q).toMonoidHom ≤
        GammaPrincipal P M_core c₀ := by
  obtain ⟨M_norm, hnorm⟩ := exists_gammaPrincipal_conj_le P c₀ (Subgroup.inv_mem _ hg_pos) M_core
  obtain ⟨M_sub, hsub⟩ := exists_gammaPrincipal_conj_le P c₀ hg_pos M_norm
  refine ⟨M_norm, M_sub, fun δ hδ ↦ hsub δ hδ, fun δ hδ ↦ ?_⟩
  have h1 := hnorm (g_q * δ * g_q⁻¹) hδ
  have heq : g_q⁻¹ * (g_q * δ * g_q⁻¹) * (g_q⁻¹)⁻¹ = δ := by group
  rwa [heq] at h1

private lemma finiteIndex_comap_conj {G : Type*} [Group G] (g : G) {H K : Subgroup G}
    [(H.subgroupOf K).FiniteIndex] :
    ((H.comap (MulAut.conj g).toMonoidHom).subgroupOf
      (K.comap (MulAut.conj g).toMonoidHom)).FiniteIndex := by
  let H' := H.comap (MulAut.conj g).toMonoidHom
  let K' := K.comap (MulAut.conj g).toMonoidHom
  have _ : Finite (K ⧸ H.subgroupOf K) := Subgroup.finite_quotient_of_finiteIndex
  let φ : K' →* K :=
    { toFun := fun x ↦ ⟨g * x.1 * g⁻¹, x.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by
        change g * (x.1 * y.1) * g⁻¹ = (g * x.1 * g⁻¹) * (g * y.1 * g⁻¹); group) }
  have hrel (a b : K') : a⁻¹ * b ∈ H'.subgroupOf K' ↔ (φ a)⁻¹ * φ b ∈ H.subgroupOf K := by
    change g * (a.1⁻¹ * b.1) * g⁻¹ ∈ H ↔ (g * a.1 * g⁻¹)⁻¹ * (g * b.1 * g⁻¹) ∈ H
    have : (g * a.1 * g⁻¹)⁻¹ * (g * b.1 * g⁻¹) = g * (a.1⁻¹ * b.1) * g⁻¹ := by group
    rw [this]
  let f : K' ⧸ H'.subgroupOf K' → K ⧸ H.subgroupOf K :=
    Quotient.lift (fun a ↦ QuotientGroup.mk (φ a)) fun a b hab ↦
      QuotientGroup.eq.mpr ((hrel a b).mp (QuotientGroup.leftRel_apply.mp hab))
  have hf : Function.Injective f := fun q₁ q₂ hq ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
    exact QuotientGroup.eq.mpr ((hrel a b).mpr (QuotientGroup.eq.mp hq))
  have _ : Finite (K' ⧸ H'.subgroupOf K') := Finite.of_injective f hf
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Restrict a `ClassicalModularForm` along a subgroup inclusion `Γ₁ ≤ Γ₂`. -/
lemma cmf_anti {Γ₁ Γ₂ : Subgroup (GL (Fin 2) F)} (h : Γ₁ ≤ Γ₂) {w : ℤ}
    {f : HilbertHalfSpace F → ℂ} (hf : ClassicalModularForm Γ₂ w f) :
    ClassicalModularForm Γ₁ w f :=
  ⟨hf.1, fun γ hγ ↦ hf.2.1 γ (h hγ), hf.2.2⟩

/-- Restrict `ThetaRatioBData` along `GammaPrincipal P M_sub c₀ ≤ GammaPrincipal P M_core c₀`. -/
def thetaRatioBData_of_le {P : PolarizationData F} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {M_sub M_core : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F}
    {B_ℂ : Type} [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ]
    {qExpB : B_ℂ →+* FormalQSeries F M ℂ}
    (tb : ThetaRatioBData P M M_core c₀ B_ℂ qExpB)
    (hle : GammaPrincipal P M_sub c₀ ≤ GammaPrincipal P M_core c₀) :
    ThetaRatioBData P M M_sub c₀ B_ℂ qExpB where
  N_gen := tb.N_gen
  x_gen := tb.x_gen
  hx_adjoin := tb.hx_adjoin
  hx_surj := tb.hx_surj
  w₁ := tb.w₁
  hw₁ := tb.hw₁
  Δ₀_S := tb.Δ₀_S
  Δ₀_Fn := tb.Δ₀_Fn
  N'_S := tb.N'_S
  N'_Fn := tb.N'_Fn
  hΔ₀_Sne := tb.hΔ₀_Sne
  hΔ₀_ne := tb.hΔ₀_ne
  hΔ₀_conv := tb.hΔ₀_conv
  hN'_conv := tb.hN'_conv
  hΔ₀_mod := cmf_anti hle tb.hΔ₀_mod
  hN'_mod k := cmf_anti hle (tb.hN'_mod k)
  hqExp_gen := tb.hqExp_gen
  η₀ := tb.η₀
  hη₀_gen := tb.hη₀_gen
  hη₀_poly := tb.hη₀_poly
  hqExp_cleared := tb.hqExp_cleared

/-- Restrict `NoetherBData` along `GammaPrincipal P M_sub c₀ ≤ GammaPrincipal P M_core c₀`. -/
def noetherBData_of_le {P : PolarizationData F} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {M_sub M_core : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F}
    {B_ℂ : Type} [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ]
    {qExpB : B_ℂ →+* FormalQSeries F M ℂ}
    (tb : ThetaRatioBData P M M_core c₀ B_ℂ qExpB) (nb : NoetherBData P B_ℂ qExpB tb)
    (hle : GammaPrincipal P M_sub c₀ ≤ GammaPrincipal P M_core c₀) :
    NoetherBData P B_ℂ qExpB (thetaRatioBData_of_le tb hle) where
  ι_poly := nb.ι_poly
  hι_inj := nb.hι_inj
  hfin_poly := nb.hfin_poly
  N₀_S := nb.N₀_S
  N₀_Fn := nb.N₀_Fn
  hN₀_conv := nb.hN₀_conv
  hN₀_mod i := cmf_anti hle (nb.hN₀_mod i)
  hqExp_noeth := nb.hqExp_noeth
  hη₀_coord := nb.hη₀_coord
  Q_bden := nb.Q_bden
  hQ_bden_ne := nb.hQ_bden_ne
  hfib_N₀ := nb.hfib_N₀

/-- General-`g_q` construction of `SiegelChartComplexData Γ_stab B_ℂ` with `Γ_stab` equal to the
exact `ratioStabilizer` of `(tb.N'_Fn, tb.Δ₀_Fn)` inside
`G₁ := (GammaPrincipal P 1 c₀).comap (MulAut.conj g_q).toMonoidHom`. -/
theorem exists_siegelChartComplexData_conj (hF : 2 ≤ Module.finrank ℚ F)
    {P : PolarizationData F} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {M_core M_norm M_sub : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F}
    {g_q : GL (Fin 2) F} (hg_pos : g_q ∈ GL2Plus F)
    (hsub_norm : GammaPrincipal P M_sub c₀ ≤
      (GammaPrincipal P M_norm c₀).comap (MulAut.conj g_q).toMonoidHom)
    (hnorm_core : (GammaPrincipal P M_norm c₀).comap (MulAut.conj g_q).toMonoidHom ≤
      GammaPrincipal P M_core c₀)
    (abc : AugBaseCoords P c₀ M_sub)
    {B_ℂ : Type} [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ]
    {qExpB : B_ℂ →+* FormalQSeries F M ℂ} (hqExpB_inj : Function.Injective qExpB)
    (hqExpB_alg : ∀ c : ℂ, qExpB (algebraMap ℂ B_ℂ c) = FormalQSeries.constHom c)
    (tb : ThetaRatioBData P M M_core c₀ B_ℂ qExpB)
    (nb : NoetherBData P B_ℂ qExpB tb)
    {ι_b : Type} [Fintype ι_b] (b_den : ι_b → B_ℂ) (hb_den_ne : ∀ fg, b_den fg ≠ 0)
    (hsep_G1 : ∀ τ₁ τ₂ (hτ₁ : tb.Δ₀_Fn τ₁ ≠ 0) (hτ₂ : tb.Δ₀_Fn τ₂ ≠ 0),
      (∀ fg, tb.η₀ τ₁ hτ₁ (b_den fg) ≠ 0) → tb.η₀ τ₁ hτ₁ = tb.η₀ τ₂ hτ₂ →
      ∃ γ ∈ (GammaPrincipal P 1 c₀).comap (MulAut.conj g_q).toMonoidHom, γ • τ₁ = τ₂) :
    let G₁ := (GammaPrincipal P 1 c₀).comap (MulAut.conj g_q).toMonoidHom
    ∃ (Γ_stab : Subgroup (GL (Fin 2) F)) (S : SiegelChartComplexData (F := F) Γ_stab B_ℂ),
      GammaPrincipal P M_sub c₀ ≤ Γ_stab ∧
      Γ_stab ≤ G₁ ∧
      (∀ γ : GL (Fin 2) F, γ ∈ Γ_stab ↔ γ ∈ G₁ ∧
        ∀ (k : Fin tb.N_gen) (τ : HilbertHalfSpace F),
          tb.N'_Fn k (γ • τ) * tb.Δ₀_Fn τ = tb.N'_Fn k τ * tb.Δ₀_Fn (γ • τ)) ∧
      (∀ b : B_ℂ, ∃ (N_b D_b : FormalQSeries F M ℂ) (fN_b fD_b : HilbertHalfSpace F → ℂ),
        D_b ≠ 0 ∧ IsConvergentQSeries N_b fN_b ∧ IsConvergentQSeries D_b fD_b ∧
        D_b * qExpB b = N_b ∧ ∀ z, S.Δ z ≠ 0 → fN_b z = fD_b z * S.η z b) ∧
      (∀ z, S.Δ z ≠ 0 → ∃ h : tb.Δ₀_Fn z ≠ 0, S.η z = tb.η₀ z h) ∧
      (∀ γ ∈ Γ_stab, ∀ z, S.Δ z ≠ 0 → S.Δ (γ • z) ≠ 0 ∧ S.η (γ • z) = S.η z) := by
  classical
  let g := Fintype.card (InfinitePlace F)
  let e_g : Fin g ≃ Fin (Module.finrank ℚ F) := finCongr card_infinitePlace_eq_finrank_q
  let G₁ := (GammaPrincipal P 1 c₀).comap (MulAut.conj g_q).toMonoidHom
  let Γ_norm := (GammaPrincipal P M_norm c₀).comap (MulAut.conj g_q).toMonoidHom
  have hG₁_pos : G₁ ≤ GL2Plus F := fun γ hγ ↦ by
    have h1 := mul_mem (mul_mem (inv_mem hg_pos) hγ.1) hg_pos
    change g_q⁻¹ * (g_q * γ * g_q⁻¹) * g_q ∈ GL2Plus F at h1
    rwa [show g_q⁻¹ * (g_q * γ * g_q⁻¹) * g_q = γ by group] at h1
  have hnorm_G₁ : Γ_norm ≤ G₁ := fun γ hγ ↦ gammaPrincipal_le_one P M_norm c₀ hγ
  have hnorm_conj : ∀ a ∈ G₁, ∀ γ ∈ Γ_norm, a * γ * a⁻¹ ∈ Γ_norm := fun a ha γ hγ ↦ by
    change g_q * (a * γ * a⁻¹) * g_q⁻¹ ∈ GammaPrincipal P M_norm c₀
    have heq : g_q * (a * γ * a⁻¹) * g_q⁻¹ =
        (g_q * a * g_q⁻¹) * (g_q * γ * g_q⁻¹) * (g_q * a * g_q⁻¹)⁻¹ := by group
    rw [heq]; exact conj_mem_gammaPrincipal P M_norm c₀ ha hγ
  have _ : ((GammaPrincipal P M_norm c₀).subgroupOf (GammaPrincipal P 1 c₀)).FiniteIndex :=
    finiteIndex_gammaPrincipal_in_one P M_norm c₀
  have _ : (Γ_norm.subgroupOf G₁).FiniteIndex := finiteIndex_comap_conj g_q
  let w_tb : ℕ := 4 * tb.w₁
  have hw_tb : 0 < w_tb := Nat.mul_pos (by decide) tb.hw₁
  let Δ₀_f : HolomorphicHalfSpaceRing F := ⟨tb.Δ₀_Fn, tb.hΔ₀_mod.1⟩
  have hΔ₀_f_ne : Δ₀_f ≠ 0 := fun h0 ↦ tb.hΔ₀_ne (congrArg Subtype.val h0)
  let N'_f (k : Fin tb.N_gen) : HolomorphicHalfSpaceRing F := ⟨tb.N'_Fn k, (tb.hN'_mod k).1⟩
  let N₀_f (k : Fin g) : HolomorphicHalfSpaceRing F := ⟨nb.N₀_Fn (e_g k), (nb.hN₀_mod (e_g k)).1⟩
  have hΔ₀_norm := cmf_anti hnorm_core tb.hΔ₀_mod
  have hN'_norm (k) := cmf_anti hnorm_core (tb.hN'_mod k)
  have hN₀_norm (i) := cmf_anti hnorm_core (nb.hN₀_mod i)
  let Γ_stab := ratioStabilizer G₁ hG₁_pos (w_tb : ℤ) N'_f Δ₀_f hΔ₀_f_ne
  have hnorm_stab : Γ_norm ≤ Γ_stab :=
    le_ratioStabilizer hnorm_G₁ (fun k ↦ cmf_to_submod (hN'_norm k)) (cmf_to_submod hΔ₀_norm)
  have hsub_stab : GammaPrincipal P M_sub c₀ ≤ Γ_stab := hsub_norm.trans hnorm_stab
  have hstab_G₁ : Γ_stab ≤ G₁ := ratioStabilizer_le
  have hstab_pos : Γ_stab ≤ GL2Plus F := hstab_G₁.trans hG₁_pos
  have hnorm_stab_conj : ∀ a ∈ Γ_stab, ∀ γ ∈ Γ_norm, a * γ * a⁻¹ ∈ Γ_norm :=
    fun a ha γ hγ ↦ hnorm_conj a (hstab_G₁ ha) γ hγ
  have _ : (Γ_norm.subgroupOf Γ_stab).Normal := subgroupOf_normal_of_conj hnorm_stab_conj
  have _ : Finite (Γ_stab ⧸ Γ_norm.subgroupOf Γ_stab) := finite_quotient_of_le_finiteIndex hstab_G₁
  let w₀ : ℕ := normalCoreNormWeight Γ_stab Γ_norm w_tb
  have hw₀ : 0 < w₀ := normalCoreNormWeight_pos hw_tb
  let Δ := normalCoreNormDelta Γ_stab Γ_norm w_tb tb.Δ₀_Fn
  have hΔ_mod : ClassicalModularForm Γ_stab (w₀ : ℤ) Δ :=
    classicalModularForm_normalCoreNormDelta hstab_pos hnorm_stab_conj hΔ₀_norm
  have hΔ_imp {z} (hz : Δ z ≠ 0) : tb.Δ₀_Fn z ≠ 0 :=
    normalCoreNormDelta_ne_zero_imp Γ_stab Γ_norm hz
  have hΔ_ne : Δ ≠ 0 := by
    let _ : Fintype (Γ_stab ⧸ Γ_norm.subgroupOf Γ_stab) := Fintype.ofFinite _
    exact (isHolomorphic_prod_ne_zero Finset.univ
      (fun q ↦ slash (w_tb : ℤ) (normCosetRep q) tb.Δ₀_Fn)
      (fun q _ ↦ tb.hΔ₀_mod.1.slash (w_tb : ℤ) (hstab_pos (normCosetRep_mem q)))
      (fun q _ ↦ slash_ne_zero (w_tb : ℤ) (hstab_pos (normCosetRep_mem q)) tb.hΔ₀_ne)).2
  let N (i : Fin (Module.finrank ℚ F)) := normalCoreNormNum Γ_stab Γ_norm w_tb tb.Δ₀_Fn (nb.N₀_Fn i)
  have hN_mod (i) : ClassicalModularForm Γ_stab (w₀ : ℤ) (N i) :=
    classicalModularForm_normalCoreNormNum hstab_pos hnorm_stab_conj hΔ₀_norm tb.hΔ₀_ne
      (hN₀_norm i) (fun γ hγ τ ↦ ratio_inv_of_noether_coord tb nb (hstab_pos hγ) hγ.2 i τ)
  have hN_div {z} (hz : Δ z ≠ 0) (i) : N i z / Δ z = nb.N₀_Fn i z / tb.Δ₀_Fn z :=
    normalCoreNormNum_div_delta Γ_stab Γ_norm w_tb tb.Δ₀_Fn (nb.N₀_Fn i) hz
  obtain ⟨M_cong, hM_cong⟩ := exists_principalLevel_le_gammaPrincipal P M_sub c₀
  have hgrowth_norm : HasSubpolyGrowth Γ_norm :=
    hasSubpolyGrowth_of_principalLevel P (hnorm_G₁.trans hG₁_pos) M_cong
      (fun γ hpos hlev ↦ hsub_norm (hM_cong γ hpos hlev))
  obtain ⟨τ_base, hτ_base⟩ : ∃ τ, tb.Δ₀_Fn τ ≠ 0 := by by_contra! h; exact tb.hΔ₀_ne (funext h)
  let η (z : HilbertHalfSpace F) : B_ℂ →ₐ[ℂ] ℂ :=
    if hz : tb.Δ₀_Fn z ≠ 0 then tb.η₀ z hz else tb.η₀ τ_base hτ_base
  have hη_of_Δ {z} (hz : Δ z ≠ 0) : η z = tb.η₀ z (hΔ_imp hz) := dite_eq_left (hΔ_imp hz)
  have hη_hol (b : B_ℂ) : DifferentiableOn ℂ
      (fun x : InfinitePlace F → ℂ ↦ η (fun v ↦ UpperHalfPlane.ofComplex (x v)) b)
      {x ∈ halfSpaceSet F | Δ (fun v ↦ UpperHalfPlane.ofComplex (x v)) ≠ 0} := by
    obtain ⟨Q, -, hQev⟩ := tb.hη₀_poly b
    let U_Δ := {x ∈ halfSpaceSet F | Δ (fun v ↦ UpperHalfPlane.ofComplex (x v)) ≠ 0}
    let rat : (InfinitePlace F → ℂ) → (Fin tb.N_gen → ℂ) := fun x k ↦
      tb.N'_Fn k (fun v ↦ UpperHalfPlane.ofComplex (x v)) /
        tb.Δ₀_Fn (fun v ↦ UpperHalfPlane.ofComplex (x v))
    have hrat_diff : DifferentiableOn ℂ rat U_Δ := fun x hx ↦
      DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun k ↦
        (((tb.hN'_mod k).1.analyticAt_of_finiteDimensional (isOpen_halfSpaceSet.mem_nhds hx.1)).div
          (tb.hΔ₀_mod.1.analyticAt_of_finiteDimensional (isOpen_halfSpaceSet.mem_nhds hx.1))
          (hΔ_imp hx.2)).differentiableAt)
    refine (((mvPoly_eval_contDiff Q).differentiable (by decide)).differentiableOn.comp
      hrat_diff (fun _ _ ↦ Set.mem_univ _)).congr fun x hx ↦ ?_
    rw [hη_of_Δ hx.2, hQev _ (hΔ_imp hx.2)]; rfl
  let tb_sub := thetaRatioBData_of_le tb (hsub_norm.trans hnorm_core)
  let nb_sub := noetherBData_of_le tb nb (hsub_norm.trans hnorm_core)
  have hΔ_sub : (⟨Δ, hΔ_mod.1⟩ : HolomorphicHalfSpaceRing F) ∈
      classicalSubgroupSubmodule (GammaPrincipal P M_sub c₀) (w₀ : ℤ) :=
    cmf_to_submod (cmf_anti hsub_stab hΔ_mod)
  obtain ⟨G_sec, hG_sec, hsec_pt⟩ := exists_point_surj_poly abc hqExpB_inj hqExpB_alg tb_sub nb_sub
    hw₀ ⟨Δ, hΔ_mod.1⟩ hΔ_sub (fun h0 ↦ hΔ_ne (congrArg Subtype.val h0)) (fun _ hz ↦ hΔ_imp hz)
  obtain ⟨G_imm, hG_imm, himm⟩ := exists_noetherB_immersion_poly hF hqExpB_inj hqExpB_alg tb nb
  let _ : Algebra (MvPolynomial (Fin (Module.finrank ℚ F)) ℂ) B_ℂ := nb.ι_poly.toRingHom.toAlgebra
  have _ : Module.Finite (MvPolynomial (Fin (Module.finrank ℚ F)) ℂ) B_ℂ := nb.hfin_poly
  obtain ⟨c_bden, G_bden, hG_bden, hb_den_mul⟩ :=
    exists_mul_eq_algMap_of_isIntegral
      (Algebra.IsIntegral.of_finite (MvPolynomial (Fin (Module.finrank ℚ F)) ℂ) B_ℂ)
      (Finset.prod_ne_zero_iff.mpr fun fg _ ↦ hb_den_ne fg)
  obtain ⟨B_orb, hB_orb, horb⟩ := exists_orbit_refinement_poly
    hgrowth_norm hG₁_pos hnorm_G₁ hnorm_conj hw_tb
    N'_f (fun k ↦ cmf_to_submod (hN'_norm k)) (cmf_to_submod hΔ₀_norm) hΔ₀_f_ne
    N₀_f (fun k ↦ cmf_to_submod (hN₀_norm (e_g k)))
  let G_orb := MvPolynomial.rename e_g B_orb
  have hG_orb : G_orb ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.rename_injective e_g e_g.injective)).mpr hB_orb
  let G₀ := G_sec * G_imm * G_bden * G_orb
  have hG₀_ne : G₀ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hG_sec hG_imm) hG_bden) hG_orb
  have hsplit_G₀ {t} (ht : MvPolynomial.eval t G₀ ≠ 0) :
      MvPolynomial.eval t G_sec ≠ 0 ∧ MvPolynomial.eval t G_imm ≠ 0 ∧
      MvPolynomial.eval t G_bden ≠ 0 ∧ MvPolynomial.eval t G_orb ≠ 0 := by
    dsimp only [G₀] at ht; simp only [map_mul, mul_ne_zero_iff] at ht
    exact ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩
  let S : SiegelChartComplexData (F := F) Γ_stab B_ℂ :=
    { hΓ_pos := hstab_pos
      M_cong := M_cong
      hcong_le := fun γ hpos hlev ↦ hsub_stab (hM_cong γ hpos hlev)
      w₀ := w₀, hw₀ := hw₀, Δ := Δ, hΔ := hΔ_mod, N := N, hN := hN_mod
      ι_poly := nb.ι_poly, hι_inj := nb.hι_inj, hfin_poly := nb.hfin_poly
      η := η, hη_hol := hη_hol
      hη_coord := fun z hz i ↦ by rw [hη_of_Δ hz, nb.hη₀_coord z (hΔ_imp hz) i, hN_div hz i]
      G₀ := G₀, hG₀_ne := hG₀_ne
      hsection := fun t ht p hp ↦ by
        obtain ⟨ht_sec, ht_imm, -, -⟩ := hsplit_G₀ ht
        obtain ⟨τ₀, hΔτ₀, hητ₀⟩ := hsec_pt t ht_sec p hp
        have hΔ₀τ₀ : tb.Δ₀_Fn τ₀ ≠ 0 := hΔ_imp hΔτ₀
        have ht₀_eq : (fun i ↦ nb.N₀_Fn i τ₀ / tb.Δ₀_Fn τ₀) = t := funext fun i ↦ by
          rw [← nb.hη₀_coord τ₀ hΔ₀τ₀ i, show tb.η₀ τ₀ hΔ₀τ₀ = p from hητ₀,
            hp (MvPolynomial.X i), MvPolynomial.eval_X]
        have himm₀ := himm τ₀ hΔ₀τ₀ (by rwa [ht₀_eq])
        let U_Δf : Set (Fin g → ℂ) := halfSpaceFinSet F ∩ {z | Δ (halfSpaceOfFin z) ≠ 0}
        have hU_Δf : IsOpen U_Δf :=
          ((continuous_of_holomorphicHalfSpaceRing ⟨Δ, hΔ_mod.1⟩).comp_continuousOn
            continuousOn_halfSpaceOfFin).isOpen_inter_preimage isOpen_halfSpaceFinSet isOpen_ne
        let tFin (z : Fin g → ℂ) (k : Fin g) : ℂ :=
          nb.N₀_Fn (e_g k) (halfSpaceOfFin z) / tb.Δ₀_Fn (halfSpaceOfFin z)
        obtain ⟨W, hW_nhds, τ', hτ'_0, hτ'_diff, hτ'_prop⟩ :=
          exists_local_holomorphic_inverse_sheets (e := 1) hU_Δf tFin (fun k ↦ t (e_g k))
            (fun _ ↦ finOfHalfSpace τ₀)
            (fun _ ↦ ⟨finOfHalfSpace_mem τ₀, by simpa [halfSpaceOfFin_finOfHalfSpace] using hΔτ₀⟩)
            (fun _ ↦ funext fun k ↦ by
              simp only [tFin, halfSpaceOfFin_finOfHalfSpace]; exact congrFun ht₀_eq (e_g k))
            (fun _ ↦ himm₀.1) (fun _ ↦ himm₀.2)
        let L_in : (Fin (Module.finrank ℚ F) → ℂ) →L[ℂ] (Fin g → ℂ) :=
          ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj (R := ℂ) (e_g k)
        let L_out : (Fin g → ℂ) →L[ℂ] (InfinitePlace F → ℂ) :=
          ContinuousLinearMap.pi fun v ↦
            ContinuousLinearMap.proj (R := ℂ) (Fintype.equivFin (InfinitePlace F) v)
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
          (L_in.continuous.continuousAt.preimage_mem_nhds hW_nhds)
        let s : (Fin (Module.finrank ℚ F) → ℂ) → (InfinitePlace F → ℂ) :=
          fun w ↦ L_out (τ' (L_in w) 0)
        refine ⟨ε, s, hε,
          L_out.differentiable.differentiableOn.comp
            ((hτ'_diff 0).comp L_in.differentiable.differentiableOn fun w hw ↦ hball hw)
            (fun _ _ ↦ Set.mem_univ _),
          fun w hw v ↦ (hτ'_prop 0 (L_in w) (hball hw)).1.1 (Fintype.equivFin (InfinitePlace F) v),
          fun w hw ↦ (hτ'_prop 0 (L_in w) (hball hw)).1.2,
          fun w hw i ↦ by
            change N i (halfSpaceOfFin (τ' (L_in w) 0)) / Δ (halfSpaceOfFin (τ' (L_in w) 0)) = w i
            rw [hN_div (hτ'_prop 0 (L_in w) (hball hw)).1.2 i]
            simpa [tFin, L_in] using congrFun (hτ'_prop 0 (L_in w) (hball hw)).2 (e_g.symm i),
          by change η (halfSpaceOfFin (τ' (L_in t) 0)) = p
             rw [show L_in t = fun k ↦ t (e_g k) from rfl, hτ'_0 0, halfSpaceOfFin_finOfHalfSpace,
               hη_of_Δ hΔτ₀]; exact hητ₀⟩
      hsep := fun z₁ z₂ hΔ₁ hΔ₂ hG₁ hη_eq ↦ by
        have h₁ := hΔ_imp hΔ₁; have h₂ := hΔ_imp hΔ₂
        rw [show (fun i ↦ N i z₁ / Δ z₁) = fun i ↦ nb.N₀_Fn i z₁ / tb.Δ₀_Fn z₁ from
          funext (hN_div hΔ₁)] at hG₁
        obtain ⟨-, -, hGb, hGo⟩ := hsplit_G₀ hG₁
        have hη₀_eq : tb.η₀ z₁ h₁ = tb.η₀ z₂ h₂ := by rwa [← hη_of_Δ hΔ₁, ← hη_of_Δ hΔ₂]
        have hb₁ (fg : ι_b) : tb.η₀ z₁ h₁ (b_den fg) ≠ 0 := fun h0 ↦ hGb <| by
          have hm : tb.η₀ z₁ h₁ ((∏ fg, b_den fg) * c_bden) = 0 := by
            rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ fg) h0, zero_mul]
          rw [hb_den_mul] at hm
          have hc : (tb.η₀ z₁ h₁).comp nb.ι_poly =
              MvPolynomial.aeval (fun i ↦ nb.N₀_Fn i z₁ / tb.Δ₀_Fn z₁) :=
            MvPolynomial.algHom_ext fun i ↦ by simpa [MvPolynomial.aeval_X] using nb.hη₀_coord z₁ h₁ i
          exact (AlgHom.congr_fun hc G_bden).symm.trans hm
        have hGo' : MvPolynomial.eval (fun k ↦ (N₀_f k).1 z₁ / Δ₀_f.1 z₁) B_orb ≠ 0 := by
          dsimp only [G_orb] at hGo; rw [MvPolynomial.eval_rename] at hGo; exact hGo
        exact horb z₁ z₂ h₁ h₂ hGo'
          (fun k ↦ by
            have hk := AlgHom.congr_fun hη₀_eq (tb.x_gen k)
            rwa [tb.hη₀_gen z₁ h₁ k, tb.hη₀_gen z₂ h₂ k] at hk)
          (hsep_G1 z₁ z₂ h₁ h₂ hb₁ hη₀_eq) }
  refine ⟨Γ_stab, S, hsub_stab, hstab_G₁, fun γ ↦ ?_, fun b ↦ ?_,
    fun z hz ↦ ⟨hΔ_imp hz, hη_of_Δ hz⟩, fun γ hγ z hz ↦ ?_⟩
  · constructor
    · rintro ⟨hγ1, hinv⟩
      exact ⟨hγ1, fun k τ ↦ hinv.apply_smul k τ⟩
    · rintro ⟨hγ1, hinv⟩
      refine ⟨hγ1, fun k τ ↦ ?_⟩
      change automorphyFactor (w_tb : ℤ) γ τ * tb.N'_Fn k (γ • τ) * tb.Δ₀_Fn τ =
        tb.N'_Fn k τ * (automorphyFactor (w_tb : ℤ) γ τ * tb.Δ₀_Fn (γ • τ))
      linear_combination automorphyFactor (w_tb : ℤ) γ τ * hinv k τ
  · obtain ⟨Nb, Db, fNb, fDb, hDb, hcN, hcD, hq, hfn⟩ := tb.hqExp_cleared b
    exact ⟨Nb, Db, fNb, fDb, hDb, hcN, hcD, hq, fun z hz ↦ by
      change fNb z = fDb z * η z b; rw [hη_of_Δ hz]; exact hfn z (hΔ_imp hz)⟩
  · change Δ z ≠ 0 at hz
    have hsl : automorphyFactor (w₀ : ℤ) γ z * Δ (γ • z) = Δ z := congrFun (hΔ_mod.2.1 γ hγ) z
    have hγz : Δ (γ • z) ≠ 0 := fun h0 ↦ hz (by rw [← hsl, h0, mul_zero])
    refine ⟨hγz, ?_⟩
    change η (γ • z) = η z
    rw [hη_of_Δ hγz, hη_of_Δ hz]
    exact eta0_eq_of_gen_eq tb (hΔ_imp hγz) (hΔ_imp hz) fun k ↦
      (div_eq_div_iff (hΔ_imp hγz) (hΔ_imp hz)).mpr (hγ.2.apply_smul k z)

end ConjBuild

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
