module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.SiegelChartComplex
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexChartNoether
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.NormProductForms
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.SiegelChartSurj
public import Lib.HilbertModularForms.Silliman.Rationality.RatioStabilizer
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1FiberInv
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.SiegelChartSurjAlg
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioGenAux
import Lib.HilbertModularForms.Silliman.Rationality.AugComplexModel
import Lib.HilbertModularForms.Silliman.Rationality.HolomorphicRootBranches
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.DimensionEq
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.HolomorphicRank
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.WronskianImmersion
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.WronskianSlash
import Mathlib.Tactic.Ext
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Helpers for `SiegelChartComplexData` Assembly (`SiegelChartBuildAux`)

1. `ThetaRatioBData.mulDen`: scales `(Δ₀, N')` by a nonzero convergent weight-`4 * w_e`
   `Γ_core`-modular form `(E_S, E_Fn)` so that `Δ₀_Fn τ = E_Fn τ * tb.Δ₀_Fn τ`.
2. `finite_quotient_of_le_finiteIndex`, `cmf_to_submod`, `eta0_eq_of_gen_eq`,
   `ratio_inv_of_noether_coord`, `exists_noetherB_immersion_poly`.
3. `exists_pos_weight_theta_form`: nonzero convergent weight-`4` `Γ_core`-modular form on `cp.M_big`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain MvPolynomial NumberField
  NumberField.InfinitePlace Topology TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  New New.PointFn
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section Helpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Scales a `ThetaRatioBData` by a nonzero convergent weight-`4 * w_e` modular form `(E_S, E_Fn)`
so that `Δ₀_Fn τ = E_Fn τ * tb.Δ₀_Fn τ` definitionally. -/
def ThetaRatioBData.mulDen {P : PolarizationData F} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    {B_ℂ : Type} [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ]
    {qExpB : B_ℂ →+* FormalQSeries F M ℂ}
    (tb : ThetaRatioBData P M M_core c_star B_ℂ qExpB)
    {w_e : ℕ} {E_S : FormalQSeries F M ℂ} {E_Fn : HilbertHalfSpace F → ℂ}
    (hES_ne : E_S ≠ 0) (hEFn_ne : E_Fn ≠ 0) (hE_conv : IsConvergentQSeries E_S E_Fn)
    (hE_mod : ClassicalModularForm (GammaPrincipal P M_core c_star) ((4 * w_e : ℕ) : ℤ) E_Fn) :
    ThetaRatioBData P M M_core c_star B_ℂ qExpB where
  N_gen := tb.N_gen
  x_gen := tb.x_gen
  hx_adjoin := tb.hx_adjoin
  hx_surj := tb.hx_surj
  w₁ := w_e + tb.w₁
  hw₁ := Nat.add_pos_right w_e tb.hw₁
  Δ₀_S := E_S * tb.Δ₀_S
  Δ₀_Fn := fun τ ↦ E_Fn τ * tb.Δ₀_Fn τ
  N'_S := fun k ↦ E_S * tb.N'_S k
  N'_Fn := fun k τ ↦ E_Fn τ * tb.N'_Fn k τ
  hΔ₀_Sne := let _ : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries; mul_ne_zero hES_ne tb.hΔ₀_Sne
  hΔ₀_ne := fun h0 ↦
    (mul_eq_zero_of_isHolomorphic hE_mod.1 tb.hΔ₀_mod.1 (congrFun h0)).elim hEFn_ne tb.hΔ₀_ne
  hΔ₀_conv := hasSum_formalQSeries_mul hE_conv tb.hΔ₀_conv
  hN'_conv := fun k ↦ hasSum_formalQSeries_mul hE_conv (tb.hN'_conv k)
  hΔ₀_mod := cmf_mul hE_mod tb.hΔ₀_mod
  hN'_mod := fun k ↦ cmf_mul hE_mod (tb.hN'_mod k)
  hqExp_gen := fun k ↦ by rw [← mul_assoc, mul_comm (qExpB _) E_S, mul_assoc, tb.hqExp_gen k]
  η₀ := fun τ hτ ↦ tb.η₀ τ (right_ne_zero_of_mul hτ)
  hη₀_gen := fun τ hτ k ↦
    (tb.hη₀_gen τ (right_ne_zero_of_mul hτ) k).trans
      (mul_div_mul_left _ _ (left_ne_zero_of_mul hτ)).symm
  hη₀_poly := fun b ↦ by
    obtain ⟨Q, hQ, hQev⟩ := tb.hη₀_poly b
    refine ⟨Q, hQ, fun τ hτ ↦ ?_⟩
    have hr : (fun k ↦ (E_Fn τ * tb.N'_Fn k τ) / (E_Fn τ * tb.Δ₀_Fn τ)) =
        fun k ↦ tb.N'_Fn k τ / tb.Δ₀_Fn τ :=
      funext fun k ↦ mul_div_mul_left _ _ (left_ne_zero_of_mul hτ)
    rw [hr]; exact hQev τ (right_ne_zero_of_mul hτ)
  hqExp_cleared := fun b ↦ by
    obtain ⟨Nb, Db, fNb, fDb, hDb, hcN, hcD, hq, hfn⟩ := tb.hqExp_cleared b
    exact ⟨Nb, Db, fNb, fDb, hDb, hcN, hcD, hq, fun τ hτ ↦ hfn τ (right_ne_zero_of_mul hτ)⟩

omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] in
lemma finite_quotient_of_le_finiteIndex {G : Type*} [Group G] {H K G₁ : Subgroup G}
    (hKG₁ : K ≤ G₁) [(H.subgroupOf G₁).FiniteIndex] :
    Finite (K ⧸ H.subgroupOf K) := by
  let inc : K →* G₁ := Subgroup.inclusion hKG₁
  have hsub : ∀ a b : K, QuotientGroup.leftRel (H.subgroupOf K) a b ↔
      QuotientGroup.leftRel (H.subgroupOf G₁) (inc a) (inc b) := fun a b ↦ by
    simp [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf, inc]
  let f : K ⧸ H.subgroupOf K → G₁ ⧸ H.subgroupOf G₁ :=
    Quotient.lift (fun a ↦ QuotientGroup.mk (inc a)) fun a b hab ↦
      Quotient.sound ((hsub a b).mp hab)
  have hf_inj : Function.Injective f := fun q₁ q₂ hq ↦ by
    induction q₁ using Quotient.inductionOn with | h a =>
    induction q₂ using Quotient.inductionOn with | h b =>
    exact Quotient.sound ((hsub a b).mpr (Quotient.exact hq))
  exact Finite.of_injective f hf_inj

lemma cmf_to_submod {Γ : Subgroup (GL (Fin 2) F)} {w : ℤ} {f : HilbertHalfSpace F → ℂ}
    (hf : ClassicalModularForm Γ w f) :
    (⟨f, hf.1⟩ : HolomorphicHalfSpaceRing F) ∈ classicalSubgroupSubmodule Γ w :=
  mem_classicalSubgroupSubmodule_iff.mpr (mem_classicalSubgroupForms_iff.mpr ⟨hf.2.1, hf.1, hf.2.2⟩)

lemma eta0_eq_of_gen_eq {P : PolarizationData F} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    {B_ℂ : Type} [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ]
    {qExpB : B_ℂ →+* FormalQSeries F M ℂ} (tb : ThetaRatioBData P M M_core c_star B_ℂ qExpB)
    {τ₁ τ₂ : HilbertHalfSpace F} (h₁ : tb.Δ₀_Fn τ₁ ≠ 0) (h₂ : tb.Δ₀_Fn τ₂ ≠ 0)
    (hgen : ∀ k, tb.N'_Fn k τ₁ / tb.Δ₀_Fn τ₁ = tb.N'_Fn k τ₂ / tb.Δ₀_Fn τ₂) :
    tb.η₀ τ₁ h₁ = tb.η₀ τ₂ h₂ := AlgHom.ext fun b ↦ by
  have hb : b ∈ Algebra.adjoin ℂ (Set.range tb.x_gen) := tb.hx_adjoin ▸ Algebra.mem_top
  induction hb using Algebra.adjoin_induction with
  | mem _ h => rcases h with ⟨k, rfl⟩; rw [tb.hη₀_gen τ₁ h₁ k, tb.hη₀_gen τ₂ h₂ k, hgen k]
  | algebraMap c => exact (AlgHom.commutes _ c).trans (AlgHom.commutes _ c).symm
  | add _ _ _ _ ha hb => rw [map_add, map_add, ha, hb]
  | mul _ _ _ _ ha hb => rw [map_mul, map_mul, ha, hb]

lemma ratio_inv_of_noether_coord {P : PolarizationData F} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    {B_ℂ : Type} [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ]
    {qExpB : B_ℂ →+* FormalQSeries F M ℂ} (tb : ThetaRatioBData P M M_core c_star B_ℂ qExpB)
    (nb : NoetherBData P B_ℂ qExpB tb) {γ : GL (Fin 2) F} (hγ_pos : γ ∈ GL2Plus F)
    (hinv : IsRatioInvariant ((4 * tb.w₁ : ℕ) : ℤ)
      (fun k ↦ ⟨tb.N'_Fn k, (tb.hN'_mod k).1⟩) ⟨tb.Δ₀_Fn, tb.hΔ₀_mod.1⟩ γ)
    (i : Fin (Module.finrank ℚ F)) (τ : HilbertHalfSpace F) :
    nb.N₀_Fn i (γ • τ) * tb.Δ₀_Fn τ = nb.N₀_Fn i τ * tb.Δ₀_Fn (γ • τ) := by
  let w : ℤ := ((4 * tb.w₁ : ℕ) : ℤ)
  let slΔ := slash w γ tb.Δ₀_Fn; let slN := slash w γ (nb.N₀_Fn i)
  have hslΔ_hol : IsHolomorphic slΔ := tb.hΔ₀_mod.1.slash w hγ_pos
  have hslN_hol : IsHolomorphic slN := (nb.hN₀_mod i).1.slash w hγ_pos
  have hslΔ_ne : slΔ ≠ 0 := slash_ne_zero w hγ_pos tb.hΔ₀_ne
  let diff : HilbertHalfSpace F → ℂ :=
    (fun z ↦ slN z * tb.Δ₀_Fn z) + (-1 : ℂ) • fun z ↦ nb.N₀_Fn i z * slΔ z
  have hdiff_hol : IsHolomorphic diff :=
    (hslN_hol.mul tb.hΔ₀_mod.1).add (((nb.hN₀_mod i).1.mul hslΔ_hol).smul (-1))
  let prodΔ : HilbertHalfSpace F → ℂ := fun z ↦ tb.Δ₀_Fn z * slΔ z
  have hprod_hol : IsHolomorphic prodΔ := tb.hΔ₀_mod.1.mul hslΔ_hol
  have hprod_ne : prodΔ ≠ 0 := fun h0 ↦
    (mul_eq_zero_of_isHolomorphic tb.hΔ₀_mod.1 hslΔ_hol (congrFun h0)).elim tb.hΔ₀_ne hslΔ_ne
  have hzero (z : HilbertHalfSpace F) : diff z * prodΔ z = 0 := by
    by_cases hz : tb.Δ₀_Fn z = 0
    · simp [prodΔ, hz]
    · by_cases hγz : tb.Δ₀_Fn (γ • z) = 0
      · simp [prodΔ, slΔ, slash, hγz]
      · have hη := eta0_eq_of_gen_eq tb hγz hz fun k ↦
          (div_eq_div_iff hγz hz).mpr (hinv.apply_smul k z)
        have hc := AlgHom.congr_fun hη (nb.ι_poly (MvPolynomial.X i))
        rw [nb.hη₀_coord (γ • z) hγz i, nb.hη₀_coord z hz i, div_eq_div_iff hγz hz] at hc
        have hd0 : diff z = 0 := by
          simp only [diff, slN, slΔ, slash, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination automorphyFactor w γ z * hc
        rw [hd0, zero_mul]
  have hd_all : diff = 0 := (mul_eq_zero_of_isHolomorphic hdiff_hol hprod_hol hzero).resolve_right hprod_ne
  have hdτ := congrFun hd_all τ
  simp only [diff, slN, slΔ, slash, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hdτ
  exact mul_left_cancel₀ (automorphyFactor_ne_zero_of_gl w γ τ) (by linear_combination hdτ)

lemma exists_noetherB_immersion_poly (hF : 2 ≤ Module.finrank ℚ F)
    {P : PolarizationData F} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    {B_ℂ : Type} [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ]
    {qExpB : B_ℂ →+* FormalQSeries F M ℂ} (hqExpB_inj : Function.Injective qExpB)
    (hqExpB_alg : ∀ c : ℂ, qExpB (algebraMap ℂ B_ℂ c) = FormalQSeries.constHom c)
    (tb : ThetaRatioBData P M M_core c_star B_ℂ qExpB) (nb : NoetherBData P B_ℂ qExpB tb) :
    let e_g : Fin (Fintype.card (InfinitePlace F)) ≃ Fin (Module.finrank ℚ F) :=
      finCongr card_infinitePlace_eq_finrank_q
    ∃ G_imm : MvPolynomial (Fin (Module.finrank ℚ F)) ℂ, G_imm ≠ 0 ∧
      ∀ τ, tb.Δ₀_Fn τ ≠ 0 → MvPolynomial.eval (fun i ↦ nb.N₀_Fn i τ / tb.Δ₀_Fn τ) G_imm ≠ 0 →
        AnalyticAt ℂ (fun z k ↦ nb.N₀_Fn (e_g k) (halfSpaceOfFin z) / tb.Δ₀_Fn (halfSpaceOfFin z))
            (finOfHalfSpace τ) ∧
          ∃ D : (Fin (Fintype.card (InfinitePlace F)) → ℂ) ≃L[ℂ] (Fin (Fintype.card (InfinitePlace F)) → ℂ),
            HasFDerivAt (fun z k ↦ nb.N₀_Fn (e_g k) (halfSpaceOfFin z) / tb.Δ₀_Fn (halfSpaceOfFin z))
              (D : _ →L[ℂ] _) (finOfHalfSpace τ) := by
  classical
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let g := Fintype.card (InfinitePlace F)
  let e_g : Fin g ≃ Fin (Module.finrank ℚ F) := finCongr card_infinitePlace_eq_finrank_q
  let Γ_core := GammaPrincipal P M_core c_star
  let w_tb : ℕ := 4 * tb.w₁; have hw_tb : 0 < w_tb := Nat.mul_pos (by decide) tb.hw₁
  let Δ₀_f : HolomorphicHalfSpaceRing F := ⟨tb.Δ₀_Fn, tb.hΔ₀_mod.1⟩
  have hΔ₀_ne : Δ₀_f ≠ 0 := fun h0 ↦ tb.hΔ₀_ne (congrArg Subtype.val h0)
  let N₀_f (k : Fin g) : HolomorphicHalfSpaceRing F := ⟨nb.N₀_Fn (e_g k), (nb.hN₀_mod (e_g k)).1⟩
  let tFin (z : Fin g → ℂ) (k : Fin g) : ℂ := nb.N₀_Fn (e_g k) (halfSpaceOfFin z) / tb.Δ₀_Fn (halfSpaceOfFin z)
  obtain ⟨hU₀, hφ₀⟩ := isOpen_and_differentiableOn_ratio Δ₀_f N₀_f
  let Q_g : MvPolynomial (Fin g) ℂ := MvPolynomial.rename e_g.symm nb.Q_bden
  have hQ_g_ne : Q_g ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.rename_injective _ e_g.symm.injective)).mpr nb.hQ_bden_ne
  let U_open : Set (Fin g → ℂ) :=
    {z | z ∈ halfSpaceFinSet F ∧ tb.Δ₀_Fn (halfSpaceOfFin z) ≠ 0} ∩
      ((fun x ↦ MvPolynomial.eval x Q_g) ∘ tFin) ⁻¹' {y : ℂ | y ≠ 0}
  have hU_open : IsOpen U_open :=
    ((mvPoly_eval_contDiff Q_g).continuous.comp_continuousOn hφ₀.continuousOn).isOpen_inter_preimage
      hU₀ isOpen_ne
  obtain ⟨ψ, hψ_inj, _, hψ_coord⟩ := exists_thetaRatioB_toFrac hqExpB_inj hqExpB_alg tb
  have ht_indep : Function.Injective (MvPolynomial.eval₂Hom
      (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
      (fun k : Fin g ↦ algebraMap _ _ (N₀_f k) / algebraMap _ _ Δ₀_f)) := by
    have hcmp : MvPolynomial.eval₂Hom (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
          (fun k : Fin g ↦ algebraMap _ _ (N₀_f k) / algebraMap _ _ Δ₀_f) =
        ((ψ.comp nb.ι_poly).comp (MvPolynomial.rename e_g)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro k
        simp only [MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.comp_apply, MvPolynomial.rename_X]
        exact (hψ_coord _ (N₀_f k) fun τ hτ ↦ nb.hη₀_coord τ hτ (e_g k)).symm
    rw [hcmp]; exact hψ_inj.comp (nb.hι_inj.comp (MvPolynomial.rename_injective e_g e_g.injective))
  obtain ⟨τ₀, hτ₀, hQ₀⟩ := exists_eval_ne_zero_of_algIndep hΔ₀_ne ht_indep hQ_g_ne
  have hU_ne : U_open.Nonempty :=
    ⟨finOfHalfSpace τ₀, ⟨⟨finOfHalfSpace_mem τ₀, by simpa [halfSpaceOfFin_finOfHalfSpace] using hτ₀⟩,
      by simpa [tFin, N₀_f, Δ₀_f, halfSpaceOfFin_finOfHalfSpace] using hQ₀⟩⟩
  have hfib_g (c : Fin g → ℂ) : (U_open ∩ tFin ⁻¹' {c}).Countable := by
    refine (nb.hfib_N₀ (c ∘ e_g.symm)).mono fun z hz ↦ ?_
    refine ⟨hz.1.1.1, hz.1.1.2, ?_, ?_⟩
    · have h := hz.1.2
      change MvPolynomial.eval (tFin z) (MvPolynomial.rename e_g.symm nb.Q_bden) ≠ 0 at h
      rw [MvPolynomial.eval_rename] at h
      have hfn : tFin z ∘ e_g.symm = fun i ↦ nb.N₀_Fn i (halfSpaceOfFin z) / tb.Δ₀_Fn (halfSpaceOfFin z) :=
        funext fun i ↦ by simp [tFin]
      rwa [hfn] at h
    · funext i; simpa [tFin] using congrFun hz.2 (e_g.symm i)
  obtain ⟨q, hqU, D₁, hD₁⟩ :=
    exists_hasFDerivAt_equiv_of_countable_fibers hU_open hU_ne (hφ₀.mono fun _ h ↦ h.1) hfib_g
  have hJ : ∃ τ₁ : HilbertHalfSpace F, Δ₀_f.1 τ₁ ≠ 0 ∧
      ∃ D : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ),
        HasFDerivAt (fun z k ↦ (N₀_f k).1 (halfSpaceOfFin z) / Δ₀_f.1 (halfSpaceOfFin z))
          (D : _ →L[ℂ] _) (finOfHalfSpace τ₁) :=
    ⟨halfSpaceOfFin q, hqU.1.2, D₁, by rwa [finOfHalfSpace_halfSpaceOfFin hqU.1.1]⟩
  have hW_mem : ratioWronskian Δ₀_f N₀_f ∈
      classicalSubgroupSubmodule Γ_core ((2 * g * w_tb + 2 : ℕ) : ℤ) := by
    have hW_cmf := classicalModularForm_of_gammaPrincipal_hol hF P ((2 * g * w_tb + 2 : ℕ) : ℤ) M_core c_star
      (fun z hz ↦ (ratioWronskian Δ₀_f N₀_f).2.analyticAt_of_finiteDimensional (isOpen_halfSpaceSet.mem_nhds hz))
      fun δ hδ ↦ by
        have hcast : ((2 * g * w_tb + 2 : ℕ) : ℤ) = 2 * (g : ℤ) * (w_tb : ℤ) + 2 := by push_cast; ring
        rw [hcast]
        exact slash_ratioWronskian (w_tb : ℤ) hδ.1 (tb.hΔ₀_mod.2.1 δ hδ) (fun k ↦ (nb.hN₀_mod (e_g k)).2.1 δ hδ)
    exact cmf_to_submod hW_cmf
  obtain ⟨B_imm, hB_imm, himm⟩ := exists_immersion_badLocus_of_wronskian
    (hasSubpolyGrowth_gammaPrincipal P M_core c_star) hw_tb
    (cmf_to_submod tb.hΔ₀_mod) hΔ₀_ne (fun k ↦ cmf_to_submod (nb.hN₀_mod (e_g k))) hW_mem hJ
  refine ⟨MvPolynomial.rename e_g B_imm,
    (map_ne_zero_iff _ (MvPolynomial.rename_injective e_g e_g.injective)).mpr hB_imm,
    fun τ hτ hGτ ↦ himm τ hτ ?_⟩
  rw [MvPolynomial.eval_rename] at hGτ; exact hGτ

omit [NumberField.IsTotallyReal F] in
private lemma finite_quot_natSpan (M : ℕ) (hM : 0 < M) :
    Finite (𝓞 F ⧸ Ideal.span {(M : 𝓞 F)}) :=
  Nat.finite_of_card_ne_zero (by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact Ideal.absNorm_eq_zero_iff.not.mpr (mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hM.ne')))

lemma exists_pos_weight_theta_form {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux} (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G) (M_core : (Ideal (𝓞 F))⁰)
    (hcore : ∀ δ ∈ GammaPrincipal P M_core (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2),
      ∀ k : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫,
        (E12 ((yOrbUnrStdCuspParams U 𝔫 o j).m_shift k) *
          (orbitElem U.G 𝔫 (orbitBaseClass 𝔫 o) k.1 k.2 *
            (orbitElem U.G 𝔫 (orbitBaseClass 𝔫 o) j.1 j.2)⁻¹)) * δ *
          (E12 ((yOrbUnrStdCuspParams U 𝔫 o j).m_shift k) *
            (orbitElem U.G 𝔫 (orbitBaseClass 𝔫 o) k.1 k.2 *
              (orbitElem U.G 𝔫 (orbitBaseClass 𝔫 o) j.1 j.2)⁻¹))⁻¹ ∈
          rmThetaCongSubgroup (P.t (orbitClass 𝔫 (orbitBaseClass 𝔫 o) k.2))
            (U.G.e (orbitClass 𝔫 (orbitBaseClass 𝔫 o) k.2)) 1
            (rmThetaRatioMod U 𝔫 (orbitClass 𝔫 (orbitBaseClass 𝔫 o) k.2))) :
    ∃ (E_S : FormalQSeries F (yOrbUnrStdCuspParams U 𝔫 o j).M_big ℂ)
      (E_Fn : HilbertHalfSpace F → ℂ),
      E_S ≠ 0 ∧ E_Fn ≠ 0 ∧ IsConvergentQSeries E_S E_Fn ∧
      ClassicalModularForm (GammaPrincipal P M_core (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
        ((4 * 1 : ℕ) : ℤ) E_Fn := by
  classical
  let c₀ := orbitBaseClass 𝔫 o; let c_star := orbitClass 𝔫 c₀ j.2
  let cp := yOrbUnrStdCuspParams U 𝔫 o j; let ch := (yOrbUnrStdTwistedQExp_comp U 𝔫 o j hpr).qd.ch
  let g_q := (orbitElem U.G 𝔫 c₀ j.1 j.2)⁻¹
  let _ : Fintype (𝓞 F ⧸ Ideal.span {(cp.M₀ : 𝓞 F)}) := @Fintype.ofFinite _ (finite_quot_natSpan cp.M₀ cp.hM0)
  let _ : Fintype (𝓞 F ⧸ Ideal.span {(cp.M_W : 𝓞 F)}) := @Fintype.ofFinite _ (finite_quot_natSpan cp.M_W cp.hMW)
  let _ : Fintype (dualOneZ F ⧸ dualOneMulSubmod F cp.M_W) := @Fintype.ofFinite _ (finite_dualOne_quot F cp.hMW)
  let ω₀ : OrbitΩ U.G c_star := 0; let s₀ : OrbitT U.G c_star := (ch.uab j).s₀ ω₀
  let E_S : FormalQSeries F cp.M_big ℂ := (levSeriesℂ U 𝔫 c₀ cp j ω₀ s₀) ^ 8
  let E_Fn : HilbertHalfSpace F → ℂ := fun τ ↦ (levFnℂ U 𝔫 c₀ cp j ω₀ s₀ τ) ^ 8
  have hconv : IsConvergentQSeries E_S E_Fn :=
    isConvergentQSeries_pow (isConvergentQSeries_bruhatLevelThetaQSeries (cp.hγ'_pu j).1
      (cp.hγ'_00 j) (P.t c_star) (U.G.he c_star) odd_one (U.G.hr c_star) cp.hM0 cp.hMW _ _ s₀
      (cp.hMs j) (cp.hm_le j) (cp.hlev_hb j ω₀ s₀)
      (by simpa only [Nat.cast_one, one_mul] using cp.hc1 j 1)
      (fun r₀ ↦ by simpa only [Nat.cast_one, one_mul] using cp.hlev_hc_cross j 1 ω₀ s₀ r₀)
      (cp.hlev_ha j ω₀ s₀)) 8
  have han : AnalyticOnNhd ℂ (fun z ↦ E_Fn (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) :=
    fun _ hz ↦ (analyticAt_bruhatLevelThetaFn (cp.hγ'_pu j).1 (cp.hγ'_00 j) (P.t c_star)
      (U.G.he c_star) _ _ _ s₀ hz).pow 8
  have hmod : ClassicalModularForm (GammaPrincipal P M_core c_star) ((4 * 1 : ℕ) : ℤ) E_Fn :=
    classicalModularForm_of_gammaPrincipal_hol hg P ((4 * 1 : ℕ) : ℤ) M_core c_star han fun δ hδ ↦ by
      ext τ; simp only [slash, E_Fn, Nat.mul_one, Nat.cast_ofNat]
      obtain ⟨lam, -, hlam8, hlev, -⟩ := uniform_theta_smul U 𝔫 c₀ cp j hδ.1 (hcore δ hδ j) τ
      rw [hlev ω₀ s₀, mul_pow, ← mul_assoc, hlam8, one_mul]
  let τ_g : HilbertHalfSpace F := g_q⁻¹ • ch.τ₀
  have hgtg : g_q • τ_g = ch.τ₀ := by dsimp only [τ_g]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
  have hone : (orbitK1ScaleAct U.G 𝔫 c₀ 1).asIso.hom = 𝟙 _ := by rw [map_one]; rfl
  have h1 : LandsIn (((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point (g_q • τ_g)).left ≫
      (orbitK1ScaleAct U.G 𝔫 c₀ 1).asIso.hom) ch.W_K1 := by
    rw [hone, Category.comp_id, hgtg]; exact ch.hW_K1_pt
  let γ' (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) := E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q)
  have hprod_ne := (orbitK1Gen_eval_core U.G 𝔫 c₀ ch one_ne_zero 1 τ_g h1 γ'
    (fun k ↦ (cp.hγ'_pu k).1) cp.hγ'_00 (fun k ↦ by
      simpa only [γ', gl2_mul_smul] using e12Shift_fiber_invariance U.G 𝔫 (orbitClass 𝔫 c₀ k.2)
        (cp.hm_shift k) ((orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q) • τ_g)) (.ab j (ch.uab j).s₀)).1
  have hω₀_ne : levFnℂ U 𝔫 c₀ cp j ω₀ s₀ τ_g ≠ 0 := by
    simp only [one_mul, γ'] at hprod_ne
    exact Finset.prod_ne_zero_iff.mp hprod_ne ω₀ (Finset.mem_univ ω₀)
  have hE_τg : E_Fn τ_g ≠ 0 := pow_ne_zero 8 hω₀_ne
  have hES_ne : E_S ≠ 0 := fun h0 ↦ by
    have hs := (hconv τ_g).2; rw [h0] at hs
    exact hE_τg (hs.unique <|
      (show (fun ν : PosSupport cp.M_big ↦ (0 : FormalQSeries F cp.M_big ℂ).coeff ν * eF ν.1 τ_g) =
        fun _ ↦ 0 from funext fun _ ↦ zero_mul _) ▸ hasSum_zero)
  exact ⟨E_S, E_Fn, hES_ne, fun h0 ↦ hE_τg (congrFun h0 τ_g), hconv, hmod⟩

end Helpers

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
