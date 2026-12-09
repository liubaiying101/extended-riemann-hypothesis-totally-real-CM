module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.CuspSepPartialEis
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GammaPartialEisVert
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitComplexChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitFiniteIndexQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitSegreSectionHol
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.StabBorelAct
import Lib.HilbertModularForms.Silliman.Rationality.RatioStabilizer
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.DimensionEq
import Lib.HilbertModularForms.Silliman.Rationality.SubgroupModularRing
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Helpers for Analytic Separation of `chartOrbOfChoice` Sections (`OrbitCuspSepHelpers`)

1. `evalSection_act_mul_segre_lim_eq`: relates the `U.S.OUnr`-section evaluation of any
   `a ∈ Γ(yOrbμ, yOrbSegreOpen s)` along `D.section_ ≫ eqToHom ≫ yOrbUnrAct (mk γ)` to the
   `atImInfty` limits of `slash (N * wS) (γ * ch.g_q) H_a` and `slash wS (γ * ch.g_q) θ_s`.
2. `section_comp_act_ne_of_adelicCusp_ne`: if `γ * ch₁.g_q` and `ch₂.g_q` represent distinct adelic
   cusps in `AdelicCusp F 𝔫`, then `D₁.section_ ≫ yOrbUnrAct (mk γ) ≫ eqToHom ≠ D₂.section_`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits
  MvPolynomial NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.HilbertModular Topology UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

section Helpers

lemma gl2SlashHol_ne_zero {w : ℤ} {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F)
    {s : HolomorphicHalfSpaceRing F} (hs : s ≠ 0) :
    gl2SlashHol w g hg s ≠ 0 := by
  obtain ⟨τ₀, hτ₀⟩ := exists_apply_ne_zero_of_ne_zero hs
  intro h0
  have h := congrFun (congrArg Subtype.val h0) (g⁻¹ • τ₀)
  change automorphyFactor w g (g⁻¹ • τ₀) * s.1 (g • (g⁻¹ • τ₀)) = 0 at h
  rw [← gl2_mul_smul, mul_inv_cancel, one_smul] at h
  exact (mul_ne_zero (automorphyFactor_ne_zero_of_gl w g _) hτ₀) h

lemma gl2SmulFracℂ_comp_div_eq_slash_div {γ g : GL (Fin 2) F}
    (hγ : γ ∈ GL2Plus F) (hg : g ∈ GL2Plus F) (w : ℤ) (N : ℕ)
    (H : HolomorphicHalfSpaceRing F) {s : HolomorphicHalfSpaceRing F} (hs : s ≠ 0) :
    let ιH := algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
    gl2SmulFracℂ hg (gl2SmulFracℂ hγ (ιH H / ιH (s ^ N))) =
      ιH (gl2SlashHol ((N : ℤ) * w) (γ * g) (mul_mem hγ hg) H) /
        ιH (gl2SlashHol w (γ * g) (mul_mem hγ hg) s ^ N) := by
  intro ιH
  let hγg : γ * g ∈ GL2Plus F := mul_mem hγ hg
  rw [map_div₀, map_div₀, gl2SmulFracℂ_algebraMap, gl2SmulFracℂ_algebraMap,
    gl2SmulFracℂ_algebraMap, gl2SmulFracℂ_algebraMap]
  have hd1 : ιH (gl2SmulHol hg (gl2SmulHol hγ (s ^ N))) ≠ 0 :=
    (map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr
      ((map_ne_zero_iff _ (gl2SmulHol hg).injective).mpr
        ((map_ne_zero_iff _ (gl2SmulHol hγ).injective).mpr (pow_ne_zero N hs)))
  have hd2 : ιH (gl2SlashHol w (γ * g) hγg s ^ N) ≠ 0 :=
    (map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr
      (pow_ne_zero N (gl2SlashHol_ne_zero hγg hs))
  rw [div_eq_div_iff hd1 hd2, ← map_mul, ← map_mul]
  congr 1; apply Subtype.ext; funext τ
  have hpow : (gl2SlashHol w (γ * g) hγg s ^ N).1 τ =
      automorphyFactor ((N : ℤ) * w) (γ * g) τ * s.1 ((γ * g) • τ) ^ N := by
    rw [SubmonoidClass.coe_pow, Pi.pow_apply]
    exact (congrFun (slash_pow w (γ * g) s.1 N) τ).symm
  change H.1 (γ • (g • τ)) * (gl2SlashHol w (γ * g) hγg s ^ N).1 τ =
    (automorphyFactor ((N : ℤ) * w) (γ * g) τ * H.1 ((γ * g) • τ)) * (s ^ N).1 (γ • (g • τ))
  rw [hpow, SubmonoidClass.coe_pow, Pi.pow_apply, ← gl2_mul_smul]; ring

lemma isConvergentQSeries_pow {M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {Q : FormalQSeries F M_q ℂ} {f : HilbertHalfSpace F → ℂ}
    (hc : IsConvergentQSeries Q f) (N : ℕ) :
    IsConvergentQSeries (Q ^ N) (fun τ ↦ f τ ^ N) := by
  induction N with
  | zero => simp only [pow_zero]; exact isConvergentQSeries_one (M := M_q)
  | succ n ih =>
    simpa only [pow_succ] using hasSum_formalQSeries_mul ih hc

lemma exists_segreCoord_mem_yOrbUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (y : yOrbUnr U 𝔫 o) :
    ∃ s : OrbitBaseSegreCoord U.G 𝔫 (orbitBaseClass 𝔫 o),
      y ∈ yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ yOrbSegreOpen U.G 𝔫 (orbitBaseClass 𝔫 o) s := by
  let c₀ := orbitBaseClass 𝔫 o
  let σ := OrbitBaseSegreCoord U.G 𝔫 c₀
  let : GradedAlgebra (homogeneousSubmodule σ U.G.OGlob) := MvPolynomial.gradedAlgebra
  let x : Proj (homogeneousSubmodule σ U.G.OGlob) :=
    orbitBaseProjMap U.G 𝔫 c₀ (yOrbToBaseμ U.G 𝔫 c₀ (yOrbUnrToGlobal U 𝔫 o y))
  by_contra! hall
  apply x.not_irrelevant_le
  intro q hq
  have hX_mem : ∀ s : σ, (MvPolynomial.X s : MvPolynomial σ U.G.OGlob) ∈ x.asHomogeneousIdeal :=
    fun s ↦ by_contra fun hns ↦ hall s hns
  rw [q.as_sum]
  refine Ideal.sum_mem _ fun m hm ↦ ?_
  have hdeg_pos : 0 < ∑ s ∈ m.support, m s := by
    by_contra h0
    have hm0 : m = 0 := by
      ext s; by_cases hs : s ∈ m.support
      · exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hs).trans
          (Nat.le_zero.mpr (Nat.eq_zero_of_not_pos h0)))
      · exact Finsupp.notMem_support_iff.mp hs
    subst hm0
    have hproj0 : MvPolynomial.homogeneousComponent 0 q = 0 := by
      have hp := (HomogeneousIdeal.mem_irrelevant_iff (homogeneousSubmodule σ U.G.OGlob) q).mp hq
      rw [GradedRing.proj_apply] at hp
      exact (MvPolynomial.decomposition.decompose'_apply q 0).symm.trans hp
    have hc0 : (MvPolynomial.homogeneousComponent 0 q).coeff 0 = 0 := by rw [hproj0]; simp
    rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left (by simp)] at hc0
    exact (MvPolynomial.mem_support_iff.mp hm) hc0
  obtain ⟨s₀, hs₀⟩ : m.support.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hdeg_pos
    exact lt_irrefl 0 hdeg_pos
  rw [MvPolynomial.monomial_eq, Finsupp.prod]
  refine Ideal.mul_mem_left _ _ ?_
  rw [← Finset.mul_prod_erase m.support _ hs₀]
  refine Ideal.mul_mem_right _ _ ?_
  exact Ideal.pow_mem_of_mem _ (hX_mem s₀) _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs₀))

lemma segreThetaForm_ne_zero_of_nonempty (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {s : OrbitBaseSegreCoord M 𝔫 c₀}
    (hne : Nonempty (orbitBaseBasicOpen M 𝔫 c₀ s)) :
    segreThetaForm M 𝔫 c₀ s ≠ 0 := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : IsDominant (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left :=
    isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
  let qd := stdBaseQD M 𝔫 c₀
  have hlands : New.LandsIn ((orbitBaseClosure M 𝔫 c₀).point qd.ch.τ₀).left
      (orbitBaseBasicOpen M 𝔫 c₀ s) := by
    intro (x : Spec (.of ℂ)) _
    have hpt : ((orbitBaseClosure M 𝔫 c₀).point qd.ch.τ₀).left =
        ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point qd.ch.τ₀).left ≫
          (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left :=
      (congrArg Over.Hom.left (orbitK1ToBase_point M 𝔫 c₀ (muLine P 𝔫) qd.ch.τ₀)).symm
    change ((orbitBaseClosure M 𝔫 c₀).point qd.ch.τ₀).left x ∈ orbitBaseBasicOpen M 𝔫 c₀ s
    rw [hpt, Scheme.Hom.comp_apply, Subsingleton.elim x (closedPoint ℂ), qd.ch.hτ₀_gen,
      genericPoint_map_of_isDominant]
    exact Scheme.genericPoint_mem _
  have hne_pt := (landsIn_orbitBaseBasicOpen_iff M 𝔫 c₀ s qd.ch.τ₀).mp hlands
  exact fun h0 ↦ hne_pt (by rw [h0]; rfl)

private lemma tendsto_sum_ℂ {ι : Type*} (T : Finset ι) {f : ι → ℕ → ℂ} {L : ι → ℂ}
    (h : ∀ i ∈ T, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun n ↦ ∑ i ∈ T, f i n) atTop (𝓝 (∑ i ∈ T, L i)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a T)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

lemma limit_eq_of_span_div_pow {w : ℕ} (g : GL (Fin 2) F)
    {φ θs : HolomorphicHalfSpaceRing F} (hθs : θs ≠ 0) {D n : ℕ}
    (c : Fin n → ℂ) (N : Fin n → ℕ) (H : Fin n → HolomorphicHalfSpaceRing F)
    (ev : Fin n → ℂ) {Lφ Ls : ℂ} (hLs : Ls ≠ 0) (LH : Fin n → ℂ)
    (hφ_lim : Tendsto (fun k ↦ slash ((D * w : ℕ) : ℤ) g φ.1 (vertRay k)) atTop (𝓝 Lφ))
    (hs_lim : Tendsto (fun k ↦ slash (w : ℤ) g θs.1 (vertRay k)) atTop (𝓝 Ls))
    (hH_lim : ∀ i, Tendsto (fun k ↦ slash ((N i * w : ℕ) : ℤ) g (H i).1 (vertRay k)) atTop (𝓝 (LH i)))
    (hev : ∀ i, ev i * Ls ^ N i = LH i)
    (hspan : algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) φ /
        algebraMap _ _ (θs ^ D) =
      ∑ i : Fin n, algebraMap ℂ _ (c i) * (algebraMap _ _ (H i) / algebraMap _ _ (θs ^ N i))) :
    Lφ / Ls ^ D = ∑ i : Fin n, c i * ev i := by
  let M_N : ℕ := max D (Finset.univ.sup N)
  have hD_le : D ≤ M_N := le_max_left _ _
  have hNi_le (i : Fin n) : N i ≤ M_N :=
    (Finset.le_sup (f := N) (Finset.mem_univ i)).trans (le_max_right _ _)
  let ιH := algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
  have hθs' : ιH θs ≠ 0 := (map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr hθs
  have hms {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] (f : R₁ →+* R₂) (u : Fin n → R₁) :
      f (∑ i, u i) = ∑ i, f (u i) := map_sum f _ _
  have hring : φ * θs ^ (M_N - D) = ∑ i : Fin n, c i • (H i * θs ^ (M_N - N i)) := by
    apply IsFractionRing.injective (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
    have hmul := congrArg (· * ιH θs ^ M_N) hspan
    rw [Finset.sum_mul] at hmul
    have hlhs : ιH (φ * θs ^ (M_N - D)) = ιH φ / ιH (θs ^ D) * ιH θs ^ M_N := by
      have hp : ιH θs ^ D * ιH θs ^ (M_N - D) = ιH θs ^ M_N := by
        rw [← pow_add, Nat.add_sub_cancel' hD_le]
      rw [RingHom.map_mul, RingHom.map_pow, RingHom.map_pow, ← hp]; field_simp [pow_ne_zero D hθs']
    have hrhs : ιH (∑ i : Fin n, c i • (H i * θs ^ (M_N - N i))) =
        ∑ i : Fin n, algebraMap ℂ _ (c i) * (ιH (H i) / ιH (θs ^ N i)) * ιH θs ^ M_N := by
      rw [hms ιH]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hp : ιH θs ^ N i * ιH θs ^ (M_N - N i) = ιH θs ^ M_N := by
        rw [← pow_add, Nat.add_sub_cancel' (hNi_le i)]
      rw [Algebra.smul_def, RingHom.map_mul, RingHom.map_mul, RingHom.map_pow, RingHom.map_pow, ← hp]
      change algebraMap ℂ _ (c i) * _ = _
      field_simp [pow_ne_zero (N i) hθs']
    exact hlhs.trans (hmul.trans hrhs.symm)
  have hsl_term (u : HolomorphicHalfSpaceRing F) (m : ℕ) (hm : m ≤ M_N) (τ : HilbertHalfSpace F) :
      slash ((M_N * w : ℕ) : ℤ) g (u * θs ^ (M_N - m)).1 τ =
        slash ((m * w : ℕ) : ℤ) g u.1 τ * slash (w : ℤ) g θs.1 τ ^ (M_N - m) := by
    have hwt : ((M_N * w : ℕ) : ℤ) = ((m * w : ℕ) : ℤ) + ((M_N - m : ℕ) : ℤ) * (w : ℤ) := by
      have : M_N * w = m * w + (M_N - m) * w := by rw [← add_mul, Nat.add_sub_cancel' hm]
      exact_mod_cast this
    have hfn : (u * θs ^ (M_N - m)).1 = fun t ↦ u.1 t * θs.1 t ^ (M_N - m) :=
      funext fun t ↦ by change u.1 t * (θs ^ (M_N - m)).1 t = _; rw [SubmonoidClass.coe_pow, Pi.pow_apply]
    rw [hwt, hfn, slash_add_weight, slash_pow]
  have hpt (k : ℕ) :
      slash ((D * w : ℕ) : ℤ) g φ.1 (vertRay k) * slash (w : ℤ) g θs.1 (vertRay k) ^ (M_N - D) =
        ∑ i : Fin n, c i * (slash ((N i * w : ℕ) : ℤ) g (H i).1 (vertRay k) *
          slash (w : ℤ) g θs.1 (vertRay k) ^ (M_N - N i)) := by
    rw [← hsl_term φ D hD_le (vertRay k), hring]
    let ev : HolomorphicHalfSpaceRing F →+* ℂ :=
      { toFun := fun f ↦ f.1 (g • vertRay k), map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hsum_ev : (∑ i : Fin n, c i • (H i * θs ^ (M_N - N i))).1 (g • vertRay k) =
        ∑ i : Fin n, c i * (H i * θs ^ (M_N - N i)).1 (g • vertRay k) := by
      change ev _ = _; rw [hms ev]; rfl
    change automorphyFactor _ g (vertRay k) * _ = _
    rw [hsum_ev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hsl_term (H i) (N i) (hNi_le i) (vertRay k)]
    change automorphyFactor _ g _ * (c i * _) = c i * (automorphyFactor _ g _ * _); ring
  have hL_t := hφ_lim.mul (hs_lim.pow (M_N - D))
  have hR_t := tendsto_sum_ℂ Finset.univ fun i _ ↦ ((hH_lim i).mul (hs_lim.pow (M_N - N i))).const_mul (c i)
  have hlim_eq : Lφ * Ls ^ (M_N - D) = ∑ i : Fin n, c i * (LH i * Ls ^ (M_N - N i)) :=
    tendsto_nhds_unique (hL_t.congr hpt) hR_t
  have hR_eq : ∑ i : Fin n, c i * (LH i * Ls ^ (M_N - N i)) = (∑ i : Fin n, c i * ev i) * Ls ^ M_N := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hev i, mul_assoc (ev i), ← pow_add, Nat.add_sub_cancel' (hNi_le i), mul_assoc]
  rw [hR_eq, show Ls ^ M_N = Ls ^ D * Ls ^ (M_N - D) by rw [← pow_add, Nat.add_sub_cancel' hD_le],
    ← mul_assoc] at hlim_eq
  exact (div_eq_iff (pow_ne_zero D hLs)).mpr (mul_right_cancel₀ (pow_ne_zero _ hLs) hlim_eq)

end Helpers


lemma yOrbUnrAct_eqToHom_comm (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {o₁ o₂ : OrbitIndex 𝔫} (ho : o₁ = o₂)
    (γ : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 o₁)) :
    (yOrbUnrAct U 𝔫 o₁ (QuotientGroup.mk γ)).asIso.hom ≫ eqToHom (congrArg (yOrbUnr U 𝔫) ho) =
      eqToHom (congrArg (yOrbUnr U 𝔫) ho) ≫
        (yOrbUnrAct U 𝔫 o₂ (QuotientGroup.mk ⟨γ.1, ho ▸ γ.2⟩)).asIso.hom := by
  cases ho; simp

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
