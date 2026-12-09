module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGalCancel
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.FormalQEmbed
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Homogeneous Polynomial Clearing and `E₂₁(c)` Convergence (`ExtPolyWhitehead`)

1. `isConvergentQSeries_evE21Q_O_homog`: `evE21Q_O ep M_W c M` converges to
   `slash (d * W₀) (E21 c) (evHol_O ep M).1` for homogeneous `M` of degree `d`.
2. `exists_homog_ratio_of_sO` & `exists_homog_combo_of_sum`: simultaneous denominator clearing
   for `s_i : LExtSec ep D` and their `galLExtSec ep D σ_ext` images.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain NumberField
  NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct Topology
namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge
section E21Convergence

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

private lemma evHol_O_apply_eq (ep : ExtParams P 𝔫 cl)
    (g : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep))) (τ : HilbertHalfSpace F) :
    (evHol_O ep g).1 τ = MvPolynomial.eval₂Hom (ιO_ext ep) (rmExtNullCoords ep τ) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [evHol_O]
  | add p q hp hq =>
    dsimp only [evHol_O] at hp hq ⊢; rw [map_add, map_add]; exact congrArg₂ (· + ·) hp hq
  | mul_X p j hp =>
    dsimp only [evHol_O] at hp ⊢; rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    exact congrArg₂ (· * ·) hp rfl

private lemma slash_evHol_O_eq_prod_X {d : ℕ} (ep : ExtParams P 𝔫 cl) (c : F)
    (M : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep)))
    (hM : MvPolynomial.IsHomogeneous M d) (τ : HilbertHalfSpace F) :
    slash ((d * W0_val F : ℕ) : ℤ) (E21 c) (evHol_O ep M).1 τ =
      MvPolynomial.eval₂Hom (ιO_ext ep)
        (fun j ↦ (∏ w : InfinitePlace F, ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^
          (2 * 2 ^ Module.finrank ℚ F))⁻¹ * rmExtNullCoords ep (E21 c • τ) j) M := by
  let af1 : ℂ := (∏ w : InfinitePlace F, ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^
    (2 * 2 ^ Module.finrank ℚ F))⁻¹
  have hden_eq (w : InfinitePlace F) :
      UpperHalfPlane.denom (toGLReal w (E21 c)) (τ w) =
        (realEmb w c : ℂ) * (τ w : ℂ) + 1 := by
    simp [toGLReal, UpperHalfPlane.denom, E21_coe]
  have hdet1 : detNormFactor ((d * W0_val F : ℕ) : ℤ) (E21 c) = 1 := by
    have h : ((E21 c).det : F) = 1 := by simp [E21_coe, Matrix.det_fin_two]
    simp [detNormFactor, h]
  have haf : automorphyFactor ((d * W0_val F : ℕ) : ℤ) (E21 c) τ = af1 ^ d := by
    rw [automorphyFactor, hdet1, one_mul]
    calc ∏ w : InfinitePlace F, UpperHalfPlane.denom (toGLReal w (E21 c)) (τ w) ^
          (-((d * W0_val F : ℕ) : ℤ))
        = ∏ w : InfinitePlace F, (((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^
            (2 * 2 ^ Module.finrank ℚ F))⁻¹ ^ d := by
          refine Finset.prod_congr rfl fun w _ ↦ ?_
          rw [hden_eq, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_neg]
          congr 1; push_cast [W0_val]; ring
      _ = af1 ^ d := by rw [Finset.prod_pow, Finset.prod_inv_distrib]
  rw [slash, haf, evHol_O_apply_eq]
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  let : Fintype (ExtIndex ep) := Fintype.ofFinite _
  change af1 ^ d * M.eval₂ (ιO_ext ep) (rmExtNullCoords ep (E21 c • τ)) =
    M.eval₂ (ιO_ext ep) (fun j ↦ af1 * rmExtNullCoords ep (E21 c • τ) j)
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : s.sum (fun _ k ↦ k) = d := by
    simpa [Finsupp.weight_apply] using hM (MvPolynomial.mem_support_iff.mp hs)
  have hsum_u : ∑ j : ExtIndex ep, s j = d := by simpa [Finsupp.sum_fintype] using hdeg
  have hprod_af : (∏ j : ExtIndex ep, (af1 * rmExtNullCoords ep (E21 c • τ) j) ^ s j) =
      af1 ^ d * ∏ j : ExtIndex ep, rmExtNullCoords ep (E21 c • τ) j ^ s j := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_u]
  rw [hprod_af]; ring

theorem isConvergentQSeries_evE21Q_O_homog {d : ℕ} (ep : ExtParams P 𝔫 cl)
    {M₀ M_W : ℕ} (hM0 : 0 < M₀) (hMW : 0 < M_W) (c : F)
    (hb : ∀ b ∈ extAllBFam ep, ∀ n ∈ ({1, 4} : Finset ℕ),
      (M₀ : F) * ((n : F) * ep.e * b) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (ha : ∀ a ∈ extAllAFam ep, (M_W : F) * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hc1 : ∀ n ∈ ({1, 4} : Finset ℕ),
      (M_W : F) ^ 2 * c * (2 * (n : F) * ep.e)⁻¹ * 1 ∈
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hcross : ∀ b ∈ extAllBFam ep, ∀ n ∈ ({1, 4} : Finset ℕ), ∀ r₀ : dualOneZ F,
      ((r₀ : F) - (n : F) * ep.e * b) * (M_W : F) * c * ((n : F) * ep.e)⁻¹ ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (M : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep)))
    (hM : MvPolynomial.IsHomogeneous M d)
    [Fintype (𝓞 F ⧸ Ideal.span {(M₀ : 𝓞 F)})]
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    IsConvergentQSeries (evE21Q_O ep M_W c M)
      (slash ((d * W0_val F : ℕ) : ℤ) (E21 c) (evHol_O ep M).1) := by
  have hev : (fun τ ↦ MvPolynomial.eval₂ (ιO_ext ep)
      (fun j ↦ (∏ w : InfinitePlace F, ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^
        (2 * 2 ^ Module.finrank ℚ F))⁻¹ * rmExtNullCoords ep (E21 c • τ) j) M) =
      slash ((d * W0_val F : ℕ) : ℤ) (E21 c) (evHol_O ep M).1 :=
    funext fun τ ↦ (slash_evHol_O_eq_prod_X ep c M hM τ).symm
  rw [← hev]
  have h1 : TateCuspData.mapFormalQSeries (RingHom.id ℂ)
      (MvPolynomial.eval₂ FormalQSeries.constHom
        (fun j ↦ extE21QSeries ep (extE21Lattice ep M_W) M_W c j) (MvPolynomial.map (ιO_ext ep) M)) =
      evE21Q_O ep M_W c M := by
    rw [MvPolynomial.eval₂_map]
    refine FormalQSeries.ext (funext fun ν ↦ rfl)
  rw [← h1]
  have hid (f : FormalQSeries F (extE21Lattice ep M_W) ℂ) :
      TateCuspData.mapFormalQSeries (RingHom.id ℂ) f = f := FormalQSeries.ext (funext fun _ ↦ rfl)
  simpa only [MvPolynomial.eval₂_map, RingHom.id_comp] using isConvergentQSeries_eval₂_mvPoly
    (RingHom.id ℂ) (fun j ↦ extE21QSeries ep (extE21Lattice ep M_W) M_W c j)
    (fun j τ ↦ (∏ w : InfinitePlace F, ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^
      (2 * 2 ^ Module.finrank ℚ F))⁻¹ * rmExtNullCoords ep (E21 c • τ) j)
    (fun j ↦ by convert isConvergentQSeries_extE21QSeries ep hM0 hMW c j hb ha hc1 hcross; exact hid _)
    (MvPolynomial.map (ιO_ext ep) M)

end E21Convergence

section ComboClearing

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

/-- Homogeneous polynomial ratio `(Denom, Num)` for a single section `s_O : LExtSec ep D`. -/
theorem exists_homog_ratio_of_sO (ep : ExtParams P 𝔫 cl) {D : ℕ} (hD : 0 < D)
    (s_O : LExtSec ep D) :
    ∃ (degD : ℕ) (Denom Num : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep))),
      MvPolynomial.IsHomogeneous Denom degD ∧
      MvPolynomial.IsHomogeneous Num (degD + D) ∧
      evQ_O ep Denom ≠ 0 ∧
      (qOExt ep D s_O.val).1 * evQ_O ep Denom = evQ_O ep Num ∧
      anFun_ℂ ep hD (extBaseSectionC ep D s_O.val) * evHol_O ep Denom = evHol_O ep Num := by
  let r_O : Γ(Y0Ext_O ep, W0_ext ep) := extractRatio_W0_ext ep D s_O.val
  obtain ⟨p_V0, b_V0, hkey_alg, hb_q0_ne⟩ := exists_V0_ratio_of_W0 ep r_O
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  let hch := Classical.choose_spec
    ((isProjEmbedding_rmExtBundle (C_ext_O ep)).exists_affine_chart (Sum.inl (Sum.inl 0)))
  let π₀ := Classical.choose hch; have hπ₀ := Classical.choose_spec hch
  obtain ⟨Q, hQ⟩ := hπ₀.1 b_V0
  obtain ⟨P_mv, hP_mv⟩ := hπ₀.1 p_V0
  let X0 : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep)) :=
    MvPolynomial.X (Sum.inl (Sum.inl 0) : ExtIndex ep)
  let Denom := X0 ^ P_mv.totalDegree * homogClear ep Q
  let Num := X0 ^ Q.totalDegree * homogClear ep P_mv * X0 ^ D
  have hX0_eq : evQ_O ep X0 = rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep) := by
    dsimp only [evQ_O, X0]; rw [MvPolynomial.eval₂Hom_X']; rfl
  have hq_chart (Mv : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep))) :
      evQ_O ep X0 ^ Mv.totalDegree * (chartQ0 ep (π₀ Mv)).1 = evQ_O ep (homogClear ep Mv) := by
    let uinv : FormalQSeries F (rmExtQLattice ep) (O_ext ep) :=
      ↑((isUnit_rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)).unit⁻¹)
    have hch_eq : (chartQ0 ep (π₀ Mv)).1 =
        MvPolynomial.eval₂ FormalQSeries.constHom (fun j ↦ rmExtCoordQSeries ep j
          (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep) * uinv) Mv := by
      dsimp only [chartQ0, rmExtNullChartToFormalRingQ0]
      exact affineChartQSeriesHom_apply π₀ hπ₀.1 _ _ Mv
    rw [hch_eq, hX0_eq]
    have hcd := clear_denom_eval₂_ext FormalQSeries.constHom
      (fun j ↦ rmExtCoordQSeries ep j (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep))
      _ uinv (isUnit_rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)).mul_val_inv Mv
    refine hcd.trans ?_
    simp only [evQ_O, homogClear, map_sum, map_mul, map_pow, map_prod,
      MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']; rfl
  refine ⟨P_mv.totalDegree + Q.totalDegree, Denom, Num, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [one_mul] using ((MvPolynomial.isHomogeneous_X _ _).pow _).mul
      (homogClear_isHomogeneous ep Q)
  · have hX0_hom : MvPolynomial.IsHomogeneous X0 1 := MvPolynomial.isHomogeneous_X _ _
    have h1 := ((hX0_hom.pow Q.totalDegree).mul (homogClear_isHomogeneous ep P_mv)).mul (hX0_hom.pow D)
    simpa [one_mul, add_comm Q.totalDegree P_mv.totalDegree] using h1
  · let : IsDomain (FormalQSeries F (rmExtQLattice ep) (O_ext ep)) := isDomain_formalQSeries
    have hd_ne : evQ_O ep X0 ≠ 0 := fun h0 ↦ denomQ0_ext_ne_zero ep <|
      Subtype.ext (hX0_eq.symm.trans h0)
    have hQ_ne : (chartQ0 ep (π₀ Q)).1 ≠ 0 := by
      rw [hQ, ← qO_V0_ext_comp_ν0]; exact fun h0 ↦ hb_q0_ne (Subtype.ext h0)
    dsimp only [Denom]
    rw [map_mul, map_pow, ← hq_chart Q]
    exact mul_ne_zero (pow_ne_zero _ hd_ne) (mul_ne_zero (pow_ne_zero _ hd_ne) hQ_ne)
  · have hq0 := congrArg (fun x : Q0_ext ep ↦ x.1) (congrArg (qO_V0_ext ep) hkey_alg)
    rw [map_mul, qO_V0_ext_comp_ν0, qO_V0_ext_comp_ν0, ← hQ, ← hP_mv] at hq0
    change (qO_V0_ext ep r_O).1 * (chartQ0 ep (π₀ Q)).1 = (chartQ0 ep (π₀ P_mv)).1 at hq0
    have hq_s : (qOExt ep D s_O.val).1 = (qO_V0_ext ep r_O).1 * (evQ_O ep X0) ^ D := by
      change (qO_V0_ext ep r_O * denomQ0_ext ep ^ D).1 = _
      rw [hX0_eq]; rfl
    dsimp only [Denom, Num]
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hq_s,
      ← hq_chart Q, ← hq_chart P_mv]
    calc ((qO_V0_ext ep r_O).1 * evQ_O ep X0 ^ D) *
          (evQ_O ep X0 ^ P_mv.totalDegree * (evQ_O ep X0 ^ Q.totalDegree * (chartQ0 ep (π₀ Q)).1))
        = evQ_O ep X0 ^ Q.totalDegree *
            (evQ_O ep X0 ^ P_mv.totalDegree * ((qO_V0_ext ep r_O).1 * (chartQ0 ep (π₀ Q)).1)) *
            evQ_O ep X0 ^ D := by ring
      _ = evQ_O ep X0 ^ Q.totalDegree *
            (evQ_O ep X0 ^ P_mv.totalDegree * (chartQ0 ep (π₀ P_mv)).1) *
            evQ_O ep X0 ^ D := by rw [hq0]
  · let : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
    let : Module (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) D).obj ⊤
    let : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
    let : Module ℂ Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule ℂ (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj ⊤
    let : Algebra (K_ext ep) ℂ := (ιK_ext ep).toAlgebra
    let j₀ : ExtNonemptyIdx ep := ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩
    obtain ⟨z₀, hz₀⟩ := V_chart_zero_nonempty ep
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp
      (((isOpen_V_chart ep j₀.1).inter isOpen_halfSpaceSet).mem_nhds ⟨hz₀, hz₀.1⟩)
    let diff := anFun_ℂ ep hD (extBaseSectionC ep D s_O.val) * evHol_O ep Denom - evHol_O ep Num
    suffices h0 : diff = 0 from sub_eq_zero.mp h0
    by_contra hne
    obtain ⟨z, hz_ball, hz_ne⟩ := halfSpaceSet_restrict_ne_zero hne hr fun u hu ↦ (hr_sub hu).2
    apply hz_ne
    have hz : z ∈ V_chart ep j₀.1 := (hr_sub hz_ball).1
    let τ : HilbertHalfSpace F := fun p ↦ UpperHalfPlane.ofComplex (z p)
    have h0_ne : rmExtNullCoords ep τ j₀.1 ≠ 0 := hz.2
    have han_chart := anFun_ℂ_eq_chart ep hD (extBaseSectionC ep D s_O.val) j₀ hz
    have hext_r := extractRatio_ℂ_baseChange_tmul ep hD s_O.val
    dsimp only at hext_r
    rw [show extBaseSectionC ep D s_O.val = extBaseChangeSectionsEquiv ep D
        (1 ⊗ₜ[K_ext ep] ((1 : K_ext ep) ⊗ₜ[O_ext ep] s_O.val)) from rfl, hext_r] at han_chart
    have hev_eq := congrArg (fun x ↦
      (evChart_ext ep j₀ (((pY0ℂ ep).appLE (W0_ext ep) (W_ℂ ep j₀.1) le_rfl).hom x)).eval hz) hkey_alg
    simp only [map_mul] at hev_eq
    have h_pY0_ν (x : Γ((C_ext_O ep).scheme.left, V0_ext ep)) :
        ((pY0ℂ ep).appLE (W0_ext ep) (W_ℂ ep j₀.1) le_rfl).hom (((ν0Ext (C_ext_O ep)).app (V0_ext ep)).hom x) =
          ((ν0ℂ ep).appLE (V_ℂ ep j₀.1) (W_ℂ ep j₀.1) (W_ℂ_eq_preimage_V_ℂ ep j₀.1).le).hom
            (((pC_extℂ ep).appLE (V0_ext ep) (V_ℂ ep j₀.1) le_rfl).hom x) := by
      have h1 := Scheme.Hom.appLE_comp_appLE (pY0ℂ ep) (ν0Ext (C_ext_O ep)) (V0_ext ep) (W0_ext ep) (W_ℂ ep j₀.1) le_rfl le_rfl
      have h2 := Scheme.Hom.appLE_comp_appLE (ν0ℂ ep) (pC_extℂ ep) (V0_ext ep) (V_ℂ ep j₀.1) (W_ℂ ep j₀.1) le_rfl (W_ℂ_eq_preimage_V_ℂ ep j₀.1).le
      change (((ν0Ext (C_ext_O ep)).app (V0_ext ep) ≫ (pY0ℂ ep).appLE _ _ _).hom) x =
        (((pC_extℂ ep).appLE _ _ _ ≫ (ν0ℂ ep).appLE _ _ _).hom) x
      rw [Scheme.Hom.app_eq_appLE, h1, h2]; exact ConcreteCategory.congr_hom (by congr 1; exact (ν0ℂ_fst ep).symm) x
    rw [← hQ, ← hP_mv, h_pY0_ν, h_pY0_ν, evChart_ext_comp_ν0ℂ, evChart_ext_comp_ν0ℂ] at hev_eq
    have hclear (Mv : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep))) :
        rmExtNullCoords ep τ j₀.1 ^ Mv.totalDegree *
          (evC_ext ep j₀.1 (((pC_extℂ ep).appLE (V0_ext ep) (V_ℂ ep j₀.1) le_rfl).hom (π₀ Mv))).eval hz =
        (evHol_O ep (homogClear ep Mv)).1 τ := by
      rw [eval_evC_mvPoly ep Mv hz]
      have hpoly : (evHol_O ep (homogClear ep Mv)).1 τ = ∑ s ∈ Mv.support, ιO_ext ep (Mv.coeff s) *
          rmExtNullCoords ep τ j₀.1 ^ (Mv.totalDegree - s.sum fun _ k ↦ k) *
          ∏ j ∈ s.support, rmExtNullCoords ep τ j ^ s j := by
        rw [evHol_O_apply_eq]
        simp only [homogClear, map_sum, map_mul, map_pow, map_prod,
          MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']; rfl
      rw [hpoly]
      exact clear_denom_eval₂_ext (ιO_ext ep) (rmExtNullCoords ep τ) _ _ (mul_inv_cancel₀ h0_ne) Mv
    have hmul_ev : (evChart_ext ep j₀ (((pY0ℂ ep).appLE (W0_ext ep) (W_ℂ ep j₀.1) le_rfl).hom r_O)).eval hz *
          (evC_ext ep j₀.1 (((pC_extℂ ep).appLE (V0_ext ep) (V_ℂ ep j₀.1) le_rfl).hom (π₀ Q))).eval hz =
        (evC_ext ep j₀.1 (((pC_extℂ ep).appLE (V0_ext ep) (V_ℂ ep j₀.1) le_rfl).hom (π₀ P_mv))).eval hz := by
      rw [← HolomorphicOnOpen.eval_mul]; exact hev_eq
    have heX0 : (evHol_O ep X0).1 τ = rmExtNullCoords ep τ j₀.1 := by
      rw [evHol_O_apply_eq]; simp [X0]; rfl
    have hev_prod (a b : HolomorphicHalfSpaceRing F) : (a * b).1 τ = a.1 τ * b.1 τ := rfl
    have hev_pow (a : HolomorphicHalfSpaceRing F) (m : ℕ) : (a ^ m).1 τ = (a.1 τ) ^ m := by
      induction m with | zero => rfl | succ m ih => rw [pow_succ, pow_succ, hev_prod, ih]
    change (anFun_ℂ ep hD (extBaseSectionC ep D s_O.val)).1 τ * (evHol_O ep Denom).1 τ -
      (evHol_O ep Num).1 τ = 0
    simp only [Denom, Num, map_mul, map_pow, hev_prod, hev_pow, heX0]
    have han_τ : (anFun_ℂ ep hD (extBaseSectionC ep D s_O.val)).1 τ =
        (evChart_ext ep j₀ (((pY0ℂ ep).appLE (W0_ext ep) (W_ℂ ep j₀.1) le_rfl).hom r_O)).eval hz *
          rmExtNullCoords ep τ j₀.1 ^ D := han_chart
    rw [han_τ, ← hclear Q, ← hclear P_mv]
    let xR := (evChart_ext ep j₀ (((pY0ℂ ep).appLE (W0_ext ep) (W_ℂ ep j₀.1) le_rfl).hom r_O)).eval hz
    let xQ := (evC_ext ep j₀.1 (((pC_extℂ ep).appLE (V0_ext ep) (V_ℂ ep j₀.1) le_rfl).hom (π₀ Q))).eval hz
    let x0 := rmExtNullCoords ep τ j₀.1
    change xR * x0 ^ D * (x0 ^ P_mv.totalDegree * (x0 ^ Q.totalDegree * xQ)) -
      x0 ^ Q.totalDegree * (x0 ^ P_mv.totalDegree * _) * x0 ^ D = 0
    rw [← hmul_ev]; ring

/-- Simultaneous denominator clearing for any `w = ∑ i, a i ⊗ₜ s i` in `ℂ ⊗[O_ext ep] LExtSec ep D`. -/
theorem exists_homog_combo_of_sum {n : ℕ} (ep : ExtParams P 𝔫 cl) {D : ℕ} (hD : 0 < D)
    (a : Fin n → ℂ) (s : Fin n → LExtSec ep D)
    (σ_ℂ : ℂ ≃+* ℂ) (σ_ext : Gal(K_ext ep / ℚ)) :
    ∃ (degD : ℕ) (Denom : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep)))
      (Num : Fin n → MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep))),
      MvPolynomial.IsHomogeneous Denom degD ∧
      (∀ i, MvPolynomial.IsHomogeneous (Num i) (degD + D)) ∧
      evHol_O ep (σPoly ep σ_ext Denom) ≠ 0 ∧
      (∀ τ : HilbertHalfSpace F,
        (∑ i : Fin n, a i * (anFun_ℂ ep hD (extBaseSectionC ep D (s i).val)).1 τ) * (evHol_O ep Denom).1 τ =
          ∑ i : Fin n, a i * (evHol_O ep (Num i)).1 τ) ∧
      (∀ τ : HilbertHalfSpace F,
        (∑ i : Fin n, σ_ℂ (a i) *
            (anFun_ℂ ep hD (extBaseSectionC ep D (galLExtSec ep D σ_ext (s i)).val)).1 τ) *
            (evHol_O ep (σPoly ep σ_ext Denom)).1 τ =
          ∑ i : Fin n, σ_ℂ (a i) * (evHol_O ep (σPoly ep σ_ext (Num i))).1 τ) := by
  choose degD_i Denom_i Num_i hhomD_i hhomN_i hQne_i hq_i heq_i using
    fun i : Fin n ↦ exists_homog_ratio_of_sO ep hD (s i)
  let degD : ℕ := ∑ i : Fin n, degD_i i
  let Denom : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep)) := ∏ i : Fin n, Denom_i i
  let rest (i : Fin n) : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep)) :=
    ∏ k ∈ Finset.univ.erase i, Denom_i k
  let Num (i : Fin n) := rest i * Num_i i
  have isHom_prod (u : Finset (Fin n)) :
      MvPolynomial.IsHomogeneous (∏ i ∈ u, Denom_i i) (∑ i ∈ u, degD_i i) := by
    induction u using Finset.induction with
    | empty => simp [MvPolynomial.isHomogeneous_one]
    | @insert a t hat ih =>
      rw [Finset.prod_insert hat, Finset.sum_insert hat]
      exact (hhomD_i a).mul ih
  have hrest_hom (i : Fin n) : MvPolynomial.IsHomogeneous (rest i) (degD - degD_i i) := by
    have hsum : ∑ k ∈ Finset.univ.erase i, degD_i k = degD - degD_i i := by
      have h1 := Finset.add_sum_erase Finset.univ degD_i (Finset.mem_univ i); dsimp [degD]; omega
    rw [← hsum]; exact isHom_prod (Finset.univ.erase i)
  have hDenom_hom : MvPolynomial.IsHomogeneous Denom degD := isHom_prod Finset.univ
  have hNum_hom (i : Fin n) : MvPolynomial.IsHomogeneous (Num i) (degD + D) := by
    have hle : degD_i i ≤ degD := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [show degD + D = (degD - degD_i i) + (degD_i i + D) by omega]
    exact (hrest_hom i).mul (hhomN_i i)
  have hDenom_Qne : evQ_O ep Denom ≠ 0 := by
    let : IsDomain (FormalQSeries F (rmExtQLattice ep) (O_ext ep)) := isDomain_formalQSeries
    change evQ_O ep (∏ i, Denom_i i) ≠ 0; rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hQne_i i
  have hσDenom_Qne : evQ_O ep (σPoly ep σ_ext Denom) ≠ 0 := by
    rw [← evQ_O_σPoly]; intro h0; apply hDenom_Qne
    refine FormalQSeries.ext (funext fun ν ↦ (ringOfIntegersAlgEquiv σ_ext).injective ?_)
    exact (congrArg (fun s : FormalQSeries F (rmExtQLattice ep) (O_ext ep) ↦ s.coeff ν) h0).trans (map_zero _).symm
  refine ⟨degD, Denom, Num, hDenom_hom, hNum_hom, evHol_O_ne_zero_of_evQ_O_ne_zero ep hσDenom_Qne,
    fun τ ↦ ?_, fun τ ↦ ?_⟩
  · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : Denom = rest i * Denom_i i := by
      dsimp only [Denom, rest]; rw [← Finset.mul_prod_erase Finset.univ Denom_i (Finset.mem_univ i), mul_comm]
    have h1 := congrArg (fun g : HolomorphicHalfSpaceRing F ↦ g.1 τ) (heq_i i)
    dsimp [Num]; rw [hsplit, map_mul, map_mul]
    have hm : (anFun_ℂ ep hD (extBaseSectionC ep D (s i).val) * evHol_O ep (Denom_i i)).1 τ =
        (anFun_ℂ ep hD (extBaseSectionC ep D (s i).val)).1 τ * (evHol_O ep (Denom_i i)).1 τ := rfl
    rw [hm] at h1
    change a i * (anFun_ℂ ep hD (extBaseSectionC ep D (s i).val)).1 τ *
        ((evHol_O ep (rest i)).1 τ * (evHol_O ep (Denom_i i)).1 τ) =
      a i * ((evHol_O ep (rest i)).1 τ * (evHol_O ep (Num_i i)).1 τ)
    linear_combination (a i * (evHol_O ep (rest i)).1 τ) * h1
  · have hgal_i (i : Fin n) :
        anFun_ℂ ep hD (extBaseSectionC ep D (galLExtSec ep D σ_ext (s i)).val) *
            evHol_O ep (σPoly ep σ_ext (Denom_i i)) =
          evHol_O ep (σPoly ep σ_ext (Num_i i)) := by
      let s' : LExtSec ep D := galLExtSec ep D σ_ext (s i)
      obtain ⟨_, Denom', Num', _, _, hQ'_ne, hq', heq'⟩ := exists_homog_ratio_of_sO ep hD s'
      have hq_σ : (qOExt ep D s'.val).1 * evQ_O ep (σPoly ep σ_ext (Denom_i i)) =
          evQ_O ep (σPoly ep σ_ext (Num_i i)) := by
        have h1 := congrArg (TateCuspData.mapFormalQSeries (ringOfIntegersAlgEquiv σ_ext).toRingHom) (hq_i i)
        have hqgal : TateCuspData.mapFormalQSeries (ringOfIntegersAlgEquiv σ_ext).toRingHom
            (qOExt ep D (s i).val).1 = (qOExt ep D s'.val).1 :=
          (congrArg (fun x : Q0_ext ep ↦ x.1) (qOExt_galL ep D σ_ext (s i).val)).symm
        rw [map_mul, hqgal, evQ_O_σPoly, evQ_O_σPoly] at h1; exact h1
      have hcross_q : evQ_O ep (σPoly ep σ_ext (Num_i i)) * evQ_O ep Denom' =
          evQ_O ep (σPoly ep σ_ext (Denom_i i)) * evQ_O ep Num' := by
        calc evQ_O ep (σPoly ep σ_ext (Num_i i)) * evQ_O ep Denom'
            = ((qOExt ep D s'.val).1 * evQ_O ep (σPoly ep σ_ext (Denom_i i))) * evQ_O ep Denom' := by rw [hq_σ]
          _ = evQ_O ep (σPoly ep σ_ext (Denom_i i)) * ((qOExt ep D s'.val).1 * evQ_O ep Denom') := by ring
          _ = evQ_O ep (σPoly ep σ_ext (Denom_i i)) * evQ_O ep Num' := by rw [hq']
      have hcross_hol : evHol_O ep (σPoly ep σ_ext (Num_i i)) * evHol_O ep Denom' =
          evHol_O ep (σPoly ep σ_ext (Denom_i i)) * evHol_O ep Num' := by
        ext τ'
        have hL := (isConvergentQSeries_evQ_O ep (σPoly ep σ_ext (Num_i i) * Denom') τ').2
        have hR := (isConvergentQSeries_evQ_O ep (σPoly ep σ_ext (Denom_i i) * Num') τ').2
        rw [map_mul, hcross_q, ← map_mul] at hL
        have hpt := hL.unique hR
        change (evHol_O ep (σPoly ep σ_ext (Num_i i) * Denom')).1 τ' =
          (evHol_O ep (σPoly ep σ_ext (Denom_i i) * Num')).1 τ' at hpt
        simpa only [map_mul] using hpt
      let : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
      apply mul_right_cancel₀ (evHol_O_ne_zero_of_evQ_O_ne_zero ep hQ'_ne)
      calc (anFun_ℂ ep hD (extBaseSectionC ep D s'.val) * evHol_O ep (σPoly ep σ_ext (Denom_i i))) * evHol_O ep Denom'
          = (anFun_ℂ ep hD (extBaseSectionC ep D s'.val) * evHol_O ep Denom') * evHol_O ep (σPoly ep σ_ext (Denom_i i)) := by ring
        _ = evHol_O ep (σPoly ep σ_ext (Denom_i i)) * evHol_O ep Num' := by rw [heq', mul_comm]
        _ = evHol_O ep (σPoly ep σ_ext (Num_i i)) * evHol_O ep Denom' := hcross_hol.symm
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : σPoly ep σ_ext Denom = σPoly ep σ_ext (rest i) * σPoly ep σ_ext (Denom_i i) := by
      have h1 : Denom = rest i * Denom_i i := by
        dsimp only [Denom, rest]; rw [← Finset.mul_prod_erase Finset.univ Denom_i (Finset.mem_univ i), mul_comm]
      rw [h1, map_mul]
    have h1 := congrArg (fun g : HolomorphicHalfSpaceRing F ↦ g.1 τ) (hgal_i i)
    have hm : (anFun_ℂ ep hD (extBaseSectionC ep D (galLExtSec ep D σ_ext (s i)).val) *
          evHol_O ep (σPoly ep σ_ext (Denom_i i))).1 τ =
        (anFun_ℂ ep hD (extBaseSectionC ep D (galLExtSec ep D σ_ext (s i)).val)).1 τ *
          (evHol_O ep (σPoly ep σ_ext (Denom_i i))).1 τ := rfl
    rw [hm] at h1
    rw [hsplit, show σPoly ep σ_ext (Num i) = σPoly ep σ_ext (rest i) * σPoly ep σ_ext (Num_i i) from map_mul _ _ _, map_mul, map_mul]
    change σ_ℂ (a i) * (anFun_ℂ ep hD (extBaseSectionC ep D (galLExtSec ep D σ_ext (s i)).val)).1 τ *
        ((evHol_O ep (σPoly ep σ_ext (rest i))).1 τ * (evHol_O ep (σPoly ep σ_ext (Denom_i i))).1 τ) =
      σ_ℂ (a i) * ((evHol_O ep (σPoly ep σ_ext (rest i))).1 τ * (evHol_O ep (σPoly ep σ_ext (Num_i i))).1 τ)
    linear_combination (σ_ℂ (a i) * (evHol_O ep (σPoly ep σ_ext (rest i))).1 τ) * h1

end ComboClearing

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
