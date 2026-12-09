module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.GammaWhitehead
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.GlobalSubspaceBase
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.QSeriesBridge
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaComplexGalLift
import Lib.HilbertModularForms.Geometry.Engine.RMThetaCosetIdeals
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtPolyWhitehead
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.QSeriesTwists
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# `Aut(ℂ/K_glob)` and `Gal(K_glob/ℚ)` Invariance of `modSubspace` (`ModSubspaceInvariance`)

1. `slash_E21_of_ringEquiv`: transfers `E₂₁(c)` invariance across `σ_ℂ : ℂ ≃+* ℂ` compatible with
   `σ_gal : Gal(K_glob/ℚ)` via `exists_homog_combo_of_sum`, `evE21Q_O_gal`, and `exists_universal_e21_moduli`.
2. `modSubspace_ringEquiv`: full `Gamma P 𝔫 cl` invariance via `GammaWhitehead.slash_eq_of_whitehead_generators`
   and `ofComponents_mem_ModularForms`, yielding `modSubspace_aut` and `modSubspace_gal`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain NumberField NumberField.InfinitePlace Submodule TauCeti
  TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section ModSubspaceInvariance

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma formalQSeriesEmbed_map {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ (M₂ : FractionalIdeal (𝓞 F)⁰ F))
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : FormalQSeries F M₁ R) :
    TateCuspData.mapFormalQSeries φ (formalQSeriesEmbed hM R f) =
      formalQSeriesEmbed hM S (TateCuspData.mapFormalQSeries φ f) := by
  ext ν
  change φ (if h : ν.1 ∈ _ then f.coeff ⟨ν.1, h, ν.2.2⟩ else 0) =
    if h : ν.1 ∈ _ then φ (f.coeff ⟨ν.1, h, ν.2.2⟩) else 0
  split_ifs <;> simp

private lemma slash_add_const_smul (W : ℤ) (γ : GL (Fin 2) F) (a : ℂ)
    (φ : HilbertHalfSpace F → ℂ) :
    slash W γ (fun τ ↦ a * φ τ) = fun τ ↦ a * slash W γ φ τ := by
  ext τ; dsimp only [slash]; ring

private lemma slash_sum_fin {n : ℕ} (W : ℤ) (γ : GL (Fin 2) F)
    (f : Fin n → HilbertHalfSpace F → ℂ) (τ : HilbertHalfSpace F) :
    slash W γ (fun τ' ↦ ∑ i : Fin n, f i τ') τ = ∑ i : Fin n, slash W γ (f i) τ := by
  dsimp only [slash]; rw [Finset.mul_sum]

private lemma σPoly_isHomogeneous {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {cl : NarrowClassGroup F} (ep : ExtParams P 𝔫 cl) (σ_ext : Gal(K_ext ep / ℚ))
    {d : ℕ} (M : MvPolynomial (ExtIndex ep) (O_ext ep))
    (hM : MvPolynomial.IsHomogeneous M d) :
    MvPolynomial.IsHomogeneous (σPoly ep σ_ext M) d := by
  change σPoly ep σ_ext M ∈ MvPolynomial.homogeneousSubmodule (ExtIndex ep) (O_ext ep) d
  nth_rw 1 [M.as_sum]; rw [map_sum]; refine Submodule.sum_mem _ fun s hs ↦ ?_
  have hdeg : (s.sum fun _ k ↦ k) = d := by
    simpa [Finsupp.weight_apply] using hM (MvPolynomial.mem_support_iff.mp hs)
  have hmon : MvPolynomial.monomial s (M.coeff s) =
      MvPolynomial.C (M.coeff s) * ∏ j ∈ s.support, MvPolynomial.X j ^ s j := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
  rw [hmon, map_mul, map_prod]
  have hc : MvPolynomial.IsHomogeneous (σPoly ep σ_ext (MvPolynomial.C (M.coeff s))) 0 := by
    rw [σPoly, MvPolynomial.eval₂Hom_C]; exact MvPolynomial.isHomogeneous_C _ _
  have hp : ∀ s₀ : Finset (ExtIndex ep),
      MvPolynomial.IsHomogeneous (∏ j ∈ s₀, σPoly ep σ_ext (MvPolynomial.X j ^ s j))
        (∑ j ∈ s₀, s j) := by
    intro s₀; induction s₀ using Finset.induction with
    | empty => simp [MvPolynomial.isHomogeneous_one]
    | @insert a t hat ih =>
      rw [Finset.prod_insert hat, Finset.sum_insert hat, map_pow]
      have ha1 : MvPolynomial.IsHomogeneous (σPoly ep σ_ext (MvPolynomial.X a)) 1 := by
        rw [σPoly, MvPolynomial.eval₂Hom_X']
        simpa [zero_add] using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _)
      simpa [one_mul] using (ha1.pow (s a)).mul ih
  have hprod := hp s.support
  rw [show (∑ j ∈ s.support, s j) = d from hdeg] at hprod
  simpa [zero_add] using hc.mul hprod

private lemma slash_homog_combo_eq {n : ℕ} {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {cl : NarrowClassGroup F} (ep : ExtParams P 𝔫 cl) {D degD : ℕ} {W : ℤ}
    (hW : W + ((degD * W0_val F : ℕ) : ℤ) = (((degD + D) * W0_val F : ℕ) : ℤ))
    (φ : HilbertHalfSpace F → ℂ) (b : Fin n → ℂ)
    (Den : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep)))
    (Num : Fin n → MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep)))
    (heq : ∀ τ, φ τ * (evHol_O ep Den).1 τ = ∑ i : Fin n, b i * (evHol_O ep (Num i)).1 τ)
    (d : F) (τ : HilbertHalfSpace F) :
    slash W (E21 d) φ τ * slash ((degD * W0_val F : ℕ) : ℤ) (E21 d) (evHol_O ep Den).1 τ =
      ∑ i : Fin n, b i * slash (((degD + D) * W0_val F : ℕ) : ℤ) (E21 d) (evHol_O ep (Num i)).1 τ := by
  have hsl := congrFun (slash_add_weight W ((degD * W0_val F : ℕ) : ℤ) (E21 d)
    φ (fun τ' ↦ (evHol_O ep Den).1 τ')) τ
  rw [hW, show (fun z ↦ φ z * (evHol_O ep Den).1 z) =
      fun z ↦ ∑ i : Fin n, b i * (evHol_O ep (Num i)).1 z from funext heq] at hsl
  dsimp only [slash] at hsl ⊢
  rw [← hsl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sum_classicalSubgroupForms_apply {Γ : Subgroup (GL (Fin 2) F)} {W : ℤ} {n : ℕ}
    (f : Fin n → ClassicalSubgroupForms Γ W) (τ : HilbertHalfSpace F) :
    (∑ i : Fin n, f i).1 τ = ∑ i : Fin n, (f i).1 τ := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty => simp
  | @insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact congrArg (_ + ·) ih

private lemma compAnRight_sum_val {n : ℕ} (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) (cl : NarrowClassGroup F)
    (a : Fin n → ℂ) (s : Fin n → LExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl))
    (τ : HilbertHalfSpace F) :
    let ep := ep_fn P 𝔫 cl; letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
    (compAnRight hF P 𝔫 hd cl (∑ i : Fin n, a i ⊗ₜ[O_ext ep] s i)).1 τ =
      ∑ i : Fin n, a i * (anFun_ℂ ep (D_cl_pos P 𝔫 hd cl)
        (extBaseSectionC ep (D_cl P 𝔫 d_glob cl) (s i).val)).1 τ := by
  let ep := ep_fn P 𝔫 cl; let : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
  dsimp only; rw [map_sum, sum_classicalSubgroupForms_apply]
  exact Finset.sum_congr rfl fun i _ ↦ congrFun (compAnRight_tmul hF P 𝔫 hd cl (a i) (s i)) τ

private lemma slash_compAnRight_extTheta (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) (cl : NarrowClassGroup F)
    (w : let ep := ep_fn P 𝔫 cl; letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
      ℂ ⊗[O_ext ep] LExtSec ep (D_cl P 𝔫 d_glob cl)) :
    ∀ γ ∈ extThetaLevelGroup (ep_fn P 𝔫 cl),
      slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) γ (compAnRight hF P 𝔫 hd cl w).1 =
        (compAnRight hF P 𝔫 hd cl w).1 := by
  let ep := ep_fn P 𝔫 cl
  let D := D_cl P 𝔫 d_glob cl
  let W := ((d_glob * W_tot P 𝔫 : ℕ) : ℤ)
  let : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
  obtain ⟨n, c, s, rfl⟩ := exists_fin_tmul_w P 𝔫 cl w
  intro γ hγ
  ext τ
  have hval (τ' : HilbertHalfSpace F) :
      (compAnRight hF P 𝔫 hd cl (∑ i : Fin n, c i ⊗ₜ[O_ext ep] s i)).1 τ' =
        ∑ i : Fin n, c i * (anFun_ℂ ep (D_cl_pos P 𝔫 hd cl) (extBaseSectionC ep D (s i).val)).1 τ' :=
    compAnRight_sum_val hF P 𝔫 hd cl c s τ'
  have hsl_i (i : Fin n) :
      slash W γ (anFun_ℂ ep (D_cl_pos P 𝔫 hd cl) (extBaseSectionC ep D (s i).val)).1 =
        (anFun_ℂ ep (D_cl_pos P 𝔫 hd cl) (extBaseSectionC ep D (s i).val)).1 := by
    have hmem := (mem_classicalSubgroupForms_iff.mp
      (anFun_ℂ_mem_extTheta hF ep (D_cl_pos P 𝔫 hd cl) (extBaseSectionC ep D (s i).val))).1 γ hγ
    have hwt : ((D * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ) = W := by
      dsimp only [D, W]; exact congrArg Nat.cast (D_cl_mul_W0 P 𝔫 d_glob cl)
    rwa [hwt] at hmem
  rw [show (compAnRight hF P 𝔫 hd cl (∑ i : Fin n, c i ⊗ₜ[O_ext ep] s i)).1 =
      fun τ' ↦ ∑ i : Fin n, c i * (anFun_ℂ ep (D_cl_pos P 𝔫 hd cl) (extBaseSectionC ep D (s i).val)).1 τ'
    from funext hval, slash_sum_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [slash_add_const_smul, hsl_i i]

theorem slash_E21_of_ringEquiv (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) (cl : NarrowClassGroup F)
    {σ_ℂ : ℂ ≃+* ℂ} {σ_gal : Gal(K_glob P 𝔫 / ℚ)}
    (hcompat : σ_ℂ.toRingHom.comp (ιK_glob P 𝔫) = (ιK_glob P 𝔫).comp σ_gal.toRingHom)
    (w w' : let ep := ep_fn P 𝔫 cl; letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
      ℂ ⊗[O_ext ep] LExtSec ep (D_cl P 𝔫 d_glob cl))
    (hw' : w' = galCancelLeft (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) σ_ℂ (resGal P 𝔫 cl σ_gal)
      (σ_ℂ_ιO_ext hcompat) w)
    (c : F)
    (hφ_inv : ∀ c₁ : ℕ, 0 < c₁ →
      slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (E21 ((c₁ : F) * c))
        (compAnRight hF P 𝔫 hd cl w).1 = (compAnRight hF P 𝔫 hd cl w).1) :
    slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (E21 c) (compAnRight hF P 𝔫 hd cl w').1 =
      (compAnRight hF P 𝔫 hd cl w').1 := by
  let ep := ep_fn P 𝔫 cl
  let D := D_cl P 𝔫 d_glob cl
  let W := ((d_glob * W_tot P 𝔫 : ℕ) : ℤ)
  let σ_ext := resGal P 𝔫 cl σ_gal
  let : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
  obtain ⟨n, a, s, hw⟩ := exists_fin_tmul_w P 𝔫 cl w
  have hw'_sum : w' = ∑ i : Fin n, σ_ℂ (a i) ⊗ₜ[O_ext ep] galLExtSec ep D σ_ext (s i) := by
    rw [hw', hw, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ galCancelLeft_tmul ep D σ_ℂ σ_ext (σ_ℂ_ιO_ext hcompat) (a i) (s i)
  obtain ⟨M₀, M_W, D_mod, hM0, hMW, hD_mod, hEven, h2mD, hMW_D, hM0W_D, hb, ha, hc1, hcross, hD_quad⟩ :=
    exists_universal_e21_moduli ep c
  have hmD_glob : m_glob P 𝔫 ∣ D_mod := dvd_trans (dvd_mul_left _ 2) h2mD
  obtain ⟨c_σ, _, hc_pos, hcop, _, hζσ, hc_mod_all⟩ := exists_cycloChar_coprime hcompat hD_mod hmD_glob
  let : Fintype (NarrowClassGroup F) := Fintype.ofFinite (NarrowClassGroup F)
  have hmD_ext : m_ext ep ∣ D_mod :=
    dvd_trans (Finset.dvd_prod_of_mem (fun x ↦ m_ext (ep_fn P 𝔫 x)) (Finset.mem_univ cl)) hmD_glob
  have hyp : E21ModHyp ep σ_ℂ M₀ M_W D_mod c_σ c :=
    ⟨hD_mod, hEven, hζσ, hcop, hmD_ext, hMW, hMW_D, hM0W_D, hb, ha, hc1, hcross, hD_quad⟩
  obtain ⟨degD, Denom, Num, hDenom_hom, hNum_hom, hDen_σ_ne, heq_τ, heq'_τ⟩ :=
    exists_homog_combo_of_sum ep (D_cl_pos P 𝔫 hd cl) a s σ_ℂ σ_ext
  let φ := (compAnRight hF P 𝔫 hd cl w).1
  let φ' := (compAnRight hF P 𝔫 hd cl w').1
  have hφ_sum (τ : HilbertHalfSpace F) :
      φ τ = ∑ i : Fin n, a i * (anFun_ℂ ep (D_cl_pos P 𝔫 hd cl) (extBaseSectionC ep D (s i).val)).1 τ := by
    dsimp only [φ]; rw [hw]; exact compAnRight_sum_val hF P 𝔫 hd cl a s τ
  have hφ'_sum (τ : HilbertHalfSpace F) :
      φ' τ = ∑ i : Fin n, σ_ℂ (a i) *
        (anFun_ℂ ep (D_cl_pos P 𝔫 hd cl) (extBaseSectionC ep D (galLExtSec ep D σ_ext (s i)).val)).1 τ := by
    dsimp only [φ']; rw [hw'_sum]; exact compAnRight_sum_val hF P 𝔫 hd cl (fun i ↦ σ_ℂ (a i)) _ τ
  obtain ⟨Q_prod, G_prod, hQ_ne, -, hQ_conv, hQG_conv⟩ := exists_Q_prod_of_w hF P 𝔫 hd cl w rfl
  obtain ⟨Q'_prod, G'_prod, -, hG'_ne, hQ'_conv, hQG'_conv⟩ := exists_Q_prod_of_w hF P 𝔫 hd cl w' rfl
  let c₁ : F := (c_σ : F) * c
  have hc1' (m : ℕ) (hm : m ∈ ({1, 4} : Finset ℕ)) :
      (M_W : F) ^ 2 * c₁ * (2 * (m : F) * ep.e)⁻¹ * 1 ∈
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ := by
    rw [show (M_W : F) ^ 2 * c₁ * (2 * (m : F) * ep.e)⁻¹ * 1 =
        (c_σ : 𝓞 F) • ((M_W : F) ^ 2 * c * (2 * (m : F) * ep.e)⁻¹ * 1) by
      rw [Algebra.smul_def]; push_cast [c₁]; ring]
    exact Submodule.smul_mem _ _ (hc1 m hm)
  have hcross' (b) (hb_mem : b ∈ extAllBFam ep) (m : ℕ) (hm : m ∈ ({1, 4} : Finset ℕ)) (r₀ : dualOneZ F) :
      ((r₀ : F) - (m : F) * ep.e * b) * (M_W : F) * c₁ * ((m : F) * ep.e)⁻¹ ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ := by
    rw [show ((r₀ : F) - (m : F) * ep.e * b) * (M_W : F) * c₁ * ((m : F) * ep.e)⁻¹ =
        (c_σ : 𝓞 F) • (((r₀ : F) - (m : F) * ep.e * b) * (M_W : F) * c * ((m : F) * ep.e)⁻¹) by
      rw [Algebra.smul_def]; push_cast [c₁]; ring]
    exact Submodule.smul_mem _ _ (hcross b hb_mem m hm r₀)
  have : Finite (𝓞 F ⧸ Ideal.span {(M₀ : 𝓞 F)}) :=
    finite_idealQuot (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hM0.ne'))
  have : Finite (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)}) :=
    finite_idealQuot (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hMW.ne'))
  have : Finite (dualOneZ F ⧸ dualOneMulSubmod F M_W) := finite_dualOne_quot F hMW
  let _ : Fintype (𝓞 F ⧸ Ideal.span {(M₀ : 𝓞 F)}) := Fintype.ofFinite _
  let _ : Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)}) := Fintype.ofFinite _
  let _ : Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W) := Fintype.ofFinite _
  have hW_D : W = ((D * W0_val F : ℕ) : ℤ) := (congrArg Nat.cast (D_cl_mul_W0 P 𝔫 d_glob cl)).symm
  have hW_sum : W + ((degD * W0_val F : ℕ) : ℤ) = (((degD + D) * W0_val F : ℕ) : ℤ) := by
    rw [hW_D]; push_cast; ring
  have hsl_id (d : F) (hinv_φ : slash W (E21 d) φ = φ) (τ : HilbertHalfSpace F) :
      φ τ * slash ((degD * W0_val F : ℕ) : ℤ) (E21 d) (evHol_O ep Denom).1 τ =
        ∑ i : Fin n, a i * slash (((degD + D) * W0_val F : ℕ) : ℤ) (E21 d) (evHol_O ep (Num i)).1 τ := by
    have h1 := slash_homog_combo_eq ep hW_sum φ a Denom Num
      (fun τ' ↦ by rw [hφ_sum τ']; exact heq_τ τ') d τ
    rwa [hinv_φ] at h1
  let L_E21 := extE21Lattice ep M_W
  let hle := rmExtQLattice_le_extE21Lattice ep M_W
  let emb := formalQSeriesEmbed hle ℂ
  have hconv_den1 := isConvergentQSeries_evE21Q_O_homog ep hM0 hMW c₁ hb ha hc1' hcross' Denom hDenom_hom
  have hconv_num1 := isConvergentQSeries_sum Finset.univ fun (i : Fin n) _ ↦ hasSum_formalQSeries_mul
    (isConvergentQSeries_constHom (M := L_E21) (a i))
    (isConvergentQSeries_evE21Q_O_homog ep hM0 hMW c₁ hb ha hc1' hcross' (Num i) (hNum_hom i))
  have hL1 := hasSum_formalQSeries_mul (isConvergentQSeries_embed hle hQG_conv) hconv_den1
  have hR1 := hasSum_formalQSeries_mul (isConvergentQSeries_embed hle hQ_conv) hconv_num1
  have hser1 : emb (Q_prod * q_compCancel ep D w) * evE21Q_O ep M_W c₁ Denom =
      emb Q_prod * ∑ i : Fin n, FormalQSeries.constHom (a i) * evE21Q_O ep M_W c₁ (Num i) :=
    formalQSeries_eq_of_isConvergentQSeries_eq hL1 fun τ ↦ by
      have h1 := hsl_id c₁ (hφ_inv c_σ hc_pos) τ; dsimp only
      rw [show φ τ * G_prod.1 τ * slash ((degD * W0_val F : ℕ) : ℤ) (E21 c₁) (evHol_O ep Denom).1 τ =
          G_prod.1 τ * (φ τ * slash ((degD * W0_val F : ℕ) : ℤ) (E21 c₁) (evHol_O ep Denom).1 τ) by ring, h1]
      exact hR1 τ
  have hser1_σ := congrArg (TateCuspData.mapFormalQSeries σ_ℂ.toRingHom) hser1
  have hgal_q : TateCuspData.mapFormalQSeries σ_ℂ.toRingHom (q_compCancel ep D w) = q_compCancel ep D w' := by
    rw [hw']; exact (q_compCancel_galCancelLeft ep D σ_ℂ σ_ext (σ_ℂ_ιO_ext hcompat) w).symm
  have hgal_den : TateCuspData.mapFormalQSeries σ_ℂ.toRingHom (evE21Q_O ep M_W c₁ Denom) =
      evE21Q_O ep M_W c (σPoly ep σ_ext Denom) :=
    evE21Q_O_gal ep σ_ext hyp (hc_mod_all cl) (σ_ℂ_ιO_ext hcompat) Denom
  have hgal_num : TateCuspData.mapFormalQSeries σ_ℂ.toRingHom
        (∑ i : Fin n, FormalQSeries.constHom (a i) * evE21Q_O ep M_W c₁ (Num i)) =
      ∑ i : Fin n, FormalQSeries.constHom (σ_ℂ (a i)) * evE21Q_O ep M_W c (σPoly ep σ_ext (Num i)) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, mapFormalQSeries_constHom, evE21Q_O_gal ep σ_ext hyp (hc_mod_all cl) (σ_ℂ_ιO_ext hcompat)]; rfl
  dsimp only [emb] at hser1_σ
  simp only [map_mul, formalQSeriesEmbed_map, hgal_q, hgal_den, hgal_num] at hser1_σ
  have hQ_σ_ne : emb (TateCuspData.mapFormalQSeries σ_ℂ.toRingHom Q_prod) ≠ 0 := fun h0 ↦ hQ_ne <| by
    have h1 := formalQSeriesEmbed_injective hle ℂ (h0.trans (map_zero _).symm)
    ext ν; exact σ_ℂ.injective ((congrArg (fun S : FormalQSeries F (rmExtQLattice ep) ℂ ↦ S.coeff ν) h1).trans (map_zero _).symm)
  let : IsDomain (FormalQSeries F L_E21 ℂ) := isDomain_formalQSeries
  have hser2 : emb (q_compCancel ep D w') * evE21Q_O ep M_W c (σPoly ep σ_ext Denom) =
      ∑ i : Fin n, FormalQSeries.constHom (σ_ℂ (a i)) * evE21Q_O ep M_W c (σPoly ep σ_ext (Num i)) :=
    mul_left_cancel₀ hQ_σ_ne <| by rw [← mul_assoc]; exact hser1_σ
  have hser2' := congrArg (emb Q'_prod * ·) hser2
  have hconv_den2 := isConvergentQSeries_evE21Q_O_homog ep hM0 hMW c hb ha hc1 hcross
    (σPoly ep σ_ext Denom) (σPoly_isHomogeneous ep σ_ext Denom hDenom_hom)
  have hconv_num2 := isConvergentQSeries_sum Finset.univ fun (i : Fin n) _ ↦ hasSum_formalQSeries_mul
    (isConvergentQSeries_constHom (M := L_E21) (σ_ℂ (a i)))
    (isConvergentQSeries_evE21Q_O_homog ep hM0 hMW c hb ha hc1 hcross
      (σPoly ep σ_ext (Num i)) (σPoly_isHomogeneous ep σ_ext (Num i) (hNum_hom i)))
  have hL2 : IsConvergentQSeries
      (emb Q'_prod * (emb (q_compCancel ep D w') * evE21Q_O ep M_W c (σPoly ep σ_ext Denom)))
      (fun τ ↦ (φ' τ * G'_prod.1 τ) *
        slash ((degD * W0_val F : ℕ) : ℤ) (E21 c) (evHol_O ep (σPoly ep σ_ext Denom)).1 τ) := by
    rw [← mul_assoc, ← map_mul emb]
    exact hasSum_formalQSeries_mul (isConvergentQSeries_embed hle hQG'_conv) hconv_den2
  have hR2 := hasSum_formalQSeries_mul (isConvergentQSeries_embed hle hQ'_conv) hconv_num2
  rw [hser2'] at hL2
  have hpt (τ : HilbertHalfSpace F) :
      (φ' τ * G'_prod.1 τ) * slash ((degD * W0_val F : ℕ) : ℤ) (E21 c)
        (evHol_O ep (σPoly ep σ_ext Denom)).1 τ =
      G'_prod.1 τ * ∑ i : Fin n, σ_ℂ (a i) * slash (((degD + D) * W0_val F : ℕ) : ℤ) (E21 c)
        (evHol_O ep (σPoly ep σ_ext (Num i))).1 τ :=
    (hL2 τ).2.unique (hR2 τ).2
  have hsl_rhs (τ : HilbertHalfSpace F) :=
    (slash_homog_combo_eq ep hW_sum φ' (fun i ↦ σ_ℂ (a i))
      (σPoly ep σ_ext Denom) (fun i ↦ σPoly ep σ_ext (Num i))
      (fun τ' ↦ by rw [hφ'_sum τ']; exact heq'_τ τ') c τ).symm
  let S_φ' : HolomorphicHalfSpaceRing F :=
    ⟨slash W (E21 c) φ', (mem_classicalSubgroupForms_iff.mp
      (compAnRight hF P 𝔫 hd cl w').2).2.1.slash W (E21_mem_GL2Plus c)⟩
  let φ'_ring : HolomorphicHalfSpaceRing F :=
    ⟨φ', (mem_classicalSubgroupForms_iff.mp (compAnRight hF P 𝔫 hd cl w').2).2.1⟩
  let S_Den : HolomorphicHalfSpaceRing F :=
    ⟨slash ((degD * W0_val F : ℕ) : ℤ) (E21 c) (evHol_O ep (σPoly ep σ_ext Denom)).1,
      (evHol_O ep (σPoly ep σ_ext Denom)).2.slash _ (E21_mem_GL2Plus c)⟩
  have hSDen_ne : S_Den ≠ 0 := fun h0 ↦ hDen_σ_ne <| by
    have h1 : slash ((degD * W0_val F : ℕ) : ℤ) (E21 c) (evHol_O ep (σPoly ep σ_ext Denom)).1 = 0 :=
      congrArg Subtype.val h0
    ext τ
    have hinv := congrFun (congrArg (slash ((degD * W0_val F : ℕ) : ℤ) (E21 c)⁻¹) h1) τ
    rw [← slash_mul _ (E21_mem_GL2Plus c) (inv_mem (E21_mem_GL2Plus c)), mul_inv_cancel,
      slash_one] at hinv
    exact hinv.trans (by simp [slash])
  let : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  have hring : (G'_prod * S_Den) * φ'_ring = (G'_prod * S_Den) * S_φ' := by
    ext τ
    change (G'_prod.1 τ * S_Den.1 τ) * φ' τ = (G'_prod.1 τ * S_Den.1 τ) * S_φ'.1 τ
    have h1 := hpt τ; rw [hsl_rhs τ] at h1
    change (φ' τ * G'_prod.1 τ) * S_Den.1 τ = G'_prod.1 τ * (S_φ'.1 τ * S_Den.1 τ) at h1
    linear_combination h1
  have hres := (mul_left_cancel₀ (mul_ne_zero hG'_ne hSDen_ne) hring).symm
  exact congrArg Subtype.val hres

theorem modSubspace_ringEquiv (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob)
    {σ_ℂ : ℂ ≃+* ℂ} {σ_gal : Gal(K_glob P 𝔫 / ℚ)}
    (hcompat : σ_ℂ.toRingHom.comp (ιK_glob P 𝔫) = (ιK_glob P 𝔫).comp σ_gal.toRingHom)
    (z z' : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d_glob)
    (hz : z ∈ modSubspace hF P 𝔫 hd)
    (hz' : ∀ cl : NarrowClassGroup F,
      compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl z') =
        galCancelLeft (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) σ_ℂ (resGal P 𝔫 cl σ_gal)
          (σ_ℂ_ιO_ext hcompat)
          (compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl z))) :
    z' ∈ modSubspace hF P 𝔫 hd := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  obtain ⟨f, hf, hf_eq⟩ := hz
  let W := ((d_glob * W_tot P 𝔫 : ℕ) : ℤ)
  let w (cl : NarrowClassGroup F) := compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl z)
  let w' (cl : NarrowClassGroup F) := compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl z')
  let g (cl : NarrowClassGroup F) := (anFullEquiv hF P 𝔫 hd z' cl).1
  have hg_w' (cl : NarrowClassGroup F) : g cl = (compAnRight hF P 𝔫 hd cl (w' cl)).1 :=
    anFullEquiv_eq_anCompEquiv_projExt hF P 𝔫 hd cl z'
  have hcomp_w (cl : NarrowClassGroup F) : (compAnRight hF P 𝔫 hd cl (w cl)).1 = component P cl f :=
    (anFullEquiv_eq_anCompEquiv_projExt hF P 𝔫 hd cl z).symm.trans (hf_eq cl)
  have hγ_inv (cl : NarrowClassGroup F) : ∀ γ ∈ Gamma P 𝔫 cl, slash W γ (g cl) = g cl := by
    rw [hg_w']
    have hγ_w : ∀ γ ∈ Gamma P 𝔫 cl, slash W γ (compAnRight hF P 𝔫 hd cl (w cl)).1 =
        (compAnRight hF P 𝔫 hd cl (w cl)).1 := fun γ hγ ↦ by
      rw [hcomp_w cl]; exact component_slash_eq P hf hγ
    obtain ⟨hF_conv, hq_w⟩ := q_compCancel_eq_embed_fourier hF P 𝔫 hd cl (w cl) hγ_w
    let F_φ : FormalQSeries F (P.t cl) ℂ :=
      ⟨fun μ ↦ fourierCoeff (periodIdeal P cl) (compAnRight hF P 𝔫 hd cl (w cl)).1 μ.1⟩
    have hq_w' : q_compCancel (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) (w' cl) =
        formalQSeriesEmbed (polarization_le_rmExtQLattice (ep_fn P 𝔫 cl)) ℂ
          (TateCuspData.mapFormalQSeries σ_ℂ.toRingHom F_φ) := by
      change q_compCancel (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl)
          (compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl z')) = _
      rw [hz' cl, q_compCancel_galCancelLeft, show compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl z) = w cl from rfl,
        hq_w, formalQSeriesEmbed_map]
    refine slash_eq_of_whitehead_generators P 𝔫 𝔫 cl W (compAnRight hF P 𝔫 hd cl (w' cl)).1
      (slash_compAnRight_extTheta hF P 𝔫 hd cl (w' cl))
      (fun b hb ↦ slash_E12_of_series_eq hF P 𝔫 hd cl σ_ℂ F_φ (w' cl) hq_w' hb)
      (fun c hc ↦ slash_E21_of_ringEquiv hF P 𝔫 hd cl hcompat (w cl) (w' cl) (hz' cl) c
        fun c₁ _ ↦ hγ_w _ (E21_mem_gamma P 𝔫 cl (by
          rw [show (c₁ : F) * c = (c₁ : 𝓞 F) • c by rw [Algebra.smul_def]; simp]
          exact Submodule.smul_mem _ _ hc)))
      (fun u hu ↦ slash_diagU1_of_series_eq hF P 𝔫 hd cl σ_ℂ hF_conv (w' cl) hq_w' hu
        fun τ ↦ by
          have hsl := congrFun (hγ_w (diagU1 u) (diagU1_mem_gamma P 𝔫 cl hu)) τ
          rwa [slash_diagU1_eq W hu] at hsl)
  refine ⟨ofComponents P W 𝔫 g, ofComponents_mem_ModularForms P hγ_inv
      (fun cl ↦ (mem_classicalSubgroupForms_iff.mp (anFullEquiv hF P 𝔫 hd z' cl).2).2.1)
      (fun cl γ hγ ↦ (mem_classicalSubgroupForms_iff.mp (anFullEquiv hF P 𝔫 hd z' cl).2).2.2 γ hγ),
    fun cl ↦ (component_ofComponents P hγ_inv cl).symm⟩

theorem modSubspace_aut (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    ∀ (σ : ℂ ≃ₐ[K_glob P 𝔫] ℂ) (z : ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d_glob),
      z ∈ modSubspace hF P 𝔫 hd → autTensorAction σ z ∈ modSubspace hF P 𝔫 hd := by
  intro σ z hz; let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  exact modSubspace_ringEquiv hF P 𝔫 hd (aut_compat_ιK_glob P 𝔫 σ) z (autTensorAction σ z) hz
    (fun cl ↦ compCancelLeft_autTensorAction P 𝔫 d_glob cl σ z)

theorem modSubspace_gal (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) (σ : Gal(K_glob P 𝔫 / ℚ)) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    ∀ m : MFull P 𝔫 d_glob,
      (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ modSubspace hF P 𝔫 hd →
      (1 : ℂ) ⊗ₜ[K_glob P 𝔫] galLFull_K P 𝔫 d_glob σ m ∈ modSubspace hF P 𝔫 hd := by
  intro m hm; let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  obtain ⟨σ_ℂ, hcompat⟩ := exists_ringEquiv_complex_comp_ιK_glob P 𝔫 σ
  exact modSubspace_ringEquiv hF P 𝔫 hd hcompat _ _ hm
    (fun cl ↦ compCancelLeft_galLFull_one_tmul P 𝔫 d_glob cl hcompat m)

end ModSubspaceInvariance

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
