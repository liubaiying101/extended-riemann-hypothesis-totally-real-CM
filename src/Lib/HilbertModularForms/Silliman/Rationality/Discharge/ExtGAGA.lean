module

public import Lib.HilbertModularForms.Geometry.Crystalline.ProperCohomologyFinite
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartInj
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtDivisorWitness
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtRationalCompat
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtRationalEval
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.CuspAndGen
public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupGAGAEngine
public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupInterface
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SubgroupKoecher
import Lib.HilbertModularForms.Silliman.Rationality.SubgroupModularRing
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex Subgroup GAGA and Flat Base Change for `C0_ext` (`ExtGAGA`)

1. Instantiates `S3SubgroupModelData pkg.Γ₀ (extIndexInOne ep * d * W₀)` on `(Y0ℂ, L0ℂ^{⊗ D})`
   (`extSubgroupModelData`) and deduces `HasSubpolyGrowth pkg.Γ₀` (`hasSubpolyGrowth_pkg_Γ₀`) and
   the complex GAGA isomorphism `Γ(L0ℂ^{⊗ D}, ⊤) ≃ₗ[ℂ] ClassicalSubgroupForms pkg.Γ₀ (D * W₀)`
   (`exists_extGAGA_equiv`).
2. Proves `Module.Finite (O_ext ep) Γ(L0Ext_O^{⊗ D}, ⊤)` via properness of `sY0Ext` and builds the
   `ℂ`-linear flat base-change equivalence
   `ℂ ⊗[K_ext ep] (K_ext ep ⊗[O_ext ep] Γ(L0Ext_O^{⊗ D}, ⊤)) ≃ₗ[ℂ] Γ(L0ℂ^{⊗ D}, ⊤)`
   (`extBaseChangeSectionsEquiv`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain Limits MonoidalCategory
  NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Crystalline
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section SubgroupGAGAAndBaseChange

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

lemma pkg_f_basis_mem_Γ₀ (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl)
    (pkg : ExtSheetPackage ep) (i : Fin (Fintype.card (InfinitePlace F))) :
    pkg.f_basis i * pkg.f₀ ^ (extIndexInOne ep - 1) ∈ classicalSubgroupSubmodule pkg.Γ₀
      (((extIndexInOne ep * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ)) := by
  have hfi : (pkg.Γ₀.subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex :=
    have : ((extThetaLevelGroup ep).subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex :=
      finiteIndex_extThetaLevelGroup_in_one ep
    Subgroup.finiteIndex_of_le (H := (extThetaLevelGroup ep).subgroupOf (GammaPrincipal P 1 cl))
      fun _ h ↦ Subgroup.mem_subgroupOf.mpr (pkg.hΓ₁Γ₀ (Subgroup.mem_subgroupOf.mp h))
  refine koecher_mem_classicalSubgroupForms_of_finiteIndex hF P cl pkg.hΓ₀G hfi
    (pkg.f_basis i * pkg.f₀ ^ (extIndexInOne ep - 1)).2 fun γ hγ ↦ ?_
  obtain ⟨c_γ, hc_pow, hf0_sl, hfb_sl, -⟩ := exists_slash_const_of_mem_Γ₀ hF ep pkg hγ
  have he1 : 1 ≤ extIndexInOne ep := extIndexInOne_pos ep
  let w0 : ℤ := ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)
  have hwt : (((extIndexInOne ep * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ)) =
      w0 + (((extIndexInOne ep - 1 : ℕ) : ℤ) * w0) := by
    dsimp only [w0]; push_cast
    rw [show (extIndexInOne ep : ℤ) = 1 + ((extIndexInOne ep - 1 : ℕ) : ℤ) by omega]; ring
  rw [hwt]
  change slash (w0 + ↑(extIndexInOne ep - 1) * w0) γ
      (fun τ ↦ (pkg.f_basis i).1 τ * pkg.f₀.1 τ ^ (extIndexInOne ep - 1)) = _
  rw [slash_add_weight]
  ext τ
  have h1 := hfb_sl i τ
  have h2 : slash (↑(extIndexInOne ep - 1) * w0) γ (fun z ↦ pkg.f₀.1 z ^ (extIndexInOne ep - 1)) τ =
      c_γ ^ (extIndexInOne ep - 1) * pkg.f₀.1 τ ^ (extIndexInOne ep - 1) := by
    rw [slash_pow]
    exact (congrArg (· ^ (extIndexInOne ep - 1)) (hf0_sl τ)).trans (mul_pow _ _ _)
  change slash w0 γ (pkg.f_basis i).1 τ *
      slash (↑(extIndexInOne ep - 1) * w0) γ (fun z ↦ pkg.f₀.1 z ^ (extIndexInOne ep - 1)) τ =
    (pkg.f_basis i).1 τ * pkg.f₀.1 τ ^ (extIndexInOne ep - 1)
  rw [h1, h2]
  calc (c_γ * (pkg.f_basis i).1 τ) * (c_γ ^ (extIndexInOne ep - 1) * pkg.f₀.1 τ ^ (extIndexInOne ep - 1))
      = (c_γ * c_γ ^ (extIndexInOne ep - 1)) * ((pkg.f_basis i).1 τ * pkg.f₀.1 τ ^ (extIndexInOne ep - 1)) := by
        ring
    _ = _ := by rw [← pow_succ', Nat.sub_add_cancel he1, hc_pow, one_mul]

/-- Subgroup GAGA model `S3SubgroupModelData pkg.Γ₀ (extIndexInOne ep * d * W₀)` on `(Y0ℂ, L0ℂ^{⊗ D})`. -/
def extSubgroupModelData (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl)
    (pkg : ExtSheetPackage ep) {d : ℕ} (hd : 0 < d) :
    S3SubgroupModelData pkg.Γ₀ (((extIndexInOne ep * d * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ)) :=
  let D := extIndexInOne ep * d
  let hD : 0 < D := mul_pos (extIndexInOne_pos ep) hd
  let j₀ : ExtNonemptyIdx ep := ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩
  let w0 := 2 * 2 ^ Module.finrank ℚ F
  let f0_M := pkg.f₀ ^ extIndexInOne ep
  let f_basis_M := fun i ↦ pkg.f_basis i * pkg.f₀ ^ (extIndexInOne ep - 1)
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  letI : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
  { Y := Y0ℂ (C_ext_O ep)
    instIntegralY := isIntegral_Y0ℂ_ext ep
    ℒ := TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D
    instModΓ := Scheme.Modules.sectionsBaseModule ℂ
      (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj ⊤
    an := an_ext hF ep pkg hd
    an_injective := an_ext_injective hF ep pkg hd
    w := extIndexInOne ep * w0
    hw := mul_pos (extIndexInOne_pos ep) (by positivity)
    f₀ := f0_M
    hf₀_mem := pkg_f0_pow_mem_Γ₀ hF ep pkg
    hf₀_ne := pow_ne_zero _ pkg.hf₀_ne
    f_basis := f_basis_M
    hf_basis_mem := pkg_f_basis_mem_Γ₀ hF ep pkg
    r_shift := d + 1
    hr_shift_pos := Nat.succ_pos d
    h_shift := f0_M
    hh_shift_mem := by
      have hwt : (((d + 1) * (extIndexInOne ep * w0) : ℕ) : ℤ) -
          (((extIndexInOne ep * d * w0 : ℕ) : ℤ)) =
          (((extIndexInOne ep * w0 : ℕ) : ℤ)) := by push_cast; ring
      rw [hwt]; exact pkg_f0_pow_mem_Γ₀ hF ep pkg
    hh_shift_ne := pow_ne_zero _ pkg.hf₀_ne
    U₀ := W_ℂ ep j₀.1
    e₀ := t_ℂ ep hD j₀
    hU₀ := dense_W_ℂ_zero ep
    ι := ExtNonemptyIdx ep
    U := fun j ↦ W_ℂ ep j.1
    hU_cover := isOpenCover_W_ℂ_nonempty ep
    t := fun j ↦ t_ℂ ep hD j
    instAlgU := fun j ↦ y0CAlgebra ep (W_ℂ ep j.1)
    hNoeth := fun j ↦ isNoetherianRing_W_ℂ ep j.1
    hIC := fun j ↦ have := j.2; isIntegrallyClosed_W_ℂ ep j.1
    V_chart := fun j ↦ V_chart ep j.1
    hV_open := fun j ↦ isOpen_V_chart ep j.1
    hV_sub := fun j ↦ V_chart_subset_halfSpaceSet ep j.1
    evChart := fun j ↦ evChart_ext ep j
    hevChart_loc := fun j x hx z₀ hz₀ ε hε ↦ hevChart_loc_ext ep j x hx z₀ hz₀ ε hε
    hevChart_divisor := fun j P' _ hht t_el ht ↦ hevChart_divisor_ext hF ep j P' hht t_el ht
    e := pkg.e_deg
    he_pos := pkg.he_pos
    R := pkg.R
    hR_monic := pkg.hR_monic
    hR_deg := pkg.hR_deg
    hR_sep := pkg.hR_irred.separable
    B_bad := monicDiscriminant pkg.R pkg.e_deg * pkg.B_all
    hB_bad := pkg.hlifts.1
    xAlg := xAlg_ext ep pkg
    αAlg := αAlg_ext ep pkg
    hx_algIndep := by
      let : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
      let A := HolomorphicHalfSpaceRing F; let K := FractionRing A
      have hrat (k : Fin (Fintype.card (InfinitePlace F))) :
          algebraMap A K (f_basis_M k) / algebraMap A K f0_M =
            algebraMap A K (pkg.f_basis k) / algebraMap A K pkg.f₀ := by
        have hf0_ne : algebraMap A K pkg.f₀ ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr pkg.hf₀_ne
        have hf0M_ne : algebraMap A K f0_M ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (pow_ne_zero _ pkg.hf₀_ne)
        rw [div_eq_div_iff hf0M_ne hf0_ne]; dsimp only [f_basis_M, f0_M]; rw [map_mul, map_pow, map_pow]
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (extIndexInOne_pos ep)]
      have hev : MvPolynomial.eval₂Hom (algebraMap ℂ K) (fun k ↦ algebraMap A K (f_basis_M k) / algebraMap A K f0_M) =
          MvPolynomial.eval₂Hom (algebraMap ℂ K) (fun k ↦ algebraMap A K (pkg.f_basis k) / algebraMap A K pkg.f₀) := by
        congr 1; exact funext hrat
      rw [hev]; exact pkg.hx_indep
    αSheet := pkg.hlifts.2.choose
    τSheet := pkg.hlifts.2.choose_spec.choose
    hSheet_split := pkg.hlifts.2.choose_spec.choose_spec.1
    hSheet_x := fun x hx j k ↦ by
      obtain ⟨hf0, hfk, -⟩ := pkg.hlifts.2.choose_spec.choose_spec.2.1 x hx j k
      refine ⟨pow_ne_zero _ hf0, ?_⟩
      change (pkg.f_basis k).1 _ * pkg.f₀.1 _ ^ (extIndexInOne ep - 1) =
        x k * pkg.f₀.1 _ ^ extIndexInOne ep
      rw [hfk, mul_assoc, ← pow_succ', Nat.sub_add_cancel (extIndexInOne_pos ep)]
    hSheet_local := pkg.hlifts.2.choose_spec.choose_spec.2.2
    rational_compat := rational_compat_ext hF ep pkg hd }

theorem hasSubpolyGrowth_pkg_Γ₀ (ep : ExtParams P 𝔫 cl) (pkg : ExtSheetPackage ep) :
    HasSubpolyGrowth pkg.Γ₀ :=
  (hasSubpolyGrowth_extThetaLevelGroup ep).anti fun _ h ↦ pkg.hΓ₁Γ₀ h

theorem exists_extGAGA_equiv (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl)
    (pkg : ExtSheetPackage ep) {d : ℕ} (hd : 0 < d) :
    letI : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
    letI : Module ℂ Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) (extIndexInOne ep * d)).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule ℂ
        (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) (extIndexInOne ep * d)).obj ⊤
    ∃ e : Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) (extIndexInOne ep * d)).obj, ⊤) ≃ₗ[ℂ]
        ClassicalSubgroupForms pkg.Γ₀ (((extIndexInOne ep * d * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ)),
      ∀ s, e s = an_ext hF ep pkg hd s :=
  exists_subgroupGAGA_equiv (hasSubpolyGrowth_pkg_Γ₀ ep pkg) (extSubgroupModelData hF ep pkg hd)

private lemma finite_globalSections_base_ext (R : Type) [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{0}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (L : X.Modules) [L.IsQuasicoherent] [L.IsFiniteType] :
    @Module.Finite R Γ(L, ⊤) _ _ (Scheme.Modules.globalSectionsBaseModule R X L) := by
  have _ : Module.Finite R (Scheme.Modules.Cohomology L 0) :=
    finite_cohomology_of_isProper R L 0
  exact Module.Finite.equiv (Scheme.Modules.cohomologyZeroBaseLinearEquiv R X L)

/-- Global sections of `L0Ext_O^{⊗ D}` form a finitely generated `O_ext ep`-module. -/
theorem finite_globalSections_L0Ext (ep : ExtParams P 𝔫 cl) (D : ℕ) :
    letI : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
    letI : Module (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) D).obj ⊤
    Module.Finite (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤) := by
  let _ : TauCeti.Ring.IsUniversallyJapanese (O_ext ep) := isUniversallyJapanese_O_ext ep
  let _ : IsNoetherianRing (O_ext ep) := Algebra.FiniteType.isNoetherianRing ℤ (O_ext ep)
  let _ : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
  have _ : IsProper (Y0Ext_O ep ↘ Spec (.of (O_ext ep))) := isProper_sY0Ext (C_ext_O ep)
  let M_O := (TauCeti.tensorPow (L0Ext_O ep) D).obj
  have hfin0 := finite_globalSections_base_ext (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) D).obj
  obtain ⟨S, hS⟩ := hfin0.fg_top
  let _ : Module (O_ext ep) Γ(M_O, ⊤) := Scheme.Modules.sectionsBaseModule (O_ext ep) M_O ⊤
  refine ⟨⟨S, Submodule.eq_top_iff'.mpr fun x ↦ ?_⟩⟩
  have hx := (@Submodule.eq_top_iff' (O_ext ep) Γ(M_O, ⊤) _ _
    (Scheme.Modules.globalSectionsBaseModule (O_ext ep) (Y0Ext_O ep) M_O) _).mp hS x
  obtain ⟨f, hf_supp, hf⟩ := (@Submodule.mem_span_finset (O_ext ep) Γ(M_O, ⊤) _ _
    (Scheme.Modules.globalSectionsBaseModule (O_ext ep) (Y0Ext_O ep) M_O) S x).mp hx
  refine Submodule.mem_span_finset.mpr ⟨f, hf_supp, ?_⟩
  have hsmul (r : O_ext ep) (s : Γ(M_O, ⊤)) : @HSMul.hSMul (O_ext ep) Γ(M_O, ⊤) Γ(M_O, ⊤)
      (@instHSMul _ _ (Scheme.Modules.globalSectionsBaseModule (O_ext ep) (Y0Ext_O ep) M_O).toSMul) r s = r • s := by
    rw [Scheme.Modules.base_smul_globalSections]
    change (Scheme.Modules.baseRingToGlobalSections (O_ext ep) (Y0Ext_O ep) r) • s =
      (((Y0Ext_O ep).baseRingToStructurePresheaf (O_ext ep)).app (op ⊤)).hom r • s
    rw [Scheme.baseRingToStructurePresheaf_app_top]; rfl
  simp_rw [hsmul] at hf; exact hf

lemma isBaseChange_Y0Ext (ep : ExtParams P 𝔫 cl) (D : ℕ) :
    letI : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
    letI : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
    let M_O := (TauCeti.tensorPow (L0Ext_O ep) D).obj
    letI : Algebra (O_ext ep) Γ(Y0Ext_O ep, ⊤) :=
      (((Y0Ext_O ep).baseRingToStructurePresheaf (O_ext ep)).app (op ⊤)).hom.toAlgebra
    letI : Algebra ℂ Γ(Y0ℂ (C_ext_O ep), pY0ℂ ep ⁻¹ᵁ ⊤) :=
      (((Y0ℂ (C_ext_O ep)).baseRingToStructurePresheaf ℂ).app (op (pY0ℂ ep ⁻¹ᵁ ⊤))).hom.toAlgebra
    letI : Module (O_ext ep) Γ(M_O, ⊤) := Scheme.Modules.sectionsBaseModule (O_ext ep) M_O ⊤
    letI : Module ℂ Γ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O, pY0ℂ ep ⁻¹ᵁ ⊤) :=
      Scheme.Modules.sectionsBaseModule ℂ ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O) (pY0ℂ ep ⁻¹ᵁ ⊤)
    letI : Module (O_ext ep) Γ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O, pY0ℂ ep ⁻¹ᵁ ⊤) :=
      Module.compHom _ (algebraMap (O_ext ep) ℂ)
    letI : IsScalarTower (O_ext ep) ℂ Γ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O, pY0ℂ ep ⁻¹ᵁ ⊤) :=
      .of_algebraMap_smul fun _ _ ↦ rfl
    letI : IsScalarTower (O_ext ep) Γ(Y0Ext_O ep, ⊤) Γ(M_O, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
    letI : IsScalarTower ℂ Γ(Y0ℂ (C_ext_O ep), pY0ℂ ep ⁻¹ᵁ ⊤)
        Γ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O, pY0ℂ ep ⁻¹ᵁ ⊤) :=
      .of_algebraMap_smul fun _ _ ↦ rfl
    IsBaseChange ℂ ((pY0ℂ ep).pullbackSectionsBaseLinear (R := O_ext ep) (S := ℂ) M_O ⊤
      (IsPullback.of_hasPullback (sY0Ext (C_ext_O ep))
        (Spec.map (CommRingCat.ofHom (ιO_ext ep)))).toCommSq) := by
  let : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
  let : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
  let : Algebra (K_ext ep) ℂ := (ιK_ext ep).toAlgebra
  have : IsScalarTower (O_ext ep) (K_ext ep) ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Flat (O_ext ep) (K_ext ep) := IsLocalization.flat (K_ext ep) (O_ext ep)⁰
  have : Module.Flat (K_ext ep) ℂ := inferInstance
  have : Module.Flat (O_ext ep) ℂ := Module.Flat.trans (O_ext ep) (K_ext ep) ℂ
  have hqc : (TauCeti.tensorPow (L0Ext_O ep) D).obj.IsQuasicoherent := inferInstance
  let M_O := (TauCeti.tensorPow (L0Ext_O ep) D).obj; have : M_O.IsQuasicoherent := hqc
  let : Algebra (O_ext ep) Γ(Y0Ext_O ep, ⊤) := (((Y0Ext_O ep).baseRingToStructurePresheaf (O_ext ep)).app (op ⊤)).hom.toAlgebra
  let : Algebra ℂ Γ(Y0ℂ (C_ext_O ep), pY0ℂ ep ⁻¹ᵁ ⊤) := (((Y0ℂ (C_ext_O ep)).baseRingToStructurePresheaf ℂ).app (op (pY0ℂ ep ⁻¹ᵁ ⊤))).hom.toAlgebra
  let : Module (O_ext ep) Γ(M_O, ⊤) := Scheme.Modules.sectionsBaseModule (O_ext ep) M_O ⊤
  let : Module ℂ Γ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O, pY0ℂ ep ⁻¹ᵁ ⊤) := Scheme.Modules.sectionsBaseModule ℂ _ _
  let : Module (O_ext ep) Γ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O, pY0ℂ ep ⁻¹ᵁ ⊤) := Module.compHom _ (algebraMap (O_ext ep) ℂ)
  have : IsScalarTower (O_ext ep) ℂ Γ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O, pY0ℂ ep ⁻¹ᵁ ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower (O_ext ep) Γ(Y0Ext_O ep, ⊤) Γ(M_O, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower ℂ Γ(Y0ℂ (C_ext_O ep), pY0ℂ ep ⁻¹ᵁ ⊤) Γ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O, pY0ℂ ep ⁻¹ᵁ ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : TauCeti.Ring.IsUniversallyJapanese (O_ext ep) := isUniversallyJapanese_O_ext ep
  have : IsProper (sY0Ext (C_ext_O ep)) := isProper_sY0Ext (C_ext_O ep)
  have hc_univ : IsCompact (Set.univ : Set (Y0Ext_O ep)) := by
    simpa using QuasiCompact.isCompact_preimage (f := sY0Ext (C_ext_O ep)) Set.univ isOpen_univ isCompact_univ
  have : CompactSpace (Y0Ext_O ep) := ⟨hc_univ⟩
  have : QuasiSeparatedSpace (Y0Ext_O ep) := quasiSeparatedSpace_of_quasiSeparated (sY0Ext (C_ext_O ep))
  exact (pY0ℂ ep).isBaseChange_pullbackSections_of_isQuasiSeparated (R := O_ext ep) (S := ℂ)
    (M := (TauCeti.tensorPow (L0Ext_O ep) D).obj) (U := ⊤)
    (IsPullback.of_hasPullback (sY0Ext (C_ext_O ep)) (Spec.map (CommRingCat.ofHom (ιO_ext ep))))
    isCompact_univ isQuasiSeparated_univ

def extPullbackSectionsIso (ep : ExtParams P 𝔫 cl) (D : ℕ) :
    letI : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
    letI : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
    let M_O := (TauCeti.tensorPow (L0Ext_O ep) D).obj
    let M_C := (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj
    letI : Module ℂ Γ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O, pY0ℂ ep ⁻¹ᵁ ⊤) :=
      Scheme.Modules.sectionsBaseModule ℂ ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O) (pY0ℂ ep ⁻¹ᵁ ⊤)
    letI : Module ℂ Γ(M_C, ⊤) := Scheme.Modules.sectionsBaseModule ℂ M_C ⊤
    Γ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O, pY0ℂ ep ⁻¹ᵁ ⊤) ≃ₗ[ℂ] Γ(M_C, ⊤) :=
  letI : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
  letI : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
  let M_O := (TauCeti.tensorPow (L0Ext_O ep) D).obj
  let M_C := (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj
  letI : Module ℂ Γ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O, pY0ℂ ep ⁻¹ᵁ ⊤) :=
    Scheme.Modules.sectionsBaseModule ℂ ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O) (pY0ℂ ep ⁻¹ᵁ ⊤)
  letI : Module ℂ Γ(M_C, ⊤) := Scheme.Modules.sectionsBaseModule ℂ M_C ⊤
  let φ₀ := monoidalTensorPowIso (InvertibleSheaf.pullback (pY0ℂ ep)) (L0Ext_O ep) D
  let φ_mod : ((InvertibleSheaf.pullback (pY0ℂ ep)).obj (TauCeti.tensorPow (L0Ext_O ep) D)).obj ≅ M_C :=
    { hom := φ₀.hom.hom, inv := φ₀.inv.hom,
      hom_inv_id := congrArg (·.hom) φ₀.hom_inv_id, inv_hom_id := congrArg (·.hom) φ₀.inv_hom_id }
  let φ : (Scheme.Modules.pullback (pY0ℂ ep)).obj M_O ≅ M_C :=
    eqToIso (InvertibleSheaf.pullback_obj_obj (pY0ℂ ep) (TauCeti.tensorPow (L0Ext_O ep) D)).symm ≪≫ φ_mod
  let heTop : pY0ℂ ep ⁻¹ᵁ ⊤ = ⊤ := Scheme.Hom.preimage_top _
  { toFun s := φ.hom.app ⊤ (((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O).presheaf.map
      (eqToHom heTop.symm).op s)
    invFun s := ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O).presheaf.map (eqToHom heTop).op
      (φ.inv.app ⊤ s)
    left_inv s := by
      dsimp only
      have hcomp : φ.inv.app ⊤ (φ.hom.app ⊤ (((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O).presheaf.map
          (eqToHom heTop.symm).op s)) =
          ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O).presheaf.map (eqToHom heTop.symm).op s := by
        change (φ.hom ≫ φ.inv).app ⊤ _ = _; rw [φ.hom_inv_id]; rfl
      rw [hcomp, ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
        eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]; rfl
    right_inv s := by
      dsimp only
      have hres : ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O).presheaf.map (eqToHom heTop.symm).op
          (((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O).presheaf.map (eqToHom heTop).op
            (φ.inv.app ⊤ s)) = φ.inv.app ⊤ s := by
        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
          eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]; rfl
      rw [hres]; change (φ.inv ≫ φ.hom).app ⊤ s = s; rw [φ.inv_hom_id]; rfl
    map_add' _ _ := by
      rw [map_add (((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O).presheaf.map (eqToHom heTop.symm).op).hom]
      exact (φ.hom.val.app (op ⊤)).hom.map_add _ _
    map_smul' c s := by
      change φ.hom.app ⊤ (((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O).presheaf.map (eqToHom heTop.symm).op
          (((Y0ℂ (C_ext_O ep)).baseRingToStructurePresheaf ℂ).app (op (pY0ℂ ep ⁻¹ᵁ ⊤)) c • s)) =
        ((Y0ℂ (C_ext_O ep)).baseRingToStructurePresheaf ℂ).app (op ⊤) c •
          φ.hom.app ⊤ (((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O).presheaf.map (eqToHom heTop.symm).op s)
      rw [((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O).map_smul]
      refine ((φ.hom.val.app (op ⊤)).hom.map_smul _ _).trans (congrArg (· • _) ?_)
      rw [← ConcreteCategory.comp_apply,
        ← ((Y0ℂ (C_ext_O ep)).baseRingToStructurePresheaf ℂ).naturality (eqToHom heTop.symm).op]; rfl }

/-- Canonical `ℂ`-linear isomorphism `(ℂ ⊗[K] (K ⊗[O] Γ(L0Ext_O^{⊗ D}, ⊤))) ≃ₗ[ℂ] Γ(L0ℂ^{⊗ D}, ⊤)`. -/
def extBaseChangeSectionsEquiv (ep : ExtParams P 𝔫 cl) (D : ℕ) :
    letI : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
    letI : Module (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) D).obj ⊤
    letI : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
    letI : Module ℂ Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule ℂ (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj ⊤
    letI : Algebra (K_ext ep) ℂ := (ιK_ext ep).toAlgebra
    (ℂ ⊗[K_ext ep] (K_ext ep ⊗[O_ext ep] Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤))) ≃ₗ[ℂ]
      Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤) :=
  letI : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
  letI : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
  letI : Algebra (K_ext ep) ℂ := (ιK_ext ep).toAlgebra
  haveI : IsScalarTower (O_ext ep) (K_ext ep) ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let M_O := (TauCeti.tensorPow (L0Ext_O ep) D).obj
  letI : Algebra (O_ext ep) Γ(Y0Ext_O ep, ⊤) := (((Y0Ext_O ep).baseRingToStructurePresheaf (O_ext ep)).app (op ⊤)).hom.toAlgebra
  letI : Algebra ℂ Γ(Y0ℂ (C_ext_O ep), pY0ℂ ep ⁻¹ᵁ ⊤) := (((Y0ℂ (C_ext_O ep)).baseRingToStructurePresheaf ℂ).app (op (pY0ℂ ep ⁻¹ᵁ ⊤))).hom.toAlgebra
  letI : Module (O_ext ep) Γ(M_O, ⊤) := Scheme.Modules.sectionsBaseModule (O_ext ep) M_O ⊤
  letI : Module ℂ Γ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O, pY0ℂ ep ⁻¹ᵁ ⊤) := Scheme.Modules.sectionsBaseModule ℂ _ _
  letI : Module (O_ext ep) Γ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O, pY0ℂ ep ⁻¹ᵁ ⊤) := Module.compHom _ (algebraMap (O_ext ep) ℂ)
  haveI : IsScalarTower (O_ext ep) ℂ Γ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O, pY0ℂ ep ⁻¹ᵁ ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  haveI : IsScalarTower (O_ext ep) Γ(Y0Ext_O ep, ⊤) Γ(M_O, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  haveI : IsScalarTower ℂ Γ(Y0ℂ (C_ext_O ep), pY0ℂ ep ⁻¹ᵁ ⊤) Γ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O, pY0ℂ ep ⁻¹ᵁ ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  letI : Module ℂ Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ _ _
  (AlgebraTensorModule.assoc (O_ext ep) (K_ext ep) ℂ ℂ (K_ext ep) Γ(M_O, ⊤)).symm ≪≫ₗ
    AlgebraTensorModule.congr (AlgebraTensorModule.rid (K_ext ep) ℂ ℂ) (LinearEquiv.refl (O_ext ep) Γ(M_O, ⊤)) ≪≫ₗ
    (isBaseChange_Y0Ext ep D).equiv ≪≫ₗ extPullbackSectionsIso ep D

lemma extBaseChangeSectionsEquiv_tmul (ep : ExtParams P 𝔫 cl) (D : ℕ)
    (c : ℂ) (s : Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤)) :
    letI : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
    letI : Module (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) D).obj ⊤
    letI : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
    letI : Module ℂ Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule ℂ (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj ⊤
    letI : Algebra (K_ext ep) ℂ := (ιK_ext ep).toAlgebra
    extBaseChangeSectionsEquiv ep D (c ⊗ₜ[K_ext ep] ((1 : K_ext ep) ⊗ₜ[O_ext ep] s)) =
      c • ((monoidalTensorPowIso (InvertibleSheaf.pullback (pY0ℂ ep)) (L0Ext_O ep) D).hom.hom.app ⊤
        ((pY0ℂ ep).pullbackSectionsLE (TauCeti.tensorPow (L0Ext_O ep) D).obj ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge s)) := by
  let : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
  let : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
  let : Algebra (K_ext ep) ℂ := (ιK_ext ep).toAlgebra
  have : IsScalarTower (O_ext ep) (K_ext ep) ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let M_O := (TauCeti.tensorPow (L0Ext_O ep) D).obj
  let : Algebra (O_ext ep) Γ(Y0Ext_O ep, ⊤) := (((Y0Ext_O ep).baseRingToStructurePresheaf (O_ext ep)).app (op ⊤)).hom.toAlgebra
  let : Algebra ℂ Γ(Y0ℂ (C_ext_O ep), pY0ℂ ep ⁻¹ᵁ ⊤) := (((Y0ℂ (C_ext_O ep)).baseRingToStructurePresheaf ℂ).app (op (pY0ℂ ep ⁻¹ᵁ ⊤))).hom.toAlgebra
  let : Module (O_ext ep) Γ(M_O, ⊤) := Scheme.Modules.sectionsBaseModule (O_ext ep) M_O ⊤
  let : Module ℂ Γ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O, pY0ℂ ep ⁻¹ᵁ ⊤) := Scheme.Modules.sectionsBaseModule ℂ _ _
  let : Module (O_ext ep) Γ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O, pY0ℂ ep ⁻¹ᵁ ⊤) := Module.compHom _ (algebraMap (O_ext ep) ℂ)
  have : IsScalarTower (O_ext ep) ℂ Γ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O, pY0ℂ ep ⁻¹ᵁ ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower (O_ext ep) Γ(Y0Ext_O ep, ⊤) Γ(M_O, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower ℂ Γ(Y0ℂ (C_ext_O ep), pY0ℂ ep ⁻¹ᵁ ⊤) Γ((Scheme.Modules.pullback (pY0ℂ ep)).obj M_O, pY0ℂ ep ⁻¹ᵁ ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  dsimp only [extBaseChangeSectionsEquiv, LinearEquiv.trans_apply,
    AlgebraTensorModule.assoc_symm_tmul, AlgebraTensorModule.congr_tmul,
    AlgebraTensorModule.rid_tmul, one_smul, LinearEquiv.refl_apply]
  rw [IsBaseChange.equiv_tmul, one_smul]; erw [(extPullbackSectionsIso ep D).map_smul]; congr 1
  erw [Scheme.Hom.pullbackSectionsBaseLinear_apply]; dsimp only [extPullbackSectionsIso, LinearEquiv.coe_mk]
  change (monoidalTensorPowIso (InvertibleSheaf.pullback (pY0ℂ ep)) (L0Ext_O ep) D).hom.hom.app ⊤ _ = _; congr 1
  rw [show (eqToHom (Scheme.Hom.preimage_top (pY0ℂ ep)).symm : ⊤ ⟶ pY0ℂ ep ⁻¹ᵁ ⊤) =
    homOfLE (Scheme.Hom.preimage_top (pY0ℂ ep)).ge from Subsingleton.elim _ _,
    ← Scheme.Hom.pullbackSectionsLE_apply]; rfl

end SubgroupGAGAAndBaseChange

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
