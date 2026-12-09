module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.ClosedAndGenericIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.EvalKerMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.FlatBaseChange
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.PuncturedCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.AugLocBridge
import Lib.HilbertModularForms.Geometry.Engine.AnalyticallyNormalOfGRing
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatFullRank
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.LocCompletionIso
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Complete Local Descent from Complex Cotangent Surjectivity

Given `D : FormalCuspChartData O' toBase` on a normal locally-Noetherian
G-ring `O'`-scheme `Y` with `haug_locus` and a field embedding `φ : FractionRing O' →+* ℂ` under
which the `ℂ`-span of `maximalIdeal (Y.presheaf.stalk D.genericPoint)` covers
`augIdeal ℂ / (augIdeal ℂ) ^ 2`, deduces:
1. `hfrac_closed_of_cotangent_surj`: fraction-field surjectivity for `Ô_{Y, D.c} →+* D.T`.
2. `CompletedStalkHFracBundle`: packages `e_cl : Ô_{Y, D.c} ≃+* D.T`, `he_cl_lift`,
   `e_gen : Ô_{Y, D.genericPoint} ≃+* D.TK`, `he_gen_lift`, `he_gen_O`, `he_gen_const`, and
   (given boundary open `U`) `ι_cl`, `hι_cl`, `ι_gen`, `hι_gen`, and both reflexive pushforward
   equivalences (`completedStalkPushforwardEquivClosed` and `completedStalkPushforwardEquivGeneric`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField Order
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section CompleteLocalDescent

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
  [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}

private lemma genericStalkHom_constHom_mem_range (hnorm : IsNormalScheme Y)
    (D : FormalCuspChartData (F := F) O' toBase) (c : FractionRing O') :
    ∃ q : Y.presheaf.stalk D.genericPoint,
      D.genericStalkHom q = FormalRingQ0Lat.constHom (FractionRing O') c := by
  have _ : IsDomain (Y.presheaf.stalk D.c) := (isNormalScheme_iff_forall_stalk.mp hnorm D.c).1
  obtain ⟨a, b, hb_mem, rfl⟩ := IsFractionRing.div_surjective (A := O') c
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  let 𝔮_η : Ideal (Y.presheaf.stalk D.c) := RingHom.ker D.evalStalkHom
  have _ : 𝔮_η.IsPrime := by change ((⊥ : Ideal O').comap D.evalStalkHom).IsPrime; infer_instance
  have hb_nmem : baseSectionStalkHom D b ∈ 𝔮_η.primeCompl := by
    change D.evalStalkHom (baseSectionStalkHom D b) ≠ 0
    rwa [evalStalkHom_baseSection]
  let q : Y.presheaf.stalk D.genericPoint :=
    D.genericStalkLocalizationEquiv (IsLocalization.mk' (Localization.AtPrime 𝔮_η)
      (baseSectionStalkHom D a) ⟨baseSectionStalkHom D b, hb_nmem⟩)
  refine ⟨q, ?_⟩
  have hgen_base (o : O') :
      D.genericStalkHom (D.genericStalkLocalizationEquiv
          (algebraMap (Y.presheaf.stalk D.c) (Localization.AtPrime 𝔮_η) (baseSectionStalkHom D o))) =
        FormalRingQ0Lat.constHom (FractionRing O') (algebraMap O' (FractionRing O') o) := by
    have hg_base : baseSectionStalkHom D o =
        Y.presheaf.germ D.W D.c D.hc_mem (openBaseRingHom toBase D.W o) := by
      change Y.presheaf.germ ⊤ D.c trivial (toBase.appTop ((Scheme.ΓSpecIso (.of O')).inv o)) =
        Y.presheaf.germ D.W D.c D.hc_mem
          (Y.presheaf.map (homOfLE le_top).op (toBase.appTop ((Scheme.ΓSpecIso (.of O')).inv o)))
      exact (TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE le_top) D.c D.hc_mem _).symm
    rw [hg_base, D.genericStalkLocalizationEquiv_germ, D.genericStalkHom_germ, D.genericChartHom_base]
  have hspec := congrArg (D.genericStalkHom.comp D.genericStalkLocalizationEquiv.toRingHom)
    (IsLocalization.mk'_spec (Localization.AtPrime 𝔮_η) (baseSectionStalkHom D a)
      ⟨baseSectionStalkHom D b, hb_nmem⟩)
  rw [map_mul, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply] at hspec
  change D.genericStalkHom q * D.genericStalkHom (D.genericStalkLocalizationEquiv (algebraMap _ _ _)) =
    D.genericStalkHom (D.genericStalkLocalizationEquiv (algebraMap _ _ _)) at hspec
  rw [hgen_base b, hgen_base a] at hspec
  have hbK0 : algebraMap O' (FractionRing O') b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb_mem
  have hu : IsUnit (FormalRingQ0Lat.constHom (FractionRing O') (algebraMap O' (FractionRing O') b) : D.TK) :=
    (IsUnit.mk0 _ hbK0).map (FormalRingQ0Lat.constHom (FractionRing O') : FractionRing O' →+* D.TK)
  refine hu.mul_right_cancel ?_
  rw [hspec, ← map_mul, div_mul_cancel₀ _ hbK0]

/-- **Stage 1 Main Theorem (`hfrac` from complex cotangent surjectivity):**
For `D : FormalCuspChartData O' toBase` on a normal locally-Noetherian `O'`-scheme with
`hgring_c` and `haug_locus`, if under an embedding `φ : FractionRing O' →+* ℂ` the `ℂ`-span of
`maximalIdeal 𝒪_{Y, D.genericPoint}` spans `augIdeal ℂ / (augIdeal ℂ) ^ 2`, then `hfrac` holds
for `formalRingQ0LatAdicLiftHom D.ψ : Ô_{Y, D.c} →+* D.T`. -/
theorem hfrac_closed_of_cotangent_surj (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] (hnorm : IsNormalScheme Y)
    (D : FormalCuspChartData (F := F) O' toBase)
    [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥)
    (hgring_c : IsGRing (Y.presheaf.stalk D.c))
    (haug_locus :
      let f := formalRingQ0LatAdicLiftHom D.ψ
      let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
      ∀ Q : Ideal D.T, Q.IsPrime → Q.comap f = I_aug.comap f → I_aug ≤ Q)
    (φ : FractionRing O' →+* ℂ)
    (hcot_surj :
      letI : Algebra ℂ (FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL ℂ) :=
        (FormalRingQ0Lat.constHom ℂ).toAlgebra
      (FormalRingQ0Lat.augIdeal ℂ).restrictScalars ℂ ≤
        Submodule.span ℂ
          (((formalRingQ0LatMap D.L D.M_hi D.hL D.U D.hU D.hUL φ).comp D.genericStalkHom) ''
            (maximalIdeal (Y.presheaf.stalk D.genericPoint) : Set _)) ⊔
          ((FormalRingQ0Lat.augIdeal ℂ) ^ 2).restrictScalars ℂ) :
    ∀ s : D.T,
      ∃ a b : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c),
        b ≠ 0 ∧ formalRingQ0LatAdicLiftHom D.ψ b * s = formalRingQ0LatAdicLiftHom D.ψ a := by
  classical
  let R_c := Y.presheaf.stalk D.c
  let R_η := Y.presheaf.stalk D.genericPoint
  let A := AdicCompletion (maximalIdeal R_c) R_c
  let f : A →+* D.T := formalRingQ0LatAdicLiftHom D.ψ
  let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
    (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
  let _ : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
  let I_A := I_aug.comap f
  let A_loc := Localization.AtPrime I_A
  let T_S := Localization (I_A.primeCompl.map f)
  let T_loc := Localization.AtPrime I_aug
  have _ : IsDomain R_c := (isNormalScheme_iff_forall_stalk.mp hnorm D.c).1
  have _ : IsIntegrallyClosed R_c := (isNormalScheme_iff_forall_stalk.mp hnorm D.c).2
  have _ : IsDomain A := (isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing (R := R_c)).1
  have _ : IsNoetherianRing D.T := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O'
  have _ : IsNoetherianRing T_loc := IsLocalization.isNoetherianRing I_aug.primeCompl T_loc inferInstance
  -- Step 1: Linear-algebra descent over `φ : FractionRing O' →+* ℂ` to `D.TK`.
  have hcot_K :
      letI : Algebra (FractionRing O') D.TK := (FormalRingQ0Lat.constHom (FractionRing O')).toAlgebra
      (FormalRingQ0Lat.augIdeal (FractionRing O')).restrictScalars (FractionRing O') ≤
        Submodule.span (FractionRing O') (D.genericStalkHom '' (maximalIdeal R_η : Set R_η)) ⊔
          ((FormalRingQ0Lat.augIdeal (FractionRing O')) ^ 2).restrictScalars (FractionRing O') :=
    augIdeal_le_sup_sq_of_field_extension hg hL_ne φ
      (D.genericStalkHom '' (maximalIdeal R_η : Set R_η))
      (by simpa only [Set.image_image, RingHom.comp_apply] using hcot_surj)
  have hspan_eq :
      letI : Algebra (FractionRing O') D.TK := (FormalRingQ0Lat.constHom (FractionRing O')).toAlgebra
      ∀ y ∈ Submodule.span (FractionRing O') (D.genericStalkHom '' (maximalIdeal R_η : Set R_η)),
        ∃ m ∈ maximalIdeal R_η, D.genericStalkHom m = y := by
    let _ : Algebra (FractionRing O') D.TK := (FormalRingQ0Lat.constHom (FractionRing O')).toAlgebra
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ h => exact h
    | zero => exact ⟨0, Ideal.zero_mem _, map_zero _⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨m₁, hm₁, rfl⟩ := ha; obtain ⟨m₂, hm₂, rfl⟩ := hb
      exact ⟨m₁ + m₂, Ideal.add_mem _ hm₁ hm₂, map_add _ _ _⟩
    | smul c _ _ hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      obtain ⟨q, hq⟩ := genericStalkHom_constHom_mem_range hnorm D c
      exact ⟨q * m, Ideal.mul_mem_left _ q hm, by rw [map_mul, hq]; rfl⟩
  -- Step 2: Obtain the localization bridge `e_T : T_S ≃+* T_loc` and `f_loc : A_loc →+* T_loc`.
  obtain ⟨e_T, g_A, he_T, hfin_loc, hf_max_le, hres_loc, hg_max, hcomp⟩ :=
    localization_at_I_A_data hg hnorm D hL_ne haug_locus
  let f_S : A_loc →+* T_S := IsLocalization.map T_S f I_A.primeCompl.le_comap_map
  let f_loc : A_loc →+* T_loc := e_T.toRingHom.comp f_S
  -- Step 3: Cotangent surjectivity on `f_loc : A_loc →+* T_loc` via `augLocIotaModPowEquiv`.
  have hmax_sup : maximalIdeal T_loc ≤ (maximalIdeal A_loc).map f_loc ⊔ maximalIdeal T_loc ^ 2 := by
    let _ : IsLocalRing D.TK := isLocalRing_formalRingQ0Lat
    let _ : Algebra (FractionRing O') D.TK := (FormalRingQ0Lat.constHom (FractionRing O')).toAlgebra
    intro x hx
    have hx_TK : augLocIota D x ∈ FormalRingQ0Lat.augIdeal (FractionRing O') := by
      have hle := augLocIotaOfDomain_maximalIdeal_pow_le
        (L := D.L) (M_hi := D.M_hi) (hL := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL) O' 1
      have h1 : augLocIota D x ∈ maximalIdeal D.TK ^ 1 :=
        hle (show x ∈ maximalIdeal T_loc ^ 1 by rwa [pow_one])
      rw [pow_one, maximalIdeal_formalRingQ0Lat_field_eq_augIdeal (FractionRing O')] at h1
      exact h1
    obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Submodule.mem_sup.mp (hcot_K hx_TK)
    obtain ⟨m, hm, rfl⟩ := hspan_eq y₁ hy₁
    have hdiff_TK : augLocIota D (x - f_loc (g_A m)) ∈ maximalIdeal D.TK ^ 2 := by
      rw [map_sub, show (augLocIota D) (f_loc (g_A m)) = D.genericStalkHom m from
          RingHom.congr_fun hcomp m,
        ← hy12, add_sub_cancel_left, maximalIdeal_formalRingQ0Lat_field_eq_augIdeal (FractionRing O')]
      exact hy₂
    have hdiff_loc : x - f_loc (g_A m) ∈ maximalIdeal T_loc ^ 2 := by
      have hq : augLocIotaModPowEquiv hg hL_ne O' 2 (Ideal.Quotient.mk _ (x - f_loc (g_A m))) = 0 := by
        change Ideal.Quotient.mk (maximalIdeal D.TK ^ 2) (augLocIota D (x - f_loc (g_A m))) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hdiff_TK
      have hmk0 : Ideal.Quotient.mk (maximalIdeal T_loc ^ 2) (x - f_loc (g_A m)) = 0 :=
        (augLocIotaModPowEquiv hg hL_ne O' 2).injective (hq.trans (map_zero _).symm)
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    have hgm : g_A m ∈ maximalIdeal A_loc := hg_max ▸ Ideal.mem_map_of_mem g_A hm
    rw [show x = f_loc (g_A m) + (x - f_loc (g_A m)) by ring]
    exact Submodule.add_mem_sup (Ideal.mem_map_of_mem f_loc hgm) hdiff_loc
  -- Step 4: Nakayama #1 gives `(maximalIdeal A_loc).map f_loc = maximalIdeal T_loc`.
  have hf_max_eq : (maximalIdeal A_loc).map f_loc = maximalIdeal T_loc := by
    refine le_antisymm hf_max_le ?_
    have hnak : maximalIdeal T_loc ≤
        (maximalIdeal A_loc).map f_loc ⊔ maximalIdeal T_loc • maximalIdeal T_loc := by
      simpa [pow_two, smul_eq_mul] using hmax_sup
    exact Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian (maximalIdeal T_loc))
      (IsLocalRing.ringJacobson_eq_maximalIdeal T_loc).ge hnak
  -- Step 5: Nakayama #2 on finite `A_loc`-module `T_loc` gives `Function.Surjective f_loc`.
  have hf_loc_surj : Function.Surjective f_loc := by
    let _ : Algebra A_loc T_loc := f_loc.toAlgebra
    have _ : Module.Finite A_loc T_loc := hfin_loc
    have htop : (⊤ : Submodule A_loc T_loc) ≤
        LinearMap.range (Algebra.linearMap A_loc T_loc) ⊔
          maximalIdeal A_loc • (⊤ : Submodule A_loc T_loc) := by
      intro y _
      obtain ⟨a, ha⟩ := hres_loc y
      have hmem : y - f_loc a ∈ maximalIdeal A_loc • (⊤ : Submodule A_loc T_loc) := by
        rw [Ideal.smul_top_eq_map]; exact hf_max_eq.symm ▸ ha
      rw [show y = f_loc a + (y - f_loc a) by ring]
      exact Submodule.add_mem_sup ⟨a, rfl⟩ hmem
    have hfg : (⊤ : Submodule A_loc T_loc).FG := Module.Finite.fg_top
    have hrange := Submodule.le_of_le_smul_of_le_jacobson hfg
      (IsLocalRing.ringJacobson_eq_maximalIdeal A_loc).ge htop
    intro y
    exact hrange Submodule.mem_top
  -- Step 6: Transfer surjectivity to `f_S : A_loc →+* T_S` and descend via `hfrac_of_localization_surj`.
  have hf_S_surj : Function.Surjective f_S := fun z ↦ by
    obtain ⟨a, ha⟩ := hf_loc_surj (e_T z)
    exact ⟨a, e_T.injective ha⟩
  have hS_nzd : I_A.primeCompl ≤ A⁰ := fun s hs ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hs (h0 ▸ I_A.zero_mem)
  intro s
  obtain ⟨a, ha⟩ := hf_S_surj (algebraMap D.T T_S s)
  exact hfrac_of_localization_surj f I_A.primeCompl hS_nzd s
    ⟨a, 1, one_ne_zero, by rw [map_one, one_mul]; exact ha.symm⟩

/-- Bundled closed + generic completed-stalk equivalences and compatibilities for a cusp chart `D`. -/
structure CompletedStalkHFracBundle (D : FormalCuspChartData (F := F) O' toBase) where
  e_cl : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) ≃+* D.T
  he_cl_lift : e_cl.toRingHom = formalRingQ0LatAdicLiftHom D.ψ
  e_gen : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.genericPoint))
      (Y.presheaf.stalk D.genericPoint) ≃+* D.TK
  he_gen_lift : e_gen.toRingHom = D.genericAdicLiftHom
  he_gen_O : ∀ r : Y.presheaf.stalk D.genericPoint,
    e_gen (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D.genericPoint))
      (Y.presheaf.stalk D.genericPoint) r) = D.genericStalkHom r
  he_gen_const : ∀ o : O',
    e_gen (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D.genericPoint))
      (Y.presheaf.stalk D.genericPoint)
      (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem (openBaseRingHom toBase D.W o))) =
      FormalRingQ0Lat.constHom (FractionRing O') (algebraMap O' (FractionRing O') o)

/-- Builds `CompletedStalkHFracBundle D` directly from complex cotangent surjectivity. -/
def completedStalkHFracBundle_of_cotangent_surj (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] (hnorm : IsNormalScheme Y)
    (D : FormalCuspChartData (F := F) O' toBase)
    [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥)
    (hgring_c : IsGRing (Y.presheaf.stalk D.c))
    (hgring_η : IsGRing (Y.presheaf.stalk D.genericPoint))
    (hdim_c : ringKrullDim (Y.presheaf.stalk D.c) ≤ (Module.finrank ℚ F : WithBot ℕ∞) + 1)
    (haug_locus :
      let f := formalRingQ0LatAdicLiftHom D.ψ
      let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
      ∀ Q : Ideal D.T, Q.IsPrime → Q.comap f = I_aug.comap f → I_aug ≤ Q)
    (φ : FractionRing O' →+* ℂ)
    (hcot_surj :
      letI : Algebra ℂ (FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL ℂ) :=
        (FormalRingQ0Lat.constHom ℂ).toAlgebra
      (FormalRingQ0Lat.augIdeal ℂ).restrictScalars ℂ ≤
        Submodule.span ℂ
          (((formalRingQ0LatMap D.L D.M_hi D.hL D.U D.hU D.hUL φ).comp D.genericStalkHom) ''
            (maximalIdeal (Y.presheaf.stalk D.genericPoint) : Set _)) ⊔
          ((FormalRingQ0Lat.augIdeal ℂ) ^ 2).restrictScalars ℂ) :
    CompletedStalkHFracBundle D :=
  let hfrac_c := hfrac_closed_of_cotangent_surj hg hnorm D hL_ne hgring_c haug_locus φ hcot_surj
  let e_cl := closedCompletedStalkEquiv hnorm D hgring_c hfrac_c
  let e_gen := genericCompletedStalkEquiv_of_closedEquiv hg hnorm D hL_ne hgring_η hdim_c e_cl
    (fun r ↦ formalRingQ0LatAdicLiftHom_of D.ψ r)
  { e_cl := e_cl
    he_cl_lift := closedCompletedStalkEquiv_toRingHom hnorm D hgring_c hfrac_c
    e_gen := e_gen
    he_gen_lift := RingHom.ext fun _ ↦ rfl
    he_gen_O := fun r ↦ by
      change D.genericAdicLiftHom (AdicCompletion.of _ _ r) = D.genericStalkHom r
      rw [FormalCuspChartData.genericAdicLiftHom, formalRingQ0LatAdicLiftHomOfField,
        formalRingQ0LatAdicLiftHom_of]
    he_gen_const := fun o ↦ by
      change D.genericAdicLiftHom (AdicCompletion.of _ _ _) = _
      rw [FormalCuspChartData.genericAdicLiftHom, formalRingQ0LatAdicLiftHomOfField,
        formalRingQ0LatAdicLiftHom_of, D.genericStalkHom_germ, D.genericChartHom_base] }

lemma CompletedStalkHFracBundle.e_cl_of {D : FormalCuspChartData (F := F) O' toBase}
    (B : CompletedStalkHFracBundle D) (r : Y.presheaf.stalk D.c) :
    B.e_cl (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) r) =
      D.ψ r := by
  change B.e_cl.toRingHom _ = _
  rw [B.he_cl_lift, formalRingQ0LatAdicLiftHom_of]

/-- Bundles the punctured formal spectrum morphisms (`ι_cl`, `hι_cl`, `ι_gen`, `hι_gen`) and both
completed-stalk reflexive pushforward equivalences from `CompletedStalkHFracBundle D`. -/
def CompletedStalkHFracBundle.puncturedClosedMor (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] {D : FormalCuspChartData (F := F) O' toBase}
    [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥) (B : CompletedStalkHFracBundle D)
    (U : Y.Opens) (hbdry_c : ∀ y : Y, y ∉ U → y ⤳ D.c → y = D.c ∨ y = D.genericPoint) :
    (formalPuncturedCusp D.T (FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi)
      (hL_hi := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL) O')).toScheme ⟶ U.toScheme :=
  puncturedCuspMorClosed hg D hL_ne U hbdry_c B.e_cl B.e_cl_of

theorem CompletedStalkHFracBundle.puncturedClosedMor_comp (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] {D : FormalCuspChartData (F := F) O' toBase}
    [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥) (B : CompletedStalkHFracBundle D)
    (U : Y.Opens) (hbdry_c : ∀ y : Y, y ∉ U → y ⤳ D.c → y = D.c ∨ y = D.genericPoint) :
    B.puncturedClosedMor hg hL_ne U hbdry_c ≫ U.ι =
      (formalPuncturedCusp D.T (FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi)
        (hL_hi := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL) O')).ι ≫
        Spec.map (CommRingCat.ofHom (B.e_cl.toRingHom.comp
          (algebraMap (Y.presheaf.stalk D.c)
            (AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c))))) ≫
        Y.fromSpecStalk D.c :=
  puncturedCuspMorClosed_comp hg D hL_ne U hbdry_c B.e_cl B.e_cl_of

def CompletedStalkHFracBundle.puncturedGenericMor [IsLocallyNoetherian Y]
    {D : FormalCuspChartData (F := F) O' toBase} (B : CompletedStalkHFracBundle D)
    (U : Y.Opens) (hbdry_η : ∀ y : Y, y ∉ U → y ⤳ D.genericPoint → y = D.genericPoint) :
    (formalPuncturedCusp D.TK (FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi)
      (hL_hi := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL) (FractionRing O'))).toScheme ⟶
      U.toScheme :=
  puncturedCuspMorGeneric D U hbdry_η B.e_gen

theorem CompletedStalkHFracBundle.puncturedGenericMor_comp [IsLocallyNoetherian Y]
    {D : FormalCuspChartData (F := F) O' toBase} (B : CompletedStalkHFracBundle D)
    (U : Y.Opens) (hbdry_η : ∀ y : Y, y ∉ U → y ⤳ D.genericPoint → y = D.genericPoint) :
    B.puncturedGenericMor U hbdry_η ≫ U.ι =
      (formalPuncturedCusp D.TK (FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi)
        (hL_hi := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL) (FractionRing O'))).ι ≫
        Spec.map (CommRingCat.ofHom (B.e_gen.toRingHom.comp
          (algebraMap (Y.presheaf.stalk D.genericPoint)
            (AdicCompletion (maximalIdeal (Y.presheaf.stalk D.genericPoint))
              (Y.presheaf.stalk D.genericPoint))))) ≫
        Y.fromSpecStalk D.genericPoint :=
  puncturedCuspMorGeneric_comp D U hbdry_η B.e_gen

def CompletedStalkHFracBundle.pushforwardEquivClosed (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] [IsNormalScheme Y] [AlgebraicGeometry.IsIntegral Y]
    {D : FormalCuspChartData (F := F) O' toBase} [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥)
    (B : CompletedStalkHFracBundle D) (U : Y.Opens) (hU_ne : (U : Set Y).Nonempty)
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x)
    (hbdry_c : ∀ y : Y, y ∉ U → y ⤳ D.c → y = D.c ∨ y = D.genericPoint)
    (ℱ : InvertibleSheaf U.toScheme) (hc_nU : D.c ∉ U) [IsGRing (Y.presheaf.stalk D.c)] :
    let ι_c := B.puncturedClosedMor hg hL_ne U hbdry_c
    letI : Module D.T (AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c))
        (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk D.c)) :=
      Module.compHom _ B.e_cl.symm.toRingHom
    letI : (formalPuncturedCusp D.T (FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi)
        (hL_hi := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL) O')).toScheme.Over (Spec (.of D.T)) :=
      ⟨(formalPuncturedCusp _ _).ι⟩
    AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c))
        (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk D.c) ≃ₗ[D.T]
      Γ(((InvertibleSheaf.pullback ι_c).obj ℱ).obj, ⊤) :=
  completedStalkPushforwardEquivClosed hg D hL_ne U hU_ne hcodim hbdry_c ℱ hc_nU B.e_cl B.e_cl_of

def CompletedStalkHFracBundle.pushforwardEquivGeneric (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] [IsNormalScheme Y] [AlgebraicGeometry.IsIntegral Y]
    {D : FormalCuspChartData (F := F) O' toBase} [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥)
    (B : CompletedStalkHFracBundle D) (U : Y.Opens) (hU_ne : (U : Set Y).Nonempty)
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x)
    (hbdry_η : ∀ y : Y, y ∉ U → y ⤳ D.genericPoint → y = D.genericPoint)
    (ℱ : InvertibleSheaf U.toScheme) (hη_nU : D.genericPoint ∉ U)
    [IsGRing (Y.presheaf.stalk D.genericPoint)] :
    let ι_η := B.puncturedGenericMor U hbdry_η
    letI : Module D.TK (AdicCompletion (maximalIdeal (Y.presheaf.stalk D.genericPoint))
        (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk D.genericPoint)) :=
      Module.compHom _ B.e_gen.symm.toRingHom
    letI : (formalPuncturedCusp D.TK (FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi)
        (hL_hi := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL) (FractionRing O'))).toScheme.Over
          (Spec (.of D.TK)) :=
      ⟨(formalPuncturedCusp _ _).ι⟩
    AdicCompletion (maximalIdeal (Y.presheaf.stalk D.genericPoint))
        (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk D.genericPoint) ≃ₗ[D.TK]
      Γ(((InvertibleSheaf.pullback ι_η).obj ℱ).obj, ⊤) :=
  completedStalkPushforwardEquivGeneric hg D hL_ne U hU_ne hcodim hbdry_η ℱ hη_nU B.e_gen

end CompleteLocalDescent

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
