module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatIso
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.KrullDimension.Integral

/-!
# Finite Completion (`hint`), Krull-Dimension `hinj`, and Formal Tate Moduli Data

1. `isIntegral_adicCompletion_of_finite_quotient` &
   `isIntegral_formalRingQ0LatAdicLiftHom_of_C0`: proves the completed normalization stalk map
   `𝒪̂_{C0, pt₀} →+* 𝒪̂_{M^min_aug, x_cusp}` is integral, reducing `hint` for `ψ` unconditionally
   to `hint_C0` on `C0`.
2. `injective_adicLift_of_isIntegral_of_krullDim_le`: proves `hinj` from `hint` whenever
   `ringKrullDim (𝒪_{M^min_aug, x_cusp}) ≤ ringKrullDim L_ring`.
3. `RMAugCuspTateModuliFrontier`: packages the Tate-moduli compatibility inputs
   (`qExpK`, `hint_C0`, `hinj`, `hfrac`) and assembles:
   - `rmMinCompactAug_cuspChartIsoLat_of_frontier`
   - `rmMinCompactAug_cuspChartIsoLat_padic_of_frontier` (with `hpoly` over `ℤ_[p]`)
   - `rmMinCompactAug_specialFiber_cuspChart_padic_of_frontier` (unconditional over all totally
     real `F`, including `2 ∣ discr F`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section FiniteCompletion

private lemma adicCompletionLiftQuotHom_of {A B : Type} [CommRing A] [CommRing B]
    (I : Ideal A) (J : Ideal B) (f : A →+* B) (hf : I.map f ≤ J) (a : A) :
    adicCompletionLiftQuotHom I J f hf (AdicCompletion.of I A a) = AdicCompletion.of J B (f a) := by
  ext n
  exact adicCompletionLiftQuotHom_val I J f hf (AdicCompletion.of I A a) n a rfl

/-- Over a maximal prime `c` of `A` and lying-over prime `p` of finite `A`-algebra `B`, the
localized quotient `B_p ⧸ 𝔪_{A_c} B_p` is finite over `A_c`. -/
theorem moduleFinite_quotient_localization_of_moduleFinite
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
    (c : Ideal A) [c.IsMaximal] (p : Ideal B) [p.IsPrime] [p.LiesOver c] :
    let R := Localization.AtPrime c
    let S := Localization.AtPrime p
    let φ : R →+* S := Localization.localRingHom c p (algebraMap A B) Ideal.LiesOver.over
    let : Algebra R S := φ.toAlgebra
    Module.Finite R (S ⧸ (maximalIdeal R).map φ) := by
  intro R S φ _
  let : Algebra (A ⧸ c) (B ⧸ c.map (algebraMap A B)) :=
    (Ideal.quotientMap (c.map (algebraMap A B)) (algebraMap A B) Ideal.le_comap_map).toAlgebra
  let Q₀ := B ⧸ c.map (algebraMap A B)
  have : IsScalarTower A (A ⧸ c) Q₀ := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite A Q₀ := Module.Finite.quotient A (c.map (algebraMap A B) : Submodule B B)
  have : Module.Finite (A ⧸ c) Q₀ := Module.Finite.of_restrictScalars_finite A _ _
  have : IsArtinianRing (A ⧸ c) :=
    letI := Ideal.Quotient.field c
    inferInstance
  have : IsArtinianRing Q₀ := IsArtinianRing.of_finite (A ⧸ c) Q₀
  have hAR : IsScalarTower A R S := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A B S]
    change algebraMap B S (algebraMap A B a) = φ (algebraMap A R a)
    exact (Localization.localRingHom_to_map c p (algebraMap A B) Ideal.LiesOver.over a).symm
  have hsurj : Function.Surjective
      ((Ideal.Quotient.mk ((maximalIdeal R).map φ)).comp (algebraMap B S)) := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨b, s⟩, hmk⟩ := IsLocalization.mk'_surjective p.primeCompl y
    dsimp only at hmk
    have hsp : y * algebraMap B S s.1 = algebraMap B S b := by
      have := IsLocalization.mk'_spec (S := S) b s
      rwa [hmk] at this
    let sbar : Q₀ := Ideal.Quotient.mk _ s.1
    let chain : ℕ →o (Ideal Q₀)ᵒᵈ :=
      { toFun n := OrderDual.toDual (Ideal.span {sbar ^ n})
        monotone' m n hmn := by
          change Ideal.span {sbar ^ n} ≤ Ideal.span {sbar ^ m}
          rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
          exact pow_dvd_pow sbar hmn }
    obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition chain
    have hmem : sbar ^ n ∈ Ideal.span {sbar ^ (n + 1)} := by
      have hn' := hn (n + 1) (Nat.le_succ n)
      change Ideal.span {sbar ^ n} = Ideal.span {sbar ^ (n + 1)} at hn'
      rw [← hn']
      exact Ideal.subset_span rfl
    obtain ⟨abar, habar⟩ := Ideal.mem_span_singleton.mp hmem
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective abar
    have hdiff : s.1 ^ n * (1 - a * s.1) ∈ c.map (algebraMap A B) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have h0 : Ideal.Quotient.mk (c.map (algebraMap A B)) (s.1 ^ n) =
          Ideal.Quotient.mk (c.map (algebraMap A B)) (s.1 ^ (n + 1) * a) := habar
      rw [map_mul, map_sub, map_one, map_mul, map_pow]
      have h1 : sbar ^ n - sbar ^ (n + 1) * Ideal.Quotient.mk _ a = 0 := sub_eq_zero.mpr h0
      calc sbar ^ n * (1 - Ideal.Quotient.mk _ a * sbar)
          = sbar ^ n - (sbar ^ n * sbar) * Ideal.Quotient.mk _ a := by ring
        _ = sbar ^ n - sbar ^ (n + 1) * Ideal.Quotient.mk _ a := by rw [pow_succ]
        _ = 0 := h1
    have hmap : (algebraMap B S s.1) ^ n * (1 - algebraMap B S a * algebraMap B S s.1) ∈
        (maximalIdeal R).map φ := by
      have hcR : (c.map (algebraMap A B)).map (algebraMap B S) ≤ (maximalIdeal R).map φ := by
        rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
        intro z hz
        rw [Ideal.mem_comap, RingHom.comp_apply,
          ← Localization.localRingHom_to_map c p (algebraMap A B) Ideal.LiesOver.over z]
        exact Ideal.mem_map_of_mem φ (by
          change algebraMap A (Localization.AtPrime c) z ∈ maximalIdeal (Localization.AtPrime c)
          rw [← Localization.AtPrime.map_eq_maximalIdeal]
          exact Ideal.mem_map_of_mem _ hz)
      simpa [map_mul, map_pow, map_sub, map_one] using hcR (Ideal.mem_map_of_mem _ hdiff)
    obtain ⟨u, hu⟩ := IsLocalization.map_units S s
    have hunit : (↑u⁻¹ : S) * algebraMap B S s.1 = 1 := by rw [← hu, Units.inv_mul]
    have hinv : 1 - algebraMap B S a * algebraMap B S s.1 ∈ (maximalIdeal R).map φ := by
      have hm := Ideal.mul_mem_left ((maximalIdeal R).map φ) ((↑u⁻¹ : S) ^ n) hmap
      rwa [← mul_assoc, ← mul_pow, hunit, one_pow, one_mul] at hm
    refine ⟨b * a, ?_⟩
    symm
    change Ideal.Quotient.mk ((maximalIdeal R).map φ) y =
      Ideal.Quotient.mk ((maximalIdeal R).map φ) (algebraMap B S (b * a))
    rw [Ideal.Quotient.eq]
    have heq : y - algebraMap B S (b * a) = y * (1 - algebraMap B S a * algebraMap B S s.1) := by
      calc y - algebraMap B S (b * a) = y - algebraMap B S b * algebraMap B S a := by rw [map_mul]
        _ = y - (y * algebraMap B S s.1) * algebraMap B S a := by rw [hsp]
        _ = y * (1 - algebraMap B S a * algebraMap B S s.1) := by ring
    rw [heq]
    exact Ideal.mul_mem_left _ y hinv
  let gA : B →ₗ[A] (S ⧸ (maximalIdeal R).map φ) :=
    (Ideal.Quotient.mkₐ A ((maximalIdeal R).map φ)).toLinearMap.comp
      { toFun := algebraMap B S
        map_add' := map_add _
        map_smul' a b := by
          rw [Algebra.smul_def, map_mul, RingHom.id_apply, Algebra.smul_def,
            IsScalarTower.algebraMap_apply A B S] }
  have hfinA : Module.Finite A (S ⧸ (maximalIdeal R).map φ) :=
    Module.Finite.of_surjective gA hsurj
  exact Module.Finite.of_restrictScalars_finite A R _

/-- Adic-completion integrality for a local hom `f : R →+* S` of Noetherian local rings when
`S ⧸ 𝔪_R S` is `R`-finite. -/
theorem isIntegral_adicCompletion_of_finite_quotient
    {R S : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] (f : R →+* S) [IsLocalHom f]
    (hle : (maximalIdeal R).map f ≤ maximalIdeal S)
    (hf : let : Algebra R S := f.toAlgebra
      Module.Finite R (S ⧸ (maximalIdeal R).map f)) :
    (adicCompletionLiftQuotHom (maximalIdeal R) (maximalIdeal S) f hle).IsIntegral := by
  let : Algebra R S := f.toAlgebra
  let Rhat := AdicCompletion (maximalIdeal R) R
  let Shat := AdicCompletion (maximalIdeal S) S
  let fhat := adicCompletionLiftQuotHom (maximalIdeal R) (maximalIdeal S) f hle
  let : Algebra Rhat Shat := fhat.toAlgebra
  have hmaxR : maximalIdeal Rhat = (maximalIdeal R).map (algebraMap R Rhat) :=
    TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le le_rfl (IsNoetherian.noetherian _)
  have hmaxS : maximalIdeal Shat = (maximalIdeal S).map (algebraMap S Shat) :=
    TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le le_rfl (IsNoetherian.noetherian _)
  have hmap_comp : fhat.comp (algebraMap R Rhat) = (algebraMap S Shat).comp f :=
    RingHom.ext fun r ↦ adicCompletionLiftQuotHom_of _ _ f hle r
  have hle_S : maximalIdeal Rhat ≤ (maximalIdeal Shat).comap fhat :=
    Ideal.map_le_iff_le_comap.mp (by
      rw [hmaxR, Ideal.map_map, hmap_comp, ← Ideal.map_map]
      exact (Ideal.map_mono hle).trans hmaxS.ge)
  have hquot_art : IsArtinianRing (S ⧸ (maximalIdeal R).map f) := by
    let : Algebra (R ⧸ maximalIdeal R) (S ⧸ (maximalIdeal R).map f) :=
      (Ideal.quotientMap ((maximalIdeal R).map f) f Ideal.le_comap_map).toAlgebra
    have : IsScalarTower R (R ⧸ maximalIdeal R) (S ⧸ (maximalIdeal R).map f) :=
      .of_algebraMap_eq fun _ ↦ rfl
    have : Module.Finite (R ⧸ maximalIdeal R) (S ⧸ (maximalIdeal R).map f) :=
      Module.Finite.of_restrictScalars_finite R _ _
    have : IsArtinianRing (R ⧸ maximalIdeal R) :=
      letI := Ideal.Quotient.field (maximalIdeal R)
      inferInstance
    exact IsArtinianRing.of_finite (R ⧸ maximalIdeal R) _
  obtain ⟨N, hN⟩ :=
    _root_.IsLocalRing.exists_maximalIdeal_pow_le_of_isArtinianRing_quotient
      (R := S) (I := (maximalIdeal R).map f)
  have hHaus : IsHausdorff (maximalIdeal Rhat) Shat := by
    refine ⟨fun x hx ↦ ?_⟩
    refine IsHausdorff.haus (I := maximalIdeal Shat) inferInstance x fun n ↦ ?_
    rw [SModEq.sub_mem, sub_zero]
    have hpow_le : (maximalIdeal Rhat ^ n • ⊤ : Submodule Rhat Shat) ≤
        Submodule.restrictScalars Rhat (maximalIdeal Shat ^ n • ⊤ : Submodule Shat Shat) := by
      refine Submodule.smul_le.mpr fun a ha z _ ↦ ?_
      have haS : fhat a ∈ maximalIdeal Shat ^ n := by
        have hm := Ideal.mem_map_of_mem fhat ha
        rw [Ideal.map_pow] at hm
        exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hle_S) n hm
      change fhat a * z ∈ (maximalIdeal Shat ^ n • ⊤ : Submodule Shat Shat)
      rw [← smul_eq_mul]
      exact Submodule.smul_mem_smul haS trivial
    exact hpow_le (by simpa [SModEq.sub_mem, sub_zero] using hx n)
  have : IsPrecomplete (maximalIdeal Rhat) Rhat := inferInstance
  have : IsScalarTower R Rhat Shat := .of_algebraMap_eq fun r ↦ by
    change (algebraMap S Shat) (f r) = fhat (algebraMap R Rhat r)
    exact (RingHom.congr_fun hmap_comp r).symm
  have hsmul_closed (s : S) (w : Shat)
      (hw : w ∈ (maximalIdeal Rhat • ⊤ : Submodule Rhat Shat)) :
      s • w ∈ (maximalIdeal Rhat • ⊤ : Submodule Rhat Shat) :=
    Submodule.smul_induction_on hw (fun m hm t _ ↦ by
      have hcomm : s • (m • t) = m • (s • t) := by
        change algebraMap S Shat s * (fhat m * t) = fhat m * (algebraMap S Shat s * t)
        ring
      rw [hcomm]
      exact Submodule.smul_mem_smul hm trivial)
      fun _ _ h1 h2 ↦ by rw [smul_add]; exact Submodule.add_mem _ h1 h2
  have hmem_map (a : S) (ha : a ∈ (maximalIdeal R).map f) (z : Shat) :
      a • z ∈ (maximalIdeal Rhat • ⊤ : Submodule Rhat Shat) := by
    induction ha using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨r, hr, rfl⟩ := h
      have hrm : algebraMap R Rhat r ∈ maximalIdeal Rhat :=
        hmaxR ▸ Ideal.mem_map_of_mem _ hr
      have hsm : f r • z = algebraMap R Rhat r • z := by
        change algebraMap S Shat (f r) * z = fhat (algebraMap R Rhat r) * z
        rw [← RingHom.comp_apply (algebraMap S Shat) f r, ← hmap_comp, RingHom.comp_apply]
      rw [hsm]
      exact Submodule.smul_mem_smul hrm trivial
    | zero => rw [zero_smul]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [add_smul]; exact Submodule.add_mem _ ha hb
    | smul s x _ hx =>
      rw [smul_eq_mul, mul_smul]
      exact hsmul_closed s _ hx
  have hfin_quot : Module.Finite Rhat (Shat ⧸ (maximalIdeal Rhat • ⊤ : Submodule Rhat Shat)) := by
    classical
    obtain ⟨t, ht⟩ := Module.finite_def.mp hf
    let q_out : (S ⧸ (maximalIdeal R).map f) → S := Quotient.out
    have hq_out (w : S ⧸ (maximalIdeal R).map f) :
        Ideal.Quotient.mk ((maximalIdeal R).map f) (q_out w) = w := Quotient.out_eq w
    let g_fin : Finset (Shat ⧸ (maximalIdeal Rhat • ⊤ : Submodule Rhat Shat)) :=
      t.image fun y ↦ Submodule.Quotient.mk (AdicCompletion.of _ S (q_out y))
    refine Module.finite_def.mpr ⟨g_fin, eq_top_iff.mpr fun q _ ↦ ?_⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (y.val N)
    have hy_ker : y - AdicCompletion.of (maximalIdeal S) S s ∈
        LinearMap.ker (AdicCompletion.eval (maximalIdeal S) S N) := by
      rw [LinearMap.mem_ker, map_sub, AdicCompletion.eval_apply, AdicCompletion.eval_apply]
      change y.val N - Submodule.Quotient.mk s = 0
      rw [hs, sub_self]
    rw [← AdicCompletion.pow_smul_top_eq_ker_eval (maximalIdeal S).fg_of_isNoetherianRing]
      at hy_ker
    have hy_mem : y - AdicCompletion.of _ S s ∈ (maximalIdeal Rhat • ⊤ : Submodule Rhat Shat) :=
      Submodule.smul_induction_on hy_ker (fun a ha w _ ↦ hmem_map a (hN ha) w)
        fun _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2
    have hq_s : (Submodule.Quotient.mk y :
        Shat ⧸ (maximalIdeal Rhat • ⊤ : Submodule Rhat Shat)) =
        Submodule.Quotient.mk (AdicCompletion.of (maximalIdeal S) S s) := by
      rw [Submodule.Quotient.eq]; exact hy_mem
    rw [hq_s]
    have hq_diff (a b : S) (hab : a - b ∈ (maximalIdeal R).map f) :
        (Submodule.Quotient.mk (AdicCompletion.of (maximalIdeal S) S a) :
          Shat ⧸ (maximalIdeal Rhat • ⊤ : Submodule Rhat Shat)) =
          Submodule.Quotient.mk (AdicCompletion.of (maximalIdeal S) S b) := by
      rw [Submodule.Quotient.eq, ← map_sub]
      change algebraMap S Shat (a - b) ∈ maximalIdeal Rhat • ⊤
      simpa only [Algebra.smul_def, mul_one] using hmem_map (a - b) hab 1
    have h_out (w : S ⧸ (maximalIdeal R).map f) :
        (Submodule.Quotient.mk (AdicCompletion.of (maximalIdeal S) S (q_out w)) :
          Shat ⧸ (maximalIdeal Rhat • ⊤ : Submodule Rhat Shat)) ∈
          Submodule.span Rhat (g_fin : Set _) := by
      have hw : w ∈ Submodule.span R (t : Set _) := ht ▸ Submodule.mem_top
      refine Submodule.span_induction
        (p := fun w _ ↦ (Submodule.Quotient.mk (AdicCompletion.of (maximalIdeal S) S
          (q_out w)) : Shat ⧸ (maximalIdeal Rhat • ⊤ : Submodule Rhat Shat)) ∈
            Submodule.span Rhat (g_fin : Set _))
        (fun w hw' ↦ Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw')))
        ?_ ?_ ?_ hw
      · rw [hq_diff (q_out 0) 0 (by
            rw [sub_zero, ← Ideal.Quotient.eq_zero_iff_mem]
            exact hq_out 0),
          map_zero, Submodule.Quotient.mk_zero]
        exact Submodule.zero_mem _
      · intro w₁ w₂ _ _ h1 h2
        have hd : q_out (w₁ + w₂) - (q_out w₁ + q_out w₂) ∈
            (maximalIdeal R).map f := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add,
            hq_out, hq_out, hq_out, sub_self]
        rw [hq_diff _ _ hd, map_add, Submodule.Quotient.mk_add]
        exact Submodule.add_mem _ h1 h2
      · intro r w _ h1
        have hd : q_out (r • w) - f r * q_out w ∈ (maximalIdeal R).map f := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hq_out, hq_out]
          change r • w - Ideal.Quotient.mk _ (f r) * w = 0
          rw [sub_eq_zero, Algebra.smul_def]
          rfl
        rw [hq_diff _ _ hd]
        change Submodule.Quotient.mk (algebraMap S Shat (f r * q_out w)) ∈ _
        rw [map_mul]
        have hsm : (algebraMap S Shat (f r) * algebraMap S Shat (q_out w)) =
            (algebraMap R Rhat r) • AdicCompletion.of (maximalIdeal S) S (q_out w) := by
          change algebraMap S Shat (f r) * _ = fhat (algebraMap R Rhat r) * _
          rw [← RingHom.comp_apply (algebraMap S Shat) f r, ← hmap_comp, RingHom.comp_apply]
          rfl
        rw [hsm, Submodule.Quotient.mk_smul]
        exact Submodule.smul_mem _ _ h1
    rw [hq_diff s (q_out (Ideal.Quotient.mk ((maximalIdeal R).map f) s)) (by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hq_out, sub_self])]
    exact h_out _
  have : Module.Finite Rhat Shat :=
    Module.Finite.of_finite_quotient_smul_top (maximalIdeal Rhat) Shat
  have : Algebra.IsIntegral Rhat Shat := Algebra.IsIntegral.of_finite Rhat Shat
  exact Algebra.IsIntegral.isIntegral

/-- Krull-dimension injectivity criterion (`hinj` from `hint`): if `S` is a Noetherian local domain
with `ringKrullDim S ≤ ringKrullDim L_ring` and `formalRingQ0LatAdicLiftHom ψ` is integral,
then `formalRingQ0LatAdicLiftHom ψ` is injective. -/
theorem injective_adicLift_of_isIntegral_of_krullDim_le
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {S O : Type} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [IsDomain (AdicCompletion (maximalIdeal S) S)]
    [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
    (ψ : S →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O) [IsLocalHom ψ]
    (hint : (formalRingQ0LatAdicLiftHom ψ).IsIntegral)
    (hdim : ringKrullDim S ≤ ringKrullDim (FormalRingQ0Lat L M_hi hL_hi U hU hUL O)) :
    Function.Injective (formalRingQ0LatAdicLiftHom ψ) := by
  have : FiniteRingKrullDim S := inferInstance
  have heq : ringKrullDim (AdicCompletion (maximalIdeal S) S) = ringKrullDim S :=
    TauCeti.AdicCompletion.ringKrullDim_eq (R := S) le_rfl
  have : FiniteRingKrullDim (AdicCompletion (maximalIdeal S) S) :=
    finiteRingKrullDim_iff_ne_bot_and_top.mpr
      (heq ▸ finiteRingKrullDim_iff_ne_bot_and_top.mp inferInstance)
  exact (formalRingQ0LatAdicLiftHom ψ).injective_of_isIntegral_of_ringKrullDim_le hint
    (heq.le.trans hdim)

end FiniteCompletion

end Lib.HilbertModularForms.Geometry.Engine
