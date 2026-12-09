module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.HasEisenstein
import Lib.HilbertModularForms.FiniteDim.IntegralLatticeFG
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# DK23 Proposition 8.14 (`prop_8_14_groupRingW`) over `Frac(R)`

Establishes joint injectivity of `ℂ`-points on `Localization R⁰` for a reduced finite torsion-free
algebra `R` over a char-`0` DVR `O ↪ ℂ` (`exists_injective_pi_complex_of_dvr_algebra`), and constructs
the group-ring Eisenstein series `HasGroupRingW` over `Localization R⁰` via finite-dimensional
`ℚ`-coordinate retractions (`prop_8_14_groupRingW`).
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

private lemma mem_nonZeroDivisors_algebraMap (O R : Type) [CommRing O] [IsDomain O] [CommRing R]
    [Algebra O R] [Module.IsTorsionFree O R] {a : O} (ha : a ∈ O⁰) :
    algebraMap O R a ∈ R⁰ :=
  mem_nonZeroDivisors_iff.mpr
    ⟨fun r hr ↦ (Module.isTorsionFree_iff_smul_eq_zero.mp ‹_› a r
        (by rw [Algebra.smul_def]; exact hr)).resolve_left (nonZeroDivisors.ne_zero ha),
     fun r hr ↦ (Module.isTorsionFree_iff_smul_eq_zero.mp ‹_› a r
        (by rw [Algebra.smul_def, mul_comm]; exact hr)).resolve_left (nonZeroDivisors.ne_zero ha)⟩

private noncomputable def fracToLoc (O R : Type) [CommRing O] [IsDomain O] [CommRing R]
    [Algebra O R] [Module.IsTorsionFree O R] : FractionRing O →+* Localization R⁰ :=
  IsLocalization.lift (M := O⁰) (S := FractionRing O)
    (g := (algebraMap R (Localization R⁰)).comp (algebraMap O R)) fun y ↦
      IsLocalization.map_units (Localization R⁰) ⟨algebraMap O R y.1, mem_nonZeroDivisors_algebraMap O R y.2⟩

/-- Jointly injective `ℂ`-points of `Frac(R)` for a reduced finite torsion-free algebra `R` over
a char-`0` DVR `O ↪ ℂ`. -/
theorem exists_injective_pi_complex_of_dvr_algebra (O R : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharZero O] [CommRing R] [IsReduced R] [Algebra O R]
    [Module.Finite O R] [Module.IsTorsionFree O R] (hO : ∃ ι : O →+* ℂ, Function.Injective ι) :
    ∀ x : Localization R⁰, (∀ φ : Localization R⁰ →+* ℂ, φ x = 0) → x = 0 := by
  classical
  let K := FractionRing O
  let A := Localization R⁰
  let M : Submonoid R := Algebra.algebraMapSubmonoid R O⁰
  let A₀ := Localization M
  let hK_A₀ : K →+* A₀ := IsLocalization.lift (M := O⁰) (S := K)
    (g := (algebraMap R A₀).comp (algebraMap O R)) fun y ↦
      IsLocalization.map_units A₀ (⟨algebraMap O R y.1, y.1, y.2, rfl⟩ : M)
  let : Algebra K A₀ := hK_A₀.toAlgebra
  have hfin_A₀ : Module.Finite K A₀ := by
    obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := O) (M := R)
    refine Module.finite_def.mpr ⟨Finset.univ.image (fun i ↦ algebraMap R A₀ (s i)),
      eq_top_iff.mpr fun y _ ↦ ?_⟩
    obtain ⟨⟨r, m⟩, rfl⟩ := IsLocalization.mk'_surjective M y
    obtain ⟨a, ha, has⟩ := m.2
    have hmk : IsLocalization.mk' A₀ r m = ((algebraMap O K a)⁻¹ : K) • algebraMap R A₀ r := by
      symm; rw [Algebra.smul_def (R := K), IsLocalization.eq_mk'_iff_mul_eq]
      have ha0 : algebraMap O K a ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ha
      have hma : algebraMap R A₀ m.1 = hK_A₀ (algebraMap O K a) := by
        simp [hK_A₀, IsLocalization.lift_eq, ← has]
      change (hK_A₀ (algebraMap O K a)⁻¹ * algebraMap R A₀ r) * algebraMap R A₀ m.1 = algebraMap R A₀ r
      rw [hma, mul_right_comm, ← map_mul, inv_mul_cancel₀ ha0, map_one, one_mul]
    dsimp only; rw [hmk]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨c, hcr⟩ := (Submodule.mem_span_range_iff_exists_fun O).mp
      (hs ▸ Submodule.mem_top : r ∈ Submodule.span O (Set.range s))
    rw [← hcr, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [show algebraMap R A₀ (c i • s i) =
      algebraMap O K (c i) • algebraMap R A₀ (s i) by
        rw [Algebra.smul_def, Algebra.smul_def (R := K)]
        change (algebraMap R A₀) ((algebraMap O R) (c i) * s i) = hK_A₀ ((algebraMap O K) (c i)) * (algebraMap R A₀) (s i)
        rw [map_mul, show hK_A₀ ((algebraMap O K) (c i)) = (algebraMap R A₀) ((algebraMap O R) (c i)) from
          by simp [hK_A₀, IsLocalization.lift_eq]]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hM_le : M ≤ R⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_algebraMap O R ha
  have hu_A₀ : ∀ t : R⁰, IsUnit (algebraMap R A₀ t.1) := fun t ↦ by
    have hinj : Function.Injective (LinearMap.mulLeft K (algebraMap R A₀ t.1)) := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      obtain ⟨⟨r, m⟩, rfl⟩ := IsLocalization.mk'_surjective M y
      change algebraMap R A₀ t.1 * IsLocalization.mk' A₀ r m = 0 at hy
      rw [← IsLocalization.mk'_one (M := M) A₀ t.1, ← IsLocalization.mk'_mul, one_mul,
        IsLocalization.mk'_eq_zero_iff] at hy
      obtain ⟨b, hbt⟩ := hy
      have hr0 : r = 0 := (mem_nonZeroDivisors_iff.mp (mul_mem (hM_le b.2) t.2)).1 r
        (by linear_combination hbt)
      simp [hr0]
    obtain ⟨y, hy⟩ := (LinearMap.surjective_of_injective hinj) 1
    exact ⟨⟨algebraMap R A₀ t.1, y, hy, (mul_comm _ _).trans hy⟩, rfl⟩
  let g : A →+* A₀ := IsLocalization.lift hu_A₀
  let h : A₀ →+* A := IsLocalization.map A (RingHom.id R) (show M ≤ R⁰.comap (RingHom.id R) from hM_le)
  have hg_inj : Function.Injective g := by
    have hid : h.comp g = RingHom.id A := IsLocalization.ringHom_ext R⁰ (by ext r; simp [g, h])
    exact Function.LeftInverse.injective (g := h) fun x ↦ congrFun (congrArg DFunLike.coe hid) x
  have : IsReduced A₀ := ⟨fun y ⟨n, hn⟩ ↦ by
    obtain ⟨⟨r, m⟩, rfl⟩ := IsLocalization.mk'_surjective M y
    have hpow : IsLocalization.mk' A₀ (r ^ n) (m ^ n) = 0 := by
      simpa [← IsLocalization.mk'_pow] using hn
    rw [IsLocalization.mk'_eq_zero_iff] at hpow
    obtain ⟨b, hbr⟩ := hpow
    have hbr0 : b.1 * r = 0 := by
      rcases n with _ | m'
      · simp at hbr; simp [hbr]
      · exact IsReduced.eq_zero _ ⟨m' + 1, by
          calc (b.1 * r) ^ (m' + 1) = b.1 ^ m' * (b.1 * r ^ (m' + 1)) := by ring
            _ = 0 := by rw [hbr, mul_zero]⟩
    have hr0 : r = 0 := (mem_nonZeroDivisors_iff.mp (hM_le b.2)).2 r (by rwa [mul_comm])
    simp [hr0]⟩
  intro x hx; by_contra hx0
  have hgx0 : g x ≠ 0 := fun h0 ↦ hx0 (hg_inj (h0.trans (map_zero g).symm))
  have hnotnil : g x ∉ nilradical A₀ := by rwa [nilradical_eq_zero]
  rw [nilradical_eq_sInf, Ideal.mem_sInf] at hnotnil; push Not at hnotnil
  obtain ⟨P, hP_prime, hxP⟩ := hnotnil
  have : P.IsPrime := hP_prime
  have : IsDomain (A₀ ⧸ P) := Ideal.Quotient.isDomain P
  have : Module.Finite K (A₀ ⧸ P) := Module.Finite.of_surjective
    ((Ideal.Quotient.mkₐ K P).toLinearMap) (Ideal.Quotient.mk_surjective)
  have hfield : IsField (A₀ ⧸ P) :=
    (Algebra.IsIntegral.isField_iff_isField (R := K) (S := A₀ ⧸ P)
      (RingHom.injective (algebraMap K (A₀ ⧸ P)))).mp (Field.toIsField K)
  let : Field (A₀ ⧸ P) := hfield.toField
  obtain ⟨ι, hι⟩ := hO
  let ιK : K →+* ℂ := IsLocalization.lift (M := O⁰) (S := K) (g := ι) fun y ↦
    IsUnit.mk0 (ι y.1) fun h0 ↦ nonZeroDivisors.ne_zero y.2 (hι (h0.trans (map_zero ι).symm))
  let : Algebra K ℂ := ιK.toAlgebra
  let ψ : (A₀ ⧸ P) →ₐ[K] ℂ := IsAlgClosed.lift
  exact hxP ((Ideal.Quotient.eq_zero_iff_mem).mp ((injective_iff_map_eq_zero ψ).mp
    ψ.toRingHom.injective _ (hx (ψ.toRingHom.comp ((Ideal.Quotient.mk P).comp g)))))

private lemma exists_finset_injective_of_finDim {𝕜 I : Type*} [Field 𝕜] (V : Submodule 𝕜 (I → 𝕜))
    [FiniteDimensional 𝕜 V] : ∃ J : Finset I, ∀ x ∈ V, (∀ i ∈ J, x i = 0) → x = 0 := by
  classical
  have h : ∀ (n : ℕ) (W : Submodule 𝕜 (I → 𝕜)) [FiniteDimensional 𝕜 W],
      Module.finrank 𝕜 W = n → ∃ J : Finset I, ∀ x ∈ W, (∀ i ∈ J, x i = 0) → x = 0 := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro W _ hn; by_cases hbot : W = ⊥
    · exact ⟨∅, fun x hx _ ↦ by simpa [hbot] using hx⟩
    · obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
      let W' : Submodule 𝕜 (I → 𝕜) := W ⊓ LinearMap.ker (LinearMap.proj i₀)
      have hle : W' ≤ W := inf_le_left
      have hlt : W' < W := lt_of_le_of_ne hle fun heq ↦ hi₀ (LinearMap.mem_ker.mp ((heq ▸ hvW : v ∈ W').2))
      have : FiniteDimensional 𝕜 W' := FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective _)
      obtain ⟨J', hJ'⟩ := ih (Module.finrank 𝕜 W') (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) W' rfl
      refine ⟨insert i₀ J', fun x hxW hxJ ↦ hJ' x ⟨hxW, LinearMap.mem_ker.mpr (hxJ i₀ (Finset.mem_insert_self i₀ J'))⟩
        fun i hi ↦ hxJ i (Finset.mem_insert_of_mem hi)⟩
  exact h (Module.finrank 𝕜 V) V rfl

theorem prop_8_14_groupRingW (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) (hk : 1 ≤ k) (hodd : Odd k) (𝔠 : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) (v : WkVariant) (hv : v ≠ .dual)
    (hFull : IntegralLatticeFull P k (wkLevel 𝔠 T P_dep v)) (O R : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharZero O] [CommRing R] [IsReduced R] [Algebra O R]
    [Module.Finite O R] [Module.IsTorsionFree O R] (hO : ∃ ι : O →+* ℂ, Function.Injective ι)
    (ψ : NarrowRayClassGroup 𝔠 →* Rˣ)
    (hoddψ : ∀ φ : R →+* ℂ, IsTotallyOddChar ((Units.map φ.toMonoidHom).comp ψ))
    (hP : ∀ v' ∈ P_dep, ¬ v'.asIdeal ∣ 𝔠.1)
    (hT : ∀ v' ∈ T, ¬ v'.asIdeal ∣ (𝔠 * prodIdeal P_dep).1) :
    HasGroupRingW P k 𝔠 T P_dep (Localization R⁰)
      ((Units.map (algebraMap R (Localization R⁰)).toMonoidHom).comp ψ) v := by
  classical
  let _ := hP
  let _ := hT
  let A := Localization R⁰
  let ψA := (Units.map (algebraMap R A).toMonoidHom).comp ψ
  let 𝔫 := wkLevel 𝔠 T P_dep v
  have hk0 : k ≠ 0 := by omega
  let VQ := formsOver P k (K1 𝔫) ℚ
  have hforms_le : formsOver P k (K1 𝔫) ℂ ≤ qExpImage P k (ModularForms k (K1 𝔫)) :=
    Submodule.span_le.mpr (by rintro _ ⟨x, hx, rfl⟩; exact hx)
  let coeffLM : QExpansion F ℚ →ₗ[ℚ] ((Ideal (𝓞 F))⁰ → ℚ) :=
    ⟨⟨QExpansion.coeff, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hcoeff_inj : Function.Injective (coeffLM.comp VQ.subtype) :=
    (injective_iff_map_eq_zero _).mpr fun ⟨d, hd⟩ hd0 ↦ Subtype.ext <| by
      let dC := QExpansion.map (algebraMap ℚ ℂ) d
      have hdC_mem : dC ∈ qExpImage P k (ModularForms k (K1 𝔫)) :=
        hforms_le (map_mem_formsOver P k (K1 𝔫) (algebraMap ℚ ℂ) hd)
      obtain ⟨f, hfM, hfq⟩ := (mem_qExpImage_iff P k (ModularForms_le_holomorphic k (K1 𝔫))).mp hdC_mem
      have hfq0 : qExp P k f = qExp P k 0 := qExp_eq_of_coeff_eq P hk0 𝔫 hfM
        (ModularForms k (K1 𝔫)).zero_mem (by
          ext 𝔪; rw [hfq]
          change (algebraMap ℚ ℂ) (d.coeff 𝔪) = (qExpLinear P k 0).coeff 𝔪
          rw [(qExpLinear P k).map_zero, show d.coeff 𝔪 = 0 from congr_fun hd0 𝔪, map_zero]
          rfl)
      have hdC0 : dC = 0 := hfq.symm.trans (hfq0.trans (qExpLinear P k).map_zero)
      ext 𝔪
      · exact congr_fun hd0 𝔪
      · exact (algebraMap ℚ ℂ).injective (by
          simpa [dC, QExpansion.map] using congr_fun (congrArg Prod.snd hdC0) 𝔪)
  have : FiniteDimensional ℚ VQ := instModuleFinite_formsOver P k 𝔫 ℚ
  have : FiniteDimensional ℚ (VQ.map coeffLM) := Module.Finite.map _ _
  obtain ⟨S₀, hS₀⟩ := exists_finset_injective_of_finDim (VQ.map coeffLM)
  let res₀ : VQ →ₗ[ℚ] (S₀ → ℚ) :=
    ⟨⟨fun d s ↦ d.1.coeff s.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hres₀_inj : Function.Injective res₀ := (injective_iff_map_eq_zero res₀).mpr fun d hd ↦
    Subtype.ext <| congrArg Subtype.val <| hcoeff_inj (hS₀ (coeffLM d.1)
      (Submodule.mem_map_of_mem d.2) fun s hs ↦ congr_fun hd ⟨s, hs⟩)
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective res₀ (LinearMap.ker_eq_bot.mpr hres₀_inj)
  let b : S₀ → QExpansion F ℚ := fun s ↦ (L (Pi.single s (1 : ℚ))).1
  have hb_mem : ∀ s, b s ∈ formsOver P k (K1 𝔫) ℚ := fun s ↦ (L (Pi.single s (1 : ℚ))).2
  have hdecomp_Q : ∀ d ∈ formsOver P k (K1 𝔫) ℚ, d = ∑ s : S₀, d.coeff s.1 • b s := fun d hd ↦ by
    have heq : res₀ ⟨d, hd⟩ = ∑ s : S₀, d.coeff s.1 • Pi.single s (1 : ℚ) := by
      ext s; change d.coeff s.1 = _; simp [Finset.sum_apply, Pi.single_apply]
    have hLd := congrArg (fun x : VQ ↦ x.1) (LinearMap.congr_fun hL ⟨d, hd⟩)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, heq, map_sum, map_smul,
      Submodule.coe_sum, Submodule.coe_smul_of_tower] at hLd
    exact hLd.symm
  have hdecomp_C : ∀ d ∈ formsOver P k (K1 𝔫) ℂ,
      d = ∑ s : S₀, d.coeff s.1 • QExpansion.map (algebraMap ℚ ℂ) (b s) := by
    intro d hd; induction hd using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with ⟨x, hx, rfl⟩
      have hxQ := hdecomp_Q (QExpansion.map (Int.castRingHom ℚ) x)
        (Submodule.subset_span ⟨x, hx, rfl⟩)
      have hmap := congrArg (QExpansion.map (algebraMap ℚ ℂ)) hxQ
      rw [← QExpansion.map_comp, show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ
        from RingHom.ext_int _ _, map_sum] at hmap
      convert hmap using 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
      conv_rhs => rw [← QExpansion.mapSemilinear_apply (algebraMap ℚ ℂ),
        (QExpansion.mapSemilinear (algebraMap ℚ ℂ)).map_smulₛₗ, QExpansion.mapSemilinear_apply]
      simp
    | zero => simp [QExpansion.coeff]
    | add _ _ _ _ hx hy =>
      conv_lhs => rw [hx, hy]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [← add_smul]; rfl
    | smul a _ _ hy =>
      conv_lhs => rw [hy]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [smul_smul]; rfl
  let ratToA : ℚ →+* A := (fracToLoc O R).comp (algebraMap ℚ (FractionRing O))
  let c : QExpansion F A := ∑ s : S₀, wkCoeff k 𝔠 T P_dep ψA v s.1 • QExpansion.map ratToA (b s)
  have hodd_k : (k : ZMod 2) = 1 := by
    obtain ⟨m, rfl⟩ := hodd
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  have hEis : ∀ φ : A →+* ℂ,
      HasEisensteinVariant P k 𝔠 P_dep ((Units.map φ.toMonoidHom).comp ψA) v := fun φ ↦ by
    let ψφ := (Units.map φ.toMonoidHom).comp ψA
    have hψφ_eq : ψφ = (Units.map (φ.comp (algebraMap R A)).toMonoidHom).comp ψ := by
      ext x; rfl
    have hψφ_odd : IsTotallyOddChar ψφ := hψφ_eq ▸ hoddψ (φ.comp (algebraMap R A))
    have hnotex : ∀ {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} {χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ}
        {χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ}, ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
        RayClassCharacter.conductor χ₁ = Modulus.one F ∧
        RayClassCharacter.conductor χ₂ = Modulus.one F) := by
      intro _ _ _ _ ⟨_, hk2, _⟩; exact absurd hk2 (by obtain ⟨m, rfl⟩ := hodd; omega)
    cases v with
    | dual => exact absurd rfl hv
    | one => exact hasEisenstein_all P k hk 𝔠 1 ψφ 1 (fun w ↦ by rw [hψφ_odd w, charSign_one, add_zero, hodd_k]) hnotex
    | oneP => exact hasEisenstein_all P k hk 𝔠 (prodIdeal P_dep) ψφ 1 (fun w ↦ by rw [hψφ_odd w, charSign_one, add_zero, hodd_k]) hnotex
    | psiP =>
      exact hasEisenstein_all P k hk (𝔠 * prodIdeal P_dep) 1
        (ψφ.comp (classMap (narrowRayModulus_dvd_mul 𝔠 (prodIdeal P_dep)))) 1
        (fun w ↦ by rw [charSign_comp_classMap, hψφ_odd w, charSign_one, add_zero, hodd_k]) hnotex
  have hφ_eq : ∀ φ : A →+* ℂ,
      QExpansion.map φ c =
        qExp P k (analyticWk P k 𝔠 T P_dep ((Units.map φ.toMonoidHom).comp ψA) v) := fun φ ↦ by
    let ψφ := (Units.map φ.toMonoidHom).comp ψA
    let Wφ := analyticWk P k 𝔠 T P_dep ψφ v
    have hWφ_mem : qExp P k Wφ ∈ formsOver P k (K1 𝔫) ℂ :=
      hFull ((mem_qExpImage_iff P k (ModularForms_le_holomorphic k _)).mpr
        ⟨Wφ, ModularFormsChar_le k _ _ (analyticWk_mem_char P k 𝔠 T P_dep ψφ v (hEis φ)), rfl⟩)
    have hWφ_decomp := hdecomp_C (qExp P k Wφ) hWφ_mem
    have hWφ_coeff := qExp_coeff_analyticWk P k 𝔠 T P_dep ψφ v (hEis φ)
    rw [hWφ_decomp]
    simp only [c, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← QExpansion.mapSemilinear_apply φ, (QExpansion.mapSemilinear φ).map_smulₛₗ,
      QExpansion.mapSemilinear_apply, ← QExpansion.map_comp,
      show φ.comp ratToA = algebraMap ℚ ℂ from RingHom.ext fun q ↦ by simp,
      wkCoeff_map, congrFun hWφ_coeff s.1]
  refine ⟨c, (mem_formsOverChar_iff P k 𝔫).mpr ⟨?_, fun φ ↦ ?_⟩, ?_⟩
  · exact Submodule.sum_mem _ fun s _ ↦
      Submodule.smul_mem _ _ (map_mem_formsOver P k (K1 𝔫) ratToA (hb_mem s))
  · rw [hφ_eq φ, wkChar_map,
      mem_qExpImage_iff P k (ModularFormsChar_le k _ _ |>.trans (ModularForms_le_holomorphic k _))]
    exact ⟨analyticWk P k 𝔠 T P_dep ((Units.map φ.toMonoidHom).comp ψA) v,
      analyticWk_mem_char P k 𝔠 T P_dep _ v (hEis φ), rfl⟩
  · ext 𝔪
    apply sub_eq_zero.mp
    refine exists_injective_pi_complex_of_dvr_algebra O R hO _ fun φ ↦ ?_
    rw [map_sub, sub_eq_zero, ← QExpansion.map_coeff, hφ_eq φ,
      qExp_coeff_analyticWk P k 𝔠 T P_dep _ v (hEis φ), wkCoeff_map]

end Lib.HilbertModularForms
