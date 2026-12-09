module

public import Lib.BrumerStark.ClassNumber.UnitsCM
import Lib.Adelic.Adeles.Basic
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.RingTheory.DedekindDomain.Instances
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.Algebra.Star.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.OpenSubgroup

/-!
# Relative Norm on `(S, T)` Ray Class Groups `N_{K/K⁺} : Cl_S^T(K) → Cl_S^T(K⁺)`

Defines the relative norm homomorphisms `rayClassNormT : Cl^T(K) →* Cl^T(K⁺)` and
`rayClassNormS : Cl_S^T(K) →* Cl_S^T(K⁺)` for a finite abelian CM extension `K / F` and proves
(BS2 Prop. 4.1, `L357`):

* `rayClassNormT_surjective` and `rayClassNormS_surjective` (global class field theory:
  `K / K⁺` ramifies at infinite places while `smoothingModulusT` has empty infinite part);
* `ker_rayClassNormS_eq_ker_one_add_conj`: when `c_K ∈ I_Q(K/F)` for all `Q ∣ S` and `T`
  satisfies Condition (1), `ker(N_{K/K^+} : Cl_S^T(K) → Cl_S^T(K⁺)) = ker(1 + c_K)`;
* `card_rayClassS_quot_one_add_conj_mul`:
  `#(Cl_S^T(K) / (1 + c_K) Cl_S^T(K)) * #Cl_S^T(K⁺) = #Cl_S^T(K)`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField

namespace Lib.BrumerStark.DyadicEq

section RayClassNorm

variable (F K : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field K] [NumberField K] [NumberField.IsCMField K] [Algebra F K] [IsAbelianGalois F K]
  (S T : Finset (HeightOneSpectrum (𝓞 F)))

omit [IsAbelianGalois F K] in
/-- Helper: the extended ray ideal `rayIdealT` from `K⁺` to `K` equals `rayIdealT F K T`. -/
theorem map_rayIdealT_cmMaximalReal :
    (smoothingModulusT F (ClassNumber.cmMaximalReal F K) T).finitePart.map
        (algebraMap (𝓞 (ClassNumber.cmMaximalReal F K)) (𝓞 K)) =
      (smoothingModulusT F K T).finitePart := by
  classical
  change Ideal.map _ (∏ v ∈ T, rayIdeal F (ClassNumber.cmMaximalReal F K) v) =
    ∏ v ∈ T, rayIdeal F K v
  induction T using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top, Ideal.map_top]
  | insert v s hv ih =>
    rw [Finset.prod_insert hv, Ideal.map_mul, ih, Finset.prod_insert hv]
    congr 1
    rw [rayIdeal, rayIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]

omit [IsAbelianGalois F K] in
private theorem finrank_cmMaximalReal_top : Module.finrank (ClassNumber.cmMaximalReal F K) K = 2 := by
  have hne : cmConjAut F K ≠ 1 := fun h ↦ NumberField.IsCMField.complexConj_ne_one K (AlgEquiv.ext fun x ↦ AlgEquiv.congr_fun h x)
  rw [ClassNumber.cmMaximalReal, IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, orderOf_eq_prime_iff.mpr ⟨by rw [pow_two, cmConjAut_mul_self], hne⟩]

private theorem algebraMap_intNorm_cmMaximalReal_aux (x : 𝓞 K) :
    algebraMap (𝓞 (ClassNumber.cmMaximalReal F K)) (𝓞 K) (Algebra.intNorm (𝓞 (ClassNumber.cmMaximalReal F K)) (𝓞 K) x) =
      x * RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv x := by
  classical
  have : Algebra.IsQuadraticExtension (ClassNumber.cmMaximalReal F K) K := ⟨finrank_cmMaximalReal_top F K⟩
  let cPlus : K ≃ₐ[ClassNumber.cmMaximalReal F K] K := { (cmConjAut F K).toRingEquiv with commutes' := fun y ↦ y.2 ⟨cmConjAut F K, Subgroup.mem_zpowers _⟩ }
  have hc_ne : cPlus ≠ 1 := fun h ↦ NumberField.IsCMField.complexConj_ne_one K (AlgEquiv.ext fun z ↦ AlgEquiv.congr_fun h z)
  have huniv : (Finset.univ : Finset (K ≃ₐ[ClassNumber.cmMaximalReal F K] K)) = {1, cPlus} := (Finset.eq_univ_of_card _ (by rw [Finset.card_pair hc_ne.symm, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]; exact (finrank_cmMaximalReal_top F K).symm)).symm
  apply NumberField.RingOfIntegers.coe_injective; change algebraMap (ClassNumber.cmMaximalReal F K) K (algebraMap (𝓞 (ClassNumber.cmMaximalReal F K)) (ClassNumber.cmMaximalReal F K) (Algebra.intNorm _ _ x)) = (x : K) * cmConjAut F K (x : K)
  rw [Algebra.algebraMap_intNorm (L := K), Algebra.norm_eq_prod_automorphisms, huniv, Finset.prod_pair hc_ne.symm]; rfl

/-- Helper: `relNorm` of an ideal of `𝓞 K` extended back to `𝓞 K` equals `I * c(I)`. -/
theorem map_relNorm_cmMaximalReal (I : Ideal (𝓞 K)) :
    (Ideal.relNorm (𝓞 (ClassNumber.cmMaximalReal F K)) I).map (algebraMap (𝓞 (ClassNumber.cmMaximalReal F K)) (𝓞 K)) =
      I * I.map (RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv).toRingHom := by
  let R := 𝓞 (ClassNumber.cmMaximalReal F K); let S := 𝓞 K; let cO := (RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv).toRingHom
  refine Ideal.eq_of_localization_maximal fun Q hQ ↦ ?_
  have hQ0 : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField K)
  let P := Q.under R; have hP : P.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q
  have : NeZero P := ⟨fun h ↦ by have : Q.LiesOver (⊥ : Ideal R) := ⟨h.symm⟩; exact hQ0 (Ideal.eq_bot_of_liesOver_bot R Q)⟩
  let Rₚ := Localization.AtPrime P; let P' := Algebra.algebraMapSubmonoid S P.primeCompl; let Sₚ := Localization P'
  have hfQ : (IsLocalization.map (Localization.AtPrime Q) (RingHom.id S) (fun _ ⟨_, hr, h⟩ ↦ h ▸ hr : P' ≤ Q.primeCompl.comap (RingHom.id S))).comp (algebraMap S Sₚ) = algebraMap S (Localization.AtPrime Q) := IsLocalization.map_comp _
  suffices hloc : ((Ideal.relNorm R I).map (algebraMap R S)).map (algebraMap S Sₚ) = (I * I.map cO).map (algebraMap S Sₚ) by rw [← hfQ, ← Ideal.map_map, ← Ideal.map_map, hloc]
  obtain ⟨⟨x, s⟩, hgen⟩ := IsLocalization.mk'_surjective P' (Submodule.IsPrincipal.generator (I.map (algebraMap S Sₚ))); dsimp only at hgen; let J : Ideal S := Ideal.span {x}
  have hu : IsUnit (IsLocalization.mk' Sₚ (1 : S) s) := ⟨⟨IsLocalization.mk' Sₚ 1 s, algebraMap S Sₚ s.1, by rw [IsLocalization.mk'_spec, map_one], by rw [mul_comm, IsLocalization.mk'_spec, map_one]⟩, rfl⟩
  have hIJ : J.map (algebraMap S Sₚ) = I.map (algebraMap S Sₚ) := by rw [← (I.map (algebraMap S Sₚ)).span_singleton_generator, ← hgen, IsLocalization.mk'_eq_mul_mk'_one, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_right_unit hu]
  have hc_sub : P' ≤ P'.comap cO := fun _ ⟨r, hr, h⟩ ↦ ⟨r, hr, h ▸ Subtype.ext ((r : ClassNumber.cmMaximalReal F K).2 ⟨cmConjAut F K, Subgroup.mem_zpowers _⟩).symm⟩
  have hcSₚ : (IsLocalization.map Sₚ cO hc_sub).comp (algebraMap S Sₚ) = (algebraMap S Sₚ).comp cO := IsLocalization.map_comp hc_sub
  have hN_IJ : (Ideal.relNorm R I).map (algebraMap R Rₚ) = (Ideal.relNorm R J).map (algebraMap R Rₚ) := by simp_rw [← Ideal.spanNorm_eq]; rw [← Ideal.spanIntNorm_localization R I P.primeCompl P.primeCompl_le_nonZeroDivisors Sₚ, ← Ideal.spanIntNorm_localization R J P.primeCompl P.primeCompl_le_nonZeroDivisors Sₚ, hIJ]
  have hN_map : ((Ideal.relNorm R I).map (algebraMap R S)).map (algebraMap S Sₚ) = ((Ideal.relNorm R J).map (algebraMap R S)).map (algebraMap S Sₚ) := by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R S Sₚ, IsScalarTower.algebraMap_eq R Rₚ Sₚ, ← Ideal.map_map, hN_IJ, Ideal.map_map, ← IsScalarTower.algebraMap_eq R Rₚ Sₚ, IsScalarTower.algebraMap_eq R S Sₚ, ← Ideal.map_map]
  have hNJ : (Ideal.relNorm R J).map (algebraMap R S) = J * J.map cO := by rw [Ideal.relNorm_singleton, Ideal.map_span, Set.image_singleton, algebraMap_intNorm_cmMaximalReal_aux F K x, ← Ideal.span_singleton_mul_span_singleton, Ideal.map_span, Set.image_singleton]; rfl
  rw [hN_map, hNJ, Ideal.map_mul, Ideal.map_mul, hIJ, Ideal.map_map, ← hcSₚ, ← Ideal.map_map, hIJ, Ideal.map_map, hcSₚ, ← Ideal.map_map]

/-- Helper: `intNorm` from `K` to `K⁺` embedded into `𝓞 K` equals `x * c(x)`. -/
theorem algebraMap_intNorm_cmMaximalReal (x : 𝓞 K) :
    algebraMap (𝓞 (ClassNumber.cmMaximalReal F K)) (𝓞 K)
        (Algebra.intNorm (𝓞 (ClassNumber.cmMaximalReal F K)) (𝓞 K) x) =
      x * RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv x :=
  algebraMap_intNorm_cmMaximalReal_aux F K x

/-- Relative norm on `T`-smoothed ray class groups `N_{K/K^+} : Cl^T(K) →* Cl^T(K^+)`. -/
def rayClassNormT :
    RayClassGroup (smoothingModulusT F K T) →*
      RayClassGroup (smoothingModulusT F (ClassNumber.cmMaximalReal F K) T) :=
  let 𝔪P := smoothingModulusT F (ClassNumber.cmMaximalReal F K) T
  let 𝔪 := smoothingModulusT F K T
  let f : integralIdealsPrimeTo 𝔪 →* integralIdealsPrimeTo 𝔪P :=
    { toFun := fun I ↦ ⟨Ideal.relNorm (𝓞 (ClassNumber.cmMaximalReal F K)) I.1, by
        rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
        obtain ⟨hIne, hIsup⟩ :=
          Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp I.2)
        refine ⟨mt Ideal.relNorm_eq_bot_iff.mp hIne, ?_⟩
        by_contra hne
        obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne
        obtain ⟨⟨P, hPp, hPlo⟩⟩ := (inferInstance : Nonempty (p.primesOver (𝓞 K)))
        have hN_le : (Ideal.relNorm (𝓞 (ClassNumber.cmMaximalReal F K)) I.1).map
            (algebraMap _ _) ≤ P :=
          Ideal.map_le_iff_le_comap.mpr (le_trans (le_trans le_sup_left hle) (hPlo.over.symm ▸ le_rfl))
        have hm_le : 𝔪.finitePart ≤ P := by
          rw [← map_rayIdealT_cmMaximalReal F K T]
          exact Ideal.map_le_iff_le_comap.mpr
            (le_trans (le_trans le_sup_right hle) (hPlo.over.symm ▸ le_rfl))
        rw [map_relNorm_cmMaximalReal F K I.1] at hN_le
        have hIc := (Modulus.isCoprimeTo_iff_sup_eq_top.mp
          (Modulus.mem_integralIdealsPrimeTo.mp
            (mapIntegralIdealsPrimeToT T (cmConjAut F K) I).2)).2
        exact hPp.ne_top (top_le_iff.mp (Ideal.isCoprime_iff_sup_eq.mp
          ((Ideal.isCoprime_iff_sup_eq.mpr hIsup).mul_left
            (Ideal.isCoprime_iff_sup_eq.mpr hIc)) ▸ sup_le hN_le hm_le))⟩
      map_one' := Subtype.ext (by simp [Ideal.one_eq_top])
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  idealClassLift ((idealClass 𝔪P).comp f) fun J hJ ↦ by
    obtain ⟨α, hα1, -, hspan⟩ := (idealClass_eq_one_iff_exists_generator J).mp hJ
    rw [MonoidHom.comp_apply, idealClass_eq_one_iff_exists_generator]
    refine ⟨Algebra.intNorm (𝓞 (ClassNumber.cmMaximalReal F K)) (𝓞 K) α, ?_,
      fun w hw ↦ by simp [𝔪P, smoothingModulusT] at hw, ?_⟩
    · let cO := RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv
      have hα_c : cO α - 1 ∈ 𝔪.finitePart := by
        rw [← map_one cO, ← map_sub, ← map_ringOfIntegers_smoothingModulusT T (cmConjAut F K)]
        exact Ideal.mem_map_of_mem cO.toRingHom hα1
      have hprod : α * cO α - 1 ∈ 𝔪.finitePart := by
        rw [show α * cO α - 1 = (α - 1) * cO α + (cO α - 1) by ring]
        exact 𝔪.finitePart.add_mem (𝔪.finitePart.mul_mem_right _ hα1) hα_c
      rw [← algebraMap_intNorm_cmMaximalReal F K α,
        show (1 : 𝓞 K) = algebraMap (𝓞 (ClassNumber.cmMaximalReal F K)) (𝓞 K) 1 from (map_one _).symm,
        ← (algebraMap (𝓞 (ClassNumber.cmMaximalReal F K)) (𝓞 K)).map_sub] at hprod
      rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := 𝓞 K) 𝔪P.finitePart, Ideal.mem_comap,
        map_rayIdealT_cmMaximalReal F K T]
      exact hprod
    · change Ideal.relNorm _ (J : Ideal (𝓞 K)) = Ideal.span {Algebra.intNorm _ _ α}
      rw [hspan, Ideal.relNorm_singleton]

/-- `rayClassNormT` maps `rayClassSubgroupS F K S T` into `rayClassSubgroupS F K⁺ S T`. -/
theorem map_rayClassSubgroupS_le_cmMaximalReal :
    (rayClassSubgroupS F K S T).map (rayClassNormT F K T) ≤
      rayClassSubgroupS F (ClassNumber.cmMaximalReal F K) S T := by
  rw [rayClassSubgroupS, MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨_, ⟨w, hw, ⟨v, hvS, hlo⟩, rfl⟩, rfl⟩
  rw [rayClassNormT, idealClassLift_idealClass]; dsimp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
  let p := w.under (𝓞 (ClassNumber.cmMaximalReal F K)); have hwp : w.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have hrel := Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal p.asIdeal
  have hp_mem : p.asIdeal ∈ integralIdealsPrimeTo (smoothingModulusT F (ClassNumber.cmMaximalReal F K) T) := by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]; refine ⟨p.ne_bot, fun q hq hdvd ↦ ?_⟩
    have hqp := p.isMaximal.eq_of_le q.isPrime.ne_top (Ideal.le_of_dvd hdvd)
    have hle : (smoothingModulusT F K T).finitePart ≤ w.asIdeal := by
      rw [← map_rayIdealT_cmMaximalReal F K T]
      exact Ideal.map_le_iff_le_comap.mpr ((Ideal.le_of_dvd ((Modulus.mem_support_iff _ q).mp hq)).trans hqp.symm.le)
    exact (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp hw)).2 w ((Modulus.mem_support_iff _ w).mpr (Ideal.dvd_iff_le.mpr hle)) dvd_rfl
  rw [show (⟨Ideal.relNorm _ w.asIdeal, _⟩ : integralIdealsPrimeTo _) = ⟨p.asIdeal, hp_mem⟩ ^ w.asIdeal.inertiaDeg _ from Subtype.ext hrel, map_pow]
  have hsub : idealClass _ ⟨p.asIdeal, hp_mem⟩ ∈ rayClassSubgroupS F (ClassNumber.cmMaximalReal F K) S T := by
    rw [rayClassSubgroupS]; exact Subgroup.subset_closure ⟨p, hp_mem, ⟨v, hvS, ⟨Ideal.ext fun x ↦ by simp [p, Ideal.under_def, ← hlo.over]⟩⟩, rfl⟩
  exact Subgroup.pow_mem _ hsub _

/-- Relative norm on `(S, T)` ray class groups `N_{K/K^+} : Cl_S^T(K) →* Cl_S^T(K^+)`. -/
def rayClassNormS :
    RayClassGroupS F K S T →* RayClassGroupS F (ClassNumber.cmMaximalReal F K) S T :=
  QuotientGroup.map (rayClassSubgroupS F K S T)
    (rayClassSubgroupS F (ClassNumber.cmMaximalReal F K) S T)
    (rayClassNormT F K T)
    (Subgroup.map_le_iff_le_comap.mp (map_rayClassSubgroupS_le_cmMaximalReal F K S T))

open scoped AdicCompletionExtension in
/-- The norm `N_{K/K^+} : Cl^T(K) →* Cl^T(K^+)` is surjective (since `K/K⁺` is ramified at
infinite places while `smoothingModulusT` has empty infinite part). -/
theorem rayClassNormT_surjective : Function.Surjective (rayClassNormT F K T) := by
  classical
  let KPlus := ClassNumber.cmMaximalReal F K; let 𝔪 := smoothingModulusT F K T; let 𝔪P := smoothingModulusT F KPlus T
  let f : IdeleClassGroup (𝓞 K) K →* RayClassGroup 𝔪P := (rayClassQuotient 𝔪P).comp (ideleClassNormMap KPlus K : IdeleClassGroup (𝓞 K) K →* IdeleClassGroup (𝓞 KPlus) KPlus)
  let g : IdeleClassGroup (𝓞 K) K →* RayClassGroup 𝔪P := (rayClassNormT F K T).comp (rayClassQuotient 𝔪)
  obtain ⟨𝔫, h𝔫⟩ := exists_raySubgroup_le_of_isOpen f.ker (by rw [show (f.ker : Set _) = (ideleClassNormMap KPlus K) ⁻¹' (raySubgroup 𝔪P : Set _) from by ext c; simp [f, ← ker_rayClassQuotient]]; exact (isOpen_raySubgroup 𝔪P).preimage (continuous_ideleClassNormMap KPlus K))
  let 𝔪' : Modulus K := ⟨𝔪.finitePart * 𝔫.finitePart, mul_ne_zero 𝔪.finitePart_ne_bot 𝔫.finitePart_ne_bot, 𝔪.infinitePart ∪ 𝔫.infinitePart⟩; have h𝔪_dvd : 𝔪 ∣ 𝔪' := Modulus.dvd_iff.mpr ⟨dvd_mul_right _ _, Finset.subset_union_left⟩
  have hfg : f = g := by
    refine ideleClassGroup_hom_ext_of_raySubgroup_le (𝔪 := 𝔪') ((raySubgroup_antitone (Modulus.dvd_iff.mpr ⟨dvd_mul_left _ _, Finset.subset_union_right⟩)).trans h𝔫)
      ((raySubgroup_antitone h𝔪_dvd).trans fun c hc ↦ by rw [← ker_rayClassQuotient 𝔪] at hc; simp [g, MonoidHom.mem_ker.mp hc]) fun w hw π hπ ↦ ?_
    have hw𝔪 : w ∉ 𝔪.support := fun h ↦ hw (Modulus.support_mono h𝔪_dvd h)
    have hprime : ∀ {E : Type} [Field E] [NumberField E] (𝔮 : Modulus E) (q : HeightOneSpectrum (𝓞 E)), q ∉ 𝔮.support → q.asIdeal ∈ integralIdealsPrimeTo 𝔮 := fun 𝔮 q hq ↦ by rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]; exact ⟨q.ne_bot, fun q' hq' hd ↦ hq ((HeightOneSpectrum.ext (q.isMaximal.eq_of_le q'.isPrime.ne_top (Ideal.le_of_dvd hd))) ▸ hq')⟩
    have hw_mem := hprime 𝔪 w hw𝔪; let v := w.under (𝓞 KPlus); have hvw : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    have hv𝔪 : v ∉ 𝔪P.support := fun hv ↦ hw𝔪 (by rw [Modulus.mem_support_iff, Ideal.dvd_iff_le, ← map_rayIdealT_cmMaximalReal F K T]; exact Ideal.map_le_iff_le_comap.mpr (Ideal.le_of_dvd ((Modulus.mem_support_iff 𝔪P v).mp hv)))
    have hv_mem := hprime 𝔪P v hv𝔪
    have hg_eq : g (IdeleClassGroup.ofAdicCompletion (𝓞 K) K w π) = (idealClass 𝔪P ⟨v.asIdeal, hv_mem⟩) ^ w.asIdeal.inertiaDeg (𝓞 KPlus) := by
      simp only [g, MonoidHom.comp_apply]; rw [rayClassQuotient_ofAdicCompletion_of_isUniformizer hπ _ (TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support ⟨w.asIdeal, hw_mem⟩), ← idealClass_apply]
      change rayClassNormT F K T (idealClass 𝔪 ⟨w.asIdeal, hw_mem⟩) = _; rw [rayClassNormT, idealClassLift_idealClass]; dsimp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← map_pow]; exact congrArg (idealClass 𝔪P) (Subtype.ext (Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal v.asIdeal))
    have hf_eq : f (IdeleClassGroup.ofAdicCompletion (𝓞 K) K w π) = (idealClass 𝔪P ⟨v.asIdeal, hv_mem⟩) ^ w.asIdeal.inertiaDeg (𝓞 KPlus) := by
      have : Finite (𝓞 KPlus ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot; have : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot; let u := TauCeti.Algebra.normUnits (v.adicCompletion KPlus) π
      have hmem : IdeleGroup.ofAdicCompletion (𝓞 KPlus) KPlus v u ∈ ideleCongrOneSubgroup 𝔪P := mem_ideleCongrOneSubgroup_iff.mpr ⟨fun v' hv' ↦ by have hne : v' ≠ v := fun he ↦ hv𝔪 ((Modulus.mem_support_iff 𝔪P v).mpr (he ▸ hv')); simp [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne v' hne], fun _ hw' ↦ by simp [𝔪P, smoothingModulusT] at hw'⟩
      have hval : Valued.v (u : v.adicCompletion KPlus) = WithZero.exp (-(w.asIdeal.inertiaDeg (𝓞 KPlus) : ℤ)) := by
        have hnorm : TauCeti.normalizedValuationWithZero (v.adicCompletion KPlus) (u : _) = TauCeti.normalizedValuationWithZero (w.adicCompletion K) (π : _) ^ TauCeti.inertiaDegree (v.adicCompletion KPlus) (w.adicCompletion K) := by simp [u, TauCeti.Algebra.coe_normUnits]
        rw [HeightOneSpectrum.normalizedValuationWithZero_adicCompletion, HeightOneSpectrum.normalizedValuationWithZero_adicCompletion, w.isUniformizer_iff_valued_eq_exp_neg_one.mp hπ, TauCeti.inertiaDegree_def, HeightOneSpectrum.finrank_residueField_adicCompletion] at hnorm
        rw [← inv_inj, hnorm, WithZero.exp_neg, inv_inv, WithZero.exp_neg, inv_inv, ← WithZero.exp_nsmul]; simp
      dsimp only [f, MonoidHom.comp_apply]; erw [ideleClassNormMap_ofAdicCompletion v w π]; rw [IdeleClassGroup.ofAdicCompletion_apply, rayClassQuotient_mk_of_mem hmem, idealClass_apply, ← map_pow]
      refine congrArg (rayClassMk 𝔪P) (Subtype.ext (Units.ext ?_))
      rw [Subgroup.coe_mk, IdeleGroup.toFiniteIdele_ofAdicCompletion, FiniteAdeleRing.toFractionalIdeal_unitsOfAdicCompletion, hval, WithZero.log_exp, neg_neg, zpow_natCast, Units.val_pow_eq_pow_val, HeightOneSpectrum.coe_unitOfPrime, Subgroup.coe_pow, Units.val_pow_eq_pow_val, Subgroup.coe_mk, TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom]
    rw [hf_eq, hg_eq]
  have hsup : (ideleClassNormMap KPlus K : IdeleClassGroup (𝓞 K) K →* IdeleClassGroup (𝓞 KPlus) KPlus).range ⊔ raySubgroup 𝔪P = ⊤ := by
    let H := (ideleClassNormMap KPlus K : IdeleClassGroup (𝓞 K) K →* IdeleClassGroup (𝓞 KPlus) KPlus).range
    have hidx : H.index = 2 := by rw [Subgroup.index_eq_card]; exact (card_ideleClassNormQuotient KPlus K).trans (finrank_cmMaximalReal_top F K)
    have hnot : ¬ raySubgroup 𝔪P ≤ H := fun hle ↦ by
      obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace KPlus)); obtain ⟨w, hcomap⟩ := InfinitePlace.comap_surjective (K := K) v; have : w.LiesOver v := ⟨by rw [← hcomap]; rfl⟩
      have hunr := (isAdmissibleModulus_iff.mpr hle).isUnramified_of_forall_ne (v := v) (fun v' hv' ↦ by simp [𝔪P, smoothingModulusT] at hv') w; rw [InfinitePlace.IsUnramified] at hunr; simp [InfinitePlace.mult, hcomap, NumberField.IsTotallyReal.isReal v] at hunr
    have hmul := Subgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ raySubgroup 𝔪P); rw [hidx] at hmul
    rcases (Nat.dvd_prime Nat.prime_two).mp ⟨_, hmul.symm⟩ with h | h; · exact absurd h (fun h1 ↦ hnot (sup_le_iff.mp (Subgroup.relIndex_eq_one.mp h1)).2)
    · rw [h] at hmul; exact Subgroup.index_eq_one.mp (Nat.eq_of_mul_eq_mul_left (by omega) (hmul.trans (mul_one 2).symm))
  intro y; obtain ⟨c, rfl⟩ := rayClassQuotient_surjective 𝔪P y; obtain ⟨_, ⟨x, rfl⟩, r, hr, rfl⟩ := Subgroup.mem_sup.mp (hsup ▸ Subgroup.mem_top c)
  have hr1 : rayClassQuotient 𝔪P r = 1 := MonoidHom.mem_ker.mp ((ker_rayClassQuotient 𝔪P).symm ▸ hr); rw [map_mul, hr1, mul_one]; exact ⟨rayClassQuotient 𝔪 x, (DFunLike.congr_fun hfg x).symm⟩

/-- The norm `N_{K/K^+} : Cl_S^T(K) →* Cl_S^T(K^+)` is surjective. -/
theorem rayClassNormS_surjective : Function.Surjective (rayClassNormS F K S T) := fun y ↦ by
  obtain ⟨y', rfl⟩ := QuotientGroup.mk_surjective y; obtain ⟨x, rfl⟩ := rayClassNormT_surjective F K T y'; exact ⟨QuotientGroup.mk x, rfl⟩

omit [IsAbelianGalois F K] in
private theorem integralIdealsPrimeTo_map {I : Ideal (𝓞 (ClassNumber.cmMaximalReal F K))} (hI : I ∈ integralIdealsPrimeTo (smoothingModulusT F (ClassNumber.cmMaximalReal F K) T)) :
    I.map (algebraMap (𝓞 (ClassNumber.cmMaximalReal F K)) (𝓞 K)) ∈ integralIdealsPrimeTo (smoothingModulusT F K T) := by
  rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top] at hI ⊢
  exact ⟨mt (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).mp hI.1, by rw [← map_rayIdealT_cmMaximalReal F K T, ← Ideal.map_sup, hI.2, Ideal.map_top]⟩

private def rayClassExtT : RayClassGroup (smoothingModulusT F (ClassNumber.cmMaximalReal F K) T) →* RayClassGroup (smoothingModulusT F K T) :=
  let 𝔪 := smoothingModulusT F K T
  let f : integralIdealsPrimeTo (smoothingModulusT F (ClassNumber.cmMaximalReal F K) T) →* integralIdealsPrimeTo 𝔪 :=
    { toFun := fun I ↦ ⟨I.1.map _, integralIdealsPrimeTo_map F K T I.2⟩, map_one' := Subtype.ext (by simp [Ideal.one_eq_top, Ideal.map_top]), map_mul' := fun _ _ ↦ Subtype.ext (Ideal.map_mul _ _ _) }
  idealClassLift ((idealClass 𝔪).comp f) fun J hJ ↦ by
    obtain ⟨α, hα1, -, hspan⟩ := (idealClass_eq_one_iff_exists_generator J).mp hJ; rw [MonoidHom.comp_apply, idealClass_eq_one_iff_exists_generator]
    refine ⟨algebraMap _ _ α, ?_, fun w hw ↦ by simp [𝔪, smoothingModulusT] at hw, ?_⟩
    · rw [← map_one (algebraMap (𝓞 (ClassNumber.cmMaximalReal F K)) (𝓞 K)), ← map_sub, ← map_rayIdealT_cmMaximalReal F K T]; exact Ideal.mem_map_of_mem _ hα1
    · change Ideal.map _ (J : Ideal (𝓞 (ClassNumber.cmMaximalReal F K))) = Ideal.span {algebraMap _ _ α}; rw [hspan, Ideal.map_span, Set.image_singleton]

private theorem rayClassExtT_rayClassNormT (y : RayClassGroup (smoothingModulusT F K T)) : rayClassExtT F K T (rayClassNormT F K T y) = y * rayClassAutT T (cmConjAut F K) y := by
  obtain ⟨I, rfl⟩ := idealClass_surjective _ y; simp only [rayClassExtT, rayClassNormT, idealClassLift_idealClass, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, rayClassAutT_idealClass, ← idealClass_mul]; exact congrArg (idealClass _) (Subtype.ext (map_relNorm_cmMaximalReal F K I.1))

omit [IsAbelianGalois F K] in
private theorem map_rayClassSubgroupS_ext_le : (rayClassSubgroupS F (ClassNumber.cmMaximalReal F K) S T).map (rayClassExtT F K T) ≤ rayClassSubgroupS F K S T := by
  classical
  rw [rayClassSubgroupS, MonoidHom.map_closure, Subgroup.closure_le]; rintro _ ⟨_, ⟨p, hp, ⟨v, hvS, hlo⟩, rfl⟩, rfl⟩
  change rayClassExtT F K T (idealClass _ ⟨p.asIdeal, hp⟩) ∈ rayClassSubgroupS F K S T; rw [rayClassExtT, idealClassLift_idealClass]; dsimp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
  let 𝔪 := smoothingModulusT F K T; let J := p.asIdeal.map (algebraMap (𝓞 (ClassNumber.cmMaximalReal F K)) (𝓞 K)); have hJ_mem := integralIdealsPrimeTo_map F K T hp
  have hJ0 : J ≠ 0 := by rw [Ideal.zero_eq_bot]; exact (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp hJ_mem)).1
  let Ff := UniqueFactorizationMonoid.normalizedFactors J; have hprod : Ff.prod = J := associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hJ0)
  have hfac : ∀ Q ∈ Ff, Q ∈ integralIdealsPrimeTo 𝔪 ∧ ∃ q : HeightOneSpectrum (𝓞 K), q.asIdeal = Q ∧ q ∈ primesOverFinset F K S := fun Q hQ ↦ by
    have hQi := UniqueFactorizationMonoid.irreducible_of_normalized_factor Q hQ; have hQp := Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hQi); have hQdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ
    let q : HeightOneSpectrum (𝓞 K) := ⟨Q, hQp, hQi.ne_zero⟩; have hqp : q.asIdeal.LiesOver p.asIdeal := ⟨p.isMaximal.eq_of_le (Ideal.IsPrime.comap _).ne_top (Ideal.map_le_iff_le_comap.mp (Ideal.le_of_dvd hQdvd))⟩
    exact ⟨by rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]; exact ⟨hQi.ne_zero, fun r hr hrd ↦ (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp hJ_mem)).2 r hr (hrd.trans hQdvd)⟩, q, rfl, ⟨v, hvS, Ideal.LiesOver.trans q.asIdeal p.asIdeal v.asIdeal⟩⟩
  suffices ∀ (M : Multiset (Ideal (𝓞 K))) (hM : M.prod ∈ integralIdealsPrimeTo 𝔪), (∀ Q ∈ M, Q ∈ integralIdealsPrimeTo 𝔪 ∧ ∃ q : HeightOneSpectrum (𝓞 K), q.asIdeal = Q ∧ q ∈ primesOverFinset F K S) → idealClass 𝔪 ⟨M.prod, hM⟩ ∈ rayClassSubgroupS F K S T by convert this Ff (hprod ▸ hJ_mem) hfac using 2; exact Subtype.ext hprod.symm
  intro M; induction M using Multiset.induction_on with
  | empty => intro hM _; rw [show (⟨_, hM⟩ : integralIdealsPrimeTo 𝔪) = 1 from Subtype.ext (by simp [Ideal.one_eq_top]), map_one]; exact one_mem _
  | cons Q M ih =>
    intro hM hQM; have hQ := hQM Q (Multiset.mem_cons_self Q M)
    have hM' : M.prod ∈ integralIdealsPrimeTo 𝔪 := by rw [Multiset.prod_cons] at hM; rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff] at hM ⊢; exact ⟨right_ne_zero_of_mul hM.1, fun r hr hd ↦ hM.2 r hr (hd.trans (dvd_mul_left _ _))⟩
    rw [show (⟨(Q ::ₘ M).prod, hM⟩ : integralIdealsPrimeTo 𝔪) = ⟨Q, hQ.1⟩ * ⟨M.prod, hM'⟩ from Subtype.ext (Multiset.prod_cons Q M), map_mul]; obtain ⟨q, rfl, hqS⟩ := hQ.2; exact (rayClassSubgroupS F K S T).mul_mem (Subgroup.subset_closure ⟨q, hQ.1, hqS, rfl⟩) (ih hM' fun R hR ↦ hQM R (Multiset.mem_cons_of_mem hR))

omit [IsAbelianGalois F K] in
private theorem valuation_cmConjAut (Q : HeightOneSpectrum (𝓞 K)) (x : K) : Q.valuation K (cmConjAut F K x) = (actPlace (cmConjAut F K) Q).valuation K x := by
  let cO := RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv; have h1 := HeightOneSpectrum.valuation_ringEquivOfRingEquiv (K := K) (K' := K) cO (asIdeal_actPlace (cmConjAut F K) Q) (cmConjAut F K x)
  have hfrac : (IsFractionRing.ringEquivOfRingEquiv cO : K ≃+* K) (cmConjAut F K x) = x := by
    obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (cmConjAut F K x); rw [← hab, map_div₀, IsFractionRing.ringEquivOfRingEquiv_algebraMap, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    change cmConjAut F K (algebraMap (𝓞 K) K a) / cmConjAut F K (algebraMap (𝓞 K) K b) = x; rw [← map_div₀, hab]; exact AlgEquiv.ext_iff.mp (cmConjAut_mul_self F K) x
  rw [hfrac] at h1; exact h1.symm

open scoped nonZeroDivisors in
/-- When `c_K ∈ I_Q(K/F)` for every prime `Q` above `S` and `T` satisfies Condition (1),
`ker(N_{K/K^+} : Cl_S^T(K) → Cl_S^T(K^+)) = ker(1 + c_K)` (BS2 `L357`). -/
theorem ker_rayClassNormS_eq_ker_one_add_conj
    (hST : Disjoint S T)
    (hT_unram : ∀ v ∈ T, Algebra.IsUnramifiedIn (𝓞 K) v.asIdeal)
    (hT_cond1 : NoRootsOfUnityCongOne F K T)
    (hS_inert : ∀ v ∈ S, ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q.LiesOver v.asIdeal →
      ∀ a : 𝓞 K, RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv a - a ∈ Q) :
    (rayClassNormS F K S T).ker =
      (MonoidHom.id (RayClassGroupS F K S T) * rayClassAutS F K S T (cmConjAut F K)).ker := by
  classical
  let _ := hT_unram; let KPlus := ClassNumber.cmMaximalReal F K; let 𝔪 := smoothingModulusT F K T; let 𝔪P := smoothingModulusT F KPlus T; let cO := RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv
  ext y; obtain ⟨y₀, rfl⟩ := QuotientGroup.mk_surjective y; simp only [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.id_apply]
  change QuotientGroup.mk (rayClassNormT F K T y₀) = 1 ↔ QuotientGroup.mk (y₀ * rayClassAutT T (cmConjAut F K) y₀) = 1
  rw [QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff, ← rayClassExtT_rayClassNormT F K T y₀]; refine ⟨fun h ↦ map_rayClassSubgroupS_ext_le F K S T ⟨_, h, rfl⟩, fun h ↦ ?_⟩
  generalize hx : rayClassNormT F K T y₀ = x at h ⊢; clear hx y₀; obtain ⟨I, rfl⟩ := idealClass_surjective 𝔪P x
  have hS_c : ∀ Q ∈ primesOverFinset F K S, actPlace (cmConjAut F K) Q = Q := fun Q ⟨v, hvS, hlo⟩ ↦ HeightOneSpectrum.ext ((actPlace (cmConjAut F K) Q).isMaximal.eq_of_le Q.isPrime.ne_top (by rw [asIdeal_actPlace]; exact Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by simpa using Q.asIdeal.add_mem (hS_inert v hvS Q.asIdeal Q.isPrime hlo a) ha))
  have hD_ex : ∀ c ∈ rayClassSubgroupS F K S T, ∃ D : idealsPrimeTo 𝔪, rayClassMk 𝔪 D = c ∧ ∀ Q ∉ primesOverFinset F K S, FractionalIdeal.count K Q (D.1 : FractionalIdeal (𝓞 K)⁰ K) = 0 := fun c hc ↦ by
    rw [rayClassSubgroupS] at hc; induction hc using Subgroup.closure_induction with
    | mem _ hz => obtain ⟨Q, hQ, hQS, rfl⟩ := hz; exact ⟨TauCeti.NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support ⟨Q.asIdeal, hQ⟩, (idealClass_apply 𝔪 _).symm, fun Q' hQ' ↦ by rw [Subgroup.coe_mk, TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom, FractionalIdeal.count_maximal]; exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hQ' (heq ▸ hQS))⟩
    | one => exact ⟨1, map_one _, fun Q _ ↦ by rw [OneMemClass.coe_one, Units.val_one, FractionalIdeal.count_one]⟩
    | mul _ _ _ _ ha hb => obtain ⟨D₁, rfl, hD₁⟩ := ha; obtain ⟨D₂, rfl, hD₂⟩ := hb; exact ⟨D₁ * D₂, map_mul _ _ _, fun Q hQ ↦ by rw [Subgroup.coe_mul, Units.val_mul, FractionalIdeal.count_mul _ _ (Units.ne_zero _) (Units.ne_zero _), hD₁ Q hQ, hD₂ Q hQ, add_zero]⟩
    | inv _ _ ha => obtain ⟨D, rfl, hD⟩ := ha; exact ⟨D⁻¹, map_inv _ _, fun Q hQ ↦ by rw [Subgroup.coe_inv, Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, hD Q hQ, neg_zero]⟩
  obtain ⟨D, hD_eq, hD_supp⟩ := hD_ex _ h; let J_id : integralIdealsPrimeTo 𝔪 := ⟨I.1.map (algebraMap (𝓞 KPlus) (𝓞 K)), integralIdealsPrimeTo_map F K T I.2⟩; let J := TauCeti.NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support J_id
  have hJ_eq : rayClassMk 𝔪 J = rayClassExtT F K T (idealClass 𝔪P I) := by rw [rayClassExtT, idealClassLift_idealClass, MonoidHom.comp_apply, idealClass_apply]; exact congrArg (rayClassMk 𝔪) (Subtype.ext (Units.ext (by simp [J, J_id, KPlus, TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom])))
  obtain ⟨α, hα_cong, hα_id⟩ := mem_ray_iff.mp (by rw [← rayClassMk_eq_one_iff, map_mul, map_inv, hJ_eq, hD_eq, mul_inv_cancel] : J * D⁻¹ ∈ ray 𝔪)
  have hval_c : ∀ Q : HeightOneSpectrum (𝓞 K), Q.valuation K (cmConjAut F K (α : K)) = Q.valuation K (α : K) := fun Q ↦ by
    rw [valuation_cmConjAut F K Q (α : K)]; by_cases hQS : Q ∈ primesOverFinset F K S; · rw [hS_c Q hQS]
    have hcQ : actPlace (cmConjAut F K) Q ∉ primesOverFinset F K S := fun hc ↦ by
      have hccQ : actPlace (cmConjAut F K) (actPlace (cmConjAut F K) Q) = Q := HeightOneSpectrum.ext (by rw [asIdeal_actPlace, asIdeal_actPlace, Ideal.map_map]; exact (congrArg (fun φ : 𝓞 K →+* 𝓞 K ↦ Ideal.map φ Q.asIdeal) (RingHom.ext fun x ↦ Subtype.ext (AlgEquiv.ext_iff.mp (cmConjAut_mul_self F K) (x : K)))).trans (Ideal.map_id Q.asIdeal))
      exact hQS (hccQ ▸ actPlace_mem_primesOverFinset (cmConjAut F K) hc)
    have hJ_c : FractionalIdeal.count K (actPlace (cmConjAut F K) Q) (J.1 : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.count K Q (J.1 : FractionalIdeal (𝓞 K)⁰ K) := by
      have hJ0_ne : J_id.1 ≠ 0 := by rw [Ideal.zero_eq_bot]; exact (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp J_id.2)).1
      have hJ0_c : Ideal.map cO J_id.1 = J_id.1 := by change Ideal.map cO.toRingHom (I.1.map (algebraMap (𝓞 KPlus) (𝓞 K))) = _; rw [Ideal.map_map]; congr 1; exact RingHom.ext fun z ↦ Subtype.ext (z.1.2 ⟨cmConjAut F K, Subgroup.mem_zpowers _⟩)
      rw [TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom, FractionalIdeal.count_coeIdeal _ _ hJ0_ne, FractionalIdeal.count_coeIdeal _ _ hJ0_ne]
      have h := Ideal.count_factors_map_of_ringEquiv cO (p := Q.asIdeal) (I := J_id.1); rw [show Ideal.map cO Q.asIdeal = (actPlace (cmConjAut F K) Q).asIdeal from (asIdeal_actPlace (cmConjAut F K) Q).symm, hJ0_c] at h; exact congrArg ((↑) : ℕ → ℤ) h
    have hcnt : FractionalIdeal.count K (actPlace (cmConjAut F K) Q) (toPrincipalIdeal (𝓞 K) K α : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.count K Q (toPrincipalIdeal (𝓞 K) K α : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [hα_id, Subgroup.coe_mul, Units.val_mul, Subgroup.coe_inv, Units.val_inv_eq_inv_val, FractionalIdeal.count_mul _ _ (Units.ne_zero _) (inv_ne_zero (Units.ne_zero _)), FractionalIdeal.count_mul _ _ (Units.ne_zero _) (inv_ne_zero (Units.ne_zero _)), FractionalIdeal.count_inv, FractionalIdeal.count_inv, hD_supp _ hcQ, hD_supp _ hQS, neg_zero, add_zero, add_zero, hJ_c]
    rw [FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation, FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation, neg_inj] at hcnt
    rw [← WithZero.exp_log ((map_ne_zero ((actPlace (cmConjAut F K) Q).valuation K)).mpr α.ne_zero), ← WithZero.exp_log ((map_ne_zero (Q.valuation K)).mpr α.ne_zero), hcnt]
  let u : Kˣ := Units.map (cmConjAut F K).toRingEquiv.toMonoidHom α * α⁻¹
  obtain ⟨u₀, hu₀⟩ := (FractionalIdeal.toPrincipalIdeal_eq_one_iff u).mp (FractionalIdeal.units_ext_count fun Q : HeightOneSpectrum (𝓞 K) ↦ by rw [FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation, show Q.valuation K (u : K) = 1 from by simp only [u, Units.val_mul, Units.coe_map, Units.val_inv_eq_inv_val, map_mul, map_inv₀]; change Q.valuation K (cmConjAut F K (α : K)) * (Q.valuation K (α : K))⁻¹ = 1; rw [hval_c Q, mul_inv_cancel₀ ((map_ne_zero (Q.valuation K)).mpr α.ne_zero)], WithZero.log_one, neg_zero, Units.val_one, FractionalIdeal.count_one])
  have hαc_cong : IsCongrOne 𝔪 (Units.map (cmConjAut F K).toRingEquiv.toMonoidHom α) := by
    rw [isCongrOne_iff]; refine ⟨fun w hw ↦ ?_, fun w hw ↦ by simp [𝔪, smoothingModulusT] at hw⟩
    have hw' : (actPlace (cmConjAut F K) w).asIdeal ∣ 𝔪.finitePart := by rw [← map_ringOfIntegers_smoothingModulusT T (cmConjAut F K), asIdeal_actPlace]; exact Ideal.dvd_iff_le.mpr (Ideal.map_mono (Ideal.le_of_dvd hw))
    have hexp : 𝔪.exponent (actPlace (cmConjAut F K) w) = 𝔪.exponent w := by rw [Modulus.exponent_def, Modulus.exponent_def]; have h := Ideal.count_factors_map_of_ringEquiv cO (p := w.asIdeal) (I := 𝔪.finitePart); rw [show Ideal.map cO w.asIdeal = (actPlace (cmConjAut F K) w).asIdeal from (asIdeal_actPlace (cmConjAut F K) w).symm, show Ideal.map cO 𝔪.finitePart = 𝔪.finitePart from map_ringOfIntegers_smoothingModulusT T (cmConjAut F K)] at h; exact h
    rw [Units.coe_map]; change w.valuation K (cmConjAut F K (α : K) - 1) ≤ WithZero.exp (-(𝔪.exponent w : ℤ)); rw [show w.valuation K (cmConjAut F K (α : K) - 1) = (actPlace (cmConjAut F K) w).valuation K ((α : K) - 1) from by simpa only [map_sub, map_one] using valuation_cmConjAut F K w ((α : K) - 1), ← hexp]; exact hα_cong.valuation_sub_one_le hw'
  have hu₀_mem : u₀ ∈ ClassNumber.smoothUnitsT F K T := by rw [ClassNumber.smoothUnitsT, mem_unitsCongruenceSubgroup, ← mem_congruenceSubgroup]; convert (congruenceSubgroup 𝔪).mul_mem (mem_congruenceSubgroup.mpr hαc_cong) ((congruenceSubgroup 𝔪).inv_mem (mem_congruenceSubgroup.mpr hα_cong))
  have hu₀_sq : u₀ ^ 2 = 1 := by
    apply Units.ext; apply NumberField.RingOfIntegers.coe_injective
    have hc_u : cmConjAut F K (u : K) = (u : K) := by rw [show cmConjAut F K (u : K) = (RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv u₀ : 𝓞 K) from by rw [← hu₀]; rfl, ← hu₀]; exact congrArg (fun z : (𝓞 K)ˣ ↦ (z : K)) ((NumberField.IsCMField.unitsComplexConj_eq_self_iff K u₀).mpr (ClassNumber.smoothUnitsT_le_realUnits F K T hT_cond1 hu₀_mem))
    have hcu_mul : cmConjAut F K (u : K) * (u : K) = 1 := by simp only [u, Units.val_mul, Units.coe_map, Units.val_inv_eq_inv_val, map_mul, map_inv₀]; change cmConjAut F K (cmConjAut F K (α : K)) * (cmConjAut F K (α : K))⁻¹ * (cmConjAut F K (α : K) * (α : K)⁻¹) = 1; have hcc : cmConjAut F K (cmConjAut F K (α : K)) = (α : K) := AlgEquiv.ext_iff.mp (cmConjAut_mul_self F K) (α : K); rw [hcc]; field_simp [α.ne_zero, (map_ne_zero (cmConjAut F K)).mpr α.ne_zero]
    rw [hc_u] at hcu_mul; simpa [pow_two, ← hu₀] using hcu_mul
  have hu₀_one : u₀ = 1 := by have hinf : u₀ ∈ ClassNumber.smoothUnitsT F K T ⊓ NumberField.Units.torsion K := ⟨hu₀_mem, (CommGroup.mem_torsion u₀).mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, hu₀_sq⟩)⟩; rwa [ClassNumber.smoothUnitsT_inf_torsion_eq_bot F K T hT_cond1, Subgroup.mem_bot] at hinf
  have hα_fix : cmConjAut F K (α : K) = (α : K) := eq_of_mul_inv_eq_one (by simpa [u] using congrArg Units.val (by rw [← hu₀, hu₀_one, map_one] : u = 1))
  have hα_in : (α : K) ∈ KPlus := by
    dsimp only [KPlus, ClassNumber.cmMaximalReal]; rw [IntermediateField.mem_fixedField_iff]; intro σ hσ; obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
    have hz : ∀ m : ℕ, (cmConjAut F K ^ m) (α : K) = (α : K) := fun m ↦ by induction m with | zero => rfl | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hα_fix]
    cases n with | ofNat m => simpa using hz m | negSucc m => rw [zpow_negSucc, ← inv_pow, inv_eq_of_mul_eq_one_right (cmConjAut_mul_self F K)]; exact hz (m + 1)
  let αPlus : KPlusˣ := Units.mk0 ⟨(α : K), hα_in⟩ (Subtype.coe_ne_coe.mp α.ne_zero); have hαPlus_eq : Units.map (algebraMap KPlus K).toMonoidHom αPlus = α := Units.ext rfl
  have hαPlus_pt : αPlus ∈ primeToSubgroup 𝔪P := by
    rw [mem_primeToSubgroup]; intro p hp; obtain ⟨⟨w₀, hw₀p, hw₀lo⟩⟩ := (inferInstance : Nonempty (p.asIdeal.primesOver (𝓞 K))); let w : HeightOneSpectrum (𝓞 K) := ⟨w₀, hw₀p, Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot w₀⟩
    have hw_dvd : w.asIdeal ∣ 𝔪.finitePart := by rw [Ideal.dvd_iff_le, ← map_rayIdealT_cmMaximalReal F K T]; exact Ideal.map_le_iff_le_comap.mpr ((Ideal.le_of_dvd hp).trans (hw₀lo.over.symm ▸ le_rfl))
    have hw1 : w.valuation K (algebraMap KPlus K (αPlus : KPlus)) = 1 := by simpa [← hαPlus_eq] using hα_cong.valuation_eq_one hw_dvd
    rw [← HeightOneSpectrum.valuation_liesOver K p w (αPlus : KPlus)] at hw1; have hlog := congrArg WithZero.log hw1; rw [WithZero.log_pow, WithZero.log_one, nsmul_eq_mul, mul_eq_zero] at hlog
    rw [← WithZero.exp_log ((map_ne_zero (p.valuation KPlus)).mpr αPlus.ne_zero), hlog.resolve_left (Int.natCast_ne_zero.mpr (Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal p.ne_bot).ne'), WithZero.exp_zero]
  have hαPlus_cong : IsCongrOne 𝔪P αPlus := by
    obtain ⟨a, b, xa, xb, ha, hb, hxeq⟩ := exists_primeToSubgroup_eq_mul ⟨αPlus, hαPlus_pt⟩; have h1 : ((xa : KPlusˣ) : KPlus) = ((xb : KPlusˣ) : KPlus) * (αPlus : KPlus) := by simpa using congrArg (fun z : primeToSubgroup 𝔪P ↦ ((z : KPlusˣ) : KPlus)) hxeq
    have habP : a - b ∈ 𝔪P.finitePart := by
      rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := 𝓞 K) 𝔪P.finitePart, Ideal.mem_comap, map_rayIdealT_cmMaximalReal F K T]; refine Modulus.mem_finitePart_of_forall_mem_pow_exponent 𝔪 fun w hw ↦ ?_; rw [← w.intValuation_le_pow_iff_mem, ← w.valuation_of_algebraMap (K := K)]
      have hsub_eq : algebraMap (𝓞 K) K (algebraMap (𝓞 KPlus) (𝓞 K) (a - b)) = algebraMap KPlus K ((xb : KPlusˣ) : KPlus) * ((α : K) - 1) := by rw [← IsScalarTower.algebraMap_apply (𝓞 KPlus) (𝓞 K) K, IsScalarTower.algebraMap_apply (𝓞 KPlus) KPlus K, map_sub, ha, hb, h1, ← hαPlus_eq]; simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_sub, map_mul]; ring
      have hxb_val : w.valuation K (algebraMap KPlus K ((xb : KPlusˣ) : KPlus)) = 1 := by
        have hp_le : 𝔪P.finitePart ≤ (w.under (𝓞 KPlus)).asIdeal := by rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := 𝓞 K) 𝔪P.finitePart]; exact Ideal.comap_mono (by rw [map_rayIdealT_cmMaximalReal F K T]; exact Ideal.le_of_dvd hw)
        rw [← HeightOneSpectrum.valuation_liesOver K (w.under (𝓞 KPlus)) w ((xb : KPlusˣ) : KPlus), mem_primeToSubgroup.mp xb.2 (w.under (𝓞 KPlus)) (Ideal.dvd_iff_le.mpr hp_le), one_pow]
      change w.valuation K (algebraMap (𝓞 K) K (algebraMap (𝓞 KPlus) (𝓞 K) (a - b))) ≤ _; rw [hsub_eq, map_mul, hxb_val, one_mul]; exact hα_cong.valuation_sub_one_le hw
    rw [isCongrOne_iff]; refine ⟨fun p hp ↦ ?_, fun w hw ↦ by simp [𝔪P, smoothingModulusT] at hw⟩
    have hmul := congrArg (p.valuation KPlus) (by rw [map_sub, ha, hb, h1]; ring : ((αPlus : KPlus) - 1) * ((xb : KPlusˣ) : KPlus) = algebraMap (𝓞 KPlus) KPlus (a - b))
    rw [map_mul, mem_primeToSubgroup.mp xb.2 p hp, mul_one, p.valuation_of_algebraMap] at hmul; rw [hmul, p.intValuation_le_pow_iff_mem]; exact (Ideal.le_of_dvd (𝔪P.pow_exponent_dvd_finitePart p)) habP
  let α_id : idealsPrimeTo 𝔪P := ⟨toPrincipalIdeal (𝓞 KPlus) KPlus αPlus, hαPlus_cong.toPrincipalIdeal_mem_idealsPrimeTo⟩; let L : idealsPrimeTo 𝔪P := TauCeti.NumberFieldArithmetic.integralIdealsAwayHom KPlus 𝔪P.support I * α_id⁻¹
  have hL_supp : ∀ p ∉ primesOverFinset F KPlus S, FractionalIdeal.count KPlus p (L.1 : FractionalIdeal (𝓞 KPlus)⁰ KPlus) = 0 := by
    intro p hpS; obtain ⟨⟨w₀, hw₀p, hw₀lo⟩⟩ := (inferInstance : Nonempty (p.asIdeal.primesOver (𝓞 K))); let w : HeightOneSpectrum (𝓞 K) := ⟨w₀, hw₀p, Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot w₀⟩; have hw_lo : w.asIdeal.LiesOver p.asIdeal := hw₀lo
    have hwS : w ∉ primesOverFinset F K S := fun ⟨v, hvS, hvw⟩ ↦ hpS ⟨v, hvS, ⟨by rw [hvw.over, hw_lo.over]; ext z; simp [IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 KPlus) (𝓞 K)]⟩⟩
    have hα_cnt : FractionalIdeal.count K w (toPrincipalIdeal (𝓞 K) K α : FractionalIdeal (𝓞 K)⁰ K) = (w.asIdeal.ramificationIdx (𝓞 KPlus) : ℤ) * FractionalIdeal.count KPlus p (toPrincipalIdeal (𝓞 KPlus) KPlus αPlus : FractionalIdeal (𝓞 KPlus)⁰ KPlus) := by rw [FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation, FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation, ← hαPlus_eq]; change -(WithZero.log (w.valuation K (algebraMap KPlus K (αPlus : KPlus)))) = _; rw [← HeightOneSpectrum.valuation_liesOver K p w (αPlus : KPlus), WithZero.log_pow, nsmul_eq_mul, mul_neg]
    have hJ_cnt : FractionalIdeal.count K w (J.1 : FractionalIdeal (𝓞 K)⁰ K) = (w.asIdeal.ramificationIdx (𝓞 KPlus) : ℤ) * FractionalIdeal.count KPlus p ((I : Ideal (𝓞 KPlus)) : FractionalIdeal (𝓞 KPlus)⁰ KPlus) := by
      have hI0 : (I : Ideal (𝓞 KPlus)) ≠ 0 := by rw [Ideal.zero_eq_bot]; exact (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp I.2)).1
      have hJ0 : J_id.1 ≠ 0 := by rw [Ideal.zero_eq_bot]; exact (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp J_id.2)).1
      rw [TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom, FractionalIdeal.count_coeIdeal _ _ hJ0, FractionalIdeal.count_coeIdeal _ _ hI0, Ideal.count_associates_factors_eq hJ0 w.isPrime w.ne_bot, Ideal.count_associates_factors_eq hI0 p.isPrime p.ne_bot, w.count_normalizedFactors_eq_multiplicity hJ0, p.count_normalizedFactors_eq_multiplicity hI0]
      have hmult := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul (R := 𝓞 KPlus) (S := 𝓞 K) (I := I.1) hI0 p.irreducible w.irreducible w.ne_bot; rw [Ideal.ramificationIdx'_eq_ramificationIdx p.asIdeal w.asIdeal p.ne_bot, (FiniteMultiplicity.of_prime_left p.prime hI0).emultiplicity_eq_multiplicity, (FiniteMultiplicity.of_prime_left w.prime hJ0).emultiplicity_eq_multiplicity] at hmult; exact_mod_cast (ENat.natCast_inj.mp hmult)
    have hcnt_eq : FractionalIdeal.count K w (toPrincipalIdeal (𝓞 K) K α : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.count K w (J.1 : FractionalIdeal (𝓞 K)⁰ K) := by rw [hα_id, Subgroup.coe_mul, Units.val_mul, Subgroup.coe_inv, Units.val_inv_eq_inv_val, FractionalIdeal.count_mul _ _ (Units.ne_zero _) (inv_ne_zero (Units.ne_zero _)), FractionalIdeal.count_inv, hD_supp w hwS, neg_zero, add_zero]
    rw [hα_cnt, hJ_cnt] at hcnt_eq; have hIp := mul_left_cancel₀ (Int.natCast_ne_zero.mpr (Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal p.ne_bot).ne') hcnt_eq
    simp only [L, Subgroup.coe_mul, Units.val_mul, Subgroup.coe_inv, Units.val_inv_eq_inv_val, TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom, α_id]; rw [FractionalIdeal.count_mul _ _ (by rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]; exact (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp I.2)).1) (inv_ne_zero (Units.ne_zero _)), FractionalIdeal.count_inv, hIp, add_neg_cancel]
  have hp_supp : ∀ p ∈ primesOverFinset F KPlus S, p ∉ 𝔪P.support := fun p ⟨v, hvS, hlo⟩ hp_m ↦ by obtain ⟨t, htT, htle⟩ := (Ideal.IsPrime.prod_le p.isPrime).mp (Ideal.le_of_dvd ((Modulus.mem_support_iff _ p).mp hp_m)); have hlo_t : p.asIdeal.LiesOver t.asIdeal := ⟨t.isMaximal.eq_of_le (Ideal.IsPrime.comap _).ne_top (Ideal.map_le_iff_le_comap.mp htle)⟩; exact (Finset.disjoint_left.mp hST hvS) (HeightOneSpectrum.ext (hlo_t.over.trans hlo.over.symm) ▸ htT)
  have hsub_le : Subgroup.closure ((fun p : HeightOneSpectrum (𝓞 KPlus) ↦ p.unitOfPrime KPlus) '' primesOverFinset F KPlus S) ≤ idealsPrimeTo 𝔪P := by rw [Subgroup.closure_le]; rintro _ ⟨p, hpS, rfl⟩; change p.unitOfPrime KPlus ∈ TauCeti.NumberFieldArithmetic.idealsAway KPlus 𝔪P.support; rw [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff]; intro q hq; rw [HeightOneSpectrum.coe_unitOfPrime, FractionalIdeal.count_maximal]; exact ite_eq_right_iff.mpr fun heq ↦ (hp_supp p hpS (heq ▸ hq)).elim
  have hφ_le : ∀ x ∈ Subgroup.closure ((fun p : HeightOneSpectrum (𝓞 KPlus) ↦ p.unitOfPrime KPlus) '' primesOverFinset F KPlus S), ∀ hx : x ∈ idealsPrimeTo 𝔪P, rayClassMk 𝔪P ⟨x, hx⟩ ∈ rayClassSubgroupS F KPlus S T := by
    intro x hx; induction hx using Subgroup.closure_induction with
    | mem _ hz => intro _; obtain ⟨p, hpS, rfl⟩ := hz; have hp_mem : p.asIdeal ∈ integralIdealsPrimeTo 𝔪P := by rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]; exact ⟨p.ne_bot, fun q hq hd ↦ hp_supp p hpS ((HeightOneSpectrum.ext (p.isMaximal.eq_of_le q.isPrime.ne_top (Ideal.le_of_dvd hd))) ▸ hq)⟩
                  refine Subgroup.subset_closure ⟨p, hp_mem, hpS, by rw [idealClass_apply]; congr 1; apply Subtype.ext; apply Units.ext; exact (HeightOneSpectrum.coe_unitOfPrime p KPlus).trans (TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪P.support ⟨p.asIdeal, hp_mem⟩).symm⟩
    | one => intro hx'; rw [show (⟨1, hx'⟩ : idealsPrimeTo 𝔪P) = 1 from rfl, map_one]; exact one_mem _
    | mul _ _ ha hb iha ihb => intro hab; rw [show (⟨_ * _, hab⟩ : idealsPrimeTo 𝔪P) = ⟨_, hsub_le ha⟩ * ⟨_, hsub_le hb⟩ from rfl, map_mul]; exact (rayClassSubgroupS F KPlus S T).mul_mem (iha _) (ihb _)
    | inv _ ha iha => intro ha'; rw [show (⟨_⁻¹, ha'⟩ : idealsPrimeTo 𝔪P) = (⟨_, hsub_le ha⟩ : idealsPrimeTo 𝔪P)⁻¹ from rfl, map_inv]; exact (rayClassSubgroupS F KPlus S T).inv_mem (iha _)
  have hL_ray := hφ_le _ (FractionalIdeal.mem_closure_unitOfPrime_of_count_eq_zero (T := primesOverFinset F KPlus S) (I := L.1) hL_supp) L.2
  have hα_one : rayClassMk 𝔪P α_id = 1 := rayClassMk_eq_one_iff.mpr (mem_ray_iff.mpr ⟨αPlus, hαPlus_cong, rfl⟩)
  rwa [show idealClass 𝔪P I = rayClassMk 𝔪P L by simp only [L, map_mul, map_inv, hα_one, inv_one, mul_one, idealClass_apply]]

/-- Cardinality relation `#(Cl_S^T(K) / (1 + c_K) Cl_S^T(K)) * #Cl_S^T(K⁺) = #Cl_S^T(K)`. -/
theorem card_rayClassS_quot_one_add_conj_mul (hST : Disjoint S T) (hT_unram : ∀ v ∈ T, Algebra.IsUnramifiedIn (𝓞 K) v.asIdeal)
    (hT_cond1 : NoRootsOfUnityCongOne F K T) (hS_inert : ∀ v ∈ S, ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q.LiesOver v.asIdeal → ∀ a : 𝓞 K, RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv a - a ∈ Q) :
    Nat.card (RayClassGroupS F K S T ⧸ (MonoidHom.id (RayClassGroupS F K S T) * rayClassAutS F K S T (cmConjAut F K)).range) * Nat.card (RayClassGroupS F (ClassNumber.cmMaximalReal F K) S T) = Nat.card (RayClassGroupS F K S T) := by
  let φ := MonoidHom.id (RayClassGroupS F K S T) * rayClassAutS F K S T (cmConjAut F K)
  have hcard_range : Nat.card φ.range = Nat.card (RayClassGroupS F (ClassNumber.cmMaximalReal F K) S T) := by rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).symm.toEquiv, (ker_rayClassNormS_eq_ker_one_add_conj F K S T hST hT_unram hT_cond1 hS_inert).symm]; exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (rayClassNormS F K S T) (rayClassNormS_surjective F K S T)).toEquiv
  rw [← hcard_range]; exact Subgroup.index_mul_card φ.range

end RayClassNorm

end Lib.BrumerStark.DyadicEq
