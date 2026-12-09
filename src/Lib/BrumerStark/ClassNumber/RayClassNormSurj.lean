module

public import Lib.BrumerStark.ClassNumber.RayClassNormTower
import Lib.Adelic.Adeles.Basic
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.Correspondence
import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.NormLimitation

/-!
# Surjectivity of the Ray-Class Norm under Total Ramification (DK Lemma 5.6)

If `I ≤ Gal(H/F)` is contained in the inertia group of some prime `w` of `H` not above `T`, then
`H / H^I` is totally ramified at `w` and the relative norm
`N_{H/H^I} : Cl^T(H) → Cl^T(H^I)` is surjective (by class field theory, `N_{H/H^I}` corresponds to
restriction of Galois groups of ray class fields, and `H ∩ H^I(𝔪_T) = H^I` since `H(𝔪_T) / H^I` is
unramified at `w`; Dasgupta–Kakde (2023), Lemma 5.6).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField

namespace Lib.BrumerStark.ClassNumber

private theorem notMem_support_smoothingModulusT_of_liesOver
    {F H K : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Field K] [NumberField K] [Algebra F K] [Algebra K H] [Algebra F H]
    [IsScalarTower F K H] (T : Finset (HeightOneSpectrum (𝓞 F)))
    {w : HeightOneSpectrum (𝓞 H)}
    (hwT : ∀ v ∈ T, ¬ w.asIdeal.LiesOver v.asIdeal) :
    w.under (𝓞 K) ∉ (smoothingModulusT F K T).support := by
  classical
  intro hv
  set v := w.under (𝓞 K)
  have hwv : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hle : rayIdealT F K T ≤ v.asIdeal :=
    Ideal.dvd_iff_le.mp ((Modulus.mem_support_iff (smoothingModulusT F K T) v).mp hv)
  have hprod : ∀ s : Finset (HeightOneSpectrum (𝓞 F)),
      ∏ t ∈ s, rayIdeal F K t ≤ v.asIdeal → ∃ t ∈ s, rayIdeal F K t ≤ v.asIdeal := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Ideal.one_eq_top] at hs
      exact absurd hs (not_le_of_gt (lt_top_iff_ne_top.mpr v.isPrime.ne_top))
    | insert t s hts ih =>
      rw [Finset.prod_insert hts] at hs
      rcases v.isPrime.mul_le.mp hs with ht | hs'
      · exact ⟨t, Finset.mem_insert_self t s, ht⟩
      · obtain ⟨t', ht', hle'⟩ := ih hs'
        exact ⟨t', Finset.mem_insert_of_mem ht', hle'⟩
  obtain ⟨t, htT, ht_le⟩ := hprod T hle
  have hvt : v.asIdeal.LiesOver t.asIdeal := by
    refine ⟨t.isMaximal.eq_of_le (Ideal.IsPrime.comap _).ne_top ?_⟩
    exact Ideal.map_le_iff_le_comap.mp ht_le
  exact hwT t htT (Ideal.LiesOver.trans w.asIdeal v.asIdeal t.asIdeal)

private theorem rayClassNormTower_fixedField_eq_ideleClassNormMap
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (I : Subgroup (H ≃ₐ[F] H)) :
    letI : NumberField (IntermediateField.fixedField I) := NumberField.of_intermediateField _
    let K := IntermediateField.fixedField I
    (rayClassQuotient (smoothingModulusT F K T)).comp
      (ideleClassNormMap K H : IdeleClassGroup (𝓞 H) H →* IdeleClassGroup (𝓞 K) K) =
      (rayClassNormTower F H K T).comp (rayClassQuotient (smoothingModulusT F H T)) := by
  classical
  let _ : NumberField (IntermediateField.fixedField I) := NumberField.of_intermediateField _
  let K := IntermediateField.fixedField I
  let 𝔪 := smoothingModulusT F H T
  let 𝔪K := smoothingModulusT F K T
  let f : IdeleClassGroup (𝓞 H) H →* RayClassGroup 𝔪K :=
    (rayClassQuotient 𝔪K).comp
      (ideleClassNormMap K H : IdeleClassGroup (𝓞 H) H →* IdeleClassGroup (𝓞 K) K)
  let g : IdeleClassGroup (𝓞 H) H →* RayClassGroup 𝔪K :=
    (rayClassNormTower F H K T).comp (rayClassQuotient 𝔪)
  obtain ⟨𝔫, h𝔫⟩ := exists_raySubgroup_le_of_isOpen f.ker (by
    rw [show (f.ker : Set _) = (ideleClassNormMap K H) ⁻¹' (raySubgroup 𝔪K : Set _) from by
      ext c; simp [f, ← ker_rayClassQuotient]]
    exact (isOpen_raySubgroup 𝔪K).preimage (continuous_ideleClassNormMap K H))
  let 𝔪' : Modulus H :=
    ⟨𝔪.finitePart * 𝔫.finitePart, mul_ne_zero 𝔪.finitePart_ne_bot 𝔫.finitePart_ne_bot,
      𝔪.infinitePart ∪ 𝔫.infinitePart⟩
  have h𝔪_dvd : 𝔪 ∣ 𝔪' := Modulus.dvd_iff.mpr ⟨dvd_mul_right _ _, Finset.subset_union_left⟩
  refine ideleClassGroup_hom_ext_of_raySubgroup_le (𝔪 := 𝔪')
    ((raySubgroup_antitone (Modulus.dvd_iff.mpr ⟨dvd_mul_left _ _, Finset.subset_union_right⟩)).trans h𝔫)
    ((raySubgroup_antitone h𝔪_dvd).trans fun c hc ↦ by
      rw [← ker_rayClassQuotient 𝔪] at hc
      change g c = 1
      dsimp only [g, MonoidHom.comp_apply]
      rw [MonoidHom.mem_ker.mp hc, map_one])
    fun q hq π hπ ↦ ?_
  have hq𝔪 : q ∉ 𝔪.support := fun h ↦ hq (Modulus.support_mono h𝔪_dvd h)
  have hprime : ∀ {E : Type} [Field E] [NumberField E] (𝔮 : Modulus E)
      (p : HeightOneSpectrum (𝓞 E)), p ∉ 𝔮.support → p.asIdeal ∈ integralIdealsPrimeTo 𝔮 :=
    fun 𝔮 p hp ↦ by
      rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]
      exact ⟨p.ne_bot, fun p' hp' hd ↦
        hp ((HeightOneSpectrum.ext (p.isMaximal.eq_of_le p'.isPrime.ne_top (Ideal.le_of_dvd hd))) ▸ hp')⟩
  have hq_mem := hprime 𝔪 q hq𝔪
  let p := q.under (𝓞 K)
  have hpq : q.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have hp𝔪 : p ∉ 𝔪K.support := fun hp ↦ hq𝔪 (by
    rw [Modulus.mem_support_iff, Ideal.dvd_iff_le]
    change (smoothingModulusT F H T).finitePart ≤ q.asIdeal
    rw [rayIdealT_tower_eq_map F H K T]
    exact Ideal.map_le_iff_le_comap.mpr (Ideal.le_of_dvd ((Modulus.mem_support_iff 𝔪K p).mp hp)))
  have hp_mem := hprime 𝔪K p hp𝔪
  have hg_eq : g (IdeleClassGroup.ofAdicCompletion (𝓞 H) H q π) =
      (idealClass 𝔪K ⟨p.asIdeal, hp_mem⟩) ^ q.asIdeal.inertiaDeg (𝓞 K) := by
    simp only [g, MonoidHom.comp_apply]
    rw [rayClassQuotient_ofAdicCompletion_of_isUniformizer hπ _
      (TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support ⟨q.asIdeal, hq_mem⟩),
      ← idealClass_apply]
    change rayClassNormTower F H K T (idealClass 𝔪 ⟨q.asIdeal, hq_mem⟩) = _
    rw [rayClassNormTower_idealClass]
    dsimp only [relNormIntegralIdealsTower, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← map_pow]
    exact congrArg (idealClass 𝔪K) (Subtype.ext (Ideal.relNorm_eq_pow_of_isMaximal q.asIdeal p.asIdeal))
  have hf_eq : f (IdeleClassGroup.ofAdicCompletion (𝓞 H) H q π) =
      (idealClass 𝔪K ⟨p.asIdeal, hp_mem⟩) ^ q.asIdeal.inertiaDeg (𝓞 K) := by
    open scoped AdicCompletionExtension in
    have : Finite (𝓞 K ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
    have : Finite (𝓞 H ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
    let u := TauCeti.Algebra.normUnits (p.adicCompletion K) π
    have hmem : IdeleGroup.ofAdicCompletion (𝓞 K) K p u ∈ ideleCongrOneSubgroup 𝔪K :=
      mem_ideleCongrOneSubgroup_iff.mpr ⟨fun p' hp' ↦ by
        have hne : p' ≠ p := fun he ↦ hp𝔪 ((Modulus.mem_support_iff 𝔪K p).mpr (he ▸ hp'))
        simp [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne p' hne],
        fun _ hw' ↦ by simp [𝔪K, smoothingModulusT] at hw'⟩
    have hval : Valued.v (u : p.adicCompletion K) =
        WithZero.exp (-(q.asIdeal.inertiaDeg (𝓞 K) : ℤ)) := by
      have hnorm : TauCeti.normalizedValuationWithZero (p.adicCompletion K) (u : _) =
          TauCeti.normalizedValuationWithZero (q.adicCompletion H) (π : _) ^
            TauCeti.inertiaDegree (p.adicCompletion K) (q.adicCompletion H) := by
        simp [u, TauCeti.Algebra.coe_normUnits]
      rw [HeightOneSpectrum.normalizedValuationWithZero_adicCompletion,
        HeightOneSpectrum.normalizedValuationWithZero_adicCompletion,
        q.isUniformizer_iff_valued_eq_exp_neg_one.mp hπ, TauCeti.inertiaDegree_def,
        HeightOneSpectrum.finrank_residueField_adicCompletion] at hnorm
      rw [← inv_inj, hnorm, WithZero.exp_neg, inv_inv, WithZero.exp_neg, inv_inv,
        ← WithZero.exp_nsmul]
      simp
    dsimp only [f, MonoidHom.comp_apply]
    erw [ideleClassNormMap_ofAdicCompletion p q π]
    rw [IdeleClassGroup.ofAdicCompletion_apply, rayClassQuotient_mk_of_mem hmem,
      idealClass_apply, ← map_pow]
    refine congrArg (rayClassMk 𝔪K) (Subtype.ext (Units.ext ?_))
    rw [Subgroup.coe_mk, IdeleGroup.toFiniteIdele_ofAdicCompletion,
      FiniteAdeleRing.toFractionalIdeal_unitsOfAdicCompletion, hval, WithZero.log_exp, neg_neg,
      zpow_natCast, Units.val_pow_eq_pow_val, HeightOneSpectrum.coe_unitOfPrime,
      Subgroup.coe_pow, Units.val_pow_eq_pow_val, Subgroup.coe_mk,
      TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom]
  rw [hf_eq, hg_eq]

/-- **Norm surjectivity** `Cl^T(H) ↠ Cl^T(H^I)` when `I ≤ I_w` for a prime `w ∤ T`.

Proof sketch (pattern of `Lib.BrumerStark.DyadicEq.rayClassNormT_surjective`, `bs-int`
`DyadicEq/RayClassNorm.lean` L192–233): compare `rayClassNormTower` with the idele-class norm
`ideleClassNormMap K H` through `rayClassQuotient`; it suffices that
`range (ideleClassNormMap K H) ⊔ raySubgroup 𝔪_T(K) = ⊤` (`K = H^I`). The subgroup on the left has
index dividing `[H : K]` and is admissible for the class field `L ⊆ H` it cuts out
(`isAdmissibleModulus_iff`); `L / K` is unramified at `w|_K` (`w|_K ∤ 𝔪_T`, finite-place analogue of
`IsAdmissibleModulus.isUnramified_of_forall_ne`), while `H / K` is totally ramified at `w`
(`Gal(H/K) = I ≤ I_w`), forcing `L = K` and index `1`. -/
theorem rayClassNormTower_fixedField_surjective
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (I : Subgroup (H ≃ₐ[F] H)) (w : HeightOneSpectrum (𝓞 H))
    (hI : I ≤ w.asIdeal.inertia (H ≃ₐ[F] H))
    (hwT : ∀ v ∈ T, ¬ w.asIdeal.LiesOver v.asIdeal) :
    letI : NumberField (IntermediateField.fixedField I) := NumberField.of_intermediateField _
    Function.Surjective (rayClassNormTower F H (IntermediateField.fixedField I) T) := by
  classical
  let _ : NumberField (IntermediateField.fixedField I) := NumberField.of_intermediateField _
  let K := IntermediateField.fixedField I
  let 𝔪 := smoothingModulusT F H T
  let 𝔪K := smoothingModulusT F K T
  have hfg := rayClassNormTower_fixedField_eq_ideleClassNormMap F H T I
  let Hnorm : Subgroup (IdeleClassGroup (𝓞 K) K) :=
    (ideleClassNormMap K H : IdeleClassGroup (𝓞 H) H →* IdeleClassGroup (𝓞 K) K).range
  have hsup : Hnorm ⊔ raySubgroup 𝔪K = ⊤ := by
    let O1 : OpenSubgroup (IdeleClassGroup (𝓞 K) K) :=
      ⟨Hnorm, isOpen_range_ideleClassNormMap K H⟩
    let O2 : OpenSubgroup (IdeleClassGroup (𝓞 K) K) :=
      ⟨raySubgroup 𝔪K, isOpen_raySubgroup 𝔪K⟩
    have : (O1 ⊔ O2).toSubgroup.FiniteIndex :=
      Subgroup.finiteIndex_of_le (le_sup_right : O2.toSubgroup ≤ (O1 ⊔ O2).toSubgroup)
    let N : GlobalNormSubgroups K := ⟨O1 ⊔ O2, inferInstance⟩
    let L := classField K (globalClassField N).val
    have : IsAbelianGalois K L :=
      isAbelianGalois_classField_iff.2 (globalClassField N).property
    have hLN : (ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range = Hnorm ⊔ raySubgroup 𝔪K := by
      rw [← globalNormSubgroup_eq_range_classField K (globalClassField N).val,
        globalClassField_normSubgroup N]
      rfl
    have : IsGalois K H := IsGalois.of_fixed_field H I
    obtain ⟨φ⟩ := (range_ideleClassNormMap_le_iff_nonempty_algHom H L).mp
      (hLN.symm ▸ le_sup_left)
    let L' : IntermediateField K H := φ.fieldRange
    let e : L ≃ₐ[K] L' := AlgEquiv.ofInjectiveField φ
    have : NumberField L' := NumberField.of_intermediateField L'
    have : IsAbelianGalois K L' := IsAbelianGalois.of_algHom e.symm.toAlgHom
    have hL'adm : IsAdmissibleModulus K L' 𝔪K := by
      rw [isAdmissibleModulus_iff, range_ideleClassNormMap_eq_of_algEquiv e.symm, hLN]
      exact le_sup_right
    let v := w.under (𝓞 K)
    let q' := w.under (𝓞 L')
    have hq'v : q'.asIdeal.LiesOver v.asIdeal := ⟨by
      ext x
      simp [v, q', HeightOneSpectrum.under_asIdeal, Ideal.mem_comap,
        IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L') (𝓞 H)]⟩
    have hv_notMem : v ∉ 𝔪K.support :=
      notMem_support_smoothingModulusT_of_liesOver T hwT
    have hq'_unr : Algebra.IsUnramifiedAt (𝓞 K) q'.asIdeal :=
      hL'adm.isUnramifiedAt_of_notMem_support hv_notMem q'
    have hq'_inertia : q'.asIdeal.inertia (L' ≃ₐ[K] L') = ⊥ :=
      (Ideal.isUnramifiedAt_iff_inertia_eq_bot q'.asIdeal).mp hq'_unr
    have hsub_gal : Subsingleton (L' ≃ₐ[K] L') := ⟨fun τ₁ τ₂ ↦ by
      suffices ∀ τ : L' ≃ₐ[K] L', τ = 1 from (this τ₁).trans (this τ₂).symm
      intro τ
      rw [← Subgroup.mem_bot, ← hq'_inertia]
      obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L') H τ
      have hσI : σ.restrictScalars F ∈ I := by
        rw [← IntermediateField.fixingSubgroup_fixedField I]
        intro x
        exact σ.commutes x
      have hσ_in : σ.restrictScalars F ∈ w.asIdeal.inertia (H ≃ₐ[F] H) := hI hσI
      intro y
      have hy := hσ_in (algebraMap (𝓞 L') (𝓞 H) y)
      have hcomm : (σ.restrictScalars F) • algebraMap (𝓞 L') (𝓞 H) y =
          algebraMap (𝓞 L') (𝓞 H) (τ • y) := by
        apply Subtype.ext
        change σ (algebraMap L' H (y : L')) = algebraMap L' H (τ (y : L'))
        rw [← hσ]
        exact (AlgEquiv.restrictNormal_commutes σ L' (y : L')).symm
      rw [hcomm, ← map_sub] at hy
      exact hy⟩
    have hfinL' : Module.finrank K L' = 1 := by
      rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_one_iff_unique]
      exact ⟨inferInstance, inferInstance⟩
    have hfinL : Module.finrank K L = 1 := by
      rw [← e.toLinearEquiv.finrank_eq] at hfinL'
      exact hfinL'
    have hidx : (Hnorm ⊔ raySubgroup 𝔪K).index = 1 := by
      rw [Subgroup.index_eq_card, ← hLN, card_ideleClassNormQuotient K L, hfinL]
    exact Subgroup.index_eq_one.mp hidx
  intro y
  obtain ⟨c, rfl⟩ := rayClassQuotient_surjective 𝔪K y
  obtain ⟨_, ⟨x, rfl⟩, r, hr, rfl⟩ := Subgroup.mem_sup.mp (hsup ▸ Subgroup.mem_top c)
  have hr1 : rayClassQuotient 𝔪K r = 1 :=
    MonoidHom.mem_ker.mp ((ker_rayClassQuotient 𝔪K).symm ▸ hr)
  rw [map_mul, hr1, mul_one]
  exact ⟨rayClassQuotient 𝔪 x, (DFunLike.congr_fun hfg x).symm⟩

end Lib.BrumerStark.ClassNumber
