module

public import Lib.HilbertModularForms.Newforms.NewSpace
import Lib.HilbertModularForms.Hecke.Commutative
import Lib.HilbertModularForms.Hecke.QExpCompat
import Lib.HilbertModularForms.Petersson.Adjoint
import Mathlib.Tactic.TypeStar

/-!
# Characterization of `IsNormalizedNewform` via `newSpace`

Establishes the equivalence between `IsNormalizedNewform P k 𝔫 χ f` and normalized good-Hecke
eigenforms in `newSpace k 𝔫 χ` (`mem_newSpace_of_isNormalizedNewform` and
`isNormalizedNewform_of_mem_newSpace`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private theorem levelRaise_one {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) : levelRaise k 1 f = f := by
  have hu : (idealIdele (FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰)))⁻¹ ∈
      integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_inv, toFractionalIdeal_idealIdele,
      map_one, inv_one]
  ext z g
  simp only [levelRaise, LinearMap.smul_apply, rightTranslate, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.smul_apply, smul_eq_mul, Submonoid.coe_one, Ideal.one_eq_top, Ideal.absNorm_top,
    Nat.cast_one, Real.one_rpow, Complex.ofReal_one, one_mul]
  exact mem_invariantSubmodule_iff.mp hf.1.1.2 (diagGL _ 1)
    (diagGL_mem_K1_of_mem_integralUnits 𝔫 hu) z g

private theorem levelRaise_injective {k : ℤ} {𝔫 𝔡 : (Ideal (𝓞 F))⁰} {f₁ f₂ : AdelicFn F}
    (hf₁ : f₁ ∈ ModularForms k (K1 𝔫)) (hf₂ : f₂ ∈ ModularForms k (K1 𝔫))
    (h : levelRaise k 𝔡 f₁ = levelRaise k 𝔡 f₂) : f₁ = f₂ := by
  let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  refine qExp_injOn P k 𝔫 hf₁ hf₂ ?_
  have hq := congrArg (qExp P k) h
  rw [qExp_levelRaise P hf₁, qExp_levelRaise P hf₂] at hq
  ext 𝔪
  · have hq_coeff := congrArg (fun c : QExpansion F ℂ ↦ c.coeff (𝔡 * 𝔪)) hq
    have hdvd : 𝔡.1 ∣ (𝔡 * 𝔪).1 := dvd_mul_right 𝔡.1 𝔪.1
    have hid : idealDiv (𝔡 * 𝔪) 𝔡 = 𝔪 := Subtype.ext <|
      mul_left_cancel₀ (nonZeroDivisors.ne_zero 𝔡.2)
        (congrArg Subtype.val (idealDiv_spec (𝔮 := 𝔡) hdvd)).symm
    simpa [levelRaiseQ, QExpansion.coeff, hdvd, hid] using hq_coeff
  · simpa [levelRaiseQ, QExpansion.const] using
      congrArg (fun c : QExpansion F ℂ ↦ c.const (𝔪 * (NarrowClassGroup.mk0 𝔡)⁻¹)) hq

private theorem heckeT_eigenvalue_eq_coeff (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F}
    (hf : f ∈ CuspFormsChar k 𝔫 χ) (hc1 : (qExp P k f).coeff 1 = 1)
    (v : HeightOneSpectrum (𝓞 F)) {a : ℂ} (ha : heckeT k 𝔫 (primeIdeal0 v) f = a • f) :
    a = (qExp P k f).coeff (primeIdeal0 v) := by
  have hq := congrArg (fun c : QExpansion F ℂ ↦ c.coeff 1)
    (qExp_heckeT P hk (𝔮 := primeIdeal0 v) v.isPrime (CuspFormsChar_le_ModularFormsChar k 𝔫 χ hf))
  have hsmul : qExp P k (heckeT k 𝔫 (primeIdeal0 v) f) = a • qExp P k f := by
    rw [ha]
    exact (qExpLinear P k).map_smul a
      ⟨f, ModularForms_le_holomorphic k (K1 𝔫) (CuspFormsChar_le_ModularFormsChar k 𝔫 χ hf).1⟩
  rw [hsmul] at hq
  have hndvd1 : ¬ (primeIdeal0 v).1 ∣ (1 : (Ideal (𝓞 F))⁰).1 := fun hd ↦
    v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.le_of_dvd hd (by simp)) isUnit_one)
  simp only [QExpansion.coeff, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, heckeQ,
    LinearMap.coe_mk, AddHom.coe_mk, one_mul, hndvd1, ↓reduceIte, add_zero] at hq
  change a * (qExp P k f).coeff 1 = (qExp P k f).coeff (primeIdeal0 v) at hq
  rwa [hc1, mul_one] at hq

private theorem heckeT_old_new_split {k : ℤ} (hk : 1 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰}
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {v : HeightOneSpectrum (𝓞 F)} (hndvd : ¬ v.asIdeal ∣ 𝔫.1)
    {w u : AdelicFn F} (hw : w ∈ oldSpace k 𝔫 χ) (hu : u ∈ newSpace k 𝔫 χ) {a : ℂ}
    (heq : heckeT k 𝔫 (primeIdeal0 v) (w + u) = a • (w + u)) :
    heckeT k 𝔫 (primeIdeal0 v) w = a • w ∧ heckeT k 𝔫 (primeIdeal0 v) u = a • u := by
  have hsub : heckeT k 𝔫 (primeIdeal0 v) w - a • w = a • u - heckeT k 𝔫 (primeIdeal0 v) u := by
    rw [map_add, smul_add] at heq
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (a • u) (a • w)]; exact heq)
  have hbot : heckeT k 𝔫 (primeIdeal0 v) w - a • w ∈ oldSpace k 𝔫 χ ⊓ newSpace k 𝔫 χ :=
    ⟨(oldSpace k 𝔫 χ).sub_mem (heckeT_mem_oldSpace hk hndvd hw) ((oldSpace k 𝔫 χ).smul_mem a hw),
      hsub ▸ (newSpace k 𝔫 χ).sub_mem ((newSpace k 𝔫 χ).smul_mem a hu)
        (heckeT_mem_newSpace hk hndvd hu)⟩
  rw [inf_oldSpace_newSpace, Submodule.mem_bot] at hbot
  have h1 : heckeT k 𝔫 (primeIdeal0 v) w = a • w := sub_eq_zero.mp hbot
  rw [h1, sub_self] at hsub
  exact ⟨h1, (sub_eq_zero.mp hsub.symm).symm⟩

private theorem exists_lower_eigenform_of_mem_oldSpace {k : ℤ} (hk : 1 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {P_good : HeightOneSpectrum (𝓞 F) → Prop} (hgood : ∀ v, P_good v → ¬ v.asIdeal ∣ 𝔫.1)
    (lam : HeightOneSpectrum (𝓞 F) → ℂ) {w : AdelicFn F} (hw : w ∈ oldSpace k 𝔫 χ) (hw0 : w ≠ 0)
    (heig : ∀ v, P_good v → heckeT k 𝔫 (primeIdeal0 v) w = lam v • w) :
    ∃ (𝔪 : (Ideal (𝓞 F))⁰) (hdiv : 𝔪.1 ∣ 𝔫.1) (_ : 𝔪 ≠ 𝔫)
      (χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ) (_ : χ₀.comp (narrowClassMap hdiv) = χ)
      (g : AdelicFn F), g ∈ CuspFormsChar k 𝔪 χ₀ ∧ g ≠ 0 ∧
        ∀ v, P_good v → heckeT k 𝔪 (primeIdeal0 v) g = lam v • g := by
  let wC : CuspForms (F := F) k (K1 𝔫) :=
    ⟨w, CuspFormsChar_le_CuspForms k 𝔫 χ (oldSpace_le_CuspFormsChar k 𝔫 χ hw)⟩
  let K : Submodule ℂ (AdelicFn F) :=
    { carrier := {x | x ∈ oldSpace k 𝔫 χ ∧ peterssonInnerLevel k (K1 𝔫) x w = 0}
      zero_mem' := ⟨Submodule.zero_mem _, peterssonInnerLevel_zero_left k (K1 𝔫) w⟩
      add_mem' := fun {x y} hx hy ↦ ⟨Submodule.add_mem _ hx.1 hy.1, by
        have hxC := CuspFormsChar_le_CuspForms k 𝔫 χ (oldSpace_le_CuspFormsChar k 𝔫 χ hx.1)
        have hyC := CuspFormsChar_le_CuspForms k 𝔫 χ (oldSpace_le_CuspFormsChar k 𝔫 χ hy.1)
        have hadd := peterssonInner_add_left ⟨x, hxC⟩ ⟨y, hyC⟩ wC
        change peterssonInner k 𝔫 (⟨x, hxC⟩ + ⟨y, hyC⟩) wC = 0
        rw [hadd, peterssonInner, peterssonInner, hx.2, hy.2, add_zero]⟩
      smul_mem' := fun c {x} hx ↦ ⟨Submodule.smul_mem _ c hx.1, by
        rw [peterssonInnerLevel_smul_left, hx.2, mul_zero]⟩ }
  have hex : ∃ (𝔪 : (Ideal (𝓞 F))⁰) (hdiv : 𝔪.1 ∣ 𝔫.1) (_ : 𝔪 ≠ 𝔫)
      (χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ) (_ : χ₀.comp (narrowClassMap hdiv) = χ)
      (𝔡 : (Ideal (𝓞 F))⁰) (_ : (𝔪 * 𝔡).1 ∣ 𝔫.1),
      ∃ x ∈ (CuspFormsChar k 𝔪 χ₀).map (levelRaise k 𝔡),
        peterssonInnerLevel k (K1 𝔫) x w ≠ 0 := by
    by_contra hno
    push Not at hno
    have hle : oldSpace k 𝔫 χ ≤ K :=
      iSup_le fun 𝔪 ↦ iSup_le fun hdiv ↦ iSup_le fun hne ↦ iSup_le fun χ₀ ↦ iSup_le fun hχ ↦
        iSup_le fun 𝔡 ↦ iSup_le fun h𝔡 x hx ↦
          ⟨Submodule.mem_iSup_of_mem 𝔪 <| Submodule.mem_iSup_of_mem hdiv <|
            Submodule.mem_iSup_of_mem hne <| Submodule.mem_iSup_of_mem χ₀ <|
            Submodule.mem_iSup_of_mem hχ <| Submodule.mem_iSup_of_mem 𝔡 <|
            Submodule.mem_iSup_of_mem h𝔡 hx, hno 𝔪 hdiv hne χ₀ hχ 𝔡 h𝔡 x hx⟩
    exact hw0 (congrArg Subtype.val (peterssonInner_definite (f := wC) (hle hw).2))
  obtain ⟨𝔪, hdiv, hne, χ₀, hχ, 𝔡, h𝔡, x, hxV, hxw⟩ := hex
  let V : Submodule ℂ (AdelicFn F) := (CuspFormsChar k 𝔪 χ₀).map (levelRaise k 𝔡)
  have hV_old : V ≤ oldSpace k 𝔫 χ :=
    le_iSup₂_of_le 𝔪 hdiv <| le_iSup_of_le hne <| le_iSup₂_of_le χ₀ hχ <|
      le_iSup₂_of_le 𝔡 h𝔡 le_rfl
  have hV : V ≤ CuspFormsChar k 𝔫 χ := hV_old.trans (oldSpace_le_CuspFormsChar k 𝔫 χ)
  have hinv : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      ∀ y ∈ V, heckeT k 𝔫 (primeIdeal0 v) y ∈ V := by
    rintro v hndvd _ ⟨g, hg, rfl⟩
    rw [heckeT_levelRaise_eq hk hdiv h𝔡 hχ hndvd hg (hV ⟨g, hg, rfl⟩)]
    exact Submodule.mem_map_of_mem (heckeT_mem_CuspFormsChar hg)
  obtain ⟨ι, _, _, b, _, hb_eig⟩ :=
    exists_peterssonOrthonormalBasis_goodHeckeEigenform_of_invariant k 𝔫 χ V hV hinv
  have hbi : ∃ i : ι, peterssonInnerLevel k (K1 𝔫) (b i).1 w ≠ 0 := by
    by_contra hno; push Not at hno
    have hx_sum : x = ∑ i : ι, (b.repr ⟨x, hxV⟩) i • (b i).1 := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        congrArg Subtype.val (b.sum_repr ⟨x, hxV⟩).symm
    exact hxw (hx_sum ▸ Submodule.sum_mem K fun i _ ↦
      Submodule.smul_mem K _ ⟨hV_old (b i).2, hno i⟩).2
  obtain ⟨i, hew⟩ := hbi
  let e : AdelicFn F := (b i).1
  have heV : e ∈ V := (b i).2
  have hew' : peterssonInner k 𝔫 ⟨e, CuspFormsChar_le_CuspForms k 𝔫 χ (hV heV)⟩ wC ≠ 0 := hew
  have he_eig := hb_eig i
  have he_eq : ∀ v, P_good v → heckeT k 𝔫 (primeIdeal0 v) e = lam v • e := by
    intro v hv
    have hndvd := hgood v hv
    obtain ⟨a, ha⟩ := he_eig.2.2 v hndvd
    have hadj := heckeT_adjoint χ v hndvd e w (hV heV) (oldSpace_le_CuspFormsChar k 𝔫 χ hw)
    rw [show (⟨heckeT k 𝔫 (primeIdeal0 v) e,
        heckeT_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔫 χ (hV heV))⟩ :
        CuspForms (F := F) k (K1 𝔫)) =
        a • ⟨e, CuspFormsChar_le_CuspForms k 𝔫 χ (hV heV)⟩ from Subtype.ext ha,
      peterssonInner_smul_left,
      show (⟨heckeT k 𝔫 (primeIdeal0 v) w,
        heckeT_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔫 χ
          (oldSpace_le_CuspFormsChar k 𝔫 χ hw))⟩ : CuspForms (F := F) k (K1 𝔫)) =
        lam v • wC from Subtype.ext (heig v hv),
      peterssonInner_smul_right] at hadj
    have hstar : starRingEnd ℂ a = (charOnIdeal χ v.asIdeal)⁻¹ * lam v :=
      mul_right_cancel₀ hew' (hadj.trans (mul_assoc _ _ _).symm)
    have hconj := conj_eigenvalue_eq_char_inv_mul hndvd (hV heV) he_eig.2.1 ha
    have hmem : v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) :=
      mem_integralIdealsPrimeTo_of_not_dvd (𝔮 := primeIdeal0 v) v.isPrime hndvd
    have ha_eq : a = lam v := mul_left_cancel₀ (inv_ne_zero (by
      simp only [charOnIdeal, hmem, ↓reduceDIte, ne_eq, Units.ne_zero, not_false_eq_true]))
      (hconj.symm.trans hstar)
    rwa [← ha_eq]
  have heV' : e ∈ V := heV
  rcases heV with ⟨g, hg, hge⟩
  refine ⟨𝔪, hdiv, hne, χ₀, hχ, g, hg,
    fun hg0 ↦ he_eig.2.1 (show (b i).1 = 0 by change e = 0; rw [← hge, hg0, map_zero]),
    fun v hv ↦ ?_⟩
  have hcomm := heckeT_levelRaise_eq hk hdiv h𝔡 hχ (hgood v hv) hg (hV (hge ▸ heV'))
  rw [hge, he_eq v hv, ← hge, ← map_smul] at hcomm
  exact levelRaise_injective
    (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ (heckeT_mem_CuspFormsChar hg)).1
    (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ ((CuspFormsChar k 𝔪 χ₀).smul_mem _ hg)).1 hcomm.symm

private theorem not_exists_old_eigenform_of_mem_newSpace (P : PolarizationData F) {k : ℤ}
    (hk : 1 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F}
    (hf : f ∈ newSpace k 𝔫 χ) (heig : IsGoodHeckeEigenform k 𝔫 χ f)
    (hc1 : (qExp P k f).coeff 1 = 1) :
    ∀ (𝔪 : (Ideal (𝓞 F))⁰) (hdiv : 𝔪.1 ∣ 𝔫.1), 𝔪 ≠ 𝔫 →
      ∀ (χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ), χ₀.comp (narrowClassMap hdiv) = χ →
        ∀ g ∈ CuspFormsChar k 𝔪 χ₀, g ≠ 0 →
          (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
            heckeT k 𝔪 (primeIdeal0 v) g = (qExp P k f).coeff (primeIdeal0 v) • g) →
          False := by
  classical
  have hmain : ∀ (N : ℕ) (𝔪 : (Ideal (𝓞 F))⁰), Ideal.absNorm 𝔪.1 = N →
      ∀ (hdiv : 𝔪.1 ∣ 𝔫.1), 𝔪 ≠ 𝔫 →
        ∀ (χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ), χ₀.comp (narrowClassMap hdiv) = χ →
          ∀ g ∈ CuspFormsChar k 𝔪 χ₀, g ≠ 0 →
            (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
              heckeT k 𝔪 (primeIdeal0 v) g = (qExp P k f).coeff (primeIdeal0 v) • g) →
            False := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro 𝔪 rfl hdiv hne χ₀ hχ g hg hg0 heig_g
      by_cases hgc1 : (qExp P k g).coeff 1 = 0
      · let S := (narrowRayModulus 𝔫).support
        have hg_old : g ∈ oldSpace k 𝔪 χ₀ :=
          mem_oldSpace_of_forall_notMem_coeff_eq_zero P hk hg S
            (coeff_eq_zero_of_coeff_one_eq_zero_of_eigenform P hk S hg hgc1
              fun v hvS _ ↦ ⟨(qExp P k f).coeff (primeIdeal0 v),
                heig_g v fun hvn ↦ hvS ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mpr hvn)⟩)
        obtain ⟨𝔪', hdiv', hne', χ₀', hχ', g', hg', hg'0, heig_g'⟩ :=
          exists_lower_eigenform_of_mem_oldSpace hk (fun v hv hd ↦ hv (dvd_trans hd hdiv))
            (fun v ↦ (qExp P k f).coeff (primeIdeal0 v)) hg_old hg0 heig_g
        have hlt : Ideal.absNorm 𝔪'.1 < Ideal.absNorm 𝔪.1 := by
          let 𝔮 := idealDiv 𝔪 𝔪'
          have hsp : 𝔪 = 𝔪' * 𝔮 := idealDiv_spec hdiv'
          have hq1 : 𝔮 ≠ 1 := fun h1 ↦ hne' (by rw [hsp, h1, mul_one])
          have hqm0 : 𝔪'.1 ≠ ⊥ := by
            simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪'.2
          have hq0 : 𝔮.1 ≠ ⊥ := by
            simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2
          have hq_gt1 : 1 < Ideal.absNorm 𝔮.1 := by
            have hpos := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hq0)
            have hne1 : Ideal.absNorm 𝔮.1 ≠ 1 := fun h ↦
              hq1 (Subtype.ext (by simpa [Ideal.one_eq_top] using Ideal.absNorm_eq_one_iff.mp h))
            omega
          rw [hsp, Submonoid.coe_mul, map_mul]
          exact lt_mul_of_one_lt_right
            (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hqm0)) hq_gt1
        have hdiv'_n : 𝔪'.1 ∣ 𝔫.1 := dvd_trans hdiv' hdiv
        have hne'_n : 𝔪' ≠ 𝔫 := fun heq ↦ by
          have hn0 : 𝔫.1 ≠ ⊥ := by
            simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
          have hle : Ideal.absNorm 𝔪.1 ≤ Ideal.absNorm 𝔫.1 := Nat.le_of_dvd
            (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hn0))
            (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdiv))
          rw [heq] at hlt; omega
        have hχ'_n : χ₀'.comp (narrowClassMap hdiv'_n) = χ := by
          rw [← hχ, ← hχ', MonoidHom.comp_assoc, narrowClassMap, narrowClassMap, narrowClassMap,
            classMap_comp_classMap]
        exact ih (Ideal.absNorm 𝔪'.1) hlt 𝔪' rfl hdiv'_n hne'_n χ₀' hχ'_n g' hg' hg'0 heig_g'
      · let c : ℂ := ((qExp P k g).coeff 1)⁻¹
        let g' : AdelicFn F := c • g
        have hg' : g' ∈ CuspFormsChar k 𝔪 χ₀ := (CuspFormsChar k 𝔪 χ₀).smul_mem c hg
        have hg'1 : (qExp P k g').coeff 1 = 1 := by
          have hsm : qExp P k g' = c • qExp P k g :=
            (qExpLinear P k).map_smul c
              ⟨g, ModularForms_le_holomorphic k (K1 𝔪) (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hg).1⟩
          rw [hsm]; change c * (qExp P k g).coeff 1 = 1
          exact inv_mul_cancel₀ hgc1
        have hg'_eq : g' = levelRaise k 1 g' :=
          (levelRaise_one (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hg').1).symm
        have hg'_old : g' ∈ oldSpace k 𝔫 χ := by
          rw [hg'_eq]
          exact (le_iSup₂_of_le 𝔪 hdiv <| le_iSup_of_le hne <| le_iSup₂_of_le χ₀ hχ <|
            le_iSup₂_of_le (1 : (Ideal (𝓞 F))⁰) (by simpa using hdiv) le_rfl :
            (CuspFormsChar k 𝔪 χ₀).map (levelRaise k 1) ≤ oldSpace k 𝔫 χ)
            (Submodule.mem_map_of_mem hg')
        let d : AdelicFn F := f - g'
        have hd : d ∈ CuspFormsChar k 𝔫 χ :=
          (CuspFormsChar k 𝔫 χ).sub_mem hf.1 (oldSpace_le_CuspFormsChar k 𝔫 χ hg'_old)
        have hd1 : (qExp P k d).coeff 1 = 0 := by
          have hsub : qExp P k d = qExp P k f - qExp P k g' :=
            (qExpLinear P k).map_sub
              ⟨f, ModularForms_le_holomorphic k (K1 𝔫) (CuspFormsChar_le_ModularFormsChar k 𝔫 χ hf.1).1⟩
              ⟨g', ModularForms_le_holomorphic k (K1 𝔫)
                (CuspFormsChar_le_ModularFormsChar k 𝔫 χ (oldSpace_le_CuspFormsChar k 𝔫 χ hg'_old)).1⟩
          rw [hsub]; change (qExp P k f).coeff 1 - (qExp P k g').coeff 1 = 0
          rw [hc1, hg'1, sub_self]
        have hd_eig : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ (∅ : Finset (HeightOneSpectrum (𝓞 F))) →
            ¬ v.asIdeal ∣ 𝔫.1 → ∃ a : ℂ, heckeT k 𝔫 (primeIdeal0 v) d = a • d := by
          intro v _ hndvd
          obtain ⟨a, ha⟩ := heig.2.2 v hndvd
          have hf_eq : heckeT k 𝔫 (primeIdeal0 v) f = (qExp P k f).coeff (primeIdeal0 v) • f := by
            rwa [← heckeT_eigenvalue_eq_coeff P hk hf.1 hc1 v ha]
          have hg'_eig : heckeT k 𝔫 (primeIdeal0 v) g' =
              (qExp P k f).coeff (primeIdeal0 v) • g' := by
            conv_lhs => rw [hg'_eq]
            rw [heckeT_levelRaise_eq hk hdiv (by simpa using hdiv) hχ hndvd hg'
              (oldSpace_le_CuspFormsChar k 𝔫 χ (hg'_eq ▸ hg'_old)),
              show heckeT k 𝔪 (primeIdeal0 v) g' = (qExp P k f).coeff (primeIdeal0 v) • g' by
                dsimp only [g']; rw [map_smul, heig_g v hndvd, smul_comm],
              map_smul, ← hg'_eq]
          refine ⟨(qExp P k f).coeff (primeIdeal0 v), ?_⟩
          dsimp only [d]; rw [map_sub, hf_eq, hg'_eig, smul_sub]
        have hd_old : d ∈ oldSpace k 𝔫 χ :=
          mem_oldSpace_of_forall_coprime_coeff_eq_zero P hk hd fun 𝔞 h𝔞 ↦
            coeff_eq_zero_of_coeff_one_eq_zero_of_eigenform P hk ∅ hd hd1 hd_eig 𝔞
              (fun _ h ↦ absurd h (Finset.notMem_empty _)) h𝔞
        have hf_bot : f ∈ oldSpace k 𝔫 χ ⊓ newSpace k 𝔫 χ :=
          ⟨by simpa [d, sub_add_cancel] using (oldSpace k 𝔫 χ).add_mem hd_old hg'_old, hf⟩
        rw [inf_oldSpace_newSpace, Submodule.mem_bot] at hf_bot
        exact heig.2.1 hf_bot
  exact fun 𝔪 hdiv hne χ₀ hχ g hg hg0 heig_g ↦
    hmain (Ideal.absNorm 𝔪.1) 𝔪 rfl hdiv hne χ₀ hχ g hg hg0 heig_g

/-- Characterization of `IsNormalizedNewform` via `newSpace`: every normalized newform lies in
`newSpace k 𝔫 χ`. -/
theorem mem_newSpace_of_isNormalizedNewform (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F}
    (hf : IsNormalizedNewform P k 𝔫 χ f) :
    f ∈ newSpace k 𝔫 χ := by
  obtain ⟨w, hw, u, huC, hu_orth, hfwu⟩ :=
    exists_orth_decomp (oldSpace k 𝔫 χ) (oldSpace_le_CuspFormsChar k 𝔫 χ) hf.1
  by_cases hw0 : w = 0
  · exact hfwu ▸ hw0 ▸ (zero_add u).symm ▸ ⟨huC, hu_orth⟩
  · have hw_eig : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
        heckeT k 𝔫 (primeIdeal0 v) w = (qExp P k f).coeff (primeIdeal0 v) • w := fun v hndvd ↦
      (heckeT_old_new_split hk hndvd hw ⟨huC, hu_orth⟩
        (by rw [← hfwu, hf.2.2.1 v])).1
    obtain ⟨𝔪, hdiv, hne, χ₀, hχ, g, hg, hg0, heig_g⟩ :=
      exists_lower_eigenform_of_mem_oldSpace hk (fun _ h ↦ h)
        (fun v ↦ (qExp P k f).coeff (primeIdeal0 v)) hw hw0 hw_eig
    exact False.elim (hf.2.2.2 𝔪 hdiv hne χ₀ hχ g hg hg0 heig_g)

/-- Conversely, every good-Hecke eigenform in `newSpace k 𝔫 χ` normalized by `c(1, f) = 1` is an
eigenform for ALL `T_v` (including `U_v` at `v ∣ 𝔫`) and satisfies `IsNormalizedNewform`. -/
theorem isNormalizedNewform_of_mem_newSpace (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F}
    (hf : f ∈ newSpace k 𝔫 χ) (heig : IsGoodHeckeEigenform k 𝔫 χ f)
    (hc1 : (qExp P k f).coeff 1 = 1) :
    IsNormalizedNewform P k 𝔫 χ f := by
  refine ⟨hf.1, hc1, fun v ↦ ?_, not_exists_old_eigenform_of_mem_newSpace P hk hf heig hc1⟩
  by_cases hndvd : ¬ v.asIdeal ∣ 𝔫.1
  · obtain ⟨a, ha⟩ := heig.2.2 v hndvd
    rwa [← heckeT_eigenvalue_eq_coeff P hk hf.1 hc1 v ha]
  · have hgood_f : ∀ 𝔮 : HeightOneSpectrum (𝓞 F), ¬ 𝔮.asIdeal ∣ 𝔫.1 →
        heckeT k 𝔫 (primeIdeal0 𝔮) f = (qExp P k f).coeff (primeIdeal0 𝔮) • f := fun 𝔮 hq ↦ by
      obtain ⟨a, ha⟩ := heig.2.2 𝔮 hq
      rwa [← heckeT_eigenvalue_eq_coeff P hk hf.1 hc1 𝔮 ha]
    let g : AdelicFn F := heckeT k 𝔫 (primeIdeal0 v) f
    obtain ⟨w, hw, u, huC, hu_orth, hgwu⟩ :=
      exists_orth_decomp (oldSpace k 𝔫 χ) (oldSpace_le_CuspFormsChar k 𝔫 χ)
        (heckeT_mem_CuspFormsChar hf.1)
    have hu_new : u ∈ newSpace k 𝔫 χ := ⟨huC, hu_orth⟩
    have hwu_eig : ∀ 𝔮 : HeightOneSpectrum (𝓞 F), ¬ 𝔮.asIdeal ∣ 𝔫.1 →
        heckeT k 𝔫 (primeIdeal0 𝔮) w = (qExp P k f).coeff (primeIdeal0 𝔮) • w ∧
        heckeT k 𝔫 (primeIdeal0 𝔮) u = (qExp P k f).coeff (primeIdeal0 𝔮) • u := fun 𝔮 hq ↦ by
      refine heckeT_old_new_split hk hq hw hu_new ?_
      rw [← hgwu, heckeT_comm_on_ModularForms (𝔮₁ := primeIdeal0 𝔮) (𝔮₂ := primeIdeal0 v)
        𝔮.isPrime v.isPrime
        (ModularFormsChar_le k 𝔫 χ (CuspFormsChar_le_ModularFormsChar k 𝔫 χ hf.1)),
        hgood_f 𝔮 hq, map_smul]
    have hw0 : w = 0 := by
      by_contra hne0
      obtain ⟨𝔪, hdiv, hne, χ₀, hχ, g₀, hg₀, hg₀0, heig_g₀⟩ :=
        exists_lower_eigenform_of_mem_oldSpace hk (fun _ h ↦ h)
          (fun 𝔮 ↦ (qExp P k f).coeff (primeIdeal0 𝔮)) hw hne0 fun 𝔮 hq ↦ (hwu_eig 𝔮 hq).1
      exact not_exists_old_eigenform_of_mem_newSpace P hk hf heig hc1 𝔪 hdiv hne χ₀ hχ g₀ hg₀ hg₀0
        heig_g₀
    have hu_mul : ∃ c : ℂ, u = c • f := by
      by_cases hu0 : u = 0
      · exact ⟨0, by simp [hu0]⟩
      · have heig_u : IsGoodHeckeEigenform k 𝔫 χ u :=
          ⟨huC, hu0, fun 𝔮 hq ↦ ⟨(qExp P k f).coeff (primeIdeal0 𝔮), (hwu_eig 𝔮 hq).2⟩⟩
        obtain ⟨c, _, huc⟩ := multiplicityOne_newSpace P hk hu_new hf heig_u heig ∅
          fun 𝔮 _ hq ↦ ⟨(qExp P k f).coeff (primeIdeal0 𝔮), (hwu_eig 𝔮 hq).2, hgood_f 𝔮 hq⟩
        exact ⟨c, huc⟩
    obtain ⟨c, rfl⟩ := hu_mul
    have hgf : heckeT k 𝔫 (primeIdeal0 v) f = c • f := by
      rw [hgwu, hw0, zero_add]
    rwa [← heckeT_eigenvalue_eq_coeff P hk hf.1 hc1 v hgf]

end Lib.HilbertModularForms
