module

public import Lib.HilbertModularForms.Newforms.LocalUnipotentInvariance
import Lib.HilbertModularForms.Newforms.LocalK1Generation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local `GL₂(𝓞_{F,𝔭})` conductor dichotomy (Shemanske–Walling Prop. 2.1)

Re-exports `LocalUnipotentInvariance` and `LocalK1Generation`, and proves the nebentypus
conductor dichotomy (`char_factors_or_eq_zero_of_mem_K1_div`, `local_conductor_dichotomy`) and
its same-level specialization (`levelLower_mem_CuspFormsChar_same_level`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma ne_zero_ideal0 (N : (Ideal (𝓞 F))⁰) : N.1 ≠ ⊥ := by
  simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero N.2

omit [NumberField.IsTotallyReal F] in
private lemma mem_completedIdeal_iff_forall_val {N : (Ideal (𝓞 F))⁰}
    {x : integralAdeles (𝓞 F) F} :
    x ∈ completedIdeal F N.1 ↔ ∀ v : HeightOneSpectrum (𝓞 F),
      Valued.v ((x : 𝔸ᶠ[𝓞 F, F]) v) ≤
        WithZero.exp (-(FractionalIdeal.count F v (N.1 : FractionalIdeal (𝓞 F)⁰ F))) := by
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal (ne_zero_ideal0 N)]
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F N)
  rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]
  refine forall_congr' fun v ↦ ?_
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, FiniteAdeleRing.mul_apply, map_mul]
  have hord : adicOrd t v = FractionalIdeal.count F v (N.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]
  have htv : Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v) = WithZero.exp (-adicOrd t v) := by
    rw [adicOrd_def, neg_neg, WithZero.exp_log (valued_coe_units_apply_ne_zero t v)]
  rw [valued_coe_units_inv_apply, htv, ← WithZero.exp_neg, neg_neg, ← hord]
  exact ⟨fun h ↦ by simpa [← mul_assoc, ← WithZero.exp_add] using
      mul_le_mul_of_nonneg_left (a := WithZero.exp (-adicOrd t v)) h zero_le,
    fun h ↦ (mul_le_mul_of_nonneg_left h zero_le).trans_eq
      (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])⟩

private lemma rightTranslate_scalarGL_eq_self_of_isCongrOne {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔪)) {γ : Fˣ}
    (hγ : IsCongrOne (narrowRayModulus 𝔪) γ) :
    rightTranslate (scalarGL (unitEmbedding (𝓞 F) F γ)) f = f := by
  have hpos : NumberField.IsTotallyPositive (γ : F) :=
    NumberField.isTotallyPositive_iff.mpr fun w hw ↦
      hγ.pos (show ⟨w, hw⟩ ∈ (narrowRayModulus 𝔪).infinitePart from mem_narrowModulus_infinitePart _)
  let γ_mat : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) γ
  have hγ_pos : γ_mat ∈ GL2Plus F := by rw [mem_GL2Plus_iff]; simp [γ_mat, sq]
  have hdiag : diagEmb γ_mat = scalarGL (unitEmbedding (𝓞 F) F γ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagEmb, γ_mat, scalarGL, Matrix.GeneralLinearGroup.coe_scalar, unitEmbedding_apply]
  have hsm : ∀ z : HilbertHalfSpace F, γ_mat • z = z := fun z ↦ by
    ext w
    rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (by simp [toGLReal, γ_mat, sq])]
    simp [toGLReal, γ_mat, UpperHalfPlane.num, UpperHalfPlane.denom]
  have hnp : 0 < Algebra.norm ℚ (γ : F) :=
    NumberField.norm_pos_of_isTotallyPositive γ.ne_zero hpos
  ext z x; have haut := congrFun (mem_automorphicSubmodule_iff.mp hf.1.1.1 γ_mat hγ_pos x) z
  simp only [slash, γ_mat, automorphyFactor_scalar, hnp, ↓reduceIte, one_mul] at haut
  rw [hsm, hdiag, show scalarGL (unitEmbedding (𝓞 F) F γ) * x =
    x * scalarGL (unitEmbedding (𝓞 F) F γ) by
      ext i j; simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]] at haut
  simpa [rightTranslate] using haut

omit [NumberField.IsTotallyReal F] in
private lemma scalarGL_unitEmbedding_inv_mul_mem_K1 {𝔪 𝔫 : (Ideal (𝓞 F))⁰}
    (hm_dvd : 𝔪.1 ∣ 𝔫.1) {γ : Fˣ} (hγ : IsCongrOne (narrowRayModulus 𝔪) γ)
    {I : idealsPrimeTo (narrowRayModulus 𝔫)}
    (hγI : toPrincipalIdeal (𝓞 F) F γ = (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)) :
    scalarGL ((unitEmbedding (𝓞 F) F γ)⁻¹ * primeToIdele 𝔫 I) ∈ K1 𝔪 := by
  let x := primeToIdele 𝔫 I
  let γ_𝔸 := unitEmbedding (𝓞 F) F γ
  let u := γ_𝔸⁻¹ * x
  have hu : u ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv,
      toFractionalIdeal_unitEmbedding, toFractionalIdeal_primeToIdele 𝔫 I, hγI, inv_mul_cancel]
  have hu_mem : (⟨(u : 𝔸ᶠ[𝓞 F, F]), (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1⟩ - 1 :
      integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔪.1 := by
    refine mem_completedIdeal_iff_forall_val.mpr fun v ↦ ?_
    change Valued.v ((u : 𝔸ᶠ[𝓞 F, F]) v - 1) ≤ _
    by_cases hv : v.asIdeal ∣ 𝔪.1
    · have hγ_inv : IsCongrOne (narrowRayModulus 𝔪) γ⁻¹ :=
        mem_congruenceSubgroup.mp ((congruenceSubgroup (narrowRayModulus 𝔪)).inv_mem
          (mem_congruenceSubgroup.mpr hγ))
      have huv : (u : 𝔸ᶠ[𝓞 F, F]) v = algebraMap F (v.adicCompletion F) (γ⁻¹ : Fˣ) := by
        simp only [u, x, γ_𝔸, Units.val_mul, FiniteAdeleRing.mul_apply,
          primeToIdele_apply_eq_one 𝔫 I (dvd_trans hv hm_dvd), mul_one]
        rw [← map_inv, unitEmbedding_apply]; rfl
      have hval := hγ_inv.valuation_sub_one_le (by simpa using hv)
      simp only [Modulus.exponent_def, narrowRayModulus_finitePart] at hval
      rw [huv, ← map_one (algebraMap F (v.adicCompletion F)), ← map_sub]
      change Valued.v ((((γ⁻¹ : Fˣ) : F) - 1 : F) : v.adicCompletion F) ≤ _
      rw [v.valuedAdicCompletion_eq_valuation', FractionalIdeal.count_coeIdeal F v (ne_zero_ideal0 𝔪)]
      exact hval
    · rw [(FractionalIdeal.count_coeIdeal_eq_zero_iff (ne_zero_ideal0 𝔪)).mpr hv,
        neg_zero, WithZero.exp_zero]
      exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp
        (sub_mem (mem_integralAdeles.mp (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1 v)
          (one_mem _))
  exact scalarGL_mem_K1_of_sub_one_mem 𝔪 hu hu_mem

private lemma diamond_eq_of_rayClassMk_eq {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔪))
    {𝔞₁ 𝔞₂ : idealsPrimeTo (narrowRayModulus 𝔪)}
    (heq : rayClassMk (narrowRayModulus 𝔪) 𝔞₁ = rayClassMk (narrowRayModulus 𝔪) 𝔞₂) :
    diamond 𝔪 𝔞₁ f = diamond 𝔪 𝔞₂ f := by
  obtain ⟨γ, hγ, hγ_id⟩ := mem_ray_iff.mp
    ((rayClassMk_eq_one_iff (I := 𝔞₁ * 𝔞₂⁻¹)).mp (by rw [map_mul, map_inv, heq, mul_inv_cancel]))
  let x := primeToIdele 𝔪 𝔞₁; let y := primeToIdele 𝔪 𝔞₂
  let γ_𝔸 := unitEmbedding (𝓞 F) F γ; let u := (y * γ_𝔸)⁻¹ * x
  have hu : u ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, map_mul,
      toFractionalIdeal_primeToIdele, toFractionalIdeal_primeToIdele,
      toFractionalIdeal_unitEmbedding, hγ_id]; simp
  have hu_mem : (⟨(u : 𝔸ᶠ[𝓞 F, F]), (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1⟩ - 1 :
      integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔪.1 := by
    refine mem_completedIdeal_iff_forall_val.mpr fun v ↦ ?_
    change Valued.v ((u : 𝔸ᶠ[𝓞 F, F]) v - 1) ≤ _
    by_cases hv : v.asIdeal ∣ 𝔪.1
    · have hγ_inv : IsCongrOne (narrowRayModulus 𝔪) γ⁻¹ :=
        mem_congruenceSubgroup.mp ((congruenceSubgroup (narrowRayModulus 𝔪)).inv_mem
          (mem_congruenceSubgroup.mpr hγ))
      have huv : (u : 𝔸ᶠ[𝓞 F, F]) v = algebraMap F (v.adicCompletion F) (γ⁻¹ : Fˣ) := by
        simp only [u, x, y, γ_𝔸, mul_inv_rev, Units.val_mul, FiniteAdeleRing.mul_apply,
          coe_units_inv_apply, primeToIdele_apply_eq_one 𝔪 𝔞₁ hv,
          primeToIdele_apply_eq_one 𝔪 𝔞₂ hv, inv_one, mul_one]
        rw [← coe_units_inv_apply, ← map_inv, unitEmbedding_apply]; rfl
      have hval := hγ_inv.valuation_sub_one_le (by simpa using hv)
      simp only [Modulus.exponent_def, narrowRayModulus_finitePart] at hval
      rw [huv, ← map_one (algebraMap F (v.adicCompletion F)), ← map_sub]
      change Valued.v ((((γ⁻¹ : Fˣ) : F) - 1 : F) : v.adicCompletion F) ≤ _
      rw [v.valuedAdicCompletion_eq_valuation', FractionalIdeal.count_coeIdeal F v (ne_zero_ideal0 𝔪)]
      exact hval
    · rw [(FractionalIdeal.count_coeIdeal_eq_zero_iff (ne_zero_ideal0 𝔪)).mpr hv,
        neg_zero, WithZero.exp_zero]
      exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp
        (sub_mem (mem_integralAdeles.mp (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1 v)
          (one_mem _))
  change rightTranslate (scalarGL x) f = rightTranslate (scalarGL y) f
  rw [show x = y * γ_𝔸 * u by simp [u, mul_assoc], map_mul, map_mul]; ext z g
  have h1 := mem_invariantSubmodule_iff.mp hf.1.1.2 _
    (scalarGL_mem_K1_of_sub_one_mem 𝔪 hu hu_mem) z (g * (scalarGL y * scalarGL γ_𝔸))
  have h2 := congrFun (congrFun (rightTranslate_scalarGL_eq_self_of_isCongrOne hf hγ) z)
    (g * scalarGL y)
  simp only [rightTranslate, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc] at h2
  change f z (g * (scalarGL y * scalarGL γ_𝔸 * scalarGL u)) = f z (g * scalarGL y)
  rw [← mul_assoc g _ (scalarGL u), h1]; exact h2

private lemma cuspFormsChar_mono_level {k : ℤ} {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (h : 𝔫₁.1 ∣ 𝔫₂.1) (χ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) :
    CuspFormsChar (F := F) k 𝔫₁ χ ≤ CuspFormsChar k 𝔫₂ (χ.comp (narrowClassMap h)) := fun f hf ↦ by
  refine ⟨⟨ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd h)) hf.1.1,
    (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩, hf.2⟩
  let hdiv : narrowRayModulus 𝔫₁ ∣ narrowRayModulus 𝔫₂ := Modulus.dvd_iff.mpr ⟨h, Finset.Subset.refl _⟩
  let 𝔞' : idealsPrimeTo (narrowRayModulus 𝔫₁) :=
    TauCeti.NumberFieldArithmetic.idealsAwayInclusion F (Modulus.support_mono hdiv) 𝔞
  have hfd := (Submodule.mem_iInf _).1 hf.1.2 𝔞'
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hfd ⊢
  change diamond 𝔫₂ 𝔞 f = _
  rw [diamond, diamond_eq_rightTranslate_scalarGL 𝔞'
    (by rw [toFractionalIdeal_primeToIdele 𝔫₂ 𝔞]
        simp [𝔞', TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion])
    (fun v hv ↦ primeToIdele_apply_eq_one 𝔫₂ 𝔞 (dvd_trans hv h)) hf.1.1, hfd]
  simp [narrowClassMap, classMap_rayClassMk, 𝔞']

/-- A form in `S_k(𝔫, χ)` that is also `K₁(𝔫 / 𝔭)`-invariant either vanishes or has its
nebentypus `χ` factoring through `G_{𝔫/𝔭}⁺`. -/
theorem char_factors_or_eq_zero_of_mem_K1_div {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hdiv : 𝔭.asIdeal ∣ 𝔫.1)
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {g : AdelicFn F}
    (hgχ : g ∈ CuspFormsChar k 𝔫 χ)
    (hgK : g ∈ CuspForms k (K1 (idealDiv 𝔫 (primeIdeal0 𝔭)))) :
    g = 0 ∨ ∃ (χ₀ : NarrowRayClassGroup (idealDiv 𝔫 (primeIdeal0 𝔭)) →* ℂˣ),
      χ₀.comp (narrowClassMap (idealDiv_dvd_self hdiv)) = χ ∧
      g ∈ CuspFormsChar k (idealDiv 𝔫 (primeIdeal0 𝔭)) χ₀ := by
  by_cases hg0 : g = 0
  · exact Or.inl hg0
  · right
    let 𝔪 := idealDiv 𝔫 (primeIdeal0 𝔭)
    have hm_dvd : 𝔪.1 ∣ 𝔫.1 := idealDiv_dvd_self hdiv
    have hdvd_mod : narrowRayModulus 𝔪 ∣ narrowRayModulus 𝔫 :=
      Modulus.dvd_iff.mpr ⟨hm_dvd, Finset.Subset.refl _⟩
    have hker : (narrowClassMap hm_dvd).ker ≤ χ.ker := by
      intro c hc
      obtain ⟨I, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) c
      rw [MonoidHom.mem_ker, narrowClassMap, classMap_rayClassMk, rayClassMk_eq_one_iff,
        mem_ray_iff] at hc
      obtain ⟨γ, hγ, hγI⟩ := hc
      rw [TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion] at hγI
      have hK1 := scalarGL_unitEmbedding_inv_mul_mem_K1 hm_dvd hγ hγI
      have hdiam_g : diamond 𝔫 I g = g := by
        let γ_𝔸 := unitEmbedding (𝓞 F) F γ
        let u := γ_𝔸⁻¹ * primeToIdele 𝔫 I
        have hx : primeToIdele 𝔫 I = γ_𝔸 * u := by simp [u]
        have hself := rightTranslate_scalarGL_eq_self_of_isCongrOne hgK.1 hγ
        ext z h
        change g z (h * scalarGL (primeToIdele 𝔫 I)) = g z h
        rw [hx, map_mul, ← mul_assoc, mem_invariantSubmodule_iff.mp hgK.1.1.1.2 _ hK1]
        exact congrFun (congrFun hself z) h
      have hχI := (Submodule.mem_iInf _).1 hgχ.1.2 I
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero, hdiam_g] at hχI
      have h1 : ((χ (rayClassMk (narrowRayModulus 𝔫) I) : ℂ) - 1) • g = 0 := by
        rw [sub_smul, one_smul, ← hχI, sub_self]
      have hunit : (χ (rayClassMk (narrowRayModulus 𝔫) I) : ℂ) = 1 :=
        sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hg0)
      exact MonoidHom.mem_ker.mpr (Units.ext hunit)
    let χ₀ := MonoidHom.liftOfSurjective (narrowClassMap hm_dvd) (classMap_surjective hdvd_mod)
      ⟨χ, hker⟩
    have hχ₀ : χ₀.comp (narrowClassMap hm_dvd) = χ :=
      MonoidHom.ext fun c ↦ by rw [MonoidHom.comp_apply, MonoidHom.liftOfRightInverse_comp_apply]
    refine ⟨χ₀, hχ₀, ⟨⟨hgK.1, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩, hgK.2⟩⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
    obtain ⟨c, hc⟩ := classMap_surjective hdvd_mod (rayClassMk (narrowRayModulus 𝔪) 𝔞)
    obtain ⟨𝔞', rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) c
    let 𝔞₁ : idealsPrimeTo (narrowRayModulus 𝔪) :=
      TauCeti.NumberFieldArithmetic.idealsAwayInclusion F (Modulus.support_mono hdvd_mod) 𝔞'
    have hfa' := (Submodule.mem_iInf _).1 hgχ.1.2 𝔞'
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hfa'
    rw [diamond_eq_of_rayClassMk_eq hgK.1 (hc.symm.trans (classMap_rayClassMk hdvd_mod 𝔞')),
      ← diamond_eq_rightTranslate_scalarGL 𝔞₁
        (by rw [toFractionalIdeal_primeToIdele 𝔫 𝔞',
          TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion])
        (fun v hv ↦ primeToIdele_apply_eq_one 𝔫 𝔞' (dvd_trans hv hm_dvd)) hgK.1]
    change diamond 𝔫 𝔞' g = _
    rw [hfa', ← hχ₀, MonoidHom.comp_apply]
    exact congrArg (fun c : ℂˣ ↦ (c : ℂ) • g) (congrArg χ₀ hc)

/-- **Local conductor dichotomy (Shemanske–Walling 1993 Prop. 2.1):**
If `f ∈ S_k(𝔫, χ)` (`𝔭 ∣ 𝔫`) satisfies `c(𝔪, f) = 0` for all `𝔭 ∤ 𝔪`, then either `f = 0` or `χ`
factors through `G_{𝔫/𝔭}⁺` and `f = levelRaise k 𝔭 (levelLower k 𝔭 f)` with
`levelLower k 𝔭 f ∈ S_k(𝔫 / 𝔭, χ₀)`. -/
theorem local_conductor_dichotomy (P : PolarizationData F) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)} (hdiv : 𝔭.asIdeal ∣ 𝔫.1)
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F}
    (hf : f ∈ CuspFormsChar k 𝔫 χ) (hsupp : IsSupportedOnDvd P k (primeIdeal0 𝔭) f) :
    f = 0 ∨ ∃ (χ₀ : NarrowRayClassGroup (idealDiv 𝔫 (primeIdeal0 𝔭)) →* ℂˣ),
      χ₀.comp (narrowClassMap (idealDiv_dvd_self hdiv)) = χ ∧
      levelLower k 𝔭 f ∈ CuspFormsChar k (idealDiv 𝔫 (primeIdeal0 𝔭)) χ₀ ∧
      f = levelRaise k (primeIdeal0 𝔭) (levelLower k 𝔭 f) := by
  let g := levelLower k 𝔭 f
  have hfK : f ∈ CuspForms k (K1 𝔫) := CuspFormsChar_le_CuspForms k 𝔫 χ hf
  have hgK : g ∈ CuspForms k (K1 (idealDiv 𝔫 (primeIdeal0 𝔭))) :=
    levelLower_mem_CuspForms_of_isSupportedOnDvd P hdiv hfK hsupp
  have hg_mod : g ∈ ModularForms k (K1 𝔫) :=
    ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd (idealDiv_dvd_self hdiv))) hgK.1
  have hgχ : g ∈ CuspFormsChar k 𝔫 χ := by
    refine ⟨⟨hg_mod, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩, hgK.2⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
    have hfa := (Submodule.mem_iInf _).1 hf.1.2 𝔞
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hfa
    have hcomm : diamond 𝔫 𝔞 g = levelLower k 𝔭 (diamond 𝔫 𝔞 f) := by
      have hcomm_mat : scalarGL (primeToIdele 𝔫 𝔞) *
          diagGL (primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime) 1 =
        diagGL (primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime) 1 *
          scalarGL (primeToIdele 𝔫 𝔞) := by
        ext i j; simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
      ext z x
      dsimp only [g]
      simp only [diamond, levelLower, rightTranslate, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [hcomm_mat]
    rw [hcomm, hfa, map_smul]
  have heq : levelRaise k (primeIdeal0 𝔭) g = f := levelRaise_levelLower_eq 𝔭 hfK.1
  rcases char_factors_or_eq_zero_of_mem_K1_div hdiv hgχ hgK with hg0 | ⟨χ₀, hχ₀, hg₀⟩
  · rw [hg0, map_zero] at heq; exact Or.inl heq.symm
  · exact Or.inr ⟨χ₀, hχ₀, hg₀, heq.symm⟩

private lemma levelLower_mem_CuspFormsChar_of_eq {k : ℤ} {𝔪 𝔫 𝔫' : (Ideal (𝓞 F))⁰}
    (heq : 𝔪 = 𝔫) (h1 : 𝔪.1 ∣ 𝔫'.1) (h2 : 𝔫.1 ∣ 𝔫'.1)
    {χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    (hχ : χ₀.comp (narrowClassMap h1) = χ.comp (narrowClassMap h2))
    {g : AdelicFn F} (hg : g ∈ CuspFormsChar k 𝔪 χ₀) :
    g ∈ CuspFormsChar k 𝔫 χ := by
  subst heq
  have hsurj : Function.Surjective (narrowClassMap h2) :=
    classMap_surjective ((Modulus.dvd_iff (𝔪 := narrowRayModulus 𝔪) (𝔫 := narrowRayModulus 𝔫')).mpr
      ⟨by simpa using h2, Finset.Subset.refl _⟩)
  have hχ_eq : χ₀ = χ := MonoidHom.ext fun c ↦ by
    obtain ⟨c', rfl⟩ := hsurj c
    exact (MonoidHom.comp_apply χ₀ (narrowClassMap h1) c').symm.trans
      ((congrArg (· c') hχ).trans (MonoidHom.comp_apply χ (narrowClassMap h2) c'))
  rwa [← hχ_eq]

/-- Specialization of `local_conductor_dichotomy` at level `𝔫 * 𝔮` for a prime `𝔮` (`𝔮` arbitrary):
a form `f ∈ S_k(𝔫, χ)` supported on multiples of `𝔮` has `levelLower k 𝔮 f ∈ S_k(𝔫, χ)`. -/
theorem levelLower_mem_CuspFormsChar_same_level (P : PolarizationData F) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} (𝔮 : HeightOneSpectrum (𝓞 F)) {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 χ)
    (hsupp : IsSupportedOnDvd P k (primeIdeal0 𝔮) f) :
    levelLower k 𝔮 f ∈ CuspFormsChar k 𝔫 χ ∧
      f = levelRaise k (primeIdeal0 𝔮) (levelLower k 𝔮 f) := by
  let 𝔫' := 𝔫 * primeIdeal0 𝔮
  have hdiv : 𝔮.asIdeal ∣ 𝔫'.1 := dvd_mul_left 𝔮.asIdeal 𝔫.1
  have h_eq : idealDiv 𝔫' (primeIdeal0 𝔮) = 𝔫 := Subtype.ext <|
    mul_left_cancel₀ (ne_zero_ideal0 (primeIdeal0 𝔮)) <| by
      have hsp := congrArg Subtype.val (idealDiv_spec (𝔮 := primeIdeal0 𝔮) hdiv)
      rw [Submonoid.coe_mul, mul_comm 𝔫.1 (primeIdeal0 𝔮).1, Submonoid.coe_mul] at hsp
      exact hsp.symm
  have hf' : f ∈ CuspFormsChar k 𝔫' (χ.comp (narrowClassMap (dvd_mul_right 𝔫.1 (primeIdeal0 𝔮).1))) :=
    cuspFormsChar_mono_level (dvd_mul_right 𝔫.1 (primeIdeal0 𝔮).1) χ hf
  rcases local_conductor_dichotomy P hdiv hf' hsupp with rfl | ⟨χ₀, hχ₀, hg₀, hlr⟩
  · simp
  · exact ⟨levelLower_mem_CuspFormsChar_of_eq h_eq (idealDiv_dvd_self hdiv)
      (dvd_mul_right 𝔫.1 (primeIdeal0 𝔮).1) hχ₀ hg₀, hlr⟩

end Lib.HilbertModularForms
