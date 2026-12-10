module

public import Lib.HilbertModularForms.Newforms.CoprimeFilter
public import Lib.HilbertModularForms.Newforms.DescentAux
import Lib.HilbertModularForms.Newforms.LocalDichotomy
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local coset-average descent trace `Φ_𝔭` and Miyake Lemma 4.6.14

Re-exports `DescentAux` and proves nebentypus compatibility (`descentTrace_mem_CuspFormsChar`),
scalar action on `levelRaise k 𝔭` (`descentTrace_levelRaise_self`), coprime level independence
(`descentTrace_eq_of_mul_coprime`), commutation with `levelRaise k 𝔮` for `𝔮 ≠ 𝔭`
(`descentTrace_levelRaise_comm_of_ne`), and Miyake's Lemma 4.6.14 (`exists_descent_witness`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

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

private lemma diamond_eq_of_rayClassMk_eq {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔪)) {𝔞₁ 𝔞₂ : idealsPrimeTo (narrowRayModulus 𝔪)}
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
    · rw [count_eq_zero_of_not_dvd hv, neg_zero, WithZero.exp_zero]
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

theorem descentTrace_mem_CuspFormsChar {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hdiv : 𝔭.asIdeal ∣ 𝔫.1)
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {χ₀ : NarrowRayClassGroup (idealDiv 𝔫 (primeIdeal0 𝔭)) →* ℂˣ}
    (hχ : χ₀.comp (narrowClassMap (idealDiv_dvd_self hdiv)) = χ)
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 χ) :
    descentTrace k 𝔫 𝔭 f ∈ CuspFormsChar k (idealDiv 𝔫 (primeIdeal0 𝔭)) χ₀ := by
  let 𝔪 := idealDiv 𝔫 (primeIdeal0 𝔭)
  have hcusp := descentTrace_mem_CuspForms 𝔭 (CuspFormsChar_le_CuspForms k 𝔫 χ hf)
  refine ⟨⟨hcusp.1, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩, hcusp.2⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  have hdvd_mod : narrowRayModulus 𝔪 ∣ narrowRayModulus 𝔫 :=
    Modulus.dvd_iff.mpr ⟨idealDiv_dvd_self hdiv, Finset.Subset.refl _⟩
  obtain ⟨c, hc⟩ := classMap_surjective hdvd_mod (rayClassMk (narrowRayModulus 𝔪) 𝔞)
  obtain ⟨𝔞', rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) c
  let 𝔞₁ := TauCeti.NumberFieldArithmetic.idealsAwayInclusion F (Modulus.support_mono hdvd_mod) 𝔞'
  have hcent : ∀ (φ : AdelicFn F) (x : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
      rightTranslate (scalarGL (primeToIdele 𝔫 𝔞')) (rightTranslate x φ) =
        rightTranslate x (rightTranslate (scalarGL (primeToIdele 𝔫 𝔞')) φ) :=
    fun φ x ↦ by
      ext z g; simp only [rightTranslate, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]
      rw [show x * scalarGL (primeToIdele 𝔫 𝔞') = scalarGL (primeToIdele 𝔫 𝔞') * x by
        ext i j; simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]]
  have hcomm_trace : rightTranslate (scalarGL (primeToIdele 𝔫 𝔞')) (descentTrace k 𝔫 𝔭 f) =
      descentTrace k 𝔫 𝔭 (diamond 𝔫 𝔞' f) := by
    have := finite_descentQuotient (F := F) 𝔫 𝔭
    let : Fintype (K1 (F := F) 𝔪 ⧸ descentSubgroup 𝔫 𝔭) := Fintype.ofFinite _
    simp only [descentTrace_apply, map_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hcent _ (v.out : GL _ _)]; congr 1
    dsimp only [levelLower]
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hcent f (diagGL _ 1)]; rfl
  have hfa' := (Submodule.mem_iInf _).1 hf.1.2 𝔞'
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hfa'
  have hc' : narrowClassMap (idealDiv_dvd_self hdiv) (rayClassMk (narrowRayModulus 𝔫) 𝔞') =
      rayClassMk (narrowRayModulus 𝔪) 𝔞 := hc
  rw [diamond_eq_of_rayClassMk_eq hcusp.1 (hc.symm.trans (classMap_rayClassMk hdvd_mod 𝔞')),
    ← diamond_eq_rightTranslate_scalarGL 𝔞₁
      (by rw [toFractionalIdeal_primeToIdele 𝔫 𝔞',
        TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion])
      (fun v hv ↦ primeToIdele_apply_eq_one 𝔫 𝔞' (dvd_trans hv (idealDiv_dvd_self hdiv))) hcusp.1,
    hcomm_trace, hfa', map_smul]
  exact congrArg (fun c : ℂˣ ↦ (c : ℂ) • descentTrace k 𝔫 𝔭 f)
    (by rw [← hχ, MonoidHom.comp_apply, hc'])

theorem descentTrace_levelRaise_self {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (𝔭 : HeightOneSpectrum (𝓞 F)) {g : AdelicFn F}
    (hg : g ∈ CuspForms k (K1 (idealDiv 𝔫 (primeIdeal0 𝔭)))) :
    descentTrace k 𝔫 𝔭 (levelRaise k (primeIdeal0 𝔭) g) = (descentIndex (F := F) 𝔫 𝔭 : ℂ) • g := by
  have := finite_descentQuotient (F := F) 𝔫 𝔭
  let : Fintype (K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭)) ⧸ descentSubgroup 𝔫 𝔭) := Fintype.ofFinite _
  rw [descentTrace_apply]
  have hterm : ∀ v : K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭)) ⧸ descentSubgroup 𝔫 𝔭,
      rightTranslate (v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
        (levelLower k 𝔭 (levelRaise k (primeIdeal0 𝔭) g)) = g := by
    intro v
    have hll : levelLower k 𝔭 (levelRaise k (primeIdeal0 𝔭) g) = g :=
      levelLower_levelRaise_eq 𝔭 hg.1
    rw [hll]; ext z x
    exact mem_invariantSubmodule_iff.mp hg.1.1.1.2 (v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) v.out.2 z x
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, descentIndex,
    ← Nat.cast_smul_eq_nsmul ℂ]

private noncomputable def descentQuotientEquiv {𝔫 𝔡 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hdiv : 𝔭.asIdeal ∣ 𝔫.1) (hndvd : ¬ 𝔭.asIdeal ∣ 𝔡.1) :
    (K1 (F := F) (idealDiv (𝔫 * 𝔡) (primeIdeal0 𝔭)) ⧸ descentSubgroup (𝔫 * 𝔡) 𝔭) ≃
      (K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭)) ⧸ descentSubgroup 𝔫 𝔭) := by
  have hK_le : K1 (F := F) (idealDiv (𝔫 * 𝔡) (primeIdeal0 𝔭)) ≤
      K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭)) := by
    rw [idealDiv_mul_coprime hdiv]; exact level1_mono F Ideal.mul_le_left
  let φ : (K1 (F := F) (idealDiv (𝔫 * 𝔡) (primeIdeal0 𝔭)) ⧸ descentSubgroup (𝔫 * 𝔡) 𝔭) →
      (K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭)) ⧸ descentSubgroup 𝔫 𝔭) :=
    Quotient.map' (Subgroup.inclusion hK_le) fun a b hab ↦ by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      rcases Subgroup.mem_map.mp hab with ⟨k₁, hk₁, hk₁_eq⟩
      exact Subgroup.mem_map.mpr ⟨k₁, level1_mono F Ideal.mul_le_left hk₁, hk₁_eq⟩
  refine Equiv.ofBijective φ ⟨fun q₁ q₂ hq ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨u₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨u₂, rfl⟩ := Quotient.exists_rep q₂
    change QuotientGroup.mk (s := descentSubgroup 𝔫 𝔭) (Subgroup.inclusion hK_le u₁) =
      QuotientGroup.mk (s := descentSubgroup 𝔫 𝔭) (Subgroup.inclusion hK_le u₂) at hq
    rw [QuotientGroup.eq] at hq; rcases Subgroup.mem_map.mp hq with ⟨k₁, hk₁, hk₁_eq⟩
    refine QuotientGroup.eq.mpr (Subgroup.mem_map.mpr ⟨k₁, mem_K1_of_pointwise fun v ↦ ?_, hk₁_eq⟩)
    let d := diagGL (primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime) 1
    have hdk : k₁ = d⁻¹ * ((u₁⁻¹ * u₂ : K1 (F := F) (idealDiv (𝔫 * 𝔡) (primeIdeal0 𝔭))) : GL _ _) * d := by
      have h : d * k₁ * d⁻¹ = ((u₁⁻¹ * u₂ : K1 _) : GL _ _) := hk₁_eq; rw [← h]; group
    by_cases hv : v = 𝔭
    · subst hv; exact ⟨𝔫, k₁, hk₁, by rw [count_mul_ideal0, count_eq_zero_of_not_dvd hndvd, add_zero],
        fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    · obtain ⟨hd, hdinv⟩ := diag_unif_apply_ne 𝔭 hv
      refine ⟨idealDiv (𝔫 * 𝔡) (primeIdeal0 𝔭), u₁⁻¹ * u₂, (u₁⁻¹ * u₂).2,
        by conv_lhs => rw [idealDiv_spec (𝔪 := 𝔫 * 𝔡) (𝔮 := primeIdeal0 𝔭)
             (dvd_mul_of_dvd_left hdiv 𝔡.1)]
           rw [count_mul_ideal0, count_eq_zero_of_not_dvd (not_dvd_of_ne hv), zero_add],
        fun i j ↦ by rw [hdk]; exact conj_apply_eq_at hd hdinv (fun _ _ ↦ rfl) i j,
        fun i j ↦ by
          rw [hdk, show (d⁻¹ * ((u₁⁻¹ * u₂ : K1 _) : GL _ _) * d)⁻¹ =
              d⁻¹ * (((u₁⁻¹ * u₂ : K1 _)⁻¹ : K1 _) : GL _ _) * d by
            have h : (((u₁⁻¹ * u₂ : K1 _)⁻¹ : K1 _) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
                ((u₁⁻¹ * u₂ : K1 _) : GL _ _)⁻¹ := Subgroup.coe_inv _ (u₁⁻¹ * u₂)
            rw [h]; group]
          exact conj_apply_eq_at hd hdinv (fun _ _ ↦ rfl) i j⟩
  · obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨QuotientGroup.mk ⟨singlePlaceRep 𝔭 u.1,
        by rw [idealDiv_mul_coprime hdiv]; exact singlePlaceRep_mem_K1_mul hndvd u.2⟩,
      QuotientGroup.eq.mpr (singlePlaceRep_inv_mul_mem_descentSubgroup hdiv u.2)⟩

omit [NumberField.IsTotallyReal F] in
private lemma descentIndex_mul_coprime {𝔫 𝔡 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hdiv : 𝔭.asIdeal ∣ 𝔫.1) (hndvd : ¬ 𝔭.asIdeal ∣ 𝔡.1) :
    descentIndex (F := F) (𝔫 * 𝔡) 𝔭 = descentIndex (F := F) 𝔫 𝔭 :=
  Nat.card_congr (descentQuotientEquiv hdiv hndvd)

theorem descentTrace_eq_of_mul_coprime {k : ℤ} {𝔫 𝔡 : (Ideal (𝓞 F))⁰}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hdiv : 𝔭.asIdeal ∣ 𝔫.1) (hndvd : ¬ 𝔭.asIdeal ∣ 𝔡.1)
    {f : AdelicFn F} (hf : f ∈ CuspForms k (K1 𝔫)) :
    descentTrace k (𝔫 * 𝔡) 𝔭 f = descentTrace k 𝔫 𝔭 f := by
  have := finite_descentQuotient (F := F) (𝔫 * 𝔡) 𝔭; have := finite_descentQuotient (F := F) 𝔫 𝔭
  let : Fintype (K1 (F := F) (idealDiv (𝔫 * 𝔡) (primeIdeal0 𝔭)) ⧸ descentSubgroup (𝔫 * 𝔡) 𝔭) :=
    Fintype.ofFinite _
  let : Fintype (K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭)) ⧸ descentSubgroup 𝔫 𝔭) :=
    Fintype.ofFinite _
  rw [descentTrace_apply, descentTrace_apply]
  refine Fintype.sum_equiv (descentQuotientEquiv hdiv hndvd) _ _ fun v' ↦ ?_
  have hK_le : K1 (F := F) (idealDiv (𝔫 * 𝔡) (primeIdeal0 𝔭)) ≤
      K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭)) := by
    rw [idealDiv_mul_coprime hdiv]; exact level1_mono F Ideal.mul_le_left
  have hq_eq : QuotientGroup.mk (s := descentSubgroup 𝔫 𝔭) ⟨(v'.out : GL _ _), hK_le v'.out.2⟩ =
      descentQuotientEquiv hdiv hndvd v' :=
    congrArg (descentQuotientEquiv hdiv hndvd) (QuotientGroup.out_eq' v')
  rw [← QuotientGroup.out_eq' (descentQuotientEquiv hdiv hndvd v')] at hq_eq
  have hrel0 : (descentQuotientEquiv hdiv hndvd v').out⁻¹ * ⟨(v'.out : GL _ _), hK_le v'.out.2⟩ ∈
      descentSubgroup 𝔫 𝔭 := QuotientGroup.eq.mp hq_eq.symm
  exact rightTranslate_levelLower_eq 𝔭 hf.1.1.1.2 hrel0

private lemma levelRaise_eq_primeUniformizer {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰}
    (𝔮 : HeightOneSpectrum (𝓞 F)) {h : AdelicFn F} (hh : h ∈ CuspForms k (K1 𝔪)) :
    levelRaise k (primeIdeal0 𝔮) h =
      (((Ideal.absNorm (primeIdeal0 𝔮).1 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) •
        rightTranslate (diagGL (primeUniformizer (primeIdeal0 𝔮) 𝔮.isPrime)⁻¹ 1) h := by
  let ϖ := primeUniformizer (primeIdeal0 𝔮) 𝔮.isPrime
  let ι := idealIdele (FractionalIdeal.mk0 F (primeIdeal0 𝔮))
  have hu : ι * ϖ⁻¹ ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv]
    exact (congrArg (· * (toFractionalIdeal ϖ)⁻¹) (toFractionalIdeal_idealIdele _)).trans
      (by rw [toFractionalIdeal_primeUniformizer (primeIdeal0 𝔮) 𝔮.isPrime, mul_inv_cancel])
  have hrt : rightTranslate (diagGL ϖ⁻¹ 1) h = rightTranslate (diagGL ι⁻¹ 1) h := by
    ext z x; change h z (x * diagGL ϖ⁻¹ 1) = h z (x * diagGL ι⁻¹ 1)
    rw [show diagGL ϖ⁻¹ 1 = diagGL ι⁻¹ 1 * diagGL (ι * ϖ⁻¹) 1 by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [diagGL, TauCeti.diagGL_apply, Matrix.mul_apply, Fin.sum_univ_two], ← mul_assoc]
    exact mem_invariantSubmodule_iff.mp hh.1.1.1.2 _ (diagGL_mem_K1_of_mem_integralUnits 𝔪 hu) z _
  rw [levelRaise, hrt]; rfl

theorem descentTrace_levelRaise_comm_of_ne {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {𝔭 𝔮 : HeightOneSpectrum (𝓞 F)} (hdiv : 𝔭.asIdeal ∣ 𝔫.1) (hne : 𝔮 ≠ 𝔭)
    {g : AdelicFn F} (hg : g ∈ CuspForms k (K1 𝔫)) :
    descentTrace k (𝔫 * primeIdeal0 𝔮) 𝔭 (levelRaise k (primeIdeal0 𝔮) g) =
      levelRaise k (primeIdeal0 𝔮) (descentTrace k 𝔫 𝔭 g) := by
  have hndvd := not_dvd_of_ne hne.symm
  have hlr_cusp := levelRaise_mem_CuspForms (k := k) (𝔮 := primeIdeal0 𝔮) hg
  rw [levelRaise_eq_primeUniformizer 𝔮 (descentTrace_mem_CuspForms (k := k) 𝔭 hg)]
  have := finite_descentQuotient (F := F) (𝔫 * primeIdeal0 𝔮) 𝔭
  have := finite_descentQuotient (F := F) 𝔫 𝔭
  let : Fintype (K1 (F := F) (idealDiv (𝔫 * primeIdeal0 𝔮) (primeIdeal0 𝔭)) ⧸
      descentSubgroup (𝔫 * primeIdeal0 𝔮) 𝔭) := Fintype.ofFinite _
  let : Fintype (K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭)) ⧸ descentSubgroup 𝔫 𝔭) :=
    Fintype.ofFinite _
  rw [descentTrace_apply, descentTrace_apply, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (descentQuotientEquiv hdiv hndvd) _ _ fun v' ↦ ?_
  let q := descentQuotientEquiv hdiv hndvd v'
  let r := singlePlaceRep 𝔭 (q.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
  have hr_mem : r ∈ K1 (F := F) (idealDiv (𝔫 * primeIdeal0 𝔮) (primeIdeal0 𝔭)) := by
    rw [idealDiv_mul_coprime hdiv]; exact singlePlaceRep_mem_K1_mul hndvd q.out.2
  have hK_le : K1 (F := F) (idealDiv (𝔫 * primeIdeal0 𝔮) (primeIdeal0 𝔭)) ≤
      K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭)) := by
    rw [idealDiv_mul_coprime hdiv]; exact level1_mono F Ideal.mul_le_left
  have hr_eq_q : QuotientGroup.mk (s := descentSubgroup 𝔫 𝔭) ⟨r, hK_le hr_mem⟩ = q := by
    rw [← QuotientGroup.out_eq' q]
    exact QuotientGroup.eq.mpr (singlePlaceRep_inv_mul_mem_descentSubgroup hdiv q.out.2)
  have hr_eq_v' : QuotientGroup.mk (s := descentSubgroup (𝔫 * primeIdeal0 𝔮) 𝔭) ⟨r, hr_mem⟩ = v' :=
    (descentQuotientEquiv hdiv hndvd).injective hr_eq_q
  rw [← QuotientGroup.out_eq' v'] at hr_eq_v'; rw [← QuotientGroup.out_eq' q] at hr_eq_q
  have hrel1 : (⟨r, hr_mem⟩ : K1 (F := F) (idealDiv (𝔫 * primeIdeal0 𝔮) (primeIdeal0 𝔭)))⁻¹ *
      v'.out ∈ descentSubgroup (𝔫 * primeIdeal0 𝔮) 𝔭 := QuotientGroup.eq.mp hr_eq_v'
  have hrel2 : (⟨r, hK_le hr_mem⟩ : K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭)))⁻¹ * q.out ∈
      descentSubgroup 𝔫 𝔭 := QuotientGroup.eq.mp hr_eq_q
  rw [rightTranslate_levelLower_eq 𝔭 hlr_cusp.1.1.1.2 hrel1,
    rightTranslate_levelLower_eq 𝔭 hg.1.1.1.2 hrel2, levelRaise_eq_primeUniformizer 𝔮 hg]
  simp only [map_smul]; congr 1
  have hcomm_r : diagGL (primeUniformizer (primeIdeal0 𝔮) 𝔮.isPrime)⁻¹ 1 * r =
      r * diagGL (primeUniformizer (primeIdeal0 𝔮) 𝔮.isPrime)⁻¹ 1 :=
    commute_of_disjoint_places hne
      (fun i j v hv ↦ by rw [← diagGL_inv]; exact (diag_unif_apply_ne 𝔮 hv).2 i j)
      (fun i j v hv ↦ ((singlePlaceRep_at 𝔭 q.out).2 hv).1 i j)
  have hcomm_d : ∀ a b : 𝔸ᶠ[𝓞 F, F]ˣ, diagGL a 1 * diagGL b 1 = diagGL b 1 * diagGL a 1 :=
    fun a b ↦ by ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  ext z x
  simp only [levelLower, LinearMap.smul_apply, rightTranslate, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.smul_apply, smul_eq_mul, mul_assoc]
  congr 2; rw [hcomm_d, ← mul_assoc r, ← hcomm_r, mul_assoc]

/-- **Miyake Lemma 4.6.14 (Descent witness):**
For `𝔭 ∣ 𝔫`, `𝔭 ∉ M`, `χ = χ₀ ∘ narrowClassMap`, and `f ∈ S_k(𝔫, χ)` whose `q`-expansion vanishes
at all `𝔪` coprime to `insert 𝔭 M`, there exists `F₀ ∈ S_k(𝔫 / 𝔭, χ₀)` satisfying
`c(𝔪, F₀) = c(𝔭 · 𝔪, f)` for every `𝔪` coprime to `M`. -/
theorem exists_descent_witness (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)} (hdiv : 𝔭.asIdeal ∣ 𝔫.1)
    {M : Finset (HeightOneSpectrum (𝓞 F))} (hpM : 𝔭 ∉ M)
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {χ₀ : NarrowRayClassGroup (idealDiv 𝔫 (primeIdeal0 𝔭)) →* ℂˣ}
    (hχ : χ₀.comp (narrowClassMap (idealDiv_dvd_self hdiv)) = χ)
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 χ)
    (hvan : ∀ 𝔪 : (Ideal (𝓞 F))⁰,
      (∀ v : HeightOneSpectrum (𝓞 F), v = 𝔭 ∨ v ∈ M → ¬ v.asIdeal ∣ 𝔪.1) →
      (qExp P k f).coeff 𝔪 = 0) :
    ∃ F₀ ∈ CuspFormsChar k (idealDiv 𝔫 (primeIdeal0 𝔭)) χ₀,
      ∀ 𝔪 : (Ideal (𝓞 F))⁰, (∀ v ∈ M, ¬ v.asIdeal ∣ 𝔪.1) →
        (qExp P k F₀).coeff 𝔪 = (qExp P k f).coeff (primeIdeal0 𝔭 * 𝔪) := by
  classical
  let L := idealFinsetProd M
  have hndvd_L : ¬ 𝔭.asIdeal ∣ L.1 := by
    suffices h : ∀ S : Finset (HeightOneSpectrum (𝓞 F)), 𝔭 ∉ S → ¬ 𝔭.asIdeal ∣ (idealFinsetProd S).1 from h M hpM
    intro S hS; induction S using Finset.induction_on with
    | empty =>
      intro hd; rw [show (idealFinsetProd (∅ : Finset (HeightOneSpectrum (𝓞 F)))).1 = ⊤ by simp [idealFinsetProd]] at hd
      exact 𝔭.isPrime.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp hd))
    | insert a s ha ih =>
      intro hd; rw [show (idealFinsetProd (insert a s)).1 = (primeIdeal0 a).1 * (idealFinsetProd s).1 by simp [idealFinsetProd, Finset.prod_insert ha]] at hd
      exact (𝔭.isPrime.mul_le.mp (Ideal.dvd_iff_le.mp hd)).elim
        (fun h1 ↦ hS ((HeightOneSpectrum.ext (a.isMaximal.eq_of_le 𝔭.isPrime.ne_top h1)) ▸ Finset.mem_insert_self a s))
        (fun h2 ↦ ih (fun hm ↦ hS (Finset.mem_insert_of_mem hm)) (Ideal.dvd_iff_le.mpr h2))
  have hndvd_mul : ∀ {a b : (Ideal (𝓞 F))⁰}, ¬ 𝔭.asIdeal ∣ a.1 → ¬ 𝔭.asIdeal ∣ b.1 → ¬ 𝔭.asIdeal ∣ (a * b).1 :=
    fun ha hb hd ↦ (𝔭.isPrime.mul_le.mp (Ideal.dvd_iff_le.mp hd)).elim (fun h ↦ ha (Ideal.dvd_iff_le.mpr h)) (fun h ↦ hb (Ideal.dvd_iff_le.mpr h))
  have hndvd_LL := hndvd_mul hndvd_L hndvd_L; have hndvd_LLL := hndvd_mul hndvd_LL hndvd_L
  obtain ⟨h, g, hh, hg, hf_eq, hq_h⟩ := exists_iterCoprimeFilter P hk M hf
  have hsupp : IsSupportedOnDvd P k (primeIdeal0 𝔭) h := fun 𝔪 hm ↦ by
    rw [hq_h 𝔪]; split_ifs with hM; exact hvan 𝔪 fun v hv ↦ hv.elim (fun heq ↦ heq ▸ hm) (hM v); rfl
  have hdiv_LL : 𝔭.asIdeal ∣ (𝔫 * (L * L)).1 := dvd_mul_of_dvd_left hdiv _
  have htrace_h : ∃ h₀ ∈ CuspForms k (K1 (idealDiv (𝔫 * (L * L)) (primeIdeal0 𝔭))),
      h = levelRaise k (primeIdeal0 𝔭) h₀ ∧ descentTrace k (𝔫 * (L * L)) 𝔭 h = (descentIndex (F := F) 𝔫 𝔭 : ℂ) • h₀ := by
    rcases local_conductor_dichotomy P hdiv_LL hh hsupp with rfl | ⟨ψ₀, _, hh₀, heq_h⟩
    · exact ⟨0, (CuspForms k _).zero_mem, by simp, by simp⟩
    · refine ⟨levelLower k 𝔭 h, CuspFormsChar_le_CuspForms k _ ψ₀ hh₀, heq_h, ?_⟩
      conv_lhs => rw [heq_h]
      rw [descentTrace_levelRaise_self 𝔭 (CuspFormsChar_le_CuspForms k _ ψ₀ hh₀), descentIndex_mul_coprime hdiv hndvd_LL]
  obtain ⟨h₀, hh₀, hh_eq, htrace_h_eq⟩ := htrace_h
  let F₀ : AdelicFn F := ((descentIndex (F := F) 𝔫 𝔭 : ℂ)⁻¹) • descentTrace k 𝔫 𝔭 f
  refine ⟨F₀, Submodule.smul_mem _ _ (descentTrace_mem_CuspFormsChar hdiv hχ hf), fun 𝔪 h𝔪 ↦ ?_⟩
  have hF₀_eq : descentTrace k 𝔫 𝔭 f = (descentIndex (F := F) 𝔫 𝔭 : ℂ) • h₀ +
      ∑ 𝔮 : M, levelRaise k (primeIdeal0 𝔮.1) (descentTrace k (𝔫 * (L * L)) 𝔭 (g 𝔮)) := by
    rw [← descentTrace_eq_of_mul_coprime hdiv hndvd_LLL (CuspFormsChar_le_CuspForms k 𝔫 χ hf)]; conv_lhs => rw [hf_eq]
    rw [map_add, map_sum, show 𝔫 * (L * L * L) = (𝔫 * (L * L)) * L by rw [mul_assoc 𝔫, mul_assoc L L L],
      descentTrace_eq_of_mul_coprime hdiv_LL hndvd_L (CuspFormsChar_le_CuspForms k _ _ hh), htrace_h_eq]
    congr 1; refine Finset.sum_congr rfl fun 𝔮 _ ↦ ?_
    have hq_dvd_L : (primeIdeal0 𝔮.1).1 ∣ L.1 := by simpa [L, idealFinsetProd] using Finset.dvd_prod_of_mem (fun x ↦ (primeIdeal0 x).1) 𝔮.2
    have hL_eq : 𝔫 * (L * L) * L = (𝔫 * (L * L) * primeIdeal0 𝔮.1) * idealDiv L (primeIdeal0 𝔮.1) := by
      conv_lhs => rhs; rw [idealDiv_spec hq_dvd_L]
      simp only [mul_assoc]
    rw [hL_eq, descentTrace_eq_of_mul_coprime (dvd_mul_of_dvd_left hdiv_LL _)
      (fun hd ↦ hndvd_L (dvd_trans hd (idealDiv_dvd_self hq_dvd_L))) (levelRaise_mem_CuspForms (hg 𝔮)),
      descentTrace_levelRaise_comm_of_ne hdiv_LL (fun heq ↦ hpM (heq ▸ 𝔮.2)) (hg 𝔮)]
  have htrace_hol : descentTrace k 𝔫 𝔭 f ∈ holomorphicSubmodule :=
    ModularForms_le_holomorphic k _ (descentTrace_mem_CuspForms 𝔭 (CuspFormsChar_le_CuspForms k 𝔫 χ hf)).1
  have hq_sum : qExp P k (descentTrace k 𝔫 𝔭 f) = (descentIndex (F := F) 𝔫 𝔭 : ℂ) • qExp P k h₀ +
      ∑ 𝔮 : M, levelRaiseQ (primeIdeal0 𝔮.1) (qExp P k (descentTrace k (𝔫 * (L * L)) 𝔭 (g 𝔮))) := by
    have hq_lin := congrArg (qExpLinear P k) (Subtype.ext (by simp [hF₀_eq]) :
      (⟨descentTrace k 𝔫 𝔭 f, htrace_hol⟩ : holomorphicSubmodule) =
      (descentIndex (F := F) 𝔫 𝔭 : ℂ) • ⟨h₀, ModularForms_le_holomorphic k _ hh₀.1⟩ +
        ∑ 𝔮 : M, ⟨levelRaise k (primeIdeal0 𝔮.1) (descentTrace k (𝔫 * (L * L)) 𝔭 (g 𝔮)),
          ModularForms_le_holomorphic k _ (levelRaise_mem (descentTrace_mem_CuspForms 𝔭 (hg 𝔮)).1)⟩)
    rw [map_add, map_smul, map_sum] at hq_lin; refine hq_lin.trans ?_; congr 1
    exact Finset.sum_congr rfl fun 𝔮 _ ↦ qExp_levelRaise P (descentTrace_mem_CuspForms 𝔭 (hg 𝔮)).1
  have hcoeff_F₀ : (qExp P k F₀).coeff 𝔪 = (qExp P k h₀).coeff 𝔪 := by
    rw [show qExp P k F₀ = ((descentIndex (F := F) 𝔫 𝔭 : ℂ)⁻¹) • qExp P k (descentTrace k 𝔫 𝔭 f) from
        (qExpLinear P k).map_smul _ ⟨descentTrace k 𝔫 𝔭 f, htrace_hol⟩,
      QExpansion.coeff, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, hq_sum]
    simp only [Prod.fst_add, Pi.add_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Finset.sum_apply]
    rw [Finset.sum_eq_zero fun 𝔮 _ ↦ by simp [levelRaiseQ, h𝔪 𝔮.1 𝔮.2], add_zero, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (descentIndex_pos 𝔫 𝔭).ne'), one_mul]; rfl
  have hcoeff_h : (qExp P k h).coeff (primeIdeal0 𝔭 * 𝔪) = (qExp P k h₀).coeff 𝔪 := by
    rw [hh_eq, qExp_levelRaise P hh₀.1, levelRaiseQ]
    have hid : idealDiv (primeIdeal0 𝔭 * 𝔪) (primeIdeal0 𝔭) = 𝔪 := Subtype.ext
      (mul_left_cancel₀ (ne_zero_ideal0 (primeIdeal0 𝔭)) (congrArg Subtype.val (idealDiv_spec (dvd_mul_right (primeIdeal0 𝔭).1 𝔪.1)).symm))
    simp [QExpansion.coeff, hid]
  have hM_pm : ∀ 𝔮 ∈ M, ¬ 𝔮.asIdeal ∣ (primeIdeal0 𝔭 * 𝔪).1 := fun 𝔮 h𝔮 hd ↦
    (𝔮.isPrime.mul_le.mp (Ideal.dvd_iff_le.mp hd)).elim
      (fun h1 ↦ hpM ((HeightOneSpectrum.ext (𝔭.isMaximal.eq_of_le 𝔮.isPrime.ne_top h1)) ▸ h𝔮))
      (fun h2 ↦ h𝔪 𝔮 h𝔮 (Ideal.dvd_iff_le.mpr h2))
  rw [hcoeff_F₀, ← hcoeff_h, hq_h (primeIdeal0 𝔭 * 𝔪)]; split_ifs; rfl

end Lib.HilbertModularForms
