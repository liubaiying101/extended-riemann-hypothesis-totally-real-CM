module

public import Lib.HilbertModularForms.Newforms.LocalB1Factor
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Base properties of the `B₁(𝓞_𝔭)`-averaging operator `localBorelAvg`

Defines `localBorelAvg 𝔭 m : AdelicFn F →ₗ[ℂ] AdelicFn F` by averaging over the finite quotient
`localB1 𝔭 ⧸ localB1Cong 𝔭 m`, and proves:
1. `localBorelAvg_mem_cuspFormsChar`: maps `localPrincipalCong 𝔭 m`-fixed vectors in `localSubrep 𝔭 f`
   into `CuspFormsChar k (𝔫 * 𝔭^m) _`.
2. `localBorelAvg_eq_self_of_mem_cuspForms`: fixes `CuspForms k (K1 (𝔫 * 𝔭^m))`.
3. `localBorelAvg_rightTranslate_localB1`: invariant under `localB1 𝔭`.
4. `localBorelAvg_succ_eq`: depth consistency `localBorelAvg 𝔭 (m + 1) v = localBorelAvg 𝔭 m v`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Normalized `B₁(𝓞_𝔭)`-averaging operator at congruence depth `m`. -/
def localBorelAvg (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) : AdelicFn F →ₗ[ℂ] AdelicFn F :=
  ((Nat.card (localB1 𝔭 ⧸ localB1Cong 𝔭 m) : ℂ)⁻¹) •
    ∑ᶠ q : localB1 𝔭 ⧸ localB1Cong 𝔭 m,
      rightTranslate (singlePlaceGL 𝔭 (q.out : localB1 𝔭).1)

omit [NumberField.IsTotallyReal F] in
private lemma localBorelAvg_apply (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ)
    [Fintype (localB1 𝔭 ⧸ localB1Cong 𝔭 m)] (v : AdelicFn F) :
    localBorelAvg 𝔭 m v =
      ((Nat.card (localB1 𝔭 ⧸ localB1Cong 𝔭 m) : ℂ)⁻¹) •
        ∑ q : localB1 𝔭 ⧸ localB1Cong 𝔭 m,
          rightTranslate (singlePlaceGL 𝔭 (q.out : localB1 𝔭).1) v := by
  rw [localBorelAvg, LinearMap.smul_apply, finsum_eq_sum_of_fintype, LinearMap.sum_apply]

omit [NumberField.IsTotallyReal F] in
private lemma rightTranslate_mul (g₁ g₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (w : AdelicFn F) :
    rightTranslate g₁ (rightTranslate g₂ w) = rightTranslate (g₁ * g₂) w := by
  ext z x; simp [rightTranslate, mul_assoc]

omit [NumberField.IsTotallyReal F] in
private lemma localB1Cong_normal (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) :
    (localB1Cong 𝔭 m).Normal :=
  ⟨fun _ hu b ↦ localPrincipalCong_conj_mem_of_mem_localB1 b.2 hu⟩

omit [NumberField.IsTotallyReal F] in
private lemma rightTranslate_localBorelAvg_mem_localB1 {𝔭 : HeightOneSpectrum (𝓞 F)}
    {m : ℕ} {v : AdelicFn F}
    (hfix : ∀ u ∈ localPrincipalCong 𝔭 m, rightTranslate (singlePlaceGL 𝔭 u) v = v)
    {b : GL (Fin 2) (New.LocField 𝔭)} (hb : b ∈ localB1 𝔭) :
    rightTranslate (singlePlaceGL 𝔭 b) (localBorelAvg 𝔭 m v) = localBorelAvg 𝔭 m v := by
  have := finite_localB1_quot (F := F) 𝔭 m
  let : Fintype (localB1 𝔭 ⧸ localB1Cong 𝔭 m) := Fintype.ofFinite _
  rw [localBorelAvg_apply, map_smul, map_sum]; congr 1
  let b₀ : localB1 𝔭 := ⟨b, hb⟩
  refine Fintype.sum_equiv (MulAction.toPerm b₀) _ _ fun q ↦ ?_
  have hq : ((b₀ • q).out⁻¹ * (b₀ * q.out) : localB1 𝔭).1 ∈ localPrincipalCong 𝔭 m := by
    change (b₀ • q).out⁻¹ * (b₀ * q.out) ∈ localB1Cong 𝔭 m; rw [← QuotientGroup.eq]
    change QuotientGroup.mk (s := localB1Cong 𝔭 m) (b₀ • q).out = b₀ • QuotientGroup.mk q.out
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq']
  have heq : b * (q.out : localB1 𝔭).1 =
      ((b₀ • q).out : localB1 𝔭).1 * ((b₀ • q).out⁻¹ * (b₀ * q.out) : localB1 𝔭).1 := by simp [b₀]
  rw [rightTranslate_mul, ← map_mul, heq, map_mul, ← rightTranslate_mul, hfix _ hq]; rfl

omit [NumberField.IsTotallyReal F] in
private lemma localBorelAvg_rightTranslate_mem_localB1 {𝔭 : HeightOneSpectrum (𝓞 F)}
    {m : ℕ} {v : AdelicFn F}
    (hfix : ∀ u ∈ localPrincipalCong 𝔭 m, rightTranslate (singlePlaceGL 𝔭 u) v = v)
    {b : GL (Fin 2) (New.LocField 𝔭)} (hb : b ∈ localB1 𝔭) :
    localBorelAvg 𝔭 m (rightTranslate (singlePlaceGL 𝔭 b) v) = localBorelAvg 𝔭 m v := by
  have := finite_localB1_quot (F := F) 𝔭 m
  let : Fintype (localB1 𝔭 ⧸ localB1Cong 𝔭 m) := Fintype.ofFinite _
  have : (localB1Cong 𝔭 m).Normal := localB1Cong_normal 𝔭 m
  rw [localBorelAvg_apply 𝔭 m (rightTranslate (singlePlaceGL 𝔭 b) v), localBorelAvg_apply 𝔭 m v]
  congr 1; let b₀ : localB1 𝔭 := ⟨b, hb⟩
  let e : (localB1 𝔭 ⧸ localB1Cong 𝔭 m) ≃ (localB1 𝔭 ⧸ localB1Cong 𝔭 m) :=
    Equiv.mulRight (QuotientGroup.mk b₀)
  refine Fintype.sum_equiv e (fun q ↦ rightTranslate (singlePlaceGL 𝔭 (q.out : localB1 𝔭).1)
    (rightTranslate (singlePlaceGL 𝔭 b) v))
    (fun q ↦ rightTranslate (singlePlaceGL 𝔭 (q.out : localB1 𝔭).1) v) fun q ↦ ?_
  have hq : ((e q).out⁻¹ * (q.out * b₀) : localB1 𝔭).1 ∈ localPrincipalCong 𝔭 m := by
    change (e q).out⁻¹ * (q.out * b₀) ∈ localB1Cong 𝔭 m
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    change q * QuotientGroup.mk b₀ = QuotientGroup.mk (q.out * b₀)
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
  have heq : (q.out : localB1 𝔭).1 * b =
      ((e q).out : localB1 𝔭).1 * ((e q).out⁻¹ * (q.out * b₀) : localB1 𝔭).1 := by simp [b₀]
  rw [rightTranslate_mul, ← map_mul, heq, map_mul, ← rightTranslate_mul, hfix _ hq]

omit [NumberField.IsTotallyReal F] in
private lemma rightTranslate_localPrincipalCong_localBorelAvg {𝔭 : HeightOneSpectrum (𝓞 F)}
    {m : ℕ} {v : AdelicFn F}
    (hfix : ∀ u ∈ localPrincipalCong 𝔭 m, rightTranslate (singlePlaceGL 𝔭 u) v = v)
    {u : GL (Fin 2) (New.LocField 𝔭)} (hu : u ∈ localPrincipalCong 𝔭 m) :
    rightTranslate (singlePlaceGL 𝔭 u) (localBorelAvg 𝔭 m v) = localBorelAvg 𝔭 m v := by
  have := finite_localB1_quot (F := F) 𝔭 m
  let : Fintype (localB1 𝔭 ⧸ localB1Cong 𝔭 m) := Fintype.ofFinite _
  rw [localBorelAvg_apply, map_smul, map_sum]; congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hconj : (q.out : localB1 𝔭).1⁻¹ * u * (q.out : localB1 𝔭).1 ∈ localPrincipalCong 𝔭 m := by
    simpa using localPrincipalCong_conj_mem_of_mem_localB1 ((localB1 𝔭).inv_mem q.out.2) hu
  have heq : u * (q.out : localB1 𝔭).1 =
      (q.out : localB1 𝔭).1 * ((q.out : localB1 𝔭).1⁻¹ * u * (q.out : localB1 𝔭).1) := by group
  rw [rightTranslate_mul, ← map_mul, heq, map_mul, ← rightTranslate_mul, hfix _ hconj]

omit [NumberField.IsTotallyReal F] in
private lemma loc_mul_eq_one (𝔭 : HeightOneSpectrum (𝓞 F)) {A B : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (h : A * B = 1) :
    Matrix.of (fun i j ↦ ((A : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭 : New.LocField 𝔭)) *
      Matrix.of (fun i j ↦ ((B : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭 : New.LocField 𝔭)) = 1 :=
  Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ M i j 𝔭)
      (by rw [← Units.val_mul, h, Units.val_one] :
        (A : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (B : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = 1)
    rw [Matrix.mul_apply, Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply,
      FiniteAdeleRing.mul_apply] at hmul
    exact hmul.trans (by fin_cases i <;> fin_cases j <;> simp)

private lemma localSubrep_fixed_of_mem_K1_eq_one_at {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {𝔭 : HeightOneSpectrum (𝓞 F)} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫))
    {k' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hk' : k' ∈ K1 𝔫)
    (hk'1 : ∀ i j, (k' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭 =
      (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭)
    {w : AdelicFn F} (hw : w ∈ localSubrep 𝔭 f) :
    rightTranslate k' w = w := by
  induction hw using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨g, rfl⟩
    have hcomm : k' * singlePlaceGL 𝔭 g = singlePlaceGL 𝔭 g * k' := by
      apply Units.ext; apply Matrix.ext; intro i j; apply FiniteAdeleRing.ext F; intro v
      change (∑ r : Fin 2, (k' : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) i r * (singlePlaceGL 𝔭 g : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) r j) v =
        (∑ r : Fin 2, (singlePlaceGL 𝔭 g : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) i r * (k' : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) r j) v
      simp only [Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply]
      by_cases hv : v = 𝔭
      · subst hv; fin_cases i <;> fin_cases j <;> simp [hk'1]
      · fin_cases i <;> fin_cases j <;> simp [singlePlaceGL_apply_ne 𝔭 g _ _ hv]
    have hinv_f : rightTranslate k' f = f := by
      ext z x; exact mem_invariantSubmodule_iff.mp hf.1.1.2 k' hk' z x
    rw [rightTranslate_mul, hcomm, ← rightTranslate_mul, hinv_f]
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add, hx, hy]
  | smul c _ _ hx => rw [map_smul, hx]

private lemma localSubrep_mem_cusp_and_diamond {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ} {𝔭 : HeightOneSpectrum (𝓞 F)} (m : ℕ)
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 ψ)
    {w : AdelicFn F} (hw : w ∈ localSubrep 𝔭 f) :
    w ∈ automorphicSubmodule k ∧ w ∈ holomorphicSubmodule ∧
      w ∈ boundedAtCuspsSubmodule ∧ w ∈ zeroAtCuspsSubmodule ∧
      ∀ 𝔞 : idealsPrimeTo (narrowRayModulus (𝔫 * primeIdeal0 𝔭 ^ m)),
        w ∈ LinearMap.ker (diamond (𝔫 * primeIdeal0 𝔭 ^ m) 𝔞 -
          (ψ (narrowClassMap (𝔪 := 𝔫) (𝔫 := 𝔫 * primeIdeal0 𝔭 ^ m)
            (dvd_mul_right 𝔫.1 (primeIdeal0 𝔭 ^ m).1)
            (rayClassMk (narrowRayModulus (𝔫 * primeIdeal0 𝔭 ^ m)) 𝔞)) : ℂ) • LinearMap.id) := by
  have hf_cusp : f ∈ CuspForms k (K1 𝔫) := CuspFormsChar_le_CuspForms k 𝔫 ψ hf
  induction hw using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨g, rfl⟩
    refine ⟨mem_automorphicSubmodule_iff.mpr fun γ hγ x ↦ ?_,
      fun x ↦ hf_cusp.1.1.2 (x * singlePlaceGL 𝔭 g),
      fun x ↦ hf_cusp.1.2 (x * singlePlaceGL 𝔭 g),
      fun x ↦ hf_cusp.2 (x * singlePlaceGL 𝔭 g), fun 𝔞 ↦ ?_⟩
    · simpa [rightTranslate, mul_assoc] using
        mem_automorphicSubmodule_iff.mp hf_cusp.1.1.1.1 γ hγ (x * singlePlaceGL 𝔭 g)
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero]
      let hdvd_mod : narrowRayModulus 𝔫 ∣ narrowRayModulus (𝔫 * primeIdeal0 𝔭 ^ m) :=
        narrowRayModulus_dvd_mul 𝔫 (primeIdeal0 𝔭 ^ m)
      let 𝔞₀ := TauCeti.NumberFieldArithmetic.idealsAwayInclusion F (Modulus.support_mono hdvd_mod) 𝔞
      have h1 : diamond (𝔫 * primeIdeal0 𝔭 ^ m) 𝔞 f = diamond 𝔫 𝔞₀ f :=
        diamond_eq_rightTranslate_scalarGL 𝔞₀
          (by rw [toFractionalIdeal_primeToIdele _ 𝔞,
            TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion])
          (fun v hv ↦ primeToIdele_apply_eq_one _ 𝔞 (dvd_trans hv (dvd_mul_right 𝔫.1 _)))
          hf_cusp.1
      have h2 := (Submodule.mem_iInf _).1 hf.1.2 𝔞₀
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at h2
      have h3 : narrowClassMap (𝔪 := 𝔫) (𝔫 := 𝔫 * primeIdeal0 𝔭 ^ m)
          (dvd_mul_right 𝔫.1 (primeIdeal0 𝔭 ^ m).1)
          (rayClassMk (narrowRayModulus (𝔫 * primeIdeal0 𝔭 ^ m)) 𝔞) =
          rayClassMk (narrowRayModulus 𝔫) 𝔞₀ := classMap_rayClassMk hdvd_mod 𝔞
      have hcomm : singlePlaceGL 𝔭 g * scalarGL (primeToIdele (𝔫 * primeIdeal0 𝔭 ^ m) 𝔞) =
          scalarGL (primeToIdele (𝔫 * primeIdeal0 𝔭 ^ m) 𝔞) * singlePlaceGL 𝔭 g := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
            Fin.sum_univ_two, mul_comm]
      have hdiam_comm : diamond (𝔫 * primeIdeal0 𝔭 ^ m) 𝔞 (rightTranslate (singlePlaceGL 𝔭 g) f) =
          rightTranslate (singlePlaceGL 𝔭 g) (diamond (𝔫 * primeIdeal0 𝔭 ^ m) 𝔞 f) := by
        ext z x; simp [diamond, rightTranslate, mul_assoc, hcomm]
      rw [hdiam_comm, h1, h2, map_smul, h3]
  | zero => exact ⟨(automorphicSubmodule k).zero_mem, holomorphicSubmodule.zero_mem,
      boundedAtCuspsSubmodule.zero_mem, zeroAtCuspsSubmodule.zero_mem, fun _ ↦ (LinearMap.ker _).zero_mem⟩
  | add _ _ _ _ hx hy => exact ⟨(automorphicSubmodule k).add_mem hx.1 hy.1,
      holomorphicSubmodule.add_mem hx.2.1 hy.2.1, boundedAtCuspsSubmodule.add_mem hx.2.2.1 hy.2.2.1,
      zeroAtCuspsSubmodule.add_mem hx.2.2.2.1 hy.2.2.2.1, fun 𝔞 ↦ (LinearMap.ker _).add_mem (hx.2.2.2.2 𝔞) (hy.2.2.2.2 𝔞)⟩
  | smul c _ _ hx => exact ⟨(automorphicSubmodule k).smul_mem c hx.1,
      holomorphicSubmodule.smul_mem c hx.2.1, boundedAtCuspsSubmodule.smul_mem c hx.2.2.1,
      zeroAtCuspsSubmodule.smul_mem c hx.2.2.2.1, fun 𝔞 ↦ (LinearMap.ker _).smul_mem c (hx.2.2.2.2 𝔞)⟩

theorem localBorelAvg_mem_cuspFormsChar {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ} {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1)
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 ψ)
    {m : ℕ} (hm : 1 ≤ m) {v : AdelicFn F} (hv : v ∈ localSubrep 𝔭 f)
    (hfix : ∀ u ∈ localPrincipalCong 𝔭 m, rightTranslate (singlePlaceGL 𝔭 u) v = v) :
    localBorelAvg 𝔭 m v ∈ CuspFormsChar k (𝔫 * primeIdeal0 𝔭 ^ m)
      (ψ.comp (narrowClassMap (dvd_mul_right 𝔫.1 (primeIdeal0 𝔭 ^ m).1))) := by
  let _ := hm
  set 𝔪 := 𝔫 * primeIdeal0 𝔭 ^ m
  have hf_cusp : f ∈ CuspForms k (K1 𝔫) := CuspFormsChar_le_CuspForms k 𝔫 ψ hf
  have hw_sub : localBorelAvg 𝔭 m v ∈ localSubrep 𝔭 f := by
    have := finite_localB1_quot (F := F) 𝔭 m
    let : Fintype (localB1 𝔭 ⧸ localB1Cong 𝔭 m) := Fintype.ofFinite _
    rw [localBorelAvg_apply]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ ↦ rightTranslate_mem_localSubrep 𝔭 f _ hv)
  obtain ⟨haut, hhol, hbd, hcusp, hchar⟩ := localSubrep_mem_cusp_and_diamond m hf hw_sub
  have hinv : localBorelAvg 𝔭 m v ∈ invariantSubmodule (K1 𝔪) := by
    rw [mem_invariantSubmodule_iff]
    intro k₁ hk₁ z x
    change rightTranslate k₁ (localBorelAvg 𝔭 m v) z x = localBorelAvg 𝔭 m v z x
    refine congrFun (congrFun ?_ z) x
    let k_loc : GL (Fin 2) (New.LocField 𝔭) :=
      ⟨Matrix.of fun i j ↦ ((k₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭 : New.LocField 𝔭),
       Matrix.of fun i j ↦ (((k₁⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭 : New.LocField 𝔭),
       loc_mul_eq_one 𝔭 (mul_inv_cancel k₁), loc_mul_eq_one 𝔭 (inv_mul_cancel k₁)⟩
    have hk_loc : k_loc ∈ localK1 𝔪 𝔭 := by
      rw [localK1, Subgroup.mem_comap, mem_level1_iff]
      obtain ⟨hk₁_int, hk₁inv_int, hk₁_c, hk₁_d⟩ := mem_level1_iff.mp hk₁
      have hsp_int : ∀ {y : GL (Fin 2) (New.LocField 𝔭)},
          (∀ i j : Fin 2, y.1 i j ∈ 𝔭.adicCompletionIntegers F) →
          ∀ i j : Fin 2, ((singlePlaceGL 𝔭 y : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
            Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F :=
        fun {y} hy i j ↦ by
          rw [mem_integralAdeles]; intro w; by_cases hw : w = 𝔭
          · rw [hw, singlePlaceGL_apply_self]; exact hy i j
          · rw [singlePlaceGL_apply_ne 𝔭 y i j hw]; split_ifs <;> simp [one_mem, zero_mem]
      have hkl_int := hsp_int (y := k_loc) (fun i j ↦ mem_integralAdeles.mp (hk₁_int i j) 𝔭)
      have hs1 : single F 𝔭 (1 : New.LocField 𝔭) ∈ integralAdeles (𝓞 F) F :=
        mem_integralAdeles.mpr ((single_mem_integralAdeles_iff _).mpr (one_mem _))
      refine ⟨hkl_int, fun i j ↦ map_inv (singlePlaceGL 𝔭) k_loc ▸
          hsp_int (y := k_loc⁻¹) (fun i j ↦ mem_integralAdeles.mp (hk₁inv_int i j) 𝔭) i j, ?_, ?_⟩
      · have hc_eq : (⟨_, hkl_int 1 0⟩ : integralAdeles (𝓞 F) F) =
            ⟨_, hk₁_int 1 0⟩ * ⟨single F 𝔭 1, hs1⟩ := by
          apply Subtype.ext; apply FiniteAdeleRing.ext F; intro w
          rw [Subalgebra.coe_mul, FiniteAdeleRing.mul_apply]; by_cases hw : w = 𝔭
          · rw [hw, singlePlaceGL_apply_self, single_apply_self, mul_one]; rfl
          · rw [singlePlaceGL_apply_ne 𝔭 k_loc 1 0 hw, single_apply_of_ne hw, mul_zero]; simp
        exact hc_eq ▸ Ideal.mul_mem_right _ _ hk₁_c
      · have hd_eq : (⟨_, hkl_int 1 1⟩ - 1 : integralAdeles (𝓞 F) F) =
            (⟨_, hk₁_int 1 1⟩ - 1) * ⟨single F 𝔭 1, hs1⟩ := by
          apply Subtype.ext; apply FiniteAdeleRing.ext F; intro w
          simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one,
            FiniteAdeleRing.mul_apply, FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply]
          by_cases hw : w = 𝔭
          · rw [hw, singlePlaceGL_apply_self, single_apply_self, mul_one]; rfl
          · rw [singlePlaceGL_apply_ne 𝔭 k_loc 1 1 hw, single_apply_of_ne hw, mul_zero]; simp
        exact hd_eq ▸ Ideal.mul_mem_right _ _ hk₁_d
    let k' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (singlePlaceGL 𝔭 k_loc)⁻¹ * k₁
    have hk'_mem : k' ∈ K1 𝔫 :=
      level1_mono F Ideal.mul_le_left ((K1 𝔪).mul_mem ((K1 𝔪).inv_mem hk_loc) hk₁)
    have hk'1 : ∀ i j, (k' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭 =
        (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭 := fun i j ↦ by
      dsimp only [k']; rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply,
        ← map_inv (singlePlaceGL 𝔭), singlePlaceGL_apply_self]
      have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ M i j 𝔭)
        (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one] :
          ((k₁⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
            (k₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = 1)
      simpa [Matrix.mul_apply, Fin.sum_univ_two, FiniteAdeleRing.add_apply,
        FiniteAdeleRing.mul_apply, k_loc] using hmul
    obtain ⟨b, hb, u, hu, hfac⟩ := localK1_factor h𝔭 m hk_loc
    have hk₁_eq : k₁ = singlePlaceGL 𝔭 b * (singlePlaceGL 𝔭 u * k') := by
      rw [← mul_assoc, ← map_mul, ← hfac]; simp [k']
    rw [hk₁_eq, ← rightTranslate_mul, ← rightTranslate_mul,
      localSubrep_fixed_of_mem_K1_eq_one_at hf_cusp.1 hk'_mem hk'1 hw_sub,
      rightTranslate_localPrincipalCong_localBorelAvg hfix hu,
      rightTranslate_localBorelAvg_mem_localB1 hfix hb]
  exact ⟨⟨⟨⟨⟨haut, hinv⟩, hhol⟩, hbd⟩, (Submodule.mem_iInf _).2 hchar⟩, hcusp⟩

theorem localBorelAvg_eq_self_of_mem_cuspForms {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (m : ℕ) {v : AdelicFn F}
    (hv : v ∈ CuspForms k (K1 (𝔫 * primeIdeal0 𝔭 ^ m))) :
    localBorelAvg 𝔭 m v = v := by
  have := finite_localB1_quot (F := F) 𝔭 m
  let : Fintype (localB1 𝔭 ⧸ localB1Cong 𝔭 m) := Fintype.ofFinite _
  rw [localBorelAvg_apply]
  have hterm : ∀ q : localB1 𝔭 ⧸ localB1Cong 𝔭 m,
      rightTranslate (singlePlaceGL 𝔭 (q.out : localB1 𝔭).1) v = v := fun q ↦ by
    ext z x
    exact mem_invariantSubmodule_iff.mp hv.1.1.1.2 _
      (localB1_le_localK1 (𝔫 * primeIdeal0 𝔭 ^ m) 𝔭 q.out.2) z x
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr
      (Nat.card_pos (α := localB1 𝔭 ⧸ localB1Cong 𝔭 m)).ne'),
    one_smul]

theorem localBorelAvg_rightTranslate_localB1 {𝔭 : HeightOneSpectrum (𝓞 F)}
    {m : ℕ} (hm : 1 ≤ m) {v : AdelicFn F}
    (hfix : ∀ u ∈ localPrincipalCong 𝔭 m, rightTranslate (singlePlaceGL 𝔭 u) v = v)
    (a : (New.LocInt 𝔭)ˣ) (b : New.LocInt 𝔭) :
    localBorelAvg 𝔭 m (rightTranslate (singlePlaceGL 𝔭
      (TauCeti.diagGL ![Units.map (New.LocInt 𝔭).subtype.toMonoidHom a, 1] *
        Matrix.GeneralLinearGroup.upperRightHom (b : New.LocField 𝔭))) v) =
      localBorelAvg 𝔭 m v := by
  let _ := ‹NumberField.IsTotallyReal F›
  let _ := hm
  exact localBorelAvg_rightTranslate_mem_localB1 hfix (diag_mul_upperRight_mem_localB1 𝔭 a b)

theorem localBorelAvg_succ_eq {𝔭 : HeightOneSpectrum (𝓞 F)} (m : ℕ) {v : AdelicFn F}
    (hfix : ∀ u ∈ localPrincipalCong 𝔭 m, rightTranslate (singlePlaceGL 𝔭 u) v = v) :
    localBorelAvg 𝔭 (m + 1) v = localBorelAvg 𝔭 m v := by
  classical
  let _ := ‹NumberField.IsTotallyReal F›
  have := finite_localB1_quot (F := F) 𝔭 (m + 1); have := finite_localB1_quot (F := F) 𝔭 m
  let : Fintype (localB1 𝔭 ⧸ localB1Cong 𝔭 (m + 1)) := Fintype.ofFinite _
  let : Fintype (localB1 𝔭 ⧸ localB1Cong 𝔭 m) := Fintype.ofFinite _
  let π : (localB1 𝔭 ⧸ localB1Cong 𝔭 (m + 1)) → (localB1 𝔭 ⧸ localB1Cong 𝔭 m) :=
    Quotient.map' id fun _ _ hab ↦ by
      rw [QuotientGroup.leftRel_apply] at hab ⊢; exact localB1Cong_antitone 𝔭 (Nat.le_succ m) hab
  have hπ_smul : ∀ (g : localB1 𝔭) (q : localB1 𝔭 ⧸ localB1Cong 𝔭 (m + 1)),
      π (g • q) = g • π q := fun g q ↦ by obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; rfl
  let q1 : localB1 𝔭 ⧸ localB1Cong 𝔭 m := QuotientGroup.mk 1
  let fib (q₀ : localB1 𝔭 ⧸ localB1Cong 𝔭 m) :=
    Finset.univ.filter fun q₁ : localB1 𝔭 ⧸ localB1Cong 𝔭 (m + 1) ↦ π q₁ = q₀
  have hfib_card : ∀ q₀, (fib q₀).card = (fib q1).card := fun q₀ ↦
    Finset.card_bij (fun q₁ _ ↦ q₀.out⁻¹ • q₁)
      (fun q₁ hq₁ ↦ by
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ ⊢
        rw [hπ_smul, hq₁]; conv_lhs => rhs; rw [← QuotientGroup.out_eq' q₀]
        change QuotientGroup.mk (q₀.out⁻¹ * q₀.out) = q1; rw [inv_mul_cancel])
      (fun _ _ _ _ h ↦ (MulAction.toPerm q₀.out⁻¹).injective h)
      (fun q₁ hq₁ ↦ by
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁
        refine ⟨q₀.out • q₁, ?_, inv_smul_smul q₀.out q₁⟩
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, hπ_smul, hq₁]
        change QuotientGroup.mk (q₀.out * 1) = q₀; rw [mul_one, QuotientGroup.out_eq'])
  have hfib_pos : 0 < (fib q1).card :=
    Finset.card_pos.mpr ⟨QuotientGroup.mk 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hcard_mul : Nat.card (localB1 𝔭 ⧸ localB1Cong 𝔭 (m + 1)) =
      Nat.card (localB1 𝔭 ⧸ localB1Cong 𝔭 m) * (fib q1).card := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← Finset.card_univ (α := localB1 𝔭 ⧸ localB1Cong 𝔭 (m + 1)),
      Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := π)
        (fun _ _ ↦ Finset.mem_univ _)]
    simp_rw [show ∀ q₀, (Finset.univ.filter fun q₁ ↦ π q₁ = q₀).card = (fib q1).card from hfib_card]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hfib_val : ∀ q₀ q₁, q₁ ∈ fib q₀ →
      rightTranslate (singlePlaceGL 𝔭 (q₁.out : localB1 𝔭).1) v =
        rightTranslate (singlePlaceGL 𝔭 (q₀.out : localB1 𝔭).1) v := fun q₀ q₁ hq₁ ↦ by
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁
    have hmem : (q₀.out⁻¹ * q₁.out : localB1 𝔭).1 ∈ localPrincipalCong 𝔭 m := by
      change q₀.out⁻¹ * q₁.out ∈ localB1Cong 𝔭 m
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
      change q₀ = π (QuotientGroup.mk (s := localB1Cong 𝔭 (m + 1)) q₁.out)
      rw [QuotientGroup.out_eq', hq₁]
    have heq : (q₁.out : localB1 𝔭).1 = (q₀.out : localB1 𝔭).1 * (q₀.out⁻¹ * q₁.out : localB1 𝔭).1 :=
      congrArg Subtype.val (show q₁.out = q₀.out * (q₀.out⁻¹ * q₁.out) by group)
    rw [heq, map_mul, ← rightTranslate_mul, hfix _ hmem]
  rw [localBorelAvg_apply 𝔭 (m + 1), localBorelAvg_apply 𝔭 m]
  have hsum : (∑ q₁ : localB1 𝔭 ⧸ localB1Cong 𝔭 (m + 1),
      rightTranslate (singlePlaceGL 𝔭 (q₁.out : localB1 𝔭).1) v) =
      ((fib q1).card : ℂ) • ∑ q₀ : localB1 𝔭 ⧸ localB1Cong 𝔭 m,
        rightTranslate (singlePlaceGL 𝔭 (q₀.out : localB1 𝔭).1) v := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := π)
      (fun _ _ ↦ Finset.mem_univ _), Finset.smul_sum]
    refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
    rw [Finset.sum_congr rfl (hfib_val q₀), Finset.sum_const, hfib_card q₀, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hsum, hcard_mul, Nat.cast_mul, mul_inv, smul_smul, mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr hfib_pos.ne'), mul_one]

end Lib.HilbertModularForms
