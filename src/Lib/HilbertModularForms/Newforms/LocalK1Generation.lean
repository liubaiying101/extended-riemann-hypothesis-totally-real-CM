module

public import Lib.HilbertModularForms.Newforms.LocalUnipotentInvariance
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local `K₁(𝔫 / 𝔭)_𝔭` generation and cusp-form level lowering

Establishes elementary `2 × 2` generation of `K₁(𝔫 / 𝔭)` from `K₁(𝔫)` together with local
upper/lower unipotents at `𝔭` (`local_K1_generated_by_unipotents`), and deduces that
`levelLower k 𝔭 f` lands in `CuspForms k (K1 (𝔫 / 𝔭))` whenever `f` is supported on multiples
of `𝔭` (`levelLower_mem_CuspForms_of_isSupportedOnDvd`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private def lowerLeftLoc {R : Type*} [CommRing R] (c : R) : GL (Fin 2) R :=
  ⟨!![1, 0; c, 1], !![1, 0; -c, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private def upperTriLoc {R : Type*} [Field R] (a b : R) (ha : a ≠ 0) : GL (Fin 2) R :=
  ⟨!![a, b; 0, 1], !![a⁻¹, -a⁻¹ * b; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [ha, mul_neg], by ext i j; fin_cases i <;> fin_cases j <;> simp [ha]⟩

omit [NumberField.IsTotallyReal F] in private theorem singlePlaceGL_apply_self (𝔭 : HeightOneSpectrum (𝓞 F)) (M : GL (Fin 2) (New.LocField 𝔭)) (i j : Fin 2) :
    ((singlePlaceGL 𝔭 M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭 = M.1 i j := by
  classical change (if h : 𝔭 = 𝔭 then h ▸ M.1 i j else _) = M.1 i j; simp only [↓reduceDIte]

omit [NumberField.IsTotallyReal F] in private theorem singlePlaceGL_apply_ne (𝔭 : HeightOneSpectrum (𝓞 F)) (M : GL (Fin 2) (New.LocField 𝔭)) (i j : Fin 2)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ≠ 𝔭) :
    ((singlePlaceGL 𝔭 M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v = if i = j then 1 else 0 := by
  classical change (if h : v = 𝔭 then h ▸ M.1 i j else if i = j then 1 else 0) = _; rw [dite_eq_right hv]

omit [NumberField.IsTotallyReal F] in private theorem singlePlaceGL_entry_10_eq (𝔭 : HeightOneSpectrum (𝓞 F)) (M : GL (Fin 2) (New.LocField 𝔭)) :
    ((singlePlaceGL 𝔭 M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 =
      FiniteAdeleRing.single F 𝔭 (M.1 1 0) := by
  apply FiniteAdeleRing.ext F; intro v; by_cases hv : v = 𝔭
  · rw [hv, singlePlaceGL_apply_self, single_apply_self]
  · rw [singlePlaceGL_apply_ne 𝔭 M 1 0 hv, single_apply_of_ne hv]; simp

omit [NumberField.IsTotallyReal F] in private theorem singlePlaceGL_entry_11_sub_eq (𝔭 : HeightOneSpectrum (𝓞 F)) (M : GL (Fin 2) (New.LocField 𝔭)) :
    (((singlePlaceGL 𝔭 M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 - 1) =
      FiniteAdeleRing.single F 𝔭 (M.1 1 1 - 1) := by
  apply FiniteAdeleRing.ext F; intro v; rw [FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply]; by_cases hv : v = 𝔭
  · rw [hv, singlePlaceGL_apply_self, single_apply_self]
  · rw [singlePlaceGL_apply_ne 𝔭 M 1 1 hv, single_apply_of_ne hv]; simp

omit [NumberField.IsTotallyReal F] in private theorem singlePlaceGL_upperRightHom (𝔭 : HeightOneSpectrum (𝓞 F)) (b : New.LocField 𝔭) :
    singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.upperRightHom b) =
      Matrix.GeneralLinearGroup.upperRightHom (FiniteAdeleRing.single F 𝔭 b) := by
  apply Units.ext; apply Matrix.ext; intro i j; apply FiniteAdeleRing.ext F; intro v; by_cases hv : v = 𝔭
  · rw [hv, singlePlaceGL_apply_self]; fin_cases i <;> fin_cases j <;> simp [single_apply_self]
  · rw [singlePlaceGL_apply_ne 𝔭 _ i j hv]; fin_cases i <;> fin_cases j <;> simp [single_apply_of_ne hv]

omit [NumberField.IsTotallyReal F] in private theorem singlePlaceGL_upperRight_mem_K1 (N : (Ideal (𝓞 F))⁰) {𝔭 : HeightOneSpectrum (𝓞 F)} (x : New.LocInt 𝔭) :
    singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.upperRightHom (x : New.LocField 𝔭)) ∈ K1 N := by
  rw [singlePlaceGL_upperRightHom]; exact upperRightHom_mem_level1 (by
    rw [mem_integralAdeles]; intro v; by_cases hv : v = 𝔭
    · rw [hv, single_apply_self]; exact x.2
    · simp [single_apply_of_ne hv, zero_mem]) N.1

omit [NumberField.IsTotallyReal F] in private theorem primeUniformizer_inv_ne (𝔭 : HeightOneSpectrum (𝓞 F)) {v : HeightOneSpectrum (𝓞 F)} (hv : v ≠ 𝔭) :
    ((((primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) = 1 := by
  have h : ((((primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) *
      ((primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
    rw [← FiniteAdeleRing.mul_apply, Units.inv_mul, FiniteAdeleRing.one_apply]
  rwa [primeUniformizer_apply_ne (primeIdeal0 𝔭) 𝔭.isPrime hv, mul_one] at h

omit [NumberField.IsTotallyReal F] in
private theorem loc_det_val_eq_one {𝔭 : HeightOneSpectrum (𝓞 F)} {M : GL (Fin 2) (New.LocField 𝔭)}
    (hInt : ∀ i j, M.1 i j ∈ New.LocInt 𝔭) (hInvInt : ∀ i j, M⁻¹.1 i j ∈ New.LocInt 𝔭) :
    Valued.v (M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0) = 1 := by
  have hle : Valued.v (M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0) ≤ 1 := (Valuation.map_sub _ _ _).trans
    (max_le (by rw [map_mul]; exact mul_le_one' (hInt 0 0) (hInt 1 1)) (by rw [map_mul]; exact mul_le_one' (hInt 0 1) (hInt 1 0)))
  have hinv_le : Valued.v (M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0)⁻¹ ≤ 1 := by
    rw [show (M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0)⁻¹ = (Matrix.GeneralLinearGroup.det M⁻¹ : New.LocField 𝔭) by
      rw [map_inv, Units.val_inv_eq_inv_val, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two],
      Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    exact (Valuation.map_sub _ _ _).trans (max_le
      (by rw [map_mul]; exact mul_le_one' (hInvInt 0 0) (hInvInt 1 1)) (by rw [map_mul]; exact mul_le_one' (hInvInt 0 1) (hInvInt 1 0)))
  have hne : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 ≠ 0 := by
    have h := M.det.ne_zero; rwa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at h
  exact le_antisymm hle ((show (1 : WithZero (Multiplicative ℤ)) = Valued.v (M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0) *
    Valued.v (M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0)⁻¹ by rw [← map_mul, mul_inv_cancel₀ hne, map_one]) ▸
    mul_le_of_le_one_right zero_le hinv_le)

omit [NumberField.IsTotallyReal F] in
private theorem mem_completedIdeal_of_mem_idealDiv {𝔫 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hdiv : 𝔭.asIdeal ∣ 𝔫.1) {x : integralAdeles (𝓞 F) F}
    (hx : x ∈ completedIdeal F (idealDiv 𝔫 (primeIdeal0 𝔭)).1) {y : integralAdeles (𝓞 F) F}
    (hy_p : (y : 𝔸ᶠ[𝓞 F, F]) 𝔭 = 0) (hy_ne : ∀ v, v ≠ 𝔭 → (y : 𝔸ᶠ[𝓞 F, F]) v = (x : 𝔸ᶠ[𝓞 F, F]) v) :
    y ∈ completedIdeal F 𝔫.1 := by
  let 𝔪 := idealDiv 𝔫 (primeIdeal0 𝔭)
  have h𝔫0 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have h𝔪0 : 𝔪.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫0]; obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔪)
  let ϖ := primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime
  have htw_id : toFractionalIdeal (t * ϖ) = FractionalIdeal.mk0 F 𝔫 := by
    rw [map_mul, ht, toFractionalIdeal_primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime, ← map_mul]
    exact congrArg (FractionalIdeal.mk0 F) (by rw [mul_comm]; exact (idealDiv_spec (𝔪 := 𝔫) (𝔮 := primeIdeal0 𝔭) hdiv).symm)
  rw [mem_finiteAdelicIdeal_iff (t * ϖ) htw_id, mem_integralAdeles]
  have hx' := (mem_finiteAdelicIdeal_iff t ht).mp (coe_mem_finiteAdelicIdeal_of_mem_completedIdeal h𝔪0 hx)
  intro v; rw [HeightOneSpectrum.mem_adicCompletionIntegers, FiniteAdeleRing.mul_apply]; by_cases hv : v = 𝔭
  · rw [hv, hy_p, mul_zero, map_zero]; exact zero_le
  · rw [show ((((t * ϖ)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) = ((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v by
      rw [mul_inv_rev, Units.val_mul, FiniteAdeleRing.mul_apply, primeUniformizer_inv_ne 𝔭 hv, one_mul], hy_ne v hv, ← FiniteAdeleRing.mul_apply]
    exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp (mem_integralAdeles.mp hx' v)

omit [NumberField.IsTotallyReal F] in
private theorem singlePlaceGL_mem_K1_of_loc {N : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    {M : GL (Fin 2) (New.LocField 𝔭)} (hM : ∀ i j, M.1 i j ∈ New.LocInt 𝔭) (hMinv : ∀ i j, M⁻¹.1 i j ∈ New.LocInt 𝔭)
    (h10 : FiniteAdeleRing.single F 𝔭 (M.1 1 0) ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F N))
    (h11 : FiniteAdeleRing.single F 𝔭 (M.1 1 1 - 1) ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F N)) :
    singlePlaceGL 𝔭 M ∈ K1 N := by
  have hN0 : N.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero N.2
  rw [K1, mem_level1_iff]; refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, ?_, ?_⟩
  · rw [mem_integralAdeles]; intro v; by_cases hv : v = 𝔭
    · rw [hv, singlePlaceGL_apply_self]; exact hM i j
    · rw [singlePlaceGL_apply_ne 𝔭 M i j hv]; split_ifs <;> simp [one_mem, zero_mem]
  · rw [mem_integralAdeles]; intro v; rw [← map_inv (singlePlaceGL 𝔭) M]; by_cases hv : v = 𝔭
    · rw [hv, singlePlaceGL_apply_self]; exact hMinv i j
    · rw [singlePlaceGL_apply_ne 𝔭 M⁻¹ i j hv]; split_ifs <;> simp [one_mem, zero_mem]
  · rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hN0]
    exact (congrArg (· ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F N)) (by simpa using singlePlaceGL_entry_10_eq 𝔭 M)).mpr h10
  · rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hN0]
    exact (congrArg (· ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F N)) (by simpa using singlePlaceGL_entry_11_sub_eq 𝔭 M)).mpr h11

omit [NumberField.IsTotallyReal F] in
private theorem singlePlaceGL_lowerLeft_mem_K1 {N : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    {y : New.LocField 𝔭} (hy : y ∈ New.LocInt 𝔭)
    (hy_fa : FiniteAdeleRing.single F 𝔭 y ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F N)) :
    singlePlaceGL 𝔭 (lowerLeftLoc y) ∈ K1 N := by
  refine singlePlaceGL_mem_K1_of_loc ?_ ?_ hy_fa (by change FiniteAdeleRing.single F 𝔭 ((1 : New.LocField 𝔭) - 1) ∈ _; simp)
  · intro i j; fin_cases i <;> fin_cases j <;> simp [lowerLeftLoc, one_mem, zero_mem, hy]
  · intro i j; have hinv : (lowerLeftLoc y)⁻¹.1 = !![1, 0; -y, 1] := rfl
    rw [hinv]; fin_cases i <;> fin_cases j <;> simp [one_mem, zero_mem, neg_mem hy]

private lemma gl2_factor_of_d_ne_zero {K : Type*} [Field K] (M : GL (Fin 2) K)
    (hd : M.1 1 1 ≠ 0) (ha'd : (M.1 0 0 - M.1 0 1 * (M.1 1 1)⁻¹ * M.1 1 0) * M.1 1 1 ≠ 0) :
    M = upperTriLoc ((M.1 0 0 - M.1 0 1 * (M.1 1 1)⁻¹ * M.1 1 0) * M.1 1 1) ((M.1 1 1)⁻¹ * (M.1 0 1 - (M.1 0 0 - M.1 0 1 * (M.1 1 1)⁻¹ * M.1 1 0) * M.1 1 1)) ha'd *
      lowerLeftLoc (M.1 1 1 - 1) * Matrix.GeneralLinearGroup.upperRightHom 1 * lowerLeftLoc (-(M.1 1 1)⁻¹ * (M.1 1 1 - 1)) * lowerLeftLoc ((M.1 1 1)⁻¹ * M.1 1 0) := by
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [upperTriLoc, lowerLeftLoc, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [hd]; ring

private lemma upperRightHom_neg_eq_inv {R : Type*} [CommRing R] (x : R) : (Matrix.GeneralLinearGroup.upperRightHom x)⁻¹ = Matrix.GeneralLinearGroup.upperRightHom (-x) :=
  inv_eq_of_mul_eq_one_right (Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp)

/-- Local `GL₂(Ô_𝔭)` generation: for any `r ≥ 1`, `K₁(𝔭^{r-1})_𝔭` is generated by `U⁺(Ô_𝔭)`,
`U⁻(𝔭^{r-1} Ô_𝔭)`, and `T_r = {diag(a, d) : a ∈ Ô_𝔭ˣ, d - 1 ∈ 𝔭^r Ô_𝔭}`. -/
theorem local_K1_generated_by_unipotents (𝔭 : HeightOneSpectrum (𝓞 F)) {𝔫 : (Ideal (𝓞 F))⁰}
    (hdiv : 𝔭.asIdeal ∣ 𝔫.1) (H : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (hK1 : K1 𝔫 ≤ H)
    (hUplus : ∀ a : New.LocInt 𝔭, singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.upperRightHom (a : New.LocField 𝔭)) ∈ H)
    (hUminus : ∀ c : New.LocField 𝔭,
      (singlePlaceGL 𝔭 ⟨!![1, 0; c, 1], !![1, 0; -c, 1],
          by ext i j; fin_cases i <;> fin_cases j <;> simp,
          by ext i j; fin_cases i <;> fin_cases j <;> simp⟩) ∈ K1 (idealDiv 𝔫 (primeIdeal0 𝔭)) →
      singlePlaceGL 𝔭 ⟨!![1, 0; c, 1], !![1, 0; -c, 1],
          by ext i j; fin_cases i <;> fin_cases j <;> simp,
          by ext i j; fin_cases i <;> fin_cases j <;> simp⟩ ∈ H) :
    K1 (idealDiv 𝔫 (primeIdeal0 𝔭)) ≤ H := by
  intro g hg; have _ := ‹NumberField.IsTotallyReal F›; let 𝔪 := idealDiv 𝔫 (primeIdeal0 𝔭)
  have h𝔪0 : 𝔪.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
  let φ := (proj F 𝔭).toRingHom; let g_loc := Matrix.GeneralLinearGroup.map φ g
  let g' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := g * (singlePlaceGL 𝔭 g_loc)⁻¹
  have hmul_p : ∀ i j, (g.1 * g⁻¹.1) i j 𝔭 = if i = j then 1 else 0 := fun i j ↦ by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply]; by_cases hij : i = j <;> simp [hij]
  have hg'_p : ∀ i j, (g'.1 i j) 𝔭 = if i = j then 1 else 0 := fun i j ↦ by
    have h1 : ∀ k, ((singlePlaceGL 𝔭 g_loc)⁻¹.1 k j) 𝔭 = (g⁻¹.1 k j) 𝔭 := fun k ↦ by
      rw [← map_inv (singlePlaceGL 𝔭), singlePlaceGL_apply_self]; dsimp [g_loc]
      rw [← MonoidHom.map_inv (Matrix.GeneralLinearGroup.map φ) g]; simp only [Matrix.GeneralLinearGroup.map_apply]; exact proj_apply 𝔭 _
    change (g.1 * (singlePlaceGL 𝔭 g_loc)⁻¹.1) i j 𝔭 = _; simp only [Matrix.mul_apply, Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, h1]
    simpa [Matrix.mul_apply, Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply] using hmul_p i j
  have hg'inv_p : ∀ i j, (g'⁻¹.1 i j) 𝔭 = if i = j then 1 else 0 := fun i j ↦ by
    have h1 : ∀ k, ((singlePlaceGL 𝔭 g_loc).1 i k) 𝔭 = (g.1 i k) 𝔭 := fun k ↦ by rw [singlePlaceGL_apply_self]; dsimp [g_loc]; simp only [Matrix.GeneralLinearGroup.map_apply]; exact proj_apply 𝔭 _
    rw [show g'⁻¹ = singlePlaceGL 𝔭 g_loc * g⁻¹ by dsimp [g']; group]; change ((singlePlaceGL 𝔭 g_loc).1 * g⁻¹.1) i j 𝔭 = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, h1]
    simpa [Matrix.mul_apply, Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply] using hmul_p i j
  have hg'_ne : ∀ v, v ≠ 𝔭 → ∀ i j, (g'.1 i j) v = (g.1 i j) v := fun v hv i j ↦ by
    have h1 : ∀ k, ((singlePlaceGL 𝔭 g_loc)⁻¹.1 k j) v = if k = j then 1 else 0 := fun k ↦ by rw [← map_inv (singlePlaceGL 𝔭), singlePlaceGL_apply_ne 𝔭 _ k j hv]
    change (g.1 * (singlePlaceGL 𝔭 g_loc)⁻¹.1) i j v = _; rw [Matrix.mul_apply, Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply, h1 0, h1 1]; fin_cases j <;> simp
  have hg'inv_ne : ∀ v, v ≠ 𝔭 → ∀ i j, (g'⁻¹.1 i j) v = (g⁻¹.1 i j) v := fun v hv i j ↦ by
    have h1 : ∀ k, ((singlePlaceGL 𝔭 g_loc).1 i k) v = if i = k then 1 else 0 := fun k ↦ by rw [singlePlaceGL_apply_ne 𝔭 _ i k hv]
    rw [show g'⁻¹ = singlePlaceGL 𝔭 g_loc * g⁻¹ by dsimp [g']; group]; change ((singlePlaceGL 𝔭 g_loc).1 * g⁻¹.1) i j v = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply, h1 0, h1 1]; fin_cases i <;> simp
  have hg'_K1n : g' ∈ K1 𝔫 := by
    obtain ⟨hg_int, hg_inv_int, hg10, hg11⟩ := (mem_level1_iff (N := 𝔪.1)).mp hg; rw [K1, mem_level1_iff]; refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, ?_, ?_⟩
    · rw [mem_integralAdeles]; intro v; by_cases hv : v = 𝔭
      · rw [hv, hg'_p]; split_ifs <;> simp [one_mem, zero_mem]
      · rw [hg'_ne v hv]; exact mem_integralAdeles.mp (hg_int i j) v
    · rw [mem_integralAdeles]; intro v; by_cases hv : v = 𝔭
      · rw [hv, hg'inv_p]; split_ifs <;> simp [one_mem, zero_mem]
      · rw [hg'inv_ne v hv]; exact mem_integralAdeles.mp (hg_inv_int i j) v
    · exact mem_completedIdeal_of_mem_idealDiv hdiv hg10 (by simpa using hg'_p 1 0) fun v hv ↦ hg'_ne v hv 1 0
    · exact mem_completedIdeal_of_mem_idealDiv hdiv hg11 (by rw [Subalgebra.coe_sub, Subalgebra.coe_one, FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply, hg'_p 1 1]; simp) fun v hv ↦ by simp [hg'_ne v hv 1 1]
  have hg_loc_K1m : singlePlaceGL 𝔭 g_loc ∈ K1 𝔪 := by
    rw [show singlePlaceGL 𝔭 g_loc = g'⁻¹ * g by simp [g']]
    exact (K1 𝔪).mul_mem ((K1 𝔪).inv_mem (level1_mono F (Ideal.le_of_dvd (idealDiv_dvd_self (𝔫 := 𝔫) (𝔮 := primeIdeal0 𝔭) hdiv)) hg'_K1n)) hg
  suffices hloc_mem : ∀ M : GL (Fin 2) (New.LocField 𝔭), singlePlaceGL 𝔭 M ∈ K1 𝔪 → singlePlaceGL 𝔭 M ∈ H by
    rw [show g = g' * singlePlaceGL 𝔭 g_loc by simp [g']]; exact H.mul_mem (hK1 hg'_K1n) (hloc_mem g_loc hg_loc_K1m)
  clear g hg g_loc g' hmul_p hg'_p hg'inv_p hg'_ne hg'inv_ne hg'_K1n hg_loc_K1m
  have hM_int_of : ∀ {M : GL (Fin 2) (New.LocField 𝔭)}, singlePlaceGL 𝔭 M ∈ K1 𝔪 →
      (∀ i j, M.1 i j ∈ New.LocInt 𝔭) ∧ (∀ i j, M⁻¹.1 i j ∈ New.LocInt 𝔭) := fun {M} hM ↦ by
    obtain ⟨h1, h2, _, _⟩ := (mem_level1_iff (N := 𝔪.1)).mp hM
    refine ⟨fun i j ↦ by simpa [singlePlaceGL_apply_self] using mem_integralAdeles.mp (h1 i j) 𝔭, fun i j ↦ ?_⟩
    have h := mem_integralAdeles.mp (h2 i j) 𝔭; rwa [← map_inv (singlePlaceGL 𝔭), singlePlaceGL_apply_self] at h
  have hred : ∀ M : GL (Fin 2) (New.LocField 𝔭), singlePlaceGL 𝔭 M ∈ K1 𝔪 → Valued.v (M.1 1 1) = 1 → singlePlaceGL 𝔭 M ∈ H := by
    intro M hM hv_d; obtain ⟨hInt, hInvInt⟩ := hM_int_of hM; obtain ⟨_, _, hM10, hM11⟩ := (mem_level1_iff (N := 𝔪.1)).mp hM
    have hc_fa : FiniteAdeleRing.single F 𝔭 (M.1 1 0) ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F 𝔪) := by
      rw [← singlePlaceGL_entry_10_eq]; exact coe_mem_finiteAdelicIdeal_of_mem_completedIdeal h𝔪0 hM10
    have hd_fa : FiniteAdeleRing.single F 𝔭 (M.1 1 1 - 1) ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F 𝔪) := by
      rw [← singlePlaceGL_entry_11_sub_eq]; exact coe_mem_finiteAdelicIdeal_of_mem_completedIdeal h𝔪0 hM11
    let a := M.1 0 0; let b := M.1 0 1; let c := M.1 1 0; let d := M.1 1 1
    have hd_ne : M.1 1 1 ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hv_d; exact zero_ne_one hv_d
    have hd_inv_int : d⁻¹ ∈ New.LocInt 𝔭 := by rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hv_d, inv_one]
    have hdet_val : Valued.v (a * d - b * c) = 1 := loc_det_val_eq_one hInt hInvInt
    let a' : New.LocField 𝔭 := a - b * d⁻¹ * c
    have ha'd : a' * d = a * d - b * c := by
      calc (a - b * d⁻¹ * c) * d = a * d - b * (d⁻¹ * d) * c := by ring
        _ = a * d - b * c := by rw [inv_mul_cancel₀ hd_ne, mul_one]
    have ha'd_ne : a' * d ≠ 0 := fun h0 ↦ by rw [← ha'd, h0, map_zero] at hdet_val; exact zero_ne_one hdet_val
    have ha'd_inv_int : (a' * d)⁻¹ ∈ New.LocInt 𝔭 := by rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, ha'd, hdet_val, inv_one]
    let u01 : New.LocField 𝔭 := d⁻¹ * (b - a' * d)
    have ha'_int : a' ∈ New.LocInt 𝔭 := sub_mem (hInt 0 0) (mul_mem (mul_mem (hInt 0 1) hd_inv_int) (hInt 1 0))
    have hu01_int : u01 ∈ New.LocInt 𝔭 := mul_mem hd_inv_int (sub_mem (hInt 0 1) (mul_mem ha'_int (hInt 1 1)))
    have hU_K1n : singlePlaceGL 𝔭 (upperTriLoc (a' * d) u01 ha'd_ne) ∈ K1 𝔫 := by
      refine singlePlaceGL_mem_K1_of_loc ?_ ?_ (by change FiniteAdeleRing.single F 𝔭 (0 : New.LocField 𝔭) ∈ _; simp)
        (by change FiniteAdeleRing.single F 𝔭 ((1 : New.LocField 𝔭) - 1) ∈ _; simp)
      · intro i j; change !![a' * d, u01; 0, 1] i j ∈ New.LocInt 𝔭; fin_cases i <;> fin_cases j <;> simp [hu01_int, zero_mem, one_mem]; exact mul_mem ha'_int (hInt 1 1)
      · intro i j; change !![(a' * d)⁻¹, -(a' * d)⁻¹ * u01; 0, 1] i j ∈ New.LocInt 𝔭; fin_cases i <;> fin_cases j <;> dsimp [Matrix.of_apply]
        exacts [ha'd_inv_int, mul_mem (neg_mem ha'd_inv_int) hu01_int, zero_mem _, one_mem _]
    have hM_fac : M = upperTriLoc (a' * d) u01 ha'd_ne * lowerLeftLoc (d - 1) * Matrix.GeneralLinearGroup.upperRightHom 1 * lowerLeftLoc (-d⁻¹ * (d - 1)) * lowerLeftLoc (d⁻¹ * c) := gl2_factor_of_d_ne_zero M hd_ne ha'd_ne
    have hL : ∀ {y x : New.LocField 𝔭}, FiniteAdeleRing.single F 𝔭 x ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F 𝔪) →
        Valued.v y ≤ Valued.v x → y ∈ New.LocInt 𝔭 → singlePlaceGL 𝔭 (lowerLeftLoc y) ∈ H := fun hx hyx hy1 ↦
      hUminus _ (singlePlaceGL_lowerLeft_mem_K1 hy1 ((single_mem_finiteAdelicIdeal_iff _ _ _).mpr (hyx.trans ((single_mem_finiteAdelicIdeal_iff _ _ _).mp hx))))
    rw [hM_fac, map_mul, map_mul, map_mul, map_mul]
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (hK1 hU_K1n) (hL hd_fa le_rfl (sub_mem (hInt 1 1) (one_mem _))))
      (hUplus 1)) (hL hd_fa (by rw [map_mul, Valuation.map_neg, map_inv₀, hv_d, inv_one, one_mul])
        (mul_mem (neg_mem hd_inv_int) (sub_mem (hInt 1 1) (one_mem _)))))
      (hL hc_fa (by rw [map_mul, map_inv₀, hv_d, inv_one, one_mul]) (mul_mem hd_inv_int (hInt 1 0)))
  intro M hM; obtain ⟨hM_int, hMinv_int⟩ := hM_int_of hM
  rcases eq_or_lt_of_le (show Valued.v (M.1 1 1) ≤ 1 from hM_int 1 1) with hv_d | hv_d_lt
  · exact hred M hM hv_d
  · let M' := M * Matrix.GeneralLinearGroup.upperRightHom (1 : New.LocField 𝔭)
    have hM'_d_val : Valued.v (M'.1 1 1) = 1 := by
      have had_lt : Valued.v (M.1 0 0 * M.1 1 1) < 1 := by rw [map_mul]; exact (mul_le_of_le_one_left zero_le (hM_int 0 0)).trans_lt hv_d_lt
      have hbc_ge : 1 ≤ Valued.v (M.1 0 1 * M.1 1 0) := by
        have hm := (Valued.v).map_sub (M.1 0 0 * M.1 1 1) (M.1 0 1 * M.1 1 0)
        rw [loc_det_val_eq_one hM_int hMinv_int] at hm; exact (le_max_iff.mp hm).resolve_left had_lt.not_ge
      have hc_val : Valued.v (M.1 1 0) = 1 := le_antisymm (hM_int 1 0) (by rw [map_mul] at hbc_ge; exact hbc_ge.trans (mul_le_of_le_one_left zero_le (hM_int 0 1)))
      rw [show M'.1 1 1 = M.1 1 0 + M.1 1 1 by simp [M', Matrix.mul_apply, Fin.sum_univ_two],
        (Valued.v).map_add_of_distinct_val (by rw [hc_val]; exact hv_d_lt.ne')]
      exact (max_eq_left (hv_d_lt.le.trans_eq hc_val.symm)).trans hc_val
    have hU1_inv : (Matrix.GeneralLinearGroup.upperRightHom (1 : New.LocField 𝔭))⁻¹ = Matrix.GeneralLinearGroup.upperRightHom ((-1 : New.LocInt 𝔭) : New.LocField 𝔭) := upperRightHom_neg_eq_inv 1
    rw [show M = M' * (Matrix.GeneralLinearGroup.upperRightHom (1 : New.LocField 𝔭))⁻¹ from (mul_inv_cancel_right M _).symm, hU1_inv, map_mul]
    exact H.mul_mem (hred M' (by rw [map_mul]; exact (K1 𝔪).mul_mem hM (singlePlaceGL_upperRight_mem_K1 𝔪 1)) hM'_d_val) (hUplus (-1))

omit [NumberField.IsTotallyReal F] in
private theorem diagGL_one_inv_eq (x : 𝔸ᶠ[𝓞 F, F]ˣ) : (diagGL x 1)⁻¹ = TauCeti.diagGL ![x⁻¹, (1 : 𝔸ᶠ[𝓞 F, F]ˣ)] :=
  inv_eq_of_mul_eq_one_right <| by ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two]

omit [NumberField.IsTotallyReal F] in
private theorem conj_diagGL_inv_singlePlaceGL (𝔭 : HeightOneSpectrum (𝓞 F))
    (ϖ : 𝔸ᶠ[𝓞 F, F]ˣ) (hϖ_ne : ∀ v, v ≠ 𝔭 → (ϖ : 𝔸ᶠ[𝓞 F, F]) v = 1)
    (d : (New.LocField 𝔭)ˣ) (hd : (d : New.LocField 𝔭) = (ϖ : 𝔸ᶠ[𝓞 F, F]) 𝔭) (M : GL (Fin 2) (New.LocField 𝔭)) :
    (diagGL ϖ 1)⁻¹ * singlePlaceGL 𝔭 M * diagGL ϖ 1 =
      singlePlaceGL 𝔭 (TauCeti.diagGL ![d⁻¹, 1] * M * (TauCeti.diagGL ![d⁻¹, 1])⁻¹) := by
  have hdiag' : diagGL ϖ 1 = (TauCeti.diagGL ![ϖ⁻¹, (1 : 𝔸ᶠ[𝓞 F, F]ˣ)])⁻¹ := by rw [← diagGL_one_inv_eq, inv_inv]
  apply Units.ext; apply Matrix.ext; intro i j; rw [diagGL_one_inv_eq, hdiag', TauCeti.diagGL_mul_mul_inv_apply]
  apply FiniteAdeleRing.ext F; intro v; by_cases hv : v = 𝔭
  · have hϖinv : (((ϖ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) 𝔭) = (d⁻¹ : (New.LocField 𝔭)ˣ) := by
      rw [Units.val_inv_eq_inv_val, hd]; exact eq_inv_of_mul_eq_one_left (by rw [← FiniteAdeleRing.mul_apply, Units.inv_mul, FiniteAdeleRing.one_apply])
    rw [hv, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply, singlePlaceGL_apply_self, singlePlaceGL_apply_self, TauCeti.diagGL_mul_mul_inv_apply]; fin_cases i <;> fin_cases j <;> simp [hϖinv, hd]
  · have hϖinv : (((ϖ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) = 1 := by
      have h : (((ϖ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) * ((ϖ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = 1 := by rw [← FiniteAdeleRing.mul_apply, Units.inv_mul, FiniteAdeleRing.one_apply]
      rwa [hϖ_ne v hv, mul_one] at h
    rw [FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply, singlePlaceGL_apply_ne 𝔭 _ i j hv, singlePlaceGL_apply_ne 𝔭 _ i j hv]; fin_cases i <;> fin_cases j <;> simp [hϖinv, hϖ_ne v hv]

omit [NumberField.IsTotallyReal F] in
private theorem conj_diagGL_inv_mem_K1 {𝔫 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫) (hu01 : (u.1 0 1) 𝔭 = 0) :
    let ϖ := primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime; (diagGL ϖ 1)⁻¹ * u * diagGL ϖ 1 ∈ K1 𝔫 := by
  intro ϖ
  have hϖ_int : (ϖ : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := (toFractionalIdeal_le_one_iff ϖ).mp (by
    rw [show toFractionalIdeal ϖ = FractionalIdeal.mk0 F (primeIdeal0 𝔭) from
      toFractionalIdeal_primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime, FractionalIdeal.coe_mk0]; exact FractionalIdeal.coeIdeal_le_one)
  have hdiag' : diagGL ϖ 1 = (TauCeti.diagGL ![ϖ⁻¹, (1 : 𝔸ᶠ[𝓞 F, F]ˣ)])⁻¹ := by rw [← diagGL_one_inv_eq, inv_inv]
  have hconj_int : ∀ {w : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}, w ∈ K1 𝔫 → (w.1 0 1) 𝔭 = 0 →
      ∀ i j, (((diagGL ϖ 1)⁻¹ * w * diagGL ϖ 1 : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := fun {w} hw hw01 i j ↦ by
    obtain ⟨hw_int, _, _, _⟩ := (mem_level1_iff (N := 𝔫.1)).mp hw; rw [diagGL_one_inv_eq, hdiag', TauCeti.diagGL_mul_mul_inv_apply]; fin_cases i <;> fin_cases j <;> dsimp
    · rw [inv_inv, mem_integralAdeles]; intro v; rw [FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply, mul_right_comm, ← FiniteAdeleRing.mul_apply, Units.inv_mul, FiniteAdeleRing.one_apply, one_mul]; exact mem_integralAdeles.mp (hw_int 0 0) v
    · rw [inv_one, Units.val_one, mul_one, mem_integralAdeles]; intro v; rw [FiniteAdeleRing.mul_apply]; by_cases hv : v = 𝔭
      · rw [hv, hw01, mul_zero]; exact zero_mem _
      · rw [primeUniformizer_inv_ne 𝔭 hv, one_mul]; exact mem_integralAdeles.mp (hw_int 0 1) v
    · rw [one_mul, inv_inv]; exact mul_mem (hw_int 1 0) hϖ_int
    · simpa using hw_int 1 1
  have huinv01 : (u⁻¹.1 0 1) 𝔭 = 0 := by
    have hmul1 : u.1 * u⁻¹.1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hmul01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ (M 0 1) 𝔭) hmul1
    rw [Matrix.mul_apply, Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply, Matrix.one_apply_ne (by decide), FiniteAdeleRing.zero_apply, hu01, zero_mul, add_zero] at hmul01
    have hdet0 : (u.1 0 0) 𝔭 ≠ 0 := by
      have hdet_mul := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ (M 0 0) 𝔭) hmul1
      rw [Matrix.mul_apply, Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply, Matrix.one_apply_eq 0, FiniteAdeleRing.one_apply, hu01, zero_mul, add_zero] at hdet_mul
      exact left_ne_zero_of_mul_eq_one hdet_mul
    exact (mul_eq_zero.mp hmul01).resolve_left hdet0
  obtain ⟨hu_int, _, hu10, hu11⟩ := (mem_level1_iff (N := 𝔫.1)).mp hu; rw [K1, mem_level1_iff]; refine ⟨hconj_int hu hu01, fun i j ↦ ?_, ?_, ?_⟩
  · rw [show ((diagGL ϖ 1)⁻¹ * u * diagGL ϖ 1)⁻¹ = (diagGL ϖ 1)⁻¹ * u⁻¹ * diagGL ϖ 1 by group]; exact hconj_int ((K1 𝔫).inv_mem hu) huinv01 i j
  · exact (Subtype.ext (by rw [diagGL_one_inv_eq, hdiag', TauCeti.diagGL_mul_mul_inv_apply]; simp :
      (((diagGL ϖ 1)⁻¹ * u * diagGL ϖ 1 : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 = u.1 1 0 * ϖ) :
      (⟨_, hconj_int hu hu01 1 0⟩ : integralAdeles (𝓞 F) F) = ⟨_, hu_int 1 0⟩ * ⟨(ϖ : 𝔸ᶠ[𝓞 F, F]), hϖ_int⟩) ▸ Ideal.mul_mem_right _ _ hu10
  · exact (Subtype.ext (by rw [diagGL_one_inv_eq, hdiag', TauCeti.diagGL_mul_mul_inv_apply]; simp :
      (((diagGL ϖ 1)⁻¹ * u * diagGL ϖ 1 : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 - 1 = u.1 1 1 - 1) :
      (⟨_, hconj_int hu hu01 1 1⟩ - 1 : integralAdeles (𝓞 F) F) = ⟨_, hu_int 1 1⟩ - 1) ▸ hu11

/-- Level lowering preserves `CuspForms` and drops the level from `𝔫` to `𝔫 / 𝔭` whenever `f` is
supported on multiples of `𝔭`. -/
theorem levelLower_mem_CuspForms_of_isSupportedOnDvd (P : PolarizationData F) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)} (hdiv : 𝔭.asIdeal ∣ 𝔫.1)
    {f : AdelicFn F} (hf : f ∈ CuspForms k (K1 𝔫)) (hsupp : IsSupportedOnDvd P k (primeIdeal0 𝔭) f) :
    levelLower k 𝔭 f ∈ CuspForms k (K1 (idealDiv 𝔫 (primeIdeal0 𝔭))) := by
  let ϖ := primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime; let h₀ := diagGL ϖ 1; let F₀ := rightTranslate h₀ f
  let 𝔪 := idealDiv 𝔫 (primeIdeal0 𝔭); let d := Units.mk0 (((ϖ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) 𝔭) (coe_units_apply_ne_zero ϖ 𝔭)
  have hϖ_id : toFractionalIdeal ϖ = FractionalIdeal.mk0 F (primeIdeal0 𝔭) := toFractionalIdeal_primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime
  refine Submodule.smul_mem _ _ (⟨⟨⟨⟨mem_automorphicSubmodule_iff.mpr fun γ hγ g ↦
    by simpa [F₀, rightTranslate, mul_assoc] using mem_automorphicSubmodule_iff.mp hf.1.1.1.1 γ hγ (g * h₀),
    mem_invariantSubmodule_iff.mpr ?_⟩, fun g ↦ hf.1.1.2 (g * h₀)⟩, fun g ↦ hf.1.2 (g * h₀)⟩, fun g ↦ hf.2 (g * h₀)⟩ : F₀ ∈ CuspForms k (K1 𝔪))
  let H : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :=
    { carrier := { u | rightTranslate u F₀ = F₀ }, one_mem' := by ext z g; simp [rightTranslate]
      mul_mem' := fun {u v} hu hv ↦ by ext z g; change F₀ z (g * (u * v)) = F₀ z g; rw [← mul_assoc]; exact (congr_fun (congr_fun hv z) _).trans (congr_fun (congr_fun hu z) g)
      inv_mem' := fun {u} hu ↦ by ext z g; change F₀ z (g * u⁻¹) = F₀ z g; exact (congr_fun (congr_fun hu.symm z) (g * u⁻¹)).trans (by simp [rightTranslate]) }
  have hH_conj : ∀ {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}, rightTranslate (h₀⁻¹ * u * h₀) f = f → u ∈ H := fun {u} hu ↦ by
    ext z g; change f z (g * u * h₀) = f z (g * h₀); rw [show g * u * h₀ = (g * h₀) * (h₀⁻¹ * u * h₀) by group]; exact congr_fun (congr_fun hu z) (g * h₀)
  have hϖ_ne : ∀ v, v ≠ 𝔭 → (ϖ : 𝔸ᶠ[𝓞 F, F]) v = 1 := fun _ hv ↦ primeUniformizer_apply_ne (primeIdeal0 𝔭) 𝔭.isPrime hv
  have hUplus : ∀ a : New.LocInt 𝔭, singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.upperRightHom (a : New.LocField 𝔭)) ∈ H := fun a ↦ hH_conj <| by
    have heq : TauCeti.diagGL ![d⁻¹, 1] * Matrix.GeneralLinearGroup.upperRightHom (a : New.LocField 𝔭) * (TauCeti.diagGL ![d⁻¹, 1])⁻¹ = Matrix.GeneralLinearGroup.upperRightHom ((d : New.LocField 𝔭)⁻¹ * (a : New.LocField 𝔭)) := by
      apply Units.ext; apply Matrix.ext; intro i j; rw [TauCeti.diagGL_mul_mul_inv_apply]; fin_cases i <;> fin_cases j <;> simp
    rw [conj_diagGL_inv_singlePlaceGL 𝔭 ϖ hϖ_ne d rfl, heq]; exact rightTranslate_upperRight_inv_of_isSupportedOnDvd P hf hsupp a
  have hUminus : ∀ c : New.LocField 𝔭, singlePlaceGL 𝔭 (lowerLeftLoc c) ∈ K1 𝔪 → singlePlaceGL 𝔭 (lowerLeftLoc c) ∈ H := fun c hc ↦ hH_conj <| by
    have heq : TauCeti.diagGL ![d⁻¹, 1] * lowerLeftLoc c * (TauCeti.diagGL ![d⁻¹, 1])⁻¹ = lowerLeftLoc ((d : New.LocField 𝔭) * c) := by
      apply Units.ext; apply Matrix.ext; intro i j; rw [TauCeti.diagGL_mul_mul_inv_apply]; fin_cases i <;> fin_cases j <;> simp [lowerLeftLoc, mul_comm]
    rw [conj_diagGL_inv_singlePlaceGL 𝔭 ϖ hϖ_ne d rfl, heq]
    have hw_K1n : singlePlaceGL 𝔭 (lowerLeftLoc ((d : New.LocField 𝔭) * c)) ∈ K1 𝔫 := by
      have hc_int : c ∈ New.LocInt 𝔭 := by simpa [singlePlaceGL_apply_self, lowerLeftLoc] using mem_integralAdeles.mp (((mem_level1_iff (N := 𝔪.1)).mp hc).1 1 0) 𝔭
      have hϖp_int : (d : New.LocField 𝔭) ∈ New.LocInt 𝔭 := mem_integralAdeles.mp ((toFractionalIdeal_le_one_iff ϖ).mp (by rw [hϖ_id, FractionalIdeal.coe_mk0]; exact FractionalIdeal.coeIdeal_le_one)) 𝔭
      have h𝔪0 : 𝔪.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
      have hc_fa : FiniteAdeleRing.single F 𝔭 c ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F 𝔪) := by
        rw [← show (lowerLeftLoc c).1 1 0 = c from rfl, ← singlePlaceGL_entry_10_eq]; exact coe_mem_finiteAdelicIdeal_of_mem_completedIdeal h𝔪0 ((mem_level1_iff (N := 𝔪.1)).mp hc).2.2.1
      have hmul_fa := mul_mem_finiteAdelicIdeal (hϖ_id ▸ coe_mem_finiteAdelicIdeal ϖ) hc_fa
      rw [show (FractionalIdeal.mk0 F (primeIdeal0 𝔭) * FractionalIdeal.mk0 F 𝔪) = FractionalIdeal.mk0 F 𝔫 by rw [← map_mul]; exact congrArg (FractionalIdeal.mk0 F) (idealDiv_spec (𝔪 := 𝔫) (𝔮 := primeIdeal0 𝔭) hdiv).symm] at hmul_fa
      have hfeq : FiniteAdeleRing.single F 𝔭 ((d : New.LocField 𝔭) * c) = (ϖ : 𝔸ᶠ[𝓞 F, F]) * FiniteAdeleRing.single F 𝔭 c := by
        apply FiniteAdeleRing.ext F; intro v; by_cases hv : v = 𝔭; · rw [hv, single_apply_self, FiniteAdeleRing.mul_apply, single_apply_self]; rfl
        · rw [single_apply_of_ne hv, FiniteAdeleRing.mul_apply, single_apply_of_ne hv, mul_zero]
      exact singlePlaceGL_lowerLeft_mem_K1 (mul_mem hϖp_int hc_int) (hfeq ▸ hmul_fa)
    ext z g; exact mem_invariantSubmodule_iff.mp hf.1.1.1.2 _ hw_K1n z g
  have hK1_le : K1 𝔫 ≤ H := by
    intro u hu; obtain ⟨hu_int, _, _, hu11⟩ := (mem_level1_iff (N := 𝔫.1)).mp hu
    have hd_sub_lt : Valued.v (((u.1 1 1 - 1 : 𝔸ᶠ[𝓞 F, F]) 𝔭)) < 1 :=
      (valued_le_of_mem_completedIdeal (pow_one 𝔭.asIdeal ▸ Ideal.le_of_dvd hdiv) hu11).trans_lt (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by norm_num))
    have hd_val : Valued.v ((u.1 1 1) 𝔭) = 1 := by
      rw [show (u.1 1 1) 𝔭 = 1 + ((u.1 1 1 - 1 : 𝔸ᶠ[𝓞 F, F]) 𝔭) by rw [FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply]; ring, (Valued.v).map_add_of_distinct_val (by rw [map_one]; exact hd_sub_lt.ne')]
      exact (max_eq_left (hd_sub_lt.le.trans_eq (map_one _).symm)).trans (map_one _)
    let x₀ : New.LocInt 𝔭 := ⟨(u.1 0 1) 𝔭 * ((u.1 1 1) 𝔭)⁻¹, mul_mem (mem_integralAdeles.mp (hu_int 0 1) 𝔭) (by rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hd_val, inv_one])⟩
    let u₁ := singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.upperRightHom (x₀ : New.LocField 𝔭)); let u' := u₁⁻¹ * u
    have hu'01 : (u'.1 0 1) 𝔭 = 0 := by
      have hd_ne : (u.1 1 1) 𝔭 ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hd_val; exact zero_ne_one hd_val
      have hu₁inv : u₁⁻¹ = singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.upperRightHom (-(x₀ : New.LocField 𝔭))) := by rw [← map_inv, upperRightHom_neg_eq_inv]
      change (u₁⁻¹.1 * u.1) 0 1 𝔭 = 0
      rw [hu₁inv, Matrix.mul_apply, Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply, singlePlaceGL_apply_self, singlePlaceGL_apply_self]
      simp [x₀, mul_assoc, inv_mul_cancel₀ hd_ne]
    have hconj_K1n := conj_diagGL_inv_mem_K1 ((K1 𝔫).mul_mem ((K1 𝔫).inv_mem (singlePlaceGL_upperRight_mem_K1 𝔫 x₀)) hu) hu'01
    rw [show u = u₁ * u' by simp [u']]; exact H.mul_mem (hUplus x₀) (hH_conj (by ext z g; exact mem_invariantSubmodule_iff.mp hf.1.1.1.2 _ hconj_K1n z g))
  intro u hu z g; exact congr_fun (congr_fun (local_K1_generated_by_unipotents 𝔭 hdiv H hK1_le hUplus hUminus hu) z) g

end Lib.HilbertModularForms
