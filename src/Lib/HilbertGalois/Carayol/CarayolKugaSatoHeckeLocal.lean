module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeElem
public import Lib.HilbertGalois.Carayol.CarayolSelfDualBase
public import Lib.HilbertGalois.Carayol.CarayolSplitMatIso
import Lib.HilbertGalois.Carayol.CarayolSimilCongruence
import Lib.HilbertGalois.Carayol.CarayolSimilFactor

/-!
# Integrality, Annihilation & Commutativity of `h_A^{isog}` and `U_p^{isog}`

Proves:
1. `carayolSelfDualLocal_mul_right` & `carayolSelfDualAdelicLat_mul_right`: `ℳ = carayolSelfDualAdelicLat`
   is preserved by right multiplication by `adelicCarayolOrder 𝒪 d` (at BOTH non-`Q` and `Q` places).
2. `carayol_phi_star_inv`: for any local splitting `φ : D_v ≃ₐ M₂(LocField v)`,
   `φ (star x⁻¹) = (φ x).det⁻¹ • φ x` and `φ (star x) = (φ x).trace • 1 - φ x`.
3. `carayolHeckeIsogElem_mem_order`, `carayolUpIsogElem_mem_order`,
   `carayolHeckeIsogElem_inv_q2_mem_order`, and `carayolHeckeIsogElem_inv_starPow_away`:
   integrality of `h_A^{isog}` and `U_p^{isog}`, `(p^f)^2`-annihilation of `(h_A^{isog})⁻¹`,
   and away-from-`w` `(star β - b)^{2f}`-integrality of `(h_A^{isog})⁻¹`.
4. `carayolHeckeIsogElem_comm_of_ne_below` & `carayolHeckeIsogS_comm`: pairwise commutativity.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section LatticeStability

/-- `carayolSelfDualLocal` is preserved under right multiplication by `localCarayolOrder` at every
place `w` (both inside and outside `carayolSplitNegHalf`). -/
theorem carayolSelfDualLocal_mul_right {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    (w : New.FinPlace (cmCompositum F d))
    {u r : carayolLocalAlg D (cmCompositum F d) w}
    (hu : u ∈ carayolSelfDualLocal 𝒪 d α Q b w) (hr : r ∈ localCarayolOrder 𝒪 d w) :
    u * r ∈ carayolSelfDualLocal 𝒪 d α Q b w := by
  let E := cmCompositum F d
  have hF := cmCompositum_star_algebraMap F d
  by_cases hw : w ∈ carayolSplitNegHalf (F := F) d Q b
  · simp only [carayolSelfDualLocal, hw, ↓reduceIte] at hu ⊢
    intro x hx
    let S := carayolDiagEmbE D E (carayolSkewElem F D d)
    let αf := carayolDiagEmbE D E α.val
    have hr_su : localConjStar w r ∈ localCarayolOrder 𝒪 d (star w) :=
      localConjStar_mem_localCarayolOrder 𝒪 d w hr
    have hS_comm (z : carayolAdelicAlg D E) : S * z = z * S := by
      rcases z with ⟨_, _, _, _⟩
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [S, carayolDiagEmbE, quatMap, carayolSkewElem] <;> ring
    have heq : carayolSingleAdd D d (star w) x * S *
        carayolStarAdelic (carayolSingleAdd D d w (u * r)) * αf =
        carayolSingleAdd D d (star w) (x * localConjStar w r) * S *
        carayolStarAdelic (carayolSingleAdd D d w u) * αf := by
      rw [carayolSingleAdd_mul, carayolStarAdelic_mul hF, carayolStarAdelic_singleAdd,
        carayolSingleAdd_mul]
      simp only [mul_assoc]
      rw [← mul_assoc S (carayolSingleAdd D d (star w) (localConjStar w r)),
        hS_comm (carayolSingleAdd D d (star w) (localConjStar w r))]
      simp only [mul_assoc]
    change New.ψf E (quatTrd _) = 1
    rw [heq]
    exact hu (x * localConjStar w r) ((localCarayolOrder 𝒪 d (star w)).mul_mem hx hr_su)
  · simp only [carayolSelfDualLocal, hw, ↓reduceIte] at hu ⊢
    exact (localCarayolOrder 𝒪 d w).mul_mem hu hr

/-- `carayolSelfDualAdelicLat` is preserved under right multiplication by `adelicCarayolOrder`. -/
theorem carayolSelfDualAdelicLat_mul_right {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    {u r : carayolAdelicAlg D (cmCompositum F d)}
    (hu : u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b) (hr : r ∈ adelicCarayolOrder 𝒪 d) :
    u * r ∈ carayolSelfDualAdelicLat 𝒪 d α Q b := fun w ↦ by
  rw [map_mul]
  exact carayolSelfDualLocal_mul_right 𝒪 d α Q b w (hu w) (hr w)

end LatticeStability

section LocalStarMatrix

/-- Cayley–Hamilton identity on `2 × 2` matrices: `M * (tr M • 1 - M) = det M • 1`. -/
lemma mat2_mul_trace_sub_self {K : Type*} [CommRing K] (M : Matrix (Fin 2) (Fin 2) K) :
    M * (M.trace • (1 : Matrix (Fin 2) (Fin 2) K) - M) = M.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

omit [IsTotallyReal F] [Algebra F New.Ω] in
/-- Under `φ : D_v ≃ₐ M₂(LocField v)`, `φ (star x) = tr(φ x) • 1 - φ x`. -/
theorem carayol_phi_star {D : QuatAlg F} {v : New.FinPlace F}
    (φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (x : D.atFinPlace v) :
    φ (star x) = (φ x).trace • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) - φ x := by
  let qI : D.atFinPlace v := ⟨0, 1, 0, 0⟩
  let qJ : D.atFinPlace v := ⟨0, 0, 1, 0⟩
  let qK : D.atFinPlace v := ⟨0, 0, 0, 1⟩
  have htr_zero (q : D.atFinPlace v) (c : New.LocField v) (hsq : q * q = algebraMap _ _ c)
      (hlin : ∀ s t : New.LocField v, s • q = t • (1 : D.atFinPlace v) → s = 0) :
      (φ q).trace = 0 := by
    have hch := mat2_mul_trace_sub_self (φ q)
    have hφc : algebraMap (New.LocField v) (Matrix (Fin 2) (Fin 2) (New.LocField v)) c = c • 1 :=
      Algebra.algebraMap_eq_smul_one c
    rw [mul_sub, mul_smul_comm, mul_one, ← map_mul, hsq, φ.commutes, hφc] at hch
    have h1 : (φ q).trace • φ q = ((φ q).det + c) • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) := by
      rw [add_smul]; exact eq_add_of_sub_eq hch
    have h2 := congrArg φ.symm h1
    simp only [map_smul, AlgEquiv.symm_apply_apply, map_one] at h2
    exact hlin _ _ h2
  have htrI : (φ qI).trace = 0 := htr_zero qI (algebraMap F _ D.a)
    (by ext <;> simp [qI, Algebra.algebraMap_eq_smul_one])
    (fun s t h ↦ by simpa [qI] using congrArg QuaternionAlgebra.imI h)
  have htrJ : (φ qJ).trace = 0 := htr_zero qJ (algebraMap F _ D.b)
    (by ext <;> simp [qJ, Algebra.algebraMap_eq_smul_one])
    (fun s t h ↦ by simpa [qJ] using congrArg QuaternionAlgebra.imJ h)
  have htrK : (φ qK).trace = 0 := htr_zero qK (-(algebraMap F _ D.a * algebraMap F _ D.b))
    (by ext <;> simp [qK, Algebra.algebraMap_eq_smul_one])
    (fun s t h ↦ by simpa [qK] using congrArg QuaternionAlgebra.imK h)
  have hx : x = x.re • 1 + x.imI • qI + x.imJ • qJ + x.imK • qK := by
    ext <;> simp [qI, qJ, qK]
  have htr : (φ x).trace = 2 * x.re := by
    conv_lhs => rw [hx]
    simp only [map_add, map_smul, map_one, Matrix.trace_add, Matrix.trace_smul, htrI, htrJ, htrK,
      smul_eq_mul, mul_zero, add_zero]
    have htr1 : (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace = 2 := by
      simp [Matrix.trace]
    rw [htr1]; ring
  have hstar_x : star x = (2 * x.re) • (1 : D.atFinPlace v) - x := by
    ext <;> simp [two_mul]
  rw [hstar_x, map_sub, map_smul, map_one, htr]

omit [IsTotallyReal F] [Algebra F New.Ω] in
theorem carayol_phi_star_inv {D : QuatAlg F} {v : New.FinPlace F}
    (φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (x : (D.atFinPlace v)ˣ) :
    φ (star x⁻¹.val) = (φ x.val).det⁻¹ • φ x.val := by
  have hmul : φ x.val * φ (star x.val) = (φ x.val).det • 1 := by
    rw [carayol_phi_star φ x.val]; exact mat2_mul_trace_sub_self (φ x.val)
  have hdet_ne : (φ x.val).det ≠ 0 := by
    have hunit : IsUnit (φ x.val) := (Units.map φ.toMonoidHom x).isUnit
    exact (Matrix.isUnit_iff_isUnit_det (φ x.val)).mp hunit |>.ne_zero
  have hstar_inv : star x⁻¹.val * star x.val = 1 := by rw [← star_mul, x.mul_inv, star_one]
  have h1 : φ x.val * (φ (star x.val) * φ (star x⁻¹.val)) = φ x.val := by
    rw [← map_mul, ← star_mul, x.inv_mul, star_one, map_one, mul_one]
  rw [← mul_assoc, hmul, smul_mul_assoc, one_mul] at h1
  have h2 := congrArg ((φ x.val).det⁻¹ • ·) h1
  simpa [smul_smul, inv_mul_cancel₀ hdet_ne] using h2

end LocalStarMatrix

section HeckeIntegrality

private lemma singleAtE_eval_same' {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (u : New.FinPlace (cmCompositum F d))
    (y : (carayolLocalAlg D (cmCompositum F d) u)ˣ) :
    carayolEvalAtE D (cmCompositum F d) u (carayolSingleAtE D d u y).val = y.val :=
  QuaternionAlgebra.ext (by change (1 + New.singleAdele u (y.val.re - 1)) u = y.val.re; simp)
    (by change (New.singleAdele u y.val.imI) u = y.val.imI; simp)
    (by change (New.singleAdele u y.val.imJ) u = y.val.imJ; simp)
    (by change (New.singleAdele u y.val.imK) u = y.val.imK; simp)

private lemma singleAtE_eval_ne' {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {u₁ u₂ : New.FinPlace (cmCompositum F d)} (h : u₁ ≠ u₂)
    (y : (carayolLocalAlg D (cmCompositum F d) u₂)ˣ) :
    carayolEvalAtE D (cmCompositum F d) u₁ (carayolSingleAtE D d u₂ y).val = 1 :=
  QuaternionAlgebra.ext
    (by change (1 + New.singleAdele u₂ (y.val.re - 1)) u₁ = 1; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele u₂ y.val.imI) u₁ = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele u₂ y.val.imJ) u₁ = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele u₂ y.val.imK) u₁ = 0; simp [New.singleAdele_of_ne h])

lemma carayolSplitUnitElem_evalAtE_w {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (x : (D.atFinPlace (w.below F))ˣ) :
    carayolEvalAtE D (cmCompositum F d) w (carayolSplitUnitElem w hstar x).val.val =
      carayolLocalQuatIncl D d w x.val := by
  change carayolEvalAtE D _ w (carayolSplitUnitRaw w x).val = _
  rw [carayolSplitUnitRaw, Units.val_mul, map_mul, singleAtE_eval_same',
    singleAtE_eval_ne' hstar.symm, mul_one]; rfl

lemma carayolSplitUnitElem_evalAtE_ne {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w w' : New.FinPlace (cmCompositum F d)} (hstar : star w ≠ w)
    (h1 : w' ≠ w) (h2 : w' ≠ star w) (x : (D.atFinPlace (w.below F))ˣ) :
    carayolEvalAtE D (cmCompositum F d) w' (carayolSplitUnitElem w hstar x).val.val = 1 := by
  change carayolEvalAtE D _ w' (carayolSplitUnitRaw w x).val = 1
  rw [carayolSplitUnitRaw, Units.val_mul, map_mul, singleAtE_eval_ne' h1,
    singleAtE_eval_ne' h2, mul_one]

/-- Integrality helper: if `g = c_w^k * splitUnitElem w x` with `φ_v x` integral of determinant
dividing `(p^f)^k` in `LocInt v`, then `g ∈ adelicCarayolOrder 𝒪 d`. -/
theorem carayol_central_mul_splitUnit_mem_order {D : QuatAlg F} {𝒪 : D.QuatOrder} {d p f k : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)] (hp : p.Prime) {b : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (w : New.FinPlace (cmCompositum F d)) (hw_p : (p : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hβ_w : carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
      z ∈ localCarayolOrder 𝒪 d w ↔
        ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
    (hφ_st : ∀ z : carayolLocalAlg D (cmCompositum F d) (star w),
      z ∈ localCarayolOrder 𝒪 d (star w) ↔
        ∀ i j : Fin 2,
          carayolSplitMatIso (F := F) (D := D) d (star w) ((star_place_below_eq w).symm ▸ φ_v) z i j ∈
            New.LocInt (star w))
    (x : (D.atFinPlace (w.below F))ˣ)
    (hx_int : ∀ i j : Fin 2, φ_v x.val i j ∈ New.LocInt (w.below F))
    (hx_det : ((p ^ f : ℕ) : New.LocField (w.below F)) ^ k * (φ_v x.val).det⁻¹ ∈
      New.LocInt (w.below F)) :
    (carayolCentralScalar D (f := f) hp hdvd hcop ^ k *
      carayolSplitUnitElem w hstar x).val.val ∈ adelicCarayolOrder 𝒪 d := by
  let E := cmCompositum F d
  let c := carayolCentralScalar D (f := f) hp hdvd hcop
  have hc_int (w' : New.FinPlace E) :
      carayolEvalAtE D E w' (c ^ k).val.val ∈ localCarayolOrder 𝒪 d w' := by
    rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, map_pow, carayolCentralScalar_evalAtE]
    by_cases hS : w' ∈ carayolStarHalfPlaces (F := F) (d := d) p b
    · simp only [hS, ↓reduceIte]
      have h1 : algebraMap (New.LocField w') (carayolLocalAlg D E w')
          ((p ^ f : ℕ) : New.LocField w') ∈ localCarayolOrder 𝒪 d w' :=
        Subring.subset_closure (Or.inl ⟨((p ^ f : ℕ) : New.LocInt w'), by
          simp only [Function.comp_apply, map_natCast]⟩)
      exact (localCarayolOrder 𝒪 d w').pow_mem h1 k
    · simp only [hS, ↓reduceIte, one_pow]; exact (localCarayolOrder 𝒪 d w').one_mem
  have hstar_in_S : star w ∈ carayolStarHalfPlaces (F := F) (d := d) p b := by
    refine ⟨by rw [New.mem_star_place]; simpa using hw_p, ?_⟩
    rw [New.mem_star_place]; simpa [star_sub] using hβ_w
  intro w'
  rw [Subgroup.coe_mul, Units.val_mul, map_mul]
  by_cases hw' : w' = w
  · rw [hw']
    refine (localCarayolOrder 𝒪 d w).mul_mem (hc_int w) ?_
    rw [carayolSplitUnitElem_evalAtE_w, hφ_w]
    intro i j
    rw [carayolSplitMatIso_localQuatIncl, Matrix.map_apply]
    exact New.mem_LocInt.mpr
      ((New.v_locMap_le_one_iff (algebraMap F E) rfl).mpr (New.mem_LocInt.mp (hx_int i j)))
  · by_cases hsw' : w' = star w
    · rw [hsw', hφ_st, map_mul, Subgroup.coe_pow, Units.val_pow_eq_pow_val, map_pow,
        carayolCentralScalar_evalAtE]
      simp only [hstar_in_S, ↓reduceIte, map_pow, AlgEquiv.commutes]
      have hev_st : carayolEvalAtE D E (star w) (carayolSplitUnitElem w hstar x).val.val =
          carayolLocalQuatIncl D d (star w)
            ((star_place_below_eq w ▸
              (⟨star x⁻¹.val, star x.val, by rw [← star_mul, x.mul_inv, star_one],
                by rw [← star_mul, x.inv_mul, star_one]⟩ : (D.atFinPlace (w.below F))ˣ)).val) := by
        change carayolEvalAtE D E (star w) (carayolSplitUnitRaw w x).val = _
        rw [carayolSplitUnitRaw, Units.val_mul, map_mul, singleAtE_eval_ne' hstar,
          singleAtE_eval_same', one_mul]; rfl
      rw [hev_st, carayolSplitMatIso_localQuatIncl]
      intro i j
      have hstar_mat := carayol_phi_star_inv φ_v x
      have h_eq : ((algebraMap (New.LocField (star w)) (Matrix (Fin 2) (Fin 2) (New.LocField (star w)))
            ((p ^ f : ℕ) : New.LocField (star w))) ^ k *
          (((star_place_below_eq w).symm ▸ φ_v)
            ((star_place_below_eq w ▸ (⟨star x⁻¹.val, star x.val, by rw [← star_mul, x.mul_inv, star_one],
                by rw [← star_mul, x.inv_mul, star_one]⟩ : (D.atFinPlace (w.below F))ˣ)).val)).map
            (carayolLocFieldIncl d (star w))) i j =
          carayolLocFieldIncl d (star w)
            ((star_place_below_eq w ▸ (((p ^ f : ℕ) : New.LocField (w.below F)) ^ k *
              (φ_v x.val).det⁻¹ * φ_v x.val i j))) := by
        have hb := star_place_below_eq w
        generalize_proofs _ _
        have hstep : ∀ (u : New.FinPlace F) (hu : u = w.below F)
            (ι : New.LocField u →+* New.LocField (star w)),
            ((algebraMap (New.LocField (star w)) (Matrix (Fin 2) (Fin 2) (New.LocField (star w)))
                ((p ^ f : ℕ) : New.LocField (star w))) ^ k *
              (((hu.symm ▸ φ_v : D.atFinPlace u ≃ₐ[New.LocField u] _)
                ((hu ▸ (⟨star x⁻¹.val, star x.val, by rw [← star_mul, x.mul_inv, star_one],
                  by rw [← star_mul, x.inv_mul, star_one]⟩ : (D.atFinPlace (w.below F))ˣ)).val)).map ι)) i j =
              ι (hu ▸ (((p ^ f : ℕ) : New.LocField (w.below F)) ^ k *
                (φ_v x.val).det⁻¹ * φ_v x.val i j)) := by
          rintro _ rfl ι
          have hdiag : (algebraMap (New.LocField (star w)) (Matrix (Fin 2) (Fin 2) (New.LocField (star w)))
              ((p ^ f : ℕ) : New.LocField (star w))) ^ k =
              Matrix.diagonal (fun _ : Fin 2 ↦ ((p ^ f : ℕ) : New.LocField (star w)) ^ k) := by
            rw [← map_pow, Matrix.algebraMap_eq_diagonal]; rfl
          rw [hdiag, Matrix.diagonal_mul, Matrix.map_apply, hstar_mat, Matrix.smul_apply,
            smul_eq_mul, map_mul, map_mul, map_mul, map_pow, map_natCast, mul_assoc]
        exact hstep ((star w).below F) hb (carayolLocFieldIncl d (star w))
      rw [h_eq]
      have hprod : ((p ^ f : ℕ) : New.LocField (w.below F)) ^ k *
          (φ_v x.val).det⁻¹ * φ_v x.val i j ∈ New.LocInt (w.below F) :=
        mul_mem hx_det (hx_int i j)
      have hmem_st : (star_place_below_eq w ▸
          (((p ^ f : ℕ) : New.LocField (w.below F)) ^ k *
            (φ_v x.val).det⁻¹ * φ_v x.val i j)) ∈ New.LocInt ((star w).below F) := by
        generalize_proofs
        have : ∀ (u : New.FinPlace F) (hu : u = w.below F) (t : New.LocField (w.below F)),
            t ∈ New.LocInt (w.below F) → (hu ▸ t : New.LocField u) ∈ New.LocInt u := by
          rintro _ rfl t ht; exact ht
        exact this _ (star_place_below_eq w) _ hprod
      exact New.mem_LocInt.mpr
        ((New.v_locMap_le_one_iff (algebraMap F E) rfl).mpr (New.mem_LocInt.mp hmem_st))
    · rw [carayolSplitUnitElem_evalAtE_ne hstar hw' hsw', mul_one]
      exact hc_int w'

/-- Commutativity of `carayolHeckeIsogElem` at places `w₁, w₂` over distinct places of `F`. -/
theorem carayolHeckeIsogElem_comm_of_ne_below {D : QuatAlg F} {d p₁ f₁ p₂ f₂ : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (hp₁ : p₁.Prime) {b₁ : ℤ}
    (hdvd₁ : (p₁ : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b₁ : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b₁ : 𝓞 (cmCompositum F d))))
    (hcop₁ : IsCoprime (carayolHalfInt F d - (b₁ : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b₁ : 𝓞 (cmCompositum F d))))
    (w₁ : New.FinPlace (cmCompositum F d)) (hstar₁ : star w₁ ≠ w₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (A₁ : Submodule (New.ResField (w₁.below F)) (Fin 2 → New.ResField (w₁.below F)))
    (hp₂ : p₂.Prime) {b₂ : ℤ}
    (hdvd₂ : (p₂ : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b₂ : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b₂ : 𝓞 (cmCompositum F d))))
    (hcop₂ : IsCoprime (carayolHalfInt F d - (b₂ : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b₂ : 𝓞 (cmCompositum F d))))
    (w₂ : New.FinPlace (cmCompositum F d)) (hstar₂ : star w₂ ≠ w₂)
    (φ₂ : D.atFinPlace (w₂.below F) ≃ₐ[New.LocField (w₂.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₂.below F)))
    (A₂ : Submodule (New.ResField (w₂.below F)) (Fin 2 → New.ResField (w₂.below F)))
    (hne : w₁.below F ≠ w₂.below F) :
    carayolHeckeIsogElem (f := f₁) hp₁ hdvd₁ hcop₁ w₁ hstar₁ φ₁ A₁ *
      carayolHeckeIsogElem (f := f₂) hp₂ hdvd₂ hcop₂ w₂ hstar₂ φ₂ A₂ =
    carayolHeckeIsogElem (f := f₂) hp₂ hdvd₂ hcop₂ w₂ hstar₂ φ₂ A₂ *
      carayolHeckeIsogElem (f := f₁) hp₁ hdvd₁ hcop₁ w₁ hstar₁ φ₁ A₁ := by
  have hc_pow {c : carayolSimilAdelic D d} (hc : ∀ g, g * c = c * g) (k : ℕ) (g : carayolSimilAdelic D d) :
      g * c ^ k = c ^ k * g := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hc g, ← mul_assoc]
  have hmul_comm {a b x y : carayolSimilAdelic D d} (ha : ∀ g, g * a = a * g) (hx : ∀ g, g * x = x * g)
      (hby : b * y = y * b) : (a * b) * (x * y) = (x * y) * (a * b) := by
    calc (a * b) * (x * y) = ((a * b) * x) * y := (mul_assoc _ _ _).symm
      _ = (x * (a * b)) * y := by rw [hx (a * b)]
      _ = x * (a * (b * y)) := by simp only [mul_assoc]
      _ = x * (a * (y * b)) := by rw [hby]
      _ = x * ((a * y) * b) := by rw [← mul_assoc a y b]
      _ = x * ((y * a) * b) := by rw [← ha y]
      _ = (x * y) * (a * b) := by simp only [mul_assoc]
  have hsplit : ∀ {p f : ℕ} (hp : p.Prime) {b : ℤ}
      (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
        (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
          (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
      (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
      (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
      (φ : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
        Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
      (A : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F))),
      ∃ (c_elem b_elem : carayolSimilAdelic D d),
        carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ A = c_elem * b_elem ∧
        (∀ g, g * c_elem = c_elem * g) ∧
        (b_elem = 1 ∨ b_elem = carayolSimilS w hstar φ ∨
          ∃ L : CarayolDim1Subspace (w.below F), b_elem = carayolSimilCosetElem w hstar φ L) := by
    intro p f hp b hdvd hcop w hstar φ A
    have hc : ∀ g, g * carayolCentralScalar D (f := f) hp hdvd hcop =
        carayolCentralScalar D (f := f) hp hdvd hcop * g :=
      carayolCentralScalar_comm D (f := f) hp hdvd hcop
    unfold carayolHeckeIsogElem
    split_ifs with h0 h2
    · exact ⟨1, 1, by simp, fun _ ↦ by simp, Or.inl rfl⟩
    · exact ⟨carayolCentralScalar D (f := f) hp hdvd hcop ^ 2, carayolSimilS w hstar φ, rfl,
        hc_pow hc 2, Or.inr (Or.inl rfl)⟩
    · exact ⟨carayolCentralScalar D (f := f) hp hdvd hcop, _, rfl, hc,
        Or.inr (Or.inr ⟨⟨A, _⟩, rfl⟩)⟩
  obtain ⟨a₁, b₁_el, heq₁, ha₁, hb₁⟩ := hsplit hp₁ hdvd₁ hcop₁ w₁ hstar₁ φ₁ A₁
  obtain ⟨a₂, b₂_el, heq₂, ha₂, hb₂⟩ := hsplit hp₂ hdvd₂ hcop₂ w₂ hstar₂ φ₂ A₂
  rw [heq₁, heq₂]
  refine hmul_comm ha₁ ha₂ ?_
  rcases hb₁ with rfl | rfl | ⟨L₁, rfl⟩
  · simp
  · exact (carayolSimilS_comm w₁ hstar₁ φ₁ b₂_el).symm
  · rcases hb₂ with rfl | rfl | ⟨L₂, rfl⟩
    · simp
    · exact carayolSimilS_comm w₂ hstar₂ φ₂ _
    · exact carayolSimilCosetElem_comm_of_ne_below hstar₁ φ₁ hstar₂ φ₂ hne L₁ L₂

end HeckeIntegrality

end Lib.HilbertGalois.Carayol
