module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
public import Lib.HilbertGalois.Quaternion.QuadTwistedActionBase
public import Lib.HilbertGalois.Quaternion.QuatEmbeddings
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Local norm-image predicate, discriminant helpers, and necessity direction

* `IsLocalTwistedNormAt`: local norm condition on `δ ∈ GL₂(F)` at a non-split place `w` over `v`.
* `not_isSquare_disc_of_isTotallyImaginaryElliptic`: `tr(δ)² - 4 det(δ)` is not a square in `F₀`.
* `locNorm_of_localQuadChar_eq_one`: at `w` with `comap σ w = w`, `localQuadChar F d w hwσ x = 1`
  yields `a, b ∈ LocField (w.below F)` with `x = a^2 - d * b^2`.
* `isLocalTwistedNormAt_of_twistedNorm`: any `δ` whose `F₀`-conjugacy class contains `γ · σ(γ)`
  satisfies `IsLocalTwistedNormAt F d w hwσ δ` at every inert/ramified place `w`.
-/

@[expose] public section
noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms Polynomial
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- Local norm condition on `δ ∈ GL₂(F)` at an inert or ramified place `w` of `F₀` over `v`:
`det δ` is a local norm from `E_w`, and any `F_v`-eigenvalue of `δ` is a local norm. -/
def IsLocalTwistedNormAt (d : ℕ) (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) (δ : GL (Fin 2) F) : Prop :=
  localQuadChar F d w hwσ
      (Units.map (algebraMap F (New.LocField (w.below F))).toMonoidHom δ.det) = 1 ∧
    ∀ (P : GL (Fin 2) (New.LocField (w.below F))) (lam₁ lam₂ : New.LocField (w.below F)),
      lam₁ ≠ lam₂ →
      (P⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField (w.below F))) δ * P).1 =
        Matrix.diagonal ![lam₁, lam₂] →
      localQuadCharVal F d w hwσ lam₁ = 1

/-- For totally real `F₀ = quadExtField F d` and totally imaginary elliptic `δ ∈ GL₂(F)`,
`tr(δ)² - 4 det(δ)` is not a square in `F₀`. -/
lemma not_isSquare_disc_of_isTotallyImaginaryElliptic [NumberField.IsTotallyReal F] (d : ℕ)
    [NumberField.IsTotallyReal (quadExtField F d)] {δ : GL (Fin 2) F}
    (hδ : IsTotallyImaginaryElliptic δ) :
    ¬ IsSquare (algebraMap F (quadExtField F d)
      (Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) ^ 2 - 4 * (δ.det : F))) := by
  rintro ⟨z, hz⟩
  obtain ⟨τ₀⟩ := (inferInstance : Nonempty (InfinitePlace (quadExtField F d)))
  let τ : InfinitePlace F :=
    InfinitePlace.mk (τ₀.embedding.comp (algebraMap F (quadExtField F d)))
  have hτ_emb (x : F) :
      realEmb τ₀ (algebraMap F (quadExtField F d) x) = realEmb τ x := by
    have hτ_real : NumberField.ComplexEmbedding.IsReal
        (τ₀.embedding.comp (algebraMap F (quadExtField F d))) := by
      rw [NumberField.ComplexEmbedding.isReal_iff]
      ext x
      have h0 : τ₀.embedding (algebraMap F (quadExtField F d) x) =
          (realEmb τ₀ (algebraMap F (quadExtField F d) x) : ℂ) := by
        rw [realEmb, InfinitePlace.embedding_of_isReal_apply]
      simp [h0]
    have h1 := RingHom.congr_fun (InfinitePlace.embedding_mk_eq_of_isReal hτ_real) x
    have hre := congrArg Complex.re h1
    change realEmb τ x = (τ₀.embedding (algebraMap F (quadExtField F d) x)).re at hre
    rw [hre]
    have h0 : τ₀.embedding (algebraMap F (quadExtField F d) x) =
        (realEmb τ₀ (algebraMap F (quadExtField F d) x) : ℂ) := by
      rw [realEmb, InfinitePlace.embedding_of_isReal_apply]
    rw [h0, Complex.ofReal_re]
  have hsq : 0 ≤ realEmb τ₀ (z * z) := by rw [map_mul]; exact mul_self_nonneg _
  have hlt := hδ τ
  simp only [← hz, map_sub, map_pow, map_mul, map_ofNat, hτ_emb] at hsq
  linarith

/-- At a non-split place `w` of `F₀ = quadExtField F d` (`comap σ w = w`), if `localQuadChar` is `1`
on `x : (LocField (w.below F))ˣ`, then `x = a^2 - d * b^2` in `LocField (w.below F)`. -/
lemma locNorm_of_localQuadChar_eq_one {d : ℕ} (hd : d.Prime)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    {x : (New.LocField (w.below F))ˣ} (hx : localQuadChar F d w hwσ x = 1) :
    ∃ a b : New.LocField (w.below F),
      x.1 = a ^ 2 - algebraMap F (New.LocField (w.below F)) (d : F) * b ^ 2 := by
  let v := w.below F
  let ι := New.locMap (algebraMap F (quadExtField F d)) (u := v) (w := w) rfl
  let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  have hnorm : ∃ y : (New.LocField w)ˣ,
      Units.map ι.toMonoidHom x = y * Units.map σ.toMonoidHom y := by
    by_contra! hnot
    have heq : localQuadChar F d w hwσ x = -1 := by
      dsimp only [localQuadChar]; split_ifs with h
      · obtain ⟨y, hy⟩ := h; exact absurd hy (hnot y)
      · rfl
    rw [hx] at heq; norm_num at heq
  obtain ⟨y, hy⟩ := hnorm
  let r : New.LocField w := algebraMap (quadExtField F d) (New.LocField w) (quadExtSqrtMem F d)
  have hr_sq : r ^ 2 = ι (algebraMap F (New.LocField v) (d : F)) := by
    change (algebraMap (quadExtField F d) (New.LocField w) (quadExtSqrtMem F d)) ^ 2 = _
    rw [← map_pow, QBCI.quadExtSqrtMem_sq_inert, ← map_natCast (algebraMap F (quadExtField F d)) d,
      ← New.locMap_algebraMap (algebraMap F (quadExtField F d)) (u := v) (w := w) rfl]
  have hr_ne : r ≠ 0 := fun h0 ↦ hd.ne_zero (Nat.cast_injective (R := quadExtField F d) (by
    have hq0 : quadExtSqrtMem F d = 0 := (map_eq_zero (algebraMap (quadExtField F d) (New.LocField w))).mp h0
    have hd0 : (0 : quadExtField F d) = (d : quadExtField F d) := by
      simpa [hq0, zero_pow two_ne_zero] using QBCI.quadExtSqrtMem_sq_inert F d
    exact by simpa using hd0.symm))
  have hσr : σ r = -r := by
    change New.locMap (quadExtGalAut F d).toRingHom hwσ
      (algebraMap (quadExtField F d) (New.LocField w) (quadExtSqrtMem F d)) = _
    rw [New.locMap_algebraMap (quadExtGalAut F d).toRingHom hwσ]
    change algebraMap (quadExtField F d) (New.LocField w) (quadExtGalAut F d (quadExtSqrtMem F d)) = -r
    rw [hσ, map_neg]
  have hfix_a : σ ((y.1 + σ y.1) / 2) = (y.1 + σ y.1) / 2 := by
    rw [map_div₀, map_add, QBCI.locSigma_involutive F hσ hwσ, map_ofNat]; ring
  have hfix_b : σ ((y.1 - σ y.1) / (2 * r)) = (y.1 - σ y.1) / (2 * r) := by
    rw [map_div₀, map_sub, map_mul, map_ofNat, hσr, QBCI.locSigma_involutive F hσ hwσ]; ring
  obtain ⟨a, ha⟩ := (QBCI.fixedPoints_locSigma F hd h2 hσ hwσ _).mp hfix_a
  obtain ⟨b, hb⟩ := (QBCI.fixedPoints_locSigma F hd h2 hσ hwσ _).mp hfix_b
  refine ⟨a, b, ι.injective ?_⟩
  have hy_eq : y.1 = ι a + ι b * r := by rw [ha, hb]; field_simp [hr_ne]; ring
  have hxy : ι x.1 = y.1 * σ y.1 := by simpa [ι, σ] using congrArg Units.val hy
  rw [hxy]
  conv_lhs => rw [hy_eq, map_add, map_mul, hσr, QBCI.locSigma_comp_locIncl, QBCI.locSigma_comp_locIncl]
  rw [map_sub, map_pow, map_mul, map_pow, ← hr_sq]; ring

/-- If `map (algebraMap F F₀) δ` is `GL₂(F₀)`-conjugate to `γ · σ(γ)`, then `δ` satisfies
`IsLocalTwistedNormAt F d w hwσ δ` at every inert or ramified place `w`. -/
theorem isLocalTwistedNormAt_of_twistedNorm {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    {δ : GL (Fin 2) F} {γ h_conj : GL (Fin 2) (quadExtField F d)}
    (hconj : Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ =
      h_conj * quadTwistedNormGL2 F d γ * h_conj⁻¹) :
    IsLocalTwistedNormAt F d w hwσ δ := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ιE : quadExtField F d →+* New.LocField w := algebraMap (quadExtField F d) (New.LocField w)
  let γ' : GL (Fin 2) (quadExtField F d) := h_conj * γ * (quadSigmaGL2 F d h_conj)⁻¹
  have hnorm_eq : Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ =
      γ' * quadSigmaGL2 F d γ' := by
    rw [hconj]
    change _ = (h_conj * γ * (quadSigmaGL2 F d h_conj)⁻¹) *
      quadSigmaGL2 F d (h_conj * γ * (quadSigmaGL2 F d h_conj)⁻¹)
    rw [map_mul, map_mul, map_inv, quadSigmaGL2_involutive F hσ]
    dsimp only [quadTwistedNormGL2]; group
  have hmap_loc : Matrix.GeneralLinearGroup.map ι
      (Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField v)) δ) =
      Matrix.GeneralLinearGroup.map ιE γ' *
        Matrix.GeneralLinearGroup.map σ (Matrix.GeneralLinearGroup.map ιE γ') := by
    refine Units.ext (Matrix.ext fun i j ↦ by
      have hσ_γ' (a b : Fin 2) : ιE ((quadSigmaGL2 F d γ').1 a b) = σ (ιE (γ'.1 a b)) := by
        change algebraMap (quadExtField F d) (New.LocField w) (quadExtGalAut F d (γ'.1 a b)) = _
        rw [New.locMap_algebraMap]; rfl
      simp only [Matrix.GeneralLinearGroup.map_apply, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      rw [New.locMap_algebraMap]
      have hnorm_ij : ιE (algebraMap F (quadExtField F d) (δ.1 i j)) =
          ιE ((γ' * quadSigmaGL2 F d γ').1 i j) :=
        congrArg (fun M : GL (Fin 2) (quadExtField F d) ↦ ιE (M.1 i j)) hnorm_eq
      change ιE (algebraMap F (quadExtField F d) (δ.1 i j)) = _
      rw [hnorm_ij]
      simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hσ_γ'])
  refine ⟨?_, ?_⟩
  · dsimp only [localQuadChar]
    split_ifs with h
    · rfl
    · exfalso; apply h; refine ⟨(Matrix.GeneralLinearGroup.map ιE γ').det, Units.ext ?_⟩
      have hd1 := congrArg Units.val (congrArg Matrix.GeneralLinearGroup.det hmap_loc)
      have hL : (Units.map ι.toMonoidHom
          (Units.map (algebraMap F (New.LocField v)).toMonoidHom δ.det)).1 =
          ((Matrix.GeneralLinearGroup.map ι
            (Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField v)) δ)).det : New.LocField w) := by
        simp [Matrix.GeneralLinearGroup.map_det]
      have hR : (Matrix.GeneralLinearGroup.map ιE γ' *
          Matrix.GeneralLinearGroup.map σ (Matrix.GeneralLinearGroup.map ιE γ')).det.1 =
          ((Matrix.GeneralLinearGroup.map ιE γ').det *
            Units.map σ.toMonoidHom (Matrix.GeneralLinearGroup.map ιE γ').det : (New.LocField w)ˣ).1 := by
        simp [Matrix.GeneralLinearGroup.map_det]
      exact hL.trans (hd1.trans hR)
  · intro P lam₁ lam₂ hne hdiag
    let P_w' := Matrix.GeneralLinearGroup.map ι P
    let γw := P_w'⁻¹ * Matrix.GeneralLinearGroup.map ιE γ' * P_w'
    have hσι (a : New.LocField v) : σ (ι a) = ι a := congrFun ((v.denseRange_algebraMap F).equalizer
      ((New.continuous_locMap _ hwσ).comp (New.continuous_locMap _ rfl))
      (New.continuous_locMap _ rfl) (funext fun c ↦ by
        change σ (ι (algebraMap F (New.LocField v) c)) = ι (algebraMap F (New.LocField v) c)
        rw [New.locMap_algebraMap, New.locMap_algebraMap]
        exact congrArg ιE ((quadExtGalAut F d).commutes c))) a
    have hσPw : Matrix.GeneralLinearGroup.map σ P_w' = P_w' :=
      Matrix.GeneralLinearGroup.ext fun i j ↦ hσι (P.1 i j)
    have hdiag_w : γw * Matrix.GeneralLinearGroup.map σ γw =
        Matrix.GeneralLinearGroup.map ι (P⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField v)) δ * P) := by
      have h1 : Matrix.GeneralLinearGroup.map σ γw =
          P_w'⁻¹ * Matrix.GeneralLinearGroup.map σ (Matrix.GeneralLinearGroup.map ιE γ') * P_w' := by
        simp only [γw, map_mul, map_inv, hσPw]
      rw [h1]
      calc γw * (P_w'⁻¹ * Matrix.GeneralLinearGroup.map σ (Matrix.GeneralLinearGroup.map ιE γ') * P_w')
          = P_w'⁻¹ * (Matrix.GeneralLinearGroup.map ιE γ' *
              Matrix.GeneralLinearGroup.map σ (Matrix.GeneralLinearGroup.map ιE γ')) * P_w' := by
              dsimp only [γw]; group
        _ = P_w'⁻¹ * Matrix.GeneralLinearGroup.map ι
              (Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField v)) δ) * P_w' := by rw [← hmap_loc]
        _ = _ := by simp [P_w', map_mul, map_inv]
    have hdiag_mat : (γw * Matrix.GeneralLinearGroup.map σ γw).1 = Matrix.diagonal ![ι lam₁, ι lam₂] := by
      rw [hdiag_w]
      exact Matrix.ext fun i j ↦ by
        rw [Matrix.GeneralLinearGroup.map_apply]
        have hij := congrFun (congrFun hdiag i) j
        rw [hij]
        fin_cases i <;> fin_cases j <;> simp
    have hσ_sq (x : GL (Fin 2) (New.LocField w)) :
        Matrix.GeneralLinearGroup.map σ (Matrix.GeneralLinearGroup.map σ x) = x := by
      have hsq_elem (a : New.LocField w) : σ (σ a) = a := congrFun
        ((w.denseRange_algebraMap (quadExtField F d)).equalizer
          ((New.continuous_locMap _ hwσ).comp (New.continuous_locMap _ hwσ)) continuous_id (funext fun c ↦ by
            change σ (σ (ιE c)) = ιE c
            rw [New.locMap_algebraMap, New.locMap_algebraMap]
            change ιE (quadExtGalAut F d (quadExtGalAut F d c)) = ιE c
            rw [quadExtGalAut_sq F hσ c])) a
      exact Matrix.GeneralLinearGroup.ext fun i j ↦ hsq_elem (x.1 i j)
    have hcomm : γw * Matrix.GeneralLinearGroup.map σ γw = Matrix.GeneralLinearGroup.map σ γw * γw := by
      have hσ_diag : Matrix.GeneralLinearGroup.map σ (γw * Matrix.GeneralLinearGroup.map σ γw) =
          γw * Matrix.GeneralLinearGroup.map σ γw := by
        exact Units.ext (Matrix.ext fun i j ↦ by
          rw [Matrix.GeneralLinearGroup.map_apply, hdiag_mat]
          fin_cases i <;> fin_cases j <;> simp [hσι])
      calc γw * Matrix.GeneralLinearGroup.map σ γw
          = Matrix.GeneralLinearGroup.map σ (γw * Matrix.GeneralLinearGroup.map σ γw) := hσ_diag.symm
        _ = Matrix.GeneralLinearGroup.map σ γw * γw := by rw [map_mul, hσ_sq]
    have hdiag_comm : γw.1 * Matrix.diagonal ![ι lam₁, ι lam₂] = Matrix.diagonal ![ι lam₁, ι lam₂] * γw.1 := by
      rw [← hdiag_mat]
      calc γw.1 * (γw * Matrix.GeneralLinearGroup.map σ γw).1
          = (γw * (Matrix.GeneralLinearGroup.map σ γw * γw)).1 := by rw [← hcomm]; rfl
        _ = (γw * Matrix.GeneralLinearGroup.map σ γw).1 * γw.1 := by rw [← mul_assoc]; rfl
    have h01 : γw.1 0 1 = 0 := by
      have hc := congrFun (congrFun hdiag_comm 0) 1
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have hne_w : ι lam₁ ≠ ι lam₂ := fun h ↦ hne (ι.injective h)
      exact (mul_eq_zero.mp (by linear_combination hc : γw.1 0 1 * (ι lam₂ - ι lam₁) = 0)).resolve_right
        (sub_ne_zero.mpr hne_w.symm)
    have h10 : γw.1 1 0 = 0 := by
      have hc := congrFun (congrFun hdiag_comm 1) 0
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have hne_w : ι lam₁ ≠ ι lam₂ := fun h ↦ hne (ι.injective h)
      exact (mul_eq_zero.mp (by linear_combination hc : γw.1 1 0 * (ι lam₁ - ι lam₂) = 0)).resolve_right
        (sub_ne_zero.mpr hne_w)
    have h00_mul : γw.1 0 0 * σ (γw.1 0 0) = ι lam₁ := by
      have hc := congrFun (congrFun hdiag_mat 0) 0
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.map_apply,
        Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at hc
      rw [h01, zero_mul, add_zero] at hc; exact hc
    have hlam1_ne : lam₁ ≠ 0 := fun h0 ↦ by
      have h00_0 : γw.1 0 0 = 0 ∨ σ (γw.1 0 0) = 0 := mul_eq_zero.mp (by rw [h00_mul, h0, map_zero])
      have hdet0 : γw.1.det = 0 := by
        rcases h00_0 with h | h
        · simp [Matrix.det_fin_two, h, h10]
        · exact absurd (by simp [Matrix.det_fin_two, σ.injective (by simpa using h : σ (γw.1 0 0) = σ 0), h10] : γw.1.det = 0)
            γw.det.ne_zero
      exact γw.det.ne_zero hdet0
    have h00_ne : γw.1 0 0 ≠ 0 := fun h0 ↦ hlam1_ne (ι.injective (by rw [← h00_mul, h0, zero_mul, map_zero]))
    simp only [localQuadCharVal, hlam1_ne, ↓reduceDIte, localQuadChar]
    split_ifs with h
    · rfl
    · exact absurd ⟨Units.mk0 (γw.1 0 0) h00_ne, Units.ext (by simpa [ι, σ] using h00_mul.symm)⟩ h

end Lib.HilbertGalois
