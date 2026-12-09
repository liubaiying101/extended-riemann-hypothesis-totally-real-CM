module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceNormAux
import Lib.ClassField.Global.AlbertBrauerHasseNoether
import Lib.ClassField.Global.NormTheorems
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceNormAux1
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceNormLoc
import Lib.HilbertGalois.Quaternion.QuadraticNorm
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Global Hasse-norm realization step on `K(√d)/K` (`K = F(√(tr(δ)² - 4 det(δ))/4)`)

Proves `exists_norm_coeffs_of_isLocalTwistedNorm`: if totally imaginary elliptic `δ ∈ GL₂(F)`
satisfies `IsLocalTwistedNormAt F d w hwσ δ` at all inert/ramified places `w` of `F₀ = quadExtField F d`,
then there exist `c₀, c₁, e₀, e₁ : F` solving `(c₀ + c₁ √s_Δ)² - d (e₀ + e₁ √s_Δ)² = T/2 + √s_Δ`.
-/

@[expose] public section
noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms Polynomial
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- **Global Hasse-norm realization step**: gives `c₀, c₁, e₀, e₁ ∈ F` such that
`(c₀ + c₁ √s_Δ)² - d (e₀ + e₁ √s_Δ)² = T/2 + √s_Δ`. -/
theorem exists_norm_coeffs_of_isLocalTwistedNorm [NumberField.IsTotallyReal F] {d : ℕ}
    (hd : d.Prime) [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    (hloc : ∀ (w : New.FinPlace (quadExtField F d))
      (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w),
      IsLocalTwistedNormAt F d w hwσ δ) :
    ∃ (c₀ c₁ e₀ e₁ : F),
      let T := Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F)
      let s_Δ := (T ^ 2 - 4 * (δ.det : F)) / 4
      c₀ ^ 2 + s_Δ * c₁ ^ 2 - (d : F) * (e₀ ^ 2 + s_Δ * e₁ ^ 2) = T / 2 ∧
      2 * c₀ * c₁ - (d : F) * (2 * e₀ * e₁) = 1 := by
  let F₀ := quadExtField F d
  let T : F := Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F)
  let D : F := (δ.det : F)
  let s_Δ : F := (T ^ 2 - 4 * D) / 4
  have hs_neg (τ : InfinitePlace F) : realEmb τ s_Δ < 0 := by
    rw [show realEmb τ s_Δ = (realEmb τ T ^ 2 - 4 * realEmb τ D) / 4 by
      simp [s_Δ, map_div₀, map_sub, map_pow, map_mul, map_ofNat]]
    linarith [hδ τ]
  have hnsq_s : ¬ IsSquare s_Δ := fun ⟨t, ht⟩ ↦ by
    obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have h0 : 0 ≤ realEmb τ (t * t) := by rw [map_mul]; exact mul_self_nonneg _
    rw [← ht] at h0; linarith [hs_neg τ]
  obtain ⟨r_Ω, hr_Ω⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F New.Ω s_Δ) two_pos
  let K : IntermediateField F New.Ω := IntermediateField.adjoin F {r_Ω}
  let r_K : K := ⟨r_Ω, IntermediateField.subset_adjoin F {r_Ω} rfl⟩
  have hr_K_sq : r_K ^ 2 = algebraMap F K s_Δ := Subtype.ext (by simpa using hr_Ω)
  have hr_int : IsIntegral F r_Ω := ⟨X ^ 2 - C s_Δ, monic_X_pow_sub_C s_Δ two_ne_zero, by simp [hr_Ω]⟩
  let _ : NumberField K := NumberField.of_module_finite F K
  let _ : New.EmbeddedNumberField K := {}
  have hminK : minpoly F r_K = X ^ 2 - C s_Δ :=
    (minpoly.eq_of_irreducible_of_monic (irreducible_X_sq_sub_C_of_not_isSquare hnsq_s)
      (by simp [hr_K_sq]) (monic_X_pow_sub_C s_Δ two_ne_zero)).symm
  have hminΩ : minpoly F r_Ω = X ^ 2 - C s_Δ := by
    change minpoly F (algebraMap K New.Ω r_K) = _
    rw [minpoly.algebraMap_eq (algebraMap K New.Ω).injective r_K]; exact hminK
  have h2_K : Module.finrank F K = 2 := by
    have hfr : Module.finrank F K = (minpoly F r_Ω).natDegree := IntermediateField.adjoin.finrank hr_int
    rw [hfr, hminΩ]; compute_degree!
  let _ : Algebra.IsQuadraticExtension F K := ⟨h2_K⟩
  have _ : IsGalois F K := inferInstance
  let pbK := IntermediateField.adjoin.powerBasis hr_int
  have hdimK : pbK.dim = 2 := by rw [IntermediateField.adjoin.powerBasis_dim, hminΩ]; compute_degree!
  let fK := pbK.lift (-pbK.gen) (by
    rw [show pbK.gen = r_K from IntermediateField.adjoin.powerBasis_gen hr_int, hminK]
    simp only [aeval_sub, aeval_X_pow, even_two, Even.neg_pow, aeval_C]
    rw [hr_K_sq, sub_self])
  have hfK_sq : fK.comp fK = AlgHom.id F K := pbK.algHom_ext (by
    rw [AlgHom.comp_apply, pbK.lift_gen, map_neg, pbK.lift_gen, neg_neg, AlgHom.id_apply])
  let τ_K : K ≃ₐ[F] K := AlgEquiv.ofAlgHom fK fK hfK_sq hfK_sq
  have hτK_r : τ_K r_K = -r_K := by
    have hgen : r_K = pbK.gen := (IntermediateField.adjoin.powerBasis_gen hr_int).symm
    change fK r_K = -r_K; rw [hgen]; exact pbK.lift_gen _ _
  have hτK_ne : τ_K ≠ AlgEquiv.refl := fun h ↦ by
    have h1 : -r_K = r_K := by rw [← hτK_r, h]; rfl
    have hr0 : r_K = 0 := (mul_eq_zero.mp (by linear_combination -h1 : (2 : K) * r_K = 0)).resolve_left two_ne_zero
    exact hnsq_s ⟨0, (algebraMap F K).injective (by simpa [hr0] using hr_K_sq.symm)⟩
  let α_K : K := algebraMap F K (T / 2) + r_K
  have hα_quad : α_K ^ 2 - algebraMap F K T * α_K + algebraMap F K D = 0 := by
    dsimp only [α_K]
    linear_combination hr_K_sq + (by simp [map_div₀, map_sub, map_pow, map_mul, map_ofNat]; ring :
      (algebraMap F K (T / 2) + r_K) ^ 2 - algebraMap F K T * (algebraMap F K (T / 2) + r_K) + algebraMap F K D -
        (r_K ^ 2 - algebraMap F K ((T ^ 2 - 4 * D) / 4)) = 0)
  have hα_ne : α_K ≠ 0 := fun h0 ↦ δ.det.ne_zero ((algebraMap F K).injective (by simpa [h0, D] using hα_quad))
  let α_Ku : Kˣ := Units.mk0 α_K hα_ne
  have hnsq_dK : ¬ IsSquare (algebraMap F K (d : F)) :=
    not_isSquare_quadExt_nat F hd hσ hs_neg h2_K hr_K_sq
  let L : IntermediateField K New.Ω := IntermediateField.adjoin K {Rational.realQuadSqrt d}
  let r_L : L := ⟨Rational.realQuadSqrt d, IntermediateField.subset_adjoin K {Rational.realQuadSqrt d} rfl⟩
  have hr_L_sq : r_L ^ 2 = algebraMap F L (d : F) := Subtype.ext (by
    change (Rational.realQuadSqrt d) ^ 2 = algebraMap F New.Ω (d : F)
    simp [Rational.realQuadSqrt_sq])
  have hL_int : IsIntegral K (Rational.realQuadSqrt d) := ⟨X ^ 2 - C (algebraMap F K (d : F)),
    monic_X_pow_sub_C _ two_ne_zero, by simp [Rational.realQuadSqrt_sq]⟩
  let _ : NumberField L := NumberField.of_module_finite K L
  let _ : New.EmbeddedNumberField L := {}
  have hminL : minpoly K r_L = X ^ 2 - C (algebraMap F K (d : F)) :=
    (minpoly.eq_of_irreducible_of_monic (irreducible_X_sq_sub_C_of_not_isSquare hnsq_dK)
      (by simp only [aeval_sub, aeval_X_pow, aeval_C, hr_L_sq, ← IsScalarTower.algebraMap_apply F K L, sub_self])
      (monic_X_pow_sub_C _ two_ne_zero)).symm
  have hminLΩ : minpoly K (Rational.realQuadSqrt d) = X ^ 2 - C (algebraMap F K (d : F)) := by
    change minpoly K (algebraMap L New.Ω r_L) = _
    rw [minpoly.algebraMap_eq (algebraMap L New.Ω).injective r_L]; exact hminL
  have h2_KL : Module.finrank K L = 2 := by
    have hfr : Module.finrank K L = (minpoly K (Rational.realQuadSqrt d)).natDegree :=
      IntermediateField.adjoin.finrank hL_int
    rw [hfr, hminLΩ]; compute_degree!
  let _ : Algebra.IsQuadraticExtension K L := ⟨h2_KL⟩
  have _ : IsGalois K L := inferInstance
  let _ : IsCyclic Gal(L/K) := inferInstance
  let pbL := IntermediateField.adjoin.powerBasis hL_int
  have hdimL : pbL.dim = 2 := by rw [IntermediateField.adjoin.powerBasis_dim, hminLΩ]; compute_degree!
  let fL := pbL.lift (-pbL.gen) (by
    rw [show pbL.gen = r_L from IntermediateField.adjoin.powerBasis_gen hL_int, hminL]
    simp only [aeval_sub, aeval_X_pow, even_two, Even.neg_pow, aeval_C]
    rw [← IsScalarTower.algebraMap_apply F K L, hr_L_sq, sub_self])
  have hfL_sq : fL.comp fL = AlgHom.id K L := pbL.algHom_ext (by
    rw [AlgHom.comp_apply, pbL.lift_gen, map_neg, pbL.lift_gen, neg_neg, AlgHom.id_apply])
  let τ_L : L ≃ₐ[K] L := AlgEquiv.ofAlgHom fL fL hfL_sq hfL_sq
  have hτL_r : τ_L r_L = -r_L := by
    have hgen : r_L = pbL.gen := (IntermediateField.adjoin.powerBasis_gen hL_int).symm
    change fL r_L = -r_L; rw [hgen]; exact pbL.lift_gen _ _
  have hτL_ne : τ_L ≠ AlgEquiv.refl := fun h ↦ by
    have h1 : -r_L = r_L := by rw [← hτL_r, h]; rfl
    have hr0 : r_L = 0 := (mul_eq_zero.mp (by linear_combination -h1 : (2 : L) * r_L = 0)).resolve_left two_ne_zero
    have heq : algebraMap K L (algebraMap F K (d : F)) = 0 := by
      rw [← IsScalarTower.algebraMap_apply F K L, ← hr_L_sq, hr0, zero_pow two_ne_zero]
    have h0 : algebraMap F K (d : F) = 0 := (algebraMap K L).injective (heq.trans (map_zero _).symm)
    exact hnsq_dK ⟨0, h0.trans (mul_zero 0).symm⟩
  have hL_norm (c e : K) :
      Algebra.norm K (algebraMap K L c + algebraMap K L e * r_L) = c ^ 2 - algebraMap F K (d : F) * e ^ 2 := by
    have h1_ne : (1 : Gal(L/K)) ≠ τ_L := hτL_ne.symm
    have hcard : Fintype.card Gal(L/K) = 2 := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, h2_KL]
    have h_univ : ({(1 : Gal(L/K)), τ_L} : Finset Gal(L/K)) = Finset.univ :=
      Finset.eq_univ_of_card ({(1 : Gal(L/K)), τ_L} : Finset Gal(L/K)) (by rw [Finset.card_pair h1_ne, hcard])
    apply (algebraMap K L).injective
    rw [Algebra.norm_eq_prod_automorphisms, ← h_univ, Finset.prod_pair h1_ne]
    simp only [AlgEquiv.one_apply, map_add, map_mul, AlgEquiv.commutes, hτL_r, map_sub, map_pow]
    rw [← IsScalarTower.algebraMap_apply F K L, ← hr_L_sq]; ring
  have htc : IsTotallyComplex K := ⟨fun v ↦ InfinitePlace.not_isReal_iff_isComplex.mp fun hv ↦ by
    let τ : InfinitePlace F := InfinitePlace.mk (v.embedding.comp (algebraMap F K))
    have hvr : NumberField.ComplexEmbedding.IsReal v.embedding := InfinitePlace.isReal_iff.mp hv
    have hτr : NumberField.ComplexEmbedding.IsReal (v.embedding.comp (algebraMap F K)) :=
      NumberField.ComplexEmbedding.isReal_iff.mpr (by
        ext x; exact RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp hvr) (algebraMap F K x))
    have h1 := RingHom.congr_fun (InfinitePlace.embedding_mk_eq_of_isReal hτr) s_Δ
    rw [← InfinitePlace.embedding_of_isReal_apply (NumberField.IsTotallyReal.isReal τ) s_Δ] at h1
    have hre := congrArg Complex.re h1
    change realEmb τ s_Δ = (v.embedding (algebraMap F K s_Δ)).re at hre
    have hφr : (v.embedding r_K).im = 0 := Complex.conj_eq_iff_im.mp
      (RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp hvr) r_K)
    have hsq : 0 ≤ realEmb τ s_Δ := by
      rw [hre, ← hr_K_sq, map_pow, sq, Complex.mul_re, hφr, mul_zero, sub_zero]; exact mul_self_nonneg _
    linarith [hs_neg τ]⟩
  have h_pos : New.IsTotallyPositive α_Ku.val := New.Cohomology.isTotallyPositive_of_isTotallyComplex α_Ku.val
  have h_loc (u : New.FinPlace K) : algebraMap K (New.LocField u) α_Ku.val ∈
      closure (Set.range fun y : L ↦ algebraMap K (New.LocField u) (Algebra.norm K y)) := by
    by_cases hsq_du : IsSquare (algebraMap F (New.LocField u) (d : F))
    · obtain ⟨y, hy⟩ := hsq_du
      have hy0 : y ≠ 0 := fun h0 ↦ hd.ne_zero (Nat.cast_injective (R := New.LocField u) (by
        rw [← map_natCast (algebraMap F (New.LocField u)), hy, h0, mul_zero, Nat.cast_zero]))
      let αu : New.LocField u := algebraMap K (New.LocField u) α_Ku.val
      refine norm_mem_closure_range hL_norm u ((αu + 1) / 2) ((αu - 1) / (2 * y)) ?_
      rw [← IsScalarTower.algebraMap_apply F K (New.LocField u), hy]
      field_simp [hy0]; ring
    · obtain ⟨w, hw⟩ := exists_finPlace_above (E := F₀) (u.below F)
      let vw := w.below F
      have hnsq_dvw : ¬ IsSquare (algebraMap F (New.LocField vw) (d : F)) := fun ⟨y, hy⟩ ↦
        hsq_du ⟨New.locMap (algebraMap F K) hw.symm y, by
          rw [← map_mul, ← hy, New.locMap_algebraMap]; rfl⟩
      have hr0_sq : (quadExtSqrtMem F d) ^ 2 = algebraMap F F₀ (d : F) := by
        simpa using Subtype.ext (Rational.realQuadSqrt_sq d)
      have hσ_ne : quadExtGalAut F d ≠ AlgEquiv.refl := fun h ↦ by
        have h_id : quadExtGalAut F d (quadExtSqrtMem F d) = quadExtSqrtMem F d := h ▸ rfl
        have heq : quadExtSqrtMem F d = -quadExtSqrtMem F d := h_id.symm.trans hσ
        have hq0 : quadExtSqrtMem F d = 0 :=
          (mul_eq_zero.mp (by linear_combination heq : (2 : F₀) * quadExtSqrtMem F d = 0)).resolve_left two_ne_zero
        exact hd.ne_zero (Nat.cast_injective (R := F₀) (by
          rw [← map_natCast (algebraMap F F₀), ← hr0_sq, hq0, zero_pow two_ne_zero, Nat.cast_zero]))
      let _ : Algebra.IsQuadraticExtension F F₀ := ⟨h2⟩
      have _ : IsGalois F F₀ := inferInstance
      obtain ⟨hwσ, h2w⟩ := comap_eq_and_finrank_of_not_isSquare_loc F h2 (quadExtGalAut F d) hσ_ne
        hr0_sq w hnsq_dvw
      have hloc_w := hloc w hwσ
      by_cases hsq_sv : IsSquare (algebraMap F (New.LocField vw) s_Δ)
      · obtain ⟨r_v, hr_v⟩ := hsq_sv
        have hr_v_ne : r_v ≠ 0 := fun h0 ↦ hnsq_s ⟨0, (algebraMap F (New.LocField vw)).injective (by
          rw [hr_v, h0, mul_zero, map_mul, map_zero, mul_zero])⟩
        let lam₁ := algebraMap F (New.LocField vw) (T / 2) + r_v
        let lam₂ := algebraMap F (New.LocField vw) (T / 2) - r_v
        have hlam_ne : lam₁ ≠ lam₂ := fun h ↦ hr_v_ne ((mul_eq_zero.mp (by linear_combination h : 2 * r_v = 0)).resolve_left two_ne_zero)
        let δ_v := Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField vw)) δ
        have hs_vw : algebraMap F (New.LocField vw) s_Δ =
            ((algebraMap F (New.LocField vw) T) ^ 2 - 4 * algebraMap F (New.LocField vw) D) / 4 := by
          simp [s_Δ, map_div₀, map_sub, map_pow, map_mul, map_ofNat]
        have hT2 : algebraMap F (New.LocField vw) (T / 2) = algebraMap F (New.LocField vw) T / 2 := by
          simp [map_div₀, map_ofNat]
        have htr : δ_v.1.trace = algebraMap F (New.LocField vw) T := by
          simp [δ_v, T, Matrix.trace_fin_two]
        have hdet : (δ_v.det : New.LocField vw) = algebraMap F (New.LocField vw) D := by
          simp [δ_v, D, RingHom.map_det]
        have hr1 : lam₁ ^ 2 - δ_v.1.trace * lam₁ + (δ_v.det : New.LocField vw) = 0 := by
          rw [htr, hdet]; dsimp only [lam₁]; rw [hT2]
          calc (algebraMap F (New.LocField vw) T / 2 + r_v) ^ 2 -
                algebraMap F (New.LocField vw) T * (algebraMap F (New.LocField vw) T / 2 + r_v) +
                algebraMap F (New.LocField vw) D
              = r_v ^ 2 - ((algebraMap F (New.LocField vw) T) ^ 2 - 4 * algebraMap F (New.LocField vw) D) / 4 := by ring
            _ = 0 := by rw [← hs_vw, hr_v, ← sq, sub_self]
        have hr2 : lam₂ ^ 2 - δ_v.1.trace * lam₂ + (δ_v.det : New.LocField vw) = 0 := by
          rw [htr, hdet]; dsimp only [lam₂]; rw [hT2]
          calc (algebraMap F (New.LocField vw) T / 2 - r_v) ^ 2 -
                algebraMap F (New.LocField vw) T * (algebraMap F (New.LocField vw) T / 2 - r_v) +
                algebraMap F (New.LocField vw) D
              = r_v ^ 2 - ((algebraMap F (New.LocField vw) T) ^ 2 - 4 * algebraMap F (New.LocField vw) D) / 4 := by ring
            _ = 0 := by rw [← hs_vw, hr_v, ← sq, sub_self]
        obtain ⟨P, hP⟩ := exists_diag_conj_of_two_roots δ_v hlam_ne hr1 hr2
        let S₀ : GL (Fin 2) (New.LocField vw) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0]
          (by norm_num [Matrix.det_fin_two_of])
        have hS0_sq : S₀ * S₀ = 1 := Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [S₀, Matrix.mul_apply])
        have hS0_inv : S₀⁻¹ = S₀ := inv_eq_of_mul_eq_one_right hS0_sq
        have hP2 : ((P * S₀)⁻¹ * δ_v * (P * S₀)).1 = Matrix.diagonal ![lam₂, lam₁] := by
          rw [show (P * S₀)⁻¹ * δ_v * (P * S₀) = S₀⁻¹ * (P⁻¹ * δ_v * P) * S₀ by group, hS0_inv]
          change S₀.1 * (P⁻¹ * δ_v * P).1 * S₀.1 = _
          rw [hP]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [S₀, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
        have hlam_norm (l : New.LocField vw) (hl : localQuadCharVal F d w hwσ l = 1) :
            ∃ a b : New.LocField vw, l = a ^ 2 - algebraMap F (New.LocField vw) (d : F) * b ^ 2 := by
          by_cases hl0 : l = 0
          · subst hl0; simp [localQuadCharVal] at hl
          · simp only [localQuadCharVal, hl0, ↓reduceDIte] at hl
            exact locNorm_of_localQuadChar_eq_one F hd h2 hσ hwσ hl
        have hsq_u : (algebraMap K (New.LocField u) r_K) ^ 2 = (New.locMap (algebraMap F K) hw.symm r_v) ^ 2 := by
          rw [← map_pow, hr_K_sq, sq, ← map_mul, ← hr_v, New.locMap_algebraMap, IsScalarTower.algebraMap_apply F K]
        have h_push (l : New.LocField vw) (hl : localQuadCharVal F d w hwσ l = 1)
            (heq : New.locMap (algebraMap F K) hw.symm l = algebraMap K (New.LocField u) α_Ku.val) :
            algebraMap K (New.LocField u) α_Ku.val ∈
              closure (Set.range fun y : L ↦ algebraMap K (New.LocField u) (Algebra.norm K y)) := by
          obtain ⟨a, b, hab⟩ := hlam_norm l hl
          refine norm_mem_closure_range hL_norm u (New.locMap (algebraMap F K) hw.symm a)
            (New.locMap (algebraMap F K) hw.symm b) ?_
          rw [← New.locMap_algebraMap (algebraMap F K) (u := vw) (w := u) hw.symm (d : F),
            ← map_pow, ← map_pow, ← map_mul, ← map_sub, ← hab, heq]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_u with hr_eq | hr_eq
        · refine h_push lam₁ (hloc_w.2 P lam₁ lam₂ hlam_ne hP) ?_
          change New.locMap (algebraMap F K) hw.symm (algebraMap F (New.LocField vw) (T / 2) + r_v) = _
          rw [map_add, New.locMap_algebraMap, ← hr_eq]
          exact (map_add (algebraMap K (New.LocField u)) (algebraMap F K (T / 2)) r_K).symm
        · refine h_push lam₂ (hloc_w.2 (P * S₀) lam₂ lam₁ hlam_ne.symm hP2) ?_
          change New.locMap (algebraMap F K) hw.symm (algebraMap F (New.LocField vw) (T / 2) - r_v) = _
          have hr_eq' : -New.locMap (algebraMap F K) hw.symm r_v = algebraMap K (New.LocField u) r_K := by
            rw [hr_eq]
          rw [map_sub, New.locMap_algebraMap, sub_eq_add_neg, hr_eq']
          exact (map_add (algebraMap K (New.LocField u)) (algebraMap F K (T / 2)) r_K).symm
      · have hsq_sv' : ¬ IsSquare (algebraMap F (New.LocField (u.below F)) s_Δ) := fun h ↦
          hsq_sv (by change IsSquare (algebraMap F (New.LocField (w.below F)) s_Δ); rw [hw]; exact h)
        obtain ⟨_, h2u⟩ := comap_eq_and_finrank_of_not_isSquare_loc F h2_K τ_K hτK_ne hr_K_sq u hsq_sv'
        let ι_Ku := New.locMap (algebraMap F K) (u := u.below F) (w := u) rfl
        let _ : Algebra (New.LocField (u.below F)) (New.LocField u) := ι_Ku.toAlgebra
        have hα_nmem : algebraMap K (New.LocField u) α_Ku.val ∉
            Set.range (algebraMap (New.LocField (u.below F)) (New.LocField u)) := by
          rintro ⟨y, hy⟩
          exact hsq_sv' ⟨y - algebraMap F (New.LocField (u.below F)) (T / 2), by
            apply ι_Ku.injective
            have h1 : ι_Ku (y - algebraMap F (New.LocField (u.below F)) (T / 2)) = algebraMap K (New.LocField u) r_K := by
              rw [map_sub, show ι_Ku y = algebraMap K (New.LocField u) α_Ku.val from hy, New.locMap_algebraMap]
              change algebraMap K (New.LocField u) (algebraMap F K (T / 2) + r_K) -
                algebraMap K (New.LocField u) (algebraMap F K (T / 2)) = _
              rw [map_add]; ring
            rw [map_mul, h1, ← sq, ← map_pow, hr_K_sq, New.locMap_algebraMap,
              ← IsScalarTower.algebraMap_apply F K (New.LocField u) s_Δ]⟩
        have hα_loc_norm : Algebra.norm (New.LocField (u.below F)) (algebraMap K (New.LocField u) α_Ku.val) =
            algebraMap F (New.LocField (u.below F)) D := norm_quad_basis_eq h2u hα_nmem (by
          dsimp only [α_Ku, Units.val_mk0]
          change (algebraMap K (New.LocField u) α_K) ^ 2 -
            ι_Ku (algebraMap F (New.LocField (u.below F)) T) * algebraMap K (New.LocField u) α_K +
            ι_Ku (algebraMap F (New.LocField (u.below F)) D) = 0
          rw [New.locMap_algebraMap, New.locMap_algebraMap]
          simpa only [map_add, map_sub, map_mul, map_pow, map_zero] using
            congrArg (algebraMap K (New.LocField u)) hα_quad)
        obtain ⟨y_w, hy_w⟩ : ∃ y : (New.LocField w)ˣ,
            Units.map (New.locMap (algebraMap F F₀) rfl).toMonoidHom
              (Units.map (algebraMap F (New.LocField vw)).toMonoidHom δ.det) =
            y * Units.map (New.locMap (quadExtGalAut F d).toRingHom hwσ).toMonoidHom y := by
          by_contra! hnot
          have h1 := hloc_w.1; dsimp only [localQuadChar] at h1
          split_ifs at h1 with hex
          · rcases hex with ⟨y, hy⟩; exact hnot y hy
          · norm_num at h1
        exact localNorm_pullback_subcase2b F hd h2 hσ L rfl hw hwσ h2w δ y_w hy_w α_Ku hα_loc_norm
  obtain ⟨z, hz⟩ := New.hasse_norm α_Ku h_loc h_pos
  obtain ⟨pL, hpL_deg, hpL_eq⟩ := pbL.exists_eq_aeval z.1
  have hpL1 := eq_X_add_C_of_natDegree_le_one (Nat.lt_succ_iff.mp (hdimL ▸ hpL_deg))
  have hz_eq : z.1 = algebraMap K L (pL.coeff 0) + algebraMap K L (pL.coeff 1) * r_L := by
    have hgen : (pbL.gen : L) = r_L := IntermediateField.adjoin.powerBasis_gen hL_int
    rw [hpL1] at hpL_eq
    simpa only [map_add, map_mul, aeval_C, aeval_X, hgen, add_comm, mul_comm r_L] using hpL_eq
  have hexp (q : K) : ∃ a b : F, q = algebraMap F K a + algebraMap F K b * r_K := by
    obtain ⟨p, hp_deg, hp_eq⟩ := pbK.exists_eq_aeval q
    have hp1 := eq_X_add_C_of_natDegree_le_one (Nat.lt_succ_iff.mp (hdimK ▸ hp_deg))
    have hgen : (pbK.gen : K) = r_K := IntermediateField.adjoin.powerBasis_gen hr_int
    rw [hp1] at hp_eq
    exact ⟨p.coeff 0, p.coeff 1, by
      simpa only [map_add, map_mul, aeval_C, aeval_X, hgen, add_comm, mul_comm r_K] using hp_eq⟩
  obtain ⟨c₀, c₁, hc⟩ := hexp (pL.coeff 0)
  obtain ⟨e₀, e₁, he⟩ := hexp (pL.coeff 1)
  have hnorm_z : (pL.coeff 0) ^ 2 - algebraMap F K (d : F) * (pL.coeff 1) ^ 2 = α_K := by
    rw [← hL_norm, ← hz_eq]; exact congrArg Units.val hz
  have hcomb : algebraMap F K (c₀ ^ 2 + s_Δ * c₁ ^ 2 - d * (e₀ ^ 2 + s_Δ * e₁ ^ 2) - T / 2) +
      algebraMap F K (2 * c₀ * c₁ - d * (2 * e₀ * e₁) - 1) * r_K = 0 := by
    have hnorm' : (algebraMap F K c₀ + algebraMap F K c₁ * r_K) ^ 2 -
        algebraMap F K (d : F) * (algebraMap F K e₀ + algebraMap F K e₁ * r_K) ^ 2 =
        algebraMap F K (T / 2) + r_K := by
      rw [← hc, ← he]; exact hnorm_z
    rw [add_sq, mul_pow, add_sq, mul_pow, hr_K_sq] at hnorm'
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
    linear_combination hnorm'
  have hcoeff1 : 2 * c₀ * c₁ - (d : F) * (2 * e₀ * e₁) - 1 = 0 := by
    by_contra hne0
    have heq : r_K = algebraMap F K (-(c₀ ^ 2 + s_Δ * c₁ ^ 2 - d * (e₀ ^ 2 + s_Δ * e₁ ^ 2) - T / 2) /
        (2 * c₀ * c₁ - d * (2 * e₀ * e₁) - 1)) := by
      apply mul_left_cancel₀ ((_root_.map_ne_zero (algebraMap F K)).mpr hne0)
      rw [← map_mul, mul_div_cancel₀ _ hne0, map_neg]; linear_combination hcomb
    exact hnsq_s ⟨_, (algebraMap F K).injective (by rw [← hr_K_sq, heq, sq, map_mul])⟩
  have hcoeff0 : c₀ ^ 2 + s_Δ * c₁ ^ 2 - (d : F) * (e₀ ^ 2 + s_Δ * e₁ ^ 2) - T / 2 = 0 :=
    (algebraMap F K).injective (by
      simpa [hcoeff1] using hcomb)
  exact ⟨c₀, c₁, e₀, e₁, sub_eq_zero.mp hcoeff0, sub_eq_zero.mp hcoeff1⟩

end Lib.HilbertGalois
