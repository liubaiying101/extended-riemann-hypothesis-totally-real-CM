module

public import Lib.HilbertGalois.Carayol.CarayolSignedFrame
import Lib.ClassField.Global.NormTheorems
import Lib.HilbertGalois.Carayol.CarayolAdelicLatticeBase
import Lib.PadicComparison.Descent.TestCategory
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Hasse Norm Extraction for Hermitian Carayol Frames

Proves `exists_cmNorm_eq_quatNrd_beta`: for any Carayol signed frame `(β, x_ad)` with
`IsCarayolFrameFor β x_ad` and `IsCarayolPosBeta e₀ β`, Hasse's norm theorem yields `u₀ : Eˣ`
such that `u₀ * star u₀ = quatNrd β`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Submodule Lib.HilbertModularForms
open scoped Quaternion Matrix NumberField ComplexOrder

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section CMNormBeta

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma det_eq_trace_sub_trace_sq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M.det = (M.trace ^ 2 - (M * M).trace) / 2 := by
  simp only [Matrix.det_fin_two, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  ring

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma quatNrd_eq_trd {D : QuatAlg F} {E : Type} [Field E] [CharZero E] [Algebra F E]
    (x : carayolAlg D E) :
    quatNrd x = (quatTrd x ^ 2 - quatTrd (x * x)) / 2 := by
  rcases x with ⟨_, _, _, _⟩; simp [quatNrd, quatTrd]; field_simp; ring

private lemma splitQuatToMat_det {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (x : carayolAlg D (cmCompositum F d)) :
    (splitQuatToMat F d e₀ x).det = cmEmbAt F d τ₀ (quatNrd x) := by
  have h := splitQuatToMat_hom_and_trace d e₀
  rw [det_eq_trace_sub_trace_sq, ← h.2.2.1 x x, h.2.2.2 x, h.2.2.2 (x * x),
    quatNrd_eq_trd x, map_div₀, map_sub, map_pow, map_ofNat]

private lemma ramQuatToMat_det {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] {τ : InfinitePlace F} (hτ : τ ≠ τ₀)
    (x : carayolAlg D (cmCompositum F d)) :
    (ramQuatToMat F d τ x).det = cmEmbAt F d τ (quatNrd x) := by
  have h := ramQuatToMat_hom_and_trace d (hindef.2 τ hτ)
  rw [det_eq_trace_sub_trace_sq, ← h.2.2.1 x x, h.2.2.2 x, h.2.2.2 (x * x),
    quatNrd_eq_trd x, map_div₀, map_sub, map_pow, map_ofNat]

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
lemma posDef_det_re_pos {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosDef) : 0 < M.det.re := by
  have hv1 : (![0, 1] : Fin 2 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  have h11 : 0 < (M 1 1).re := by
    have hq := (Complex.lt_def.mp (hM.dotProduct_mulVec_pos hv1)).1
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hq
  have h11_im : (M 1 1).im = 0 := by
    have hEq := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ ↦ (N 1 1).im) hM.isHermitian.eq
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at hEq
    linarith
  have h11_re : M 1 1 = ((M 1 1).re : ℂ) := Complex.ext rfl h11_im
  have h11_ne : M 1 1 ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at h11; exact lt_irrefl 0 h11
  let v : Fin 2 → ℂ := ![M 1 1, -M 1 0]
  have hv_ne : v ≠ 0 := fun h ↦ h11_ne (congrFun h 0)
  have hpos := (Complex.lt_def.mp (hM.dotProduct_mulVec_pos hv_ne)).1
  have hcalc : star v ⬝ᵥ M *ᵥ v = ((M 1 1).re : ℂ) * M.det := by
    have h01 : star (M 1 0) = M 0 1 := by
      have hEq := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ ↦ N 0 1) hM.isHermitian.eq
      simpa [Matrix.conjTranspose_apply] using hEq
    simp only [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.det_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply]
    rw [show star (M 1 1) = ((M 1 1).re : ℂ) from Complex.ext (by simp) (by simp [h11_im]),
      star_neg, h01, h11_re]; ring
  rw [hcalc, Complex.re_ofReal_mul] at hpos
  exact pos_of_mul_pos_right hpos h11.le

lemma cmCompositum_norm_eq_mul_star (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (y : cmCompositum F d) :
    algebraMap F (cmCompositum F d) (Algebra.norm F y) = y * star y := by
  let E := cmCompositum F d
  have hd : d ≠ 0 := by have := Fact.out (p := d % 4 = 3); omega
  let a : F := cmRealPart d y; let b : F := cmImagPart d y
  have hsp := cmPart_spec d y
  have hsqrt0 : sqrtNegDGen F d ≠ 0 := fun h ↦ by
    have : (d : E) = 0 := neg_eq_zero.mp (by simpa [h] using (sqrtNegDGen_sq F d).symm)
    exact hd (Nat.cast_eq_zero.mp this)
  have hy_eq : y = algebraMap F E a + algebraMap F E b * sqrtNegDGen F d := by
    have h1 : (2 : E) * algebraMap F E a = y + star y := by
      have := congrArg ((2 : E) * ·) hsp.1
      simpa [a, mul_div_cancel₀ _ (two_ne_zero : (2 : E) ≠ 0)] using this
    have h2 : (2 * sqrtNegDGen F d) * algebraMap F E b = y - star y := by
      have := congrArg ((2 * sqrtNegDGen F d) * ·) hsp.2
      simpa [b, mul_div_cancel₀ _ (mul_ne_zero (two_ne_zero : (2 : E) ≠ 0) hsqrt0)] using this
    apply mul_left_cancel₀ (two_ne_zero : (2 : E) ≠ 0)
    calc (2 : E) * y = (y + star y) + (y - star y) := by ring
      _ = (2 : E) * algebraMap F E a + (2 * sqrtNegDGen F d) * algebraMap F E b := by rw [h1, h2]
      _ = (2 : E) * (algebraMap F E a + algebraMap F E b * sqrtNegDGen F d) := by ring
  have hstar_y : star y = algebraMap F E a - algebraMap F E b * sqrtNegDGen F d := by
    rw [hy_eq, star_add, star_mul', cmCompositum_star_algebraMap, cmCompositum_star_algebraMap,
      cmCompositum_star_sqrtNegDGen]; ring
  have hymul : y * star y = algebraMap F E (a ^ 2 + (d : F) * b ^ 2) := by
    rw [hstar_y, hy_eq, map_add, map_pow, map_mul, map_natCast, map_pow]
    linear_combination -(algebraMap F E b) ^ 2 * sqrtNegDGen_sq F d
  let v : Fin 2 → E := ![1, sqrtNegDGen F d]
  have hlin : LinearIndependent F v := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    have h0 : algebraMap F E (c 0) + algebraMap F E (c 1) * sqrtNegDGen F d = 0 := by
      simpa [v, Fin.sum_univ_two, Algebra.smul_def] using hc
    have hc1 : c 1 = 0 := by_contra fun hne ↦ by
      have hc1E : algebraMap F E (c 1) ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr hne
      have hgen : sqrtNegDGen F d = algebraMap F E (-c 0 / c 1) := by
        rw [map_div₀, map_neg]; exact eq_div_of_mul_eq hc1E (by linear_combination h0)
      have hsq : (algebraMap F E (-c 0 / c 1)) ^ 2 = -(d : E) := by rw [← hgen, sqrtNegDGen_sq]
      let τ : InfinitePlace F := InfinitePlace.mk (Classical.choice (inferInstance : Nonempty (F →+* ℂ)))
      have hre : (realEmb τ (-c 0 / c 1)) ^ 2 = -(d : ℝ) := by
        have h := congrArg (fun z : ℂ ↦ z.re) (congrArg (cmEmbAt F d τ) hsq)
        rw [map_pow, (cmEmbAt_spec d τ).1, ← Complex.ofReal_pow, Complex.ofReal_re, map_neg, map_natCast] at h
        simpa using h
      linarith [sq_nonneg (realEmb τ (-c 0 / c 1)), (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd) : (0 : ℝ) < d)]
    have hc0 : c 0 = 0 := (algebraMap F E).injective (by simpa [hc1] using h0)
    intro i; fin_cases i <;> assumption
  have htop : Submodule.span F (Set.range v) = ⊤ :=
    hlin.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, cmCompositum_finrank_eq_two F hd])
  let bas : Module.Basis (Fin 2) F E := Module.Basis.mk hlin htop.ge
  have hnorm : Algebra.norm F y = a ^ 2 + (d : F) * b ^ 2 := by
    rw [Algebra.norm_apply, ← LinearMap.det_toMatrix bas]
    let M : Matrix (Fin 2) (Fin 2) F := !![a, -((d : F) * b); b, a]
    have h0 : Algebra.lmul F E y (bas 0) = a • bas 0 + b • bas 1 := by
      change y * bas 0 = _
      simp only [bas, Module.Basis.coe_mk, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, Algebra.smul_def, hy_eq]
    have h1 : Algebra.lmul F E y (bas 1) = (-(d : F) * b) • bas 0 + a • bas 1 := by
      change y * bas 1 = _
      simp only [bas, Module.Basis.coe_mk, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Algebra.smul_def, mul_one, map_neg, map_mul, map_natCast]
      calc y * sqrtNegDGen F d
          = algebraMap F E a * sqrtNegDGen F d + algebraMap F E b * sqrtNegDGen F d ^ 2 := by rw [hy_eq]; ring
        _ = (-(d : E) * algebraMap F E b) + algebraMap F E a * sqrtNegDGen F d := by
          rw [sqrtNegDGen_sq]; ring
    have hmat : LinearMap.toMatrix bas bas (Algebra.lmul F E y) = M := by
      ext i j; rw [LinearMap.toMatrix_apply]
      fin_cases j
      · change bas.repr (Algebra.lmul F E y (bas 0)) i = M i 0
        rw [h0, map_add, map_smul, map_smul, bas.repr_self, bas.repr_self]
        fin_cases i <;> simp [M]
      · change bas.repr (Algebra.lmul F E y (bas 1)) i = M i 1
        rw [h1, map_add, map_smul, map_smul, bas.repr_self, bas.repr_self]
        fin_cases i <;> simp [M]
    rw [hmat]; simp [M, Matrix.det_fin_two]; ring
  rw [hnorm, hymul]

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma exists_finPlace_over_F (E : Type) [Field E] [NumberField E] [Algebra F E]
    (v : New.FinPlace F) : ∃ w : New.FinPlace E, w.below F = v := by
  let _ : Algebra.IsIntegral (𝓞 F) (𝓞 E) := .of_finite (𝓞 F) (𝓞 E)
  have hinj : Function.Injective (algebraMap (𝓞 F) (𝓞 E)) := fun x y hxy ↦
    Subtype.ext ((algebraMap F E).injective (by exact congrArg Subtype.val hxy))
  have hker : RingHom.ker (algebraMap (𝓞 F) (𝓞 E)) ≤ v.asIdeal := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le
  obtain ⟨P, hP_prime, hP_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain v.asIdeal hker
  have hP_ne : P ≠ ⊥ := fun h0 ↦ v.ne_bot <| by
    have h1 := hP_under; rw [h0, Ideal.under_bot] at h1; exact h1.symm
  exact ⟨⟨P, hP_prime, hP_ne⟩, IsDedekindDomain.HeightOneSpectrum.ext hP_under⟩

private lemma finPlace_q_mem_asIdeal {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) :
    (v.q : 𝓞 K) ∈ v.asIdeal := by
  have hfin : Finite (𝓞 K ⧸ v.asIdeal) :=
    Nat.finite_of_card_ne_zero (by rw [← Ideal.absNorm_eq_natCard]; exact v.q_ne_zero)
  let _ := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  change ((v.asIdeal.absNorm : ℕ) : 𝓞 K ⧸ v.asIdeal) = 0
  rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card, ← nsmul_one]
  exact card_nsmul_eq_zero

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma quatNrd_starAdelic {D : QuatAlg F} {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra F E] (hF : ∀ c : F, star (algebraMap F E c) = algebraMap F E c)
    (x : carayolAdelicAlg D E) :
    quatNrd (carayolStarAdelic x) = star (quatNrd x) := by
  rcases x with ⟨_, _, _, _⟩
  simp [quatNrd, carayolStarAdelic, hF D.a, hF D.b]

theorem exists_cmNorm_eq_quatNrd_beta {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    {β : (carayolAlg D (cmCompositum F d))ˣ} {x_ad : carayolAdelicUnits D (cmCompositum F d)}
    (hframe : IsCarayolFrameFor β x_ad) (hpos : IsCarayolPosBeta e₀ β) :
    ∃ u₀ : (cmCompositum F d)ˣ, u₀.val * star u₀.val = quatNrd β.val := by
  let E := cmCompositum F d
  have hd : d ≠ 0 := by have := Fact.out (p := d % 4 = 3); omega
  have _ : Algebra.IsQuadraticExtension F E := ⟨cmCompositum_finrank_eq_two F hd⟩
  have hn_ne : quatNrd β.val ≠ 0 := fun h0 ↦ by
    have h1 : quatNrd β.val * quatNrd (β⁻¹ : (carayolAlg D E)ˣ).val = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hn_star : star (quatNrd β.val) = quatNrd β.val := by
    have hst : quatNrd (carayolStar β.val) = star (quatNrd β.val) := by
      rcases β.val with ⟨_, _, _, _⟩
      simp [quatNrd, carayolStar, cmCompositum_star_algebraMap]
    rw [← hst, hframe.1]
  let nF : F := cmRealPart d (quatNrd β.val)
  have hnF_eq : algebraMap F E nF = quatNrd β.val := by
    have h := (cmPart_spec d (quatNrd β.val)).1
    rw [hn_star] at h; simpa [nF, two_mul] using h
  have hnF_ne : nF ≠ 0 := fun h0 ↦ hn_ne (by rw [← hnF_eq, h0, map_zero])
  let nF_u : Fˣ := Units.mk0 nF hnF_ne
  have hnF_pos : New.IsTotallyPositive nF := fun φ ↦ by
    let τ : InfinitePlace F := InfinitePlace.mk (Complex.ofRealHom.comp φ)
    have hτ_emb : realEmb τ nF = φ nF := Complex.ofReal_injective <| by
      have hreal : (realEmb τ nF : ℂ) = τ.embedding nF := by
        rw [realEmb, InfinitePlace.embedding_of_isReal_apply]
      rw [hreal]
      dsimp only [τ]
      rcases InfinitePlace.embedding_mk_eq (Complex.ofRealHom.comp φ) with hm | hm
      · exact congrFun (congrArg DFunLike.coe hm) nF
      · have hc := congrArg (starRingEnd ℂ) (congrFun (congrArg DFunLike.coe hm) nF)
        simp only [ComplexEmbedding.conjugate_coe_eq] at hc
        simpa using congrArg (starRingEnd ℂ) hc
    rw [← hτ_emb]
    have hcm : (cmEmbAt F d τ (quatNrd β.val)).re = realEmb τ nF := by
      rw [← hnF_eq, (cmEmbAt_spec d τ).1 nF]; simp
    rw [← hcm]
    by_cases hτ : τ = τ₀
    · subst hτ; obtain ⟨g₀, hg₀⟩ := hpos.1
      have hdet : (splitQuatToMat F d e₀ β.val).det = g₀.val.det * star g₀.val.det := by
        rw [hg₀, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
          show (-sympJ0C).det = 1 from by simp [sympJ0C, Matrix.det_fin_two],
          show sympJ0C.det = 1 from by simp [sympJ0C, Matrix.det_fin_two]]; ring
      have hg₀_ne : g₀.val.det ≠ 0 := fun h0 ↦ by
        have h1 : g₀.val.det * (g₀⁻¹ : GL (Fin 2) ℂ).val.det = 1 := by
          rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
        rw [h0, zero_mul] at h1; exact zero_ne_one h1
      rw [← splitQuatToMat_det d e₀ β.val, hdet]
      have hre : (g₀.val.det * star g₀.val.det).re = g₀.val.det.re ^ 2 + g₀.val.det.im ^ 2 := by
        simp [Complex.star_def, sq]
      rw [hre]
      by_cases hr : g₀.val.det.re = 0
      · have hi : g₀.val.det.im ≠ 0 := fun hi ↦ hg₀_ne (Complex.ext hr hi)
        positivity
      · positivity
    · rw [← ramQuatToMat_det hindef d hτ β.val]
      exact posDef_det_re_pos (hpos.2 τ hτ)
  obtain ⟨-, ε, hframe_eq⟩ := hframe
  let z_ad : New.𝔸f E := New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ) * quatNrd x_ad.val
  have hz_ad : algebraMap E (New.𝔸f E) (quatNrd β.val) = z_ad * star z_ad := by
    have hdiag : quatNrd (carayolDiagEmbE D E β.val) = algebraMap E (New.𝔸f E) (quatNrd β.val) := by
      dsimp only [E]; rcases β.val with ⟨_, _, _, _⟩; simp [quatNrd, carayolDiagEmbE, quatMap]
    have hε_star : star (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) =
        New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ) :=
      (New.denseRange_algebraMap_finAdele.eq
        (f := fun a : New.𝔸f ℚ ↦ star (New.finAdeleIncl ℚ E a))
        (g := New.finAdeleIncl ℚ E)
        fun q : ℚ ↦ by rw [New.adeleMap_algebraMap, New.star_algebraMap_finAdele]; simp) _
    have hx_star := quatNrd_starAdelic (cmCompositum_star_algebraMap F d) x_ad.val
    calc algebraMap E (New.𝔸f E) (quatNrd β.val)
        = quatNrd (carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) *
            (x_ad.val * carayolStarAdelic x_ad.val)) := by rw [← hdiag, hframe_eq]
      _ = New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ) ^ 2 *
            (quatNrd x_ad.val * star (quatNrd x_ad.val)) := by
        dsimp only [E]; rw [map_mul, map_mul, ← hx_star]; simp [carayolCMInclAdelic, quatNrd, sq]
      _ = z_ad * star z_ad := by simp only [z_ad, star_mul, hε_star]; ring
  have hloc (v : New.FinPlace F) :
      algebraMap F (New.LocField v) nF ∈ closure
        (Set.range fun y : E ↦ algebraMap F (New.LocField v) (Algebra.norm F y)) := by
    obtain ⟨w, hw⟩ := exists_finPlace_over_F E v
    obtain ⟨e, he0, he_pow⟩ := New.exists_v_locMap_eq_pow (algebraMap F E) hw
    have hvq : Valued.v ((v.q : ℕ) : New.LocField v) < 1 := by
      rw [← map_natCast (algebraMap F (New.LocField v)), ← map_natCast (algebraMap (𝓞 F) F),
        New.v_algebraMap_eq_intValuation]
      exact (IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem _ _).mpr
        (finPlace_q_mem_asIdeal v)
    rw [_root_.mem_closure_iff]
    intro U hU hxU
    have hpre : {z : New.LocField v | algebraMap F (New.LocField v) nF + z ∈ U} ∈ nhds (0 : New.LocField v) :=
      (continuous_const_add _).continuousAt.preimage_mem_nhds (by
        change {t : New.LocField v | t ∈ U} ∈ nhds (algebraMap F (New.LocField v) nF + 0)
        rw [add_zero]; exact hU.mem_nhds hxU)
    obtain ⟨γ, _, hγ_sub⟩ := (Valued.hasBasis_nhds_zero (New.LocField v) (WithZero (Multiplicative ℤ))).mem_iff.mp hpre
    let v_K : Valuation (New.LocField v) (WithZero (Multiplicative ℤ)) := Valued.v
    let emb := MonoidWithZeroHom.ValueGroup₀.embedding (f := (v_K : New.LocField v →*₀ WithZero (Multiplicative ℤ)))
    let g_u : (WithZero (Multiplicative ℤ))ˣ := Units.map emb.toMonoidHom γ
    have hq_ne : Valued.v ((v.q : ℕ) : New.LocField v) ≠ 0 := by
      rw [map_ne_zero]; exact Nat.cast_ne_zero.mpr v.q_ne_zero
    obtain ⟨gq, hgq⟩ := WithZero.ne_zero_iff_exists.mp hq_ne
    have hgq_neg : Multiplicative.toAdd gq ≤ -1 := by
      have h1 : (gq : WithZero (Multiplicative ℤ)) < (1 : WithZero (Multiplicative ℤ)) := hgq ▸ hvq
      rw [show (1 : WithZero (Multiplicative ℤ)) = ((1 : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) from rfl,
        WithZero.coe_lt_coe, ← ofAdd_zero, ← ofAdd_toAdd gq,
        Multiplicative.ofAdd_lt] at h1
      omega
    obtain ⟨gγ, hgγ⟩ := WithZero.ne_zero_iff_exists.mp g_u.ne_zero
    let k : ℕ := (Multiplicative.toAdd gγ).natAbs + 1
    let M : ℕ := v.q ^ k
    have hM_ne : M ≠ 0 := pow_ne_zero k v.q_ne_zero
    have hM_lt : Valued.v ((M : ℕ) : New.LocField v) < (g_u : WithZero (Multiplicative ℤ)) := by
      dsimp only [M]; rw [Nat.cast_pow, map_pow, ← hgq, ← hgγ]
      change ((gq ^ k : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) < (gγ : WithZero (Multiplicative ℤ))
      rw [WithZero.coe_lt_coe, ← ofAdd_toAdd gq, ← ofAdd_toAdd gγ, ← ofAdd_nsmul, Multiplicative.ofAdd_lt]
      simp only [nsmul_eq_mul]
      have hmul : (k : ℤ) * Multiplicative.toAdd gq ≤ -(k : ℤ) := by nlinarith
      have hk_abs : -(k : ℤ) < Multiplicative.toAdd gγ := by
        dsimp only [k]; push_cast; linarith [neg_abs_le (Multiplicative.toAdd gγ), Int.natCast_natAbs (Multiplicative.toAdd gγ)]
      exact hmul.trans_lt hk_abs
    let W0 : Set (New.𝔸f E) := {a | ∃ z ∈ New.Ô E, a = (M : New.𝔸f E) * z}
    have hW0 : W0 ∈ nhds (0 : New.𝔸f E) := New.mem_nhds_zero_finAdele_iff.mpr ⟨M, hM_ne, fun z hz ↦ ⟨z, hz, rfl⟩⟩
    let W : Set (New.𝔸f E) := {a | ∃ z ∈ New.Ô E, a - algebraMap E (New.𝔸f E) (quatNrd β.val) = (M : New.𝔸f E) * z}
    have hW : W ∈ nhds (algebraMap E (New.𝔸f E) (quatNrd β.val)) :=
      (continuous_sub_right _).tendsto' _ 0 (sub_self _) hW0
    have hcont : Continuous (fun u : New.𝔸f E ↦ u * star u) := continuous_id.mul continuous_star
    have hpre_W : (fun u : New.𝔸f E ↦ u * star u) ⁻¹' W ∈ nhds z_ad :=
      hcont.continuousAt.preimage_mem_nhds (by simpa [hz_ad] using hW)
    obtain ⟨_, hw'_in, y, rfl⟩ := _root_.mem_closure_iff.mp
      (New.denseRange_algebraMap_finAdele z_ad) _ isOpen_interior (mem_interior_iff_mem_nhds.mpr hpre_W)
    obtain ⟨z, hz_O, hz_eq⟩ := interior_subset hw'_in
    have hF_eq : algebraMap E (New.𝔸f E) (algebraMap F E (Algebra.norm F y - nF)) = (M : New.𝔸f E) * z := by
      dsimp only at hz_eq
      rw [map_sub, cmCompositum_norm_eq_mul_star d y, hnF_eq, map_sub, map_mul,
        ← New.star_algebraMap_finAdele]
      exact hz_eq
    have hev := congrArg (New.evalAt w) hF_eq
    have hloc_eq : New.evalAt w (algebraMap E (New.𝔸f E) (algebraMap F E (Algebra.norm F y - nF))) =
        New.locMap (algebraMap F E) hw (algebraMap F (New.LocField v) (Algebra.norm F y - nF)) := by
      rw [New.locMap_algebraMap]; rfl
    have hM_loc : New.evalAt w ((M : New.𝔸f E) * z) =
        New.locMap (algebraMap F E) hw ((M : ℕ) : New.LocField v) * New.evalAt w z := by
      rw [map_mul, map_natCast, map_natCast]
    rw [hloc_eq, hM_loc] at hev
    have hv_le : Valued.v (New.locMap (algebraMap F E) hw (algebraMap F (New.LocField v) (Algebra.norm F y - nF))) ≤
        Valued.v (New.locMap (algebraMap F E) hw ((M : ℕ) : New.LocField v)) := by
      rw [hev, map_mul]
      exact mul_le_of_le_one_right' (New.mem_Ô.mp hz_O w)
    rw [he_pow, he_pow] at hv_le
    have hv_diff : Valued.v (algebraMap F (New.LocField v) (Algebra.norm F y - nF)) ≤
        Valued.v ((M : ℕ) : New.LocField v) :=
      (pow_le_pow_iff_left₀ zero_le zero_le he0).mp hv_le
    have hv_lt : v_K.restrict (algebraMap F (New.LocField v) (Algebra.norm F y) - algebraMap F (New.LocField v) nF) < γ := by
      rw [Valuation.restrict_lt_iff_lt_embedding (v := v_K), ← map_sub]
      exact hv_diff.trans_lt (by simpa [g_u, emb] using hM_lt)
    refine ⟨algebraMap F (New.LocField v) (Algebra.norm F y), ?_, ⟨y, rfl⟩⟩
    have hm : algebraMap F (New.LocField v) nF +
        (algebraMap F (New.LocField v) (Algebra.norm F y) - algebraMap F (New.LocField v) nF) ∈ U :=
      hγ_sub hv_lt
    rwa [add_sub_cancel] at hm
  obtain ⟨u₀, hu₀⟩ := New.hasse_norm (K := F) (L := E) nF_u hloc hnF_pos
  refine ⟨u₀, ?_⟩
  rw [← cmCompositum_norm_eq_mul_star d u₀.val]
  have h1 : Algebra.norm F u₀.val = nF := congrArg Units.val hu₀
  rw [h1, hnF_eq]

end CMNormBeta

end Lib.HilbertGalois.Carayol
