module

public import Lib.HilbertGalois.Carayol.CarayolGoodLocalization
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Blocker B (Part 1): Lie-Determinant Algebraic Integer & Level-Localized Good Ring `R'`

Constructs the exact algebraic integer `carayolLieDet a ∈ 𝓞 E_d` whose complex image under
`cmEmbAt F d τ₀` equals `det_carayolCMAction` (`(Φ_{τ₀} a)^2 * (star (Φ_{τ₀} a))^2 *
∏_{τ ≠ τ₀} (star (Φ_τ a))^4`), proves the prime non-membership criterion (`carayolLieDet_notMem`),
and builds the Noetherian Dedekind level-localized ring `carayolLevelLocRing ≥ carayolGoodLocRing`
inverting `carayolLieDet α_lev` while preserving `w₀ ∣ u₀ ∣ ℓ` and every safe good split place.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField nonZeroDivisors Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section LieDet

private lemma cmEmbAt_comp_quadFieldToCompositum {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (τ : InfinitePlace F) (x : New.QuadField d) :
    cmEmbAt F d τ (quadFieldToCompositum F d x) = ((New.QuadField d).val x : ℂ) := by
  let pb := IntermediateField.adjoin.powerBasis (New.QuadField.isIntegral_I_mul_sqrt d)
  have hgen : quadFieldToCompositum F d pb.gen = sqrtNegDGen F d := by
    change (New.QuadField.embOfSqrt d (sqrtNegDGen_sq F d)) pb.gen = sqrtNegDGen F d
    exact pb.lift_gen _ _
  have halg : ((cmEmbAt F d τ).comp (quadFieldToCompositum F d).toRingHom).toRatAlgHom =
      (New.QuadField d).val :=
    pb.algHom_ext <| by
      change cmEmbAt F d τ (quadFieldToCompositum F d pb.gen) = Complex.I * (Real.sqrt d : ℂ)
      rw [hgen, (cmEmbAt_spec d τ).2.1]
  exact DFunLike.congr_fun halg x

private lemma quadFieldToCompositum_star {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (x : New.QuadField d) :
    star (quadFieldToCompositum F d x) = quadFieldToCompositum F d (star x) := by
  let τ : InfinitePlace F := Classical.arbitrary _
  apply (cmEmbAt F d τ).injective
  rw [(cmEmbAt_spec d τ).2.2, cmEmbAt_comp_quadFieldToCompositum,
    cmEmbAt_comp_quadFieldToCompositum]
  exact (New.QuadField.coe_star_eq_conj d x).symm

private lemma cmEmbAt_injective_on_infPlace {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] :
    Function.Injective (cmEmbAt F d) := by
  intro τ₁ τ₂ h
  apply InfinitePlace.ext; intro c
  have hc := congrArg (fun f : cmCompositum F d →+* ℂ ↦ f (algebraMap F (cmCompositum F d) c)) h
  rw [(cmEmbAt_spec d τ₁).1, (cmEmbAt_spec d τ₂).1] at hc
  have h1 := InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ₁) c
  have h2 := InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ₂) c
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq, ← h1, ← h2]
  exact congrArg (‖·‖) hc

omit [Algebra F New.Ω] in
private lemma card_infinitePlace_eq_finrank_totallyReal :
    Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
  have hc0 : NumberField.InfinitePlace.nrComplexPlaces F = 0 :=
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero F
  have hr : NumberField.InfinitePlace.nrRealPlaces F = Fintype.card (InfinitePlace F) := by
    rw [NumberField.InfinitePlace.nrRealPlaces]
    exact Fintype.card_of_subtype _ fun w ↦ by simp [IsTotallyReal.isReal w]
  omega

private lemma finrank_cmCompositum_over_quad {d : ℕ} [Fact (d % 4 = 3)] :
    letI : Algebra (New.QuadField d) (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
    Module.finrank (New.QuadField d) (cmCompositum F d) = Fintype.card (InfinitePlace F) := by
  let _ : Algebra (New.QuadField d) (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
  have _ : IsScalarTower ℚ (New.QuadField d) (cmCompositum F d) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ ((quadFieldToCompositum F d).commutes q).symm
  have _ : Module.Free (New.QuadField d) (cmCompositum F d) := Module.Free.of_divisionRing _ _
  have h_mul := Module.finrank_mul_finrank ℚ (New.QuadField d) (cmCompositum F d)
  have hq2 : Module.finrank ℚ (New.QuadField d) = 2 := New.QuadField.finrank_eq_two d
  have hE : Module.finrank ℚ (cmCompositum F d) = 2 * Module.finrank ℚ F :=
    cmCompositum_finrank_rat F d
  have hcard : Fintype.card (InfinitePlace F) = Module.finrank ℚ F :=
    card_infinitePlace_eq_finrank_totallyReal
  rw [hq2, hE] at h_mul; omega

private lemma algHom_quad_complex_eq_range_cmEmbAt {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] :
    letI : Algebra (New.QuadField d) (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
    letI : Algebra (New.QuadField d) ℂ := (New.QuadField d).val.toRingHom.toAlgebra
    let f : InfinitePlace F → (cmCompositum F d →ₐ[New.QuadField d] ℂ) :=
      fun τ ↦ { toRingHom := cmEmbAt F d τ, commutes' := cmEmbAt_comp_quadFieldToCompositum τ }
    Function.Bijective f := by
  let _ : Algebra (New.QuadField d) (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
  let _ : Algebra (New.QuadField d) ℂ := (New.QuadField d).val.toRingHom.toAlgebra
  let f : InfinitePlace F → (cmCompositum F d →ₐ[New.QuadField d] ℂ) :=
    fun τ ↦ { toRingHom := cmEmbAt F d τ, commutes' := cmEmbAt_comp_quadFieldToCompositum τ }
  have hinj : Function.Injective f := fun τ₁ τ₂ h ↦
    cmEmbAt_injective_on_infPlace (congrArg AlgHom.toRingHom h)
  have hcard : Fintype.card (cmCompositum F d →ₐ[New.QuadField d] ℂ) =
      Fintype.card (InfinitePlace F) := by
    rw [AlgHom.card (New.QuadField d) (cmCompositum F d) ℂ, finrank_cmCompositum_over_quad]
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard.symm⟩

/-- For `a ∈ 𝓞 E_d`, `N_{E_d / ℚ(√-d)}(star a)` as an element of `E_d`. -/
def carayolRelNormStar {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (a : 𝓞 (cmCompositum F d)) : cmCompositum F d :=
  letI : Algebra (New.QuadField d) (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
  quadFieldToCompositum F d
    (Algebra.norm (New.QuadField d) ((star a : 𝓞 (cmCompositum F d)) : cmCompositum F d))

private lemma cmEmbAt_carayolRelNormStar {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (τ₀ : InfinitePlace F) (a : 𝓞 (cmCompositum F d)) :
    cmEmbAt F d τ₀ (carayolRelNormStar (F := F) a) =
      ∏ τ : InfinitePlace F, star (cmEmbAt F d τ (a : cmCompositum F d)) := by
  let _ : Algebra (New.QuadField d) (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
  let _ : Algebra (New.QuadField d) ℂ := (New.QuadField d).val.toRingHom.toAlgebra
  have h_eq : cmEmbAt F d τ₀ (carayolRelNormStar (F := F) a) =
      algebraMap (New.QuadField d) ℂ
        (Algebra.norm (New.QuadField d) ((star a : 𝓞 (cmCompositum F d)) : cmCompositum F d)) :=
    cmEmbAt_comp_quadFieldToCompositum τ₀ _
  rw [h_eq, Algebra.norm_eq_prod_embeddings (New.QuadField d) ℂ]
  let f : InfinitePlace F → (cmCompositum F d →ₐ[New.QuadField d] ℂ) :=
    fun τ ↦ { toRingHom := cmEmbAt F d τ, commutes' := cmEmbAt_comp_quadFieldToCompositum τ }
  rw [← (Equiv.ofBijective f algHom_quad_complex_eq_range_cmEmbAt).prod_comp]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  change cmEmbAt F d τ (star (a : cmCompositum F d)) = _
  exact (cmEmbAt_spec d τ).2.2 (a : cmCompositum F d)

/-- Complementary relative norm `N_{E_d / ℚ(√-d)}(star a) / star a ∈ 𝓞 E_d`. -/
def carayolRelNormStarDiv {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (a : 𝓞 (cmCompositum F d)) : 𝓞 (cmCompositum F d) :=
  let E := cmCompositum F d
  let x : E := (star a : 𝓞 E)
  let y : E := if x = 0 then 0 else carayolRelNormStar (F := F) a / x
  ⟨y, by
    by_cases hx : x = 0
    · simp [y, hx]
    · dsimp only [y]; simp only [hx, ↓reduceIte]
      let τ₀ : InfinitePlace F := Classical.arbitrary _
      have hinj : Function.Injective (cmEmbAt F d τ₀) := RingHom.injective _
      have hy_emb : cmEmbAt F d τ₀ (carayolRelNormStar (F := F) a / x) =
          ∏ τ ∈ Finset.univ.erase τ₀, star (cmEmbAt F d τ (a : E)) := by
        rw [map_div₀, cmEmbAt_carayolRelNormStar τ₀ a,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)]
        have hst : cmEmbAt F d τ₀ x = star (cmEmbAt F d τ₀ (a : E)) :=
          (cmEmbAt_spec d τ₀).2.2 (a : E)
        have hne : star (cmEmbAt F d τ₀ (a : E)) ≠ 0 := by
          rw [← hst]; exact (map_ne_zero_iff _ hinj).mpr hx
        rw [hst, mul_div_cancel_left₀ _ hne]
      have hint_ℂ : IsIntegral ℤ (cmEmbAt F d τ₀ (carayolRelNormStar (F := F) a / x)) := by
        rw [hy_emb]
        refine IsIntegral.prod _ fun τ _ ↦ ?_
        rw [← (cmEmbAt_spec d τ).2.2 (a : E)]
        exact (RingOfIntegers.isIntegral_coe (star a)).map (cmEmbAt F d τ).toIntAlgHom
      exact (isIntegral_algHom_iff (cmEmbAt F d τ₀).toIntAlgHom hinj).mp hint_ℂ⟩

/-- Exact algebraic integer `carayolLieDet a ∈ 𝓞 E_d` computing `det(a | Lie(A))`. -/
def carayolLieDet {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (a : 𝓞 (cmCompositum F d)) : 𝓞 (cmCompositum F d) :=
  a ^ 2 * (star a) ^ 2 * (carayolRelNormStarDiv (F := F) a) ^ 4

/-- `cmEmbAt F d τ₀ (carayolLieDet a)` matches `det_carayolCMAction` literally. -/
theorem cmEmbAt_carayolLieDet {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (τ₀ : InfinitePlace F) (a : 𝓞 (cmCompositum F d)) :
    cmEmbAt F d τ₀ (carayolLieDet (F := F) a : cmCompositum F d) =
      (cmEmbAt F d τ₀ (a : cmCompositum F d)) ^ 2 *
        (star (cmEmbAt F d τ₀ (a : cmCompositum F d))) ^ 2 *
        ∏ τ ∈ Finset.univ.erase τ₀, (star (cmEmbAt F d τ (a : cmCompositum F d))) ^ 4 := by
  let E := cmCompositum F d
  by_cases ha : a = 0
  · subst ha; simp [carayolLieDet]
  · have hx_ne : ((star a : 𝓞 E) : E) ≠ 0 := by
      intro h0
      have hst : (star a : 𝓞 E) = 0 := Subtype.ext h0
      exact ha (by simpa using congrArg star hst)
    have hdiv : cmEmbAt F d τ₀ (carayolRelNormStarDiv (F := F) a : E) =
        ∏ τ ∈ Finset.univ.erase τ₀, star (cmEmbAt F d τ (a : E)) := by
      change cmEmbAt F d τ₀ (if ((star a : 𝓞 E) : E) = 0 then 0
        else carayolRelNormStar (F := F) a / ((star a : 𝓞 E) : E)) = _
      simp only [hx_ne, ↓reduceIte]
      rw [map_div₀, cmEmbAt_carayolRelNormStar τ₀ a,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)]
      have hst : cmEmbAt F d τ₀ ((star a : 𝓞 E) : E) = star (cmEmbAt F d τ₀ (a : E)) :=
        (cmEmbAt_spec d τ₀).2.2 (a : E)
      have hne : star (cmEmbAt F d τ₀ (a : E)) ≠ 0 := by
        rw [← hst]; exact (map_ne_zero_iff _ (cmEmbAt F d τ₀).injective).mpr hx_ne
      rw [hst, mul_div_cancel_left₀ _ hne]
    simp only [carayolLieDet, map_mul, map_pow, hdiv, Finset.prod_pow]
    rw [show cmEmbAt F d τ₀ ((star a : 𝓞 E) : E) = star (cmEmbAt F d τ₀ (a : E)) from
      (cmEmbAt_spec d τ₀).2.2 (a : E)]

/-- **Lie-determinant non-vanishing at `w`**: if `a ∉ w.asIdeal` and `a ∉ w'.asIdeal` for every
prime `w'` of `E_d` lying over `star (w.below (QuadField d))`, then `carayolLieDet a ∉ w.asIdeal`. -/
theorem carayolLieDet_notMem {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {a : 𝓞 (cmCompositum F d)} {w : New.FinPlace (cmCompositum F d)}
    (haw : a ∉ w.asIdeal)
    (ha_star : ∀ w' : New.FinPlace (cmCompositum F d),
      letI : Algebra (New.QuadField d) (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
      w'.below (New.QuadField d) = star (w.below (New.QuadField d)) → a ∉ w'.asIdeal) :
    carayolLieDet (F := F) a ∉ w.asIdeal := by
  let E := cmCompositum F d
  let _ : Algebra (New.QuadField d) E := (quadFieldToCompositum F d).toAlgebra
  have hst_not : star a ∉ w.asIdeal := fun hmem ↦ by
    have hbel : (star w).below (New.QuadField d) = star (w.below (New.QuadField d)) := by
      ext x
      change algebraMap (𝓞 (New.QuadField d)) (𝓞 E) x ∈ (star w).asIdeal ↔
        algebraMap (𝓞 (New.QuadField d)) (𝓞 E) (star x) ∈ w.asIdeal
      rw [New.mem_star_place]
      have hst : star (algebraMap (𝓞 (New.QuadField d)) (𝓞 E) x) =
          algebraMap (𝓞 (New.QuadField d)) (𝓞 E) (star x) :=
        Subtype.ext (quadFieldToCompositum_star (F := F) (x : New.QuadField d))
      rw [hst]
    exact ha_star (star w) hbel (New.mem_star_place.mpr hmem)
  have hdiv_not : carayolRelNormStarDiv (F := F) a ∉ w.asIdeal := fun hmem ↦ by
    have ha_ne : a ≠ 0 := fun h0 ↦ haw (h0 ▸ w.asIdeal.zero_mem)
    have hx_ne : ((star a : 𝓞 E) : E) ≠ 0 := fun h0 ↦ by
      have hst : (star a : 𝓞 E) = 0 := Subtype.ext h0
      exact ha_ne (by simpa using congrArg star hst)
    have hprod_eq : (star a : E) * (carayolRelNormStarDiv (F := F) a : E) =
        carayolRelNormStar (F := F) a := by
      change ((star a : 𝓞 E) : E) * (if ((star a : 𝓞 E) : E) = 0 then 0
        else carayolRelNormStar (F := F) a / ((star a : 𝓞 E) : E)) = _
      simp only [hx_ne, ↓reduceIte]
      exact mul_div_cancel₀ _ hx_ne
    let A : New.ClosurePlace := New.placeOver w
    have hAw : New.IsPlaceOver A w := w.isPlaceOver_placeOver
    have hval_lt : A.valuation (algebraMap E New.Ω (carayolRelNormStar (F := F) a)) < 1 := by
      rw [← hprod_eq, map_mul, map_mul]
      have h1 : A.valuation (algebraMap E New.Ω ((star a : 𝓞 E) : E)) ≤ 1 :=
        A.valuation_le_one ⟨_, New.Cohomology.algebraMap_ringOfIntegers_mem A (star a)⟩
      have h2 : A.valuation (algebraMap E New.Ω (carayolRelNormStarDiv (F := F) a : E)) < 1 :=
        (hAw _).mpr hmem
      calc A.valuation (algebraMap E New.Ω ((star a : 𝓞 E) : E)) *
              A.valuation (algebraMap E New.Ω (carayolRelNormStarDiv (F := F) a : E))
          ≤ 1 * A.valuation (algebraMap E New.Ω (carayolRelNormStarDiv (F := F) a : E)) :=
            mul_le_mul' h1 le_rfl
        _ = A.valuation (algebraMap E New.Ω (carayolRelNormStarDiv (F := F) a : E)) := one_mul _
        _ < 1 := h2
    let _ : Algebra (New.QuadField d) New.Ω :=
      ((algebraMap E New.Ω).comp (quadFieldToCompositum F d).toRingHom).toAlgebra
    have _ : IsScalarTower (New.QuadField d) E New.Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    have hnorm_eq : algebraMap E New.Ω (carayolRelNormStar (F := F) a) =
        ∏ σ : E →ₐ[New.QuadField d] New.Ω, σ ((star a : 𝓞 E) : E) := by
      change algebraMap (New.QuadField d) New.Ω
        (Algebra.norm (New.QuadField d) ((star a : 𝓞 E) : E)) = _
      exact Algebra.norm_eq_prod_embeddings (New.QuadField d) New.Ω _
    rw [hnorm_eq, map_prod] at hval_lt
    have h_ex : ∃ σ : E →ₐ[New.QuadField d] New.Ω, A.valuation (σ ((star a : 𝓞 E) : E)) < 1 := by
      by_contra hall; push Not at hall
      have hge : 1 ≤ ∏ σ : E →ₐ[New.QuadField d] New.Ω, A.valuation (σ ((star a : 𝓞 E) : E)) :=
        Finset.one_le_prod fun σ _ ↦ hall σ
      exact not_lt_of_ge hge hval_lt
    obtain ⟨σ, hσ_lt⟩ := h_ex
    have hσ_mem : ∀ x : 𝓞 E, σ (x : E) ∈ A := fun x ↦
      Subring.isIntegrallyClosedIn_iff.mp inferInstance
        ((RingOfIntegers.isIntegral_coe x).map σ.toRingHom.toIntAlgHom).tower_top
    let φσ : 𝓞 E →+* A := RingHom.codRestrict (σ.toRingHom.comp (algebraMap (𝓞 E) E)) A hσ_mem
    have hI_prime : (Ideal.comap φσ (IsLocalRing.maximalIdeal A)).IsPrime := .comap _
    have hI_ne_bot : Ideal.comap φσ (IsLocalRing.maximalIdeal A) ≠ ⊥ := fun hbot ↦ by
      have h_in : star a ∈ Ideal.comap φσ (IsLocalRing.maximalIdeal A) :=
        (A.valuation_lt_one_iff ⟨σ ((star a : 𝓞 E) : E), hσ_mem (star a)⟩).mpr hσ_lt
      rw [hbot, Ideal.mem_bot] at h_in
      exact hx_ne (congrArg Subtype.val h_in)
    let w₁ : New.FinPlace E := ⟨Ideal.comap φσ (IsLocalRing.maximalIdeal A), hI_prime, hI_ne_bot⟩
    have hw₁_bel : w₁.below (New.QuadField d) = w.below (New.QuadField d) := by
      ext x
      have hmem1 : algebraMap (𝓞 (New.QuadField d)) (𝓞 E) x ∈ w₁.asIdeal ↔
          A.valuation (σ (quadFieldToCompositum F d (x : New.QuadField d))) < 1 :=
        A.valuation_lt_one_iff ⟨_, hσ_mem (algebraMap (𝓞 (New.QuadField d)) (𝓞 E) x)⟩
      have hcomm : σ (quadFieldToCompositum F d (x : New.QuadField d)) =
          algebraMap E New.Ω (quadFieldToCompositum F d (x : New.QuadField d)) := σ.commutes _
      change algebraMap (𝓞 (New.QuadField d)) (𝓞 E) x ∈ w₁.asIdeal ↔
        algebraMap (𝓞 (New.QuadField d)) (𝓞 E) x ∈ w.asIdeal
      rw [hmem1, hcomm]
      exact hAw (algebraMap (𝓞 (New.QuadField d)) (𝓞 E) x)
    have hstar_w₁_bel : (star w₁).below (New.QuadField d) = star (w.below (New.QuadField d)) := by
      ext x
      change algebraMap (𝓞 (New.QuadField d)) (𝓞 E) x ∈ (star w₁).asIdeal ↔
        algebraMap (𝓞 (New.QuadField d)) (𝓞 E) (star x) ∈ w.asIdeal
      rw [New.mem_star_place]
      have hst : star (algebraMap (𝓞 (New.QuadField d)) (𝓞 E) x) =
          algebraMap (𝓞 (New.QuadField d)) (𝓞 E) (star x) :=
        Subtype.ext (quadFieldToCompositum_star (F := F) (x : New.QuadField d))
      rw [hst]
      exact iff_of_eq (congrArg (star x ∈ ·) (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hw₁_bel))
    have ha_in : a ∈ (star w₁).asIdeal := by
      rw [New.mem_star_place]
      exact (A.valuation_lt_one_iff ⟨σ ((star a : 𝓞 E) : E), hσ_mem (star a)⟩).mpr hσ_lt
    exact ha_star (star w₁) hstar_w₁_bel ha_in
  refine w.isPrime.mul_notMem (w.isPrime.mul_notMem ?_ ?_) ?_
  · exact fun h ↦ haw (w.isPrime.mem_of_pow_mem 2 h)
  · exact fun h ↦ hst_not (w.isPrime.mem_of_pow_mem 2 h)
  · exact fun h ↦ hdiv_not (w.isPrime.mem_of_pow_mem 4 h)

end LieDet

section LevelLocRing

/-- Submonoid of `𝓞 E_d` inverting integers outside good places where `carayolLieDet α_lev` is a unit. -/
def carayolLevelSubmonoid (D : QuatAlg F) (d : ℕ) [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (S_bad : Finset (New.FinPlace F)) (r N_T : ℕ)
    (α_lev : 𝓞 (cmCompositum F d)) : Submonoid (𝓞 (cmCompositum F d)) :=
  ⨅ (w : New.FinPlace (cmCompositum F d))
    (_ : CarayolGoodPlace D d S_bad r N_T w ∧ carayolLieDet (F := F) α_lev ∉ w.asIdeal),
    w.asIdeal.primeCompl

lemma carayolGoodSubmonoid_le_level {D : QuatAlg F} {d : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ}
    (α_lev : 𝓞 (cmCompositum F d)) :
    carayolGoodSubmonoid D d S_bad r N_T ≤ carayolLevelSubmonoid D d S_bad r N_T α_lev :=
  le_iInf₂ fun w hw ↦ iInf₂_le w hw.1

lemma carayolLieDet_mem_levelSubmonoid {D : QuatAlg F} {d : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ}
    (α_lev : 𝓞 (cmCompositum F d)) :
    carayolLieDet (F := F) α_lev ∈ carayolLevelSubmonoid D d S_bad r N_T α_lev := by
  simp only [carayolLevelSubmonoid, Submonoid.mem_iInf, Ideal.mem_primeCompl_iff]
  exact fun _ hw ↦ hw.2

lemma carayolLevelSubmonoid_le_nzd {D : QuatAlg F} {d : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ}
    {α_lev : 𝓞 (cmCompositum F d)}
    (hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w ∧ carayolLieDet (F := F) α_lev ∉ w.asIdeal) :
    carayolLevelSubmonoid D d S_bad r N_T α_lev ≤ nonZeroDivisors (𝓞 (cmCompositum F d)) := by
  obtain ⟨w, hw'⟩ := hw
  exact (iInf₂_le w hw').trans w.asIdeal.primeCompl_le_nonZeroDivisors

/-- Level-localized Noetherian Dedekind ring `R' ⊆ E_d` extending `carayolGoodLocRing` and
inverting `carayolLieDet α_lev`. -/
def carayolLevelLocRing (D : QuatAlg F) (d : ℕ) [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (S_bad : Finset (New.FinPlace F)) (r N_T : ℕ)
    (α_lev : 𝓞 (cmCompositum F d))
    (hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w ∧ carayolLieDet (F := F) α_lev ∉ w.asIdeal) :
    Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d) :=
  Localization.subalgebra (cmCompositum F d) (carayolLevelSubmonoid D d S_bad r N_T α_lev)
    (carayolLevelSubmonoid_le_nzd hw)

lemma carayolGoodLocRing_le_levelLocRing {D : QuatAlg F} {d : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ}
    {α_lev : 𝓞 (cmCompositum F d)}
    (hw_lev : ∃ w, CarayolGoodPlace D d S_bad r N_T w ∧ carayolLieDet (F := F) α_lev ∉ w.asIdeal)
    (hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w) :
    carayolGoodLocRing D d S_bad r N_T hw ≤ carayolLevelLocRing D d S_bad r N_T α_lev hw_lev := by
  intro x hx
  have : IsLocalization (carayolGoodSubmonoid D d S_bad r N_T)
      (carayolGoodLocRing D d S_bad r N_T hw) :=
    Localization.subalgebra.isLocalization_subalgebra _ _ _
  have : IsLocalization (carayolLevelSubmonoid D d S_bad r N_T α_lev)
      (carayolLevelLocRing D d S_bad r N_T α_lev hw_lev) :=
    Localization.subalgebra.isLocalization_subalgebra _ _ _
  obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.surj (carayolGoodSubmonoid D d S_bad r N_T)
    (⟨x, hx⟩ : carayolGoodLocRing D d S_bad r N_T hw)
  have hcs_E : x * (s.1 : cmCompositum F d) = (c : cmCompositum F d) := congrArg Subtype.val hcs
  have hs_mem : (s.1 : 𝓞 (cmCompositum F d)) ∈ carayolLevelSubmonoid D d S_bad r N_T α_lev :=
    carayolGoodSubmonoid_le_level α_lev s.2
  have hs_ne : (s.1 : cmCompositum F d) ≠ 0 := by
    have h0 : s.1 ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨s.1, carayolLevelSubmonoid_le_nzd hw_lev hs_mem⟩
    exact_mod_cast h0
  let y : carayolLevelLocRing D d S_bad r N_T α_lev hw_lev :=
    IsLocalization.mk' (carayolLevelLocRing D d S_bad r N_T α_lev hw_lev) c ⟨s.1, hs_mem⟩
  have hy : y.1 * (s.1 : cmCompositum F d) = (c : cmCompositum F d) :=
    congrArg Subtype.val (IsLocalization.mk'_spec (carayolLevelLocRing D d S_bad r N_T α_lev hw_lev) c ⟨s.1, hs_mem⟩)
  have hxy : x = y.1 := mul_right_cancel₀ hs_ne (hcs_E.trans hy.symm)
  exact hxy ▸ y.2

theorem carayolLevelLocRing_properties {D : QuatAlg F} {d : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ}
    {α_lev : 𝓞 (cmCompositum F d)}
    (hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w ∧ carayolLieDet (F := F) α_lev ∉ w.asIdeal) :
    let R' := carayolLevelLocRing D d S_bad r N_T α_lev hw
    IsNoetherianRing R' ∧ IsIntegrallyClosed R' ∧ IsDedekindDomain R' ∧
      IsUnit (algebraMap (𝓞 (cmCompositum F d)) R' (carayolLieDet (F := F) α_lev)) ∧
      (∀ w : New.FinPlace (cmCompositum F d),
        CarayolGoodPlace D d S_bad r N_T w → carayolLieDet (F := F) α_lev ∉ w.asIdeal →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A w →
          ∀ x : R', algebraMap R' New.Ω x ∈ A) := by
  intro R'
  let M' := carayolLevelSubmonoid D d S_bad r N_T α_lev
  have hM'_nzd : M' ≤ nonZeroDivisors (𝓞 (cmCompositum F d)) := carayolLevelSubmonoid_le_nzd hw
  have : IsLocalization M' R' := Localization.subalgebra.isLocalization_subalgebra _ _ _
  have hDed : IsDedekindDomain R' := IsLocalization.isDedekindDomain (𝓞 (cmCompositum F d)) hM'_nzd R'
  exact ⟨IsLocalization.isNoetherianRing M' R' inferInstance, inferInstance, hDed,
    IsLocalization.map_units (M := M') R'
      (⟨carayolLieDet (F := F) α_lev, carayolLieDet_mem_levelSubmonoid α_lev⟩ : M'),
    fun w hwg hwd A hA x ↦
      hA.algebraMap_mem_of_isLocalization (show M' ≤ w.asIdeal.primeCompl from iInf₂_le w ⟨hwg, hwd⟩) x⟩
end LevelLocRing
end Lib.HilbertGalois.Carayol
