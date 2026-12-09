module

public import Lib.ClassField.HeckeL.EulerProduct
public import Lib.ClassField.Local.ArtinMap
public import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux5
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverBase
import Lib.HilbertGalois.Carayol.CarayolLevelCoverPeel

/-!
# Preparatory Data Structure for Matched Level Cover Construction

Defines `CarayolMatchPrepData` and elementary place/ideal helpers used by `CarayolLevelCoverMatchPrep`
and `CarayolLevelCoverMatch`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix
open scoped NumberField Matrix Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

lemma exists_finPlace_of_prime_match (E : Type) [Field E] [NumberField E]
    {p : ℕ} (hp : p.Prime) : ∃ w : New.FinPlace E, (p : 𝓞 E) ∈ w.asIdeal := by
  have hI : Ideal.span {(p : 𝓞 E)} ≠ ⊤ := fun htop ↦ by
    have h1 := Ideal.absNorm_eq_one_iff.mpr htop
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, NumberField.RingOfIntegers.rank E,
      Int.natAbs_pow, Int.natAbs_natCast] at h1
    exact (one_lt_pow₀ hp.one_lt Module.finrank_pos.ne').ne' h1
  obtain ⟨M, hM_max, hM_le⟩ := Ideal.exists_le_maximal _ hI
  have hM_ne : M ≠ ⊥ := fun hbot ↦
    hp.ne_zero (Nat.cast_eq_zero.mp (Ideal.mem_bot.mp (hbot ▸ hM_le (Ideal.subset_span rfl))))
  exact ⟨⟨M, hM_max.isPrime, hM_ne⟩, hM_le (Ideal.subset_span rfl)⟩

lemma not_mem_of_coprime_nat {K : Type} [Field K] [NumberField K] {v : New.FinPlace K}
    {a b : ℕ} (hcop : a.Coprime b) (ha : (a : 𝓞 K) ∈ v.asIdeal) (hb : (b : 𝓞 K) ∈ v.asIdeal) :
    False := by
  obtain ⟨x, y, hxy⟩ := (Nat.isCoprime_iff_coprime.mpr hcop).map (Int.castRingHom (𝓞 K))
  simp only [Int.coe_castRingHom, Int.cast_natCast] at hxy
  exact (v.asIdeal.eq_top_iff_one.not.mp v.isPrime.ne_top)
    (hxy ▸ v.asIdeal.add_mem (v.asIdeal.mul_mem_left x ha) (v.asIdeal.mul_mem_left y hb))

omit [IsTotallyReal F] in
lemma splitRoot_star_mem_negHalf {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {b : ℕ → ℤ}
    (hb : ∀ q ∈ Q, IsCoprime (carayolHalfInt F d - (b q : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b q : 𝓞 (cmCompositum F d))))
    {w : New.FinPlace (cmCompositum F d)} {q : ℕ} (hq : q ∈ Q)
    (hq_w : (q : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hb_w : carayolHalfInt F d - (b q : 𝓞 (cmCompositum F d)) ∈ w.asIdeal) :
    w ∉ carayolSplitNegHalf (F := F) d Q b ∧ star w ∈ carayolSplitNegHalf (F := F) d Q b := by
  have hst : star w ∈ carayolSplitNegHalf (F := F) d Q b :=
    ⟨q, hq, by simpa [New.mem_star_place] using hq_w,
      by rw [New.mem_star_place]; simpa [map_sub, map_intCast] using hb_w⟩
  refine ⟨fun hw ↦ notMem_splitNegHalf_star_of_mem hQ hb hw hst, hst⟩

/-- Preparatory data before constructing `α_lev, a, K₀, L, S_most, Good_E`. -/
structure CarayolMatchPrepData (ℓ d : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (D : QuatAlg F) (τ₀ : InfinitePlace F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (w : QuatWeight F) (𝒪' : D.QuatOrder) (K'' : Subgroup D.QuatAdelic)
    (φ' : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (S' : Finset (New.FinPlace F)) (f_D' : IndefQuatFn D τ₀ w) (ω_D : New.AlgHeckeChar F)
    (opt : Option (New.FinPlace (cmCompositum F d))) where
  hw₀_below : (New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)).below F = New.inducedPrime (p := ℓ) τ₀.embedding
  hℓ_w₀ : (ℓ : 𝓞 (cmCompositum F d)) ∈ (New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)).asIdeal
  Q : Finset ℕ
  b : ℕ → ℤ
  h2Q : 2 ∈ Q
  hℓQ : ℓ ∈ Q
  hQ : ∀ q ∈ Q, q.Prime ∧ New.chiK d q = 1
  hb : ∀ q ∈ Q, ((q : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b q : 𝓞 _)) * (star (carayolHalfInt F d) - (b q : 𝓞 _))) ∧
    IsCoprime (carayolHalfInt F d - (b q : 𝓞 _)) (star (carayolHalfInt F d) - (b q : 𝓞 _))
  hmem_w₀ : carayolHalfInt F d - (b ℓ : 𝓞 (cmCompositum F d)) ∈
    (New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)).asIdeal
  hopt_Qb : ∀ w_t, opt = some w_t →
    ∃ q ∈ Q, (q : 𝓞 (cmCompositum F d)) ∈ w_t.asIdeal ∧ carayolHalfInt F d - (b q : 𝓞 _) ∈ w_t.asIdeal
  χ_base : New.AlgHeckeChar (cmCompositum F d)
  S_χ : Finset (New.FinPlace F)
  hχ_ext : ∀ a : (New.𝔸f F)ˣ,
    χ_base.val.1 (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D.val.1 a
  hχ_cm : ∀ τ, χ_base.val.2.toAdd (cmEmbAt F d τ) = 2 - (w.k τ : ℤ) - w.detPow τ
  hχ_conj : ∀ τ, χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = -w.detPow τ
  hχ_unr : ∀ w' : New.FinPlace (cmCompositum F d),
    w'.below F ∉ S_χ → New.CharUnramifiedAt χ_base.val.1 w'
  hχ_neg : ∀ w' ∈ carayolSplitNegHalf (F := F) d Q b, New.CharUnramifiedAt χ_base.val.1 w'
  hSimil_ne : carayolSimilExtend f_D' χ_base.val.1 ≠ 0
  pkg : CarayolConcreteBasePkg hindef 𝒪' d Q S'
  hpkg_b : pkg.b = b
  hα_unit : ∀ w' : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w'.asIdeal) →
    carayolEvalAtE D _ w' (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪' d w' ∧
    carayolEvalAtE D _ w' (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪' d w'
  S_ram : Finset (New.FinPlace F)
  hS_ram_mem : ∀ v ∈ D.ramFinPlaces, v ∈ S_ram
  T_approx : Finset (New.FinPlace F)
  hu₀_T : New.inducedPrime (p := ℓ) τ₀.embedding ∈ T_approx
  hopt_T : ∀ w_t, opt = some w_t → w_t.below F ∈ T_approx
  Q_χ : ℕ
  hQ_χ_pos : 0 < Q_χ
  hQ_χ_dvd : ∀ v ∈ S_χ, v.q ∣ Q_χ
  S_bad_all : Finset (New.FinPlace F)
  hS'_bad : S' ⊆ S_bad_all
  hSχ_bad : S_χ ⊆ S_bad_all
  hSram_bad : S_ram ⊆ S_bad_all
  hT_bad : T_approx ⊆ S_bad_all
  w₁ : New.FinPlace (cmCompositum F d)
  w₂ : New.FinPlace (cmCompositum F d)
  p₁ : ℕ
  hp₁ : p₁.Prime
  hp₁_w1F : (p₁ : 𝓞 F) ∈ (w₁.below F).asIdeal
  hp₁_w2F : (p₁ : 𝓞 F) ∈ (w₂.below F).asIdeal
  hw₁_star : star w₁ ≠ w₁
  hw₂_ne_w1 : w₂.below F ≠ w₁.below F
  hw₂_Q : w₂.below ℚ = w₁.below ℚ
  hp₁_not_Sbad : ∀ {v : New.FinPlace F}, (p₁ : 𝓞 F) ∈ v.asIdeal → v ∉ S_bad_all
  hp₁_not_Mbq : ¬ p₁ ∣ pkg.r ^ pkg.i_cut *
    Nat.card (carayolBaseDualQuot 𝒪' d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))
  hw₁_S' : w₁.below F ∉ S'
  hw₁_sp : D.IsSplitAtFinPlace (w₁.below F)
  hw₂_S' : w₂.below F ∉ S'
  hw₂_sp : D.IsSplitAtFinPlace (w₂.below F)
  hnot_neg_of_p1 : ∀ {w' : New.FinPlace (cmCompositum F d)},
    (p₁ : 𝓞 F) ∈ (w'.below F).asIdeal → w' ∉ carayolSplitNegHalf (F := F) d Q b
  S_Q : Finset (New.FinPlace F)
  hSQ_iff : ∀ v : New.FinPlace F, v ∈ S_Q ↔ ∃ q ∈ Q, (q : 𝓞 F) ∈ v.asIdeal
  S_p_avoid : Finset (New.FinPlace F)
  hSbad_p : S_bad_all ⊆ S_p_avoid
  hSQ_p : S_Q ⊆ S_p_avoid
  p_neat : ℕ
  hp_prime : p_neat.Prime
  hp_av : ∀ v ∈ S_p_avoid, (p_neat : 𝓞 F) ∉ v.asIdeal
  hNeatK0 : CarayolGPrimeNeatLevel D 𝒪' d (carayolNeatK0 𝒪' K'' ω_D.val.1 χ_base.val.1 w₁ p_neat)
  hp_neat_eq : hNeatK0.p_neat = p_neat
  hp_Q : ∀ q ∈ Q, p_neat ≠ q
  M_base : ℕ
  hM_base_pos : 0 < M_base
  hcongr_le : carayolCongruenceSimil 𝒪' d (p_neat * M_base) ≤
    carayolNeatK0 𝒪' K'' ω_D.val.1 χ_base.val.1 w₁ p_neat
  W_peel : Finset (New.FinPlace (cmCompositum F d))
  hw₁_peel : w₁ ∈ W_peel
  hw₀_peel : New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀) ∈ W_peel
  hwt_peel : ∀ w_t, opt = some w_t → w_t ∈ W_peel
  hW_peel_not_neg : ∀ w' ∈ W_peel, w' ∉ carayolSplitNegHalf (F := F) d Q b
  hW_peel_other_neg : ∀ w' ∈ W_peel, w' ≠ w₁ → star w' ∈ carayolSplitNegHalf (F := F) d Q b
  hW_peel_props : ∀ w' ∈ W_peel, star w' ≠ w' ∧ star w' ∉ W_peel ∧
    (p_neat : 𝓞 _) ∉ w'.asIdeal ∧ (p_neat : 𝓞 _) ∉ (star w').asIdeal ∧
    New.CharUnramifiedAt χ_base.val.1 (star w') ∧ star w' ≠ w₁ ∧
    ∃ φ_v : D.atFinPlace (w'.below F) ≃ₐ[New.LocField (w'.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w'.below F)), IsMaximalCompactAt D K'' (w'.below F) φ_v
  W_congr : Finset (New.FinPlace (cmCompositum F d))
  hw₂_W : w₂ ∈ W_congr
  hsw₂_W : star w₂ ∈ W_congr
  hW_not_neg : ∀ w' ∈ W_congr, w' ∉ carayolSplitNegHalf (F := F) d Q b
  hW_disj : ∀ w' ∈ W_congr, w' ∉ W_peel ∧ star w' ∉ W_peel
  hw₁_not_W : w₁ ∉ W_congr
  hsw₁_not_W : star w₁ ∉ W_congr
  hW_congr_mem : ∀ w' : New.FinPlace (cmCompositum F d),
    ((p_neat * M_base * p₁ : ℕ) : 𝓞 _) ∈ w'.asIdeal →
    w' ∉ W_peel → w' ≠ star w₁ → w' ∉ carayolSplitNegHalf (F := F) d Q b → w' ∈ W_congr

end Lib.HilbertGalois.Carayol
