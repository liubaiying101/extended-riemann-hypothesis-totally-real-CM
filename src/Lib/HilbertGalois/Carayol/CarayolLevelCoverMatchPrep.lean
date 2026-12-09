module

public import Lib.HilbertGalois.Carayol.CarayolLevelCoverMatchPrepDef
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux1
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux12
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux3
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqBridge
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqPkg
import Lib.HilbertGalois.Carayol.CarayolLevelCoverMatchAux2
import Lib.HilbertGalois.Carayol.CarayolLevelCoverPeel
import Mathlib.Algebra.Order.Star.Int

/-!
# Preparatory Data Constructor for Matched Level Cover Construction

Proves `exists_carayolMatchPrepData` constructing `Q, b, χ_base, pkg, w₁, w₂, p_neat, W_peel, W_congr`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix
open scoped NumberField Matrix Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Constructs `CarayolMatchPrepData`. -/
theorem exists_carayolMatchPrepData {ℓ d k : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (hdeg : 2 ≤ Module.finrank ℚ F) {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hram : D.ramFinPlaces = ∅ ∨ ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀})
    {w : QuatWeight F} (hw_wt : ∀ τ, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    {𝒪' : D.QuatOrder} {K'' : Subgroup D.QuatAdelic}
    (hK''_open : IsOpen (K'' : Set D.QuatAdelic)) (hK''_le : K'' ≤ D.adelicOrderUnits 𝒪')
    (φ' : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (S' : Finset (New.FinPlace F))
    (hmax' : ∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S' →
      IsMaximalCompactAt D K'' v (φ' v hv))
    {f_D' : IndefQuatFn D τ₀ w}
    {z₀ : UpperHalfPlane} (hf'_one : f_D' z₀ 1 ≠ 0)
    (ω_D : New.AlgHeckeChar F)
    (hω_type_val : ∀ τ : InfinitePlace F, ω_D.val.2.toAdd τ.embedding = 2 - (k : ℤ))
    (hω' : ∀ (c : (New.𝔸f F)ˣ) z g,
      f_D' z (g * carayolQuatScalarUnit D c) = (ω_D.val.1 c : ℂ) • f_D' z g)
    (S_ω : Finset (New.FinPlace F))
    (hω_unr : ∀ v : New.FinPlace F, v ∉ S_ω → New.CharUnramifiedAt ω_D.val.1 v)
    (hu₀_S' : New.inducedPrime (p := ℓ) τ₀.embedding ∉ S')
    (hu₀_split : D.IsSplitAtFinPlace (New.inducedPrime (p := ℓ) τ₀.embedding))
    (hchi : New.chiK d ℓ = 1)
    (opt : Option (New.FinPlace (cmCompositum F d)))
    (hopt : ∀ w_t, opt = some w_t →
      w_t.below F ∉ S' ∧ D.IsSplitAtFinPlace (w_t.below F) ∧
      HasSiblingPlace (w_t.below F) ∧ New.chiK d (w_t.below F).q.minFac = 1 ∧
      star w_t ≠ w_t ∧ w_t.q = (w_t.below F).q)
    (hopt_ok : ∀ w_t, opt = some w_t →
      (ℓ : 𝓞 F) ∉ (w_t.below F).asIdeal ∨ w_t = New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)) :
    Nonempty (CarayolMatchPrepData ℓ d D τ₀ hindef w 𝒪' K'' φ' S' f_D' ω_D opt) := by
  classical
  let E := cmCompositum F d
  let u₀ : New.FinPlace F := New.inducedPrime (p := ℓ) τ₀.embedding
  let w₀ : New.FinPlace E := New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)
  have hℓ_prime : ℓ.Prime := Fact.out
  have hw₀_below : w₀.below F = u₀ := by
    ext x
    change algebraMap (𝓞 F) (𝓞 E) x ∈ (New.placeOfEmb (New.ιℓ.toRingHom.comp (cmEmbAt F d τ₀))).asIdeal ↔
      x ∈ (New.placeOfEmb (New.ιℓ.toRingHom.comp τ₀.embedding)).asIdeal
    rw [New.mem_placeOfEmb, New.mem_placeOfEmb]
    have hcomp : cmEmbAt F d τ₀ (algebraMap F E (x : F)) = τ₀.embedding (x : F) := by
      simpa [HilbertModularForms.realEmb, InfinitePlace.embedding_of_isReal_apply] using (cmEmbAt_spec d τ₀).1 (x : F)
    change ‖New.ιℓ (cmEmbAt F d τ₀ (algebraMap F E (x : F)))‖ < 1 ↔ ‖New.ιℓ (τ₀.embedding (x : F))‖ < 1
    rw [hcomp]
  have hℓ_w₀ : (ℓ : 𝓞 E) ∈ w₀.asIdeal := New.natCast_mem_placeOfEmb (New.ιℓ.toRingHom.comp (cmEmbAt F d τ₀))
  obtain ⟨b_ℓ, hdvd_ℓ, hcop_ℓ, hmem_w₀⟩ := exists_carayol_split_root_at_place (F := F) (d := d) hℓ_prime hchi hℓ_w₀
  obtain ⟨w_2, h2_w2⟩ := exists_finPlace_of_prime_match E Nat.prime_two
  obtain ⟨b_2, hdvd_2, hcop_2, -⟩ :=
    exists_carayol_split_root_at_place (F := F) (d := d) Nat.prime_two New.QuadField.chiK_two h2_w2
  have hstar_w₀ : star w₀ ≠ w₀ := fun heq ↦ by
    have hneg : star (carayolHalfInt F d) - (b_ℓ : 𝓞 E) ∈ w₀.asIdeal := by
      rw [← heq, New.mem_star_place]; simpa [map_sub, map_intCast] using hmem_w₀
    obtain ⟨x, y, hxy⟩ := hcop_ℓ
    exact (w₀.asIdeal.eq_top_iff_one.not.mp w₀.isPrime.ne_top)
      (hxy ▸ w₀.asIdeal.add_mem (w₀.asIdeal.mul_mem_left x hmem_w₀) (w₀.asIdeal.mul_mem_left y hneg))
  let QbData : Σ' (Q : Finset ℕ) (b : ℕ → ℤ),
      2 ∈ Q ∧ ℓ ∈ Q ∧ (∀ q ∈ Q, q.Prime ∧ New.chiK d q = 1) ∧
      (∀ q ∈ Q, ((q : 𝓞 E) ∣ (carayolHalfInt F d - (b q : 𝓞 E)) * (star (carayolHalfInt F d) - (b q : 𝓞 E))) ∧
        IsCoprime (carayolHalfInt F d - (b q : 𝓞 E)) (star (carayolHalfInt F d) - (b q : 𝓞 E))) ∧
      (b ℓ = b_ℓ) ∧
      (∀ w_t, opt = some w_t → ∃ q ∈ Q, (q : 𝓞 E) ∈ w_t.asIdeal ∧ carayolHalfInt F d - (b q : 𝓞 E) ∈ w_t.asIdeal) :=
    match opt, hopt, hopt_ok with
    | none, _, _ =>
      ⟨{2, ℓ}, fun q ↦ if q = ℓ then b_ℓ else b_2, by simp, by simp,
        fun q hq ↦ by rcases Finset.mem_insert.mp hq with rfl | hq'
                      · exact ⟨Nat.prime_two, New.QuadField.chiK_two⟩
                      · rw [Finset.mem_singleton.mp hq']; exact ⟨hℓ_prime, hchi⟩,
        fun q hq ↦ by by_cases hqℓ : q = ℓ
                      · subst hqℓ; simp only [↓reduceIte]; exact ⟨hdvd_ℓ, hcop_ℓ⟩
                      · have hq2 : q = 2 := by simpa [hqℓ] using hq
                        subst hq2; simp only [hqℓ, ↓reduceIte]; exact ⟨hdvd_2, hcop_2⟩,
        by simp, fun _ h ↦ nomatch h⟩
    | some w_t, hopt', hok' =>
      if hwt_eq : w_t = w₀ then
        ⟨{2, ℓ}, fun q ↦ if q = ℓ then b_ℓ else b_2, by simp, by simp,
          fun q hq ↦ by rcases Finset.mem_insert.mp hq with rfl | hq'
                        · exact ⟨Nat.prime_two, New.QuadField.chiK_two⟩
                        · rw [Finset.mem_singleton.mp hq']; exact ⟨hℓ_prime, hchi⟩,
          fun q hq ↦ by by_cases hqℓ : q = ℓ
                        · subst hqℓ; simp only [↓reduceIte]; exact ⟨hdvd_ℓ, hcop_ℓ⟩
                        · have hq2 : q = 2 := by simpa [hqℓ] using hq
                          subst hq2; simp only [hqℓ, ↓reduceIte]; exact ⟨hdvd_2, hcop_2⟩,
          by simp, fun w' hw' ↦ by
            obtain rfl : w_t = w' := Option.some.inj hw'
            exact ⟨ℓ, by simp, hwt_eq ▸ hℓ_w₀, by simp [hwt_eq, hmem_w₀]⟩⟩
      else
        have hℓ_not_wt : (ℓ : 𝓞 F) ∉ (w_t.below F).asIdeal := (hok' w_t rfl).resolve_right hwt_eq
        let p_t : ℕ := (w_t.below F).q.minFac
        have hp_t : p_t.Prime := Nat.minFac_prime (w_t.below F).one_lt_q.ne'
        have hp_tF : (p_t : 𝓞 F) ∈ (w_t.below F).asIdeal := carayol_minFac_mem_finPlace (w_t.below F)
        have hp_tE : (p_t : 𝓞 E) ∈ w_t.asIdeal := by simpa [New.FinPlace.mem_comap] using hp_tF
        have hpt_ne_ℓ : p_t ≠ ℓ := fun h ↦ hℓ_not_wt (h ▸ hp_tF)
        have hchi_t : New.chiK d p_t = 1 := (hopt' w_t rfl).2.2.2.1
        let hb_t := exists_carayol_split_root_at_place (F := F) (d := d) hp_t hchi_t hp_tE
        ⟨{2, ℓ, p_t}, fun q ↦ if q = ℓ then b_ℓ else if q = p_t then hb_t.choose else b_2,
          by simp, by simp,
          fun q hq ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                        rcases hq with rfl | rfl | rfl
                        · exact ⟨Nat.prime_two, New.QuadField.chiK_two⟩
                        · exact ⟨hℓ_prime, hchi⟩
                        · exact ⟨hp_t, hchi_t⟩,
          fun q hq ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                        by_cases hqℓ : q = ℓ
                        · subst hqℓ; simp only [↓reduceIte]; exact ⟨hdvd_ℓ, hcop_ℓ⟩
                        · by_cases hqt : q = p_t
                          · subst hqt; simp only [hqℓ, ↓reduceIte]; exact ⟨hb_t.choose_spec.1, hb_t.choose_spec.2.1⟩
                          · have hq2 : q = 2 := by tauto
                            subst hq2; simp only [hqℓ, hqt, ↓reduceIte]; exact ⟨hdvd_2, hcop_2⟩,
          by simp, fun w' hw' ↦ by
            obtain rfl : w_t = w' := Option.some.inj hw'
            exact ⟨p_t, by simp, hp_tE, by simp [hpt_ne_ℓ, hb_t.choose_spec.2.2]⟩⟩
  let Q := QbData.1; let b := QbData.2.1
  have h2Q : 2 ∈ Q := QbData.2.2.1; have hℓQ : ℓ ∈ Q := QbData.2.2.2.1
  have hQ := QbData.2.2.2.2.1; have hb := QbData.2.2.2.2.2.1
  have hb_ℓ : b ℓ = b_ℓ := QbData.2.2.2.2.2.2.1; have hopt_Qb := QbData.2.2.2.2.2.2.2
  have hQ_prime : ∀ q ∈ Q, q.Prime := fun q hq ↦ (hQ q hq).1
  have hb_cop : ∀ q ∈ Q, IsCoprime (carayolHalfInt F d - (b q : 𝓞 E))
      (star (carayolHalfInt F d) - (b q : 𝓞 E)) := fun q hq ↦ (hb q hq).2
  have hS_neg_fin : (carayolSplitNegHalf (F := F) d Q b).Finite := by
    refine Set.Finite.subset (Q.finite_toSet.biUnion fun q hq ↦ by
      have : NeZero q := ⟨(hQ_prime q hq).ne_zero⟩
      exact New.finite_natCast_mem (K := E) q) ?_
    rintro w' ⟨q, hq, hqw, -⟩; exact Set.mem_biUnion hq hqw
  let T_sheet : Finset (New.FinPlace E) := hS_neg_fin.toFinset
  have h_sheet : ∀ w' ∈ T_sheet, star w' ∉ T_sheet := fun w' hw' hst ↦
    notMem_splitNegHalf_star_of_mem hQ_prime hb_cop (hS_neg_fin.mem_toFinset.mp hw') (hS_neg_fin.mem_toFinset.mp hst)
  let n₁ : InfinitePlace F → ℤ := fun τ ↦ 2 - (w.k τ : ℤ) - w.detPow τ
  let n₂ : InfinitePlace F → ℤ := fun τ ↦ -w.detPow τ
  have hω_type : ∀ τ : InfinitePlace F, n₁ τ + n₂ τ = ω_D.val.2.toAdd τ.embedding := fun τ ↦ by
    rw [hω_type_val τ]; dsimp only [n₁, n₂]; linarith [hw_wt τ]
  obtain ⟨χ_base, S_χ, _, hχ_ext, hχ_cm, hχ_conj, hχ_unr⟩ :=
    exists_cmAlgHeckeChar_extend_unr_cofin_sheet ω_D S_ω hω_unr T_sheet h_sheet n₁ n₂ hω_type
  have hχ_neg : ∀ w' ∈ carayolSplitNegHalf (F := F) d Q b, New.CharUnramifiedAt χ_base.val.1 w' :=
    fun w' hw' ↦ hχ_unr w' (Or.inr (hS_neg_fin.mem_toFinset.mpr hw'))
  have hSimil_ne : carayolSimilExtend f_D' χ_base.val.1 ≠ 0 :=
    carayolSimilExtend_ne_zero_of_one hω' hχ_ext hf'_one
  have hram_fin : D.ramFinPlaces.Finite := by
    rcases hram with h0 | ⟨v₀, -, h1⟩
    · simp [h0]
    · simp [h1]
  have h𝒪_max : ∀ u : New.FinPlace F, u ∉ S' → D.IsSplitAtFinPlace u →
      ∃ φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u),
        ∀ x : D.atFinPlace u, x ∈ D.localOrder 𝒪' u ↔
          ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt u),
            M.map (algebraMap (New.LocInt u) (New.LocField u)) = φ_u x := fun u hu hsp ↦
    ⟨φ' u hsp, localOrder_eq_mat_of_isMaximalCompactAt hK''_le (hmax' u hsp hu)⟩
  obtain ⟨pkg, hpkg_b, hα_unit⟩ := exists_carayol_concrete_basePkg_with_unit hdeg hindef 𝒪' d Q h2Q hQ
    b hb S' h𝒪_max fun r N_T hr3 _ _ hQN ↦
      exists_carayolGoodPlace_of_finset hdeg hindef d hram_fin S' (by omega)
        (fun h0 ↦ hQN 2 h2Q (h0 ▸ dvd_zero 2))
  let _ := pkg.hfinJ; let _ := pkg.hfinI
  let J₀ := carayolBaseDualQuot 𝒪' d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)
  let M_bq : ℕ := pkg.r ^ pkg.i_cut * Nat.card J₀
  have hr_pos : 0 < pkg.r := by have := pkg.hr3; omega
  have hM_bq_pos : 0 < M_bq := Nat.mul_pos (pow_pos hr_pos _) Nat.card_pos
  let S_ram : Finset (New.FinPlace F) :=
    if h : ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀} then {h.choose} else ∅
  have hS_ram_mem : ∀ v ∈ D.ramFinPlaces, v ∈ S_ram := fun v hv ↦ by
    rcases hram with h0 | h1
    · rw [h0] at hv; exact hv.elim
    · have hv_eq : v = h1.choose := Set.mem_singleton_iff.mp (h1.choose_spec.2 ▸ hv)
      simp [S_ram, h1, hv_eq]
  let T_approx : Finset (New.FinPlace F) := Option.elim opt {u₀} fun w_t ↦ {u₀, w_t.below F}
  have hu₀_T : u₀ ∈ T_approx := by cases opt <;> simp [T_approx]
  have hopt_T : ∀ w_t, opt = some w_t → w_t.below F ∈ T_approx := fun w_t h ↦ by simp [T_approx, h]
  let Q_χ : ℕ := ∏ v ∈ S_χ, v.q
  have hQ_χ_pos : 0 < Q_χ := Finset.prod_pos fun v _ ↦ lt_trans zero_lt_one v.one_lt_q
  let S_bad_all : Finset (New.FinPlace F) := S' ∪ S_χ ∪ S_ram ∪ T_approx
  let P_avoid : ℕ := pkg.r * M_bq * Q_χ * (∏ q ∈ Q, q) * (∏ v ∈ S_bad_all, v.q)
  have hP_avoid_pos : 0 < P_avoid :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hr_pos hM_bq_pos) hQ_χ_pos)
      (Finset.prod_pos fun q hq ↦ (hQ_prime q hq).pos))
      (Finset.prod_pos fun v _ ↦ lt_trans zero_lt_one v.one_lt_q)
  obtain ⟨w₁, w₂, p₁, hp₁, hp₁_P, hp₁_w1F, hp₁_w2F, _, _, hw₁_star, _, hw₂_ne_w1, hw₂_Q, _⟩ :=
    exists_aux_w1_and_sibling hdeg d hP_avoid_pos
  have hp₁_not_Sbad {v : New.FinPlace F} (hv : (p₁ : 𝓞 F) ∈ v.asIdeal) : v ∉ S_bad_all := fun hmem ↦
    hp₁_P (dvd_mul_of_dvd_right ((carayol_prime_dvd_q_of_mem hp₁ hv).trans (Finset.dvd_prod_of_mem New.FinPlace.q hmem)) _)
  have hp₁_not_Mbq : ¬ p₁ ∣ M_bq := fun h ↦
    hp₁_P (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _)
  have hp₁_not_Q : ∀ q ∈ Q, p₁ ≠ q := fun q hq heq ↦
    hp₁_P (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (heq ▸ Finset.dvd_prod_of_mem id hq) _) _)
  have hsplit_off_ram {v : New.FinPlace F} (hv : v ∉ S_ram) : D.IsSplitAtFinPlace v :=
    by_contra fun hns ↦ hv (hS_ram_mem v hns)
  have hw₁_S' : w₁.below F ∉ S' := fun h ↦ hp₁_not_Sbad hp₁_w1F (by simp [S_bad_all, h])
  have hw₁_sp : D.IsSplitAtFinPlace (w₁.below F) := hsplit_off_ram fun h ↦ hp₁_not_Sbad hp₁_w1F (by simp [S_bad_all, h])
  have hw₂_S' : w₂.below F ∉ S' := fun h ↦ hp₁_not_Sbad hp₁_w2F (by simp [S_bad_all, h])
  have hw₂_sp : D.IsSplitAtFinPlace (w₂.below F) := hsplit_off_ram fun h ↦ hp₁_not_Sbad hp₁_w2F (by simp [S_bad_all, h])
  have hnot_neg_of_p1 {w' : New.FinPlace E} (hpw' : (p₁ : 𝓞 F) ∈ (w'.below F).asIdeal) :
      w' ∉ carayolSplitNegHalf (F := F) d Q b := by
    rintro ⟨q, hq, hqw', -⟩
    have h1 : (p₁ : 𝓞 E) ∈ w'.asIdeal := by simpa [New.FinPlace.mem_comap] using hpw'
    exact not_mem_of_coprime_nat ((Nat.coprime_primes hp₁ (hQ_prime q hq)).mpr (hp₁_not_Q q hq)) h1 hqw'
  let S_Q : Finset (New.FinPlace F) := Q.attach.biUnion fun ⟨q, hq⟩ ↦
    have : NeZero q := ⟨(hQ_prime q hq).ne_zero⟩
    (New.finite_natCast_mem (K := F) q).toFinset
  have hSQ_iff (v : New.FinPlace F) : v ∈ S_Q ↔ ∃ q ∈ Q, (q : 𝓞 F) ∈ v.asIdeal := by
    constructor
    · intro hv; obtain ⟨⟨q, hq⟩, _, hvq⟩ := Finset.mem_biUnion.mp hv
      have : NeZero q := ⟨(hQ_prime q hq).ne_zero⟩
      exact ⟨q, hq, (New.finite_natCast_mem (K := F) q).mem_toFinset.mp hvq⟩
    · rintro ⟨q, hq, hvq⟩; refine Finset.mem_biUnion.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, ?_⟩
      have : NeZero q := ⟨(hQ_prime q hq).ne_zero⟩
      exact (New.finite_natCast_mem (K := F) q).mem_toFinset.mpr hvq
  let S_p_avoid : Finset (New.FinPlace F) := S_bad_all ∪ S_Q ∪ {w₁.below F, w₂.below F}
  obtain ⟨p_neat, hp_prime, hp_av, _, ⟨⟨hNeatK0, hp_neat_eq⟩⟩⟩ :=
    exists_carayolNeatK0_neatLevel 𝒪' hK''_le ω_D.val.1 χ_base.val.1 w₁ S_p_avoid
  have hp_Q : ∀ q ∈ Q, p_neat ≠ q := fun q hq heq ↦ by
    obtain ⟨vq, hvq⟩ := exists_finPlace_of_prime_match F (hQ_prime q hq)
    exact hp_av vq (by simp [S_p_avoid, (hSQ_iff vq).mpr ⟨q, hq, hvq⟩]) (heq ▸ hvq)
  obtain ⟨M_base, hM_base_pos, hcongr_le⟩ :=
    (carayolNeatK0_contains_congr_and_isOpen 𝒪' hK''_open ω_D.property.1 χ_base.property.1 w₁ hp_prime.pos).1
  let W_peel : Finset (New.FinPlace E) := Option.elim opt {w₁, w₀} fun w_t ↦ {w₁, w₀, w_t}
  have hw₁_peel : w₁ ∈ W_peel := by cases opt <;> simp [W_peel]
  have hw₀_peel : w₀ ∈ W_peel := by cases opt <;> simp [W_peel]
  have hwt_peel : ∀ w_t, opt = some w_t → w_t ∈ W_peel := fun w_t h ↦ by simp [W_peel, h]
  have hw₀_pos_neg := splitRoot_star_mem_negHalf hQ_prime hb_cop hℓQ hℓ_w₀ (hb_ℓ ▸ hmem_w₀)
  have hW_peel_not_neg : ∀ w' ∈ W_peel, w' ∉ carayolSplitNegHalf (F := F) d Q b := fun w' hw' ↦ by
    cases h_opt : opt with
    | none =>
      simp only [W_peel, h_opt, Option.elim_none, Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with rfl | rfl
      · exact hnot_neg_of_p1 hp₁_w1F
      · exact hw₀_pos_neg.1
    | some w_t =>
      simp only [W_peel, h_opt, Option.elim_some, Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with rfl | rfl | rfl
      · exact hnot_neg_of_p1 hp₁_w1F
      · exact hw₀_pos_neg.1
      · obtain ⟨q, hq, hqw, hbw⟩ := hopt_Qb w' h_opt
        exact (splitRoot_star_mem_negHalf hQ_prime hb_cop hq hqw hbw).1
  have hW_peel_other_neg : ∀ w' ∈ W_peel, w' ≠ w₁ → star w' ∈ carayolSplitNegHalf (F := F) d Q b := fun w' hw' hne ↦ by
    cases h_opt : opt with
    | none =>
      simp only [W_peel, h_opt, Option.elim_none, Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with rfl | rfl
      · exact absurd rfl hne
      · exact hw₀_pos_neg.2
    | some w_t =>
      simp only [W_peel, h_opt, Option.elim_some, Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hw₀_pos_neg.2
      · obtain ⟨q, hq, hqw, hbw⟩ := hopt_Qb w' h_opt
        exact (splitRoot_star_mem_negHalf hQ_prime hb_cop hq hqw hbw).2
  have hW_peel_props : ∀ w' ∈ W_peel, star w' ≠ w' ∧ star w' ∉ W_peel ∧
      (p_neat : 𝓞 E) ∉ w'.asIdeal ∧ (p_neat : 𝓞 E) ∉ (star w').asIdeal ∧
      New.CharUnramifiedAt χ_base.val.1 (star w') ∧ star w' ≠ w₁ ∧
      ∃ φ_v : D.atFinPlace (w'.below F) ≃ₐ[New.LocField (w'.below F)]
        Matrix (Fin 2) (Fin 2) (New.LocField (w'.below F)), IsMaximalCompactAt D K'' (w'.below F) φ_v := by
    intro w' hw'
    have hsw1_not_peel : star w₁ ∉ W_peel := fun hmem ↦ by
      cases h_opt : opt with
      | none =>
        simp only [W_peel, h_opt, Option.elim_none, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · exact hw₁_star h1
        · exact hp₁_not_Sbad hp₁_w1F (by rw [← star_place_below_eq w₁, h2, hw₀_below]; simp [S_bad_all, hu₀_T])
      | some w_t =>
        simp only [W_peel, h_opt, Option.elim_some, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2 | h3
        · exact hw₁_star h1
        · exact hp₁_not_Sbad hp₁_w1F (by rw [← star_place_below_eq w₁, h2, hw₀_below]; simp [S_bad_all, hu₀_T])
        · exact hp₁_not_Sbad hp₁_w1F (by rw [← star_place_below_eq w₁, h3]; simp [S_bad_all, hopt_T w_t h_opt])
    have hp_E_of_F {v : New.FinPlace E} (hv : (p_neat : 𝓞 F) ∉ (v.below F).asIdeal) :
        (p_neat : 𝓞 E) ∉ v.asIdeal ∧ (p_neat : 𝓞 E) ∉ (star v).asIdeal :=
      ⟨fun h ↦ hv (Ideal.mem_comap.mpr (by simpa using h)), fun h ↦ hv (by
        have h1 : (p_neat : 𝓞 E) ∈ v.asIdeal := by simpa [New.mem_star_place] using h
        exact Ideal.mem_comap.mpr (by simpa using h1))⟩
    by_cases h1 : w' = w₁
    · rw [h1]
      have hpF : (p_neat : 𝓞 F) ∉ (w₁.below F).asIdeal := hp_av _ (by simp [S_p_avoid])
      have hχs : New.CharUnramifiedAt χ_base.val.1 (star w₁) := hχ_unr (star w₁) <| Or.inl fun hm ↦
        hp₁_not_Sbad hp₁_w1F (by rw [← star_place_below_eq w₁]; simp [S_bad_all, hm])
      exact ⟨hw₁_star, hsw1_not_peel, (hp_E_of_F hpF).1, (hp_E_of_F hpF).2, hχs, hw₁_star,
        φ' (w₁.below F) hw₁_sp, hmax' (w₁.below F) hw₁_sp hw₁_S'⟩
    · have hst_neg := hW_peel_other_neg w' hw' h1
      have hT_sp : w'.below F ∈ T_approx ∧ D.IsSplitAtFinPlace (w'.below F) ∧ w'.below F ∉ S' ∧ star w' ≠ w' := by
        cases h_opt : opt with
        | none =>
          simp only [W_peel, h_opt, Option.elim_none, Finset.mem_insert, Finset.mem_singleton] at hw'
          rcases hw' with rfl | rfl
          · exact absurd rfl h1
          · exact ⟨hw₀_below ▸ hu₀_T, hw₀_below ▸ hu₀_split, hw₀_below ▸ hu₀_S', hstar_w₀⟩
        | some w_t =>
          simp only [W_peel, h_opt, Option.elim_some, Finset.mem_insert, Finset.mem_singleton] at hw'
          rcases hw' with rfl | rfl | rfl
          · exact absurd rfl h1
          · exact ⟨hw₀_below ▸ hu₀_T, hw₀_below ▸ hu₀_split, hw₀_below ▸ hu₀_S', hstar_w₀⟩
          · exact ⟨hopt_T w' h_opt, (hopt w' h_opt).2.1, (hopt w' h_opt).1, (hopt w' h_opt).2.2.2.2.1⟩
      have hpF : (p_neat : 𝓞 F) ∉ (w'.below F).asIdeal := hp_av _ (by simp [S_p_avoid, S_bad_all, hT_sp.1])
      exact ⟨hT_sp.2.2.2, fun hm ↦ hW_peel_not_neg (star w') hm hst_neg, (hp_E_of_F hpF).1, (hp_E_of_F hpF).2,
        hχ_neg (star w') hst_neg, fun h ↦ hW_peel_not_neg w₁ hw₁_peel (h ▸ hst_neg),
        φ' (w'.below F) hT_sp.2.1, hmax' (w'.below F) hT_sp.2.1 hT_sp.2.2.1⟩
  let M_congr : ℕ := p_neat * M_base * p₁
  have hM_congr_pos : 0 < M_congr := Nat.mul_pos (Nat.mul_pos hp_prime.pos hM_base_pos) hp₁.pos
  have : NeZero M_congr := ⟨hM_congr_pos.ne'⟩
  let W_congr : Finset (New.FinPlace E) :=
    ((New.finite_natCast_mem (K := E) M_congr).toFinset.filter
      (fun w' ↦ w' ∉ W_peel ∧ w' ≠ star w₁ ∧ w' ∉ carayolSplitNegHalf (F := F) d Q b)) ∪ {w₂, star w₂}
  have hW_not_neg : ∀ w' ∈ W_congr, w' ∉ carayolSplitNegHalf (F := F) d Q b := fun w' hw' ↦ by
    simp only [W_congr, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hw'
    rcases hw' with ⟨_, _, _, h⟩ | rfl | rfl
    · exact h
    · exact hnot_neg_of_p1 hp₁_w2F
    · exact hnot_neg_of_p1 (by rwa [star_place_below_eq])
  have hW_disj : ∀ w' ∈ W_congr, w' ∉ W_peel ∧ star w' ∉ W_peel := fun w' hw' ↦ by
    have hnot_in : w' ∉ W_peel := by
      simp only [W_congr, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with ⟨_, h, _, _⟩ | hw2 | hw2
      · exact h
      · rw [hw2]; intro hm; rcases eq_or_ne w₂ w₁ with heq | hne
        · exact hw₂_ne_w1 (congrArg (New.FinPlace.below F) heq)
        · exact hnot_neg_of_p1 (by rwa [star_place_below_eq]) (hW_peel_other_neg w₂ hm hne)
      · rw [hw2]; intro hm; rcases eq_or_ne (star w₂) w₁ with heq | hne
        · exact hw₂_ne_w1 (by rw [← star_place_below_eq w₂, heq])
        · exact hnot_neg_of_p1 hp₁_w2F (by simpa [star_star] using hW_peel_other_neg (star w₂) hm hne)
    refine ⟨hnot_in, fun hst ↦ ?_⟩
    by_cases hst1 : star w' = w₁
    · have hw'_sw1 : w' = star w₁ := by rw [← hst1, star_star]
      simp only [W_congr, hw'_sw1, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with ⟨_, _, hne, _⟩ | h2 | h3
      · exact hne rfl
      · exact hw₂_ne_w1 (by rw [← h2, star_place_below_eq])
      · exact hw₂_ne_w1 (by rw [← star_place_below_eq w₂, ← h3, star_place_below_eq])
    · exact hW_not_neg w' hw' (by simpa [star_star] using hW_peel_other_neg (star w') hst hst1)
  exact ⟨{
    hw₀_below := hw₀_below, hℓ_w₀ := hℓ_w₀, Q := Q, b := b, h2Q := h2Q, hℓQ := hℓQ
    hQ := hQ, hb := hb, hmem_w₀ := hb_ℓ ▸ hmem_w₀, hopt_Qb := hopt_Qb
    χ_base := χ_base, S_χ := S_χ, hχ_ext := hχ_ext, hχ_cm := hχ_cm, hχ_conj := hχ_conj
    hχ_unr := fun w' hw' ↦ hχ_unr w' (Or.inl hw'), hχ_neg := hχ_neg, hSimil_ne := hSimil_ne
    pkg := pkg, hpkg_b := hpkg_b, hα_unit := hα_unit
    S_ram := S_ram, hS_ram_mem := hS_ram_mem, T_approx := T_approx, hu₀_T := hu₀_T, hopt_T := hopt_T
    Q_χ := Q_χ, hQ_χ_pos := hQ_χ_pos, hQ_χ_dvd := fun v hv ↦ Finset.dvd_prod_of_mem New.FinPlace.q hv
    S_bad_all := S_bad_all
    hS'_bad := fun _ h ↦ by simp [S_bad_all, h], hSχ_bad := fun _ h ↦ by simp [S_bad_all, h]
    hSram_bad := fun _ h ↦ by simp [S_bad_all, h], hT_bad := fun _ h ↦ by simp [S_bad_all, h]
    w₁ := w₁, w₂ := w₂, p₁ := p₁, hp₁ := hp₁, hp₁_w1F := hp₁_w1F, hp₁_w2F := hp₁_w2F
    hw₁_star := hw₁_star, hw₂_ne_w1 := hw₂_ne_w1, hw₂_Q := hw₂_Q
    hp₁_not_Sbad := hp₁_not_Sbad, hp₁_not_Mbq := hp₁_not_Mbq
    hw₁_S' := hw₁_S', hw₁_sp := hw₁_sp, hw₂_S' := hw₂_S', hw₂_sp := hw₂_sp
    hnot_neg_of_p1 := hnot_neg_of_p1, S_Q := S_Q, hSQ_iff := hSQ_iff, S_p_avoid := S_p_avoid
    hSbad_p := fun _ h ↦ by simp [S_p_avoid, h], hSQ_p := fun _ h ↦ by simp [S_p_avoid, h]
    p_neat := p_neat, hp_prime := hp_prime, hp_av := hp_av, hNeatK0 := hNeatK0, hp_neat_eq := hp_neat_eq
    hp_Q := hp_Q, M_base := M_base, hM_base_pos := hM_base_pos, hcongr_le := hcongr_le
    W_peel := W_peel, hw₁_peel := hw₁_peel, hw₀_peel := hw₀_peel, hwt_peel := hwt_peel
    hW_peel_not_neg := hW_peel_not_neg, hW_peel_other_neg := hW_peel_other_neg, hW_peel_props := hW_peel_props
    W_congr := W_congr, hw₂_W := by simp [W_congr], hsw₂_W := by simp [W_congr]
    hW_not_neg := hW_not_neg, hW_disj := hW_disj
    hw₁_not_W := fun h ↦ (hW_disj w₁ h).1 hw₁_peel
    hsw₁_not_W := fun h ↦ (hW_disj (star w₁) h).2 (by simpa [star_star] using hw₁_peel)
    hW_congr_mem := fun w' hM' h1 h2 h3 ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨(New.finite_natCast_mem (K := E) M_congr).mem_toFinset.mpr hM', h1, h2, h3⟩) }⟩

end Lib.HilbertGalois.Carayol
