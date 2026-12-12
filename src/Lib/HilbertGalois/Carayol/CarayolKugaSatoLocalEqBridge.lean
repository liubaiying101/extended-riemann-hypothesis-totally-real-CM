module

public import Lib.HilbertGalois.Carayol.CarayolLevelCoverCurve
import Lib.ClassField.Global.Chebotarev
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqPkg
import Lib.HilbertGalois.Carayol.CarayolSplitPrimeGlue

/-!
# Carayol LocalEq Bridge: Unconditional Avoiding Level Covers & Congruence Wiring

1. `carayolGoodPlace_notMem_splitNegHalf`: when `S_bad` contains all primes of `F` dividing `Q`,
   every good place avoids `carayolSplitNegHalf d Q b`.
2. `exists_carayolGoodPlace_avoiding`: Chebotarev existence of good split places avoiding any
   finite set `S_bad` and any nonzero algebraic integer `carayolLieDet α_lev`.
3. `exists_carayol_levelCoverDatum_avoiding`: builds `pkg : CarayolConcreteBasePkg` over
   `S_bad' := S_bad ∪ S_avoid ∪ {v ∣ q | q ∈ Q}` together with `hα_unit`, `CarayolLevelCoverDatum`,
   and direct wiring to `carayolSplitCoverGeom_congruenceRelation`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing
open scoped NumberField Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma not_mem_sq_of_not_dvd_different_bridge {v : New.FinPlace F} {p : ℕ}
    (hp : p.Prime) (hndvd : ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 F)) :
    (p : 𝓞 F) ∉ v.asIdeal ^ 2 := fun hsq ↦ hndvd <| by
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  simpa using pow_sub_one_dvd_differentIdeal ℤ v.asIdeal 2 (by simp [hp.ne_zero])
    (by simp [Ideal.map_span, hsq] :
      v.asIdeal ^ 2 ∣ (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)))

private lemma carayolLieDet_ne_zero {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (τ₀ : InfinitePlace F) {a : 𝓞 (cmCompositum F d)} (ha : a ≠ 0) :
    carayolLieDet (F := F) a ≠ 0 := fun h0 ↦ by
  have h1 := cmEmbAt_carayolLieDet (F := F) τ₀ a
  simp only [h0, map_zero] at h1
  have hnz : ∀ τ : InfinitePlace F, cmEmbAt F d τ (a : cmCompositum F d) ≠ 0 := fun τ ↦
    (map_ne_zero_iff _ (cmEmbAt F d τ).injective).mpr (mt (fun h ↦ Subtype.ext h) ha)
  have hprod : (cmEmbAt F d τ₀ (a : cmCompositum F d)) ^ 2 *
      (star (cmEmbAt F d τ₀ (a : cmCompositum F d))) ^ 2 *
      ∏ τ ∈ Finset.univ.erase τ₀, (star (cmEmbAt F d τ (a : cmCompositum F d))) ^ 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hnz τ₀)) (pow_ne_zero _ (star_ne_zero.mpr (hnz τ₀))))
      (Finset.prod_ne_zero_iff.mpr fun τ _ ↦ pow_ne_zero _ (star_ne_zero.mpr (hnz τ)))
  exact hprod h1.symm

omit [NumberField.IsTotallyReal F] in
lemma carayolGoodPlace_notMem_splitNegHalf {D : QuatAlg F} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {b : ℕ → ℤ} {S_bad : Finset (New.FinPlace F)}
    (hQ_bad : ∀ q ∈ Q, ∀ v : New.FinPlace F, (q : 𝓞 F) ∈ v.asIdeal → v ∈ S_bad)
    {r N_T : ℕ} {w : New.FinPlace (cmCompositum F d)}
    (hw : CarayolGoodPlace D d S_bad r N_T w) :
    w ∉ carayolSplitNegHalf (F := F) d Q b := by
  rintro ⟨q, hq, hq_w, -⟩
  obtain ⟨_, _, _, _, _, _, _, hwS, _⟩ := hw
  have hq_below : (q : 𝓞 F) ∈ (w.below F).asIdeal := by simpa using hq_w
  exact hwS (hQ_bad q hq (w.below F) hq_below)

theorem exists_carayolGoodPlace_avoiding {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF2 : 2 ≤ Module.finrank ℚ F) (_hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ)
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (hram_fin : D.ramFinPlaces.Finite) (S_bad : Finset (New.FinPlace F))
    {r N_T : ℕ} (hr : r ≠ 0) (hN : N_T ≠ 0)
    {α_lev : 𝓞 (cmCompositum F d)} (hα_ne : α_lev ≠ 0) :
    ∃ w : New.FinPlace (cmCompositum F d),
      CarayolGoodPlace D d S_bad r N_T w ∧ carayolLieDet (F := F) α_lev ∉ w.asIdeal := by
  classical
  let E := cmCompositum F d
  have h_above (S : Set (New.FinPlace F)) (hS : S.Finite) :
      (New.FinPlace.below F ⁻¹' S : Set (New.FinPlace E)).Finite := by
    simpa [Set.preimage_compl] using
      New.tendsto_place_comap_cofinite (algebraMap F E) hS.compl_mem_cofinite
  have : NeZero d := ⟨(Fact.out : Nat.Prime d).ne_zero⟩
  have : NeZero r := ⟨hr⟩
  have : NeZero N_T := ⟨hN⟩
  have hdiff_fin : {v : New.FinPlace F | v.asIdeal ∣ differentIdeal ℤ (𝓞 F)}.Finite :=
    Ideal.finite_factors (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))
  have hlie_fin : {w : New.FinPlace E | carayolLieDet (F := F) α_lev ∈ w.asIdeal}.Finite := by
    have hne : Ideal.span {carayolLieDet (F := F) α_lev} ≠ ⊥ :=
      Ideal.span_singleton_eq_bot.not.mpr (carayolLieDet_ne_zero τ₀ hα_ne)
    simpa [Ideal.dvd_span_singleton] using Ideal.finite_factors hne
  let S_E : Set (New.FinPlace E) :=
    (New.FinPlace.below F ⁻¹' (S_bad : Set (New.FinPlace F))) ∪
      (New.FinPlace.below F ⁻¹' D.ramFinPlaces) ∪
      (New.FinPlace.below F ⁻¹' {v : New.FinPlace F | v.asIdeal ∣ differentIdeal ℤ (𝓞 F)}) ∪
      {w : New.FinPlace E | (d : 𝓞 E) ∈ w.asIdeal} ∪
      {w : New.FinPlace E | (r : 𝓞 E) ∈ w.asIdeal} ∪
      {w : New.FinPlace E | (N_T : 𝓞 E) ∈ w.asIdeal} ∪
      {w : New.FinPlace E | carayolLieDet (F := F) α_lev ∈ w.asIdeal}
  have hSE_fin : S_E.Finite :=
    (((((((h_above _ S_bad.finite_toSet).union (h_above _ hram_fin)).union
      (h_above _ hdiff_fin)).union (New.finite_natCast_mem (K := E) d)).union
      (New.finite_natCast_mem (K := E) r)).union (New.finite_natCast_mem (K := E) N_T)).union
      hlie_fin)
  obtain ⟨w, hw_not_SE, hq_prime, -⟩ :=
    New.chebotarev (K := E) isOpen_univ Set.univ_nonempty hSE_fin
  have hwS : w.below F ∉ S_bad := fun h ↦ hw_not_SE (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
  have hw_split : D.IsSplitAtFinPlace (w.below F) := by
    by_contra hns
    exact hw_not_SE (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hns))))))
  have hw_ndiff : ¬ (w.below F).asIdeal ∣ differentIdeal ℤ (𝓞 F) := fun h ↦
    hw_not_SE (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  have hd_not : (d : 𝓞 E) ∉ w.asIdeal := fun h ↦ hw_not_SE (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hr_not : (r : 𝓞 E) ∉ w.asIdeal := fun h ↦ hw_not_SE (Or.inl (Or.inl (Or.inr h)))
  have hN_not : (N_T : 𝓞 E) ∉ w.asIdeal := fun h ↦ hw_not_SE (Or.inl (Or.inr h))
  have hlie_not : carayolLieDet (F := F) α_lev ∉ w.asIdeal := fun h ↦ hw_not_SE (Or.inr h)
  let p := w.q
  have hp : p.Prime := hq_prime
  have hp_mem : (p : 𝓞 E) ∈ w.asIdeal := Ideal.absNorm_mem w.asIdeal
  have hq_below : (w.below F).q = p :=
    (hp.pow_eq_iff.mp ((w.below F).asIdeal.absNorm_pow_inertiaDeg w.asIdeal)).1
  have hd_below : (d : 𝓞 F) ∉ (w.below F).asIdeal := fun h ↦ hd_not (by simpa using h)
  have hchi : New.chiK d p = 1 := carayol_chiK_eq_one_of_q_eq_prime hp rfl hd_below
  have hpr : ¬ p ∣ r := fun ⟨k, hk⟩ ↦ hr_not <| by
    rw [hk, Nat.cast_mul]; exact w.asIdeal.mul_mem_right _ hp_mem
  have hpN : ¬ p ∣ N_T := fun ⟨k, hk⟩ ↦ hN_not <| by
    rw [hk, Nat.cast_mul]; exact w.asIdeal.mul_mem_right _ hp_mem
  have hsib : HasSiblingPlace (w.below F) :=
    hasSiblingPlace_of_prime_q_unramified hF2 (hq_below ▸ hp)
      (hq_below ▸ not_mem_sq_of_not_dvd_different_bridge hp hw_ndiff)
  exact ⟨w, ⟨p, hp, hp_mem, hchi, hpr, hpN, hsib, hwS, hw_split⟩, hlie_not⟩

theorem exists_carayolGoodPlace_of_finset {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF2 : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ)
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (hram_fin : D.ramFinPlaces.Finite) (S_bad : Finset (New.FinPlace F))
    {r N_T : ℕ} (hr : r ≠ 0) (hN : N_T ≠ 0) :
    ∃ w : New.FinPlace (cmCompositum F d), CarayolGoodPlace D d S_bad r N_T w :=
  let ⟨w, hw, _⟩ :=
    exists_carayolGoodPlace_avoiding hF2 hindef d hram_fin S_bad hr hN (α_lev := 1) one_ne_zero
  ⟨w, hw⟩

theorem exists_carayol_levelCoverDatum_avoiding {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF2 : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder)
    (d : ℕ) [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (Q : Finset ℕ) (h2Q : 2 ∈ Q) (hQ : ∀ q ∈ Q, q.Prime ∧ New.chiK d q = 1)
    (b : ℕ → ℤ)
    (hb : ∀ q ∈ Q, ((q : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b q : 𝓞 _)) * (star (carayolHalfInt F d) - (b q : 𝓞 _))) ∧
      IsCoprime (carayolHalfInt F d - (b q : 𝓞 _)) (star (carayolHalfInt F d) - (b q : 𝓞 _)))
    (S_bad S_avoid : Finset (New.FinPlace F)) (hram_fin : D.ramFinPlaces.Finite)
    (h𝒪_max : ∀ u : New.FinPlace F, u ∉ S_bad → D.IsSplitAtFinPlace u →
      ∃ φ : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u),
        ∀ x : D.atFinPlace u, x ∈ D.localOrder 𝒪 u ↔
          ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt u),
            M.map (algebraMap (New.LocInt u) (New.LocField u)) = φ x) :
    let S_Q : Finset (New.FinPlace F) := Q.attach.biUnion fun ⟨q, hq⟩ ↦
      have : NeZero q := ⟨(hQ q hq).1.ne_zero⟩
      (New.finite_natCast_mem (K := F) q).toFinset
    let S_bad' := S_bad ∪ S_avoid ∪ S_Q
    ∃ pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad',
      pkg.b = b ∧
      (∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
        carayolEvalAtE D _ w (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
        carayolEvalAtE D _ w (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w) ∧
      (∀ (r' N' : ℕ) (w : New.FinPlace (cmCompositum F d)),
        CarayolGoodPlace D d S_bad' r' N' w →
        w.below F ∉ S_avoid ∧ w ∉ carayolSplitNegHalf (F := F) d Q pkg.b) ∧
      (∀ {α_lev : 𝓞 (cmCompositum F d)}, α_lev ≠ 0 → ∀ {s : ℕ}
        (a : Fin s → carayolAdelicAlg D (cmCompositum F d)),
        (∀ j : Fin s,
          carayolCMInclAdelic D (cmCompositum F d)
            (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (α_lev : cmCompositum F d)) * a j ∈
            carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b) →
        ∃ hw_lev : ∃ w, CarayolGoodPlace D d S_bad' pkg.r
            (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
            carayolLieDet (F := F) α_lev ∉ w.asIdeal,
          Nonempty (CarayolLevelCoverDatum pkg α_lev s a hw_lev)) := by
  classical
  let S_Q : Finset (New.FinPlace F) := Q.attach.biUnion fun ⟨q, hq⟩ ↦
    have : NeZero q := ⟨(hQ q hq).1.ne_zero⟩
    (New.finite_natCast_mem (K := F) q).toFinset
  let S_bad' := S_bad ∪ S_avoid ∪ S_Q
  have h𝒪_max' : ∀ u : New.FinPlace F, u ∉ S_bad' → D.IsSplitAtFinPlace u → _ :=
    fun u hu ↦ h𝒪_max u fun hmem ↦ hu (Finset.mem_union_left _ (Finset.mem_union_left _ hmem))
  have hw_ex' : ∀ r N_T : ℕ, 3 ≤ r → Odd r → (∀ q ∈ Q, ¬ q ∣ r) → (∀ q ∈ Q, ¬ q ∣ N_T) →
      ∃ w, CarayolGoodPlace D d S_bad' r N_T w := fun r N_T hr3 _ _ hQN ↦ by
    have hN0 : N_T ≠ 0 := fun h0 ↦ hQN 2 h2Q (h0 ▸ dvd_zero 2)
    exact exists_carayolGoodPlace_of_finset hF2 hindef d hram_fin S_bad' (by omega) hN0
  obtain ⟨pkg, hpkg_b, hα_unit⟩ :=
    exists_carayol_concrete_basePkg_with_unit hF2 hindef 𝒪 d Q h2Q hQ b hb S_bad' h𝒪_max' hw_ex'
  have hQ_bad : ∀ q ∈ Q, ∀ v : New.FinPlace F, (q : 𝓞 F) ∈ v.asIdeal → v ∈ S_bad' := fun q hq v hv ↦ by
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, ?_⟩)
    have : NeZero q := ⟨(hQ q hq).1.ne_zero⟩
    exact (New.finite_natCast_mem (K := F) q).mem_toFinset.mpr hv
  refine ⟨pkg, hpkg_b, hα_unit, fun r' N' w hw ↦ ⟨?_, carayolGoodPlace_notMem_splitNegHalf hQ_bad hw⟩,
    fun {α_lev} hα_ne {s} a ha_tor ↦ ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, hwS, _⟩ := hw
    exact fun hmem ↦ hwS (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))
  · have hr0 : pkg.r ≠ 0 := by have := pkg.hr3; omega
    have hN0 : Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)) ≠ 0 :=
      fun h0 ↦ pkg.hQJ 2 h2Q (h0 ▸ dvd_zero 2)
    have hw_lev := exists_carayolGoodPlace_avoiding hF2 hindef d hram_fin S_bad' hr0 hN0 hα_ne
    exact ⟨hw_lev, exists_carayol_levelCoverDatum hF2 pkg hα_ne a ha_tor hw_lev⟩

end Lib.HilbertGalois.Carayol
