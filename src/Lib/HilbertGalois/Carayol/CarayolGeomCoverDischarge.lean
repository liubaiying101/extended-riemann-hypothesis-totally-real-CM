module

public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeGlue
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux11
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux2
import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceDischarge
import Lib.HilbertGalois.Carayol.CarayolGeomCoverBundleBuild
import Lib.HilbertGalois.Carayol.CarayolGeomCoverConj
import Lib.HilbertGalois.Carayol.CarayolLevelCoverMatch
import Lib.HilbertGalois.Carayol.CarayolSimilEllipticScale
import Lib.HilbertGalois.Carayol.CarayolSimilEtaGlue

/-!
# Unconditional Carayol Split-Prime Shimura Theorem (`carayolSplitPrimeShimuraProp_unconditional`)

Unconditionally discharges `CarayolSplitPrimeShimuraProp` (zero unproved hypotheses) by wiring:
1. `exists_carayol_matched_levelCover` + `carayolGeomCoverBundle_of_matchedLevel`
2. `carayolKugaSatoWoodsHoleProp_of_geomCover carayolGPrimeTraceInterfaceEWP_proved`
3. `carayol_etaUntwist_padicRep_to_galRep_at`
4. `carayolPartialGalRep_conj_star` (handling `wE = star w₀` above `u₀ ∣ ℓ`)
5. `carayol_galRepData_of_forall_avoid_place` + `carayolSplitPrimeShimura_of_cmSplitPrimeRealization`
-/

@[expose] public section

noncomputable section

open Complex NumberField Matrix
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section UnconditionalCarayol

private theorem exists_partialGalRep_at_opt_ok {ℓ d k : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)] (hdeg : 2 ≤ Module.finrank ℚ F)
    {D : QuatAlg F} {τ₀ : InfinitePlace F} {hsplit : D.IsSplitAtInfPlace τ₀}
    (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hram : ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀})
    (φ : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (hk : 2 ≤ k) {w : QuatWeight F} (hw_ge : ∀ τ, 2 ≤ w.k τ) (hw3 : 3 ≤ w.k τ₀)
    (hw_wt : ∀ τ, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    {𝒪 : D.QuatOrder} {K : Subgroup D.QuatAdelic}
    (hK_open : IsOpen (K : Set D.QuatAdelic)) (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    (S : Finset (New.FinPlace F))
    (hK_max : ∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S →
      IsMaximalCompactAt D K v (φ v hv))
    {f_D : IndefQuatFn D τ₀ w} (hf_D : f_D ∈ IndefQuatForms D τ₀ hsplit w K) (hf_ne : f_D ≠ 0)
    (a_T a_S : New.FinPlace F → ℂ)
    (ha_T : ∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S →
      indefQuatHeckeT D v (φ v hv) K f_D = a_T v • f_D)
    (ha_S : ∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S → ∀ z : UpperHalfPlane,
      quatRightTranslate (D.diagAtPlace v (φ v hv) (New.uniformizer v) (New.uniformizer v))
        (f_D z) = a_S v • f_D z)
    (hu₀_S : New.inducedPrime (p := ℓ) τ₀.embedding ∉ S)
    (hu₀_split : D.IsSplitAtFinPlace (New.inducedPrime (p := ℓ) τ₀.embedding))
    (hu₀_sib : HasSiblingPlace (New.inducedPrime (p := ℓ) τ₀.embedding))
    (hu₀_wt : w.k τ₀ = k) (hchi : New.chiK d ℓ = 1)
    (opt : Option (New.FinPlace (cmCompositum F d)))
    (hopt : ∀ w_t, opt = some w_t →
      w_t.below F ∉ S ∧ D.IsSplitAtFinPlace (w_t.below F) ∧
      HasSiblingPlace (w_t.below F) ∧ New.chiK d (w_t.below F).q.minFac = 1 ∧
      star w_t ≠ w_t ∧ w_t.q = (w_t.below F).q)
    (hopt_ok : ∀ w_t, opt = some w_t →
      (ℓ : 𝓞 F) ∉ (w_t.below F).asIdeal ∨ w_t = New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)) :
    ∃ G : CarayolPartialGalRepData ℓ F d D τ₀ k w a_T a_S,
      ∀ w_t, opt = some w_t → ∀ A : New.ClosurePlace, New.IsPlaceOver A w_t →
        (((ℓ : 𝓞 F) ∉ (w_t.below F).asIdeal →
          (∀ g ∈ New.inertiaGroup Gal(New.Ω / cmCompositum F d) A, G.ρ g = 1) ∧
          (∀ s : Gal(New.Ω / cmCompositum F d), New.IsFrob A w_t.q s⁻¹ →
            Matrix.trace (G.ρ s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = New.ιℓ (a_T (w_t.below F)) ∧
            (G.ρ s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det =
              New.ιℓ (((w_t.below F).q : ℂ) * a_S (w_t.below F)))) ∧
        ∀ u : New.FinPlace F, (ℓ : 𝓞 F) ∈ u.asIdeal → HasSiblingPlace u →
          New.inducedPrime (p := ℓ) τ₀.embedding = u → D.IsSplitAtFinPlace u →
          (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u →
            w.k τ = k ∧ w.detPow τ = 0) →
          w_t.below F = u →
            New.GaloisRep.IsGoodAt G.ρ A ∧
            (New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀) = w_t →
              HasJumpsAtEmb G.ρ A (cmEmbAt F d τ₀) ({0, (k : ℤ) - 1} : Multiset ℤ)) ∧
            ∀ s : Gal(New.Ω / cmCompositum F d), New.IsFrob A w_t.q s⁻¹ →
              New.GaloisRep.PolyKillsAt G.ρ A s
                (carayolHeckePoly u.q (New.ιℓ (a_T u)) (New.ιℓ (a_S u)))) := by
  let u₀ : New.FinPlace F := New.inducedPrime (p := ℓ) τ₀.embedding
  let T_approx : Finset (New.FinPlace F) := Option.elim opt {u₀} fun w_t ↦ {u₀, w_t.below F}
  have hT_S : ∀ v ∈ T_approx, v ∉ S := fun v hv ↦ by
    cases opt with
    | none => simp only [T_approx, Option.elim_none, Finset.mem_singleton] at hv; exact hv ▸ hu₀_S
    | some w_t =>
      simp only [T_approx, Option.elim_some, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hu₀_S
      · exact (hopt w_t rfl).1
  have hT_split : ∀ v ∈ T_approx, D.IsSplitAtFinPlace v := fun v hv ↦ by
    cases opt with
    | none => simp only [T_approx, Option.elim_none, Finset.mem_singleton] at hv; exact hv ▸ hu₀_split
    | some w_t =>
      simp only [T_approx, Option.elim_some, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hu₀_split
      · exact (hopt w_t rfl).2.1
  obtain ⟨f₁, ω₁, hf₁, hf₁_ne, haT₁, haS₁, hω₁, hω₁_unr, hω₁_val⟩ :=
    exists_indefQuatForm_with_centralChar φ hw_ge hw_wt hK_open S hK_max hf_D hf_ne a_T a_S ha_T ha_S
  let ω_D : New.AlgHeckeChar F :=
    algHeckeChar_of_indefQuatCentralChar hw_ge hw_wt hK_open hf₁ hf₁_ne ω₁.val.1 hω₁
  obtain ⟨_, 𝒪', K'', φ', f_D', S', hK''_open, hK''_le, hT_S', hSS', hmax', hf'_mem, hf'_one, ha_all, hω'⟩ :=
    exists_shifted_eigenform_all_phi φ hK_open hK_le S hK_max hf₁ hf₁_ne a_T a_S haT₁ haS₁ hω₁
      T_approx hT_S hT_split
  have hf'_ne : f_D' ≠ 0 := fun h0 ↦ hf'_one (by rw [h0]; rfl)
  obtain ⟨v₀, hv₀, hD_ram⟩ := hram
  have hram' : D.ramFinPlaces = ∅ ∨
      ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀} :=
    Or.inr ⟨v₀, hv₀, hD_ram⟩
  let S_ram : Finset (New.FinPlace F) := {v₀}
  have hsplit_off_ram {v : New.FinPlace F} (hv : v ∉ S_ram) : D.IsSplitAtFinPlace v := by
    by_contra hns
    have hv_ram : v ∈ D.ramFinPlaces := hns
    rw [hD_ram, Set.mem_singleton_iff] at hv_ram
    exact hv (by simp [S_ram, hv_ram])
  let S_ω : Finset (New.FinPlace F) := S ∪ S_ram
  have hω_unr : ∀ v : New.FinPlace F, v ∉ S_ω → New.CharUnramifiedAt ω_D.val.1 v := fun v hv ↦
    hω₁_unr v (fun h ↦ hv (Finset.mem_union_left _ h)) (hsplit_off_ram fun h ↦ hv (Finset.mem_union_right _ h))
  have hu₀_S' : u₀ ∉ S' := hT_S' u₀ (by cases opt <;> simp [T_approx])
  obtain ⟨B⟩ := exists_carayol_matched_levelCover hdeg hindef hram' hw_wt hK''_open hK''_le φ' S' hmax'
    hf'_mem hf'_one ω_D (fun _ ↦ rfl) hω' S_ω hω_unr hu₀_S' hu₀_split hu₀_sib hchi opt
    (fun w_t h ↦ ⟨hT_S' _ (by simp [T_approx, h]), (hopt w_t h).2⟩) hopt_ok
  obtain ⟨bundle⟩ := carayolGeomCoverBundle_of_matchedLevel hdeg hindef w hK''_le φ' S' hmax' f_D' ω_D a_T a_S opt B
  obtain ⟨ρ, ε, hρ, hρ_good₀, hρ_jump₀, hρ_good, hρ_ell_occ⟩ :=
    carayolKugaSatoWoodsHoleProp_of_geomCover carayolGPrimeTraceInterfaceEWP_proved ℓ F hdeg D τ₀
      hsplit hindef hram' w k hk hw_ge hw3 hw_wt 𝒪' K'' hK''_open hK''_le S' φ' hmax' d hchi
      B.w₁ B.hw₁ (φ' (B.w₁.below F) B.hw₁_sp) (hmax' (B.w₁.below F) B.hw₁_sp B.hw₁_S') f_D' hf'_mem hf'_ne
      ω_D hω' a_T a_S (fun v φ_v hm ↦ (ha_all v φ_v hm).1) (fun v φ_v hm z g ↦ (ha_all v φ_v hm).2 z g)
      B.χ_base B.hχ_cm B.hχ_conj B.hχ_ω B.hext B.K₀ B.hK₀o B.hK₀_neat B.hK₀_iw B.hK₀_fac
      B.S_most B.Good_E B.hGood_props B.hχ_sheet B.hK₀_split hu₀_S' hu₀_split hu₀_sib B.hu₀_w1 B.hu₀_p
      hu₀_wt bundle
  have hω_most_unr : ∀ v : New.FinPlace F, v ∉ B.S_most → New.CharUnramifiedAt ω_D.val.1 v :=
    fun v hv ↦ hω₁_unr v (fun hS ↦ hv (B.hS_most_le (hSS' hS)))
      (by by_contra hns; exact hv (B.hS_most_ram v hns))
  have hω_most_val : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v → v ∉ B.S_most →
      (ω_D.val.1 (New.locIdele v (New.uniformizer v)) : ℂ) = a_S v :=
    fun v hsp hv ↦ hω₁_val v hsp fun hS ↦ hv (B.hS_most_le (hSS' hS))
  obtain ⟨G, hG_away, hG_ell⟩ := carayol_etaUntwist_padicRep_to_galRep_at hdeg hram' hk hw_ge hchi
    ω_D hω_most_unr hω_most_val B.χ_base B.hχ_cm B.hχ_conj B.Good_E B.hGood_most
    (fun wE hwE ↦ (B.hGood_props wE hwE).2.2.2.2.2.2.2.2.2)
    ρ hρ hρ_good₀ hρ_jump₀ hρ_good hρ_ell_occ
  refine ⟨G, fun w_t hw_opt A hA ↦ ⟨fun hwℓ ↦ ?_, fun u huℓ hu_sib hu_ind hu_sp hu_wt hw_bel ↦ ?_⟩⟩
  · have hwE : w_t ∈ B.Good_E := B.hopt_mem w_t hw_opt
    have ht := hopt w_t hw_opt
    exact hG_away w_t hwE hwℓ ht.2.1 ht.2.2.2.2.2
      (hω₁_unr (w_t.below F) ht.1 ht.2.1) (hω₁_val (w_t.below F) ht.2.1 ht.1) A hA
  · have hwE : w_t ∈ B.Good_E := B.hopt_mem w_t hw_opt
    have ht := hopt w_t hw_opt
    exact hG_ell u huℓ hu_sib hu_ind hu_sp hu_wt w_t hwE hw_bel ht.2.2.2.2.1
      (hw_bel ▸ ht.2.2.2.2.2) A hA

/-- **Unconditional Split-Prime Carayol CM Realization Theorem**. -/
theorem carayolSplitPrimeCMRealizationProp_unconditional : CarayolSplitPrimeCMRealizationProp := by
  intro ℓ _ _ F _ _ _ _ hGood D τ₀ hsplit hindef hram φ k hk w hw_ge hw3 hw_wt 𝒪 K
    hK_open hK_le S hK_max f_D hf_D hf_ne a_T a_S ha_T ha_S hu₀_S hu₀_split hu₀_wt
    d _ hchi
  have hdeg : 2 ≤ Module.finrank ℚ F := hGood.two_le_finrank
  have hu₀_sib : HasSiblingPlace (New.inducedPrime (p := ℓ) τ₀.embedding) :=
    hasSiblingPlace_of_goodBase hGood _
  have : NumberField.IsCMField (cmCompositum F d) := cmCompositum_isCMField F d
  obtain ⟨h₀, -⟩ := exists_partialGalRep_at_opt_ok hdeg hindef hram φ hk hw_ge hw3 hw_wt
    hK_open hK_le S hK_max hf_D hf_ne a_T a_S ha_T ha_S hu₀_S hu₀_split hu₀_sib hu₀_wt hchi none
    (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
  refine ⟨carayol_galRepData_of_forall_avoid_place hdeg hk (Or.inr hram) h₀ ?_ ?_⟩
  · intro v hsp hvS hvℓ hsib hchi_v wE hw_bel hst hq
    obtain ⟨h₁, hh₁⟩ := exists_partialGalRep_at_opt_ok hdeg hindef hram φ hk hw_ge hw3 hw_wt
      hK_open hK_le S hK_max hf_D hf_ne a_T a_S ha_T ha_S hu₀_S hu₀_split hu₀_sib hu₀_wt hchi (some wE)
      (fun w_t hw_t ↦ by obtain rfl := Option.some.inj hw_t; exact ⟨hw_bel ▸ hvS, hw_bel ▸ hsp, hw_bel ▸ hsib, hw_bel ▸ hchi_v, hst, hw_bel ▸ hq⟩)
      (fun w_t hw_t ↦ by obtain rfl := Option.some.inj hw_t; exact Or.inl (hw_bel ▸ hvℓ))
    refine ⟨h₁, fun A hA ↦ ?_⟩
    have hres := (hh₁ wE rfl A hA).1 (hw_bel ▸ hvℓ)
    exact ⟨hres.1, fun s hs ↦ by simpa [hw_bel] using hres.2 s hs⟩
  · intro u huℓ hu_sib hu_ind hu_sp huS hu_wt wE hw_bel hst hq
    let w₀ : New.FinPlace (cmCompositum F d) := New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)
    have hw₀_bel : w₀.below F = u := by
      rw [← hu_ind]; ext x
      change algebraMap (𝓞 F) (𝓞 _) x ∈ (New.placeOfEmb (New.ιℓ.toRingHom.comp (cmEmbAt F d τ₀))).asIdeal ↔
        x ∈ (New.placeOfEmb (New.ιℓ.toRingHom.comp τ₀.embedding)).asIdeal
      rw [New.mem_placeOfEmb, New.mem_placeOfEmb]
      have hcomp : cmEmbAt F d τ₀ (algebraMap F _ (x : F)) = τ₀.embedding (x : F) := by
        simpa [HilbertModularForms.realEmb, InfinitePlace.embedding_of_isReal_apply] using (cmEmbAt_spec d τ₀).1 (x : F)
      change ‖New.ιℓ (cmEmbAt F d τ₀ (algebraMap F _ (x : F)))‖ < 1 ↔ ‖New.ιℓ (τ₀.embedding (x : F))‖ < 1
      rw [hcomp]
    have hchi_u : New.chiK d u.q.minFac = 1 := by
      rwa [carayol_minFac_eq_of_mem (Fact.out : ℓ.Prime) huℓ]
    rcases cmCompositum_places_above_eq_pair (hw_bel.trans hw₀_bel.symm) with rfl | rfl
    · obtain ⟨h₁, hh₁⟩ := exists_partialGalRep_at_opt_ok hdeg hindef hram φ hk hw_ge hw3 hw_wt
        hK_open hK_le S hK_max hf_D hf_ne a_T a_S ha_T ha_S hu₀_S hu₀_split hu₀_sib hu₀_wt hchi (some w₀)
        (fun w_t hw_t ↦ by obtain rfl := Option.some.inj hw_t; exact ⟨hw₀_bel ▸ huS, hw₀_bel ▸ hu_sp, hw₀_bel ▸ hu_sib, hw₀_bel ▸ hchi_u, hst, hw₀_bel ▸ hq⟩)
        (fun w_t hw_t ↦ by obtain rfl := Option.some.inj hw_t; exact Or.inr rfl)
      exact ⟨h₁, fun A hA ↦ (hh₁ w₀ rfl A hA).2 u huℓ hu_sib hu_ind hu_sp hu_wt hw₀_bel⟩
    · have hst₀ : star w₀ ≠ w₀ := by simpa [star_star] using hst.symm
      have hq₀ : w₀.q = u.q := by
        have hnorm : (star w₀).q = w₀.q := by
          have heq : (star w₀).asIdeal = w₀.asIdeal.map (starRingAut : 𝓞 _ ≃+* 𝓞 _).toRingHom := by
            ext x
            rw [New.mem_star_place,
              Ideal.mem_map_iff_of_surjective (starRingAut : 𝓞 _ ≃+* 𝓞 _).toRingHom starRingAut.surjective]
            exact ⟨fun h ↦ ⟨star x, h, by simp⟩, fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; simpa using hy⟩
          show Ideal.absNorm (star w₀).asIdeal = Ideal.absNorm w₀.asIdeal
          rw [heq, Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
          exact Nat.card_congr (Ideal.quotientEquiv w₀.asIdeal (w₀.asIdeal.map (starRingAut : 𝓞 _ ≃+* 𝓞 _).toRingHom)
            starRingAut rfl).toEquiv.symm
        exact hnorm.symm.trans hq
      obtain ⟨h₁, hh₁⟩ := exists_partialGalRep_at_opt_ok hdeg hindef hram φ hk hw_ge hw3 hw_wt
        hK_open hK_le S hK_max hf_D hf_ne a_T a_S ha_T ha_S hu₀_S hu₀_split hu₀_sib hu₀_wt hchi (some w₀)
        (fun w_t hw_t ↦ by obtain rfl := Option.some.inj hw_t; exact ⟨hw₀_bel ▸ huS, hw₀_bel ▸ hu_sp, hw₀_bel ▸ hu_sib, hw₀_bel ▸ hchi_u, hst₀, hw₀_bel ▸ hq₀⟩)
        (fun w_t hw_t ↦ by obtain rfl := Option.some.inj hw_t; exact Or.inr rfl)
      obtain ⟨h₂, hh₂⟩ := carayolPartialGalRep_conj_star h₁ (w₀ := w₀) (u₀ := u) fun A hA ↦
        let hres := (hh₁ w₀ rfl A hA).2 u huℓ hu_sib hu_ind hu_sp hu_wt hw₀_bel
        ⟨hres.1, hres.2.2⟩
      exact ⟨h₂, fun A hA ↦ ⟨(hh₂ A hA).1, fun h_eq ↦ absurd h_eq.symm hst₀, (hh₂ A hA).2⟩⟩

/-- **Unconditional Carayol Split-Prime Shimura Theorem**: seals `CarayolSplitPrimeShimuraProp`
with zero remaining hypotheses. -/
theorem carayolSplitPrimeShimuraProp_unconditional : CarayolSplitPrimeShimuraProp :=
  carayolSplitPrimeShimura_of_cmSplitPrimeRealization carayolSplitPrimeCMRealizationProp_unconditional

end UnconditionalCarayol

end Lib.HilbertGalois.Carayol
