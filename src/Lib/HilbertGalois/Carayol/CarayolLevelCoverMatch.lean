module

public import Lib.HilbertGalois.Carayol.CarayolLevelCoverMatchDef
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux12
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux3
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux4
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisNeat
import Lib.HilbertGalois.Carayol.CarayolLevelCoverMatchAux
import Lib.HilbertGalois.Carayol.CarayolLevelCoverMatchAux2
import Lib.HilbertGalois.Carayol.CarayolLevelCoverMatchPrep
import Lib.HilbertGalois.Carayol.CarayolLevelCoverMatchSplit
import Lib.HilbertGalois.Carayol.CarayolLevelCoverPeel2
import Lib.HilbertGalois.Carayol.CarayolLevelCoverProIwahori
import Lib.HilbertGalois.Carayol.CarayolSimilEtaUntwistEval

/-!
# Matched Level Cover Constructor (`exists_carayol_matched_levelCover`)

Constructs `CarayolMatchedLevelBundle` for any `opt = none`, `opt = some w_t` away from `ℓ`, or
`opt = some w₀`, wiring `exists_carayolMatchPrepData`, `exists_carayol_extraLevel_proIwahori`,
`carayolCongrLevelStab_le_neatK0`, and `exists_carayol_levelCoverDatum`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix
open scoped NumberField Matrix Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section MatchedLevelConstructor

/-- **Master level-matched `CarayolLevelCoverDatum` constructor** for `opt = none`,
`opt = some w_t` away from `ℓ`, or `opt = some w₀`. -/
theorem exists_carayol_matched_levelCover {ℓ d k : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (hdeg : 2 ≤ Module.finrank ℚ F) {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hsplit : D.IsSplitAtInfPlace τ₀} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hram : D.ramFinPlaces = ∅ ∨ ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀})
    {w : QuatWeight F} (hw_wt : ∀ τ, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    {𝒪' : D.QuatOrder} {K'' : Subgroup D.QuatAdelic}
    (hK''_open : IsOpen (K'' : Set D.QuatAdelic)) (hK''_le : K'' ≤ D.adelicOrderUnits 𝒪')
    (φ' : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (S' : Finset (New.FinPlace F))
    (hmax' : ∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S' →
      IsMaximalCompactAt D K'' v (φ' v hv))
    {f_D' : IndefQuatFn D τ₀ w} (hf'_mem : f_D' ∈ IndefQuatForms D τ₀ hsplit w K'')
    {z₀ : UpperHalfPlane} (hf'_one : f_D' z₀ 1 ≠ 0)
    (ω_D : New.AlgHeckeChar F)
    (hω_type_val : ∀ τ : InfinitePlace F, ω_D.val.2.toAdd τ.embedding = 2 - (k : ℤ))
    (hω' : ∀ (c : (New.𝔸f F)ˣ) z g,
      f_D' z (g * carayolQuatScalarUnit D c) = (ω_D.val.1 c : ℂ) • f_D' z g)
    (S_ω : Finset (New.FinPlace F))
    (hω_unr : ∀ v : New.FinPlace F, v ∉ S_ω → New.CharUnramifiedAt ω_D.val.1 v)
    (hu₀_S' : New.inducedPrime (p := ℓ) τ₀.embedding ∉ S')
    (hu₀_split : D.IsSplitAtFinPlace (New.inducedPrime (p := ℓ) τ₀.embedding))
    (hu₀_sib : HasSiblingPlace (New.inducedPrime (p := ℓ) τ₀.embedding))
    (hchi : New.chiK d ℓ = 1)
    (opt : Option (New.FinPlace (cmCompositum F d)))
    (hopt : ∀ w_t, opt = some w_t →
      w_t.below F ∉ S' ∧ D.IsSplitAtFinPlace (w_t.below F) ∧
      HasSiblingPlace (w_t.below F) ∧ New.chiK d (w_t.below F).q.minFac = 1 ∧
      star w_t ≠ w_t ∧ w_t.q = (w_t.below F).q)
    (hopt_ok : ∀ w_t, opt = some w_t →
      (ℓ : 𝓞 F) ∉ (w_t.below F).asIdeal ∨ w_t = New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)) :
    Nonempty (CarayolMatchedLevelBundle ℓ d D τ₀ hindef w 𝒪' K'' φ' S' f_D' ω_D opt) := by
  classical
  obtain ⟨P⟩ := exists_carayolMatchPrepData hdeg hindef hram hw_wt hK''_open hK''_le φ' S' hmax'
    hf'_one ω_D hω_type_val hω' S_ω hω_unr hu₀_S' hu₀_split hchi opt hopt hopt_ok
  let E := cmCompositum F d
  let u₀ : New.FinPlace F := New.inducedPrime (p := ℓ) τ₀.embedding
  let w₀ : New.FinPlace E := New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)
  have hf'_ne : f_D' ≠ 0 := fun h0 ↦ hf'_one (by rw [h0]; rfl)
  have hℓ_prime : ℓ.Prime := Fact.out
  have hQ_prime : ∀ q ∈ P.Q, q.Prime := fun q hq ↦ (P.hQ q hq).1
  have hb_cop : ∀ q ∈ P.Q, IsCoprime (carayolHalfInt F d - (P.b q : 𝓞 E))
      (star (carayolHalfInt F d) - (P.b q : 𝓞 E)) := fun q hq ↦ (P.hb q hq).2
  let _ := P.pkg.hfinJ; let _ := P.pkg.hfinI
  let J₀ := carayolBaseDualQuot 𝒪' d P.pkg.P_pel.α P.Q P.pkg.b (P.pkg.r ^ 2 * P.pkg.N₀)
  let M_bq : ℕ := P.pkg.r ^ P.pkg.i_cut * Nat.card J₀
  have hr_pos : 0 < P.pkg.r := by have := P.pkg.hr3; omega
  have hM_bq_pos : 0 < M_bq := Nat.mul_pos (pow_pos hr_pos _) Nat.card_pos
  let M_congr : ℕ := P.p_neat * P.M_base * P.p₁
  have hM_congr_pos : 0 < M_congr := Nat.mul_pos (Nat.mul_pos P.hp_prime.pos P.hM_base_pos) P.hp₁.pos
  choose m hm_pos hm_ge using fun w' : New.FinPlace E ↦ exists_pos_pow_uniformizer_div_nat_mem w' hM_congr_pos
  have hmax_at {u : New.FinPlace E} (hsp : D.IsSplitAtFinPlace (u.below F)) (huS : u.below F ∉ S') :
      (∀ z, z ∈ localCarayolOrder 𝒪' d u ↔
        ∀ i j, carayolSplitMatIso (F := F) (D := D) d u (φ' (u.below F) hsp) z i j ∈ New.LocInt u) ∧
      (∀ z, z ∈ localCarayolOrder 𝒪' d (star u) ↔
        ∀ i j, carayolSplitMatIso (F := F) (D := D) d (star u)
          (star_place_below_eq u ▸ φ' (u.below F) hsp) z i j ∈ New.LocInt (star u)) := by
    refine ⟨fun z ↦ carayolSplitMatIso_localOrder_iff hK''_le (hmax' (u.below F) hsp huS) z, fun z ↦ ?_⟩
    have hc : ∀ {v₁ v₂ : New.FinPlace F} (h : v₁ = v₂) {φ_v : D.atFinPlace v₂ ≃ₐ[New.LocField v₂]
        Matrix (Fin 2) (Fin 2) (New.LocField v₂)},
        IsMaximalCompactAt D K'' v₂ φ_v → IsMaximalCompactAt D K'' v₁ (h ▸ φ_v) := by rintro _ _ rfl _ h; exact h
    exact carayolSplitMatIso_localOrder_iff hK''_le (hc (star_place_below_eq u) (hmax' (u.below F) hsp huS)) z
  obtain ⟨α_lev, s, a, hα_ne, hα_mem, ha_tor, hstab_iff⟩ :=
    exists_carayol_extraLevel_proIwahori 𝒪' d P.pkg.P_pel.α P.Q P.b P.W_congr m (fun w' _ ↦ hm_pos w') P.hW_not_neg
      P.w₁ P.hw₁_not_W P.hsw₁_not_W (P.hW_peel_not_neg P.w₁ P.hw₁_peel)
      (P.hnot_neg_of_p1 (by rw [star_place_below_eq]; exact P.hp₁_w1F))
      (φ' (P.w₁.below F) P.hw₁_sp) (hmax_at P.hw₁_sp P.hw₁_S').1 (hmax_at P.hw₁_sp P.hw₁_S').2
      P.w₂ P.hw₂_W P.hsw₂_W P.hw₂_Q (φ' (P.w₂.below F) P.hw₂_sp)
      (hmax_at P.hw₂_sp P.hw₂_S').1 (hmax_at P.hw₂_sp P.hw₂_S').2
  have ha_tor' : ∀ j : Fin s, carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (α_lev : E)) * a j ∈
      carayolSelfDualAdelicLat 𝒪' d P.pkg.P_pel.α P.Q P.pkg.b := P.hpkg_b.symm ▸ ha_tor
  obtain ⟨-, hM_bq_Q, hM_bq_kill, M_lev, hM_lev, hlev_base, hlev_extra⟩ :=
    carayolLevelCover_baseQuot_and_M_lev hQ_prime P.pkg hα_ne a ha_tor'
  let K₀ := carayolCongrLevelStab 𝒪' d P.pkg.P_pel.α P.Q P.b
    (P.pkg.r ^ 2 * P.pkg.N₀) (P.pkg.r ^ P.pkg.i_cut) P.W_congr m P.hW_not_neg
  have hK₀_le_neat : K₀ ≤ carayolNeatK0 𝒪' K'' ω_D.val.1 P.χ_base.val.1 P.w₁ P.p_neat :=
    carayolCongrLevelStab_le_neatK0 hK''_le hf'_mem.2.1 hf'_ne hω' P.χ_base P.w₁ P.p_neat P.hp_prime
      hQ_prime P.hb P.hp_Q P.hχ_neg P.hM_base_pos P.hcongr_le P.hp₁ P.hp₁_w1F P.W_peel P.hw₁_peel
      P.hW_peel_not_neg P.hW_peel_other_neg P.hW_peel_props P.w₂ P.hw₂_Q
      (φ' (P.w₂.below F) P.hw₂_sp) (hmax' (P.w₂.below F) P.hw₂_sp P.hw₂_S')
      P.W_congr m P.hW_not_neg P.hW_disj P.hw₂_W P.hsw₂_W P.hW_congr_mem (fun w' _ ↦ hm_ge w')
  have hK_eq : carayolExtraLevelStab 𝒪' d P.pkg.P_pel.α P.Q P.pkg.b
      (P.pkg.r ^ 2 * P.pkg.N₀) (P.pkg.r ^ P.pkg.i_cut) s a =
      carayolProIwahoriLevel P.w₁ (φ' (P.w₁.below F) P.hw₁_sp) K₀ := by
    ext k; rw [P.hpkg_b]; exact (hstab_iff (P.pkg.r ^ 2 * P.pkg.N₀) (P.pkg.r ^ P.pkg.i_cut) k).trans
      ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  have hK_open := isOpen_carayolExtraLevelStab hindef 𝒪' d P.pkg.P_pel.α P.Q P.pkg.b
    (P.pkg.r ^ 2 * P.pkg.N₀) P.pkg.r P.pkg.i_cut s P.pkg.compat.hN₁ hα_ne ha_tor'
  have hK₀_open : IsOpen (K₀ : Set (carayolSimilAdelic D d)) := isOpen_subgroup_of_le hK_open (hK_eq ▸ fun _ hk ↦ hk.1)
  let hK₀_neat : CarayolGPrimeNeatLevel D 𝒪' d K₀ := carayolGPrimeNeatLevel_mono hK₀_le_neat P.hNeatK0
  have hK_neat : CarayolGPrimeNeatLevel D 𝒪' d (carayolExtraLevelStab 𝒪' d P.pkg.P_pel.α P.Q P.pkg.b
      (P.pkg.r ^ 2 * P.pkg.N₀) (P.pkg.r ^ P.pkg.i_cut) s a) :=
    carayolGPrimeNeatLevel_mono (hK_eq ▸ fun _ hk ↦ hk.1) hK₀_neat
  have hM_bq_kill_b : ∀ l ∈ carayolAdelicDualLat' 𝒪' d P.pkg.P_pel.α P.Q P.b
      (P.pkg.r ^ 2 * P.pkg.N₀) (P.pkg.r ^ P.pkg.i_cut),
      M_bq • l ∈ carayolSelfDualAdelicLat 𝒪' d P.pkg.P_pel.α P.Q P.b := P.hpkg_b ▸ hM_bq_kill
  have hM_bq_w1 : (M_bq : 𝓞 E) ∉ P.w₁.asIdeal := fun hm ↦
    not_mem_of_coprime_nat (P.hp₁.coprime_iff_not_dvd.mpr P.hp₁_not_Mbq)
      P.hp₁_w1F (Ideal.mem_comap.mpr (by simpa only [map_natCast] using hm))
  have hw₀_good_gp : CarayolGoodPlace D d S' P.pkg.r (Nat.card J₀) w₀ :=
    ⟨ℓ, hℓ_prime, P.hℓ_w₀, hchi, P.pkg.hQr ℓ P.hℓQ, P.pkg.hQJ ℓ P.hℓQ, P.hw₀_below ▸ hu₀_sib,
      P.hw₀_below ▸ hu₀_S', P.hw₀_below ▸ hu₀_split⟩
  have hw₀_lie : carayolLieDet (F := F) α_lev ∉ w₀.asIdeal :=
    carayolLieDet_notMem_of_splitPos hα_mem P.hW_not_neg (P.hW_peel_not_neg P.w₁ P.hw₁_peel)
      (P.hnot_neg_of_p1 (by rw [star_place_below_eq]; exact P.hp₁_w1F)) P.hℓQ P.hℓ_w₀ P.hmem_w₀
      (fun h ↦ (P.hW_disj w₀ h).1 P.hw₀_peel)
      (fun h ↦ P.hp₁_not_Sbad P.hp₁_w1F (P.hT_bad (by rw [← h, P.hw₀_below]; exact P.hu₀_T)))
      (fun h ↦ P.hp₁_not_Sbad P.hp₁_w1F
        (P.hT_bad (by rw [← star_place_below_eq P.w₁, ← h, P.hw₀_below]; exact P.hu₀_T)))
  have hw_lev : ∃ wE, CarayolGoodPlace D d S' P.pkg.r (Nat.card J₀) wE ∧ carayolLieDet (F := F) α_lev ∉ wE.asIdeal :=
    ⟨w₀, hw₀_good_gp, hw₀_lie⟩
  obtain ⟨L⟩ := exists_carayol_levelCoverDatum hdeg P.pkg hα_ne a ha_tor' hw_lev
  have hlie_fin : {w' : New.FinPlace E | carayolLieDet (F := F) α_lev ∈ w'.asIdeal}.Finite := by
    have hne : Ideal.span {carayolLieDet (F := F) α_lev} ≠ ⊥ :=
      Ideal.span_singleton_eq_bot.not.mpr fun h0 ↦ hw₀_lie (h0 ▸ w₀.asIdeal.zero_mem)
    exact (Ideal.finite_factors hne).subset fun w' hw' ↦ Ideal.dvd_span_singleton.mpr hw'
  let S_lie : Finset (New.FinPlace F) := hlie_fin.toFinset.image (New.FinPlace.below F)
  have : NeZero P.p_neat := ⟨P.hp_prime.ne_zero⟩; have : NeZero P.Q_χ := ⟨P.hQ_χ_pos.ne'⟩
  have : NeZero M_bq := ⟨hM_bq_pos.ne'⟩; have : NeZero P.pkg.r := ⟨hr_pos.ne'⟩
  let S_most : Finset (New.FinPlace F) :=
    S' ∪ P.S_χ ∪ P.S_ram ∪ {P.w₁.below F} ∪ (New.finite_natCast_mem (K := F) P.p_neat).toFinset ∪
      (New.finite_natCast_mem (K := F) P.Q_χ).toFinset ∪ P.S_Q ∪
      (New.finite_natCast_mem (K := F) P.pkg.r).toFinset ∪
      (New.finite_natCast_mem (K := F) M_bq).toFinset ∪
      (P.W_congr.image (New.FinPlace.below F)) ∪ S_lie
  let Good_base (wE : New.FinPlace E) : Prop :=
    D.IsSplitAtFinPlace (wE.below F) ∧ wE.below F ∉ S_most ∧ (ℓ : 𝓞 F) ∉ (wE.below F).asIdeal ∧
    HasSiblingPlace (wE.below F) ∧ New.chiK d (wE.below F).q.minFac = 1 ∧
    star wE ≠ wE ∧ wE.q = (wE.below F).q
  let Good_E : Set (New.FinPlace E) := {wE | Good_base wE ∨ opt = some wE}
  have hS_mem {v : New.FinPlace F} :
      v ∈ S' ∨ v ∈ P.S_χ ∨ v ∈ P.S_ram ∨ v = P.w₁.below F ∨
      v ∈ (New.finite_natCast_mem (K := F) P.p_neat).toFinset ∨
      v ∈ (New.finite_natCast_mem (K := F) P.Q_χ).toFinset ∨
      v ∈ P.S_Q ∨
      v ∈ (New.finite_natCast_mem (K := F) P.pkg.r).toFinset ∨
      v ∈ (New.finite_natCast_mem (K := F) M_bq).toFinset ∨
      v ∈ P.W_congr.image (New.FinPlace.below F) ∨
      v ∈ S_lie → v ∈ S_most := by
    intro h; simp only [S_most, Finset.mem_union, Finset.mem_singleton]; tauto
  have h_not_Mbq_W (wE : New.FinPlace E) (hwE : wE ∈ Good_E) :
      (M_bq : 𝓞 E) ∉ wE.asIdeal ∧ wE ∉ P.W_congr ∧ star wE ∉ P.W_congr ∧ wE ≠ P.w₁ ∧ star wE ≠ P.w₁ ∧
      wE.below F ∉ S' ∧ D.IsSplitAtFinPlace (wE.below F) ∧ star wE ≠ wE := by
    rcases hwE with hgb | hopt_eq
    · have hm := hgb.2.1
      have hMbqF : (M_bq : 𝓞 F) ∉ (wE.below F).asIdeal := fun h ↦
        hm (hS_mem (by right; right; right; right; right; right; right; right; left
                       exact (New.finite_natCast_mem (K := F) M_bq).mem_toFinset.mpr h))
      refine ⟨fun h ↦ hMbqF (Ideal.mem_comap.mpr (by simpa only [map_natCast] using h)),
        fun h ↦ hm (hS_mem (by right; right; right; right; right; right; right; right; right; left
                               exact Finset.mem_image_of_mem _ h)),
        fun h ↦ hm (hS_mem (by right; right; right; right; right; right; right; right; right; left
                               exact star_place_below_eq wE ▸ Finset.mem_image_of_mem _ h)),
        fun h ↦ hm (hS_mem (by right; right; right; left; exact congrArg (New.FinPlace.below F) h)),
        fun h ↦ hm (hS_mem (by right; right; right; left; rw [← star_place_below_eq wE, h])),
        fun h ↦ hm (hS_mem (Or.inl h)), hgb.1, hgb.2.2.2.2.2.1⟩
    · obtain ⟨q, hq, hqw, -⟩ := P.hopt_Qb wE hopt_eq
      have hMbq : (M_bq : 𝓞 E) ∉ wE.asIdeal := fun hm ↦
        not_mem_of_coprime_nat ((hQ_prime q hq).coprime_iff_not_dvd.mpr (hM_bq_Q q hq)) hqw hm
      have hpeel := P.hwt_peel wE hopt_eq
      exact ⟨hMbq, fun h ↦ (P.hW_disj wE h).1 hpeel,
        fun h ↦ (P.hW_disj (star wE) h).2 (by simpa [star_star] using hpeel),
        fun h ↦ P.hp₁_not_Sbad P.hp₁_w1F (P.hT_bad (by rw [← h]; exact P.hopt_T wE hopt_eq)),
        (P.hW_peel_props wE hpeel).2.2.2.2.2.1, (hopt wE hopt_eq).1, (hopt wE hopt_eq).2.1,
        (hopt wE hopt_eq).2.2.2.2.1⟩
  refine ⟨{
    Q := P.Q, h2Q := P.h2Q, hQ := P.hQ, b := P.b, χ_base := P.χ_base
    hχ_cm := P.hχ_cm, hχ_conj := P.hχ_conj, hχ_ω := P.hχ_ext, hext := P.hSimil_ne
    pkg := P.pkg, hpkg_b := P.hpkg_b, hα_unit := P.hα_unit
    w₁ := P.w₁, hw₁ := P.hw₁_star, hw₁_sp := P.hw₁_sp, hw₁_S' := P.hw₁_S'
    K₀ := K₀, hK₀o := hK₀_open, hK₀_neat := hK₀_neat
    hK₀_iw := fun M hM _ hdet ↦ carayolCongrLevelStab_mem_d1ToSimil_proIwahori hK''_le hQ_prime hb_cop
      hM_bq_pos hM_bq_kill_b (φ' (P.w₁.below F) P.hw₁_sp) (hmax' (P.w₁.below F) P.hw₁_sp P.hw₁_S')
      hM_bq_w1 P.hw₁_not_W P.hsw₁_not_W hM hdet
    hK₀_fac := fun _ hu ↦ (hK₀_le_neat hu).2.2.2.2
    α_lev := α_lev, hα_ne := hα_ne, s := s, a := a, hw_lev := hw_lev, L := L
    hK_eq := hK_eq, hK_open := hK_open, hK_neat := hK_neat
    M_lev := M_lev, hM_lev := hM_lev, hlev_base := hlev_base, hlev_extra := hlev_extra
    S_most := S_most, Good_E := Good_E
    hS_most_le := fun _ hv ↦ hS_mem (Or.inl hv)
    hS_most_ram := fun v hv ↦ hS_mem (Or.inr (Or.inr (Or.inl (P.hS_ram_mem v hv))))
    hGood_most := fun wE h1 h2 h3 h4 h5 h6 h7 ↦ Or.inl ⟨h1, h2, h3, h4, h5, h6, h7⟩
    hopt_mem := fun _ h ↦ Or.inr h
    hGood_props := fun wE hwE ↦ by
      have hp_eq : hK₀_neat.p_neat = P.p_neat := P.hp_neat_eq
      rcases hwE with hgb | hopt_eq
      · have hm := hgb.2.1
        have hχs := P.hχ_unr (star wE) fun h ↦
          hm (hS_mem (Or.inr (Or.inl (by rw [← star_place_below_eq wE]; exact h))))
        let p := (wE.below F).q.minFac
        have hp : p.Prime := Nat.minFac_prime (wE.below F).one_lt_q.ne'
        have hpF := carayol_minFac_mem_finPlace (wE.below F)
        have hpE : (p : 𝓞 E) ∈ wE.asIdeal := by simpa [New.FinPlace.mem_comap] using hpF
        obtain ⟨b', hdvd', hcop', hβ', -, -⟩ := carayolStarHalfPlaces_star_disjoint (F := F) (d := d) hp hgb.2.2.2.2.1 hpE
        have hη := carayolEtaUntwistChar_unramified P.χ_base (∑ τ : InfinitePlace F, w.detPow τ) hp hdvd' hcop' hpE hβ' hχs fun w' hw' ↦
          P.hχ_unr w' fun hw'S ↦ hm (hS_mem (by
            have hp_w'F : (p : 𝓞 F) ∈ (w'.below F).asIdeal := by simpa [New.FinPlace.mem_comap] using hw'.1
            obtain ⟨k', hk'⟩ := (carayol_prime_dvd_q_of_mem hp hp_w'F).trans (P.hQ_χ_dvd _ hw'S)
            have hQ_mem : (P.Q_χ : 𝓞 F) ∈ (wE.below F).asIdeal := by
              rw [hk', Nat.cast_mul]; exact (wE.below F).asIdeal.mul_mem_right _ hpF
            right; right; right; right; right; left
            exact (New.finite_natCast_mem (K := F) P.Q_χ).mem_toFinset.mpr hQ_mem))
        exact ⟨hgb.1, fun h ↦ hm (hS_mem (Or.inl h)), fun h ↦ hm (hS_mem (Or.inr (Or.inr (Or.inr (Or.inl h))))),
          hp_eq ▸ fun h ↦ hm (hS_mem (by
            right; right; right; right; left
            exact (New.finite_natCast_mem (K := F) P.p_neat).mem_toFinset.mpr h)),
          hgb.2.2.2.2.2.1, hgb.2.2.2.2.2.2, hgb.2.2.2.1, hgb.2.2.2.2.1, hχs, hη⟩
      · have ht := hopt wE hopt_eq; obtain ⟨q, hq, hqw, hbw⟩ := P.hopt_Qb wE hopt_eq
        have hχs := P.hχ_neg (star wE) (splitRoot_star_mem_negHalf hQ_prime hb_cop hq hqw hbw).2
        have hη := carayolEtaUntwistChar_unramified P.χ_base (∑ τ : InfinitePlace F, w.detPow τ) (hQ_prime q hq) (P.hb q hq).1 (hb_cop q hq) hqw hbw hχs
          fun w' hw' ↦ P.hχ_neg w' ⟨q, hq, hw'.1, hw'.2⟩
        exact ⟨ht.2.1, ht.1,
          fun h ↦ P.hp₁_not_Sbad P.hp₁_w1F (P.hT_bad (by rw [← h]; exact P.hopt_T wE hopt_eq)),
          hp_eq ▸ P.hp_av _ (P.hSbad_p (P.hT_bad (P.hopt_T wE hopt_eq))),
          ht.2.2.2.2.1, ht.2.2.2.2.2, ht.2.2.1, ht.2.2.2.1, hχs, hη⟩
    hχ_sheet := fun wE hwE p f hp b' hqf _ _ hmem' w' hw' ↦ by
      have hpF : (p : 𝓞 F) ∈ (wE.below F).asIdeal := by
        have hf0 : f ≠ 0 := fun h0 ↦ (wE.below F).one_lt_q.ne' (by rw [hqf, h0, pow_zero])
        exact (wE.below F).isPrime.mem_of_pow_mem f (by simpa [hqf] using Ideal.absNorm_mem (wE.below F).asIdeal)
      rcases hwE with hgb | hopt_eq
      · exact P.hχ_unr w' fun hw'S ↦ hgb.2.1 (hS_mem (by
          have hp_w'F : (p : 𝓞 F) ∈ (w'.below F).asIdeal := by simpa [New.FinPlace.mem_comap] using hw'.1
          obtain ⟨k', hk'⟩ := (carayol_prime_dvd_q_of_mem hp hp_w'F).trans (P.hQ_χ_dvd _ hw'S)
          have hQ_mem : (P.Q_χ : 𝓞 F) ∈ (wE.below F).asIdeal := by
            rw [hk', Nat.cast_mul]; exact (wE.below F).asIdeal.mul_mem_right _ hpF
          right; right; right; right; right; left
          exact (New.finite_natCast_mem (K := F) P.Q_χ).mem_toFinset.mpr hQ_mem))
      · obtain ⟨q, hq, hqw, hbw⟩ := P.hopt_Qb wE hopt_eq
        have hqp : q = p := by
          have hqF : (q : 𝓞 F) ∈ (wE.below F).asIdeal := by simpa [New.FinPlace.mem_comap] using hqw
          by_contra hne
          exact not_mem_of_coprime_nat ((Nat.coprime_primes (hQ_prime q hq) hp).mpr hne) hqF hpF
        subst hqp
        have hb_cong : ((b' - P.b q : ℤ) : 𝓞 E) ∈ wE.asIdeal := by
          simpa [sub_sub_sub_cancel_left] using wE.asIdeal.sub_mem hbw hmem'
        have hq_dvd : (q : ℤ) ∣ b' - P.b q := by
          by_contra hndvd
          have hcop : IsCoprime (q : ℤ) (b' - P.b q) :=
            Int.isCoprime_iff_nat_coprime.mpr (by
              simpa using (hQ_prime q hq).coprime_iff_not_dvd.mpr fun hd ↦ hndvd (Int.natCast_dvd.mpr hd))
          obtain ⟨x, y, hxy⟩ := hcop.map (Int.castRingHom (𝓞 E))
          simp only [Int.coe_castRingHom, Int.cast_natCast] at hxy
          exact (wE.asIdeal.eq_top_iff_one.not.mp wE.isPrime.ne_top)
            (hxy ▸ wE.asIdeal.add_mem (wE.asIdeal.mul_mem_left x hqw) (wE.asIdeal.mul_mem_left y hb_cong))
        obtain ⟨k', hk'⟩ := hq_dvd
        have hneg_w' : star (carayolHalfInt F d) - (P.b q : 𝓞 E) ∈ w'.asIdeal := by
          have hck : (b' : 𝓞 E) - (P.b q : 𝓞 E) = (q : 𝓞 E) * (k' : 𝓞 E) := by exact_mod_cast hk'
          rw [show star (carayolHalfInt F d) - (P.b q : 𝓞 E) =
            (star (carayolHalfInt F d) - (b' : 𝓞 E)) + (q : 𝓞 E) * (k' : 𝓞 E) by linear_combination hck]
          exact w'.asIdeal.add_mem hw'.2 (w'.asIdeal.mul_mem_right _ hw'.1)
        exact P.hχ_neg w' ⟨q, hq, hw'.1, hneg_w'⟩
    hK₀_split := fun wE hwE ↦ by
      obtain ⟨hMbq, hwW, hswW, -, -, hvS', hsp, hstar⟩ := h_not_Mbq_W wE hwE
      exact ⟨hstar, φ' (wE.below F) hsp, hmax' (wE.below F) hsp hvS', fun M hM ↦
        carayolCongrLevelStab_mem_splitUnitElem hK''_le hQ_prime hb_cop hM_bq_pos hM_bq_kill_b
          hstar (φ' (wE.below F) hsp) (hmax' (wE.below F) hsp hvS') hMbq hwW hswW hM⟩
    hu₀_w1 := fun h ↦ P.hp₁_not_Sbad P.hp₁_w1F (P.hT_bad (by rw [← h]; exact P.hu₀_T))
    hu₀_p := P.hp_neat_eq ▸ P.hp_av u₀ (P.hSbad_p (P.hT_bad P.hu₀_T))
    hw0_good := ⟨hw₀_good_gp, hw₀_lie⟩
    hGood_R := fun wE hwE ↦ by
      rcases hwE with hgb | hopt_eq
      · have hm := hgb.2.1
        let p := (wE.below F).q.minFac
        have hp : p.Prime := Nat.minFac_prime (wE.below F).one_lt_q.ne'
        have hpF := carayol_minFac_mem_finPlace (wE.below F)
        have hpE : (p : 𝓞 E) ∈ wE.asIdeal := by simpa [New.FinPlace.mem_comap] using hpF
        have hpr : ¬ p ∣ P.pkg.r := fun ⟨k', hk'⟩ ↦ hm (hS_mem (by
          have hrF : (P.pkg.r : 𝓞 F) ∈ (wE.below F).asIdeal := by
            rw [hk', Nat.cast_mul]; exact (wE.below F).asIdeal.mul_mem_right _ hpF
          right; right; right; right; right; right; right; left
          exact (New.finite_natCast_mem (K := F) P.pkg.r).mem_toFinset.mpr hrF))
        have hpJ : ¬ p ∣ Nat.card J₀ := fun h ↦ hm (hS_mem (by
          obtain ⟨k', hk'⟩ := h.trans (dvd_mul_left (Nat.card J₀) (P.pkg.r ^ P.pkg.i_cut))
          have hMF : (M_bq : 𝓞 F) ∈ (wE.below F).asIdeal := by
            dsimp only [M_bq]; rw [hk', Nat.cast_mul]; exact (wE.below F).asIdeal.mul_mem_right _ hpF
          right; right; right; right; right; right; right; right; left
          exact (New.finite_natCast_mem (K := F) M_bq).mem_toFinset.mpr hMF))
        refine ⟨⟨p, hp, hpE, hgb.2.2.2.2.1, hpr, hpJ, hgb.2.2.2.1, fun h ↦ hm (hS_mem (Or.inl h)), hgb.1⟩,
          fun hlie ↦ hm (hS_mem (by
            right; right; right; right; right; right; right; right; right; right
            exact Finset.mem_image_of_mem _ (hlie_fin.mem_toFinset.mpr hlie))),
          fun ⟨q, hq, hqw, _⟩ ↦ hm (hS_mem (by
            have hqF : (q : 𝓞 F) ∈ (wE.below F).asIdeal := by simpa [New.FinPlace.mem_comap] using hqw
            right; right; right; right; right; right; left
            exact (P.hSQ_iff (wE.below F)).mpr ⟨q, hq, hqF⟩))⟩
      · obtain ⟨q, hq, hqw, hbw⟩ := P.hopt_Qb wE hopt_eq
        obtain ⟨-, hwW, -, hne1, hsw1, hvS', hsp, -⟩ := h_not_Mbq_W wE (Or.inr hopt_eq)
        refine ⟨⟨q, hQ_prime q hq, hqw, (P.hQ q hq).2, P.pkg.hQr q hq, P.pkg.hQJ q hq,
            (hopt wE hopt_eq).2.2.1, hvS', hsp⟩,
          carayolLieDet_notMem_of_splitPos hα_mem P.hW_not_neg (P.hW_peel_not_neg P.w₁ P.hw₁_peel)
            (P.hnot_neg_of_p1 (by rw [star_place_below_eq]; exact P.hp₁_w1F)) hq hqw hbw hwW hne1
            (fun h ↦ hsw1 (by rw [h, star_star])),
          P.hpkg_b ▸ (splitRoot_star_mem_negHalf hQ_prime hb_cop hq hqw hbw).1⟩
    hGood_K_in_out := fun wE hwE ↦ by
      obtain ⟨hMbq, hwW, hswW, hne1, hsw1, -, -, -⟩ := h_not_Mbq_W wE hwE
      have hK_eq_b : carayolExtraLevelStab 𝒪' d P.pkg.P_pel.α P.Q P.b
          (P.pkg.r ^ 2 * P.pkg.N₀) (P.pkg.r ^ P.pkg.i_cut) s a =
          carayolProIwahoriLevel P.w₁ (φ' (P.w₁.below F) P.hw₁_sp) K₀ := P.hpkg_b ▸ hK_eq
      simpa only [P.hpkg_b] using carayolExtraLevelStab_K_in_out hQ_prime hb_cop hM_bq_pos hM_bq_kill_b
        hK_eq_b hMbq hwW hswW hne1 hsw1 }⟩

end MatchedLevelConstructor

end Lib.HilbertGalois.Carayol
