module

public import Lib.HilbertGalois.Carayol.CarayolLevelCoverMatchDef
public import Lib.HilbertGalois.Carayol.CarayolWoodsHoleBridge
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux3
import Lib.HilbertGalois.Carayol.CarayolConcreteCurve
import Lib.HilbertGalois.Carayol.CarayolCongruenceFactorization
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGalois
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqCoreAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoWordBase
import Lib.HilbertGalois.Carayol.CarayolKugaSatoWordBaseAux

/-!
# Construction of `CarayolGeomCoverBundle`

Assembles `CarayolGeomCoverBundle` from `CarayolMatchedLevelBundle`:
* `CarayolSplitPlaceDatum` at every `wE ∈ B.Good_E`,
* `carayolDeepGraphClosure_splitCoverGeom`, `carayolDeepGraphClosure_exists_finite_dense`, and
  `carayolSplitCoverGeom_congruenceRelation`,
* `carayol_splitCovers_commute`,
* `carayolLevelCover_wordGaloisCover_withBase`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section BundleBuild

private lemma prime_pow_eq_iff {p₁ f₁ p₂ f₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hf₁ : 1 ≤ f₁) (heq : p₁ ^ f₁ = p₂ ^ f₂) : p₁ = p₂ ∧ f₁ = f₂ := by
  have hdvd : p₁ ∣ p₂ := hp₁.dvd_of_dvd_pow (heq ▸ dvd_pow_self p₁ (by omega))
  have hp : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hdvd
  subst hp
  exact ⟨rfl, Nat.pow_right_injective hp₁.two_le heq⟩

private lemma heckeIsogElem_eq_intGenElem {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {v₁ : New.FinPlace F} {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ}
    (g : CarayolIntSplitGen D K v₁ d χ₀ a_T a_S) (j : CarayolIntGenIdx g) :
    (if h : g.gen.isT then
      carayolHeckeIsogElem (f := g.f) g.hp g.hdvd g.hcop g.gen.w g.gen.hstar g.gen.φ_v
        (cast (by simp [CarayolIntGenIdx, h]) j : CarayolDim1Subspace (g.gen.w.below F)).1
     else
      carayolHeckeIsogElem (f := g.f) g.hp g.hdvd g.hcop g.gen.w g.gen.hstar g.gen.φ_v ⊤) =
    carayolIntGenElem g j := by
  unfold carayolIntGenElem
  split_ifs with h
  · let L' : CarayolDim1Subspace (g.gen.w.below F) := cast (by simp [CarayolIntGenIdx, h]) j
    change carayolHeckeIsogElem (f := g.f) g.hp g.hdvd g.hcop g.gen.w g.gen.hstar g.gen.φ_v L'.1 = _
    unfold carayolHeckeIsogElem
    have hne0 : L'.1 ≠ ⊥ := fun h0 ↦ by have := L'.2; rw [h0, finrank_bot] at this; omega
    have hne2 : L'.1 ≠ ⊤ := fun h2 ↦ by
      have := L'.2; rw [h2, finrank_top, Module.finrank_fin_fun] at this; omega
    simp [hne0, hne2, L']
  · unfold carayolHeckeIsogElem
    have hne0 : (⊤ : Submodule (New.ResField (g.gen.w.below F)) (Fin 2 → New.ResField (g.gen.w.below F))) ≠ ⊥ := by
      intro h0
      have h1 : (1 : Fin 2 → New.ResField (g.gen.w.below F)) ∈
          (⊥ : Submodule (New.ResField (g.gen.w.below F)) (Fin 2 → New.ResField (g.gen.w.below F))) := by
        rw [← h0]; trivial
      rw [Submodule.mem_bot] at h1
      exact one_ne_zero (congrFun h1 0)
    simp [hne0]

private def mkCoverDataAt {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
    {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
      carayolLieDet (F := F) α_lev ∉ w.asIdeal}
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ]
    (hR_alg : algebraMap (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ =
      (cmEmbAt F d τ₀).comp (carayolLevelLocRing D d S_bad pkg.r
        (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)))
        α_lev hw_lev).val.toRingHom)
    (ν : ℕ) {p₀ f₀ : ℕ} (hp₀ : p₀.Prime) (hf₀ : 1 ≤ f₀) {b₀ : ℤ}
    (hdvd₀ : (p₀ : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (hcop₀ : IsCoprime (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (w : New.FinPlace (cmCompositum F d)) (hw_p₀ : (p₀ : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hβ_w₀ : carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hw_q_pf₀ : w.q = p₀ ^ f₀) (hstar : star w ≠ w)
    (hw_not_neg : w ∉ carayolSplitNegHalf (F := F) d Q pkg.b)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hmax_v : ∀ x : D.atFinPlace (w.below F), x ∈ D.localOrder 𝒪 (w.below F) ↔
      ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt (w.below F)),
        M.map (algebraMap (New.LocInt (w.below F)) (New.LocField (w.below F))) = φ_v x)
    (hφ_w : ∀ z, z ∈ localCarayolOrder 𝒪 d w ↔
      ∀ i j, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
    (hφ_st : ∀ z, z ∈ localCarayolOrder 𝒪 d (star w) ↔
      ∀ i j, carayolSplitMatIso (F := F) (D := D) d (star w) ((star_place_below_eq w).symm ▸ φ_v) z i j ∈ New.LocInt (star w))
    (hα_unit : ∀ w' : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w'.asIdeal) →
      carayolEvalAtE D _ w' (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w' ∧
      carayolEvalAtE D _ w' (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w')
    [Fintype (CarayolDim1Subspace w)]
    (G : CarayolSimilSplitCoverGeom F (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev)
      (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) w)
    {ι : Type} [Finite ι] (pts : ι → CarayolSimilModuliPoint F D d ν)
    (pt : ι → (New.specOver (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev) ℂ ⟶ G.W))
    (h_dense : New.IsDenseFamily (fun i ↦ (pt i).left))
    (hπ : ∀ i, pt i ≫ G.π₁ = L.datumPt hR_alg ν (pts i))
    (huT : ∀ i (L' : CarayolDim1Subspace (w.below F)),
      pt i ≫ G.uT (carayolSplitDim1Equiv w G.hwE_q L') =
        L.datumPt hR_alg ν ((pts i).act (carayolHeckeIsogElem (f := f₀) hp₀ hdvd₀ hcop₀ w hstar φ_v L'.1)))
    (huS : ∀ i, pt i ≫ G.uS () =
      L.datumPt hR_alg ν ((pts i).act (carayolHeckeIsogElem (f := f₀) hp₀ hdvd₀ hcop₀ w hstar φ_v ⊤))) :
    let R' := carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev
    haveI : IsNoetherianRing R' := (carayolLevelLocRing_properties hw_lev).1
    CarayolSimilSplitCoverDataAt (F := F) R' (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν)
      (cmCompositum F d) (w.below F) :=
  let 𝓡 := carayolLevelLocRing D d S_bad pkg.r
    (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev
  have _ : IsNoetherianRing 𝓡 := (carayolLevelLocRing_properties hw_lev).1
  G.toCoverDataAt
    (by
      intro p f _ A hA hR_A hval_p hvq
      exact carayolSplitCoverGeom_cong_common L hR_alg ν hp₀ hf₀ hdvd₀ hcop₀ w hw_p₀ hβ_w₀
        hw_q_pf₀ hstar hw_not_neg φ_v hmax_v hφ_w hφ_st hα_unit G pts pt h_dense hπ huT huS A hA
        hR_A hval_p (G.hwE_q.trans hvq) (algebraMap (CommRingCat.of 𝓡) New.Ω ⁻¹' A.nonunits)
        fun a_int ha ↦ A.mem_nonunits_iff.mpr <| by
          rw [← IsScalarTower.algebraMap_apply (𝓞 (cmCompositum F d)) 𝓡 New.Ω,
            IsScalarTower.algebraMap_apply (𝓞 (cmCompositum F d)) (cmCompositum F d) New.Ω]
          exact (hA a_int).mpr ha)
    (by
      intro ℓ' _ A hA hR_A f hwq
      have h_ell_w : (ℓ' : 𝓞 (cmCompositum F d)) ∈ w.asIdeal := by
        have hpow : (ℓ' : 𝓞 (cmCompositum F d)) ^ f ∈ w.asIdeal := by
          rw [← Nat.cast_pow, ← hwq]; exact Ideal.absNorm_mem w.asIdeal
        exact w.isPrime.mem_of_pow_mem f hpow
      have hval_ell : A.valuation ℓ' < 1 := by simpa using (hA ℓ').mpr h_ell_w
      exact carayolSplitCoverGeom_cong_common L hR_alg ν hp₀ hf₀ hdvd₀ hcop₀ w hw_p₀ hβ_w₀
        hw_q_pf₀ hstar hw_not_neg φ_v hmax_v hφ_w hφ_st hα_unit G pts pt h_dense hπ huT huS A hA
        hR_A hval_ell hwq _ fun a_int ha ↦ by
          change A.valuation (algebraMap 𝓡 New.Ω (algebraMap (𝓞 (cmCompositum F d)) 𝓡 a_int)) < 1
          rw [← IsScalarTower.algebraMap_apply (𝓞 (cmCompositum F d)) 𝓡 New.Ω,
            IsScalarTower.algebraMap_apply (𝓞 (cmCompositum F d)) (cmCompositum F d) New.Ω]
          exact (hA a_int).mpr ha)

/-- Builds `CarayolGeomCoverBundle` from `B : CarayolMatchedLevelBundle`. -/
theorem carayolGeomCoverBundle_of_matchedLevel {ℓ d : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (hdeg : 2 ≤ Module.finrank ℚ F) {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (w : QuatWeight F)
    {𝒪' : D.QuatOrder} {K'' : Subgroup D.QuatAdelic} (hK''_le : K'' ≤ D.adelicOrderUnits 𝒪')
    (φ' : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (S' : Finset (New.FinPlace F))
    (hmax' : ∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S' →
      IsMaximalCompactAt D K'' v (φ' v hv))
    (f_D' : IndefQuatFn D τ₀ w) (ω_D : New.AlgHeckeChar F)
    (a_T a_S : New.FinPlace F → ℂ)
    (opt : Option (New.FinPlace (cmCompositum F d)))
    (B : CarayolMatchedLevelBundle ℓ d D τ₀ hindef w 𝒪' K'' φ' S' f_D' ω_D opt) :
    letI : Algebra (cmCompositum F d) ℂ := (cmEmbAt F d τ₀).toAlgebra
    Nonempty (CarayolGeomCoverBundle ℓ F D τ₀ hindef 𝒪' K'' φ' d B.w₁
      (φ' (B.w₁.below F) B.hw₁_sp) B.K₀ w B.χ_base a_T a_S B.Good_E) := by
  classical
  let E := cmCompositum F d
  let _ : Algebra E ℂ := (cmEmbAt F d τ₀).toAlgebra
  let _ := B.pkg.hfinJ; let _ := B.pkg.hModI
  let ν := kugaSatoExp w
  let dY := ν * carayolAbelianDim F + 1
  let 𝓡 := carayolLevelLocRing D d S' B.pkg.r
    (Nat.card (carayolBaseDualQuot 𝒪' d B.pkg.P_pel.α B.Q B.pkg.b (B.pkg.r ^ 2 * B.pkg.N₀))) B.α_lev B.hw_lev
  let 𝒦 := carayolExtraLevelStab 𝒪' d B.pkg.P_pel.α B.Q B.pkg.b (B.pkg.r ^ 2 * B.pkg.N₀)
    (B.pkg.r ^ B.pkg.i_cut) B.s B.a
  have hR_props := carayolLevelLocRing_properties B.hw_lev
  have _ : IsNoetherianRing 𝓡 := hR_props.1
  let _ : Algebra 𝓡 ℂ := ((cmEmbAt F d τ₀).comp 𝓡.val.toRingHom).toAlgebra
  have hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp 𝓡.val.toRingHom := rfl
  have _ : New.Variety.HasProjEmbedding (B.L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom :=
    carayolLevelCover_kugaSato_hasProjEmbedding B.L ν
  have ⟨_, _, _, _⟩ := carayol_kugaSato_smoothOfRelativeDimension_and_charted B.L.G_Y ν
  have hmax_at {u : New.FinPlace E} (hsp : D.IsSplitAtFinPlace (u.below F)) (huS : u.below F ∉ S') :
      (∀ z, z ∈ localCarayolOrder 𝒪' d u ↔ ∀ i j, carayolSplitMatIso (F := F) (D := D) d u (φ' (u.below F) hsp) z i j ∈ New.LocInt u) ∧
      (∀ z, z ∈ localCarayolOrder 𝒪' d (star u) ↔
        ∀ i j, carayolSplitMatIso (F := F) (D := D) d (star u) ((star_place_below_eq u).symm ▸ φ' (u.below F) hsp) z i j ∈ New.LocInt (star u)) := by
    refine ⟨fun z ↦ carayolSplitMatIso_localOrder_iff hK''_le (hmax' (u.below F) hsp huS) z, fun z ↦ ?_⟩
    have hc : ∀ {v₁ v₂ : New.FinPlace F} (h : v₂ = v₁) {φ_v : D.atFinPlace v₂ ≃ₐ[New.LocField v₂] Matrix (Fin 2) (Fin 2) (New.LocField v₂)},
        IsMaximalCompactAt D K'' v₂ φ_v → IsMaximalCompactAt D K'' v₁ (h ▸ φ_v) := by rintro _ _ rfl _ h; exact h
    exact carayolSplitMatIso_localOrder_iff hK''_le (hc (star_place_below_eq u).symm (hmax' (u.below F) hsp huS)) z
  -- Per-good-place `CarayolSplitPlaceDatum`, `CarayolDeepGraphClosure`, `CarayolSimilSplitCoverGeom`, `CarayolSimilSplitCoverDataAt`
  let mkSp (wE : New.FinPlace E) (hwE : wE ∈ B.Good_E) : CarayolSplitPlaceDatum B.pkg B.s B.a :=
    let hgp := B.hGood_props wE hwE
    let hp_ex := (wE.below F).asIdeal.exists_prime_and_absNorm_eq_pow
    let p := hp_ex.choose; let f := hp_ex.choose_spec.choose
    have hp_memF : (p : 𝓞 F) ∈ (wE.below F).asIdeal := hp_ex.choose_spec.choose_spec.2.1
    have hp : p.Prime := hp_ex.choose_spec.choose_spec.2.2.1
    have hqf : (wE.below F).q = p ^ f := hp_ex.choose_spec.choose_spec.2.2.2
    have hf : 1 ≤ f := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ (wE.below F).one_lt_q.ne' (by rw [hqf, h0, pow_zero])
    have hchi_p : New.chiK d p = 1 := by
      rw [← carayol_minFac_eq_of_mem hp hp_memF]; exact hgp.2.2.2.2.2.2.2.1
    have hp_memE : (p : 𝓞 E) ∈ wE.asIdeal := by simpa [New.FinPlace.mem_comap] using hp_memF
    let hb := exists_carayol_split_root_at_place (F := F) (d := d) hp hchi_p hp_memE
    { w := wE, p := p, f := f, b₀ := hb.choose, hp := hp, hf := hf
      hdvd := hb.choose_spec.1, hcop := hb.choose_spec.2.1, hw_p := hp_memE, hβ_w := hb.choose_spec.2.2
      hstar := hgp.2.2.2.2.1, hw_q := hgp.2.2.2.2.2.1
      hfin_w := inferInstance, hfin_v := inferInstance
      φ_v := φ' (wE.below F) hgp.1
      hφ_w := (hmax_at hgp.1 hgp.2.1).1, hφ_st := (hmax_at hgp.1 hgp.2.1).2
      hK_in := (B.hGood_K_in_out wE hwE).1, hK_out := (B.hGood_K_in_out wE hwE).2 }
  let mkM (wE : New.FinPlace E) (hwE : wE ∈ B.Good_E) :=
    Nat.mul_pos (Nat.mul_pos (mkSp wE hwE).hM_γ (mkSp wE hwE).hM_γ) B.hM_lev
  let mkN (wE : New.FinPlace E) (hwE : wE ∈ B.Good_E) :=
    carayolDeepSubgroup 𝒪' d B.pkg.P_pel.α B.Q B.pkg.b (N₁ := B.pkg.r ^ 2 * B.pkg.N₀)
      (m_b := B.pkg.r ^ B.pkg.i_cut) (a := B.a) (mkM wE hwE)
  have hfinN (wE : New.FinPlace E) (hwE : wE ∈ B.Good_E) : Finite (𝒦 ⧸ mkN wE hwE) :=
    finite_quot_carayolDeepSubgroup 𝒪' d B.pkg.P_pel.α B.Q B.pkg.b (mkM wE hwE)
  let mkC (wE : New.FinPlace E) (hwE : wE ∈ B.Good_E) :=
    let _ := hfinN wE hwE
    let _ : Fintype (CarayolDim1Subspace (wE.below F)) := (mkSp wE hwE).hfin_v
    (Nonempty.some inferInstance : CarayolDeepGraphClosure B.L hR_alg ν (mkM wE hwE)
      (carayolSimilTowerPairs 𝒦 (mkN wE hwE) (mkSp wE hwE).legs))
  choose G_w hW_w hπ_w huT_w huS_w using fun (wE : { x // x ∈ B.Good_E }) ↦
    let _ := hfinN wE.1 wE.2
    let _ : Fintype (CarayolDim1Subspace (wE.1.below F)) := (mkSp wE.1 wE.2).hfin_v
    carayolDeepGraphClosure_splitCoverGeom hdeg B.L hR_alg ν B.hK_open B.hK_neat B.hα_unit
      B.hM_lev B.hlev_base B.hlev_extra (mkSp wE.1 wE.2) (mkC wE.1 wE.2)
  let mkCov (wE : New.FinPlace E) (hwE : wE ∈ B.Good_E) :
      CarayolSimilSplitCoverDataAt (F := F) 𝓡 (B.L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) E (wE.below F) :=
    let sp := mkSp wE hwE
    let _ := hfinN wE hwE
    let C := mkC wE hwE; let G := G_w ⟨wE, hwE⟩
    let hgp := B.hGood_props wE hwE
    let hdense_ex := carayolDeepGraphClosure_exists_finite_dense hdeg B.L hR_alg ν (mkM wE hwE) B.hK_open C
    let _ : Finite hdense_ex.choose := hdense_ex.choose_spec.choose
    let pts := hdense_ex.choose_spec.choose_spec.choose
    have hdense' : New.IsDenseFamily fun i ↦ (C.point (pts i) ≫ eqToHom (hW_w ⟨wE, hwE⟩).symm).left := by
      have hcast : ∀ {X Y : Over (Spec (CommRingCat.of 𝓡))} (h : X = Y) (f : hdense_ex.choose → (New.specOver 𝓡 ℂ ⟶ Y)),
          New.IsDenseFamily (fun i ↦ (f i).left) → New.IsDenseFamily (fun i ↦ (f i ≫ eqToHom h.symm).left) := by
        rintro _ _ rfl f hf; simpa using hf
      exact hcast (hW_w ⟨wE, hwE⟩) (fun i ↦ C.point (pts i)) hdense_ex.choose_spec.choose_spec.choose_spec
    have hw_q_pf : wE.q = sp.p ^ sp.f := hgp.2.2.2.2.2.1.trans
      (wE.below F).asIdeal.exists_prime_and_absNorm_eq_pow.choose_spec.choose_spec.2.2.2
    have hmax_v := localOrder_eq_mat_of_isMaximalCompactAt hK''_le (hmax' (wE.below F) hgp.1 hgp.2.1)
    mkCoverDataAt B.L hR_alg ν sp.hp sp.hf sp.hdvd sp.hcop wE sp.hw_p sp.hβ_w
      hw_q_pf sp.hstar (B.hGood_R wE hwE).2.2 sp.φ_v hmax_v sp.hφ_w sp.hφ_st B.hα_unit G
      pts (fun i ↦ C.point (pts i) ≫ eqToHom (hW_w ⟨wE, hwE⟩).symm) hdense'
      (fun i ↦ (Category.assoc _ _ _).trans (hπ_w ⟨wE, hwE⟩ (pts i)))
      (fun i L' ↦ (Category.assoc _ _ _).trans (huT_w ⟨wE, hwE⟩ (pts i) L'))
      (fun i ↦ (Category.assoc _ _ _).trans (huS_w ⟨wE, hwE⟩ (pts i)))
  refine ⟨{
    R := 𝓡, G := B.L.G_Y
    hR_w0 := fun A hA ↦ hR_props.2.2.2.2 _ B.hw0_good.1 B.hw0_good.2 A hA
    hR_good := fun wE hwE A hA ↦ hR_props.2.2.2.2 wE (B.hGood_R wE hwE).1 (B.hGood_R wE hwE).2.1 A hA
    cover := mkCov
    hcover_wE := fun _ _ ↦ rfl
    hcomm_cover := fun n {wE₁} hwE₁ {wE₂} hwE₂ T₁ S₁ T₂ S₂ hT₁ hS₁ hT₂ hS₂ ↦ by
      let _ := hfinN wE₁ hwE₁; let _ := hfinN wE₂ hwE₂
      have hdisj : (mkSp wE₁ hwE₁).w.below F ≠ (mkSp wE₂ hwE₂).w.below F ∨
          (mkSp wE₂ hwE₂).w = star (mkSp wE₁ hwE₁).w ∨ mkSp wE₁ hwE₁ = mkSp wE₂ hwE₂ := by
        by_cases hb : wE₁.below F = wE₂.below F
        · rcases cmCompositum_places_above_eq_pair hb.symm with rfl | hst
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl hst)
        · exact Or.inl hb
      exact carayol_splitCovers_commute hdeg B.L hR_alg ν B.hK_open B.hK_neat B.hα_unit
        B.hM_lev B.hlev_base B.hlev_extra (mkSp wE₁ hwE₁) rfl (mkC wE₁ hwE₁) (G_w ⟨wE₁, hwE₁⟩)
        (hW_w ⟨wE₁, hwE₁⟩) (hπ_w ⟨wE₁, hwE₁⟩) (huT_w ⟨wE₁, hwE₁⟩) (huS_w ⟨wE₁, hwE₁⟩)
        (mkSp wE₂ hwE₂) rfl (mkC wE₂ hwE₂) (G_w ⟨wE₂, hwE₂⟩)
        (hW_w ⟨wE₂, hwE₂⟩) (hπ_w ⟨wE₂, hwE₂⟩) (huT_w ⟨wE₂, hwE₂⟩) (huS_w ⟨wE₂, hwE₂⟩)
        hdisj hT₁ hS₁ hT₂ hS₂
    wordCover := fun {σ} gen _ h_good h_split h_phi h_b {A} _ eig h_corr S_words c_w {ι_b} I_b a_b h_b_ad hh_b_int N_glob _ α ↦ by
      let mkGenDat (s : σ) : CarayolWordGenDatum B.L hR_alg ν ℓ :=
        let wE := (gen s).gen.w; let hwE := h_good s
        let sp := mkSp wE hwE; let C := mkC wE hwE; let G := G_w ⟨wE, hwE⟩
        let _ : Fintype (CarayolIntGenIdx (gen s)) := Fintype.ofFinite _
        let _ := hfinN wE hwE
        let e := carayolSplitDim1Equiv wE sp.hw_q
        let idx : CarayolIntGenIdx (gen s) → CarayolLegIdx (CarayolDim1Subspace (wE.below F)) Unit :=
          fun j ↦ if h : (gen s).gen.isT then .inr (.inl (cast (by simp [CarayolIntGenIdx, h, wE]) j)) else .inr (.inr ())
        let u_g : CarayolIntGenIdx (gen s) → (G.W ⟶ B.L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) :=
          fun j ↦ if h : (gen s).gen.isT then G.uT (e (cast (by simp [CarayolIntGenIdx, h, wE]) j)) else G.uS ()
        let es (n : ℕ) := carayol_kugaSato_eichler_shimura_away_and_at_ell (F := F) (E := E) (ℓ := ℓ)
          (d := dY) G.π₁ G.uT G.uS G.hG G.hinvT G.hinvS n
        let T_op (n : ℕ) := if hn : n < 2 * dY + 1 then eig.T ⟨n, hn⟩ s else
          if (gen s).gen.isT then es n |>.choose else (es n).choose_spec.choose
        { I_g := CarayolLegIdx (CarayolDim1Subspace (wE.below F)) Unit
          J_g := CarayolIntGenIdx (gen s), idx := idx, legs := sp.legs
          M_γ := sp.M_γ, hM_γ := sp.hM_γ
          M_g := sp.M_γ * sp.M_γ * B.M_lev, hM_g := mkM wE hwE
          N_g := mkN wE hwE, hN_g := rfl
          legs_stab := sp.legs_stab, legs_scale := sp.legs_scale
          legs_mem_order := fun j ↦ (adelicCarayolOrder 𝒪' d).nsmul_mem (sp.legs_mem_order (idx j)) _
          legs_inv_ann := fun j ↦ sp.legs_inv_ann (idx j)
          hN_le := sp.deep_le_legCore B.hM_lev B.hlev_base B.hlev_extra
          C_g := C, W_g := G.W, hW_g := hW_w ⟨wE, hwE⟩, π_g := G.π₁, u_g := u_g
          hπ_g := hπ_w ⟨wE, hwE⟩
          hu_g := fun pt j ↦ by
            dsimp only [u_g, idx, CarayolSplitPlaceDatum.legs, carayolIsogLegs, carayolGenLegToElem]
            split_ifs with h
            · exact huT_w ⟨wE, hwE⟩ pt (cast (by simp [CarayolIntGenIdx, h, wE]; rfl) j)
            · exact huS_w ⟨wE, hwE⟩ pt
          T_op := T_op
          hT_op := fun n ↦ by
            have hT_rew {Op} (hOp : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n G.π₁ G.uT Op)
                (h : (gen s).gen.isT = true) :
                IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n G.π₁ u_g Op := by
              have hsum : (∑ j : CarayolIntGenIdx (gen s), ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n).map (u_g j).op).hom) =
                  ∑ L' : CarayolDim1Subspace wE, ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n).map (G.uT L').op).hom := by
                refine Fintype.sum_equiv ((Equiv.cast (by simp [CarayolIntGenIdx, h, wE])).trans e) _ _ fun j ↦ ?_
                simp [u_g, h, Equiv.cast_apply]
              simpa [IsCorrespondenceOperator, hsum] using hOp
            have hS_rew {Op} (hOp : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n G.π₁ G.uS Op)
                (h : (gen s).gen.isT = false) :
                IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n G.π₁ u_g Op := by
              have hsum : (∑ j : CarayolIntGenIdx (gen s), ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n).map (u_g j).op).hom) =
                  ∑ j : Unit, ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n).map (G.uS j).op).hom := by
                refine Fintype.sum_equiv (Equiv.cast (by simp [CarayolIntGenIdx, h])) _ _ fun j ↦ ?_
                simp [u_g, h]
              simpa [IsCorrespondenceOperator, hsum] using hOp
            dsimp only [T_op]; by_cases hn : n < 2 * dY + 1
            · simp only [hn, ↓reduceDIte]
              by_cases ht : (gen s).gen.isT = true
              · exact hT_rew ((h_corr ⟨n, hn⟩ s).1 ht) ht
              · have hf : (gen s).gen.isT = false := Bool.eq_false_iff.mpr ht
                exact hS_rew ((h_corr ⟨n, hn⟩ s).2 hf) hf
            · simp only [hn, ↓reduceDIte]
              by_cases ht : (gen s).gen.isT = true
              · simp only [ht]; exact hT_rew (es n).choose_spec.choose_spec.1 ht
              · simp only [ht]
                have hf : (gen s).gen.isT = false := Bool.eq_false_iff.mpr ht
                exact hS_rew (es n).choose_spec.choose_spec.2.1 hf }
      have hlegs_eq (s : σ) (j : CarayolIntGenIdx (gen s)) :
          (mkGenDat s).legs ((mkGenDat s).idx j) = carayolIntGenElem (gen s) j := by
        let wE := (gen s).gen.w; let hwE := h_good s; let sp := mkSp wE hwE
        have hpf : (gen s).p = sp.p ∧ (gen s).f = sp.f := by
          have hf1 : 1 ≤ (gen s).f := Nat.one_le_iff_ne_zero.mpr fun h0 ↦
            (wE.below F).one_lt_q.ne' (by rw [(gen s).hq, h0, pow_zero])
          have hq2 : (wE.below F).q = sp.p ^ sp.f :=
            (wE.below F).asIdeal.exists_prime_and_absNorm_eq_pow.choose_spec.choose_spec.2.2.2
          exact prime_pow_eq_iff (gen s).hp sp.hp hf1 ((gen s).hq.symm.trans hq2)
        have hφ_eq : (gen s).gen.φ_v = sp.φ_v := h_phi s
        obtain ⟨hchi_s, hpE_s, hb_s⟩ := h_b s
        have hb_eq : (gen s).b = sp.b₀ := by
          rw [hb_s]
          have hchoose : ∀ {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (h : p₁ = p₂)
              (hchi₁ : New.chiK d p₁ = 1) (hchi₂ : New.chiK d p₂ = 1)
              (hpE₁ : (p₁ : 𝓞 E) ∈ wE.asIdeal) (hpE₂ : (p₂ : 𝓞 E) ∈ wE.asIdeal),
              (exists_carayol_split_root_at_place (F := F) (d := d) hp₁ hchi₁ hpE₁).choose =
                (exists_carayol_split_root_at_place (F := F) (d := d) hp₂ hchi₂ hpE₂).choose := by
            rintro _ _ _ _ rfl _ _ _ _; rfl
          exact hchoose (gen s).hp sp.hp hpf.1 hchi_s (hpf.1 ▸ hchi_s) hpE_s (hpf.1 ▸ hpE_s)
        have hgen_match : (if h : (gen s).gen.isT then
            carayolHeckeIsogElem (f := sp.f) sp.hp sp.hdvd sp.hcop wE sp.hstar sp.φ_v
              (cast (by simp [CarayolIntGenIdx, h, wE]) j : CarayolDim1Subspace (wE.below F)).1
            else carayolHeckeIsogElem (f := sp.f) sp.hp sp.hdvd sp.hcop wE sp.hstar sp.φ_v ⊤) =
            (if h : (gen s).gen.isT then
              carayolHeckeIsogElem (f := (gen s).f) (gen s).hp (gen s).hdvd (gen s).hcop wE (gen s).gen.hstar (gen s).gen.φ_v
                (cast (by simp [CarayolIntGenIdx, h, wE]) j : CarayolDim1Subspace (wE.below F)).1
            else carayolHeckeIsogElem (f := (gen s).f) (gen s).hp (gen s).hdvd (gen s).hcop wE (gen s).gen.hstar (gen s).gen.φ_v ⊤) := by
          rcases hpf with ⟨hp_eq, hf_eq⟩
          have h_eq : ∀ {p₁ p₂ f₁ f₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) {b₁ b₂ : ℤ}
              (h1 : p₁ = p₂) (h2 : f₁ = f₂) (h3 : b₁ = b₂) (hd₁ hd₂ hc₁ hc₂) (hs₁ hs₂)
              (φ₁ φ₂ : D.atFinPlace (wE.below F) ≃ₐ[New.LocField (wE.below F)] Matrix (Fin 2) (Fin 2) (New.LocField (wE.below F))),
              φ₁ = φ₂ → ∀ A, carayolHeckeIsogElem (f := f₁) (b := b₁) hp₁ hd₁ hc₁ wE hs₁ φ₁ A =
                carayolHeckeIsogElem (f := f₂) (b := b₂) hp₂ hd₂ hc₂ wE hs₂ φ₂ A := by
            rintro _ _ _ _ _ _ _ _ rfl rfl rfl _ _ _ _ _ _ _ _ rfl _; rfl
          split_ifs <;> exact h_eq sp.hp (gen s).hp hp_eq.symm hf_eq.symm hb_eq.symm _ _ _ _ _ _ sp.φ_v (gen s).gen.φ_v hφ_eq.symm _
        refine (show (mkGenDat s).legs ((mkGenDat s).idx j) = _ by
          dsimp only [mkGenDat, CarayolSplitPlaceDatum.legs, carayolIsogLegs, carayolGenLegToElem]
          split_ifs <;> rfl).trans (hgen_match.trans (heckeIsogElem_eq_intGenElem (gen s) j))
      let cM : Fin ν → 𝓞 E := fun i ↦ (N_glob : 𝓞 E) ^ 2 * α i
      obtain ⟨I, hI₀, C, hfinC, hCK', hCι, hCact, hCρ, hCΛ, hc, hu, hdeep, hβ, hhol, himm⟩ :=
        carayolLevelCover_wordGaloisCover_withBase hdeg B.L hR_alg ν B.hK_open B.hK_neat B.hα_unit
          B.hM_lev B.hlev_base B.hlev_extra gen eig mkGenDat (fun _ ↦ rfl) hlegs_eq
          (fun n s ↦ by dsimp only [mkGenDat]; rw [dite_eq_left_of_eq_true (eq_true n.2)]) S_words c_w I_b a_b h_b_ad hh_b_int cM
      refine ⟨I, hI₀, C, hfinC, 𝒪', B.pkg.P_pel.α, B.Q, B.pkg.b, hCK'.trans B.hK_eq, hCι, hCact, hCρ, hCΛ,
        hc, ?_, ?_, hβ, hhol, himm⟩
      · intro q x
        have hcm (i : Fin ν) : 2 * cM i = 2 * (N_glob : 𝓞 E) ^ 2 * α i := (mul_assoc 2 _ _).symm
        have h := hu q x; simp only [hcm] at h; exact h
      · intro q hq n hn; rw [← B.hK_eq]; convert hdeep q hq n hn using 1 }⟩

end BundleBuild

end Lib.HilbertGalois.Carayol
