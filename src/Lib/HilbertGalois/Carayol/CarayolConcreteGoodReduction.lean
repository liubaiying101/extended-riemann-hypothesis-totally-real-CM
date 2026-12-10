module

public import Lib.HilbertGalois.Carayol.CarayolAnalyticTheta
public import Lib.HilbertGalois.Carayol.CarayolGoodLocalization
public import Lib.HilbertGalois.Carayol.CarayolGoodReduction
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
import Lib.HilbertGalois.Carayol.CarayolConcreteCurve
import Lib.HilbertGalois.Carayol.CarayolConcreteThetaFamily
import Lib.HilbertGalois.Carayol.CarayolCurveImmersion
import Lib.HilbertGalois.Carayol.CarayolCurveTangentBound
import Lib.HilbertGalois.Carayol.CarayolSpanningCoords

/-!
# Smooth charted Carayol Shimura curve over the good-reduction ring

From arithmetic data `(F, D, τ₀, hindef, 𝒪, d, Q, S_bad)` (`2 ≤ [F : ℚ]`, `2 ∈ Q`, `Q` splitting
in `ℚ(√-d)`), constructs:
* the good-reduction Dedekind localization ring `R = carayolGoodLocRing D d S_bad r N_T hw`,
* the smooth proper projective 1-dimensional charted Shimura curve and universal `4g`-dim
  `𝒪_B`-abelian scheme `G : CarayolGoodReductionDatum F (cmCompositum F d) R`,
* the `CarayolThetaFamily` `X` with `X.total = G.univAb` carrying a commuting `𝒪`-action,
* smooth proper charted Kuga–Sato varieties `A^ν → Spec R` for every `ν : ℕ`,
* and the dense `G'(𝔸_f) × ℍ` complex points on `G.base`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped NumberField

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Wave `3C-4c` End-to-End `G1` Assembly**: unconditionally constructs a concrete smooth proper
1-dimensional charted `CarayolGoodReductionDatum`, its `CarayolThetaFamily`, smooth proper charted
Kuga–Sato varieties `A^ν` for every `ν : ℕ`, and dense `G'(𝔸_f) × ℍ` complex points over
`R = carayolGoodLocRing`, from RAW arithmetic data `(F, D, τ₀, hindef, 𝒪, d, Q, S_bad)`. -/
theorem exists_carayol_concrete_goodReductionDatum_and_thetaFamily {D : QuatAlg F}
    {τ₀ : InfinitePlace F} (hF2 : 2 ≤ Module.finrank ℚ F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ)
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (Q : Finset ℕ) (h2Q : 2 ∈ Q) (hQ : ∀ q ∈ Q, q.Prime ∧ New.chiK d q = 1)
    (S_bad : Finset (New.FinPlace F))
    (h𝒪_max : ∀ u : New.FinPlace F, u ∉ S_bad → D.IsSplitAtFinPlace u →
      ∃ φ : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u),
        ∀ x : D.atFinPlace u, x ∈ D.localOrder 𝒪 u ↔
          ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt u),
            M.map (algebraMap (New.LocInt u) (New.LocField u)) = φ x)
    (hw_ex : ∀ r N_T : ℕ, 3 ≤ r → Odd r → (∀ q ∈ Q, ¬ q ∣ r) → (∀ q ∈ Q, ¬ q ∣ N_T) →
      ∃ w, CarayolGoodPlace D d S_bad r N_T w) :
    ∃ (_e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
      (P_pel : CarayolPELDatum F D τ₀ (cmCompositum F d))
      (b : ℕ → ℤ) (N₀ r i_cut : ℕ)
      (hw : ∃ w, CarayolGoodPlace D d S_bad r
        (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) w),
      let R := carayolGoodLocRing D d S_bad r
        (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) hw
      ∃ (G : CarayolGoodReductionDatum F (cmCompositum F d) R)
        (_hκ : G.PtIdx = (carayolSimilAdelic D d × UpperHalfPlane))
        (hfin : Finite (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀)))
        (Lg : AddSubgroup (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀)))
        (hMod : Module (𝓞 (cmCompositum F d)) (carayolLevelQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut)),
        letI := hfin; letI := hMod
        ∃ X : CarayolThetaFamily (F := F) 𝒪 d (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀)) Lg
          (carayolLevelQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut)
          (carayolDualToLevel 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut)
          G.base.left (G.base.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) R)),
          3 ≤ r ∧ Odd r ∧ (∀ q ∈ Q, ¬ q ∣ r) ∧
          (∀ q ∈ Q, ¬ q ∣ Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) ∧
          X.total = G.univAb ∧
          (∀ w : New.FinPlace (cmCompositum F d),
            CarayolGoodPlace D d S_bad r
              (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) w →
            ∀ A : New.ClosurePlace, New.IsPlaceOver A w →
              ∀ x : R, algebraMap R New.Ω x ∈ A) ∧
          ∀ ν : ℕ,
            let Y := G.toUniversalData.toIntegralCurve.kugaSato ν
            SmoothOfRelativeDimension (ν * carayolAbelianDim F + 1) Y.hom ∧
            IsProper Y.hom ∧
            New.Variety.IsCharted Y (CommRingCat.of R) ∧
            New.Variety.IsCharted Y (CommRingCat.of New.Ω) := by
  classical
  obtain ⟨e₀, P_pel, b, N₀, r, i_cut, hw, FC, hκ, hfin, Lg, hMod, X, ι, hι_fin, j,
    I_M, hIM_fin, P_M, e, B_f, Fcm, hact, hodd, eT, θ₀,
    hr3, hr_odd, hQr, hQJ, hX_tot, hPM_emb, h_over, h_dense, h_spec_uhp,
    he_ker, he_fib, he_smul, he_quat, hΛ, hθ₀, he_coords, h_hol⟩ :=
    exists_carayol_concrete_thetaFamily hF2 hindef 𝒪 d Q h2Q hQ S_bad hw_ex
  let := hι_fin
  let := hfin
  let := hMod
  let := hIM_fin
  let : Fintype (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀)) := Fintype.ofFinite _
  let J := carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀)
  let I := carayolLevelQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut
  let R := carayolGoodLocRing D d S_bad r (Nat.card J) hw
  obtain ⟨hR_noeth, hR_ic, _, _, hR_closure⟩ := carayolGoodLocRing_properties hw
  let emb : CommRingCat.of R ⟶ CommRingCat.of ℂ :=
    CommRingCat.ofHom ((cmEmbAt F d τ₀).comp R.val)
  have hemb : Function.Injective emb :=
    (RingHom.injective (cmEmbAt F d τ₀)).comp Subtype.val_injective
  have hlev_kill : ∃ i_lev : ℕ, ∀ l : I, (r ^ i_lev * Nat.card J) • l = 0 := by
    refine ⟨i_cut, fun l ↦ QuotientAddGroup.induction_on l fun ⟨y, hy⟩ ↦ ?_⟩
    have hy' : (r : ℤ) ^ i_cut • y ∈ carayolBaseDualLat 𝒪 d P_pel.α Q b (r ^ 2 * N₀) := hy
    let q : J := QuotientAddGroup.mk ⟨(r : ℤ) ^ i_cut • y, hy'⟩
    obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard q
    have hq0 : Nat.card J • q = 0 := by
      rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    have hq0_mem : Nat.card J • ((r : ℤ) ^ i_cut • y) ∈
        carayolSelfDualFrameLat 𝒪 d P_pel.α Q b 1 := by
      have h0 : (QuotientAddGroup.mk (Nat.card J • (⟨(r : ℤ) ^ i_cut • y, hy'⟩ :
          carayolBaseDualLat 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) :
          carayolBaseDualLat 𝒪 d P_pel.α Q b (r ^ 2 * N₀) ⧸
            ((carayolSelfDualFrameLat 𝒪 d P_pel.α Q b 1).comap
              (carayolBaseDualLat 𝒪 d P_pel.α Q b (r ^ 2 * N₀)).subtype).toAddSubgroup) = 0 := by
        rw [QuotientAddGroup.mk_nsmul]
        exact hq0
      exact (QuotientAddGroup.eq_zero_iff _).mp h0
    change (r ^ i_cut * Nat.card J) • (QuotientAddGroup.mk ⟨y, hy⟩ :
      carayolLevelLat 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut ⧸
        ((carayolSelfDualFrameLat 𝒪 d P_pel.α Q b 1).comap
          (carayolLevelLat 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut).subtype).toAddSubgroup) = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    change (r ^ i_cut * Nat.card J) • y ∈ carayolSelfDualFrameLat 𝒪 d P_pel.α Q b 1
    have h_eq : (r ^ i_cut * Nat.card J) • y = Nat.card J • ((r : ℤ) ^ i_cut • y) := by
      rw [mul_nsmul]
      exact congrArg (Nat.card J • ·)
        (by rw [← Nat.cast_smul_eq_nsmul ℤ (r ^ i_cut), Int.natCast_pow])
    rw [h_eq]
    exact hq0_mem
  have h_cover : ∀ s : FC.base.left,
      ∃ (w₀ : Fin 1 → ℂ) (φ : (Fin 1 → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ FC.base.left))
        (V : ValuationSubring ℂ) (arc : Spec (CommRingCat.of V) ⟶ FC.base.left)
        (k : Type) (_ : Field k) (ϑ : V →+* k) (_ : IsLocalHom ϑ),
        s ⤳ arc (IsLocalRing.closedPoint (CommRingCat.of V)) ∧
        New.IsHolomorphicImmersionAt φ w₀ ∧
        New.specMap V.subtype ≫ arc = φ w₀ ∧
        (∀ w : Fin 1 → ℂ, φ w ≫ FC.base.hom = Spec.map emb) ∧
        (∀ᶠ w : Fin 1 → ℂ in nhds w₀,
          φ w₀ (IsLocalRing.closedPoint ℂ) ⤳ φ w (IsLocalRing.closedPoint ℂ)) ∧
        (∀ (T : ModuleCat k)
            (τ : Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k T))) ⟶ FC.base.left),
          let t := New.specMap ϑ ≫ arc
          New.Variety.sqZeroReduction k (Module.Dual k T) ≫ τ = t →
          τ ≫ FC.base.hom =
            New.specMap (algebraMap k (TrivSqZeroExt k (Module.Dual k T))) ≫ t ≫ FC.base.hom →
          (∀ l : T,
            New.specMap (TrivSqZeroExt.map (Module.Dual.eval k T l)).toRingHom ≫ τ =
              New.specMap (algebraMap k (TrivSqZeroExt k k)) ≫ t →
            l = 0) →
          Module.finrank k T ≤ 1) := by
    intro s
    obtain ⟨i, v, α, hα, hs_spec, hmax⟩ :=
      exists_carayol_good_arc (fun a : ι ↦ hκ.symm.mp (j a)) h_dense s
    let n : FC.PtIdx := hκ.symm.mp (j i)
    have hκ_n : hκ.mp n = j i := by simp [n]
    let g : carayolSimilAdelic D d := (j i).1
    let z₀ : UpperHalfPlane := (j i).2
    let η_g : UpperHalfPlane → (Spec (CommRingCat.of ℂ) ⟶ FC.base.left) :=
      fun z ↦ FC.complexPts (hκ.symm.mp (g, z))
    let φ : (Fin 1 → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ FC.base.left) :=
      fun w ↦ if hw : 0 < ((z₀ : ℂ) + w 0).im then η_g ⟨(z₀ : ℂ) + w 0, hw⟩ else η_g z₀
    have hφ0 : φ 0 = FC.complexPts n := by
      simp [φ, η_g, n, g, z₀]
    have he_hol : ∀ u₀ : carayolTangentSpace F,
        New.HolomorphicAt (fun p : ℂ × carayolTangentSpace F ↦
          if hw : 0 < p.1.im then (e (hκ.symm.mp (g, ⟨p.1, hw⟩)) p.2).left
          else (e (hκ.symm.mp (g, z₀)) p.2).left) ((z₀ : ℂ), u₀) := fun u₀ ↦
      holomorphicAt_carayol_uniformisation (M := FC.base) X.embeds hPM_emb
        (fun z ↦ h_over (hκ.symm.mp (g, z)))
        (fun z u ↦ e (hκ.symm.mp (g, z)) u)
        (fun z u t ↦ carayolThetaCoord
          (carayolRescaledAction (hact (hκ.symm.mp (g, z))) (hodd (hκ.symm.mp (g, z))))
          (θ₀ (hκ.symm.mp (g, z))) ((eT (hκ.symm.mp (g, z))).symm t) u)
        (fun z u ↦ he_coords (hκ.symm.mp (g, z)) u) z₀
        (h_hol g z₀).1 (h_hol g z₀).2 u₀
    have h_imm : New.IsHolomorphicImmersionAt φ 0 :=
      carayol_uhp_family_isHolomorphicImmersionAt hindef 𝒪 d P_pel.α Q b
        (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g)
        (fun z ↦ e (hκ.symm.mp (g, z)))
        (fun z u ↦ by simpa using he_ker (hκ.symm.mp (g, z)) u)
        z₀ (h_hol g z₀).1 he_hol
    have : New.IsFullRankLattice
        (carayolBetaPeriodLattice 𝒪 d P_pel.α Q b
          (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) (hκ.mp n).1)
          (hκ.mp n).2) :=
      carayolBetaPeriodLattice_isFullRank hindef 𝒪 d P_pel.α Q b _ _
    have hrig : CarayolHasSpanningCoords (X := X)
        (New.specMap (IsLocalRing.residue v.valuationSubring) ≫ α) :=
      carayol_arc_hasSpanningCoords (τ₀ := τ₀) hr3 X hα (hact n) (hodd n) (eT n) (hΛ n) (hθ₀ n) (e n)
        (he_ker n) (he_fib n) (he_coords n)
    have _ (k_i : ι) : New.IsFullRankLattice
        (carayolBetaPeriodLattice 𝒪 d P_pel.α Q b
          (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) (j k_i).1) (j k_i).2) :=
      carayolBetaPeriodLattice_isFullRank hindef 𝒪 d P_pel.α Q b _ _
    have he_hol_all (k_i : ι) :
        New.HolomorphicAt (fun w ↦ (e (hκ.symm.mp (j k_i)) w).left) 0 := by
      have h2 := holomorphicAt_carayol_uniformisation (M := FC.base) X.embeds hPM_emb
        (fun z ↦ h_over (hκ.symm.mp ((j k_i).1, z)))
        (fun z u ↦ e (hκ.symm.mp ((j k_i).1, z)) u)
        (fun z u t ↦ carayolThetaCoord
          (carayolRescaledAction (hact (hκ.symm.mp ((j k_i).1, z)))
            (hodd (hκ.symm.mp ((j k_i).1, z))))
          (θ₀ (hκ.symm.mp ((j k_i).1, z)))
          ((eT (hκ.symm.mp ((j k_i).1, z))).symm t) u)
        (fun z u ↦ he_coords (hκ.symm.mp ((j k_i).1, z)) u) (j k_i).2
        (h_hol (j k_i).1 (j k_i).2).1 (h_hol (j k_i).1 (j k_i).2).2 0
      have hcomp := h2.comp (g := fun w : carayolTangentSpace F ↦ (((j k_i).2 : ℂ), w))
        (analyticAt_const.prod analyticAt_id)
      simpa [(j k_i).2.im_pos, Prod.mk.eta] using hcomp
    refine ⟨0, φ, v.valuationSubring, α, IsLocalRing.ResidueField v.valuationSubring,
      inferInstance, IsLocalRing.residue v.valuationSubring, inferInstance,
      hs_spec, h_imm, hα.trans hφ0.symm, ?_, ?_, ?_⟩
    · intro w
      dsimp only [φ, η_g, emb, R, J]
      split_ifs <;> exact h_over _
    · refine Filter.Eventually.of_forall fun w ↦ ?_
      rw [hφ0]
      dsimp only [φ, η_g]
      split_ifs with hw_im
      · exact h_spec_uhp i ⟨(z₀ : ℂ) + w 0, hw_im⟩
      · exact specializes_rfl
    · intro T τ
      dsimp only
      intro hred hover hinj
      exact carayol_arc_finrank_tangent_le_one e₀ hr3 h𝒪_max X
        h_dense (fun k_i ↦ h_over (hκ.symm.mp (j k_i))) (fun k_i ↦ (j k_i).2)
        (fun k_i ↦ e (hκ.symm.mp (j k_i)))
        (fun k_i u ↦ by simpa [Equiv.apply_symm_apply] using he_ker (hκ.symm.mp (j k_i)) u)
        (fun k_i c u ↦ by simpa [Equiv.apply_symm_apply] using he_smul (hκ.symm.mp (j k_i)) c u)
        he_hol_all (ηn := FC.complexPts n)
        hα (h_over n) hmax rfl hlev_kill z₀ (e n) (he_ker n) (he_fib n)
        (fun c u ↦ by rw [he_smul]; congr 2; exact congrArg Prod.snd hκ_n)
        (fun q u ↦ by rw [he_quat]; congr 2; exact congrArg Prod.snd hκ_n)
        (he_hol_all i)
        hrig T τ hred hover hinj
  obtain ⟨G, hG, hKS⟩ :=
    exists_carayol_goodReductionDatum_with_charted_kugaSato FC emb hemb h_cover
  let G' : CarayolGoodReductionDatum F (cmCompositum F d) R :=
    { toCarayolFlatClosureDatum := FC
      smooth_base := hG ▸ G.smooth_base
      charted_base := hG ▸ G.charted_base }
  have hGG' : G' = G := by
    cases G
    dsimp at hG
    cases hG
    rfl
  have hKS' : ∀ ν : ℕ,
      let Y := G'.toUniversalData.toIntegralCurve.kugaSato ν
      SmoothOfRelativeDimension (ν * carayolAbelianDim F + 1) Y.hom ∧
      IsProper Y.hom ∧
      New.Variety.IsCharted Y (CommRingCat.of R) ∧
      New.Variety.IsCharted Y (CommRingCat.of New.Ω) := fun ν ↦ by
    dsimp only
    rw [hGG']
    exact hKS ν
  exact ⟨e₀, P_pel, b, N₀, r, i_cut, hw, G',
    hκ, hfin, Lg, hMod, X, hr3, hr_odd, hQr, hQJ, hX_tot, hR_closure, hKS'⟩

end Lib.HilbertGalois.Carayol
