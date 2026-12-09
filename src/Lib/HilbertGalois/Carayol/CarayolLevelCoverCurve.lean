module

public import Lib.HilbertGalois.Carayol.CarayolLevelCoverBase
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverRing
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverStab
public import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift
import Lib.HilbertGalois.Carayol.CarayolConcreteCurve
import Lib.HilbertGalois.Carayol.CarayolCurveImmersion
import Lib.HilbertGalois.Carayol.CarayolLevelCoverClosure
import Lib.HilbertGalois.Carayol.CarayolLevelCoverSmooth
import Lib.HilbertGalois.Carayol.CarayolUniversalAbelian

/-!
# Blocker B (Part 5b): Smooth Proper Charted Level Cover `M_{K_Y} → Spec R'` & Kuga–Sato `A^ν`

Packages the smooth proper charted finite-level Carayol Shimura curve `CarayolLevelCoverDatum`
over `R' = carayolLevelLocRing` and proves `exists_carayol_levelCoverDatum`, yielding smooth
proper charted Kuga–Sato varieties `A^ν → Spec R'` for every `ν : ℕ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Complete Blocker B smooth proper charted level-cover datum `M_{K_Y} → Spec R'` over
`R' = carayolLevelLocRing` for arbitrary extra torsion level `(α_lev, a : Fin s → B_𝔸f)`. -/
structure CarayolLevelCoverDatum {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    (pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad)
    (α_lev : 𝓞 (cmCompositum F d)) (s : ℕ)
    (a : Fin s → carayolAdelicAlg D (cmCompositum F d))
    (hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
      carayolLieDet (F := F) α_lev ∉ w.asIdeal) where
  G_Y : CarayolGoodReductionDatum F (cmCompositum F d)
    (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev)
  hκ_Y : G_Y.PtIdx = (carayolSimilAdelic D d × UpperHalfPlane)
  π_base : G_Y.base.left ⟶ pkg.G.base.left
  hπ_base_hom : π_base ≫ pkg.G.base.hom = G_Y.base.hom ≫
    New.specMap (Subalgebra.inclusion (carayolGoodLocRing_le_levelLocRing hw_lev pkg.hw)).toRingHom
  hπ_pts : ∀ n, G_Y.complexPts (hκ_Y.symm.mp n) ≫ π_base = pkg.G.complexPts (pkg.hκ.symm.mp n)
  toBaseAb : letI := pkg.hfinJ; letI := pkg.hModI
    (Over.map π_base).obj G_Y.univAb ⟶ pkg.X.total
  h_gbc : letI := pkg.hfinJ; letI := pkg.hModI
    New.IsGroupBaseChange π_base toBaseAb
  y_extra : carayolSimilAdelic D d → Fin s → carayolAlg D (cmCompositum F d)
  hy_extra : ∀ g j, carayolDiagEmbE D (cmCompositum F d) (y_extra g j) *
    (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) g).x.val - a j ∈
    carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b
  σ_extra : Fin s → (𝟙_ (Over G_Y.base.left) ⟶ G_Y.univAb)
  hσ_extra_kill : ∀ j : Fin s, α_lev • σ_extra j = 0
  hσ_extra_pt : ∀ j n,
    (toUnit (Over.mk (G_Y.complexPts (hκ_Y.symm.mp n))) ≫ σ_extra j).left ≫ toBaseAb.left =
    (pkg.e (pkg.hκ.symm.mp n) (carayolBetaPeriodMap
      (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) n.1)
      n.2 (y_extra n.1 j))).left
  h_over : ∀ n, G_Y.complexPts n ≫ G_Y.base.hom =
    Spec.map (CommRingCat.ofHom ((cmEmbAt F d τ₀).comp (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev).val))
  h_sep_base_extra : ∀ {B : CommRingCat} (t₁ t₂ : Spec B ⟶ G_Y.base.left),
    t₁ ≫ G_Y.base.hom = t₂ ≫ G_Y.base.hom →
    t₁ ≫ π_base = t₂ ≫ π_base →
    (∀ j : Fin s, (t₁ ≫ (σ_extra j).left) ≫ toBaseAb.left =
      (t₂ ≫ (σ_extra j).left) ≫ toBaseAb.left) →
    t₁ = t₂
  h_orbit_iff : ∀ (z₁ z₂ : UpperHalfPlane) (g₁ g₂ : carayolSimilAdelic D d),
    carayolSimilCurveSetoid D τ₀ hindef.1 d
      (carayolExtraLevelStab 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut) s a)
      (z₁, g₁) (z₂, g₂) ↔
    G_Y.complexPts (hκ_Y.symm.mp (g₁, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) g₁ z₁)) =
    G_Y.complexPts (hκ_Y.symm.mp (g₂, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) g₂ z₂))
  h_hol : ∀ (g : carayolSimilAdelic D d) (z₀ : UpperHalfPlane),
    New.HolomorphicAt (fun w : ℂ ↦ if hw : 0 < w.im then G_Y.complexPts (hκ_Y.symm.mp (g, ⟨w, hw⟩))
      else G_Y.complexPts (hκ_Y.symm.mp (g, z₀))) (z₀ : ℂ)
  [isReduced : AlgebraicGeometry.IsReduced G_Y.base.left]
  S_Y : Type
  [hfin_S_Y : Finite S_Y]
  j_Y : S_Y → carayolSimilAdelic D d × UpperHalfPlane
  h_dense : New.IsDenseFamily (fun i : S_Y ↦ G_Y.complexPts (hκ_Y.symm.mp (j_Y i)))
  h_kugaSato : ∀ ν : ℕ,
    let Y := G_Y.toUniversalData.toIntegralCurve.kugaSato ν
    SmoothOfRelativeDimension (ν * carayolAbelianDim F + 1) Y.hom ∧
    IsProper Y.hom ∧
    New.Variety.IsCharted Y (CommRingCat.of (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev)) ∧
    New.Variety.IsCharted Y (CommRingCat.of New.Ω)

attribute [instance] CarayolLevelCoverDatum.isReduced CarayolLevelCoverDatum.hfin_S_Y

/-- **Blocker B Main Theorem**: for any base package `pkg` and extra torsion datum `(α_lev, a)`
(`α_lev ≠ 0`, `α_lev • a j ∈ ℳ`) preserving at least one good place where `carayolLieDet α_lev`
is a unit, constructs the smooth proper charted level cover `M_{K_Y} → Spec R'` together with
charted Kuga–Sato varieties `A^ν → Spec R'` for every `ν : ℕ`. -/
theorem exists_carayol_levelCoverDatum {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF2 : 2 ≤ Module.finrank ℚ F) {hindef : D.IsIndefiniteCurveQuat τ₀}
    {𝒪 : D.QuatOrder} {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    (pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad)
    {α_lev : 𝓞 (cmCompositum F d)} (hα_ne : α_lev ≠ 0)
    {s : ℕ} (a : Fin s → carayolAdelicAlg D (cmCompositum F d))
    (ha_tor : ∀ j : Fin s,
      carayolCMInclAdelic D (cmCompositum F d)
        (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (α_lev : cmCompositum F d)) * a j ∈
        carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b)
    (hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
      carayolLieDet (F := F) α_lev ∉ w.asIdeal) :
    Nonempty (CarayolLevelCoverDatum pkg α_lev s a hw_lev) := by
  classical
  let E := cmCompositum F d
  let e₀ := Classical.choice hindef.1
  let N₁ := pkg.r ^ 2 * pkg.N₀
  let J := carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b N₁
  let fOf : carayolSimilAdelic D d → CarayolSignedFrame d e₀ :=
    fun g ↦ carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g
  let R := carayolGoodLocRing D d S_bad pkg.r (Nat.card J) pkg.hw
  let R' := carayolLevelLocRing D d S_bad pkg.r (Nat.card J) α_lev hw_lev
  have hR_le : R ≤ R' := carayolGoodLocRing_le_levelLocRing hw_lev pkg.hw
  obtain ⟨hR'_noeth, hR'_ic, hR'_ded, hdet_R', -⟩ := carayolLevelLocRing_properties hw_lev
  have _ : IsNoetherianRing R' := hR'_noeth
  have _ : IsIntegrallyClosed R' := hR'_ic
  have _ : IsDedekindDomain R' := hR'_ded
  let emb' : CommRingCat.of R' ⟶ CommRingCat.of ℂ :=
    CommRingCat.ofHom ((cmEmbAt F d τ₀).comp R'.val)
  have hemb' : Function.Injective emb' :=
    (RingHom.injective (cmEmbAt F d τ₀)).comp Subtype.val_injective
  obtain ⟨cl⟩ := exists_carayol_levelCoverClosure hF2 pkg hα_ne a ha_tor hw_lev
  let π_base : cl.M_Y.left ⟶ pkg.G.base.left := cl.π_M0.left ≫ cl.π_M_R
  have hπ_base_hom : π_base ≫ pkg.G.base.hom = cl.M_Y.hom ≫
      New.specMap (Subalgebra.inclusion hR_le).toRingHom := by
    rw [Category.assoc, cl.hπ_M_R, ← Category.assoc, cl.π_M0.w]
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let A_Y : Over cl.M_Y.left := (Over.pullback π_base).obj pkg.X.total
  have _ : SmoothOfRelativeDimension (carayolAbelianDim F) pkg.X.total.hom := pkg.X.relative_dim
  have hAY_smooth : SmoothOfRelativeDimension (carayolAbelianDim F) A_Y.hom := by
    simp only [A_Y, Over.pullback_obj_left, Over.pullback_obj_hom]; infer_instance
  let FC_Y : CarayolFlatClosureDatum F E R' :=
    mkCarayolFlatClosureDatum cl.M_Y (carayolSimilAdelic D d × UpperHalfPlane)
      cl.pts cl.h_sep A_Y hAY_smooth
  have h_cover_Y : ∀ s_pt : FC_Y.base.left,
      ∃ (w₀ : Fin 1 → ℂ) (φ : (Fin 1 → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ FC_Y.base.left))
        (V : ValuationSubring ℂ) (arc : Spec (CommRingCat.of V) ⟶ FC_Y.base.left)
        (k : Type) (_ : Field k) (ϑ : V →+* k) (_ : IsLocalHom ϑ),
        s_pt ⤳ arc (closedPoint (CommRingCat.of V)) ∧ New.IsHolomorphicImmersionAt φ w₀ ∧
        New.specMap V.subtype ≫ arc = φ w₀ ∧ (∀ w : Fin 1 → ℂ, φ w ≫ FC_Y.base.hom = Spec.map emb') ∧
        (∀ᶠ w : Fin 1 → ℂ in nhds w₀, φ w₀ (closedPoint ℂ) ⤳ φ w (closedPoint ℂ)) ∧
        (∀ (T : ModuleCat k) (τ : Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k T))) ⟶ FC_Y.base.left),
          let t := New.specMap ϑ ≫ arc
          New.Variety.sqZeroReduction k (Module.Dual k T) ≫ τ = t →
          τ ≫ FC_Y.base.hom = New.specMap (algebraMap k (TrivSqZeroExt k (Module.Dual k T))) ≫ t ≫ FC_Y.base.hom →
          (∀ l : T, New.specMap (TrivSqZeroExt.map (Module.Dual.eval k T l)).toRingHom ≫ τ =
              New.specMap (algebraMap k (TrivSqZeroExt k k)) ≫ t → l = 0) →
          Module.finrank k T ≤ 1) := fun s_pt ↦ by
    obtain ⟨i, v, α, hα, hs_spec, -⟩ := exists_carayol_good_arc cl.j_Y cl.h_dense s_pt
    let g := (cl.j_Y i).1; let z₀ := (cl.j_Y i).2
    let φ : (Fin 1 → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ cl.M_Y.left) :=
      fun w ↦ if hw : 0 < ((z₀ : ℂ) + w 0).im then cl.pts (g, ⟨(z₀ : ℂ) + w 0, hw⟩) else cl.pts (g, z₀)
    have hφ0 : φ 0 = cl.pts (cl.j_Y i) := by simp [φ, g, z₀]
    have hφ_hol : New.HolomorphicAt φ 0 := by
      let addZ : (Fin 1 → ℂ) → ℂ := fun w ↦ (z₀ : ℂ) + w 0
      have haddZ0 : addZ 0 = (z₀ : ℂ) := by simp [addZ]
      have haddZ : AnalyticAt ℂ addZ 0 :=
        analyticAt_const.add ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) (0 : Fin 1)).analyticAt 0)
      change New.HolomorphicAt ((fun w : ℂ ↦ if hw : 0 < w.im then cl.pts (g, ⟨w, hw⟩) else cl.pts (g, z₀)) ∘ addZ) 0
      exact (haddZ0 ▸ cl.h_hol g z₀).comp haddZ
    have h_imm_base : New.IsHolomorphicImmersionAt (fun w ↦ φ w ≫ π_base) 0 := by
      have hcomp : (fun w : Fin 1 → ℂ ↦ φ w ≫ π_base) =
          fun w ↦ if hw : 0 < ((z₀ : ℂ) + w 0).im then pkg.G.complexPts (pkg.hκ.symm.mp (g, ⟨(z₀ : ℂ) + w 0, hw⟩))
            else pkg.G.complexPts (pkg.hκ.symm.mp (g, z₀)) :=
        funext fun w ↦ by dsimp only [φ]; split_ifs <;> exact cl.hπ_pts _
      rw [hcomp]
      exact carayol_uhp_family_isHolomorphicImmersionAt hindef 𝒪 d pkg.P_pel.α Q pkg.b (fOf g)
        (fun z ↦ pkg.e (pkg.hκ.symm.mp (g, z)))
        (fun z u ↦ by simpa using pkg.he_ker (pkg.hκ.symm.mp (g, z)) u)
        z₀ (pkg.h_hol g z₀).1 (pkg.h_hol g z₀).2
    have h_imm : New.IsHolomorphicImmersionAt φ 0 :=
      ⟨hφ_hol, fun w hw ↦ h_imm_base.2 w (by
        have hj := hw.comp_hom π_base; dsimp only [New.IsFirstOrderConst] at hj ⊢
        rwa [Category.assoc] at hj)⟩
    refine ⟨0, φ, v.valuationSubring, α, ResidueField v.valuationSubring, inferInstance,
      residue v.valuationSubring, inferInstance, hs_spec, h_imm, hα.trans hφ0.symm,
      fun w ↦ by dsimp only [φ, FC_Y, mkCarayolFlatClosureDatum]; split_ifs <;> exact cl.h_over _,
      Filter.Eventually.of_forall fun w ↦ by
        rw [hφ0]; dsimp only [φ]; split_ifs with hw_im; exact cl.hz_s i ⟨(z₀ : ℂ) + w 0, hw_im⟩; exact specializes_rfl,
      fun T τ hred hover hinj ↦ carayol_levelCover_tangent_le_one pkg hR_le hdet_R' cl.π_M_R cl.hπ_M_R
        cl.π_M0 cl.p_extra cl.hp_kill (fun hM0 hEx ↦ cl.hsep_M_Y
          (by simp only [← Category.assoc, ← Over.comp_left, hM0]) hEx) _ T τ hred hover hinj⟩
  obtain ⟨G_Y, hGY, hKS⟩ := exists_carayol_goodReductionDatum_with_charted_kugaSato FC_Y emb' hemb' h_cover_Y
  let G_Y' : CarayolGoodReductionDatum F E R' :=
    { toCarayolFlatClosureDatum := FC_Y, smooth_base := hGY ▸ G_Y.smooth_base, charted_base := hGY ▸ G_Y.charted_base }
  have hGG' : G_Y' = G_Y := by cases G_Y; dsimp at hGY; cases hGY; rfl
  let toBaseAb : (Over.map π_base).obj A_Y ⟶ pkg.X.total := (Over.mapPullbackAdj π_base).counit.app pkg.X.total
  have h_gbc : New.IsGroupBaseChange π_base toBaseAb := New.Variety.isGroupBaseChange_counit π_base
  let σ_extra (j : Fin s) : 𝟙_ (Over cl.M_Y.left) ⟶ A_Y :=
    h_gbc.pointEquiv.symm (Over.homMk (cl.p_extra j).left (cl.p_extra j).w)
  have hσ_toBase (j : Fin s) : (σ_extra j).left ≫ toBaseAb.left = (cl.p_extra j).left := by
    have h := (h_gbc.pointEquiv (T := 𝟙_ (Over cl.M_Y.left))).apply_symm_apply
      (Over.homMk (cl.p_extra j).left (cl.p_extra j).w)
    exact congrArg CommaMorphism.left h
  have hσ_kill (j : Fin s) : α_lev • σ_extra j = 0 := by
    apply h_gbc.pointEquiv.injective
    rw [map_smul, map_zero, h_gbc.pointEquiv.apply_symm_apply]
    exact cl.hp_kill j
  exact ⟨{
    G_Y := G_Y', hκ_Y := rfl, π_base := π_base, hπ_base_hom := hπ_base_hom, hπ_pts := cl.hπ_pts,
    toBaseAb := toBaseAb, h_gbc := h_gbc, y_extra := cl.y_extra, hy_extra := cl.hy_extra,
    σ_extra := σ_extra, hσ_extra_kill := hσ_kill,
    hσ_extra_pt := fun j n ↦ by
      change (cl.pts n ≫ (σ_extra j).left) ≫ toBaseAb.left = _
      rw [Category.assoc, hσ_toBase j]; exact cl.hp_extra_pt j n,
    h_over := cl.h_over,
    h_sep_base_extra := fun {B} t₁ t₂ hhom hbase hex ↦ by
      let Z : Over (Spec (CommRingCat.of R')) := Over.mk (t₂ ≫ cl.M_Y.hom)
      have hEx (j : Fin s) : t₁ ≫ (cl.p_extra j).left = t₂ ≫ (cl.p_extra j).left := by
        let s_j : G_Y'.base.left ⟶ A_Y.left := (σ_extra j).left
        have hsj : s_j ≫ toBaseAb.left = (cl.p_extra j).left := hσ_toBase j
        have hj : (t₁ ≫ s_j) ≫ toBaseAb.left = (t₂ ≫ s_j) ≫ toBaseAb.left := hex j
        rwa [Category.assoc, Category.assoc, hsj] at hj
      exact congrArg CommaMorphism.left (cl.hsep_M_Y (f₁ := (Over.homMk t₁ hhom : Z ⟶ cl.M_Y))
        (f₂ := (Over.homMk t₂ rfl : Z ⟶ cl.M_Y)) hbase hEx),
    h_orbit_iff := cl.h_orbit_iff, h_hol := cl.h_hol, isReduced := cl.isReduced,
    S_Y := cl.S_Y, j_Y := cl.j_Y, h_dense := cl.h_dense,
    h_kugaSato := fun ν ↦ by dsimp only; rw [hGG']; exact hKS ν }⟩

end Lib.HilbertGalois.Carayol
