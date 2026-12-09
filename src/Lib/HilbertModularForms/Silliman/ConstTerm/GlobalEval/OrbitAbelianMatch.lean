module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelSegreSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.ProjIdentity

/-!
# Factor Compatibility on `yOrbAbelianOpenμ` (`GlobalEval/OrbitAbelianMatch`)

Proves `yOrbAbelianComplexPt_comp_orbToAbelian`: for EVERY `τ : HilbertHalfSpace F`,
`yOrbAbelianComplexPt M 𝔫 c₀ τ ≫ orbToAbelian M 𝔫 o j = (M.X c_j).ηU (orbitElem j • τ)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits NumberField NumberField.InfinitePlace
  Over TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  New New.LineBundle New.PointFn New.Variety
open scoped Classical nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section FactorMatch

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)

private lemma orbitK1Pt_comp_orbitK1MuToAugLevel (c₀ : NarrowClassGroup F)
    (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (τ : HilbertHalfSpace F) :
    orbitK1Pt M 𝔫 c₀ τ ≫ orbitK1MuToAugLevel M 𝔫 c₀ j =
      (M.X (orbitClass 𝔫 c₀ j.2)).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • τ) ≫
        rmAugGraphSection (M.X (orbitClass 𝔫 c₀ j.2)) (M.C_aug (orbitClass 𝔫 c₀ j.2)) := by
  dsimp only [orbitK1Pt, orbitK1MuToAugLevel]
  rw [← Category.assoc, ← Over.comp_left, ReducedClosure.point_comp_proj]
  rfl

/-- For EVERY `τ : HilbertHalfSpace F`, `yOrbAbelianComplexPt` composes with `orbToAbelian o j`
to `(M.X c_j).ηU (orbitElem j • τ)`. -/
theorem yOrbAbelianComplexPt_comp_orbToAbelian (o : OrbitIndex 𝔫)
    (j : OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) (τ : HilbertHalfSpace F) :
    yOrbAbelianComplexPt M 𝔫 (orbitBaseClass 𝔫 o) τ ≫ orbToAbelian M 𝔫 o j =
      (M.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).ηU
        (orbitElem M 𝔫 (orbitBaseClass 𝔫 o) j.1 j.2 • τ) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  let c₀ := orbitBaseClass 𝔫 o
  let c_j := orbitClass 𝔫 c₀ j.2
  let : Fintype (RMLevelIndex (P.t c_j) (M.e c_j) (M.r c_j * M.r c_j * 1)) := M.instFin1 c_j
  let : Fintype (RMLevelIndex (P.t c_j) (M.e c_j) (M.r c_j ^ M.i c_j * (M.r c_j * M.r c_j * 1))) :=
    M.instFin2 c_j
  let : AlgebraicGeometry.IsIntegral (M.C_aug c_j).scheme.left :=
    (rmAugMinCompactData (M.X c_j) (M.C_aug c_j)).integral_up
  let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (orbitK1μ M 𝔫 c₀).functionField := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  let : Algebra M.KGlob ℂ := (orbitKGlobToComplex M).toAlgebra
  have : IsFinite (yOrbToBaseμ M 𝔫 c₀) := isFinite_yOrbToBaseμ M 𝔫 c₀
  have : IsDominant (orbitK1MuToAugLevel M 𝔫 c₀ j) := isDominant_orbitK1MuToAugLevel M 𝔫 c₀ j
  have hmono_gs : Mono (rmAugGraphSection (M.X c_j) (M.C_aug c_j)) := by
    have hfac : (rmAugOpenAbelianIso (M.X c_j) (M.C_aug c_j)).inv ≫
        (rmAugOpenAbelianLocus (M.X c_j) (M.C_aug c_j)).ι =
        rmAugGraphSection (M.X c_j) (M.C_aug c_j) := IsOpenImmersion.lift_fac _ _ _
    rw [← hfac]; exact mono_comp _ _
  apply (cancel_mono (rmAugGraphSection (M.X c_j) (M.C_aug c_j))).mp
  let f_j : (yOrbAbelianOpenμ M 𝔫 c₀).toScheme ⟶ (M.C_aug c_j).scheme.left :=
    orbToAbelian M 𝔫 o j ≫ rmAugGraphSection (M.X c_j) (M.C_aug c_j)
  let φ₁ : (InfinitePlace F → ℂ) → (Spec (.of ℂ) ⟶ (M.C_aug c_j).scheme.left) :=
    fun z ↦ yOrbAbelianComplexPt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z w)) ≫ f_j
  let φ₂ : (InfinitePlace F → ℂ) → (Spec (.of ℂ) ⟶ (M.C_aug c_j).scheme.left) :=
    fun z ↦ orbitK1Pt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z w)) ≫ orbitK1MuToAugLevel M 𝔫 c₀ j
  suffices hall : ∀ z ∈ halfSpaceSet F, φ₁ z = φ₂ z by
    have hτ := hall (fun w ↦ (τ w : ℂ)) (fun w ↦ (τ w).im_pos)
    have hof : (fun w ↦ UpperHalfPlane.ofComplex ((τ w : ℂ))) = τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    dsimp only [φ₁, φ₂, f_j] at hτ
    rw [hof, ← Category.assoc, orbitK1Pt_comp_orbitK1MuToAugLevel] at hτ
    exact hτ
  let τ₀ := orbitTwistedTau M 𝔫 c₀
  let z₀ : InfinitePlace F → ℂ := fun w ↦ (τ₀ w : ℂ)
  have hz₀ : z₀ ∈ halfSpaceSet F := fun w ↦ (τ₀ w).im_pos
  have hz₀_of : (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) = τ₀ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₀ w).im_pos
  have hφ_z₀ : φ₁ z₀ = φ₂ z₀ := by
    dsimp only [φ₁, φ₂, f_j]; rw [hz₀_of, yOrbAbelianComplexPt_tau, ← Category.assoc,
      yOrbAbelianPtμ_comp_orbToAbelian, orbitK1Pt_comp_orbitK1MuToAugLevel]
  have h_ev_z₀ : ∀ᶠ z in 𝓝 z₀, φ₁ z = φ₂ z := by
    obtain ⟨U, hU, hU_mem⟩ := exists_isAffineOpen_landsIn (φ₁ z₀)
    have : Nonempty U := ⟨⟨_, landsIn_iff_mem.mp hU_mem⟩⟩
    obtain ⟨U_Z, hU_Z, hτ₀Z⟩ := exists_isAffineOpen_landsIn (orbitBasePt M 𝔫 c₀ τ₀)
    have : Nonempty U_Z := ⟨⟨_, landsIn_iff_mem.mp hτ₀Z⟩⟩
    let W_Y := yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z
    have hW_Y : IsAffineOpen W_Y := hU_Z.preimage (yOrbToBaseμ M 𝔫 c₀)
    let V_W : (yOrbAbelianOpenμ M 𝔫 c₀).toScheme.Opens := f_j ⁻¹ᵁ U
    let V_Y : (yOrbμ M 𝔫 c₀).Opens := (yOrbAbelianOpenμ M 𝔫 c₀).ι ''ᵁ V_W
    have hpt_W : yOrbPtμ M 𝔫 c₀ specCPt ∈ W_Y := by
      rw [← yOrbComplexPt_tau]; exact landsIn_iff_mem.mp (landsIn_yOrbComplexPt_preimage M 𝔫 c₀ hU_Z hτ₀Z)
    have hpt_V : yOrbPtμ M 𝔫 c₀ specCPt ∈ V_Y := by
      refine ⟨yOrbAbelianPtμ M 𝔫 c₀ specCPt, ?_, ?_⟩
      · change f_j (yOrbAbelianPtμ M 𝔫 c₀ specCPt) ∈ U
        rw [← Scheme.Hom.comp_apply, ← yOrbAbelianComplexPt_tau]
        have h1 : φ₁ z₀ = yOrbAbelianComplexPt M 𝔫 c₀ τ₀ ≫ f_j := by dsimp only [φ₁]; rw [hz₀_of]
        rw [← h1]; exact landsIn_iff_mem.mp hU_mem
      · change (yOrbAbelianOpenμ M 𝔫 c₀).ι (yOrbAbelianPtμ M 𝔫 c₀ specCPt) = yOrbPtμ M 𝔫 c₀ specCPt
        rw [← Scheme.Hom.comp_apply, yOrbAbelianPtμ_comp_ι]
    obtain ⟨h, hDh_le, hpt_Dh⟩ := hW_Y.exists_basicOpen_le ⟨_, hpt_V⟩ hpt_W
    have h_val_ne : PointFn.ofSection h (.of ℂ) (yOrbPtμ M 𝔫 c₀) ≠ 0 :=
      ((landsIn_basicOpen (landsIn_iff_mem.mpr hpt_W) h).mp (landsIn_iff_mem.mpr hpt_Dh)).ne_zero
    let pV := (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left
    have hτ₀V_mem : orbitK1Pt M 𝔫 c₀ τ₀ specCPt ∈
        (pV ⁻¹ᵁ U_Z) ⊓ (orbitK1MuToAugLevel M 𝔫 c₀ j ⁻¹ᵁ U) := by
      refine ⟨landsIn_iff_mem.mp (landsIn_orbitK1ToBase_preimage M 𝔫 c₀ U_Z hτ₀Z), ?_⟩
      change orbitK1MuToAugLevel M 𝔫 c₀ j (orbitK1Pt M 𝔫 c₀ τ₀ specCPt) ∈ U
      have h2 : φ₂ z₀ = orbitK1Pt M 𝔫 c₀ τ₀ ≫ orbitK1MuToAugLevel M 𝔫 c₀ j := by
        dsimp only [φ₂]; rw [hz₀_of]
      rw [← Scheme.Hom.comp_apply, ← h2, ← hφ_z₀]; exact landsIn_iff_mem.mp hU_mem
    obtain ⟨U_V, hU_V, hU_V_mem, hU_V_sub⟩ := exists_isAffineOpen_mem_and_subset hτ₀V_mem
    have : Nonempty U_V := ⟨⟨_, hU_V_mem⟩⟩
    have hUV_Z : U_V ≤ pV ⁻¹ᵁ U_Z := hU_V_sub.trans inf_le_left
    have hUV_U : U_V ≤ orbitK1MuToAugLevel M 𝔫 c₀ j ⁻¹ᵁ U := hU_V_sub.trans inf_le_right
    have h_h_cont : ContinuousAt
        (fun z ↦ PointFn.ofSection h (.of ℂ) (yOrbComplexPt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z w))))
        z₀ :=
      ((holomorphicAt_yOrbComplexPt M 𝔫 c₀ hz₀ (isRegularOn_ofSection h) (by
        change LandsIn (yOrbComplexPt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z₀ w))) W_Y
        rw [hz₀_of, yOrbComplexPt_tau]; exact landsIn_iff_mem.mpr hpt_W)).2).continuousAt
    have h_h_ne_ev : ∀ᶠ z in 𝓝 z₀,
        PointFn.ofSection h (.of ℂ) (yOrbComplexPt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z w))) ≠ 0 :=
      h_h_cont.eventually_ne (by rw [hz₀_of, yOrbComplexPt_tau]; exact h_val_ne)
    have h_ΩV : orbitK1HalfSpaceDomain M 𝔫 c₀ U_V ∈ 𝓝 z₀ :=
      (isOpen_orbitK1HalfSpaceDomain M 𝔫 c₀ U_V).mem_nhds ⟨hz₀, by rw [hz₀_of]; exact landsIn_iff_mem.mpr hU_V_mem⟩
    have hVY_le : V_Y ≤ (yOrbAbelianOpenμ M 𝔫 c₀).ι.opensRange := by
      rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩
    have : IsIso ((yOrbAbelianOpenμ M 𝔫 c₀).ι.app V_Y) :=
      (yOrbAbelianOpenμ M 𝔫 c₀).ι.isIso_app V_Y hVY_le
    have hpre_VY : (yOrbAbelianOpenμ M 𝔫 c₀).ι ⁻¹ᵁ V_Y = V_W := by
      apply SetLike.ext; intro x; constructor
      · rintro ⟨y, hy, heq⟩; exact (yOrbAbelianOpenμ M 𝔫 c₀).ι.isOpenEmbedding.injective heq ▸ hy
      · intro hx; exact ⟨x, hx, rfl⟩
    filter_upwards [h_ΩV, h_h_ne_ev] with z hz hz_hne
    let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    have hτ'Z : LandsIn (orbitBasePt M 𝔫 c₀ τ') U_Z := by
      have h1 := congrArg Over.Hom.left (orbitK1ToBase_point M 𝔫 c₀ (muLine P 𝔫) τ')
      change orbitK1Pt M 𝔫 c₀ τ' ≫ pV = orbitBasePt M 𝔫 c₀ τ' at h1
      rw [← h1]; exact landsIn_preimage.mp (hz.2.mono hUV_Z)
    have hτ'W : LandsIn (yOrbComplexPt M 𝔫 c₀ τ') W_Y :=
      landsIn_yOrbComplexPt_preimage M 𝔫 c₀ hU_Z hτ'Z
    have hτ'Dh : LandsIn (yOrbComplexPt M 𝔫 c₀ τ') ((yOrbμ M 𝔫 c₀).basicOpen h) :=
      (landsIn_basicOpen hτ'W h).mpr hz_hne.isUnit
    have hφ₁_U : LandsIn (φ₁ z) U := by
      have hVW : LandsIn (yOrbAbelianComplexPt M 𝔫 c₀ τ') V_W := by
        rw [← hpre_VY]
        exact landsIn_preimage.mpr (by rw [yOrbAbelianComplexPt_comp_ι]; exact hτ'Dh.mono hDh_le)
      exact landsIn_preimage.mp hVW
    have hφ₂_U : LandsIn (φ₂ z) U := landsIn_preimage.mp (hz.2.mono hUV_U)
    refine point_eq_of_ofSection_eq hU hφ₁_U hφ₂_U fun s ↦ ?_
    let s_W : Γ((yOrbAbelianOpenμ M 𝔫 c₀).toScheme, (yOrbAbelianOpenμ M 𝔫 c₀).ι ⁻¹ᵁ V_Y) :=
      (yOrbAbelianOpenμ M 𝔫 c₀).toScheme.presheaf.map (eqToHom hpre_VY).op (f_j.app U s)
    let s_V : Γ(yOrbμ M 𝔫 c₀, V_Y) := (asIso ((yOrbAbelianOpenμ M 𝔫 c₀).ι.app V_Y)).inv s_W
    have hs_V_eval : ∀ (ξ : Spec (.of ℂ) ⟶ (yOrbAbelianOpenμ M 𝔫 c₀).toScheme)
        (hξ : LandsIn (ξ ≫ (yOrbAbelianOpenμ M 𝔫 c₀).ι) V_Y),
        PointFn.ofSection s_V (.of ℂ) (ξ ≫ (yOrbAbelianOpenμ M 𝔫 c₀).ι) =
          PointFn.ofSection s (.of ℂ) (ξ ≫ f_j) := fun ξ hξ ↦ by
      have hξW : LandsIn ξ ((yOrbAbelianOpenμ M 𝔫 c₀).ι ⁻¹ᵁ V_Y) := landsIn_preimage.mpr hξ
      have h_eq : (yOrbAbelianOpenμ M 𝔫 c₀).ι.app V_Y =
          (yOrbAbelianOpenμ M 𝔫 c₀).ι.appLE V_Y ((yOrbAbelianOpenμ M 𝔫 c₀).ι ⁻¹ᵁ V_Y) le_rfl := by
        dsimp only [Scheme.Hom.appLE]
        rw [Subsingleton.elim (homOfLE (le_rfl : _ ≤ _)) (𝟙 _), op_id,
          CategoryTheory.Functor.map_id, Category.comp_id]
      have happ : (yOrbAbelianOpenμ M 𝔫 c₀).ι.app V_Y s_V = s_W := by
        have := ConcreteCategory.congr_hom (asIso ((yOrbAbelianOpenμ M 𝔫 c₀).ι.app V_Y)).inv_hom_id s_W
        simpa only [ConcreteCategory.comp_apply, asIso_hom, ConcreteCategory.id_apply] using this
      rw [← ofSection_appLE (x := ξ) (yOrbAbelianOpenμ M 𝔫 c₀).ι le_rfl s_V hξW, ← h_eq, happ]
      dsimp only [s_W]
      rw [ofSection_map (s := f_j.app U s) (i := (eqToHom hpre_VY).op) hξW]
      have hf_eq : f_j.app U = f_j.appLE U V_W le_rfl := by
        dsimp only [Scheme.Hom.appLE]
        rw [Subsingleton.elim (homOfLE (le_rfl : V_W ≤ f_j ⁻¹ᵁ U)) (𝟙 _), op_id,
          CategoryTheory.Functor.map_id, Category.comp_id]
      rw [hf_eq, ofSection_appLE (x := ξ) f_j le_rfl s (by change LandsIn ξ V_W; rwa [← hpre_VY])]
    let s_Dh : Γ(yOrbμ M 𝔫 c₀, (yOrbμ M 𝔫 c₀).basicOpen h) :=
      (yOrbμ M 𝔫 c₀).presheaf.map (homOfLE hDh_le).op s_V
    obtain ⟨n, b, hb⟩ := exists_eq_pow_mul_of_isAffineOpen (yOrbμ M 𝔫 c₀) W_Y hW_Y h s_Dh
    have hb_eval : ∀ (ξ : Spec (.of ℂ) ⟶ (yOrbAbelianOpenμ M 𝔫 c₀).toScheme)
        (hξDh : LandsIn (ξ ≫ (yOrbAbelianOpenμ M 𝔫 c₀).ι) ((yOrbμ M 𝔫 c₀).basicOpen h)),
        PointFn.ofSection b (.of ℂ) (ξ ≫ (yOrbAbelianOpenμ M 𝔫 c₀).ι) =
          PointFn.ofSection h (.of ℂ) (ξ ≫ (yOrbAbelianOpenμ M 𝔫 c₀).ι) ^ n *
            PointFn.ofSection s (.of ℂ) (ξ ≫ f_j) := fun ξ hξDh ↦ by
      have hev := congrArg (evalSection (ξ ≫ (yOrbAbelianOpenμ M 𝔫 c₀).ι) hξDh) hb
      rw [map_mul, map_pow] at hev
      rw [← ofSection_eq hξDh, ← ofSection_eq hξDh, ← ofSection_eq hξDh] at hev
      dsimp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict] at hev
      rw [ofSection_map (s := b) _ hξDh, ofSection_map (s := h) _ hξDh] at hev
      have hs_eq : PointFn.ofSection s_Dh (.of ℂ) (ξ ≫ (yOrbAbelianOpenμ M 𝔫 c₀).ι) =
          PointFn.ofSection s (.of ℂ) (ξ ≫ f_j) := by
        dsimp only [s_Dh]
        rw [ofSection_map (s := s_V) _ hξDh]
        exact hs_V_eval ξ (hξDh.mono hDh_le)
      rw [hs_eq] at hev; exact hev
    have hL_eq : yOrbSecToL M 𝔫 c₀ U_Z b =
        (yOrbSecToL M 𝔫 c₀ U_Z h) ^ n *
          kAugToTwistedField M 𝔫 c₀ j ((M.C_aug c_j).scheme.left.germToFunctionField U s) := by
      apply (orbitTwistedFieldEvalC M 𝔫 c₀).injective
      rw [map_mul, map_pow, orbitTwistedFieldEvalC_yOrbSecToL, orbitTwistedFieldEvalC_yOrbSecToL]
      have h_at_pt := hb_eval (yOrbAbelianPtμ M 𝔫 c₀)
        (by rw [yOrbAbelianPtμ_comp_ι]; exact landsIn_iff_mem.mpr hpt_Dh)
      rw [yOrbAbelianPtμ_comp_ι] at h_at_pt
      rw [h_at_pt]; congr 1
      have hk_ev : orbitTwistedFieldEvalC M 𝔫 c₀
          (kAugToTwistedField M 𝔫 c₀ j ((M.C_aug c_j).scheme.left.germToFunctionField U s)) =
          PointFn.ofSection s (.of ℂ) (φ₂ z₀) := by
        change orbitCompositumEvalC M 𝔫 c₀
            ((dominantFunctionFieldMap (orbitK1MuToAugLevel M 𝔫 c₀ j)
              ((M.C_aug c_j).scheme.left.germToFunctionField U s)) ⊗ₜ[M.KGlob] 1) = _
        rw [orbitCompositumEvalC_tmul, map_one, mul_one]
        have hηK := orbitK1_point_orbitTwistedTau_genericPoint M 𝔫 c₀
        have hdom_g := ConcreteCategory.congr_hom
          (germToFunctionField_comp_dominantFunctionFieldMap (orbitK1MuToAugLevel M 𝔫 c₀ j) U) s
        have hηK_pre : LandsIn (orbitK1Pt M 𝔫 c₀ τ₀) (orbitK1MuToAugLevel M 𝔫 c₀ j ⁻¹ᵁ U) :=
          (landsIn_iff_mem.mpr hU_V_mem).mono hUV_U
        have : Nonempty (orbitK1MuToAugLevel M 𝔫 c₀ j ⁻¹ᵁ U : (orbitK1μ M 𝔫 c₀).Opens) :=
          ⟨⟨_, landsIn_iff_mem.mp hηK_pre⟩⟩
        change genericPtFieldMap (orbitK1Pt M 𝔫 c₀ τ₀) hηK
            (((M.C_aug c_j).scheme.left.germToFunctionField U ≫
              dominantFunctionFieldMap (orbitK1MuToAugLevel M 𝔫 c₀ j)) s) = _
        rw [hdom_g, ConcreteCategory.comp_apply, ← ofSection_eq_genericPtFieldMap hηK hηK_pre]
        have happ_le : (orbitK1MuToAugLevel M 𝔫 c₀ j).app U =
            (orbitK1MuToAugLevel M 𝔫 c₀ j).appLE U (orbitK1MuToAugLevel M 𝔫 c₀ j ⁻¹ᵁ U) le_rfl := by
          dsimp only [Scheme.Hom.appLE]
          rw [Subsingleton.elim (homOfLE (le_rfl : _ ≤ _)) (𝟙 _), op_id,
            CategoryTheory.Functor.map_id, Category.comp_id]
        rw [happ_le, ofSection_appLE (x := orbitK1Pt M 𝔫 c₀ τ₀) _ le_rfl s hηK_pre]
        dsimp only [φ₂]; rw [hz₀_of]
      rw [hk_ev, ← hφ_z₀]; dsimp only [φ₁]; rw [hz₀_of, yOrbAbelianComplexPt_tau]
    set ex_b := exists_yOrbSecEval_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV_Z b
    set ex_h := exists_yOrbSecEval_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV_Z h
    have hd_prod := mul_ne_zero ex_b.choose_spec.2.choose_spec.1 ex_h.choose_spec.2.choose_spec.1
    let a_s : Γ(orbitK1μ M 𝔫 c₀, U_V) := (orbitK1MuToAugLevel M 𝔫 c₀ j).appLE U U_V hUV_U s
    let g_rhs : (InfinitePlace F → ℂ) → ℂ := fun w ↦
      ex_h.choose w ^ n *
        PointFn.ofSection a_s (.of ℂ) (orbitK1Pt M 𝔫 c₀ (fun v ↦ UpperHalfPlane.ofComplex (w v)))
    have hg_rhs_cont : ContinuousOn g_rhs (orbitK1HalfSpaceDomain M 𝔫 c₀ U_V) :=
      (ex_h.choose_spec.1.continuousOn.pow n).mul fun w hw ↦
        ((holomorphicAt_orbitK1Closure_point M 𝔫 c₀ (muLine P 𝔫) hw.1
          (isRegularOn_ofSection a_s) hw.2).2).continuousAt.continuousWithinAt
    have heq_on : ex_b.choose z = g_rhs z :=
      eqOn_of_eqOn_section_ne_zero M 𝔫 c₀ U_V hU_V hd_prod
        (isOpen_orbitK1HalfSpaceDomain M 𝔫 c₀ U_V) Set.Subset.rfl ex_b.choose_spec.1.continuousOn
        hg_rhs_cont (fun w hw hdw ↦ by
          let τw : HilbertHalfSpace F := fun v ↦ UpperHalfPlane.ofComplex (w v)
          have hτwV : LandsIn (orbitK1Pt M 𝔫 c₀ τw) U_V := hw.2
          let : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τw hτwV) := orbitK1LocKGlobAlg M 𝔫 c₀ U_V τw hτwV
          have hmul : PointFn.ofSection (ex_b.choose_spec.2.choose * ex_h.choose_spec.2.choose)
                (.of ℂ) (orbitK1Pt M 𝔫 c₀ τw) =
              PointFn.ofSection ex_b.choose_spec.2.choose (.of ℂ) (orbitK1Pt M 𝔫 c₀ τw) *
              PointFn.ofSection ex_h.choose_spec.2.choose (.of ℂ) (orbitK1Pt M 𝔫 c₀ τw) := by
            rw [ofSection_eq hτwV, map_mul, ← ofSection_eq hτwV, ← ofSection_eq hτwV]
          rw [hmul] at hdw
          obtain ⟨x_b, hx_b_inc, hx_b_ev⟩ := ex_b.choose_spec.2.choose_spec.2 τw hτwV (left_ne_zero_of_mul hdw)
          obtain ⟨x_h, hx_h_inc, hx_h_ev⟩ := ex_h.choose_spec.2.choose_spec.2 τw hτwV (right_ne_zero_of_mul hdw)
          have hw_eq : (fun v ↦ (τw v : ℂ)) = w :=
            funext fun v ↦ congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hw.1 v))
          rw [hw_eq] at hx_b_ev hx_h_ev
          let x_s : OrbitK1LocRing M 𝔫 c₀ U_V τw hτwV ⊗[M.KGlob] OrbitEcyc M 𝔫 :=
            algebraMap Γ(orbitK1μ M 𝔫 c₀, U_V) (OrbitK1LocRing M 𝔫 c₀ U_V τw hτwV) a_s ⊗ₜ[M.KGlob] 1
          have hx_s_inc : orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V τw hτwV x_s =
              orbitTwistedValHom M 𝔫 c₀
                (kAugToTwistedField M 𝔫 c₀ j ((M.C_aug c_j).scheme.left.germToFunctionField U s)) := by
            change orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V τw hτwV (algebraMap _ _ a_s ⊗ₜ 1) =
              (dominantFunctionFieldMap (orbitK1MuToAugLevel M 𝔫 c₀ j)
                ((M.C_aug c_j).scheme.left.germToFunctionField U s)) ⊗ₜ 1
            rw [orbitK1LocTensorIncl, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
              orbitK1LocToFuncField_algebraMap]
            congr 1
            have : Nonempty (orbitK1MuToAugLevel M 𝔫 c₀ j ⁻¹ᵁ U : (orbitK1μ M 𝔫 c₀).Opens) :=
              ⟨⟨_, hUV_U (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U_V)⟩⟩
            have hdg := ConcreteCategory.congr_hom
              (germToFunctionField_comp_dominantFunctionFieldMap (orbitK1MuToAugLevel M 𝔫 c₀ j) U) s
            have hres : ((orbitK1μ M 𝔫 c₀).germToFunctionField U_V) a_s =
                ((orbitK1MuToAugLevel M 𝔫 c₀ j).app U ≫
                  (orbitK1μ M 𝔫 c₀).germToFunctionField (orbitK1MuToAugLevel M 𝔫 c₀ j ⁻¹ᵁ U)) s := by
              dsimp only [a_s, Scheme.Hom.appLE]
              rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
                Scheme.germToFunctionField, Scheme.germToFunctionField,
                ← ConcreteCategory.comp_apply, (orbitK1μ M 𝔫 c₀).presheaf.germ_res]
            exact hres.trans hdg.symm
          have hx_eq : x_b = x_h ^ n * x_s :=
            orbitK1LocTensorIncl_injective M 𝔫 c₀ U_V hU_V τw hτwV (by
              rw [map_mul, map_pow, hx_b_inc, hx_h_inc, hx_s_inc, ← map_pow, ← map_mul, hL_eq])
          rw [hx_b_ev, hx_eq, map_mul, map_pow, ← hx_h_ev]
          dsimp only [g_rhs, x_s]
          rw [orbitK1LocTensorEval, Algebra.TensorProduct.lift_tmul, orbitK1LocEval_algebraMap,
            map_one, mul_one]) hz
    have hz_eq : (fun w ↦ (τ' w : ℂ)) = z :=
      funext fun w ↦ congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz.1 w))
    have hb_z : PointFn.ofSection b (.of ℂ) (yOrbComplexPt M 𝔫 c₀ τ') = ex_b.choose z := by
      rw [ofSection_yOrbComplexPt M 𝔫 c₀ hU_Z hτ'Z b]
      change yOrbSecEval M 𝔫 c₀ U_Z hU_Z b τ' hτ'Z = _
      rw [yOrbSecEval_eq_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV_Z b hz.2 hτ'Z, hz_eq]
    have hh_z : PointFn.ofSection h (.of ℂ) (yOrbComplexPt M 𝔫 c₀ τ') = ex_h.choose z := by
      rw [ofSection_yOrbComplexPt M 𝔫 c₀ hU_Z hτ'Z h]
      change yOrbSecEval M 𝔫 c₀ U_Z hU_Z h τ' hτ'Z = _
      rw [yOrbSecEval_eq_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV_Z h hz.2 hτ'Z, hz_eq]
    have hs₂_z : PointFn.ofSection a_s (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ') =
        PointFn.ofSection s (.of ℂ) (φ₂ z) := by
      dsimp only [a_s, φ₂]; exact ofSection_appLE (x := orbitK1Pt M 𝔫 c₀ τ') _ hUV_U s hz.2
    have h1 := hb_eval (yOrbAbelianComplexPt M 𝔫 c₀ τ') (by rw [yOrbAbelianComplexPt_comp_ι]; exact hτ'Dh)
    rw [yOrbAbelianComplexPt_comp_ι, hb_z, hh_z] at h1
    have h2 : ex_h.choose z ^ n * PointFn.ofSection s (.of ℂ) (φ₁ z) =
        ex_h.choose z ^ n * PointFn.ofSection s (.of ℂ) (φ₂ z) := by
      rw [← h1, heq_on]; dsimp only [g_rhs]; rw [hs₂_z]
    exact mul_left_cancel₀ (pow_ne_zero n (by rwa [← hh_z])) h2
  have hφ₁_hol : ∀ z ∈ halfSpaceSet F, New.HolomorphicAt φ₁ z := fun z hz ↦
    (holomorphicAt_yOrbAbelianComplexPt M 𝔫 c₀ hz).comp_hom f_j
  have hφ₂_hol : ∀ z ∈ halfSpaceSet F, New.HolomorphicAt φ₂ z := fun z hz ↦
    (holomorphicAt_orbitK1Closure_point M 𝔫 c₀ (muLine P 𝔫) hz).comp_hom (orbitK1MuToAugLevel M 𝔫 c₀ j)
  have h_base : ∀ z ∈ halfSpaceSet F,
      φ₁ z ≫ (M.C_aug c_j).scheme.hom = φ₂ z ≫ (M.C_aug c_j).scheme.hom := fun z _ ↦ by
    let τz : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    have hL : φ₁ z ≫ (M.C_aug c_j).scheme.hom = Spec.map (CommRingCat.ofHom M.ιO) := by
      dsimp only [φ₁, f_j]
      rw [Category.assoc, Category.assoc, ← Over.w (rmAugProjNull (M.C_aug c_j)),
        ← Category.assoc (rmAugGraphSection _ _), rmAugGraphSection_comp_projNull,
        orbToAbelian, Category.assoc, ← Category.assoc (finiteToAbelianOfRmMinCompactAug _ _ _),
        finiteToAbelianOfRmMinCompactAug_comp, ← Category.assoc (orbToAug _ _ _ _),
        orbToAug_toNull, ← Category.assoc (yOrbAbelianComplexPt _ _ _ _)]
      change ((yOrbAbelianComplexPt M 𝔫 c₀ τz ≫ (yOrbAbelianOpenμ M 𝔫 c₀).ι) ≫
          yOrbFactorμ M 𝔫 c₀ j) ≫ (M.C0_aug c_j).scheme.hom = _
      rw [yOrbAbelianComplexPt_comp_ι, yOrbFactorμ, yOrbFactorOfField, Category.assoc,
        Category.assoc, Over.w ((orbitBaseClosure M 𝔫 c₀).proj j)]
      exact yOrbComplexPt_base M 𝔫 c₀ τz
    have hR : φ₂ z ≫ (M.C_aug c_j).scheme.hom = Spec.map (CommRingCat.ofHom M.ιO) := by
      dsimp only [φ₂]
      rw [orbitK1Pt_comp_orbitK1MuToAugLevel, rmAugGraphSection_comp_ηU]
      exact Over.w ((M.C_aug c_j).point (orbitElem M 𝔫 c₀ j.1 j.2 • τz))
    exact hL.trans hR.symm
  have : ∀ b : Bool, Finite (RMAugLevelSegreIdx (P.t c_j) (M.e c_j) 1 (M.r c_j) (M.i c_j) b) := by
    rintro (_ | _) <;> infer_instance
  exact eqOn_of_holomorphicAt_isProjEmbedding (isProjEmbedding_rmAugLevelSegreBundle (M.C_aug c_j))
    isOpen_halfSpaceSet isPreconnected_halfSpaceSet hφ₁_hol hφ₂_hol h_base hz₀ h_ev_z₀

end FactorMatch

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
