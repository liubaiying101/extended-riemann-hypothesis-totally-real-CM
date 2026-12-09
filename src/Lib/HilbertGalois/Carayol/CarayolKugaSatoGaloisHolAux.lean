module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPt
import Lib.General.Geometry.SerreTheorem
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisHolCore
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Holomorphy of `L.e_Y` & `L.datumPt`

Proves `carayolLevelCover_hasProjEmbedding_base`, `carayolLevelCover_e_Y_holomorphicAt`,
`carayolLevelCover_e_Y_canon_holomorphicAt`, and `carayolLevelCover_datumPt_holomorphicAt`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane Filter Topology
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section HolomorphyAndImmersion

variable {D : QuatAlg F} {τ₀ : InfinitePlace F}
  {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
  [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
  {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
  {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
  {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
  {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
  {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
    (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
    carayolLieDet (F := F) α_lev ∉ w.asIdeal}

local notation "𝓡" => carayolLevelLocRing D d S_bad pkg.r
  (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev

/-- Projectivity of `L.G_Y.base` inherited from projectivity of `kugaSato ν` via the zero section. -/
lemma carayolLevelCover_hasProjEmbedding_base (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    {ν : ℕ} [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom] :
    New.Variety.HasProjEmbedding L.G_Y.base.hom := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let X_Y := L.toThetaFamily
  let iso := carayolKugaSatoIso L.G_Y X_Y rfl ν
  let z_fp : 𝟙_ (Over L.G_Y.base.left) ⟶ X_Y.fibrePower (Fin ν) :=
    Limits.Pi.lift fun _ ↦ (0 : 𝟙_ (Over L.G_Y.base.left) ⟶ X_Y.total)
  let z_sec : L.G_Y.base ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν :=
    Over.homMk (z_fp.left ≫ iso.hom.left) (by
      rw [Category.assoc, iso.hom.w]; dsimp [Over.map]; rw [← Category.assoc, z_fp.w]; exact Category.id_comp _)
  let proj_base : (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).left ⟶ L.G_Y.base.left :=
    iso.inv.left ≫ (X_Y.fibrePower (Fin ν)).hom
  have hz_retract : z_sec.left ≫ proj_base = 𝟙 L.G_Y.base.left := by
    change (z_fp.left ≫ iso.hom.left) ≫ (iso.inv.left ≫ (X_Y.fibrePower (Fin ν)).hom) = 𝟙 _
    have hinv : iso.hom.left ≫ iso.inv.left = 𝟙 _ := by rw [← Over.comp_left, Iso.hom_inv_id]; rfl
    rw [Category.assoc, ← Category.assoc iso.hom.left, hinv, Category.id_comp]
    exact z_fp.w
  have _ : IsProper (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom := (L.h_kugaSato ν).2.1
  have _ : IsSeparated (X_Y.fibrePower (Fin ν)).hom := inferInstance
  have _ : IsSeparated proj_base := by dsimp only [proj_base]; infer_instance
  have _ : IsClosedImmersion z_sec.left := z_sec.left.isClosedImmersion_of_comp_eq_id hz_retract
  obtain ⟨ι, N, _, hN⟩ := (New.Variety.hasProjEmbedding_iff _).1 ‹_›
  exact (New.Variety.hasProjEmbedding_iff _).2 ⟨ι, N.pull z_sec.left, inferInstance, by
    rw [← z_sec.w]; exact hN.comp z_sec.left⟩

/-- Joint holomorphy of `(w, u) ↦ (L.e_Y (g, w) u).left` on `ℍ × carayolTangentSpace F`. -/
theorem carayolLevelCover_e_Y_holomorphicAt (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [New.Variety.HasProjEmbedding L.G_Y.base.hom]
    (g : carayolSimilAdelic D d) (w₀ : UpperHalfPlane) (u₀ : carayolTangentSpace F) :
    New.HolomorphicAt (fun p : ℂ × carayolTangentSpace F ↦
      if hw : 0 < p.1.im then (L.e_Y (g, ⟨p.1, hw⟩) p.2).left else (L.e_Y (g, w₀) p.2).left)
      ((w₀ : ℂ), u₀) := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let X_Y := L.toThetaFamily
  obtain ⟨I_Y, P_Y, hfin_IY, hPY⟩ := (New.Variety.hasProjEmbedding_iff L.G_Y.base.hom).1 ‹_›
  let _ : Fintype I_Y := Fintype.ofFinite I_Y
  let _ : Fintype (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)) :=
    Fintype.ofFinite _
  obtain ⟨pX, hpX_an, hpX_coords⟩ :=
    ((pkg.h_hol g w₀).2 u₀).exists_isHomogeneousCoords pkg.X.embeds.isLinearSystem
  obtain ⟨pY, hpY_an, hpY_coords⟩ :=
    (L.h_hol g w₀).exists_isHomogeneousCoords hPY.isLinearSystem
  let emb' : CommRingCat.of (𝓡) ⟶ CommRingCat.of ℂ :=
    CommRingCat.ofHom ((cmEmbAt F d τ₀).comp (𝓡).val)
  refine New.HasGermAt.of_isHomogeneousCoords (b := Spec.map emb') (X_Y.embeds.mul hPY)
    (p := fun p k ↦ pX p k.1 * pY p.1 k.2)
    (fun k ↦ (hpX_an k.1).mul (AnalyticAt.comp (g := fun w ↦ pY w k.2)
      (f := fun p : ℂ × carayolTangentSpace F ↦ p.1) (hpY_an k.2) analyticAt_fst)) ?_ fun p ↦ ?_
  · have h_im : ∀ᶠ w : ℂ in nhds (w₀ : ℂ), 0 < w.im :=
      Complex.continuous_im.continuousAt (Ioi_mem_nhds w₀.im_pos)
    have h_ev : ∀ᶠ p : ℂ × carayolTangentSpace F in nhds ((w₀ : ℂ), u₀),
        (0 < p.1.im ∧ P_Y.IsHomogeneousCoords (if hw : 0 < p.1.im then L.G_Y.complexPts (L.hκ_Y.symm.mp (g, ⟨p.1, hw⟩))
          else L.G_Y.complexPts (L.hκ_Y.symm.mp (g, w₀))) (pY p.1)) ∧
        pkg.X.lineBundle.IsHomogeneousCoords (if hw : 0 < p.1.im then (pkg.e (pkg.hκ.symm.mp (g, ⟨p.1, hw⟩)) p.2).left
          else (pkg.e (pkg.hκ.symm.mp (g, w₀)) p.2).left) (pX p) :=
      (continuousAt_fst.eventually (h_im.and hpY_coords)).and hpX_coords
    refine h_ev.mono fun p ⟨⟨hw, hbase⟩, hfib⟩ ↦ ?_
    simp only [hw, ↓reduceDIte] at hbase hfib ⊢
    have h1 : X_Y.lineBundle.IsHomogeneousCoords (L.e_Y (g, ⟨p.1, hw⟩) p.2).left (pX p) := by
      change (pkg.X.lineBundle.pull L.toBaseAb.left).IsHomogeneousCoords _ _
      rw [New.LineBundle.IsHomogeneousCoords.pull_iff, L.e_Y_toBaseAb]; exact hfib
    have h2 : (P_Y.pull X_Y.total.hom).IsHomogeneousCoords (L.e_Y (g, ⟨p.1, hw⟩) p.2).left (pY p.1) := by
      change (P_Y.pull L.G_Y.univAb.hom).IsHomogeneousCoords _ _
      rw [New.LineBundle.IsHomogeneousCoords.pull_iff, Over.w]; exact hbase
    exact h1.mul h2
  · by_cases hw : 0 < p.1.im
    · simp only [hw, ↓reduceDIte]
      change (L.e_Y (g, ⟨p.1, hw⟩) p.2).left ≫ L.G_Y.univAb.hom ≫ L.G_Y.base.hom = _
      rw [← Category.assoc, Over.w]; exact L.h_over _
    · simp only [hw, ↓reduceDIte]
      change (L.e_Y (g, w₀) p.2).left ≫ L.G_Y.univAb.hom ≫ L.G_Y.base.hom = _
      rw [← Category.assoc, Over.w]; exact L.h_over _

/-- Joint holomorphy of `(z, v) ↦ (L.e_Y (g, carayolCanonZ g z) (carayolCanonTorusIso g z v)).left`. -/
theorem carayolLevelCover_e_Y_canon_holomorphicAt (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [New.Variety.HasProjEmbedding L.G_Y.base.hom]
    (g : carayolSimilAdelic D d) (z₀ : UpperHalfPlane) (v₀ : carayolTangentSpace F) :
    New.HolomorphicAt (fun q : ℂ × carayolTangentSpace F ↦
      if hw : 0 < q.1.im then
        (L.e_Y (g, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) g ⟨q.1, hw⟩)
          (carayolCanonTorusIso hindef hindef.1 d g ⟨q.1, hw⟩ q.2)).left
      else (L.e_Y (g, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) g z₀)
        (carayolCanonTorusIso hindef hindef.1 d g z₀ q.2)).left) ((z₀ : ℂ), v₀) := by
  let e₀ := Classical.choice hindef.1; let fs := carayolFrameShift hindef d (e₀ := e₀) g
  have hfs_inv_pos : 0 < (fs.1⁻¹ : GL (Fin 2) ℝ).det.val := by simpa [map_inv] using inv_pos.mpr fs.2.1
  obtain ⟨hmob_an, hmob_ev, -⟩ := carayol_mobius_analyticAt fs.1⁻¹ hfs_inv_pos z₀
  let mob : ℂ → ℂ := fun w ↦ (((fs.1⁻¹ : GL (Fin 2) ℝ).val 0 0 : ℂ) * w + ((fs.1⁻¹ : GL (Fin 2) ℝ).val 0 1 : ℂ)) /
    (((fs.1⁻¹ : GL (Fin 2) ℝ).val 1 0 : ℂ) * w + ((fs.1⁻¹ : GL (Fin 2) ℝ).val 1 1 : ℂ))
  let w₀ := carayolCanonZ hindef d (e₀ := e₀) g z₀
  have hmob0 : mob (z₀ : ℂ) = (w₀ : ℂ) := (hmob_ev.self_of_nhds).2
  let eval₁ : ℂ × carayolTangentSpace F → ℂ × carayolTangentSpace F := fun q ↦
    (mob q.1, if hw : 0 < q.1.im then carayolCanonTorusIso hindef hindef.1 d g ⟨q.1, hw⟩ q.2 else 0)
  have hmob_q : AnalyticAt ℂ (fun q : ℂ × carayolTangentSpace F ↦ mob q.1) ((z₀ : ℂ), v₀) :=
    AnalyticAt.comp (g := mob) (f := fun q : ℂ × carayolTangentSpace F ↦ q.1) hmob_an analyticAt_fst
  have heval0 : eval₁ ((z₀ : ℂ), v₀) = ((w₀ : ℂ), carayolCanonTorusIso hindef hindef.1 d g z₀ v₀) :=
    Prod.ext hmob0 (dite_eq_left_of_eq_true (eq_true z₀.im_pos))
  refine carayol_holomorphicAt_congr
    ((heval0 ▸ carayolLevelCover_e_Y_holomorphicAt L g w₀
      (carayolCanonTorusIso hindef hindef.1 d g z₀ v₀)).comp (g := eval₁)
      (hmob_q.prod (carayolCanonTorusIso_analyticAt hindef d g z₀ v₀)))
    ((continuousAt_fst.eventually hmob_ev).mono fun q ⟨hw, hmob_eq⟩ ↦ ?_)
  have hmob_q_eq : mob q.1 = ((fs.1⁻¹ • (⟨q.1, hw⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) := hmob_eq
  have hw_mob : 0 < (mob q.1).im := hmob_q_eq.symm ▸ (fs.1⁻¹ • (⟨q.1, hw⟩ : UpperHalfPlane)).im_pos
  dsimp only [eval₁]; simp only [hw, hw_mob, ↓reduceDIte]
  rw [show (⟨mob q.1, hw_mob⟩ : UpperHalfPlane) = carayolCanonZ hindef d (e₀ := e₀) g ⟨q.1, hw⟩ from UpperHalfPlane.ext hmob_q_eq]

/-- Opaque-`X` wrapper identifying `Limits.Pi.lift` across equal base points. -/
private lemma pi_lift_left_eq_of_eq {S : Scheme} {A : Over S} {I : Type} [Finite I]
    {b₁ b₂ : Spec (CommRingCat.of ℂ) ⟶ S} (hb : b₁ = b₂)
    (f₁ : I → (Over.mk b₁ ⟶ A)) (f₂ : I → (Over.mk b₂ ⟶ A))
    (hf : ∀ i, (f₁ i).left = (f₂ i).left) :
    (Limits.Pi.lift f₁).left = (Limits.Pi.lift f₂).left := by
  subst hb
  exact congrArg CommaMorphism.left (Limits.Pi.hom_ext _ _ fun i ↦ by
    rw [Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π]; exact Over.OverMorphism.ext (hf i))

/-- Joint holomorphy of `(z, m) ↦ (L.datumPt hR_alg ν ⟨⟨z, hw⟩, g, m⟩).left` at `(z₀, m₀)`. -/
theorem carayolLevelCover_datumPt_holomorphicAt (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom) (ν : ℕ)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (g : carayolSimilAdelic D d) (z₀ : UpperHalfPlane) (m₀ : Fin ν → carayolTangentSpace F) :
    New.HolomorphicAt (fun p : ℂ × (Fin ν → carayolTangentSpace F) ↦
      if hw : 0 < p.1.im then (L.datumPt hR_alg ν ⟨⟨p.1, hw⟩, g, p.2⟩).left
      else (L.datumPt hR_alg ν ⟨z₀, g, p.2⟩).left) ((z₀ : ℂ), m₀) := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  have _ : New.Variety.HasProjEmbedding L.G_Y.base.hom := carayolLevelCover_hasProjEmbedding_base L (ν := ν)
  let e₀ := Classical.choice hindef.1; let X_Y := L.toThetaFamily
  let iso : (Over.map L.G_Y.base.hom).obj (Limits.piObj fun _ : Fin ν ↦ X_Y.total) ≅
      L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν := carayolKugaSatoIso L.G_Y X_Y rfl ν
  have _ : IsProper (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom := (L.h_kugaSato ν).2.1
  obtain ⟨I_Y, P_Y, _, hPY⟩ := (New.Variety.hasProjEmbedding_iff L.G_Y.base.hom).1 ‹_›
  let _ : Fintype I_Y := Fintype.ofFinite I_Y
  let _ : Fintype (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)) := Fintype.ofFinite _
  have _ : New.Variety.HasProjEmbedding ((Over.map L.G_Y.base.hom).obj X_Y.total).hom :=
    (New.Variety.hasProjEmbedding_iff _).2 ⟨_, _, inferInstance, X_Y.embeds.mul hPY⟩
  let fs := carayolFrameShift hindef d (e₀ := e₀) g
  have hfs_inv_pos : 0 < (fs.1⁻¹ : GL (Fin 2) ℝ).det.val := by simpa [map_inv] using inv_pos.mpr fs.2.1
  obtain ⟨hmob_an, hmob_ev, -⟩ := carayol_mobius_analyticAt fs.1⁻¹ hfs_inv_pos z₀
  let mob : ℂ → ℂ := fun w ↦ (((fs.1⁻¹ : GL (Fin 2) ℝ).val 0 0 : ℂ) * w + ((fs.1⁻¹ : GL (Fin 2) ℝ).val 0 1 : ℂ)) /
    (((fs.1⁻¹ : GL (Fin 2) ℝ).val 1 0 : ℂ) * w + ((fs.1⁻¹ : GL (Fin 2) ℝ).val 1 1 : ℂ))
  let w₀ := carayolCanonZ hindef d (e₀ := e₀) g z₀
  have hmob0 : mob (z₀ : ℂ) = (w₀ : ℂ) := (hmob_ev.self_of_nhds).2
  let base_pt : ℂ × (Fin ν → carayolTangentSpace F) → (Spec (CommRingCat.of ℂ) ⟶ L.G_Y.base.left) := fun p ↦
    if hw : 0 < p.1.im then L.G_Y.complexPts (L.hκ_Y.symm.mp (g, carayolCanonZ hindef d (e₀ := e₀) g ⟨p.1, hw⟩))
    else L.G_Y.complexPts (L.hκ_Y.symm.mp (g, w₀))
  let fib_pt (p : ℂ × (Fin ν → carayolTangentSpace F)) (i : Fin ν) : Over.mk (base_pt p) ⟶ X_Y.total :=
    if hw : 0 < p.1.im then
      Over.homMk (L.e_Y (g, carayolCanonZ hindef d (e₀ := e₀) g ⟨p.1, hw⟩)
        (carayolCanonTorusIso hindef hindef.1 d g ⟨p.1, hw⟩ (p.2 i))).left
        (by rw [show base_pt p = _ from dite_eq_left_of_eq_true (eq_true hw)]; exact Over.w _)
    else
      Over.homMk (L.e_Y (g, w₀) (carayolCanonTorusIso hindef hindef.1 d g z₀ (p.2 i))).left
        (by rw [show base_pt p = _ from dite_eq_right_of_eq_false (eq_false hw)]; exact Over.w _)
  have hbase_1 : New.HolomorphicAt (fun z : ℂ ↦
      if hw : 0 < z.im then L.G_Y.complexPts (L.hκ_Y.symm.mp (g, carayolCanonZ hindef d (e₀ := e₀) g ⟨z, hw⟩))
      else L.G_Y.complexPts (L.hκ_Y.symm.mp (g, w₀))) (z₀ : ℂ) := by
    refine carayol_holomorphicAt_congr ((hmob0 ▸ L.h_hol g w₀).comp (g := mob) hmob_an)
      (hmob_ev.mono fun z ⟨hw, hmob_eq⟩ ↦ ?_)
    have hmob_z : mob z = ((fs.1⁻¹ • (⟨z, hw⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) := hmob_eq
    have hw_mob : 0 < (mob z).im := hmob_z.symm ▸ (fs.1⁻¹ • (⟨z, hw⟩ : UpperHalfPlane)).im_pos
    simp only [hw, hw_mob, ↓reduceDIte]
    rw [show (⟨mob z, hw_mob⟩ : UpperHalfPlane) = carayolCanonZ hindef d (e₀ := e₀) g ⟨z, hw⟩ from UpperHalfPlane.ext hmob_z]
  have h1_base := carayol_holomorphicAt_comp_fst (W := Fin ν → carayolTangentSpace F) (w₀ := m₀) hbase_1
  have h2_fib (i : Fin ν) := carayol_holomorphicAt_comp_proj (W := carayolTangentSpace F) (m₀ := m₀) i
    (carayolLevelCover_e_Y_canon_holomorphicAt L g z₀ (m₀ i))
  have hfp := carayol_fibrePower_holomorphicAt iso
    (Spec.map (CommRingCat.ofHom ((cmEmbAt F d τ₀).comp (𝓡).val))) base_pt fib_pt
    (fun p ↦ by
      by_cases hw : 0 < p.1.im
      · dsimp only [base_pt]; rw [dite_eq_left_of_eq_true (eq_true hw)]; exact L.h_over _
      · dsimp only [base_pt]; rw [dite_eq_right_of_eq_false (eq_false hw)]; exact L.h_over _)
    h1_base
    (fun i ↦ carayol_holomorphicAt_congr (h2_fib i)
      (Filter.Eventually.of_forall fun p ↦ by
        by_cases hw : 0 < p.1.im
        · simp only [fib_pt, hw, ↓reduceDIte]; rfl
        · simp only [fib_pt, hw, ↓reduceDIte]; rfl))
  refine carayol_holomorphicAt_congr hfp (Filter.Eventually.of_forall fun p ↦ ?_)
  by_cases hw : 0 < p.1.im
  · have h1 := pi_lift_left_eq_of_eq (dite_eq_left_of_eq_true (eq_true hw)) (fib_pt p)
      (fun i : Fin ν ↦ L.e_Y (g, carayolCanonZ hindef d (e₀ := e₀) g ⟨p.1, hw⟩)
        (carayolCanonTorusIso hindef hindef.1 d g ⟨p.1, hw⟩ (p.2 i)))
      (fun i ↦ by simp only [fib_pt, hw, ↓reduceDIte]; rfl)
    dsimp only; rw [dite_eq_left_of_eq_true (eq_true hw)]
    exact congrArg (· ≫ iso.hom.left) h1
  · have h1 := pi_lift_left_eq_of_eq (dite_eq_right_of_eq_false (eq_false hw)) (fib_pt p)
      (fun i : Fin ν ↦ L.e_Y (g, w₀) (carayolCanonTorusIso hindef hindef.1 d g z₀ (p.2 i)))
      (fun i ↦ by simp only [fib_pt, hw, ↓reduceDIte]; rfl)
    dsimp only; rw [dite_eq_right_of_eq_false (eq_false hw)]
    exact congrArg (· ≫ iso.hom.left) h1

end HolomorphyAndImmersion

end Lib.HilbertGalois.Carayol
