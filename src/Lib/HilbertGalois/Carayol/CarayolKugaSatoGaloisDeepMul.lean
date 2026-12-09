module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisSplit
import Lib.HilbertGalois.Carayol.CarayolGaloisCoverInj
import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPtProps
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import TauCeti.NumberTheory.NumberField.Countable

/-!
# Kuga–Sato Deep-Cover CM Multiplier Map & Commutativity

Proves:
1. `CarayolLevelCoverDatum.deepMulMap`, `deepDatumPt_actCM`, `deepMulMap_comp_toKugaSato`:
   fiberwise CM multiplication `2 * cM i` on `L.deepFibrePower ν hM`.
2. `carayolSimilModuliPoint_actCM_act`, `carayolDeepGraphClosure_liftCM`:
   lifting `pt ↦ pt.actCM τ₀ 1 cM` to `C.scheme`.
3. `carayol_corresp_comm_mulMap` & `carayol_splitCover_commute_mulMap`:
   `Commute (carayolSimilKugaSatoMulMap ... cM)^* Op` for any correspondence operator on `C`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section DeepMulMap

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
local notation "𝒦" => carayolExtraLevelStab 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)
  (pkg.r ^ pkg.i_cut) s a
local notation "ℳ" => carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b

/-- Endomorphism of `L.deepFibrePower ν hM` acting as `id` on `T_M`-torsion factors and by
`(2 * cM i)` on the `i`-th Kuga–Sato factor. -/
def CarayolLevelCoverDatum.deepMulMap (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    (ν : ℕ) {M : ℕ} (hM : 0 < M) (cM : Fin ν → 𝓞 (cmCompositum F d)) :
    L.deepFibrePower ν hM ⟶ L.deepFibrePower ν hM :=
  letI := pkg.hfinJ; letI := pkg.hModI
  letI := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM
  let X_Y := L.toThetaFamily
  let T_M := carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M
  let ψ : X_Y.fibrePower (T_M ⊕ Fin ν) ⟶ X_Y.fibrePower (T_M ⊕ Fin ν) :=
    Limits.Pi.lift fun
      | Sum.inl t => Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inl t)
      | Sum.inr i => Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inr i) ≫ ((2 * cM i) • 𝟙 X_Y.total)
  (Over.map L.G_Y.base.hom).map ψ

/-- Compatibility of `L.deepDatumPt` with `actCM τ₀ 1 cM` and `L.deepMulMap ν hM cM`. -/
lemma CarayolLevelCoverDatum.deepDatumPt_actCM (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M) (pt : CarayolSimilModuliPoint F D d ν)
    (cM : Fin ν → 𝓞 (cmCompositum F d)) :
    L.deepDatumPt hR_alg ν hM (pt.actCM τ₀ 1 cM) =
      L.deepDatumPt hR_alg ν hM pt ≫ L.deepMulMap ν hM cM := by
  let _ := pkg.hfinJ; let _ := pkg.hModI; let X_Y := L.toThetaFamily
  let _ := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM
  let T_M := carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M
  let e₀ := Classical.choice hindef.1; let z' := carayolCanonZ hindef d (e₀ := e₀) pt.g pt.z
  have hact : pt.actCM τ₀ 1 cM = ⟨pt.z, pt.g, fun i ↦ carayolCMActionLin τ₀ d pt.z (2 * cM i) (pt.marked i)⟩ := by
    cases pt; simp [CarayolSimilModuliPoint.actCM, CarayolSimilModuliPoint.actMarked]
  rw [hact]; apply Over.OverMorphism.ext
  let ψ : X_Y.fibrePower (T_M ⊕ Fin ν) ⟶ X_Y.fibrePower (T_M ⊕ Fin ν) :=
    Limits.Pi.lift fun
      | Sum.inl t => Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inl t)
      | Sum.inr i => Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inr i) ≫ ((2 * cM i) • 𝟙 X_Y.total)
  let p₁ : Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp (pt.g, z'))) ⟶ X_Y.fibrePower (T_M ⊕ Fin ν) :=
    Over.homMk (L.deepDatumPt hR_alg ν hM ⟨pt.z, pt.g, fun i ↦ carayolCMActionLin τ₀ d pt.z (2 * cM i) (pt.marked i)⟩).left
      (Over.w (Limits.Pi.lift _))
  let p₂ : Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp (pt.g, z'))) ⟶ X_Y.fibrePower (T_M ⊕ Fin ν) :=
    Over.homMk ((L.deepDatumPt hR_alg ν hM pt).left ≫ ψ.left) (by rw [Category.assoc, ψ.w]; exact Over.w (Limits.Pi.lift _))
  change (L.deepDatumPt hR_alg ν hM _).left = (L.deepDatumPt hR_alg ν hM pt).left ≫ ψ.left
  refine congrArg CommaMorphism.left (Limits.Pi.hom_ext p₁ p₂ fun j ↦ Over.OverMorphism.ext ?_)
  change (L.deepDatumPt hR_alg ν hM _).left ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) j).left =
    ((L.deepDatumPt hR_alg ν hM pt).left ≫ ψ.left) ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) j).left
  rw [Category.assoc]
  cases j with
  | inl t =>
    have hψ : ψ.left ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inl t)).left =
        (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inl t)).left := by
      rw [← Over.comp_left, Limits.Pi.lift_comp_π]
    rw [hψ]
    exact (L.deepDatumPt_comp_pi_inl hR_alg ν hM _ t).trans (L.deepDatumPt_comp_pi_inl hR_alg ν hM pt t).symm
  | inr i =>
    have hψ : ψ.left ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inr i)).left =
        (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inr i)).left ≫ ((2 * cM i) • 𝟙 X_Y.total).left := by
      rw [← Over.comp_left, Limits.Pi.lift_comp_π]; rfl
    rw [hψ, ← Category.assoc]
    refine (L.deepDatumPt_comp_pi_inr hR_alg ν hM _ i).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ ((2 * cM i) • 𝟙 X_Y.total).left) (L.deepDatumPt_comp_pi_inr hR_alg ν hM pt i)).symm
    refine Eq.trans (congrArg Over.Hom.left ?_)
      (Over.comp_left _ _ _ (L.e_Y _ _) ((2 * cM i) • 𝟙 X_Y.total))
    refine (congrArg (L.e_Y (pt.g, z'))
      (carayolCanonTorusIso_cm hindef hindef.1 d pt.g pt.z (2 * cM i) (pt.marked i))).trans ?_
    exact (L.e_Y_smul (pt.g, z') (2 * cM i) _).symm.trans <|
      (congrArg ((2 * cM i) • ·) (Category.comp_id _).symm).trans
        (New.ModuleObj.comp_smul (L.e_Y _ _) (2 * cM i) (𝟙 X_Y.total)).symm

/-- Projection compatibility `deepMulMap ≫ deepToKugaSato = deepToKugaSato ≫ kugaSatoMulMap`. -/
lemma CarayolLevelCoverDatum.deepMulMap_comp_toKugaSato (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    (ν : ℕ) {M : ℕ} (hM : 0 < M) (cM : Fin ν → 𝓞 (cmCompositum F d)) :
    letI := pkg.hfinJ; letI := pkg.hModI
    L.deepMulMap ν hM cM ≫ L.deepToKugaSato ν hM =
      L.deepToKugaSato ν hM ≫ carayolSimilKugaSatoMulMap L.G_Y L.toThetaFamily rfl cM := by
  let _ := pkg.hfinJ; let _ := pkg.hModI; let X_Y := L.toThetaFamily
  let _ := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM
  apply Over.OverMorphism.ext
  dsimp only [CarayolLevelCoverDatum.deepMulMap, CarayolLevelCoverDatum.deepToKugaSato, carayolSimilKugaSatoMulMap]
  simp only [Over.comp_left, Over.map_map_left, Category.assoc]
  have h_inv : (carayolKugaSatoIso L.G_Y X_Y rfl ν).hom.left ≫
      (carayolKugaSatoIso L.G_Y X_Y rfl ν).inv.left = 𝟙 _ := by
    rw [← Over.comp_left, Iso.hom_inv_id]; rfl
  rw [← Category.assoc ((carayolKugaSatoIso L.G_Y X_Y rfl ν).hom.left), h_inv, Category.id_comp,
    ← Category.assoc _ _ ((carayolKugaSatoIso L.G_Y X_Y rfl ν).hom.left),
    ← Category.assoc _ _ ((carayolKugaSatoIso L.G_Y X_Y rfl ν).hom.left), ← Over.comp_left, ← Over.comp_left]
  refine congrArg (· ≫ (carayolKugaSatoIso L.G_Y X_Y rfl ν).hom.left)
    (congrArg Over.Hom.left (Limits.Pi.hom_ext _ _ fun i ↦ ?_))
  rw [Category.assoc, Category.assoc, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π,
    Limits.Pi.lift_comp_π, ← Category.assoc, Limits.Pi.lift_comp_π]

lemma carayolSimilModuliPoint_actCM_act {ν : ℕ} (pt : CarayolSimilModuliPoint F D d ν)
    (h : carayolSimilAdelic D d) (cM : Fin ν → 𝓞 (cmCompositum F d)) :
    (pt.actCM τ₀ 1 cM).act h = (pt.act h).actCM τ₀ 1 cM := by
  cases pt; simp [CarayolSimilModuliPoint.act, CarayolSimilModuliPoint.actCM, CarayolSimilModuliPoint.actMarked]

/-- Lift `pt ↦ pt.actCM τ₀ 1 cM` to an endomorphism of any `CarayolDeepGraphClosure`. -/
lemma carayolDeepGraphClosure_liftCM (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    {J : Type} [Finite J] {γ : J → carayolSimilAdelic D d}
    (C : CarayolDeepGraphClosure L hR_alg ν hM γ) (cM : Fin ν → 𝓞 (cmCompositum F d)) :
    letI := pkg.hfinJ; letI := pkg.hModI
    ∃ m_tilde : C.scheme ⟶ C.scheme,
      (∀ pt, C.point pt ≫ m_tilde = C.point (pt.actCM τ₀ 1 cM)) ∧
      m_tilde ≫ C.proj none = C.proj none ≫ L.deepMulMap ν hM cM ∧
      ∀ j, m_tilde ≫ C.proj (some j) =
        C.proj (some j) ≫ carayolSimilKugaSatoMulMap L.G_Y L.toThetaFamily rfl cM := by
  have _ : IsProper C.scheme.hom := (carayolDeepGraphClosure_isProper_and_projective L hR_alg ν hM C).1
  have _ : Countable 𝓡 := Subtype.countable
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let g_none : carayolDeepTarget L ν hM J none ⟶ carayolDeepTarget L ν hM J none := L.deepMulMap ν hM cM
  let g_some : ∀ j : J, carayolDeepTarget L ν hM J (some j) ⟶ carayolDeepTarget L ν hM J (some j) :=
    fun _ ↦ carayolSimilKugaSatoMulMap L.G_Y L.toThetaFamily rfl cM
  obtain ⟨m_tilde, hm_proj, hm_pt⟩ := C.exists_lift (fun pt ↦ pt.actCM τ₀ 1 cM)
    (Option.rec (C.proj none ≫ g_none) (fun j ↦ C.proj (some j) ≫ g_some j)) fun pt o ↦ by
    cases o with
    | none =>
      refine (Category.assoc _ _ _).symm.trans ?_
      refine Eq.trans (congrArg (· ≫ g_none) (C.point_comp_proj pt none)) ?_
      exact (L.deepDatumPt_actCM hR_alg ν hM pt cM).symm
    | some j =>
      refine (Category.assoc _ _ _).symm.trans ?_
      refine Eq.trans (congrArg (· ≫ g_some j) (C.point_comp_proj pt (some j))) ?_
      exact ((congrArg (L.datumPt hR_alg ν) (carayolSimilModuliPoint_actCM_act pt (γ j) cM)).trans
        (L.datumPt_actCM hR_alg (pt.act (γ j)) cM)).symm
  exact ⟨m_tilde, hm_pt, hm_proj none, fun j ↦ hm_proj (some j)⟩

private lemma corresp_comm_of_lift {ℓ n : ℕ} [New.ThePrime ℓ] [Algebra 𝓡 New.Ω]
    {Y W : Over (Spec (CommRingCat.of 𝓡))} [IsProper Y.hom] [IsProper W.hom]
    {π₁ : W ⟶ Y}
    (h_inj : Function.Injective ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n).map π₁.op).hom)
    {ι : Type} [Fintype ι] {u : ι → (W ⟶ Y)}
    {Op : Module.End ℚ_[ℓ] ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n).obj (.op Y))}
    (hOp : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n π₁ u Op)
    {m_Ks : Y ⟶ Y} {m_W : W ⟶ W}
    (hm_π : m_W ≫ π₁ = π₁ ≫ m_Ks) (hm_u : ∀ i, m_W ≫ u i = u i ≫ m_Ks) :
    Commute ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n).map m_Ks.op).hom Op := by
  let H := New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n
  have hcomp {A B C : Over (Spec (CommRingCat.of 𝓡))} (f : A ⟶ B) (g : B ⟶ C) (v) :
      (H.map f.op).hom ((H.map g.op).hom v) = (H.map (f ≫ g).op).hom v := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← H.map_comp, ← op_comp]
  rw [commute_iff_eq]; ext x; apply h_inj
  simp only [mul_apply_eq_comp]
  have h1 := congrArg (fun L_m ↦ L_m ((H.map m_Ks.op).hom x)) hOp
  have h2 := congrArg (fun L_m ↦ (H.map m_W.op).hom (L_m x)) hOp
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum] at h1 h2
  calc (H.map π₁.op).hom ((H.map m_Ks.op).hom (Op x))
      = (H.map (π₁ ≫ m_Ks).op).hom (Op x) := hcomp π₁ m_Ks (Op x)
    _ = (H.map (m_W ≫ π₁).op).hom (Op x) := by rw [hm_π]
    _ = (H.map m_W.op).hom ((H.map π₁.op).hom (Op x)) := (hcomp m_W π₁ (Op x)).symm
    _ = ∑ i, (H.map m_W.op).hom ((H.map (u i).op).hom x) := h2
    _ = ∑ i, (H.map (m_W ≫ u i).op).hom x := Finset.sum_congr rfl fun i _ ↦ hcomp m_W (u i) x
    _ = ∑ i, (H.map (u i ≫ m_Ks).op).hom x := Finset.sum_congr rfl fun i _ ↦ by rw [hm_u i]
    _ = ∑ i, (H.map (u i).op).hom ((H.map m_Ks.op).hom x) := Finset.sum_congr rfl fun i _ ↦ (hcomp (u i) m_Ks x).symm
    _ = (H.map π₁.op).hom (Op ((H.map m_Ks.op).hom x)) := h1.symm

/-- Commutativity of `(carayolSimilKugaSatoMulMap cM)^*` with any correspondence operator on a
`CarayolDeepGraphClosure`. -/
theorem carayol_corresp_comm_mulMap {ℓ n : ℕ} [New.ThePrime ℓ] [Algebra 𝓡 New.Ω]
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom) (ν : ℕ)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    {M : ℕ} (hM : 0 < M) {J : Type} [Finite J] {γ : J → carayolSimilAdelic D d}
    (C : CarayolDeepGraphClosure L hR_alg ν hM γ)
    {W : Over (Spec (CommRingCat.of 𝓡))} [IsProper W.hom] (hW : W = C.scheme)
    (π₁ : W ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν)
    (h_inj : Function.Injective ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n).map π₁.op).hom)
    (hπ : ∀ pt, C.point pt ≫ (eqToHom hW.symm ≫ π₁) = L.datumPt hR_alg ν pt)
    {ι : Type} [Fintype ι] (γ_u : ι → carayolSimilAdelic D d)
    (u : ι → (W ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν))
    (hu : ∀ pt i, C.point pt ≫ (eqToHom hW.symm ≫ u i) = L.datumPt hR_alg ν (pt.act (γ_u i)))
    {Op : Module.End ℚ_[ℓ] ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n).obj
      (.op (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν)))}
    (hOp : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n π₁ u Op)
    (cM : Fin ν → 𝓞 (cmCompositum F d)) :
    letI := pkg.hfinJ; letI := pkg.hModI
    Commute ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n).map
      (carayolSimilKugaSatoMulMap L.G_Y L.toThetaFamily rfl cM).op).hom Op := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  have _ : IsProper (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom := (L.h_kugaSato ν).2.1
  have _ : IsProper C.scheme.hom := (carayolDeepGraphClosure_isProper_and_projective L hR_alg ν hM C).1
  obtain ⟨m_tilde, hm_pt, -, -⟩ := carayolDeepGraphClosure_liftCM L hR_alg ν hM C cM
  let m_Ks := carayolSimilKugaSatoMulMap L.G_Y L.toThetaFamily rfl cM
  let m_W : W ⟶ W := eqToHom hW ≫ m_tilde ≫ eqToHom hW.symm
  have hm_π : m_W ≫ π₁ = π₁ ≫ m_Ks := (cancel_epi (eqToHom hW.symm)).mp <| C.isSeparatingFamily.hom_ext fun pt ↦ by
    dsimp only [m_W, m_Ks]
    calc C.point pt ≫ eqToHom hW.symm ≫ (eqToHom hW ≫ m_tilde ≫ eqToHom hW.symm) ≫ π₁
        = (C.point pt ≫ m_tilde) ≫ (eqToHom hW.symm ≫ π₁) := by
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      _ = C.point (pt.actCM τ₀ 1 cM) ≫ (eqToHom hW.symm ≫ π₁) := by rw [hm_pt pt]
      _ = L.datumPt hR_alg ν pt ≫ carayolSimilKugaSatoMulMap L.G_Y L.toThetaFamily rfl cM := by
          rw [hπ, L.datumPt_actCM]
      _ = C.point pt ≫ eqToHom hW.symm ≫ π₁ ≫ carayolSimilKugaSatoMulMap L.G_Y L.toThetaFamily rfl cM := by
          rw [← hπ pt, Category.assoc, Category.assoc]
  have hm_u (i : ι) : m_W ≫ u i = u i ≫ m_Ks := (cancel_epi (eqToHom hW.symm)).mp <| C.isSeparatingFamily.hom_ext fun pt ↦ by
    dsimp only [m_W, m_Ks]
    calc C.point pt ≫ eqToHom hW.symm ≫ (eqToHom hW ≫ m_tilde ≫ eqToHom hW.symm) ≫ u i
        = (C.point pt ≫ m_tilde) ≫ (eqToHom hW.symm ≫ u i) := by
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      _ = C.point (pt.actCM τ₀ 1 cM) ≫ (eqToHom hW.symm ≫ u i) := by rw [hm_pt pt]
      _ = L.datumPt hR_alg ν (pt.act (γ_u i)) ≫ carayolSimilKugaSatoMulMap L.G_Y L.toThetaFamily rfl cM := by
          rw [hu, carayolSimilModuliPoint_actCM_act, L.datumPt_actCM]
      _ = C.point pt ≫ eqToHom hW.symm ≫ u i ≫ carayolSimilKugaSatoMulMap L.G_Y L.toThetaFamily rfl cM := by
          rw [← hu pt i, Category.assoc, Category.assoc]
  exact corresp_comm_of_lift h_inj hOp hm_π hm_u

/-- Split-place specialization: `(carayolSimilKugaSatoMulMap cM)^*` commutes with `T` and `S`. -/
theorem carayol_splitCover_commute_mulMap {ℓ : ℕ} [New.ThePrime ℓ] [Algebra 𝓡 New.Ω]
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom) (ν : ℕ)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    {M : ℕ} (hM : 0 < M) (sp : CarayolSplitPlaceDatum pkg s a) {N : Subgroup 𝒦} [Finite (𝒦 ⧸ N)]
    (C : CarayolDeepGraphClosure L hR_alg ν hM (carayolSimilTowerPairs 𝒦 N sp.legs))
    (G : CarayolSimilSplitCoverGeom F 𝓡 (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν) sp.w)
    (hW : G.W = C.scheme) (hπ : ∀ pt, C.point pt ≫ (eqToHom hW.symm ≫ G.π₁) = L.datumPt hR_alg ν pt)
    (huT : ∀ pt (L' : CarayolDim1Subspace (sp.w.below F)),
      C.point pt ≫ (eqToHom hW.symm ≫ G.uT (carayolSplitDim1Equiv sp.w sp.hw_q L')) =
        L.datumPt hR_alg ν (pt.act (carayolHeckeIsogElem (f := sp.f) sp.hp sp.hdvd sp.hcop sp.w sp.hstar sp.φ_v L'.1)))
    (huS : ∀ pt, C.point pt ≫ (eqToHom hW.symm ≫ G.uS ()) =
      L.datumPt hR_alg ν (pt.act (carayolHeckeIsogElem (f := sp.f) sp.hp sp.hdvd sp.hcop sp.w sp.hstar sp.φ_v ⊤)))
    {n : ℕ} {T S : Module.End ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n).obj
        (.op (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν)))}
    (hT : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n G.π₁ G.uT T)
    (hS : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n G.π₁ G.uS S)
    (cM : Fin ν → 𝓞 (cmCompositum F d)) :
    letI := pkg.hfinJ; letI := pkg.hModI
    Commute ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n).map
        (carayolSimilKugaSatoMulMap L.G_Y L.toThetaFamily rfl cM).op).hom T ∧
      Commute ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of 𝓡) New.Ω n).map
        (carayolSimilKugaSatoMulMap L.G_Y L.toThetaFamily rfl cM).op).hom S := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  have _ : IsProper (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom := (L.h_kugaSato ν).2.1
  have h_inj := carayol_galoisCover_ellAdicCohom_injective G.hG n
  let e := carayolSplitDim1Equiv sp.w sp.hw_q
  refine ⟨carayol_corresp_comm_mulMap L hR_alg ν hM C hW G.π₁ h_inj hπ
      (fun L' ↦ carayolHeckeIsogElem (f := sp.f) sp.hp sp.hdvd sp.hcop sp.w sp.hstar sp.φ_v (e.symm L').1)
      G.uT (fun pt L' ↦ by have h := huT pt (e.symm L'); rw [e.apply_symm_apply] at h; exact h) hT cM,
    carayol_corresp_comm_mulMap L hR_alg ν hM C hW G.π₁ h_inj hπ
      (fun _ ↦ carayolHeckeIsogElem (f := sp.f) sp.hp sp.hdvd sp.hcop sp.w sp.hstar sp.φ_v ⊤)
      G.uS (fun pt _ ↦ huS pt) hS cM⟩

end DeepMulMap

end Lib.HilbertGalois.Carayol
