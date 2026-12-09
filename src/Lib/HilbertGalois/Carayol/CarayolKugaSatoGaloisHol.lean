module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPt
public import Lib.HilbertGalois.Carayol.CarayolSimilGraphClosure
import Lib.HilbertGalois.Carayol.CarayolCurveImmersion
import Lib.HilbertGalois.Carayol.CarayolKugaSatoAdelicTop
import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPtProps
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisHolAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisHolCore
import Lib.HilbertGalois.Carayol.CarayolKugaSatoTorusModel
import Lib.HilbertGalois.Carayol.CarayolSimilCosetFinite
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import TauCeti.NumberTheory.NumberField.Countable

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane Filter Topology
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section ImmersionAndDense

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

/-- Opaque-`W` helper: extract `v₀ = 0` from a first-order-constant base composition. -/
private lemma carayol_v0_eq_zero_of_base_const {W : Type} [New.FinComplexSpace W] {X : Scheme}
    {mob : ℂ → ℂ} {z₀ w₀ : ℂ} {m₀ vm : W} {v₀ : ℂ}
    {g : (Fin 1 → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ X)}
    (hmob_an : AnalyticAt ℂ mob z₀) (hmob0 : mob z₀ = w₀)
    (hmob_inj : ∀ v : ℂ, fderiv ℂ mob z₀ v = 0 → v = 0)
    (himm : New.IsHolomorphicImmersionAt g 0)
    (hconst : New.IsFirstOrderConst (fun p : ℂ × W ↦ g (fun _ : Fin 1 ↦ mob p.1 - w₀)) (z₀, m₀) (v₀, vm)) :
    v₀ = 0 := by
  let g_base : ℂ × W → (Fin 1 → ℂ) := fun p _ ↦ mob p.1 - w₀
  have hg0 : g_base (z₀, m₀) = 0 := funext fun _ ↦ by simp [g_base, hmob0]
  have hg_diff : HasFDerivAt g_base
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ (fderiv ℂ mob z₀).comp (ContinuousLinearMap.fst ℂ ℂ W)) (z₀, m₀) :=
    hasFDerivAt_pi.mpr fun _ ↦ ((hmob_an.differentiableAt.hasFDerivAt.comp _ hasFDerivAt_fst).sub_const _)
  have hjet := (New.isJet_comp_iff hg_diff (hg0 ▸ himm.1)).mp hconst
  rw [hg0, show (fun p ↦ g fun _ ↦ mob p.1 - w₀) (z₀, m₀) = g 0 from congrArg g hg0] at hjet
  exact hmob_inj v₀ (by simpa using congrFun (himm.2 _ hjet) 0)

/-- Opaque-`W` helper: extract fiberwise `IsFirstOrderConst` along `(z₀, ·) ↦ φ (Ψ (· i))`. -/
private lemma carayol_fib_const_of_slice {W : Type} [New.FinComplexSpace W] {ν : ℕ} {X Y : Scheme}
    {ψ : ℂ × (Fin ν → W) → (Spec (CommRingCat.of ℂ) ⟶ X)} {proj : X ⟶ Y}
    {φ : W → (Spec (CommRingCat.of ℂ) ⟶ Y)} (Ψ : W ≃L[ℂ] W)
    {z₀ : ℂ} {m₀ vm : Fin ν → W} (i : Fin ν)
    (hhol : New.HolomorphicAt ψ (z₀, m₀)) (hconst : New.IsFirstOrderConst ψ (z₀, m₀) (0, vm))
    (heq : ∀ m : Fin ν → W, ψ (z₀, m) ≫ proj = φ (Ψ (m i)))
    (hφ_hol : New.HolomorphicAt φ (Ψ (m₀ i))) :
    New.IsFirstOrderConst φ (Ψ (m₀ i)) (Ψ (vm i)) := by
  have hconst_m : New.IsFirstOrderConst (fun m : Fin ν → W ↦ ψ (z₀, m) ≫ proj) m₀ vm :=
    (New.isJet_comp_iff (hasFDerivAt_prodMk_right z₀ m₀) (hhol.comp_hom proj)).mpr (hconst.comp_hom proj)
  rw [show (fun m : Fin ν → W ↦ ψ (z₀, m) ≫ proj) = fun m ↦ φ (Ψ (m i)) from funext heq] at hconst_m
  let L_i : (Fin ν → W) →L[ℂ] W := Ψ.toContinuousLinearMap.comp (ContinuousLinearMap.proj (R := ℂ) i)
  exact (New.isJet_comp_iff L_i.hasFDerivAt hφ_hol).mp hconst_m

/-- Holomorphic immersivity (`hΨ_imm`) of the moduli chart `(z, m) ↦ L.datumPt hR_alg ν ⟨z, g, m⟩`. -/
theorem carayolLevelCover_datumPt_isHolomorphicImmersionAt
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom) (ν : ℕ)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (g : carayolSimilAdelic D d) (z₀ : UpperHalfPlane)
    (m₀ : Fin ν → carayolTangentSpace F) :
    New.IsHolomorphicImmersionAt (fun p : ℂ × (Fin ν → carayolTangentSpace F) ↦
      if hw : 0 < p.1.im then (L.datumPt hR_alg ν ⟨⟨p.1, hw⟩, g, p.2⟩).left
      else (L.datumPt hR_alg ν ⟨z₀, g, p.2⟩).left) ((z₀ : ℂ), m₀) := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let e₀ := Classical.choice hindef.1; let X_Y := L.toThetaFamily
  let iso := carayolKugaSatoIso L.G_Y X_Y rfl ν
  let ψ : ℂ × (Fin ν → carayolTangentSpace F) → _ := fun p ↦
    if hw : 0 < p.1.im then (L.datumPt hR_alg ν ⟨⟨p.1, hw⟩, g, p.2⟩).left
    else (L.datumPt hR_alg ν ⟨z₀, g, p.2⟩).left
  have hhol := carayolLevelCover_datumPt_holomorphicAt L hR_alg ν g z₀ m₀
  refine ⟨hhol, fun ⟨v₀, vm⟩ hconst ↦ ?_⟩
  let fs := carayolFrameShift hindef d (e₀ := e₀) g
  have hfs_inv_pos : 0 < (fs.1⁻¹ : GL (Fin 2) ℝ).det.val := by
    simpa [map_inv] using inv_pos.mpr fs.2.1
  obtain ⟨hmob_an, hmob_ev, hmob_inj⟩ := carayol_mobius_analyticAt fs.1⁻¹ hfs_inv_pos z₀
  let mob : ℂ → ℂ := fun w ↦ (((fs.1⁻¹ : GL (Fin 2) ℝ).val 0 0 : ℂ) * w + ((fs.1⁻¹ : GL (Fin 2) ℝ).val 0 1 : ℂ)) /
    (((fs.1⁻¹ : GL (Fin 2) ℝ).val 1 0 : ℂ) * w + ((fs.1⁻¹ : GL (Fin 2) ℝ).val 1 1 : ℂ))
  let w₀ := carayolCanonZ hindef d (e₀ := e₀) g z₀
  have hmob0 : mob (z₀ : ℂ) = (w₀ : ℂ) := (hmob_ev.self_of_nhds).2
  have hv₀ : v₀ = 0 := by
    let proj_pkg : (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).left ⟶ pkg.G.base.left :=
      iso.inv.left ≫ (X_Y.fibrePower (Fin ν)).hom ≫ L.π_base
    have hbase_const := hconst.comp_hom proj_pkg
    have hbase_eq : (fun p : ℂ × (Fin ν → carayolTangentSpace F) ↦ ψ p ≫ proj_pkg) =ᶠ[nhds ((z₀ : ℂ), m₀)]
        fun p ↦ (fun t : Fin 1 → ℂ ↦ if hw : 0 < ((w₀ : ℂ) + t 0).im then
          pkg.G.complexPts (pkg.hκ.symm.mp (g, ⟨(w₀ : ℂ) + t 0, hw⟩))
        else pkg.G.complexPts (pkg.hκ.symm.mp (g, w₀))) (fun _ ↦ mob p.1 - (w₀ : ℂ)) := by
      refine (continuousAt_fst.eventually hmob_ev).mono fun p ⟨hw, hmob_eq⟩ ↦ ?_
      have hmob_p : mob p.1 = ((fs.1⁻¹ • (⟨p.1, hw⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) := hmob_eq
      have hw_mob : 0 < (mob p.1).im := hmob_p.symm ▸ (fs.1⁻¹ • (⟨p.1, hw⟩ : UpperHalfPlane)).im_pos
      have hsum : (w₀ : ℂ) + (mob p.1 - (w₀ : ℂ)) = mob p.1 := by ring
      have hcz : (⟨(w₀ : ℂ) + (mob p.1 - (w₀ : ℂ)), by rwa [hsum]⟩ : UpperHalfPlane) =
          carayolCanonZ hindef d (e₀ := e₀) g ⟨p.1, hw⟩ := UpperHalfPlane.ext (hsum.trans hmob_p)
      have hinv : iso.hom.left ≫ iso.inv.left = 𝟙 _ := by rw [← Over.comp_left, Iso.hom_inv_id]; rfl
      dsimp only [ψ, proj_pkg, CarayolLevelCoverDatum.datumPt]
      rw [dite_eq_left_of_eq_true (eq_true hw), dite_eq_left_of_eq_true (eq_true (by rwa [hsum]))]
      change (_ ≫ iso.hom.left) ≫ (iso.inv.left ≫ (X_Y.fibrePower (Fin ν)).hom ≫ L.π_base) = _
      rw [Category.assoc, ← Category.assoc iso.hom.left, hinv, Category.id_comp, ← Category.assoc, Over.w]
      change L.G_Y.complexPts (L.hκ_Y.symm.mp (g, carayolCanonZ hindef d (e₀ := e₀) g ⟨p.1, hw⟩)) ≫ L.π_base = _
      rw [L.hπ_pts, hcz]
    have himm_base := carayol_uhp_family_isHolomorphicImmersionAt hindef 𝒪 d pkg.P_pel.α Q pkg.b
      (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g)
      (fun z ↦ pkg.e (pkg.hκ.symm.mp (g, z)))
      (fun z u ↦ by simpa using pkg.he_ker (pkg.hκ.symm.mp (g, z)) u)
      w₀ (pkg.h_hol g w₀).1 (pkg.h_hol g w₀).2
    have hconst' : New.IsFirstOrderConst (fun p : ℂ × (Fin ν → carayolTangentSpace F) ↦ (fun t : Fin 1 → ℂ ↦
        if hw : 0 < ((w₀ : ℂ) + t 0).im then pkg.G.complexPts (pkg.hκ.symm.mp (g, ⟨(w₀ : ℂ) + t 0, hw⟩))
        else pkg.G.complexPts (pkg.hκ.symm.mp (g, w₀))) (fun _ ↦ mob p.1 - (w₀ : ℂ))) ((z₀ : ℂ), m₀) (v₀, vm) := by
      have hc := hbase_const.congr hbase_eq
      have h0 := hbase_eq.self_of_nhds
      dsimp only [New.IsFirstOrderConst, ψ] at hc h0 ⊢
      rw [Category.assoc] at hc
      rwa [h0] at hc
    exact carayol_v0_eq_zero_of_base_const (W := Fin ν → carayolTangentSpace F) hmob_an hmob0 hmob_inj himm_base hconst'
  subst hv₀
  refine Prod.ext rfl (funext fun i ↦ ?_)
  let n₀ := (g, w₀)
  let x₀ : CarayolThetaObject X_Y (Spec (CommRingCat.of ℂ)) := L.G_Y.complexPts (L.hκ_Y.symm.mp n₀)
  obtain ⟨m_x, hm_x⟩ := carayolLevelCover_torusModel_complex L n₀
  have hm_x_exp := hm_x.1
  let Ψ_g := carayolCanonTorusIso hindef hindef.1 d g z₀
  let proj_i : (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).left ⟶ X_Y.total.left :=
    iso.inv.left ≫ (Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i).left
  have hfib_const : New.IsFirstOrderConst (fun u : carayolTangentSpace F ↦
      (L.e_Y n₀ u).left) (Ψ_g (m₀ i)) (Ψ_g (vm i)) := by
    refine carayol_fib_const_of_slice (W := carayolTangentSpace F) (proj := proj_i) Ψ_g i hhol hconst (fun m ↦ ?_) ?_
    · have hinv : iso.hom.left ≫ iso.inv.left = 𝟙 _ := by rw [← Over.comp_left, Iso.hom_inv_id]; rfl
      have hif : ψ ((z₀ : ℂ), m) = (L.datumPt hR_alg ν ⟨z₀, g, m⟩).left :=
        dite_eq_left_of_eq_true (eq_true z₀.im_pos)
      refine (congrArg (· ≫ proj_i) hif).trans ?_
      let φm : Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n₀)) ⟶ X_Y.fibrePower (Fin ν) :=
        Limits.Pi.lift fun j : Fin ν ↦ L.e_Y n₀ (Ψ_g (m j))
      change (φm.left ≫ iso.hom.left) ≫ (iso.inv.left ≫ (Limits.Pi.π (fun _ : Fin ν ↦ X_Y.total) i).left) = _
      rw [Category.assoc, ← Category.assoc iso.hom.left, hinv, Category.id_comp]
      exact congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (f := fun _ : Fin ν ↦ X_Y.total) (fun j ↦ L.e_Y n₀ (Ψ_g (m j))) i)
    · have h1 := (m_x.uniformisation.immersive (Ψ_g (m₀ i))).1.comp_hom x₀.toFamily.left
      refine carayol_holomorphicAt_congr h1 (Filter.Eventually.of_forall fun u ↦ ?_)
      rw [New.atGeneric_eq, hm_x_exp]
      exact (congrArg CommaMorphism.left (New.IsGroupBaseChange.pointEquiv_apply _ _)).symm.trans
        (congrArg CommaMorphism.left ((x₀.isGroupBaseChange.pointEquiv (T := 𝟙_ (Over (Spec (CommRingCat.of ℂ))))).apply_symm_apply (L.e_Y n₀ u)))
  have hfib_unif : New.IsFirstOrderConst (New.atGeneric m_x.uniformisation.expMap)
      (Ψ_g (m₀ i)) (Ψ_g (vm i)) := by
    have h_toFam : (fun u ↦ (L.e_Y n₀ u).left) = fun u ↦ New.atGeneric m_x.uniformisation.expMap u ≫ x₀.toFamily.left :=
      funext fun u ↦ by
        rw [New.atGeneric_eq, hm_x_exp]
        exact ((congrArg CommaMorphism.left (New.IsGroupBaseChange.pointEquiv_apply _ _)).symm.trans
          (congrArg CommaMorphism.left ((x₀.isGroupBaseChange.pointEquiv (T := 𝟙_ (Over (Spec (CommRingCat.of ℂ))))).apply_symm_apply (L.e_Y n₀ u)))).symm
    obtain ⟨τ, hτ⟩ := (m_x.uniformisation.immersive (Ψ_g (m₀ i))).1.exists_isJet (M := ℂ) (.applyₗ (Ψ_g (vm i)))
    have hfst : τ ≫ x₀.toFamily.left = New.specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫
        New.atGeneric m_x.uniformisation.expMap (Ψ_g (m₀ i)) ≫ x₀.toFamily.left := by
      have h1 := hτ.comp_hom x₀.toFamily.left
      rw [← h_toFam] at h1
      exact (h1.unique hfib_const).trans
        (congrArg (New.specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ ·) (congrFun h_toFam (Ψ_g (m₀ i))))
    have hsnd : τ ≫ x₀.groupScheme.hom = New.specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫
        New.atGeneric m_x.uniformisation.expMap (Ψ_g (m₀ i)) ≫ x₀.groupScheme.hom := by
      have hw : ∀ u, New.atGeneric m_x.uniformisation.expMap u ≫ x₀.groupScheme.hom = 𝟙 _ :=
        fun u ↦ (m_x.uniformisation.expMap u).w
      rw [hw (Ψ_g (m₀ i))]; exact hτ.comp_base_eq (s := x₀.groupScheme.hom) hw
    have hτ_eq : τ = New.specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫
        New.atGeneric m_x.uniformisation.expMap (Ψ_g (m₀ i)) :=
      x₀.isGroupBaseChange.isPullback.hom_ext hfst hsnd
    rwa [hτ_eq] at hτ
  exact Ψ_g.injective (((m_x.uniformisation.immersive (Ψ_g (m₀ i))).2 _ hfib_unif).trans (map_zero Ψ_g).symm)

/-- Holomorphy (`hΨ_hol`) of `(z, m) ↦ (C.point ⟨z, g, m⟩).left` on any `CarayolSimilGraphClosure`. -/
theorem carayolSimilGraphClosure_holomorphicAt (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom) (ν : ℕ)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    {J : Type} [Finite J] {γ : J → carayolSimilAdelic D d}
    (C : CarayolSimilGraphClosure (L.datumPt hR_alg ν) γ)
    (g : carayolSimilAdelic D d) (z₀ : UpperHalfPlane) (m₀ : Fin ν → carayolTangentSpace F) :
    New.HolomorphicAt (fun p : ℂ × (Fin ν → carayolTangentSpace F) ↦
      if hw : 0 < p.1.im then (C.point ⟨⟨p.1, hw⟩, g, p.2⟩).left
      else (C.point ⟨z₀, g, p.2⟩).left) ((z₀ : ℂ), m₀) := by
  have _ : IsProper (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom := (L.h_kugaSato ν).2.1
  have _ : IsProper C.scheme.hom := (carayolReducedClosure_isProper_and_projective C).1
  let _ : Fintype J := Fintype.ofFinite J
  refine New.HasGermAt.of_jointly_mono (b := (New.specOver 𝓡 ℂ).hom) C.proj (fun h ↦ C.hom_ext h)
    (fun j ↦ ?_) fun p ↦ ?_
  · have hcomp : (fun p : ℂ × (Fin ν → carayolTangentSpace F) ↦
        (if hw : 0 < p.1.im then (C.point ⟨⟨p.1, hw⟩, g, p.2⟩).left else (C.point ⟨z₀, g, p.2⟩).left) ≫
          (C.proj j).left) =
        fun p ↦ if hw : 0 < p.1.im then (L.datumPt hR_alg ν ⟨⟨p.1, hw⟩, g * γ j, p.2⟩).left
          else (L.datumPt hR_alg ν ⟨z₀, g * γ j, p.2⟩).left := funext fun p ↦ by
      by_cases hw : 0 < p.1.im
      · rw [dite_eq_left_of_eq_true (eq_true hw), dite_eq_left_of_eq_true (eq_true hw)]
        exact congrArg CommaMorphism.left (C.point_comp_proj ⟨⟨p.1, hw⟩, g, p.2⟩ j)
      · rw [dite_eq_right_of_eq_false (eq_false hw), dite_eq_right_of_eq_false (eq_false hw)]
        exact congrArg CommaMorphism.left (C.point_comp_proj ⟨z₀, g, p.2⟩ j)
    rw [hcomp]
    exact carayolLevelCover_datumPt_holomorphicAt L hR_alg ν (g * γ j) z₀ m₀
  · by_cases hw : 0 < p.1.im
    · rw [dite_eq_left_of_eq_true (eq_true hw)]; exact (C.point _).w
    · rw [dite_eq_right_of_eq_false (eq_false hw)]; exact (C.point _).w

/-- Every `CarayolSimilGraphClosure` admits a **finite** dense family of complex points `C.point (pts s)`. -/
theorem carayolSimilGraphClosure_exists_finite_dense (hF2 : 2 ≤ Module.finrank ℚ F)
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom) (ν : ℕ)
    [New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (hK_open : IsOpen (𝒦 : Set (carayolSimilAdelic D d)))
    {J : Type} [Finite J] {γ : J → carayolSimilAdelic D d}
    (C : CarayolSimilGraphClosure (L.datumPt hR_alg ν) γ) :
    ∃ (ι : Type) (_ : Finite ι) (pts : ι → CarayolSimilModuliPoint F D d ν),
      New.IsDenseFamily (fun i : ι ↦ (C.point (pts i)).left) := by
  have _ : IsProper (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom := (L.h_kugaSato ν).2.1
  have _ : IsProper C.scheme.hom := (carayolReducedClosure_isProper_and_projective C).1
  have _ : Countable 𝓡 := Subtype.countable
  have _ : IsNoetherianRing 𝓡 := (carayolLevelLocRing_properties hw_lev).1
  have _ : IsLocallyNoetherian C.scheme.left := LocallyOfFiniteType.isLocallyNoetherian C.scheme.hom
  let conj (h : carayolSimilAdelic D d) : carayolSimilAdelic D d →* carayolSimilAdelic D d :=
    MulAut.conj h⁻¹
  have hconj_cont (h : carayolSimilAdelic D d) : Continuous (conj h) := by
    refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _
    · change Continuous (fun x : carayolSimilAdelic D d ↦ (h⁻¹ : carayolSimilAdelic D d).val.val * x.val.val * h.val.val)
      exact (carayolAdelicAlg_continuous_mul_right h.val.val).comp
        ((carayolAdelicAlg_continuous_mul_left (h⁻¹ : carayolSimilAdelic D d).val.val).comp
          ((Units.continuous_iff.mp continuous_subtypeVal).1))
    · have hinv_val : (fun x : carayolSimilAdelic D d ↦ ((conj h x).val⁻¹ : (carayolAdelicAlg D (cmCompositum F d))ˣ).val) =
          fun x ↦ (h⁻¹ : carayolSimilAdelic D d).val.val * (x.val⁻¹ : (carayolAdelicAlg D (cmCompositum F d))ˣ).val * h.val.val :=
        funext fun x ↦ carayolAdelicAlg_ext fun w ↦ by
          change carayolEvalAtE D _ w ((h⁻¹ * x * h)⁻¹ : carayolSimilAdelic D d).val.val = _
          rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, RingHom.map_mul, mul_assoc]
      change Continuous (fun x : carayolSimilAdelic D d ↦ ((conj h x).val⁻¹ : (carayolAdelicAlg D (cmCompositum F d))ˣ).val)
      rw [hinv_val]
      exact (carayolAdelicAlg_continuous_mul_right h.val.val).comp
        ((carayolAdelicAlg_continuous_mul_left (h⁻¹ : carayolSimilAdelic D d).val.val).comp
          ((Units.continuous_iff.mp continuous_subtypeVal).2))
  let K' : Subgroup (carayolSimilAdelic D d) := ⨅ j : J, (𝒦).comap (conj (γ j))
  have hK'_open : IsOpen (K' : Set (carayolSimilAdelic D d)) := by
    have hset : (K' : Set (carayolSimilAdelic D d)) = ⋂ j : J, (conj (γ j)) ⁻¹' (𝒦 : Set _) := by
      ext x; simp [K']
    rw [hset]
    exact isOpen_iInter_of_finite fun j ↦ hK_open.preimage (hconj_cont (γ j))
  obtain ⟨S, hS⟩ := finite_doubleCoset_carayolSimil hF2 hindef 𝒪 d hK'_open
  let U : Set (ℂ × (Fin ν → carayolTangentSpace F)) := {p | 0 < p.1.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)
  have hU_conn : _root_.IsConnected U := by
    have hprod : U = {z : ℂ | 0 < z.im} ×ˢ (Set.univ : Set (Fin ν → carayolTangentSpace F)) := by
      ext p; simp [U]
    rw [hprod]
    have hconv : Convex ℝ {z : ℂ | 0 < z.im} := by
      intro x hx y hy a b ha hb hab
      change 0 < (a • x + b • y).im
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp at hab; subst hab; simpa using hy
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb (le_of_lt hy))
    exact (hconv.isConnected ⟨Complex.I, by simp⟩).prod isConnected_univ
  let z_ref : UpperHalfPlane := ⟨Complex.I, by simp⟩
  have hgen (g : carayolSimilAdelic D d) :
      ∃ p ∈ U, ∀ q ∈ U,
        (if hw : 0 < p.1.im then (C.point ⟨⟨p.1, hw⟩, g, p.2⟩).left else (C.point ⟨z_ref, g, p.2⟩).left)
          (IsLocalRing.closedPoint ℂ) ⤳
        (if hw : 0 < q.1.im then (C.point ⟨⟨q.1, hw⟩, g, q.2⟩).left else (C.point ⟨z_ref, g, q.2⟩).left)
          (IsLocalRing.closedPoint ℂ) := by
    refine New.Variety.exists_generic_member C.scheme.hom hU_open hU_conn fun p hp ↦ ?_
    have h1 := carayolSimilGraphClosure_holomorphicAt L hR_alg ν C g ⟨p.1, hp⟩ p.2
    have h_im : ∀ᶠ q : ℂ × (Fin ν → carayolTangentSpace F) in nhds p, 0 < q.1.im :=
      hU_open.mem_nhds hp
    exact carayol_holomorphicAt_congr h1 (h_im.mono fun q hq ↦ by
      dsimp only; rw [dite_eq_left_of_eq_true (eq_true hq), dite_eq_left_of_eq_true (eq_true hq)])
  choose p_g hp_g hspec_g using hgen
  let pts : S → CarayolSimilModuliPoint F D d ν :=
    fun g ↦ ⟨⟨(p_g g.1).1, hp_g g.1⟩, g.1, (p_g g.1).2⟩
  refine ⟨S, inferInstance, pts, C.isSeparatingFamily.2.of_specializes fun a ↦ ?_⟩
  obtain ⟨γ_u, hγ_u, s₀, hs₀, k, hk, hg_eq⟩ := hS a.g
  let γ_pos : carayolSimilRatPos D d := ⟨γ_u, hγ_u⟩
  let z' : UpperHalfPlane := carayolSimilActUHP τ₀ hindef.1 γ_pos⁻¹ a.z
  let m' : Fin ν → carayolTangentSpace F := fun i ↦ carayolCanonRightMul hindef hindef.1 d γ_pos⁻¹ a.z (a.marked i)
  have hC_eq : C.point ⟨z', s₀, m'⟩ = C.point a := C.hom_ext fun j ↦ by
    rw [C.point_comp_proj, C.point_comp_proj, L.datumPt_eq_iff hR_alg]
    have hkj : (γ j)⁻¹ * k * γ j ∈ 𝒦 := (Subgroup.mem_iInf.mp hk) j
    refine ⟨γ_pos, ⟨(γ j)⁻¹ * k * γ j, hkj⟩, ?_, ?_, fun i ↦ ?_⟩
    · dsimp only [CarayolSimilModuliPoint.act, z']; rw [← carayolSimilActUHP_mul, mul_inv_cancel, carayolSimilActUHP_one]
    · change carayolSimilDiagEmb γ_pos * (s₀ * γ j) * ((γ j)⁻¹ * k * γ j) = a.g * γ j
      rw [hg_eq]; change _ = (carayolSimilDiagEmb γ_pos * s₀ * k) * γ j; group
    · have hm : carayolCanonRightMul hindef hindef.1 d γ_pos z' (m' i) = a.marked i := by
        dsimp only [z', m']
        let e₀ := Classical.choice hindef.1
        have htz₁ := carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) a.z
        have htz₂ := carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z'
        have hz_eq : carayolSimilActUHP τ₀ hindef.1 γ_pos z' = a.z := by
          dsimp only [z']; rw [← carayolSimilActUHP_mul, mul_inv_cancel, carayolSimilActUHP_one]
        have hinv : carayolTangentInvMap τ₀ (fun _ ↦ -1) z'
            (fun τ'' ↦ Matrix.of (carayolCanonRightMul hindef hindef.1 d γ_pos⁻¹ a.z (a.marked i) τ'')) =
            fun τ' ↦ carayolTangentInvMap τ₀ (fun _ ↦ -1) a.z (fun τ'' ↦ Matrix.of (a.marked i τ'')) τ' *
              carayolRealEmb F d e₀ ((γ_pos⁻¹ : carayolSimilRatPos D d).1⁻¹ : _).val τ' := htz₂.1 _
        ext τ a₁ b₁
        change carayolTangentMap τ₀ (fun _ ↦ -1) (carayolSimilActUHP τ₀ hindef.1 γ_pos z')
          (fun τ' ↦ carayolTangentInvMap τ₀ (fun _ ↦ -1) z'
            (fun τ'' ↦ Matrix.of (carayolCanonRightMul hindef hindef.1 d γ_pos⁻¹ a.z (a.marked i) τ'')) τ' *
            carayolRealEmb F d e₀ (γ_pos.1⁻¹ : _).val τ') τ a₁ b₁ = a.marked i τ a₁ b₁
        rw [hz_eq, hinv]
        have hmul (τ' : InfinitePlace F) :
            carayolRealEmb F d e₀ ((γ_pos⁻¹ : carayolSimilRatPos D d).1⁻¹ : _).val τ' *
              carayolRealEmb F d e₀ (γ_pos.1⁻¹ : _).val τ' = 1 := by
          rw [← carayolRealEmb_mul hindef d, ← Units.val_mul]
          have h1 : ((γ_pos⁻¹ : carayolSimilRatPos D d).1⁻¹ : _) * γ_pos.1⁻¹ = 1 := by
            change (γ_pos.1⁻¹)⁻¹ * γ_pos.1⁻¹ = 1; exact inv_mul_cancel _
          rw [h1, Units.val_one, carayolRealEmb_one hindef d]
        simp only [mul_assoc, hmul, mul_one]
        exact congrFun (congrFun (congrFun (htz₁.2.1 _) τ) a₁) b₁
      dsimp only [CarayolSimilModuliPoint.act]
      rw [hm, sub_self]; exact Submodule.zero_mem _
  refine ⟨⟨s₀, hs₀⟩, ?_⟩
  rw [← hC_eq]
  have hsp := hspec_g s₀ ((z' : ℂ), m') z'.im_pos
  have hsp1 : (if hw : 0 < (p_g s₀).1.im then (C.point ⟨⟨(p_g s₀).1, hw⟩, s₀, (p_g s₀).2⟩).left
      else (C.point ⟨z_ref, s₀, (p_g s₀).2⟩).left) = (C.point (pts ⟨s₀, hs₀⟩)).left :=
    dite_eq_left_of_eq_true (eq_true (hp_g s₀))
  have hsp2 : (if hw : 0 < ((z' : ℂ), m').1.im then (C.point ⟨⟨((z' : ℂ), m').1, hw⟩, s₀, ((z' : ℂ), m').2⟩).left
      else (C.point ⟨z_ref, s₀, ((z' : ℂ), m').2⟩).left) = (C.point ⟨z', s₀, m'⟩).left :=
    dite_eq_left_of_eq_true (eq_true z'.im_pos)
  rw [hsp1, hsp2] at hsp; exact hsp


end ImmersionAndDense

end Lib.HilbertGalois.Carayol
