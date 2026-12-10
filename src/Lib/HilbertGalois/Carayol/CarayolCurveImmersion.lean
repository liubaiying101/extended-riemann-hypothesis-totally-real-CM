module

public import Lib.HilbertGalois.Carayol.CarayolBetaPeriodMap
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.HilbertGalois.Carayol.CarayolHolomorphicImmersion
import Lib.Shimura.IntegralModel.BallImmersion
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma

/-! # Holomorphic uniformization and `d = 1` holomorphic immersion along `ℍ` -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex UpperHalfPlane
open scoped NumberField

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Joint holomorphy on `ℍ × carayolTangentSpace F` of the complex fibre uniformization
`(z, u) ↦ (e (g, z) u).left` into `A.left` (Carayol analogue of
`UniversalFamily.holomorphicAt_uniformisation`). -/
theorem holomorphicAt_carayol_uniformisation {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    {M : Over (Spec (CommRingCat.of R))} {H I_M : Type} [Fintype H] [Fintype I_M]
    {A : Over M.left} {N : New.LineBundle A.left H} (hN : N.IsProjEmbedding A.hom)
    {P_M : New.LineBundle M.left I_M} (hPM : P_M.IsProjEmbedding M.hom)
    {emb : CommRingCat.of R ⟶ CommRingCat.of ℂ}
    {η : UpperHalfPlane → (Spec (CommRingCat.of ℂ) ⟶ M.left)}
    (hη_over : ∀ z, η z ≫ M.hom = Spec.map emb)
    (e : ∀ z : UpperHalfPlane, carayolTangentSpace F → (Over.mk (η z) ⟶ A))
    (θ : UpperHalfPlane → carayolTangentSpace F → H → ℂ)
    (he_coords : ∀ z u, N.IsHomogeneousCoords (e z u).left (θ z u))
    (z₀ : UpperHalfPlane)
    (hη_hol : New.HolomorphicAt (fun w : ℂ ↦ if hw : 0 < w.im then η ⟨w, hw⟩ else η z₀) (z₀ : ℂ))
    (hθ_an : ∃ c : ℂ × carayolTangentSpace F → ℂ,
      (∀ᶠ w : ℂ in nhds (z₀ : ℂ), ∀ u : carayolTangentSpace F, IsUnit (c (w, u))) ∧
      ∀ (u₀ : carayolTangentSpace F) (t : H), AnalyticAt ℂ (fun p : ℂ × carayolTangentSpace F ↦
        if hw : 0 < p.1.im then c p * θ ⟨p.1, hw⟩ p.2 t else 0) ((z₀ : ℂ), u₀))
    (u₀ : carayolTangentSpace F) :
    New.HolomorphicAt (fun p : ℂ × carayolTangentSpace F ↦
      if hw : 0 < p.1.im then (e ⟨p.1, hw⟩ p.2).left else (e z₀ p.2).left) ((z₀ : ℂ), u₀) := by
  let _ := ‹NumberField.IsTotallyReal F›; obtain ⟨c, hc_unit, hc_an⟩ := hθ_an
  obtain ⟨q, hq_an, hq_coords⟩ := hη_hol.exists_isHomogeneousCoords hPM.isLinearSystem
  refine New.HasGermAt.of_isHomogeneousCoords (b := Spec.map emb) (hN.mul hPM)
    (p := fun p k ↦ (if hw : 0 < p.1.im then c p * θ ⟨p.1, hw⟩ p.2 k.1 else 0) * q p.1 k.2)
    (fun k ↦ (hc_an u₀ k.1).mul ((hq_an k.2).comp (f := fun p : ℂ × carayolTangentSpace F ↦ p.1) analyticAt_fst)) ?_ fun p ↦ ?_
  · have h_im : ∀ᶠ w : ℂ in nhds (z₀ : ℂ), 0 < w.im := Complex.continuous_im.continuousAt (Ioi_mem_nhds z₀.im_pos)
    refine (continuousAt_fst.eventually (h_im.and (hc_unit.and hq_coords))).mono fun p ⟨hw, h_unit, h_base⟩ ↦ ?_
    have he_scaled : N.IsHomogeneousCoords (if hw' : 0 < p.1.im then (e ⟨p.1, hw'⟩ p.2).left else (e z₀ p.2).left)
        (fun t ↦ if hw' : 0 < p.1.im then c p * θ ⟨p.1, hw'⟩ p.2 t else 0) := by
      have hs := (he_coords ⟨p.1, hw⟩ p.2).smul (h_unit p.2)
      have h1 : (if hw' : 0 < p.1.im then (e ⟨p.1, hw'⟩ p.2).left else (e z₀ p.2).left) = (e ⟨p.1, hw⟩ p.2).left := dite_eq_left_of_eq_true (eq_true hw)
      have h2 : (fun t ↦ if hw' : 0 < p.1.im then c p * θ ⟨p.1, hw'⟩ p.2 t else 0) = c p • θ ⟨p.1, hw⟩ p.2 := funext fun t ↦ by rw [dite_eq_left_of_eq_true (eq_true hw)]; rfl
      rwa [h1, h2]
    have hP_pull : (P_M.pull A.hom).IsHomogeneousCoords (if hw' : 0 < p.1.im then (e ⟨p.1, hw'⟩ p.2).left else (e z₀ p.2).left) (q p.1) := by
      rw [New.LineBundle.IsHomogeneousCoords.pull_iff, dite_eq_left_of_eq_true (eq_true hw), Over.w]; rwa [dite_eq_left_of_eq_true (eq_true hw)] at h_base
    exact he_scaled.mul hP_pull
  · by_cases hw : 0 < p.1.im <;> simp [hw, hη_over]

section ImmersionHelpers
open Filter Topology
open scoped CategoryTheory.MonoidalCategory TensorProduct

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma smoothOfRelativeDimension_fiber {M : Scheme} (A : Over M) [New.IsAbelianScheme A]
    (η₀ : Spec (CommRingCat.of ℂ) ⟶ M) : ∃ d_A : ℕ, SmoothOfRelativeDimension d_A ((Over.pullback η₀).obj A).hom := by
  let A₀ := (Over.pullback η₀).obj A; let x₀ : A₀.left := (0 : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ A₀).left (IsLocalRing.closedPoint ℂ)
  obtain ⟨U, hU, V, hV, hxV, hVU, ⟨ι, σ, hσ, hι, ⟨P⟩⟩⟩ := AlgebraicGeometry.Smooth.exists_isStandardSmooth A₀.hom x₀
  let := (A₀.hom.appLE U V hVU).hom.toAlgebra
  exact ⟨P.dimension, New.AddObj.property_of_isOpenImmersion A₀.hom (inferInstance : New.AddObj A₀)
    hV.fromSpec ⟨hV.isoSpec.hom ⟨x₀, hxV⟩⟩ (New.smoothOfRelativeDimension_fromSpec_comp hU hV hVU ⟨ι, σ, hσ, hι, P, rfl⟩)⟩

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private noncomputable def fiberAddHom {M : Scheme} (A : Over M) [New.AddObj A] (η₀ : Spec (CommRingCat.of ℂ) ⟶ M)
    (e₀_A : carayolTangentSpace F →+ (Over.mk η₀ ⟶ A)) : carayolTangentSpace F →+ New.ComplexPoint ((Over.pullback η₀).obj A) :=
  (New.Variety.isGroupBaseChange_counit (O := ℤ) (A := A) η₀).pointEquiv.symm.toAddMonoidHom.comp
    (AddMonoidHom.mk' (fun u ↦ (Over.homMk (𝟙 _) (by simp) : (Over.map η₀).obj (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) ⟶ Over.mk η₀) ≫ e₀_A u)
      fun x y ↦ by rw [map_add, New.comp_add])

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma fiberAddHom_comp_fst {M : Scheme} (A : Over M) [New.AddObj A] (η₀ : Spec (CommRingCat.of ℂ) ⟶ M)
    (e₀_A : carayolTangentSpace F →+ (Over.mk η₀ ⟶ A)) (u : carayolTangentSpace F) :
    (fiberAddHom A η₀ e₀_A u).left ≫ Limits.pullback.fst A.hom η₀ = (e₀_A u).left := by
  let ι_η₀ : (Over.map η₀).obj (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) ⟶ Over.mk η₀ := Over.homMk (𝟙 _) (by simp)
  have h := congrArg CommaMorphism.left ((New.Variety.isGroupBaseChange_counit (O := ℤ) (A := A) η₀).pointEquiv.apply_symm_apply (ι_η₀ ≫ e₀_A u))
  change (fiberAddHom A η₀ e₀_A u).left ≫ Limits.pullback.fst A.hom η₀ = (ι_η₀ ≫ e₀_A u).left at h
  simpa only [Over.comp_left, ι_η₀, Over.homMk_left, Category.id_comp] using h

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma holomorphicAt_fiberAddHom {M : Scheme} (A : Over M) [New.AddObj A]
    (η₀ : Spec (CommRingCat.of ℂ) ⟶ M) (e₀_A : carayolTangentSpace F →+ (Over.mk η₀ ⟶ A))
    (he_hol : ∀ u₀, New.HolomorphicAt (fun u ↦ (e₀_A u).left) u₀) (u₀ : carayolTangentSpace F) :
    New.HolomorphicAt (fun u ↦ (fiberAddHom A η₀ e₀_A u).left) u₀ := by
  let A₀ := (Over.pullback η₀).obj A; obtain ⟨V, hV, hV_lands⟩ := New.exists_isAffineOpen_landsIn η₀
  have hx_pre : (e₀_A u₀).left (IsLocalRing.closedPoint ℂ) ∈ A.hom ⁻¹ᵁ V := by
    rw [Scheme.Hom.mem_preimage]; change ((e₀_A u₀).left ≫ A.hom) (IsLocalRing.closedPoint ℂ) ∈ V
    have hw : (e₀_A u₀).left ≫ A.hom = η₀ := (e₀_A u₀).w; rw [hw]; exact New.landsIn_iff_mem.mp hV_lands
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset hx_pre; let R := Γ(M, V); let S := Γ(A.left, U)
  algebraize [(A.hom.appLE V U hUV).hom, (New.PointFn.evalSection η₀ hV_lands).hom]
  have h_comm_S : hU.fromSpec ≫ A.hom = Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ hV.fromSpec := (hV.SpecMap_appLE_fromSpec A.hom hU hUV).symm
  have h_comm_C : Spec.map (CommRingCat.ofHom (algebraMap R ℂ)) ≫ hV.fromSpec = η₀ := New.PointFn.map_evalSection_fromSpec hV hV_lands
  let j_pb := Limits.pullback.map _ _ A.hom η₀ hU.fromSpec (𝟙 _) hV.fromSpec h_comm_S.symm (by rw [Category.id_comp, h_comm_C])
  let j : Spec (CommRingCat.of (S ⊗[R] ℂ)) ⟶ A₀.left := (pullbackSpecIso R S ℂ).inv ≫ j_pb
  let W₀ : A₀.left.Opens := j.opensRange; have hW₀ : IsAffineOpen W₀ := isAffineOpen_opensRange j
  have hu_near : ∀ᶠ u in nhds u₀, New.LandsIn (e₀_A u).left U := (he_hol u₀ (New.PointFn.isRegularOn_ofSection (0 : Γ(A.left, U))) (New.landsIn_iff_mem.mpr hxU)).left
  have h_alg_compat (u : carayolTangentSpace F) (hu : New.LandsIn (e₀_A u).left U) : (New.PointFn.evalSection (e₀_A u).left hu).hom.comp (algebraMap R S) = algebraMap R ℂ := by
    have hw : (e₀_A u).left ≫ A.hom = η₀ := (e₀_A u).w
    have h_spec : Spec.map (CommRingCat.ofHom (algebraMap R S) ≫ New.PointFn.evalSection (e₀_A u).left hu) ≫ hV.fromSpec = Spec.map (CommRingCat.ofHom (algebraMap R ℂ)) ≫ hV.fromSpec := by
      rw [Spec.map_comp, Category.assoc, ← h_comm_S, ← Category.assoc, New.PointFn.map_evalSection_fromSpec hU hu, hw, h_comm_C]
    exact congrArg CommRingCat.Hom.hom (Quiver.Hom.op_inj (Scheme.Spec.map_injective ((cancel_mono hV.fromSpec).mp h_spec)))
  let h_alg_hom (u : carayolTangentSpace F) (hu : New.LandsIn (e₀_A u).left U) : S ⊗[R] ℂ →ₐ[R] ℂ :=
    Algebra.TensorProduct.lift ⟨(New.PointFn.evalSection (e₀_A u).left hu).hom, fun r ↦ congrArg (· r) (h_alg_compat u hu)⟩ (AlgHom.id R ℂ) fun _ _ ↦ Commute.all _ _
  have h_factor (u : carayolTangentSpace F) (hu : New.LandsIn (e₀_A u).left U) : Spec.map (CommRingCat.ofHom (h_alg_hom u hu).toRingHom) ≫ j = (fiberAddHom A η₀ e₀_A u).left := by
    refine Limits.pullback.hom_ext ?_ ?_
    · have h_fst : j ≫ Limits.pullback.fst A.hom η₀ = Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ hU.fromSpec := by simp [j, j_pb, Category.assoc]
      have h_eq : CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫ CommRingCat.ofHom (h_alg_hom u hu).toRingHom = New.PointFn.evalSection (e₀_A u).left hu :=
        CommRingCat.hom_ext (RingHom.ext fun s ↦ by change h_alg_hom u hu (s ⊗ₜ[R] 1) = _; dsimp only [h_alg_hom]; rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl)
      rw [Category.assoc, h_fst, ← Category.assoc, ← Spec.map_comp, h_eq, New.PointFn.map_evalSection_fromSpec hU hu, fiberAddHom_comp_fst]
    · have h_snd : j ≫ Limits.pullback.snd A.hom η₀ = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := ℂ)).toRingHom) := by simp [j, j_pb]
      have h_id : CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := ℂ)).toRingHom ≫ CommRingCat.ofHom (h_alg_hom u hu).toRingHom = 𝟙 (CommRingCat.of ℂ) :=
        CommRingCat.hom_ext (RingHom.ext fun c ↦ by change h_alg_hom u hu (1 ⊗ₜ[R] c) = c; dsimp only [h_alg_hom]; rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl)
      rw [Category.assoc, h_snd, ← Spec.map_comp, h_id, Spec.map_id]; exact ((fiberAddHom A η₀ e₀_A u).w).symm
  refine New.HasGermAt.of_affine hW₀ (hu_near.mono fun u hu ↦ New.landsIn_opensRange.mpr ⟨CommRingCat.ofHom (h_alg_hom u hu).toRingHom, h_factor u hu⟩) fun r ↦ ?_
  have hj_lands : New.LandsIn j W₀ := New.landsIn_opensRange.mpr ⟨𝟙 _, by rw [Spec.map_id, Category.id_comp]⟩
  let ψ_j := New.PointFn.evalSection j hj_lands; open scoped Classical in
  let evalX (x : S ⊗[R] ℂ) (u : carayolTangentSpace F) : ℂ := if hu : New.LandsIn (e₀_A u).left U then h_alg_hom u hu x else 0
  have h_ev : ∀ᶠ u in nhds u₀, evalX (ψ_j r) u = New.PointFn.ofSection r (CommRingCat.of ℂ) (fiberAddHom A η₀ e₀_A u).left := hu_near.mono fun u hu ↦ by
    dsimp only [evalX]; rw [dite_eq_left_of_eq_true (eq_true hu), ← h_factor u hu, ← New.PointFn.map_evalSection_fromSpec hW₀ hj_lands,
      ← Category.assoc, ← Spec.map_comp, New.PointFn.ofSection_map_fromSpec hW₀ r (ψ_j ≫ CommRingCat.ofHom (h_alg_hom u hu).toRingHom)]; rfl
  have h_an_x : ∀ x : S ⊗[R] ℂ, AnalyticAt ℂ (evalX x) u₀ := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul s c =>
      refine ((he_hol u₀ (New.PointFn.isRegularOn_ofSection s) (New.landsIn_iff_mem.mpr hxU)).right.mul (analyticAt_const (v := c))).congr (hu_near.mono fun u hu ↦ ?_)
      dsimp only [evalX, h_alg_hom]; rw [dite_eq_left_of_eq_true (eq_true hu), Pi.mul_apply, New.PointFn.ofSection_eq hu, Algebra.TensorProduct.lift_tmul]; rfl
    | add x y hx hy =>
      refine (hx.add hy).congr (hu_near.mono fun u hu ↦ ?_)
      dsimp only [evalX, Pi.add_apply]; rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_left_of_eq_true (eq_true hu), dite_eq_left_of_eq_true (eq_true hu), map_add]
  exact (h_an_x (ψ_j r)).congr h_ev

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma isHolomorphicImmersionAt_fiber {M : Scheme} (A : Over M) [New.IsAbelianScheme A]
    (η₀ : Spec (CommRingCat.of ℂ) ⟶ M) (e₀_A : carayolTangentSpace F →+ (Over.mk η₀ ⟶ A))
    {L₀ : Submodule ℤ (carayolTangentSpace F)} [DiscreteTopology L₀]
    (he_ker : ∀ u, e₀_A u = 0 ↔ u ∈ L₀) (he_hol : ∀ u₀, New.HolomorphicAt (fun u ↦ (e₀_A u).left) u₀)
    (y : carayolTangentSpace F) (hy : New.IsFirstOrderConst (fun u ↦ (e₀_A u).left) 0 y) : y = 0 := by
  let A₀ := (Over.pullback η₀).obj A; let h_bc := New.Variety.isGroupBaseChange_counit (O := ℤ) (A := A) η₀; let e₀ := fiberAddHom A η₀ e₀_A
  have he₀_ker (u : carayolTangentSpace F) : e₀ u = 0 ↔ u ∈ L₀ := by
    let ι_η₀ : (Over.map η₀).obj (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) ≅ Over.mk η₀ := Over.isoMk (Iso.refl _) (by simp)
    have h_eq : h_bc.pointEquiv (e₀ u) = ι_η₀.hom ≫ e₀_A u := h_bc.pointEquiv.apply_symm_apply _
    rw [← he_ker u, ← h_bc.pointEquiv.map_eq_zero_iff, h_eq]
    exact ⟨fun h ↦ (cancel_epi ι_η₀.hom).mp (h.trans (New.comp_zero ι_η₀.hom).symm), fun h ↦ by rw [h, New.comp_zero]⟩
  have h_e₀_hol : ∀ u₀, New.HolomorphicAt (fun u ↦ (e₀ u).left) u₀ := holomorphicAt_fiberAddHom A η₀ e₀_A he_hol
  have hy₀ : New.IsFirstOrderConst (fun u ↦ (e₀ u).left) 0 y := by
    obtain ⟨τ, hτ⟩ := (h_e₀_hol 0).exists_isJet (M := ℂ) (.applyₗ y)
    have h_fst : τ ≫ Limits.pullback.fst A.hom η₀ = New.specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ (e₀ 0).left ≫ Limits.pullback.fst A.hom η₀ := by
      have h_jet := hτ.comp_hom (Limits.pullback.fst A.hom η₀)
      rw [show (fun x ↦ (e₀ x).left ≫ Limits.pullback.fst A.hom η₀) = (fun u ↦ (e₀_A u).left) from funext (fiberAddHom_comp_fst A η₀ e₀_A)] at h_jet
      rw [h_jet.unique hy, fiberAddHom_comp_fst]
    have h_snd : τ ≫ Limits.pullback.snd A.hom η₀ = New.specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ (e₀ 0).left ≫ Limits.pullback.snd A.hom η₀ := by
      have h_w : ∀ u, (e₀ u).left ≫ A₀.hom = 𝟙 (Spec (CommRingCat.of ℂ)) := fun u ↦ (e₀ u).w
      calc τ ≫ Limits.pullback.snd A.hom η₀ = τ ≫ A₀.hom := rfl
        _ = New.specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ ((e₀ 0).left ≫ A₀.hom) := by rw [h_w 0]; exact hτ.comp_base_eq (s := A₀.hom) h_w
        _ = _ := rfl
    rwa [show τ = New.specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ (e₀ 0).left from Limits.pullback.hom_ext h_fst h_snd] at hτ
  let γ : ℂ → New.ComplexPoint A₀ := fun t ↦ e₀ (t • y)
  have hγ_hol (t : ℂ) : New.HolomorphicAt (fun s ↦ (γ s).left) t := (h_e₀_hol (t • y)).comp (g := fun s : ℂ ↦ s • y) (((ContinuousLinearMap.id ℂ ℂ).smulRight y).analyticAt t)
  have hγ_0 : New.IsFirstOrderConst (fun s ↦ (γ s).left) 0 1 := by
    have h_hol_0 : New.HolomorphicAt (fun u ↦ (e₀ u).left) ((0 : ℂ) • y) := by rw [zero_smul]; exact h_e₀_hol 0
    have hy₀_smul : New.IsFirstOrderConst (fun u ↦ (e₀ u).left) ((0 : ℂ) • y) (((ContinuousLinearMap.id ℂ ℂ).smulRight y) 1) := by
      simpa only [zero_smul, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using hy₀
    exact (New.isJet_comp_iff (((ContinuousLinearMap.id ℂ ℂ).smulRight y).hasFDerivAt) h_hol_0).mpr hy₀_smul
  have hγ_const (t₀ : ℂ) : New.IsFirstOrderConst (fun t ↦ (γ t).left) t₀ 1 := by
    have h_eq : (fun t ↦ (γ t).left) = fun t ↦ (γ (t - t₀)).left ≫ (New.translation (γ t₀)).left := by
      funext t; rw [← Over.comp_left, New.comp_translation, Subsingleton.elim (SemiCartesianMonoidalCategory.toUnit _) (𝟙 _), Category.id_comp]
      congr 2; simp only [γ, ← map_add, ← add_smul, sub_add_cancel]
    rw [h_eq]
    have h_hol_sub : New.HolomorphicAt (fun s ↦ (γ s).left ≫ (New.translation (γ t₀)).left) (t₀ - t₀) := by rw [sub_self]; exact (hγ_hol 0).comp_hom (New.translation (γ t₀)).left
    have h_jet_sub : New.IsFirstOrderConst (fun s ↦ (γ s).left ≫ (New.translation (γ t₀)).left) (t₀ - t₀) 1 := by rw [sub_self]; exact hγ_0.comp_hom (New.translation (γ t₀)).left
    exact (New.isJet_comp_iff ((hasFDerivAt_id t₀).sub_const t₀) h_hol_sub).mpr h_jet_sub
  obtain ⟨W₀, hW₀, hW₀_0⟩ := New.exists_isAffineOpen_landsIn (γ 0).left
  have hW₀_near : ∀ᶠ t : ℂ in nhds 0, New.LandsIn (γ t).left W₀ := (hγ_hol 0 (New.PointFn.isRegularOn_ofSection (0 : Γ(A₀.left, W₀))) hW₀_0).left
  obtain ⟨r, hr_pos, hr_mem⟩ := Metric.eventually_nhds_iff.mp hW₀_near
  have hγ_ball : ∀ t ∈ Metric.ball (0 : ℂ) r, γ t = γ 0 := fun t ht ↦ Over.OverMorphism.ext <| by
    refine New.PointFn.point_eq_of_ofSection_eq hW₀ (hr_mem ht) (hr_mem (Metric.mem_ball_self hr_pos)) fun s ↦ ?_
    have h_diff : DifferentiableOn ℂ (fun z ↦ New.PointFn.ofSection s (CommRingCat.of ℂ) (γ z).left) (Metric.ball (0 : ℂ) r) :=
      fun z hz ↦ (hγ_hol z (New.PointFn.isRegularOn_ofSection s) (hr_mem hz)).right.differentiableAt.differentiableWithinAt
    exact (convex_ball (0 : ℂ) r).is_const_of_fderivWithin_eq_zero h_diff (fun z hz ↦ by
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]; exact ContinuousLinearMap.ext_ring (New.isFirstOrderConst_iff.mp (hγ_const z) W₀ s (hr_mem hz))) ht (Metric.mem_ball_self hr_pos)
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (discreteTopology_iff_isOpen_singleton.mp inferInstance (0 : L₀))
  have ht_U : ∀ᶠ t : ℂ in nhds 0, t • y ∈ U := (Continuous.smul continuous_id continuous_const).continuousAt (x := (0 : ℂ)) (hU_open.mem_nhds (by simpa using (Set.ext_iff.mp hU_eq 0).mpr rfl))
  obtain ⟨r', hr'_pos, hr'_mem⟩ := Metric.eventually_nhds_iff.mp (ht_U.and hW₀_near)
  let t : ℂ := ((min r r') / 2 : ℝ)
  have ht_norm : dist t 0 = min r r' / 2 := by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos (lt_min hr_pos hr'_pos))]
  have ht_mem : t • y ∈ L₀ := by rw [← he₀_ker]; have := hγ_ball t (Metric.mem_ball.mpr (by rw [ht_norm]; linarith [min_le_left r r'])); simpa [γ] using this
  have hty_zero : t • y = 0 := congrArg Subtype.val ((Set.ext_iff.mp hU_eq ⟨t • y, ht_mem⟩).mp (hr'_mem (by rw [ht_norm]; linarith [min_le_right r r'])).1)
  exact (smul_eq_zero.mp hty_zero).resolve_left (by simp [t, (lt_min hr_pos hr'_pos).ne'])

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma isFirstOrderConst_of_nsmul_fiber {M : Scheme} (A : Over M) [New.IsAbelianScheme A]
    (η₀ : Spec (CommRingCat.of ℂ) ⟶ M) {ψ : ℂ × carayolTangentSpace F → (Spec (CommRingCat.of ℂ) ⟶ A.left)}
    {γ : ℂ → ℂ × carayolTangentSpace F} {z₀ v₀ : ℂ} {k : ℕ}
    (h_at : ψ (γ z₀) ≫ A.hom = η₀) (h_hol : New.HolomorphicAt (fun w ↦ ψ (γ w)) z₀)
    (hv₀ : New.IsFirstOrderConst (fun w ↦ ψ (γ w) ≫ A.hom) z₀ v₀) (hk : k ≠ 0)
    (h_still : New.IsFirstOrderConst (fun w ↦ ψ (γ w) ≫ (k • 𝟙 A).left) z₀ v₀) : New.IsFirstOrderConst (fun w ↦ ψ (γ w)) z₀ v₀ := by
  obtain ⟨d_A, hd_A⟩ := smoothOfRelativeDimension_fiber A η₀; obtain ⟨τ, hτ⟩ := h_hol.exists_isJet (M := ℂ) (.applyₗ v₀)
  let s_base := New.specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)); let τ₀ : Spec (CommRingCat.of (TrivSqZeroExt ℂ ℂ)) ⟶ A.left := s_base ≫ ψ (γ z₀)
  have hτ_hom : τ ≫ A.hom = τ₀ ≫ A.hom := (hτ.comp_hom A.hom).unique (by simpa only [τ₀, s_base, Category.assoc] using hv₀)
  have hτ₀_hom : τ₀ ≫ A.hom = s_base ≫ η₀ := by simp [τ₀, Category.assoc, h_at]
  let h_bc := New.Variety.isGroupBaseChange_counit (O := ℤ) (A := A) η₀; let T : Over (Spec (CommRingCat.of ℂ)) := Over.mk s_base
  let y_A : (Over.map η₀).obj T ⟶ A := Over.homMk τ (hτ_hom.trans hτ₀_hom); let y₀_A : (Over.map η₀).obj T ⟶ A := Over.homMk τ₀ hτ₀_hom
  let y := h_bc.pointEquiv.symm y_A; let y₀ := h_bc.pointEquiv.symm y₀_A
  let fst_m : CommRingCat.of (TrivSqZeroExt ℂ ℂ) ⟶ CommRingCat.of ℂ := CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom
  have tiny : New.IsInfinitesimal fst_m (y - y₀) := by
    rw [New.IsInfinitesimal]; let r_m : Over.mk (Spec.map fst_m ≫ T.hom) ⟶ T := Over.homMk (Spec.map fst_m)
    have h_eq : r_m ≫ y = r_m ≫ y₀ := by
      apply h_bc.pointEquiv.injective
      rw [New.IsGroupBaseChange.pointEquiv_apply, Functor.map_comp, Category.assoc, ← New.IsGroupBaseChange.pointEquiv_apply (h := h_bc), h_bc.pointEquiv.apply_symm_apply,
        New.IsGroupBaseChange.pointEquiv_apply, Functor.map_comp, Category.assoc, ← New.IsGroupBaseChange.pointEquiv_apply (h := h_bc), h_bc.pointEquiv.apply_symm_apply]
      refine Over.OverMorphism.ext ?_; change Spec.map fst_m ≫ τ = Spec.map fst_m ≫ s_base ≫ ψ (γ z₀)
      have h_ret : Spec.map fst_m ≫ s_base = 𝟙 (Spec (CommRingCat.of ℂ)) := by
        dsimp only [s_base, New.specMap, fst_m]; rw [← Spec.map_comp, show CommRingCat.ofHom (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ fst_m = 𝟙 (CommRingCat.of ℂ) from CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl), Spec.map_id]
      rw [← Category.assoc, h_ret, Category.id_comp]; exact hτ.fst_comp
    exact add_right_cancel (by rw [← New.comp_add, sub_add_cancel, zero_add, h_eq])
  have h_nsmul : k • (y - y₀) = 0 := by
    apply h_bc.pointEquiv.injective
    have h_comp : y_A ≫ (k • 𝟙 A) = y₀_A ≫ (k • 𝟙 A) := Over.OverMorphism.ext (((hτ.comp_hom _).unique h_still).trans (Category.assoc _ _ _).symm)
    rw [map_nsmul, map_sub, h_bc.pointEquiv.apply_symm_apply, h_bc.pointEquiv.apply_symm_apply, map_zero, smul_sub, sub_eq_zero]
    simpa only [New.comp_nsmul, Category.comp_id] using h_comp
  have h_unit : IsUnit (k : TrivSqZeroExt ℂ ℂ) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (by rw [TrivSqZeroExt.fst_natCast]; exact (Nat.cast_ne_zero.mpr hk).isUnit)
  have h_y_eq : y = y₀ := sub_eq_zero.mp ((tiny.eq_zero_of_isUnit_and_nsmul_eq_zero_of_cast_eq_zero (B := CommRingCat.of ℂ) (s := 𝟙 (Spec (CommRingCat.of ℂ))) hd_A
    (Over.homMk s_base (Category.comp_id _)) k).1 h_unit h_nsmul)
  rwa [show τ = τ₀ from congrArg CommaMorphism.left (h_bc.pointEquiv.symm.injective h_y_eq)] at hτ

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private noncomputable def carayolColVec (τ₀ : InfinitePlace F) (z₀ : UpperHalfPlane) (col : Fin 2) (y : carayolTangentSpace F) :
    carayolTangentSpace F := fun τ i j ↦ open scoped Classical in
  if τ = τ₀ then let X := splitTangentInv (-1) z₀ (Matrix.of (y τ₀)); if j = 0 then X i col else star (X i col) else if col = 1 then y τ i j else 0

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma carayolColVec_add (τ₀ : InfinitePlace F) (z₀ : UpperHalfPlane) (col : Fin 2) (y₁ y₂ : carayolTangentSpace F) :
    carayolColVec τ₀ z₀ col (y₁ + y₂) = carayolColVec τ₀ z₀ col y₁ + carayolColVec τ₀ z₀ col y₂ := by
  have h_add (A B : Matrix (Fin 2) (Fin 2) ℂ) : splitTangentInv (-1) z₀ (A + B) = splitTangentInv (-1) z₀ A + splitTangentInv (-1) z₀ B := by
    ext i j; simp [splitTangentInv, Matrix.mul_apply, Fin.sum_univ_two]; split_ifs <;> ring
  ext τ i j; open scoped Classical in by_cases hτ : τ = τ₀
  · simp only [carayolColVec, hτ, ↓reduceIte, Pi.add_apply]; rw [show Matrix.of (y₁ τ₀ + y₂ τ₀) = Matrix.of (y₁ τ₀) + Matrix.of (y₂ τ₀) from rfl, h_add]; fin_cases j <;> simp
  · fin_cases col <;> simp [carayolColVec, hτ]

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma carayolColVec_smul0 (τ₀ : InfinitePlace F) (z₀ : UpperHalfPlane) (a : ℝ) (y : carayolTangentSpace F) :
    carayolColVec τ₀ z₀ 0 (a • y) = a • carayolColVec τ₀ z₀ 0 y := by
  have h_smul : splitTangentInv (-1) z₀ (a • Matrix.of (y τ₀)) = a • splitTangentInv (-1) z₀ (Matrix.of (y τ₀)) := by
    ext i j; simp [splitTangentInv, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]; split_ifs <;> ring
  ext τ i j; open scoped Classical in by_cases hτ : τ = τ₀
  · simp only [carayolColVec, hτ, ↓reduceIte, Pi.smul_apply]; rw [show Matrix.of (a • y τ₀) = a • Matrix.of (y τ₀) from rfl, h_smul]; fin_cases j <;> simp [Complex.real_smul]
  · simp [carayolColVec, hτ]

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma carayolT_z (τ₀ : InfinitePlace F) (z₀ z : UpperHalfPlane) (y : carayolTangentSpace F) :
    (z : ℂ) • carayolColVec τ₀ z₀ 0 y + carayolColVec τ₀ z₀ 1 y = fun τ i j ↦ open scoped Classical in
      if τ = τ₀ then splitTangentFun (-1) z (splitTangentInv (-1) z₀ (Matrix.of (y τ₀))) i j else y τ i j := by
  ext τ i j; open scoped Classical in by_cases hτ : τ = τ₀
  · have h_aff := (splitTangentFun_neg_one_affine_and_analytic (splitTangentInv (-1) z₀ (Matrix.of (y τ₀)))).1 z i
    fin_cases j <;> simp [carayolColVec, hτ, mul_comm, h_aff]
  · simp [carayolColVec, hτ]

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma carayolT_z₀ (τ₀ : InfinitePlace F) (z₀ : UpperHalfPlane) (y : carayolTangentSpace F) :
    (z₀ : ℂ) • carayolColVec τ₀ z₀ 0 y + carayolColVec τ₀ z₀ 1 y = y := by
  rw [carayolT_z]; ext τ i j; open scoped Classical in by_cases hτ : τ = τ₀
  · have htw := (carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z₀).2.1 (fun τ' ↦ Matrix.of (y τ'))
    have h_eq : splitTangentFun (-1) z₀ (splitTangentInv (-1) z₀ (Matrix.of (y τ₀))) = Matrix.of (y τ₀) := by
      simpa [carayolTangentMap, carayolTangentInvMap] using congrFun htw τ₀
    simp [hτ, h_eq]
  · simp [hτ]

private lemma carayolT_lattice {D : QuatAlg F} {τ₀ : InfinitePlace F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ) (f : CarayolSignedFrame d e₀)
    (z₀ z : UpperHalfPlane) (l : carayolTangentSpace F) (hl : l ∈ carayolBetaPeriodLattice 𝒪 d α Q b f z₀) :
    (z : ℂ) • carayolColVec τ₀ z₀ 0 l + carayolColVec τ₀ z₀ 1 l ∈ carayolBetaPeriodLattice 𝒪 d α Q b f z := by
  let T_hom : carayolTangentSpace F →+ carayolTangentSpace F :=
    AddMonoidHom.mk' (fun y ↦ (z : ℂ) • carayolColVec τ₀ z₀ 0 y + carayolColVec τ₀ z₀ 1 y) fun _ _ ↦ by simp only [carayolColVec_add, smul_add]; abel
  refine (Submodule.span_le (M := carayolTangentSpace F) (R := ℤ) (p := (carayolBetaPeriodLattice 𝒪 d α Q b f z).comap T_hom.toIntLinearMap) |>.mpr ?_) hl
  rintro _ ⟨a, ha, rfl⟩; change (z : ℂ) • carayolColVec τ₀ z₀ 0 (carayolBetaPeriodMap f z₀ a) + carayolColVec τ₀ z₀ 1 (carayolBetaPeriodMap f z₀ a) ∈ carayolBetaPeriodLattice 𝒪 d α Q b f z
  have h_eq : (z : ℂ) • carayolColVec τ₀ z₀ 0 (carayolBetaPeriodMap f z₀ a) + carayolColVec τ₀ z₀ 1 (carayolBetaPeriodMap f z₀ a) = carayolBetaPeriodMap f z a := by
    rw [carayolT_z]
    have htw := (carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z₀).1 (fun τ' ↦ carayolRealEmb F d e₀ a τ' * (carayolBetaRightMat f τ').val)
    have h_inv : splitTangentInv (-1) z₀ (Matrix.of (carayolBetaPeriodMap f z₀ a τ₀)) = carayolRealEmb F d e₀ a τ₀ * (carayolBetaRightMat f τ₀).val := by
      have h1 := congrFun htw τ₀; simp only [carayolTangentInvMap, carayolTangentMap, ↓reduceIte] at h1
      rwa [show Matrix.of (carayolBetaPeriodMap f z₀ a τ₀) = splitTangentFun (-1) z₀ (carayolRealEmb F d e₀ a τ₀ * (carayolBetaRightMat f τ₀).val) by
        ext i j; simp [carayolBetaPeriodMap, carayolTangentMap]]
    ext τ i j; open scoped Classical in by_cases hτ : τ = τ₀
    · subst hτ; simp only [↓reduceIte, h_inv]; simp [carayolBetaPeriodMap, carayolTangentMap]
    · simp [hτ, carayolBetaPeriodMap, carayolTangentMap]
  rw [h_eq]; exact Submodule.subset_span ⟨a, ha, rfl⟩

private lemma carayol_torsion_jet {D : QuatAlg F} {τ₀ : InfinitePlace F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ) (f : CarayolSignedFrame d e₀)
    {M : Scheme} {A : Over M} [New.IsAbelianScheme A] {η : UpperHalfPlane → (Spec (CommRingCat.of ℂ) ⟶ M)}
    (e : ∀ z : UpperHalfPlane, carayolTangentSpace F →+ (Over.mk (η z) ⟶ A))
    (he_ker : ∀ z u, e z u = 0 ↔ u ∈ carayolBetaPeriodLattice 𝒪 d α Q b f z)
    (z₀ : UpperHalfPlane) (he_hol : ∀ u₀, New.HolomorphicAt (fun p : ℂ × carayolTangentSpace F ↦
      if hw : 0 < p.1.im then (e ⟨p.1, hw⟩ p.2).left else (e z₀ p.2).left) ((z₀ : ℂ), u₀))
    {v₀ : ℂ} (hv₀ : New.IsFirstOrderConst (fun w : ℂ ↦ if hw : 0 < w.im then η ⟨w, hw⟩ else η z₀) (z₀ : ℂ) v₀)
    (l : carayolTangentSpace F) (hl : l ∈ carayolBetaPeriodLattice 𝒪 d α Q b f z₀) {k : ℕ} (hk : k ≠ 0) :
    New.IsFirstOrderConst (fun p : ℂ × carayolTangentSpace F ↦ if hw : 0 < p.1.im then (e ⟨p.1, hw⟩ p.2).left else (e z₀ p.2).left)
      ((z₀ : ℂ), (k : ℂ)⁻¹ • l) (v₀, (k : ℂ)⁻¹ • (v₀ • carayolColVec τ₀ z₀ 0 l)) := by
  let η_ext : ℂ → (Spec (CommRingCat.of ℂ) ⟶ M) := fun w ↦ if hw : 0 < w.im then η ⟨w, hw⟩ else η z₀
  let ψ : ℂ × carayolTangentSpace F → (Spec (CommRingCat.of ℂ) ⟶ A.left) := fun p ↦ if hw : 0 < p.1.im then (e ⟨p.1, hw⟩ p.2).left else (e z₀ p.2).left
  let dT := carayolColVec τ₀ z₀ 0 l; let cT := carayolColVec τ₀ z₀ 1 l; let γ : ℂ → ℂ × carayolTangentSpace F := fun w ↦ (w, (k : ℂ)⁻¹ • (w • dT + cT))
  let L_T : ℂ →L[ℂ] carayolTangentSpace F := (ContinuousLinearMap.id ℂ ℂ).smulRight dT
  have hγ_z₀ : γ (z₀ : ℂ) = ((z₀ : ℂ), (k : ℂ)⁻¹ • l) := by dsimp only [γ, dT, cT]; rw [carayolT_z₀]
  have h_an_γ : AnalyticAt ℂ γ (z₀ : ℂ) := AnalyticAt.prod analyticAt_id ((analyticAt_const (v := (k : ℂ)⁻¹)).smul ((L_T.analyticAt (z₀ : ℂ)).add (analyticAt_const (v := cT))))
  have h_curve : HasFDerivAt γ ((ContinuousLinearMap.id ℂ ℂ).prod ((k : ℂ)⁻¹ • L_T)) (z₀ : ℂ) := (hasFDerivAt_id (z₀ : ℂ)).prodMk ((L_T.hasFDerivAt.add_const cT).const_smul (k : ℂ)⁻¹)
  have h_he : New.HolomorphicAt ψ (γ (z₀ : ℂ)) := by rw [hγ_z₀]; exact he_hol ((k : ℂ)⁻¹ • l)
  have h_im : ∀ᶠ w : ℂ in nhds (z₀ : ℂ), 0 < w.im := Complex.continuous_im.continuousAt (Ioi_mem_nhds z₀.im_pos)
  let ζ_A : 𝟙_ (Over M) ⟶ A := 0
  have h_mul_eq : (fun w : ℂ ↦ ψ (γ w) ≫ (k • 𝟙 A).left) =ᶠ[nhds (z₀ : ℂ)] fun w ↦ η_ext w ≫ ζ_A.left := h_im.mono fun w hw ↦ by
    have h_mul : k • e ⟨w, hw⟩ ((k : ℂ)⁻¹ • (w • dT + cT)) = 0 := by
      rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk), one_smul, he_ker]; exact carayolT_lattice 𝒪 d α Q b f z₀ ⟨w, hw⟩ l hl
    have h_lhs : (e ⟨w, hw⟩ ((k : ℂ)⁻¹ • (w • dT + cT))).left ≫ (k • 𝟙 A).left = (k • e ⟨w, hw⟩ ((k : ℂ)⁻¹ • (w • dT + cT))).left := by rw [← Over.comp_left, New.comp_nsmul, Category.comp_id]
    have h0 : (0 : Over.mk (η ⟨w, hw⟩) ⟶ A).left = η ⟨w, hw⟩ ≫ ζ_A.left := by
      have h := congrArg Over.Hom.left (New.comp_zero (SemiCartesianMonoidalCategory.toUnit (Over.mk (η ⟨w, hw⟩))) : _ ≫ ζ_A = 0)
      rw [Over.comp_left, Over.toUnit_left] at h; exact h.symm
    dsimp only [ψ, γ, η_ext]; rw [dite_eq_left_of_eq_true (eq_true hw), dite_eq_left_of_eq_true (eq_true hw), h_lhs, h_mul, h0]
  have h_at : ψ (γ (z₀ : ℂ)) ≫ A.hom = η z₀ := by
    have hw₀ : 0 < (z₀ : ℂ).im := z₀.im_pos; dsimp only [ψ, γ, dT, cT]; rw [carayolT_z₀, dite_eq_left_of_eq_true (eq_true hw₀), Over.w]; rfl
  have h_base : New.IsFirstOrderConst (fun w ↦ ψ (γ w) ≫ A.hom) (z₀ : ℂ) v₀ := by
    have h_eq_b : ∀ᶠ w : ℂ in nhds (z₀ : ℂ), η_ext w = ψ (γ w) ≫ A.hom := h_im.mono fun w hw ↦ by
      dsimp only [ψ, γ, η_ext]; rw [dite_eq_left_of_eq_true (eq_true hw), dite_eq_left_of_eq_true (eq_true hw), Over.w]; rfl
    have h1 := hv₀.congr h_eq_b; dsimp only [New.IsFirstOrderConst]; rw [← Filter.Eventually.self_of_nhds h_eq_b]; exact h1
  have h_still : New.IsFirstOrderConst (fun w ↦ ψ (γ w) ≫ (k • 𝟙 A).left) (z₀ : ℂ) v₀ := by
    have h1 := (hv₀.comp_hom ζ_A.left).congr h_mul_eq.symm
    dsimp only [New.IsFirstOrderConst]; rw [h_mul_eq.eq_of_nhds, ← Category.assoc]; exact h1
  have h_jet := (New.isJet_comp_iff h_curve h_he).mp (isFirstOrderConst_of_nsmul_fiber A (η z₀) (ψ := ψ) (γ := γ) h_at (h_he.comp h_an_γ) h_base hk h_still)
  dsimp only [L_T, ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply] at h_jet; rw [hγ_z₀] at h_jet; exact h_jet

end ImmersionHelpers

/-- **Concrete `P5a` Immersion (`d = 1`)**: at any `z₀ ∈ ℍ`, the 1-parameter Carayol complex family
`w : Fin 1 → ℂ ↦ η (z₀ + w 0)` backed by a jointly holomorphic uniformization on
`carayolBetaPeriodLattice` is a holomorphic immersion (`New.IsHolomorphicImmersionAt φ 0`). -/
theorem carayol_uhp_family_isHolomorphicImmersionAt {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    (f : CarayolSignedFrame d e₀) {M : Scheme} {A : Over M} [New.IsAbelianScheme A]
    {η : UpperHalfPlane → (Spec (CommRingCat.of ℂ) ⟶ M)}
    (e : ∀ z : UpperHalfPlane, carayolTangentSpace F →+ (Over.mk (η z) ⟶ A))
    (he_ker : ∀ z u, e z u = 0 ↔ u ∈ carayolBetaPeriodLattice 𝒪 d α Q b f z)
    (z₀ : UpperHalfPlane)
    (hη_hol : New.HolomorphicAt (fun w : ℂ ↦ if hw : 0 < w.im then η ⟨w, hw⟩ else η z₀) (z₀ : ℂ))
    (he_hol : ∀ u₀, New.HolomorphicAt (fun p : ℂ × carayolTangentSpace F ↦
      if hw : 0 < p.1.im then (e ⟨p.1, hw⟩ p.2).left else (e z₀ p.2).left) ((z₀ : ℂ), u₀)) :
    New.IsHolomorphicImmersionAt
      (fun w : Fin 1 → ℂ ↦ if hw : 0 < ((z₀ : ℂ) + w 0).im then η ⟨(z₀ : ℂ) + w 0, hw⟩ else η z₀)
      (0 : Fin 1 → ℂ) := by
  let ψ : ℂ × carayolTangentSpace F → (Spec (CommRingCat.of ℂ) ⟶ A.left) := fun p ↦ if hw : 0 < p.1.im then (e ⟨p.1, hw⟩ p.2).left else (e z₀ p.2).left
  let g_emb : (Fin 1 → ℂ) → ℂ := fun w ↦ (z₀ : ℂ) + w 0
  let proj0 : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0
  have hη₀ : New.HolomorphicAt (fun w : ℂ ↦ if hw : 0 < w.im then η ⟨w, hw⟩ else η z₀) (g_emb 0) := by
    change New.HolomorphicAt _ ((z₀ : ℂ) + (0 : Fin 1 → ℂ) 0); rwa [Pi.zero_apply, add_zero]
  refine carayol_uhp_isHolomorphicImmersionAt z₀ (hη₀.comp (g := g_emb) ((analyticAt_const (v := (z₀ : ℂ))).add (proj0.analyticAt 0))) fun v hv W ↦ ?_
  let v₀ : ℂ := v 0
  have hv₀ : New.IsFirstOrderConst (fun w : ℂ ↦ if hw : 0 < w.im then η ⟨w, hw⟩ else η z₀) (z₀ : ℂ) v₀ := by
    have hv_raw := (New.isJet_comp_iff (g := g_emb) (proj0.hasFDerivAt.const_add (z₀ : ℂ)) hη₀).mp hv
    change New.IsFirstOrderConst _ ((z₀ : ℂ) + (0 : Fin 1 → ℂ) 0) (proj0 v) at hv_raw; rwa [Pi.zero_apply, add_zero] at hv_raw
  let T' (y : carayolTangentSpace F) : carayolTangentSpace F := v₀ • carayolColVec τ₀ z₀ 0 y
  have h_all (y : carayolTangentSpace F) : T' (Complex.I • y) = Complex.I • T' y := by
    have _ : New.IsFullRankLattice (carayolBetaPeriodLattice 𝒪 d α Q b f z₀) := carayolBetaPeriodLattice_isFullRank hindef 𝒪 d α Q b f z₀
    have h_ψ_z₀ : (fun u : carayolTangentSpace F ↦ (e z₀ u).left) = fun u ↦ ψ ((z₀ : ℂ), u) := funext fun u ↦ (by have hw₀ : 0 < (z₀ : ℂ).im := z₀.im_pos; dsimp only [ψ]; rw [dite_eq_left_of_eq_true (eq_true hw₀)])
    have he_z₀_hol : ∀ u₀, New.HolomorphicAt (fun u ↦ (e z₀ u).left) u₀ := fun u₀ ↦ (by rw [h_ψ_z₀]; exact (he_hol u₀).comp (g := fun u ↦ ((z₀ : ℂ), u)) ((analyticAt_const (v := (z₀ : ℂ))).prod analyticAt_id))
    refine sub_eq_zero.mp (isHolomorphicImmersionAt_fiber A (η z₀) (e z₀) (he_ker z₀) he_z₀_hol (T' (Complex.I • y) - Complex.I • T' y) ?_)
    rw [h_ψ_z₀]; refine (New.isJet_comp_iff (hasFDerivAt_prodMk_right (z₀ : ℂ) 0) (he_hol 0)).mpr (New.isFirstOrderConst_iff.mpr fun U r hU ↦ ?_)
    obtain ⟨h_near, h_analytic⟩ := he_hol 0 (New.PointFn.isRegularOn_ofSection r) hU; obtain ⟨D₂, hD₂⟩ := h_analytic.fderiv.differentiableAt
    set i : carayolTangentSpace F →L[ℂ] ℂ × carayolTangentSpace F := .inr ℂ _ _
    have h_fderiv_T'_eq (y' : carayolTangentSpace F) : fderiv ℂ (fun q ↦ New.PointFn.ofSection r _ (ψ q)) ((z₀ : ℂ), 0) (i (T' y')) = -D₂ (i y') (v₀, 0) := by
      have h_span : y' ∈ Submodule.span ℝ (carayolBetaPeriodLattice 𝒪 d α Q b f z₀ : Set (carayolTangentSpace F)) := by rw [IsZLattice.span_top]; trivial
      induction h_span using Submodule.span_induction with
      | mem l hl =>
        refine fderiv_apply_eq_neg_of_eventually_eq_zero hD₂ ?_
        filter_upwards [Filter.eventually_ne_atTop 0, (tendsto_const_nhds.prodMk_nhds ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).zero_smul_const l)).eventually h_near] with k hk h_in
        simp only [i, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add, Prod.smul_mk, smul_zero]
        exact New.isFirstOrderConst_iff.mp (carayol_torsion_jet 𝒪 d α Q b f e he_ker z₀ he_hol hv₀ l hl hk) U r h_in
      | zero => have h0 : carayolColVec τ₀ z₀ 0 0 = 0 := (by have := carayolColVec_add τ₀ z₀ 0 0 0; simpa using this); simp [T', h0]
      | add y₁ y₂ _ _ hy₁ hy₂ => have h_add : T' (y₁ + y₂) = T' y₁ + T' y₂ := (by simp only [T', carayolColVec_add, smul_add]); simp only [h_add, map_add, FunLike.coe_add, Pi.add_apply, neg_add, hy₁, hy₂]
      | smul a y₁ _ hy₁ => have h_smul : T' (a • y₁) = (a : ℂ) • T' y₁ := (by simp only [T', carayolColVec_smul0, smul_comm v₀ a, Complex.coe_smul]); rw [h_smul, map_smul, map_smul, hy₁, ← Complex.coe_smul a y₁, map_smul, map_smul, smul_apply, smul_neg]
    rw [map_sub, map_sub]; have h_rhs : (fderiv ℂ (fun q ↦ New.PointFn.ofSection r _ (ψ q)) ((z₀ : ℂ), 0)) (i (Complex.I • T' y)) = Complex.I • -(D₂ (i y)) (v₀, 0) := (by rw [map_smul, map_smul, h_fderiv_T'_eq])
    rw [h_fderiv_T'_eq, h_rhs, map_smul, map_smul, smul_apply, smul_neg, sub_self]
  let y_W : carayolTangentSpace F := fun τ i j ↦ open scoped Classical in if τ = τ₀ then W i j else 0
  have hyW : y_W τ₀ = W := (by ext a b; simp [y_W]); have hyIW : (Complex.I • y_W) τ₀ = Complex.I • W := by ext a b; simp [y_W]
  ext i j; have hij := congrFun (congrFun (congrFun (h_all y_W) τ₀) i) j
  simp only [T', carayolColVec, Pi.smul_apply, smul_eq_mul, ↓reduceIte, hyW, hyIW, v₀] at hij
  rw [show Matrix.of (Complex.I • W) = Complex.I • W from rfl, show Matrix.of W = W from rfl] at hij
  by_cases hj : j = 0 <;> (change _ = Complex.I * (if j = 0 then _ else _); simp only [hj, ↓reduceIte] at hij ⊢; linear_combination hij)

end Lib.HilbertGalois.Carayol
