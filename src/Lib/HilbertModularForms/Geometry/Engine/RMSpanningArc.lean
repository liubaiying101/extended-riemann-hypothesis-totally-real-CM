module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaStruct
import Lib.Shimura.ArcExtension
import Lib.Speed
import Mathlib.Algebra.Order.Star.Int
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open CartesianMonoidalCategory Complex IsLocalRing New.ThetaTori New.Variety.ThetaNull

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

omit [IsTotallyReal F] [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xsh_mem_map_span_of_periodic {V : Type} [CommRing V] [ValuativeArc V]
    {A : Over (Spec (.of V))} [IsAbelianScheme A] {ι : Type} [Finite ι]
    {L : LineBundle A.left ι} (u : Uniformisation A (RMComplexSpace F))
    {B0 : LatticeForm u.lattice} [IsPosRiemann B0] {χ0 : RMComplexSpace F → ℂ} {θ0 : RMComplexSpace F → ι → ℂ}
    (huL : HasThetaCoords u.lattice (atGeneric u.expMap) L B0 χ0 θ0)
    {n_tors : ℕ} (hn_unit : IsUnit (n_tors : V))
    (h_tors_lift : ∀ a ∈ B0.dualLattice, n_tors • a ∈ u.lattice ∧ ∃ Φ : Module.End V (L.H0 V),
      IsTranslationLift L (u.expMap a) Φ ∧ Submodule.span V (Set.range (coordSection huL.isLinearSystem)) ∈ Φ.invtSubmodule)
    {c : ℕ} (hc0 : c ≠ 0) (v : RMComplexSpace F → (𝟙_ (Over (Spec (.of V))) ⟶ A))
    (hv_eq : ∀ z, v z = u.expMap ((c : ℂ)⁻¹ • z)) (ω : (L.pull (c • 𝟙 A).left).H0 V)
    (h_per : ∀ l ∈ u.lattice, ∀ (z : RMComplexSpace F) (i : ι), ω.val i (.of ℂ) (atGeneric v (z + l)) = ω.val i (.of ℂ) (atGeneric v z)) :
    ω ∈ Submodule.map (pullSections (RingHom.id V) (by simp [(c • 𝟙 A).w]) rfl :
      L.H0 V →ₗ[V] (L.pull (c • 𝟙 A).left).H0 V) (Submodule.span V (Set.range (coordSection huL.isLinearSystem))) := by
  set Λ : L.H0 V →ₗ[V] (L.pull (c • 𝟙 A).left).H0 V := pullSections (RingHom.id V) (by simp [(c • 𝟙 A).w]) rfl
  by_contra hω
  have hv (z : RMComplexSpace F) : c • v z = u.expMap z := by simp [hv_eq, ← Nat.cast_smul_eq_nsmul ℂ, hc0, ← map_nsmul]
  have h_comp (z : RMComplexSpace F) : atGeneric v z ≫ (c • 𝟙 A).left = atGeneric u.expMap z := by
    simp [atGeneric, ← hv, ← Over.comp_left, comp_nsmul]
  have hθv := huL.pull 1 (fun z ↦ (h_comp z).symm) fun _ hl ↦ hl
  have hv_hol (z : RMComplexSpace F) : HolomorphicAt (atGeneric v) z := by rw [funext hv_eq]; exact (u.immersive _).1.comp (by fun_prop)
  have hω_sec : ((L.pull (c • 𝟙 A).left).mul (((L.pull (c • 𝟙 A).left).pow 0).inv)).IsSection fun q : ι × (Fin 0 → ι) ↦ ω.val q.fst := by
    simpa [LineBundle.IsSection, LineBundle.pow, inf_of_le_left, Fintype.prod_empty] using ω.prop.left
  have hB0 : B0.pullForm (1 : RMComplexSpace F →L[ℂ] RMComplexSpace F) = B0 := by ext; simp
  obtain ⟨f, hf, hωf⟩ : ∃ f ∈ B0.thetaSpace (L := u.lattice) χ0,
      ∀ i z, θ0 z i ≠ 0 → ω.val i (.of ℂ) (atGeneric v z) = f z / θ0 z i := by
    simpa [Fintype.prod_empty, hB0] using hθv.exists_theta_of_isSection (hθv.pow 0) hω_sec hv_hol fun l hl z q ↦ h_per l hl z q.fst
  have h_nonunit (w : Submodule.span V (Set.range (coordSection huL.isLinearSystem))) (β : V) (h_eq : Λ w = β • ω) :
      ¬IsUnit β := fun hβ ↦ hω ((Submodule.smul_mem_iff_of_isUnit _ hβ).mp ⟨w, w.prop, h_eq⟩)
  have h_pull_eq (w : L.H0 V) (β : V)
      (hw : ∀ i z, θ0 z i ≠ 0 → w.val i (.of ℂ) (atGeneric u.expMap z) = algebraMap V ℂ β * f z / θ0 z i) :
      Λ w = β • ω := by
    have hv_surj : Function.Surjective v := by rw [funext hv_eq]; exact u.surjective.comp (MulAction.surjective₀ (by simpa using hc0))
    refine H0_ext fun {i} h_reg h_reg' ↦ (isSeparatingFamily_atGeneric_of_surjective hv_surj).pointFn_ext h_reg h_reg' fun z hz_lands ↦ ?_
    have hθ_ne : θ0 z i ≠ 0 := ((hθv.hasFieldCoords z i).left.mp hz_lands).ne_zero
    calc (Λ w).val i (.of ℂ) (atGeneric v z) = w.val i (.of ℂ) (atGeneric u.expMap z) := by simp [Λ, h_comp]
      _ = algebraMap V ℂ β * (f z / θ0 z i) := by rw [hw i z hθ_ne, mul_div_assoc]
      _ = algebraMap V ℂ β * ω.val i (.of ℂ) (atGeneric v z) := by rw [hωf i z hθ_ne]
      _ = (β • ω).val i (.of ℂ) (atGeneric v z) := by simp [H0_smul, atGeneric, ValuativeArc.genericPt_eq]
  have hf0 : f ≠ 0 := fun hf_zero ↦ h_nonunit 0 1 (h_pull_eq 0 1 (by simp [hf_zero])) isUnit_one
  obtain ⟨γ, hγ, w, hw, h_orbit⟩ := exists_sections_of_translation_stable u huL hn_unit
    (fun b hb ↦ (h_tors_lift b hb).1) (fun b hb ↦ (h_tors_lift b hb).2)
    (fun j ↦ Submodule.subset_span ⟨j, rfl⟩) (f := fun _ : Unit ↦ f) (fun _ ↦ hf) () hf0
  obtain ⟨β, hβ⟩ | ⟨β, hβ⟩ : IsLocalization.IsInteger V γ ∨ IsLocalization.IsInteger V γ⁻¹ := ValuationRing.isInteger_or_isInteger V γ
  · have h_eq : Λ (w ()) = β • ω := h_pull_eq (w ()) β fun i z hz ↦ by rw [hw () i z hz, hβ]
    obtain ⟨b, -, _j, i, h_ne⟩ := h_orbit _ (specMap (residue V) ≫ (u.expMap 0).left)
    refine h_ne ?_
    have h_point : (specMap (residue V) ≫ (u.expMap 0).left) ≫ (translation (u.expMap b)).left =
        (specMap (residue V) ≫ (v b).left) ≫ (c • 𝟙 A).left := by simp [hv, ← Over.comp_left, comp_add, comp_nsmul]
    have h_smul_zero : (β • ω).val i (.of (ResidueField V)) (specMap (residue V) ≫ (v b).left) = 0 := by
      simp [H0_smul, (residue_eq_zero_iff β).mpr (h_nonunit (w ()) β h_eq)]
    rw [h_point, ← h_smul_zero, ← h_eq]; simp [Λ]
  · refine h_nonunit (β • w ()) 1 (h_pull_eq (β • w ()) 1 fun i z hz ↦ ?_) isUnit_one
    calc (β • w () : L.H0 V).val i (.of ℂ) (atGeneric u.expMap z)
        = algebraMap V ℂ β * (γ * f z / θ0 z i) := by simp [← hw () i z hz, H0_smul, atGeneric, ValuativeArc.genericPt_eq]
      _ = algebraMap V ℂ 1 * f z / θ0 z i := by rw [hβ, map_one, one_mul, ← mul_div_assoc, inv_mul_cancel_left₀ hγ]

lemma xsh_apply_mem_of_forall_apply_sectionLift_mem {V B : Type} [CommRing V] [CommRing B]
    [IsLocalRing B] [IsLocalRing V] {b : CommRingCat.of V ⟶ CommRingCat.of B}
    {A_V : Over (Spec (.of V))} [AddObj A_V] {A_B : Over (Spec (.of B))} [AddObj A_B]
    {p : A_B.left ⟶ A_V.left} (hp_w : p ≫ A_V.hom = A_B.hom ≫ Spec.map b) (h_cst : HasConstFunctions A_B.hom)
    {ι : Type} {N_V : LineBundle A_V.left ι} {N_B : LineBundle A_B.left ι} (hN_V_par : N_V.picClass.ParallelogramLaw)
    (c : ℕ) (h_lin : (N_V.pow (c ^ 2)).IsLinearSystem) (h_span : Submodule.span B (Set.range (coordSection (X := A_B) (h_lin.pull p))) = ⊤)
    (Q : (N_V.pull (c • 𝟙 A_V).left).H0 V →ₛₗ[b.hom] (N_B.pull (c • 𝟙 A_B).left).H0 B)
    (hQ : IsSectionLift (N_B.pull (c • 𝟙 A_B).left) (N_V.pull (c • 𝟙 A_V).left) p Q)
    (T : (N_B.pull (c • 𝟙 A_B).left).H0 B →ₗ[B] (N_B.pull (c • 𝟙 A_B).left).H0 B)
    (S : Submodule B ((N_B.pull (c • 𝟙 A_B).left).H0 B)) (hT : ∀ s : (N_V.pull (c • 𝟙 A_V).left).H0 V, T (Q s) ∈ S)
    (s : (N_B.pull (c • 𝟙 A_B).left).H0 B) : T s ∈ S := by
  have h_class : (N_V.pull (c • 𝟙 A_V).left).picClass = (N_V.pow (c ^ 2)).picClass.pull (Over.Hom.left (𝟙 A_V)) := by
    rw [Over.id_left, Pic.pull_id, picClass_pow, ← pull_nsmul_eq_sq_smul hN_V_par c, Pic.pull_picClass]
  obtain ⟨Φ, hΦ⟩ := exists_isSectionLift (𝟙 A_V) h_class
  have hQΦ : IsSectionLift (N_B.pull (c • 𝟙 A_B).left) (N_V.pow (c ^ 2)) p (Q ∘ Φ) := by
    simpa only [Over.id_left, Category.comp_id] using hQ.comp hΦ
  obtain ⟨Θ, hΘ⟩ := exists_isSectionLift (𝟙 A_B) (L := N_B.pull (c • 𝟙 A_B).left) hQΦ.picClass_eq.symm
  obtain ⟨u, hu⟩ := (isSectionLift_pullSections _ hp_w (by simp)).exists_eq_smul h_cst (hΘ.comp hQΦ)
  have h_le : Submodule.span B (Set.range (coordSection (X := A_B) (h_lin.pull p))) ≤ Submodule.map Θ (Submodule.comap T S) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ SetLike.mem_coe.mpr <| by
      have hj : coordSection (X := A_B) (h_lin.pull p) j =
          (pullSections b.hom' hp_w (by simp)) (coordSection h_lin j) := by
        ext _ _ _; rfl
      rw [hj, hu (coordSection h_lin j)]
      exact Submodule.smul_mem _ _ ⟨Q (Φ (coordSection h_lin j)), hT (Φ (coordSection h_lin j)), rfl⟩)
  obtain ⟨t, ht, h_eq⟩ : Θ s ∈ Submodule.map Θ (Submodule.comap T S) := h_le (Submodule.eq_top_iff'.mp h_span (Θ s))
  rwa [← hΘ.injective h_eq]

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma exists_xsh_uniformisation_of_arc
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {V : Type} [CommRing V] [ValuativeArc V] {p : HilbertHalfSpace F × RMTwoTorsionIndex P}
    {y : Spec (.of V) ⟶ Xsh.U_sh.toScheme} (hy : ValuativeArc.genericPt (O := V) ≫ y = Xsh.ηU p) :
    ∃ uV : Uniformisation (xshFiber Xsh y) (RMComplexSpace F),
      uV.lattice = rmLattice P p.1 ∧
      HasThetaCoords uV.lattice (atGeneric uV.expMap) (xshFiberBundle Xsh y)
        (rmAutomorphyForm e (r * r * n) p.1) (rmShiftedMultiplier P e n r p.1 p.2)
        (flip (rmShiftedThetaCoord P e n r p.1 p.2)) ∧
      (∀ z : RMComplexSpace F,
        ValuativeArc.genericPt (O := V) ≫ (uV.expMap z).left =
          ((Xsh.u p).expMap z).left ≫ (xshFiberMap Xsh hy).left) := by
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have hx := xshFiberMap_isGroupBaseChange Xsh hy
  let j : (𝟙_ (Over (Spec (.of V))) ⟶ xshFiber Xsh y) ≃ₗ[𝓞 F]
      (𝟙_ (Over (Spec (.of ℂ))) ⟶ xshFiber Xsh (Xsh.ηU p)) :=
    LinearEquiv.ofBijective hx.pullSection
      (hx.pointEquiv.symm.bijective.comp bijective_restrict_genericPt)
  have hj_comp (s) : (j s).left ≫ (xshFiberMap Xsh hy).left = ValuativeArc.genericPt ≫ s.left :=
    hx.pullSection_comp s
  have h_comp (w : RMComplexSpace F) : atGeneric (j.symm.toAddMonoidHom.comp (Xsh.u p).expMap) w =
      atGeneric (Xsh.u p).expMap w ≫ (xshFiberMap Xsh hy).left := by
    simpa [atGeneric, ValuativeArc.genericPt_eq (O := ℂ), specMap] using
      (hj_comp (j.symm ((Xsh.u p).expMap w))).symm
  have hEmb_y := Xsh.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) y).isPullback
  have hEmb_η := Xsh.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) (Xsh.ηU p)).isPullback
  refine ⟨{ Xsh.u p with
    expMap := j.symm.toAddMonoidHom.comp (Xsh.u p).expMap
    surjective := j.symm.surjective.comp (Xsh.u p).surjective
    eq_zero_iff := by simp [Uniformisation.eq_zero_iff]
    immersive := fun z ↦ by
      rw [funext h_comp]; exact (Xsh.u p).isHolomorphicImmersionAt_of_isPullback hx.isPullback z
    universal := fun {W} _ γ hγ ↦ by
      obtain ⟨q, hq_an, hq_c⟩ := hγ.exists_isHomogeneousCoords hEmb_y.isLinearSystem
      have hq_η : ∀ᶠ w : W in nhds 0, (xshFiberBundle Xsh (Xsh.ηU p)).IsHomogeneousCoords
          (atGeneric (j.toAddMonoidHom.comp γ) w) (q w) := by
        filter_upwards [hq_c] with w hw
        rw [← xshFiberBundle_pull Xsh hy, LineBundle.IsHomogeneousCoords.pull_iff]
        change (xshFiberBundle Xsh y).IsHomogeneousCoords
          ((j (γ w)).left ≫ (xshFiberMap Xsh hy).left) (q w)
        rwa [hj_comp]
      obtain ⟨L, hL⟩ := (Xsh.u p).universal (j.toAddMonoidHom.comp γ)
        (.of_isHomogeneousCoords hEmb_η hq_an hq_η fun _ ↦ Over.w _)
      exact ⟨L, fun z ↦ by simp [j, hL]⟩ }, Xsh.u_lattice p, ?_, fun z ↦ by
        simpa [atGeneric, ValuativeArc.genericPt_eq (O := ℂ), specMap] using h_comp z⟩
  exact { Xsh.u_theta p with
    isLinearSystem := hEmb_y.isLinearSystem
    hasFieldCoords := fun z ↦ by
      dsimp only
      rw [h_comp, ← LineBundle.IsHomogeneousCoords.pull_iff, xshFiberBundle_pull Xsh hy]
      exact (Xsh.u_theta p).hasFieldCoords z }

lemma xsh_hasSpanningCoords_of_arc [IsNoetherianRing O]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {V : Type} [CommRing V] [ValuativeArc V] {p : HilbertHalfSpace F × RMTwoTorsionIndex P}
    {y : Spec (.of V) ⟶ Xsh.U_sh.toScheme} (hy : ValuativeArc.genericPt (O := V) ≫ y = Xsh.ηU p)
    {k : Type} [Field k] [IsAlgClosed k] (χ : V →+* k) :
    xshHasSpanningCoords Xsh (specMap χ ≫ y) := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hM0 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  have : IsPosRiemann (rmAutomorphyForm e (r * r * n) p.1) := rmAutomorphyForm_isPosRiemann he.2.1 hN0 p.1
  obtain ⟨uV, huV_lat, huV_theta, huV_exp⟩ := exists_xsh_uniformisation_of_arc Xsh hy
  have ht_y := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) y
  have ht_η := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU p)
  have hN_V : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : V) := by
    simpa using hT.map (Spec.preimage (y ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom)).hom
  obtain ⟨c_th, hc_th⟩ := exists_xsh_isThetaStructure hT Xsh y ht_y
  have h_tors_lift : ∀ a ∈ (rmAutomorphyForm e (r * r * n) p.1).dualLattice (L := uV.lattice),
      Nat.card (RMLevelIndex P e (r * r * n)) • a ∈ uV.lattice ∧ ∃ Φ : Module.End V ((xshFiberBundle Xsh y).H0 V),
        IsTranslationLift (xshFiberBundle Xsh y) (uV.expMap a) Φ ∧
        Submodule.span V (Set.range (coordSection huV_theta.isLinearSystem)) ∈ Φ.invtSubmodule := by
    intro a ha
    have ha' : a ∈ rmDualLattice P e (r * r * n) p.1 := by rwa [huV_lat] at ha
    refine ⟨huV_lat ▸ card_rmLevelIndex_nsmul_mem_rmLattice P he hN0 p.1 ha', ?_⟩
    obtain ⟨ω, hω_sub⟩ := exists_rmLevelLift_sub_mem P he hN0 p.1 ha'
    let sω := ht_y.pullSection (xshDualLevelSections Xsh ω)
    have hsω : sω = uV.expMap a := by
      apply bijective_restrict_genericPt.injective; apply OverMorphism.ext
      refine ht_y.isPullback.hom_ext ?_ ((Over.w _).trans (Over.w _).symm)
      let ι_lvl := (exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0).choose
      have hdiff : rmLevelLift P e (r ^ i * (r * r * n)) p.1 (ι_lvl ω) - a ∈ (Xsh.u p).lattice := by
        rw [Xsh.u_lattice p, (exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0).choose_spec.1]
        simpa [sub_add_sub_cancel] using add_mem (rmLevelLift_rmLevelIndexMap_sub_mem P e (dvd_mul_left _ _) hM0 p.1 ω) hω_sub
      have heq : (Xsh.u p).expMap (rmLevelLift P e (r ^ i * (r * r * n)) p.1 (ι_lvl ω)) = (Xsh.u p).expMap a :=
        sub_eq_zero.mp (by rw [← map_sub, ← (Xsh.u p).eq_zero_iff]; exact hdiff)
      have hσ := Xsh.σ_at (ι_lvl ω) p
      rw [ht_η.pointEquiv_apply, heq] at hσ
      have hσL := congrArg CommaMorphism.left hσ
      change Xsh.ηU p ≫ (Xsh.σ (ι_lvl ω)).left = ((Xsh.u p).expMap a).left ≫ (xshToFamily Xsh (Xsh.ηU p)).left at hσL
      change (ValuativeArc.genericPt ≫ sω.left) ≫ (xshToFamily Xsh y).left =
        (ValuativeArc.genericPt ≫ (uV.expMap a).left) ≫ (xshToFamily Xsh y).left
      rw [Category.assoc, ht_y.pullSection_comp, ← Category.assoc, hy,
        show (xshDualLevelSections Xsh ω).left = (Xsh.σ (ι_lvl ω)).left from rfl, hσL,
        ← xshFiberMap_comp_toFamily Xsh hy, ← Category.assoc, ← huV_exp a]
    obtain ⟨Φ, hΦ, hΦ_coord⟩ := hc_th.theta_law 1 ω
    refine ⟨Φ, ?_, Submodule.span_le.mpr fun _ ⟨t, ht⟩ ↦ ?_⟩
    · have h_tr : (((1 : ℤ) • 𝟙 (xshFiber Xsh y)) ≫ translation sω).left = (translation (uV.expMap a)).left := by
        rw [one_zsmul, Category.id_comp, hsω]
      rwa [IsTranslationLift, ← h_tr]
    · subst ht; simp only [SetLike.mem_coe, Submodule.mem_comap, hΦ_coord]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hN_y_par : (xshFiberBundle Xsh y).picClass.ParallelogramLaw := by
    simp [Pic.ParallelogramLaw, ↓ht_y.atPoint_picClass_pull, Xsh.parallelogram _]
  intro B _ _ _ b
  obtain ⟨ϕ, rfl⟩ : ∃ ϕ : CommRingCat.of k ⟶ CommRingCat.of B, Spec.map ϕ = b := Spec.map_surjective b
  have h_bx₀ := xshFiberMap_isGroupBaseChange Xsh (rfl : Spec.map ϕ ≫ specMap χ ≫ y = Spec.map ϕ ≫ specMap χ ≫ y)
  have h_by_eq : Spec.map (CommRingCat.ofHom χ ≫ ϕ) ≫ y = Spec.map ϕ ≫ specMap χ ≫ y := by rw [Spec.map_comp_assoc]
  have hx := xshFiberMap_isGroupBaseChange Xsh h_by_eq
  have h_cst : HasConstFunctions (xshFiber Xsh (Spec.map ϕ ≫ specMap χ ≫ y)).hom :=
    hasConstFunctions_of_isPullback (Over.w (AddMonObj.zero (X := xshFiber Xsh (specMap χ ≫ y)))) h_bx₀.isPullback
  obtain ⟨m, h_serre⟩ := (xsh_eventually_span_coordSection (xshFiber Xsh (Spec.map ϕ ≫ specMap χ ≫ y))
    (Xsh.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) (specMap χ ≫ y)).isPullback) h_bx₀.isPullback).exists_forall_of_atTop
  obtain ⟨c, hmc, hc⟩ : ∃ c > m, (c : k) ≠ 0 := by
    by_cases h_succ : ((m + 1 : ℕ) : k) = 0
    · exact ⟨(m + 1).succ, Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_succ_self _), by rw [Nat.cast_succ, h_succ, zero_add]; exact one_ne_zero⟩
    · exact ⟨m + 1, Nat.lt_succ_self m, h_succ⟩
  have h_pow_eq : ((xshFiberBundle Xsh (specMap χ ≫ y)).pull (xshFiberMap Xsh rfl).left).pow (c ^ 2) =
      ((xshFiberBundle Xsh y).pow (c ^ 2)).pull (xshFiberMap Xsh h_by_eq).left := by
    rw [xshFiberBundle_pull Xsh rfl, ← xshFiberBundle_pull Xsh h_by_eq, LineBundle.pow, LineBundle.pow, LineBundle.pull_pi]
  have h_span : Submodule.span B (Set.range (coordSection (X := xshFiber Xsh (Spec.map ϕ ≫ specMap χ ≫ y))
      ((huV_theta.pow (c ^ 2)).isLinearSystem.pull (xshFiberMap Xsh h_by_eq).left))) = ⊤ := by
    have : ∀ {L : LineBundle (xshFiber Xsh (Spec.map ϕ ≫ specMap χ ≫ y)).left (Fin (c ^ 2) → RMLevelIndex P e (r * r * n))}
        (hL : ((xshFiberBundle Xsh (specMap χ ≫ y)).pull (xshFiberMap Xsh rfl).left).pow (c ^ 2) = L)
        (h : L.IsLinearSystem), Submodule.span B (Set.range (coordSection h)) = ⊤ := by
      rintro _ rfl h; exact h_serre (c ^ 2) (by nlinarith) h
    exact this h_pow_eq _
  have hc_unit : IsUnit (c : B) := by simpa using hc.isUnit.map ϕ.hom
  have hc0 : c ≠ 0 := hmc.ne_zero
  let A_B := xshFiber Xsh (Spec.map ϕ ≫ specMap χ ≫ y)
  let N_B := xshFiberBundle Xsh (Spec.map ϕ ≫ specMap χ ≫ y)
  let M_y := (xshFiberBundle Xsh y).pull (c • 𝟙 (xshFiber Xsh y)).left
  let M_B := N_B.pull (c • 𝟙 A_B).left
  let Λ_B : N_B.H0 B →ₗ[B] M_B.H0 B := pullSections (.id B) (by simp; exact Over.w _) (refl M_B)
  let S_B : Submodule B (M_B.H0 B) := Submodule.map Λ_B (Submodule.span B (Set.range (coordSection
    (Xsh.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) (Spec.map ϕ ≫ specMap χ ≫ y)).isPullback).isLinearSystem)))
  have hM_pull : M_B = M_y.pull (xshFiberMap Xsh h_by_eq).left := by
    dsimp only [M_B, N_B, M_y]; rw [← xshFiberBundle_pull Xsh h_by_eq, ← LineBundle.pull_comp, hx.nsmul_id_comp, LineBundle.pull_comp]
  let Q : M_y.H0 V →ₛₗ[(CommRingCat.ofHom χ ≫ ϕ).hom] M_B.H0 B := pullSections _ (xshFiberMap Xsh h_by_eq).w hM_pull
  let Tors := {z : 𝟙_ (Over (Spec (.of V))) ⟶ xshFiber Xsh y // c • z = 0}
  have h_card : Nat.card Tors = c ^ (Module.finrank ℂ (RMComplexSpace F) * 2) := uV.card_torsion hc0
  obtain ⟨G⟩ : Nonempty (Fin (Nat.card Tors) ≃ Tors) := ⟨(Nat.equivFinOfCardPos (h_card.trans_ne (pow_ne_zero _ hc0))).symm⟩
  have htrV (j : Fin (Nat.card Tors)) : translation (G j).val ≫ (c • 𝟙 (xshFiber Xsh y)) = c • 𝟙 (xshFiber Xsh y) := by
    rw [comp_nsmul, Category.comp_id, translation, smul_add, ← comp_nsmul, (G j).prop, AddMonObj.comp_zero, add_zero]
  have htrB (j : Fin (Nat.card Tors)) : translation (hx.pullSection (G j).val) ≫ (c • 𝟙 A_B) = c • 𝟙 A_B := by
    rw [comp_nsmul, Category.comp_id, translation, smul_add, ← comp_nsmul, ← map_nsmul, (G j).prop, map_zero, AddMonObj.comp_zero, add_zero]
  have h_transl_V (j : Fin (Nat.card Tors)) : M_y = M_y.pull (translation (G j).val).left := by
    dsimp only [M_y]; rw [← LineBundle.pull_comp (K := xshFiberBundle Xsh y), ← Over.comp_left, htrV j]
  have h_transl_B (j : Fin (Nat.card Tors)) : M_B = M_B.pull (translation (hx.pullSection (G j).val)).left := by
    dsimp only [M_B]; rw [← LineBundle.pull_comp (K := N_B), ← Over.comp_left, htrB j]
  let trace_V : M_y.H0 V →ₗ[V] M_y.H0 V := ∑ j, pullSections (.id V) (by simp; exact Over.w _) (h_transl_V j)
  let trace_B : M_B.H0 B →ₗ[B] M_B.H0 B := ∑ j, pullSections (.id B) (by simp; exact Over.w _) (h_transl_B j)
  have h_trace (s : M_y.H0 V) : trace_V s ∈
      Submodule.map (pullSections (.id V) (by simp; exact Over.w _) rfl)
        (Submodule.span V (Set.range (coordSection huV_theta.isLinearSystem))) := by
    refine xsh_mem_map_span_of_periodic uV huV_theta hN_V h_tors_lift hc0 (fun z ↦ uV.expMap ((c : ℂ)⁻¹ • z)) (fun _ ↦ rfl) _ fun l hl z i_c ↦ ?_
    have hl_tors : c • uV.expMap ((c : ℂ)⁻¹ • l) = 0 := by simpa [← Nat.cast_smul_eq_nsmul ℂ, hc0, uV.eq_zero_iff, ← map_nsmul] using hl
    let shift : Equiv.Perm Tors := (Equiv.addLeft (uV.expMap ((c : ℂ)⁻¹ • l))).subtypeEquiv (by simp [smul_add, hl_tors])
    have hsh (t : Tors) : (shift t).val = uV.expMap ((c : ℂ)⁻¹ • l) + t.val := rfl
    simp only [trace_V, translation, LinearMap.coe_sum, Finset.sum_apply, AddSubmonoidClass.coe_finsetSum, pullSections_apply_coe]
    refine Fintype.sum_equiv (G.symm.permCongr shift) _ _ fun j ↦ ?_
    simp [atGeneric, hsh, comp_add, add_assoc, ← Over.comp_left]
  have hQS : Submodule.map (pullSections (.id V) (by simp; exact Over.w _) rfl)
        (Submodule.span V (Set.range (coordSection huV_theta.isLinearSystem))) ≤ Submodule.comap Q S_B := by
    refine (Submodule.map_span_le ..).mpr (Set.forall_mem_range.mpr fun j ↦ ⟨coordSection _ j, Submodule.subset_span ⟨j, rfl⟩, ?_⟩)
    ext; simp [Λ_B, Q, N_B, A_B, coordSection]; congr 2
    change (c • 𝟙 A_B).left ≫ (xshToFamily Xsh (Spec.map ϕ ≫ specMap χ ≫ y)).left =
      (xshFiberMap Xsh h_by_eq).left ≫ (c • 𝟙 (xshFiber Xsh y)).left ≫ (xshToFamily Xsh y).left
    rw [← xshFiberMap_comp_toFamily Xsh h_by_eq, reassoc_of% (hx.nsmul_id_comp c)]
  have h_comm (s : M_y.H0 V) : trace_B (Q s) = Q (trace_V s) := by ext; simp [Q, trace_V, trace_B, hx.translation_comp]
  refine ⟨h_cst, Submodule.eq_top_iff'.mpr fun σ ↦ ?_⟩
  obtain ⟨w, hw, hws⟩ : trace_B (Λ_B σ) ∈ S_B :=
    xsh_apply_mem_of_forall_apply_sectionLift_mem (xshFiberMap Xsh h_by_eq).w h_cst hN_y_par c
      (huV_theta.pow (c ^ 2)).isLinearSystem h_span Q (isSectionLift_pullSections _ (xshFiberMap Xsh h_by_eq).w hM_pull)
      trace_B S_B (fun s ↦ by rw [h_comm s]; exact hQS (h_trace s)) (Λ_B σ)
  have : IsIsogeny (c • 𝟙 A_B) := xsh_isIsogeny_nsmul Xsh _ hc0
  have hΛ_lift : IsSectionLift M_B N_B (c • 𝟙 A_B).left Λ_B := isSectionLift_pullSections ..
  have hwσ : w = (c : B) ^ (Module.finrank ℂ (RMComplexSpace F) * 2) • σ := by
    refine hΛ_lift.injective (hws.trans ?_)
    have htrB' (j : Fin (Nat.card Tors)) :
        (translation (hx.pullSection (G j).val)).left ≫ (c • 𝟙 A_B).left = (c • 𝟙 A_B).left :=
      congrArg CommaMorphism.left (htrB j)
    ext; simp only [trace_B, Λ_B, LinearMap.coe_sum, Finset.sum_apply, AddSubmonoidClass.coe_finsetSum,
      pullSections_apply_coe, Category.assoc, htrB', Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, h_card, Nat.cast_pow, H0_smul, map_pow, map_natCast]
  rwa [hwσ, SetLike.mem_coe, Submodule.smul_mem_iff_of_isUnit _ (hc_unit.pow _)] at hw

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xsh_hasSpanningCoords_of_eq
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {k : Type} [Field k] {x₀ : Spec (.of k) ⟶ Xsh.U_sh.toScheme} (hx : xshHasSpanningCoords Xsh x₀)
    {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {b : Spec (.of B) ⟶ Spec (.of k)} {z₀ : Spec (.of B) ⟶ Xsh.U_sh.toScheme} (hz : b ≫ x₀ = z₀) :
    HasConstFunctions (xshFiber Xsh z₀).hom ∧ Submodule.span B (Set.range (coordSection
      (Xsh.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) z₀).isPullback).isLinearSystem)) = ⊤ := by
  subst hz; exact hx b


end Lib.HilbertModularForms.Geometry.Engine
