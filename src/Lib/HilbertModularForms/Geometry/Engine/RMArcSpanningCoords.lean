module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaJointHolomorphic
public import Lib.Shimura.ThetaGroup
import Lib.General.Geometry.SerreTheorem
import Lib.HilbertModularForms.Geometry.Engine.RMThetaStructure
import Lib.Shimura.AbelianScheme.IsogenyFlatness
import Lib.Shimura.ArcExtension
import Lib.Speed
import Mathlib.Algebra.Order.Star.Int
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Valuative-Arc Uniformisations and Spanning Coordinates on Geometric Fibres

Packages fiber pullbacks of `RMConcreteFamily`, extends the complex uniformisation `X.u τ` along
any valuative arc `y : Spec V ⟶ X.U_ab.toScheme` extending `X.ηU τ`, and proves `RMHasSpanningCoords`
(constant global functions and coordinate-spanning `H⁰` on every Noetherian local pullback) for
every geometric fibre `x₀ = specMap χ ≫ y` via Serre's theorem and the `c`-torsion trace.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section FiberHelpers

variable {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  (X : RMConcreteFamily P he hn hr hr1 i ιO C)

/-- Pullback abelian scheme of `X` along a base morphism `t : S ⟶ X.U_ab.toScheme`. -/
abbrev RMConcreteFamily.fiber {S : Scheme} (t : S ⟶ X.U_ab.toScheme) : Over S :=
  (Over.pullback t).obj X.A_U

/-- Canonical projection `(Over.map t).obj (X.fiber t) ⟶ X.A_U`. -/
abbrev RMConcreteFamily.toFamily {S : Scheme} (t : S ⟶ X.U_ab.toScheme) :
    (Over.map t).obj (X.fiber t) ⟶ X.A_U :=
  (Over.mapPullbackAdj t).counit.app X.A_U

/-- Pulled-back theta line bundle on `X.fiber t`. -/
abbrev RMConcreteFamily.fiberBundle {S : Scheme} (t : S ⟶ X.U_ab.toScheme) :
    LineBundle (X.fiber t).left (RMLevelIndex P e (r * r * n)) :=
  X.N_U.pull (X.toFamily t).left

/-- Pulled-back level sections of `X.fiber t`. -/
abbrev RMConcreteFamily.fiberSections {S : Scheme} (t : S ⟶ X.U_ab.toScheme)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) : 𝟙_ (Over S) ⟶ X.fiber t :=
  (isGroupBaseChange_counit (O := 𝓞 F) t).pullSection (X.σ ω)

/-- Base-change morphism between fibers along `b ≫ t = t'`. -/
def RMConcreteFamily.fiberMap {S' S : Scheme} {b : S' ⟶ S} {t' : S' ⟶ X.U_ab.toScheme}
    {t : S ⟶ X.U_ab.toScheme} (h : b ≫ t = t') :
    (Over.map b).obj (X.fiber t') ⟶ X.fiber t :=
  (isGroupBaseChange_counit (O := 𝓞 F) t).pointEquiv.symm
    (Over.homMk (X.toFamily t').left (by simp [h, pullback.condition]))

/-- Rigidity of a field-valued fibre `x₀`: on every pullback to a Noetherian local ring `B`, global
functions on the abelian scheme are constant on fibres and the theta coordinates span `H⁰`. -/
def RMHasSpanningCoords {k : Type} [Field k] (x₀ : Spec (.of k) ⟶ X.U_ab.toScheme) : Prop :=
  ∀ ⦃B : Type⦄ [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (b : Spec (.of B) ⟶ Spec (.of k)),
    HasConstFunctions (X.fiber (b ≫ x₀)).hom ∧
    Submodule.span B (Set.range (coordSection
      (X.embeds.of_isPullback
        (isGroupBaseChange_counit (O := 𝓞 F) (b ≫ x₀)).isPullback).isLinearSystem)) = ⊤

private lemma fiberMap_comp_toFamily {S' S : Scheme} {b : S' ⟶ S} {t' : S' ⟶ X.U_ab.toScheme}
    {t : S ⟶ X.U_ab.toScheme} (h : b ≫ t = t') :
    (X.fiberMap h).left ≫ (X.toFamily t).left = (X.toFamily t').left :=
  congrArg CommaMorphism.left <| (isGroupBaseChange_counit (O := 𝓞 F) t).pointEquiv.apply_symm_apply
    (Over.homMk (U := (Over.map t).obj ((Over.map b).obj (X.fiber t'))) (V := X.A_U)
      (X.toFamily t').left (by simp [h, pullback.condition]))

private lemma fiberBundle_pull {S' S : Scheme} {b : S' ⟶ S} {t' : S' ⟶ X.U_ab.toScheme}
    {t : S ⟶ X.U_ab.toScheme} (h : b ≫ t = t') :
    (X.fiberBundle t).pull (X.fiberMap h).left = X.fiberBundle t' := by
  rw [RMConcreteFamily.fiberBundle, ← LineBundle.pull_comp, fiberMap_comp_toFamily X h]

theorem rmConcreteFamily_fiber_smoothOfRelativeDimension {S : Scheme} (t : S ⟶ X.U_ab.toScheme) :
    SmoothOfRelativeDimension (Module.finrank ℚ F) (X.fiber t).hom :=
  (smoothOfRelativeDimension_isStableUnderBaseChange (Module.finrank ℚ F)).of_isPullback
    (isGroupBaseChange_counit (O := 𝓞 F) t).isPullback X.relDim

theorem rmConcreteFamily_fiberMap_isGroupBaseChange {S' S : Scheme} {b : S' ⟶ S}
    {t' : S' ⟶ X.U_ab.toScheme} {t : S ⟶ X.U_ab.toScheme} (h : b ≫ t = t') :
    IsGroupBaseChange (R := 𝓞 F) b (X.fiberMap h) := by
  rcases h with rfl
  have ht := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t
  have ht' := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (b ≫ t)
  have h_left := fiberMap_comp_toFamily X (rfl : b ≫ t = b ≫ t)
  refine ⟨IsPullback.of_right (by simpa only [h_left] using ht'.isPullback) (X.fiberMap rfl).w ht.isPullback, fun {U} ↦ ?_⟩
  let eIso : (Over.map t).obj ((Over.map b).obj U) ≅ (Over.map (b ≫ t)).obj U := Over.isoMk (Iso.refl _) (by simp)
  have h_eq (u : U ⟶ X.fiber (b ≫ t)) : ht.pointEquiv ((Over.map b).map u ≫ X.fiberMap rfl) = eIso.hom ≫ ht'.pointEquiv u := by
    apply OverMorphism.ext; change u.left ≫ (X.fiberMap rfl).left ≫ (X.toFamily t).left = 𝟙 _ ≫ u.left ≫ (X.toFamily (b ≫ t)).left
    rw [h_left, Category.id_comp]
  exact ⟨fun u v ↦ ht.pointEquiv.injective <| by simp only [h_eq, ht'.pointEquiv.map_add, comp_add, ht.pointEquiv.map_add],
    fun c u ↦ ht.pointEquiv.injective <| by simp only [h_eq, ht'.pointEquiv.map_smul, ModuleObj.comp_smul, ht.pointEquiv.map_smul]⟩

theorem rmConcreteFamily_isIsogeny_nsmul {B : Type} [CommRing B] [IsLocalRing B]
    (t : Spec (.of B) ⟶ X.U_ab.toScheme) {m : ℕ} (hm : m ≠ 0) :
    IsIsogeny (m • 𝟙 (X.fiber t)) := by
  have h_par : (X.fiberBundle t).picClass.ParallelogramLaw := by
    have ht := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t
    simp [Pic.ParallelogramLaw, ↓ht.atPoint_picClass_pull, X.parallelogram _]
  have h_quasi : LocallyQuasiFinite (m • 𝟙 (X.fiber t)).left :=
    locallyQuasiFinite_of_pull_picClass (X.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) t).isPullback)
      (pow_ne_zero 2 hm) (pull_nsmul_eq_sq_smul h_par m)
  have : IsAdditive (m • 𝟙 (X.fiber t)) := isAdditive_of_universal (by simp [comp_nsmul, smul_add])
  exact isIsogeny_of_locallyQuasiFinite (m • 𝟙 (X.fiber t)) h_quasi
    ((inferInstance : IsAbelianScheme (X.fiber t)).nsmul_surjective m hm)

end FiberHelpers

section ArcSpanningHelpers

open Submodule Set IsLocalRing Spec

omit [IsTotallyReal F] in
private lemma mem_map_span_of_periodic {V : Type} [CommRing V] [ValuativeArc V]
    {A : Over (Spec (.of V))} [IsAbelianScheme A] {ι : Type} [Finite ι]
    {L : LineBundle A.left ι} (u : Uniformisation A (RMComplexSpace F))
    {B0 : LatticeForm u.lattice} [IsPosRiemann B0] {χ0 : RMComplexSpace F → ℂ} {θ0 : RMComplexSpace F → ι → ℂ}
    (huL : HasThetaCoords u.lattice (atGeneric u.expMap) L B0 χ0 θ0)
    {n_tors : ℕ} (hn_unit : IsUnit (n_tors : V))
    (h_tors_lift : ∀ a ∈ B0.dualLattice, n_tors • a ∈ u.lattice ∧ ∃ Φ : Module.End V (L.H0 V),
      IsTranslationLift L (u.expMap a) Φ ∧ span V (range (coordSection huL.isLinearSystem)) ∈ Φ.invtSubmodule)
    {c : ℕ} (hc0 : c ≠ 0) (v : RMComplexSpace F → (𝟙_ (Over (Spec (.of V))) ⟶ A))
    (hv_eq : ∀ z, v z = u.expMap ((c : ℂ)⁻¹ • z)) (ω : (L.pull (c • 𝟙 A).left).H0 V)
    (h_per : ∀ l ∈ u.lattice, ∀ (z : RMComplexSpace F) (i : ι), ω.val i (.of ℂ) (atGeneric v (z + l)) = ω.val i (.of ℂ) (atGeneric v z)) :
    ω ∈ Submodule.map (pullSections (RingHom.id V) (by simp [(c • 𝟙 A).w]) rfl :
      L.H0 V →ₗ[V] (L.pull (c • 𝟙 A).left).H0 V) (span V (range (coordSection huL.isLinearSystem))) := by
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
  have h_nonunit (w : span V (range (coordSection huL.isLinearSystem))) (β : V) (h_eq : Λ w = β • ω) :
      ¬IsUnit β := fun hβ ↦ hω ((smul_mem_iff_of_isUnit _ hβ).mp ⟨w, w.prop, h_eq⟩)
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
    (fun j ↦ subset_span ⟨j, rfl⟩) (f := fun _ : Unit ↦ f) (fun _ ↦ hf) () hf0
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

private lemma apply_mem_of_forall_apply_sectionLift_mem {V B : Type} [CommRing V] [CommRing B]
    [IsLocalRing B] [IsLocalRing V] {b : CommRingCat.of V ⟶ CommRingCat.of B}
    {A_V : Over (Spec (.of V))} [AddObj A_V] {A_B : Over (Spec (.of B))} [AddObj A_B]
    {p : A_B.left ⟶ A_V.left} (hp_w : p ≫ A_V.hom = A_B.hom ≫ Spec.map b) (h_cst : HasConstFunctions A_B.hom)
    {ι : Type} {N_V : LineBundle A_V.left ι} {N_B : LineBundle A_B.left ι} (hN_V_par : N_V.picClass.ParallelogramLaw)
    (c : ℕ) (h_lin : (N_V.pow (c ^ 2)).IsLinearSystem) (h_span : span B (range (coordSection (X := A_B) (h_lin.pull p))) = ⊤)
    (Q : (N_V.pull (c • 𝟙 A_V).left).H0 V →ₛₗ[b.hom] (N_B.pull (c • 𝟙 A_B).left).H0 B)
    (hQ : IsSectionLift (N_B.pull (c • 𝟙 A_B).left) (N_V.pull (c • 𝟙 A_V).left) p Q)
    (T : (N_B.pull (c • 𝟙 A_B).left).H0 B →ₗ[B] (N_B.pull (c • 𝟙 A_B).left).H0 B)
    (S : Submodule B ((N_B.pull (c • 𝟙 A_B).left).H0 B)) (hT : ∀ s : (N_V.pull (c • 𝟙 A_V).left).H0 V, T (Q s) ∈ S)
    (s : (N_B.pull (c • 𝟙 A_B).left).H0 B) : T s ∈ S := by
  have h_class : (N_V.pull (c • 𝟙 A_V).left).picClass = (N_V.pow (c ^ 2)).picClass.pull (Over.Hom.left (𝟙 A_V)) := by
    rw [Over.id_left, Pic.pull_id, picClass_pow, ← pull_nsmul_eq_sq_smul hN_V_par c, Pic.pull_picClass]
  obtain ⟨Φ, hΦ⟩ := exists_isSectionLift (𝟙 A_V) h_class
  have hQΦ : IsSectionLift (N_B.pull (c • 𝟙 A_B).left) (N_V.pow (c ^ 2)) (p ≫ Over.Hom.left (𝟙 A_V)) (Q ∘ Φ) := hQ.comp hΦ
  obtain ⟨Θ, hΘ⟩ := exists_isSectionLift (𝟙 A_B) (L := N_B.pull (c • 𝟙 A_B).left) hQΦ.picClass_eq.symm
  obtain ⟨u, hu⟩ := (isSectionLift_pullSections _ hp_w (by simp)).exists_eq_smul h_cst (hΘ.comp hQΦ)
  have h_le : span B (range (coordSection (X := A_B) (h_lin.pull p))) ≤ map Θ (comap T S) :=
    span_le.mpr (range_subset_iff.mpr fun j ↦ mem_of_eq_of_mem (hu (coordSection h_lin j))
      (smul_mem _ _ ⟨Q (Φ (coordSection h_lin j)), hT (Φ (coordSection h_lin j)), rfl⟩))
  obtain ⟨t, ht, h_eq⟩ : Θ s ∈ map Θ (comap T S) := h_le (eq_top_iff'.mp h_span (Θ s))
  rwa [← hΘ.injective h_eq]

end ArcSpanningHelpers

theorem exists_rm_uniformisation_of_arc (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] (ιO : O →+* ℂ) {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {V : Type} [CommRing V] [ValuativeArc V] {τ : HilbertHalfSpace F}
    {y : Spec (.of V) ⟶ X.U_ab.toScheme} (hy : ValuativeArc.genericPt (O := V) ≫ y = X.ηU τ) :
    ∃ uV : Uniformisation (X.fiber y) (RMComplexSpace F),
      uV.lattice = rmLattice P τ ∧
      HasThetaCoords uV.lattice (atGeneric uV.expMap) (X.fiberBundle y)
        (rmAutomorphyForm e (r * r * n) τ) (rmMultiplier e (r * r * n) τ)
        (flip (rmLevelThetaCoord P e n r τ)) ∧
      (∀ z : RMComplexSpace F,
        ValuativeArc.genericPt (O := V) ≫ (uV.expMap z).left =
          ((X.u τ).expMap z).left ≫ (X.fiberMap hy).left) := by
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have hx := rmConcreteFamily_fiberMap_isGroupBaseChange X hy
  let j : (𝟙_ (Over (Spec (.of V))) ⟶ X.fiber y) ≃ₗ[𝓞 F]
      (𝟙_ (Over (Spec (.of ℂ))) ⟶ X.fiber (X.ηU τ)) :=
    LinearEquiv.ofBijective hx.pullSection
      (hx.pointEquiv.symm.bijective.comp bijective_restrict_genericPt)
  have hj_comp (s) : (j s).left ≫ (X.fiberMap hy).left = ValuativeArc.genericPt ≫ s.left :=
    hx.pullSection_comp s
  have h_comp (w : RMComplexSpace F) : atGeneric (j.symm.toAddMonoidHom.comp (X.u τ).expMap) w =
      atGeneric (X.u τ).expMap w ≫ (X.fiberMap hy).left := by
    simpa [atGeneric, ValuativeArc.genericPt_eq (O := ℂ), specMap] using (hj_comp (j.symm ((X.u τ).expMap w))).symm
  have hEmb_y := X.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) y).isPullback
  have hEmb_η := X.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) (X.ηU τ)).isPullback
  refine ⟨{ X.u τ with
    expMap := j.symm.toAddMonoidHom.comp (X.u τ).expMap
    surjective := j.symm.surjective.comp (X.u τ).surjective
    eq_zero_iff := by simp [Uniformisation.eq_zero_iff]
    immersive := fun z ↦ by rw [funext h_comp]; exact (X.u τ).isHolomorphicImmersionAt_of_isPullback hx.isPullback z
    universal := fun {W} _ γ hγ ↦ by
      obtain ⟨q, hq_an, hq_c⟩ := hγ.exists_isHomogeneousCoords hEmb_y.isLinearSystem
      have hq_η : ∀ᶠ w : W in nhds 0, (X.fiberBundle (X.ηU τ)).IsHomogeneousCoords
          (atGeneric (j.toAddMonoidHom.comp γ) w) (q w) := by
        filter_upwards [hq_c] with w hw
        rw [← fiberBundle_pull X hy, LineBundle.IsHomogeneousCoords.pull_iff]
        change (X.fiberBundle y).IsHomogeneousCoords ((j (γ w)).left ≫ (X.fiberMap hy).left) (q w)
        rwa [hj_comp]
      obtain ⟨L, hL⟩ := (X.u τ).universal (j.toAddMonoidHom.comp γ) (.of_isHomogeneousCoords hEmb_η hq_an hq_η fun _ ↦ Over.w _)
      exact ⟨L, fun z ↦ by simp [j, hL]⟩ }, X.u_lattice τ, ?_, fun z ↦ by
        simpa [atGeneric, ValuativeArc.genericPt_eq (O := ℂ), specMap] using h_comp z⟩
  exact { X.u_theta τ with
    isLinearSystem := hEmb_y.isLinearSystem
    hasFieldCoords := fun z ↦ by dsimp only; rw [h_comp, ← LineBundle.IsHomogeneousCoords.pull_iff, fiberBundle_pull X hy]; exact (X.u_theta τ).hasFieldCoords z }

theorem rm_hasSpanningCoords_of_arc (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] (ιO : O →+* ℂ)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    {C : RMLevelClosure P he hn hr hr1 i ιO} (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {V : Type} [CommRing V] [ValuativeArc V] {τ : HilbertHalfSpace F}
    {y : Spec (.of V) ⟶ X.U_ab.toScheme} (hy : ValuativeArc.genericPt (O := V) ≫ y = X.ηU τ)
    {k : Type} [Field k] [IsAlgClosed k] (χ : V →+* k) :
    RMHasSpanningCoords X (specMap χ ≫ y) := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hM0 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  have : IsPosRiemann (rmAutomorphyForm e (r * r * n) τ) := rmAutomorphyForm_isPosRiemann he.2.1 hN0 τ
  obtain ⟨uV, huV_lat, huV_theta, huV_exp⟩ := exists_rm_uniformisation_of_arc P he hn hr hr1 i ιO X hy
  have ht_y := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) y
  have ht_η := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)
  have hN_V : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : V) := by
    simpa using hT.map (Spec.preimage (y ≫ X.U_ab.ι ≫ C.scheme.hom)).hom
  obtain ⟨c_th, hc_th⟩ := exists_rm_isThetaStructure P he hn hr hr1 i ιO hT X y ht_y
  have h_tors_lift : ∀ a ∈ (rmAutomorphyForm e (r * r * n) τ).dualLattice (L := uV.lattice),
      Nat.card (RMLevelIndex P e (r * r * n)) • a ∈ uV.lattice ∧ ∃ Φ : Module.End V ((X.fiberBundle y).H0 V),
        IsTranslationLift (X.fiberBundle y) (uV.expMap a) Φ ∧
        Submodule.span V (Set.range (coordSection huV_theta.isLinearSystem)) ∈ Φ.invtSubmodule := by
    intro a ha
    have ha' : a ∈ rmDualLattice P e (r * r * n) τ := by rwa [huV_lat] at ha
    refine ⟨huV_lat ▸ card_rmLevelIndex_nsmul_mem_rmLattice P he hN0 τ ha', ?_⟩
    obtain ⟨ω, hω_sub⟩ := exists_rmLevelLift_sub_mem P he hN0 τ ha'
    let sω := ht_y.pullSection (X.dualLevelSections ω)
    have hsω : sω = uV.expMap a := by
      apply bijective_restrict_genericPt.injective; apply OverMorphism.ext
      refine ht_y.isPullback.hom_ext ?_ ((Over.w _).trans (Over.w _).symm)
      let ι_lvl := (exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0).choose
      have hdiff : rmLevelLift P e (r ^ i * (r * r * n)) τ (ι_lvl ω) - a ∈ (X.u τ).lattice := by
        rw [X.u_lattice τ, (exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0).choose_spec.1]
        simpa [sub_add_sub_cancel] using add_mem (rmLevelLift_rmLevelIndexMap_sub_mem P e (dvd_mul_left _ _) hM0 τ ω) hω_sub
      have heq : (X.u τ).expMap (rmLevelLift P e (r ^ i * (r * r * n)) τ (ι_lvl ω)) = (X.u τ).expMap a :=
        sub_eq_zero.mp (by rw [← map_sub, ← (X.u τ).eq_zero_iff]; exact hdiff)
      have hσ := X.σ_at (ι_lvl ω) τ
      rw [ht_η.pointEquiv_apply, heq] at hσ
      have hσL := congrArg CommaMorphism.left hσ
      change X.ηU τ ≫ (X.σ (ι_lvl ω)).left = ((X.u τ).expMap a).left ≫ (X.toFamily (X.ηU τ)).left at hσL
      change (ValuativeArc.genericPt ≫ sω.left) ≫ (X.toFamily y).left = (ValuativeArc.genericPt ≫ (uV.expMap a).left) ≫ (X.toFamily y).left
      rw [Category.assoc, ht_y.pullSection_comp, ← Category.assoc, hy,
        show (X.dualLevelSections ω).left = (X.σ (ι_lvl ω)).left from rfl, hσL,
        ← fiberMap_comp_toFamily X hy, ← Category.assoc, ← huV_exp a]
    obtain ⟨Φ, hΦ, hΦ_coord⟩ := hc_th.theta_law 1 ω
    refine ⟨Φ, ?_, Submodule.span_le.mpr fun _ ⟨t, ht⟩ ↦ ?_⟩
    · have h_tr : (((1 : ℤ) • 𝟙 (X.fiber y)) ≫ translation sω).left = (translation (uV.expMap a)).left := by rw [one_zsmul, Category.id_comp, hsω]
      rwa [IsTranslationLift, ← h_tr]
    · subst ht; simp only [SetLike.mem_coe, Submodule.mem_comap, hΦ_coord]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hN_y_par : (X.fiberBundle y).picClass.ParallelogramLaw := by
    simp [Pic.ParallelogramLaw, ↓ht_y.atPoint_picClass_pull, X.parallelogram _]
  intro B _ _ _ b
  obtain ⟨ϕ, rfl⟩ : ∃ ϕ : CommRingCat.of k ⟶ CommRingCat.of B, Spec.map ϕ = b := Spec.map_surjective b
  have h_bx₀ := rmConcreteFamily_fiberMap_isGroupBaseChange X (rfl : Spec.map ϕ ≫ specMap χ ≫ y = Spec.map ϕ ≫ specMap χ ≫ y)
  have h_by_eq : Spec.map (CommRingCat.ofHom χ ≫ ϕ) ≫ y = Spec.map ϕ ≫ specMap χ ≫ y := by rw [Spec.map_comp_assoc]
  have hx := rmConcreteFamily_fiberMap_isGroupBaseChange X h_by_eq
  have h_cst : HasConstFunctions (X.fiber (Spec.map ϕ ≫ specMap χ ≫ y)).hom :=
    hasConstFunctions_of_isPullback (Over.w (AddMonObj.zero (X := X.fiber (specMap χ ≫ y)))) h_bx₀.isPullback
  obtain ⟨m, h_serre⟩ := (eventually_span_coordSection (X.fiber (Spec.map ϕ ≫ specMap χ ≫ y))
    (X.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) (specMap χ ≫ y)).isPullback) h_bx₀.isPullback).exists_forall_of_atTop
  obtain ⟨c, hmc, hc⟩ : ∃ c > m, (c : k) ≠ 0 := by
    by_cases h_succ : ((m + 1 : ℕ) : k) = 0
    · exact ⟨(m + 1).succ, Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_succ_self _), by rw [Nat.cast_succ, h_succ, zero_add]; exact one_ne_zero⟩
    · exact ⟨m + 1, Nat.lt_succ_self m, h_succ⟩
  have h_pow_eq : ((X.fiberBundle (specMap χ ≫ y)).pull (X.fiberMap rfl).left).pow (c ^ 2) =
      ((X.fiberBundle y).pow (c ^ 2)).pull (X.fiberMap h_by_eq).left := by
    rw [fiberBundle_pull X rfl, ← fiberBundle_pull X h_by_eq, LineBundle.pow, LineBundle.pow, LineBundle.pull_pi]
  have h_span : Submodule.span B (Set.range (coordSection (X := X.fiber (Spec.map ϕ ≫ specMap χ ≫ y))
      ((huV_theta.pow (c ^ 2)).isLinearSystem.pull (X.fiberMap h_by_eq).left))) = ⊤ := by
    have : ∀ {L : LineBundle (X.fiber (Spec.map ϕ ≫ specMap χ ≫ y)).left (Fin (c ^ 2) → RMLevelIndex P e (r * r * n))}
        (hL : ((X.fiberBundle (specMap χ ≫ y)).pull (X.fiberMap rfl).left).pow (c ^ 2) = L)
        (h : L.IsLinearSystem), Submodule.span B (Set.range (coordSection h)) = ⊤ := by
      rintro _ rfl h; exact h_serre (c ^ 2) (by nlinarith) h
    exact this h_pow_eq _
  have hc_unit : IsUnit (c : B) := by simpa using hc.isUnit.map ϕ.hom
  have hc0 : c ≠ 0 := hmc.ne_zero
  let A_B := X.fiber (Spec.map ϕ ≫ specMap χ ≫ y)
  let N_B := X.fiberBundle (Spec.map ϕ ≫ specMap χ ≫ y)
  let M_y := (X.fiberBundle y).pull (c • 𝟙 (X.fiber y)).left
  let M_B := N_B.pull (c • 𝟙 A_B).left
  let Λ_B : N_B.H0 B →ₗ[B] M_B.H0 B := pullSections (.id B) (by simp; exact Over.w _) (refl M_B)
  let S_B : Submodule B (M_B.H0 B) := Submodule.map Λ_B (Submodule.span B (Set.range (coordSection
    (X.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) (Spec.map ϕ ≫ specMap χ ≫ y)).isPullback).isLinearSystem)))
  have hM_pull : M_B = M_y.pull (X.fiberMap h_by_eq).left := by
    dsimp only [M_B, N_B, M_y]; rw [← fiberBundle_pull X h_by_eq, ← LineBundle.pull_comp, hx.nsmul_id_comp, LineBundle.pull_comp]
  let Q : M_y.H0 V →ₛₗ[(CommRingCat.ofHom χ ≫ ϕ).hom] M_B.H0 B := pullSections _ (X.fiberMap h_by_eq).w hM_pull
  let Tors := {z : 𝟙_ (Over (Spec (.of V))) ⟶ X.fiber y // c • z = 0}
  have h_card : Nat.card Tors = c ^ (Module.finrank ℂ (RMComplexSpace F) * 2) := uV.card_torsion hc0
  obtain ⟨G⟩ : Nonempty (Fin (Nat.card Tors) ≃ Tors) := ⟨(Nat.equivFinOfCardPos (h_card.trans_ne (pow_ne_zero _ hc0))).symm⟩
  have htrV (j : Fin (Nat.card Tors)) : translation (G j).val ≫ (c • 𝟙 (X.fiber y)) = c • 𝟙 (X.fiber y) := by
    rw [comp_nsmul, Category.comp_id, translation, smul_add, ← comp_nsmul, (G j).prop, AddMonObj.comp_zero, add_zero]
  have htrB (j : Fin (Nat.card Tors)) : translation (hx.pullSection (G j).val) ≫ (c • 𝟙 A_B) = c • 𝟙 A_B := by
    rw [comp_nsmul, Category.comp_id, translation, smul_add, ← comp_nsmul, ← map_nsmul, (G j).prop, map_zero, AddMonObj.comp_zero, add_zero]
  have h_transl_V (j : Fin (Nat.card Tors)) : M_y = M_y.pull (translation (G j).val).left := by
    dsimp only [M_y]; rw [← LineBundle.pull_comp (K := X.fiberBundle y), ← Over.comp_left, htrV j]
  have h_transl_B (j : Fin (Nat.card Tors)) : M_B = M_B.pull (translation (hx.pullSection (G j).val)).left := by
    dsimp only [M_B]; rw [← LineBundle.pull_comp (K := N_B), ← Over.comp_left, htrB j]
  let trace_V : M_y.H0 V →ₗ[V] M_y.H0 V := ∑ j, pullSections (.id V) (by simp; exact Over.w _) (h_transl_V j)
  let trace_B : M_B.H0 B →ₗ[B] M_B.H0 B := ∑ j, pullSections (.id B) (by simp; exact Over.w _) (h_transl_B j)
  have h_trace (s : M_y.H0 V) : trace_V s ∈
      Submodule.map (pullSections (.id V) (by simp; exact Over.w _) rfl)
        (Submodule.span V (Set.range (coordSection huV_theta.isLinearSystem))) := by
    refine mem_map_span_of_periodic uV huV_theta hN_V h_tors_lift hc0 (fun z ↦ uV.expMap ((c : ℂ)⁻¹ • z)) (fun _ ↦ rfl) _ fun l hl z i_c ↦ ?_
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
    change (c • 𝟙 A_B).left ≫ (X.toFamily (Spec.map ϕ ≫ specMap χ ≫ y)).left =
      (X.fiberMap h_by_eq).left ≫ (c • 𝟙 (X.fiber y)).left ≫ (X.toFamily y).left
    rw [← fiberMap_comp_toFamily X h_by_eq, reassoc_of% (hx.nsmul_id_comp c)]
  have h_comm (s : M_y.H0 V) : trace_B (Q s) = Q (trace_V s) := by ext; simp [Q, trace_V, trace_B, hx.translation_comp]
  refine ⟨h_cst, Submodule.eq_top_iff'.mpr fun σ ↦ ?_⟩
  obtain ⟨w, hw, hws⟩ : trace_B (Λ_B σ) ∈ S_B :=
    apply_mem_of_forall_apply_sectionLift_mem (X.fiberMap h_by_eq).w h_cst hN_y_par c
      (huV_theta.pow (c ^ 2)).isLinearSystem h_span Q (isSectionLift_pullSections _ (X.fiberMap h_by_eq).w hM_pull)
      trace_B S_B (fun s ↦ by rw [h_comm s]; exact hQS (h_trace s)) (Λ_B σ)
  have : IsIsogeny (c • 𝟙 A_B) := rmConcreteFamily_isIsogeny_nsmul X _ hc0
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

end Lib.HilbertModularForms.Geometry.Engine
