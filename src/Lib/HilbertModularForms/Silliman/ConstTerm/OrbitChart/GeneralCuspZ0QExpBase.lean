module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspJoin
public import Lib.HilbertModularForms.Silliman.ConstTerm.PiProductAffineHolomorphic
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitBaseClosure
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Base Projections, Closed Product Immersion, and Analytic Vanishing on `Z0JoinGlob`

1. `joinToBase : Z0JoinGlob ⟶ orbitBaseClosure` (`IsProper`, `IsDominant`).
2. `joinToC0 : Z0JoinGlob ⟶ M.C0_aug c_q` (`IsProper`, `IsDominant`).
3. `joinToProd` (`IsClosedImmersion` into `orbitBaseClosure ×_{Spec OGlob} C0_aug c_q`).
4. `fracIdealSup` (`A ≤ fracIdealSup A B`, `B ≤ fracIdealSup A B`) and
   `analytic_zero_on_ball_implies_vanish`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsLocalRing Limits NumberField
  Over TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  New New.PointFn New.Variety
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section JoinProjections

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma exists_joinToBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) :
    ∃ π : (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme ⟶ (orbitBaseClosure M 𝔫 c₀).scheme,
      (∀ k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
        π ≫ (orbitBaseClosure M 𝔫 c₀).proj k = (Z0JoinGlob M 𝔫 c₀ c_q g_q).proj (.inl k)) ∧
      ∀ τ : HilbertHalfSpace F,
        (Z0JoinGlob M 𝔫 c₀ c_q g_q).point τ ≫ π = (orbitBaseClosure M 𝔫 c₀).point (g_q • τ) :=
  (orbitBaseClosure M 𝔫 c₀).exists_lift (fun τ ↦ g_q • τ)
    (fun k ↦ (Z0JoinGlob M 𝔫 c₀ c_q g_q).proj (.inl k))
    fun τ k ↦ by
      apply Over.OverMorphism.ext
      change ((Z0JoinGlob M 𝔫 c₀ c_q g_q).point τ ≫
          (Z0JoinGlob M 𝔫 c₀ c_q g_q).proj (.inl k)).left =
        (orbitBasePts M 𝔫 c₀ k (g_q • τ)).left
      rw [ReducedClosure.point_comp_proj]
      dsimp only [joinZ0Pts, orbitBasePts, joinClass, joinMat]
      rw [← gl2_mul_smul]

/-- Base-block projection `Z0JoinGlob ⟶ orbitBaseClosure` (shifted by `g_q` on complex points). -/
def joinToBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) :
    (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme ⟶ (orbitBaseClosure M 𝔫 c₀).scheme :=
  (exists_joinToBase M 𝔫 c₀ c_q g_q).choose

theorem joinToBase_proj (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    joinToBase M 𝔫 c₀ c_q g_q ≫ (orbitBaseClosure M 𝔫 c₀).proj k =
      (Z0JoinGlob M 𝔫 c₀ c_q g_q).proj (.inl k) :=
  (exists_joinToBase M 𝔫 c₀ c_q g_q).choose_spec.1 k

theorem joinToBase_point (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) (τ : HilbertHalfSpace F) :
    (Z0JoinGlob M 𝔫 c₀ c_q g_q).point τ ≫ joinToBase M 𝔫 c₀ c_q g_q =
      (orbitBaseClosure M 𝔫 c₀).point (g_q • τ) :=
  (exists_joinToBase M 𝔫 c₀ c_q g_q).choose_spec.2 τ

/-- Second-block projection `Z0JoinGlob ⟶ (M.C0_aug c_q).scheme`. -/
def joinToC0 (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) :
    (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme ⟶ (M.C0_aug c_q).scheme :=
  (Z0JoinGlob M 𝔫 c₀ c_q g_q).proj (.inr ())

theorem joinToC0_point (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) (τ : HilbertHalfSpace F) :
    (Z0JoinGlob M 𝔫 c₀ c_q g_q).point τ ≫ joinToC0 M 𝔫 c₀ c_q g_q =
      (M.C0_aug c_q).point τ := by
  apply Over.OverMorphism.ext
  change ((Z0JoinGlob M 𝔫 c₀ c_q g_q).point τ ≫
      (Z0JoinGlob M 𝔫 c₀ c_q g_q).proj (.inr ())).left = ((M.C0_aug c_q).point τ).left
  rw [ReducedClosure.point_comp_proj]
  dsimp only [joinZ0Pts, joinClass, joinMat]; rw [one_smul]

theorem isProper_joinToBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) :
    IsProper (joinToBase M 𝔫 c₀ c_q g_q).left := by
  have : IsProper (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.hom := isProper_Z0JoinGlob M 𝔫 c₀ c_q g_q
  let _ : Finite (OrbitG0 M 𝔫 c₀) := inferInstance
  let _ : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  have : IsProper (orbitBaseClosure M 𝔫 c₀).scheme.hom :=
    isProper_reducedClosure_of_factors (fun _ ↦ isProper_rmAugNullClosure _) _ _
  have : IsProper ((joinToBase M 𝔫 c₀ c_q g_q).left ≫ (orbitBaseClosure M 𝔫 c₀).scheme.hom) := by
    rwa [Over.w]
  exact IsProper.of_comp _ (orbitBaseClosure M 𝔫 c₀).scheme.hom

theorem isDominant_joinToBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) :
    IsDominant (joinToBase M 𝔫 c₀ c_q g_q).left := by
  refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset (closure_mono ?_)
    (orbitBaseClosure M 𝔫 c₀).isSeparatingFamily.2.closure_range)⟩
  rintro _ ⟨τ, rfl⟩
  let pt : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  refine ⟨((Z0JoinGlob M 𝔫 c₀ c_q g_q).point (g_q⁻¹ • τ)).left pt, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, joinToBase_point, ← gl2_mul_smul, mul_inv_cancel, one_smul]

theorem isProper_joinToC0 (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) :
    IsProper (joinToC0 M 𝔫 c₀ c_q g_q).left := by
  have : IsProper (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.hom := isProper_Z0JoinGlob M 𝔫 c₀ c_q g_q
  have : IsProper (M.C0_aug c_q).scheme.hom := isProper_rmAugNullClosure _
  have : IsProper ((joinToC0 M 𝔫 c₀ c_q g_q).left ≫ (M.C0_aug c_q).scheme.hom) := by
    rwa [Over.w]
  exact IsProper.of_comp _ (M.C0_aug c_q).scheme.hom

theorem isDominant_joinToC0 (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) :
    IsDominant (joinToC0 M 𝔫 c₀ c_q g_q).left := by
  refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset (closure_mono ?_)
    (M.C0_aug c_q).isSeparatingFamily.2.closure_range)⟩
  rintro _ ⟨τ, rfl⟩
  let pt : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  exact ⟨((Z0JoinGlob M 𝔫 c₀ c_q g_q).point τ).left pt, by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, joinToC0_point]⟩

/-- Diagonal morphism `Z0JoinGlob ⟶ orbitBaseScheme ×_{Spec OGlob} C0_aug c_q`. -/
def joinToProd (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) :
    (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.left ⟶
      pullback (orbitBaseClosure M 𝔫 c₀).scheme.hom (M.C0_aug c_q).scheme.hom :=
  pullback.lift (joinToBase M 𝔫 c₀ c_q g_q).left (joinToC0 M 𝔫 c₀ c_q g_q).left
    (by rw [Over.w, Over.w])

theorem isClosedImmersion_joinToProd (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) :
    IsClosedImmersion (joinToProd M 𝔫 c₀ c_q g_q) := by
  let _ : Finite (OrbitG0 M 𝔫 c₀) := inferInstance
  let _ : Fintype (JoinIdx M 𝔫 c₀) := Fintype.ofFinite _
  let A_over := ∏ᶜ orbitBaseTarget M 𝔫 c₀
  let B₁ := (orbitBaseClosure M 𝔫 c₀).scheme
  let B₂ := (M.C0_aug c_q).scheme
  let P_all := pullback A_over.hom B₂.hom
  let incl₁ := (orbitBaseClosure M 𝔫 c₀).incl.left
  let m : pullback B₁.hom B₂.hom ⟶ P_all :=
    pullback.map B₁.hom B₂.hom A_over.hom B₂.hom incl₁ (𝟙 B₂.left) (𝟙 _)
      (by rw [Category.comp_id]; exact (Over.w (orbitBaseClosure M 𝔫 c₀).incl).symm) (by simp)
  have hpb_m : IsPullback m (pullback.fst B₁.hom B₂.hom) (pullback.fst A_over.hom B₂.hom) incl₁ := by
    have hcomm : m ≫ pullback.fst A_over.hom B₂.hom = pullback.fst B₁.hom B₂.hom ≫ incl₁ := by
      dsimp only [m]; rw [pullback.lift_fst]
    have houter : IsPullback (m ≫ pullback.snd A_over.hom B₂.hom) (pullback.fst B₁.hom B₂.hom)
        B₂.hom (incl₁ ≫ A_over.hom) := by
      have hm_snd : m ≫ pullback.snd A_over.hom B₂.hom = pullback.snd B₁.hom B₂.hom := by
        dsimp only [m]; rw [pullback.lift_snd, Category.comp_id]
      rw [hm_snd, Over.w (orbitBaseClosure M 𝔫 c₀).incl]
      exact (IsPullback.of_hasPullback B₁.hom B₂.hom).flip
    exact IsPullback.of_right houter hcomm (IsPullback.of_hasPullback A_over.hom B₂.hom).flip
  have hm_closed : IsClosedImmersion m := MorphismProperty.of_isPullback hpb_m.flip inferInstance
  let π_inl (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) : A_over ⟶ joinZ0Target M 𝔫 c₀ c_q (.inl k) :=
    Pi.π (orbitBaseTarget M 𝔫 c₀) k
  let π_inr : B₂ ⟶ joinZ0Target M 𝔫 c₀ c_q (.inr ()) := 𝟙 B₂
  let π_base : ∏ᶜ (joinZ0Target M 𝔫 c₀ c_q) ⟶ A_over :=
    Pi.lift fun k ↦ Pi.π (joinZ0Target M 𝔫 c₀ c_q) (.inl k)
  let e_hom_map : ∀ i : JoinIdx M 𝔫 c₀,
      Over.mk (pullback.fst A_over.hom B₂.hom ≫ A_over.hom) ⟶ joinZ0Target M 𝔫 c₀ c_q i
    | .inl k => Over.homMk (pullback.fst A_over.hom B₂.hom) rfl ≫ π_inl k
    | .inr () => Over.homMk (pullback.snd A_over.hom B₂.hom) pullback.condition.symm ≫ π_inr
  let e_pi_over : Over.mk (pullback.fst A_over.hom B₂.hom ≫ A_over.hom) ≅
      ∏ᶜ (joinZ0Target M 𝔫 c₀ c_q) :=
    { hom := Pi.lift e_hom_map
      inv := Over.homMk (pullback.lift π_base.left (Pi.π (joinZ0Target M 𝔫 c₀ c_q) (.inr ())).left
        ((Over.w π_base).trans (Over.w (Pi.π (joinZ0Target M 𝔫 c₀ c_q) (.inr ()))).symm)) (by
          change pullback.lift _ _ _ ≫ (pullback.fst A_over.hom B₂.hom ≫ A_over.hom) = _
          rw [← Category.assoc]; erw [pullback.lift_fst]; exact Over.w π_base)
      hom_inv_id := by
        apply Over.OverMorphism.ext; apply pullback.hom_ext
        · simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
          erw [pullback.lift_fst]; rw [← Over.comp_left]
          have hL : Pi.lift e_hom_map ≫ π_base = Over.homMk (pullback.fst A_over.hom B₂.hom) (rfl : _) := by
            apply Pi.hom_ext; intro k
            have hk₁ : π_base ≫ Pi.π (orbitBaseTarget M 𝔫 c₀) k = Pi.π (joinZ0Target M 𝔫 c₀ c_q) (.inl k) := by
              dsimp only [π_base]; exact limit.lift_π _ _
            have hk₂ : Pi.lift e_hom_map ≫ Pi.π (joinZ0Target M 𝔫 c₀ c_q) (.inl k) = e_hom_map (.inl k) :=
              limit.lift_π _ _
            exact (Category.assoc _ _ _).trans ((congrArg (Pi.lift e_hom_map ≫ ·) hk₁).trans hk₂)
          exact congrArg Over.Hom.left hL
        · simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
          erw [pullback.lift_snd]; erw [← Over.comp_left]
          have hR : Pi.lift e_hom_map ≫ Pi.π (joinZ0Target M 𝔫 c₀ c_q) (.inr ()) = e_hom_map (.inr ()) :=
            limit.lift_π _ _
          exact (congrArg Over.Hom.left hR).trans (Category.comp_id _)
      inv_hom_id := by
        apply Pi.hom_ext; intro i; apply Over.OverMorphism.ext
        cases i with
        | inl k =>
          change (_ ≫ (Pi.lift e_hom_map ≫ Pi.π (joinZ0Target M 𝔫 c₀ c_q) (.inl k))).left = _
          rw [show Pi.lift e_hom_map ≫ Pi.π (joinZ0Target M 𝔫 c₀ c_q) (.inl k) = e_hom_map (.inl k) from limit.lift_π _ _]
          dsimp only [e_hom_map]
          rw [Over.comp_left, Over.comp_left]
          erw [← Category.assoc, pullback.lift_fst]
          rw [← Over.comp_left]
          dsimp only [π_base, π_inl]; exact congrArg Over.Hom.left (limit.lift_π _ _)
        | inr _ =>
          change (_ ≫ (Pi.lift e_hom_map ≫ Pi.π (joinZ0Target M 𝔫 c₀ c_q) (.inr ()))).left = _
          rw [show Pi.lift e_hom_map ≫ Pi.π (joinZ0Target M 𝔫 c₀ c_q) (.inr ()) = e_hom_map (.inr ()) from limit.lift_π _ _,
            Over.comp_left, show (e_hom_map (.inr ())).left = pullback.snd A_over.hom B₂.hom from Category.comp_id _]
          exact pullback.lift_snd _ _ _ }
  let g_prod : pullback B₁.hom B₂.hom ⟶ (∏ᶜ joinZ0Target M 𝔫 c₀ c_q).left := m ≫ e_pi_over.hom.left
  have hg_closed : IsClosedImmersion g_prod := by
    let _ : IsClosedImmersion m := hm_closed
    let _ : IsIso e_pi_over.hom.left :=
      ⟨⟨e_pi_over.inv.left, congrArg Over.Hom.left e_pi_over.hom_inv_id, congrArg Over.Hom.left e_pi_over.inv_hom_id⟩⟩
    let _ : IsClosedImmersion e_pi_over.hom.left := inferInstance
    exact IsClosedImmersion.comp m e_pi_over.hom.left
  have hcomp : joinToProd M 𝔫 c₀ c_q g_q ≫ g_prod = (Z0JoinGlob M 𝔫 c₀ c_q g_q).incl.left := by
    have h_over : (Over.homMk (joinToProd M 𝔫 c₀ c_q g_q ≫ g_prod) (by
        change (joinToProd M 𝔫 c₀ c_q g_q ≫ m ≫ e_pi_over.hom.left) ≫ (∏ᶜ joinZ0Target M 𝔫 c₀ c_q).hom = _
        rw [Category.assoc, Category.assoc, e_pi_over.hom.w]
        change joinToProd M 𝔫 c₀ c_q g_q ≫ (m ≫ pullback.fst A_over.hom B₂.hom ≫ A_over.hom) = _
        rw [show m ≫ pullback.fst A_over.hom B₂.hom ≫ A_over.hom = (pullback.fst B₁.hom B₂.hom ≫ incl₁) ≫ A_over.hom from
            by simp only [m, pullback.lift_fst_assoc],
          Category.assoc, Over.w (orbitBaseClosure M 𝔫 c₀).incl, ← Category.assoc, joinToProd, pullback.lift_fst, Over.w]) :
        (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme ⟶ ∏ᶜ (joinZ0Target M 𝔫 c₀ c_q)) = (Z0JoinGlob M 𝔫 c₀ c_q g_q).incl := by
      apply Pi.hom_ext; intro i; apply Over.OverMorphism.ext
      cases i with
      | inl k =>
        change (joinToProd M 𝔫 c₀ c_q g_q ≫ m ≫ (e_pi_over.hom ≫ Pi.π _ (.inl k)).left) = ((Z0JoinGlob M 𝔫 c₀ c_q g_q).proj (.inl k)).left
        have hπ : e_pi_over.hom ≫ Pi.π (joinZ0Target M 𝔫 c₀ c_q) (.inl k) = e_hom_map (.inl k) := by dsimp only [e_pi_over]; simp
        rw [hπ]; dsimp only [e_hom_map]; rw [Over.comp_left]
        have hm1 : m ≫ pullback.fst A_over.hom B₂.hom = pullback.fst B₁.hom B₂.hom ≫ incl₁ := by dsimp only [m]; rw [pullback.lift_fst]
        simp only [Over.homMk_left]
        rw [← Category.assoc m, hm1, Category.assoc, ← Category.assoc, joinToProd,
          pullback.lift_fst, ← Over.comp_left, ← joinToBase_proj M 𝔫 c₀ c_q g_q k, Over.comp_left]; rfl
      | inr _ =>
        change (joinToProd M 𝔫 c₀ c_q g_q ≫ m ≫ (e_pi_over.hom ≫ Pi.π (joinZ0Target M 𝔫 c₀ c_q) (.inr ())).left) =
          ((Z0JoinGlob M 𝔫 c₀ c_q g_q).proj (.inr ())).left
        have hπ : e_pi_over.hom ≫ Pi.π (joinZ0Target M 𝔫 c₀ c_q) (.inr ()) = e_hom_map (.inr ()) := by
          dsimp only [e_pi_over]; simp
        rw [hπ]
        have he_inr : (e_hom_map (.inr ())).left = pullback.snd A_over.hom B₂.hom :=
          Category.comp_id _
        have hm2 : m ≫ (e_hom_map (.inr ())).left = pullback.snd B₁.hom B₂.hom := by
          erw [he_inr]; dsimp only [m]; exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
        rw [hm2, joinToProd]; erw [pullback.lift_snd]; rfl
    exact congrArg Over.Hom.left h_over
  have : Mono g_prod := inferInstance
  have hpb : IsPullback (joinToProd M 𝔫 c₀ c_q g_q) (𝟙 _) g_prod (Z0JoinGlob M 𝔫 c₀ c_q g_q).incl.left :=
    IsPullback.mk ⟨by rw [Category.id_comp, hcomp]⟩ ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.snd)
      (fun s ↦ (cancel_mono g_prod).mp (by rw [Category.assoc, hcomp, ← s.condition]))
      (fun _ ↦ Category.comp_id _) (fun _ _ _ hm₂ ↦ by rwa [Category.comp_id] at hm₂)⟩
  exact MorphismProperty.of_isPullback hpb.flip inferInstance

end JoinProjections

section Helpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Any regular section on an affine open of an integral holomorphic family vanishing on a
non-empty open neighborhood in `halfSpaceSet F` is identically zero. -/
theorem analytic_zero_on_ball_implies_vanish {Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Z]
    {pt : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ Z)}
    (hhol : ∀ z₀ ∈ halfSpaceSet F,
      HolomorphicAt (fun z : InfinitePlace F → ℂ ↦ pt (fun w ↦ UpperHalfPlane.ofComplex (z w))) z₀)
    (hsep : IsSeparatingFamily pt) {W : Z.Opens} (hW_aff : IsAffineOpen W) (x : Γ(Z, W))
    {τ_wit : HilbertHalfSpace F}
    (hev : ∀ᶠ z in 𝓝 (fun w ↦ (τ_wit w : ℂ)),
      ∃ _h : LandsIn (pt (fun w ↦ UpperHalfPlane.ofComplex (z w))) W,
        ofSection x (.of ℂ) (pt (fun w ↦ UpperHalfPlane.ofComplex (z w))) = 0) :
    x = 0 := by
  by_contra hx0
  let U : Z.Opens := Z.basicOpen x
  have hU_ne : (U : Set Z).Nonempty := by
    obtain ⟨z_ex, hl_ex, -⟩ := hev.exists
    let _ : Nonempty W := ⟨⟨(pt (fun w ↦ UpperHalfPlane.ofComplex (z_ex w)))
      (IsLocalRing.closedPoint ℂ), hl_ex trivial⟩⟩
    have hgen : genericPoint Z ∈ W := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W
    let _ : Algebra Γ(Z, W) Z.functionField := (Z.germToFunctionField W).hom.toAlgebra
    have : IsFractionRing Γ(Z, W) Z.functionField :=
      functionField_isFractionRing_of_isAffineOpen Z W hW_aff
    have hne : (Z.germToFunctionField W).hom x ≠ 0 :=
      fun h0 ↦ hx0 (IsFractionRing.injective Γ(Z, W) Z.functionField (h0.trans (map_zero _).symm))
    refine ⟨genericPoint Z, ?_⟩
    change genericPoint Z ∈ Z.basicOpen x
    rw [Scheme.mem_basicOpen Z x (genericPoint Z) hgen]
    exact isUnit_iff_ne_zero.mpr hne
  let Zclosed : Set Z := (U : Set Z)ᶜ
  have hZ_closed : IsClosed Zclosed := U.isOpen.isClosed_compl
  have hZ_ne : Zclosed ≠ Set.univ := fun h ↦ by
    obtain ⟨u, hu⟩ := hU_ne; have : u ∈ Zclosed := h ▸ trivial; exact this hu
  let S_pre : Set (InfinitePlace F → ℂ) :=
    {z ∈ halfSpaceSet F | pt (fun w ↦ UpperHalfPlane.ofComplex (z w)) (IsLocalRing.closedPoint ℂ) ∈ Zclosed}
  let S : Set (InfinitePlace F → ℂ) := interior S_pre
  have hS_sub_half : S ⊆ halfSpaceSet F := interior_subset.trans fun _ hz ↦ hz.1
  have hS_ne : S.Nonempty := by
    let z₀ : InfinitePlace F → ℂ := fun w ↦ (τ_wit w : ℂ)
    have hz₀_mem : z₀ ∈ halfSpaceSet F := fun w ↦ (τ_wit w).im_pos
    have hev' : ∀ᶠ z in 𝓝 z₀, z ∈ S_pre := by
      filter_upwards [hev, isOpen_halfSpaceSet.mem_nhds hz₀_mem] with z ⟨hl, hzero⟩ hz_half
      refine ⟨hz_half, fun hmemU ↦ ?_⟩
      let f := pt (fun w ↦ UpperHalfPlane.ofComplex (z w))
      change f (IsLocalRing.closedPoint ℂ) ∈ Z.basicOpen x at hmemU
      have h_pre : IsLocalRing.closedPoint ℂ ∈ (Spec (.of ℂ)).basicOpen (f.app W x) := by
        rwa [← Scheme.Hom.preimage_basicOpen]
      have h_of : (evalSection f hl) x = 0 := (ofSection_eq hl x).symm.trans hzero
      have h0_app : f.appLE W ⊤ hl x = 0 := by
        have h1 := congrArg (Scheme.ΓSpecIso (.of ℂ)).inv h_of
        simpa [evalSection] using h1
      have htop : f ⁻¹ᵁ W = ⊤ := eq_top_iff.mpr fun _ _ ↦ hl trivial
      have h0_res : (Spec (.of ℂ)).presheaf.map (eqToHom htop.symm).op (f.app W x) = 0 := h0_app
      have h0_fapp : f.app W x = 0 := by
        have h2 := congrArg ((Spec (.of ℂ)).presheaf.map (eqToHom htop).op) h0_res
        simpa using h2
      rw [h0_fapp, Scheme.basicOpen_zero] at h_pre
      exact h_pre
    exact ⟨z₀, mem_interior_iff_mem_nhds.mpr hev'⟩
  have hS_closed_in : closure S ∩ halfSpaceSet F ⊆ S := by
    intro z₀ ⟨hz₀_cl, hz₀_half⟩
    obtain ⟨V, hV_aff, hV_lands⟩ :=
      exists_isAffineOpen_landsIn (pt (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)))
    have hV_near : ∀ᶠ z in 𝓝 z₀,
        LandsIn (pt (fun w ↦ UpperHalfPlane.ofComplex (z w))) V :=
      ((hhol z₀ hz₀_half) (isRegularOn_ofSection (0 : Γ(Z, V))) hV_lands).1
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.mem_nhds_iff.mp (hV_near.and (isOpen_halfSpaceSet.mem_nhds hz₀_half))
    let B : Set (InfinitePlace F → ℂ) := Metric.ball z₀ r
    have hB_conn : IsPreconnected B := (convex_ball z₀ r).isPreconnected
    obtain ⟨z₁, hz₁_S, hz₁_cl⟩ := Metric.mem_closure_iff.mp hz₀_cl r hr_pos
    have hz₁_B : z₁ ∈ B := by simpa [B, Metric.mem_ball, dist_comm] using hz₁_cl
    let C : Set (PrimeSpectrum Γ(Z, V)) := hV_aff.fromSpec ⁻¹' Zclosed
    obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal C).mp (hZ_closed.preimage hV_aff.fromSpec.continuous)
    have hI_iff : ∀ {z : InfinitePlace F → ℂ} (hzV : LandsIn (pt (fun w ↦ UpperHalfPlane.ofComplex (z w))) V),
        pt (fun w ↦ UpperHalfPlane.ofComplex (z w)) (IsLocalRing.closedPoint ℂ) ∈ Zclosed ↔
          ∀ g ∈ I, ofSection g (.of ℂ) (pt (fun w ↦ UpperHalfPlane.ofComplex (z w))) = 0 := by
      intro z hzV
      let f := pt (fun w ↦ UpperHalfPlane.ofComplex (z w))
      have hfac : Spec.map (evalSection f hzV) ≫ hV_aff.fromSpec = f := by
        dsimp only [evalSection]
        rw [Spec.map_comp, Category.assoc,
          hV_aff.SpecMap_appLE_fromSpec f (isAffineOpen_top (Spec (.of ℂ))) hzV, ← Category.assoc,
          IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp,
          Iso.inv_hom_id, Spec.map_id, Category.id_comp]
      have hpt_eq : f (IsLocalRing.closedPoint ℂ) =
          hV_aff.fromSpec (Spec.map (evalSection f hzV) (IsLocalRing.closedPoint ℂ)) :=
        congrArg (fun k : Spec (.of ℂ) ⟶ Z ↦ k (IsLocalRing.closedPoint ℂ)) hfac.symm
      let p : PrimeSpectrum Γ(Z, V) := Spec.map (evalSection f hzV) (IsLocalRing.closedPoint ℂ)
      have hmem_iff : f (IsLocalRing.closedPoint ℂ) ∈ Zclosed ↔
          p ∈ PrimeSpectrum.zeroLocus (I : Set Γ(Z, V)) := by
        have h1 : f (IsLocalRing.closedPoint ℂ) ∈ Zclosed ↔
            Spec.map (evalSection f hzV) (IsLocalRing.closedPoint ℂ) ∈ C := by rw [hpt_eq]; rfl
        rwa [hI] at h1
      rw [hmem_iff, PrimeSpectrum.mem_zeroLocus]
      refine ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
      · have hker : (evalSection f hzV).hom g ∈ (IsLocalRing.closedPoint ℂ).asIdeal := h hg
        rw [show (IsLocalRing.closedPoint ℂ).asIdeal = ⊥ from IsLocalRing.maximalIdeal_eq_bot,
          Ideal.mem_bot] at hker
        exact (ofSection_eq hzV g).trans hker
      · change (evalSection f hzV).hom g ∈ (IsLocalRing.closedPoint ℂ).asIdeal
        rw [show (IsLocalRing.closedPoint ℂ).asIdeal = ⊥ from IsLocalRing.maximalIdeal_eq_bot,
          Ideal.mem_bot]
        exact (ofSection_eq hzV g).symm.trans (h g hg)
    have hB_mem : ∀ z ∈ B, z ∈ S_pre := fun z hzB ↦ by
      have hz_all := hr_sub hzB
      refine ⟨hz_all.2, (hI_iff hz_all.1).mpr fun g hg ↦ ?_⟩
      have hAn : AnalyticOnNhd ℂ (fun w ↦ ofSection g (.of ℂ) (pt (fun v ↦ UpperHalfPlane.ofComplex (w v)))) B :=
        fun w hwB ↦ ((hhol w (hr_sub hwB).2) (isRegularOn_ofSection g) (hr_sub hwB).1).2
      have hev_z₁ : (fun w ↦ ofSection g (.of ℂ) (pt (fun v ↦ UpperHalfPlane.ofComplex (w v)))) =ᶠ[𝓝 z₁] 0 := by
        filter_upwards [(Metric.isOpen_ball.inter isOpen_interior).mem_nhds ⟨hz₁_B, hz₁_S⟩] with w ⟨hwB, hwS⟩
        exact (hI_iff (hr_sub hwB).1).mp (interior_subset hwS).2 g hg
      exact hAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero hB_conn hz₁_B hev_z₁ hzB
    exact mem_interior.mpr ⟨B, hB_mem, Metric.isOpen_ball, Metric.mem_ball_self hr_pos⟩
  have hS_univ : halfSpaceSet F ⊆ S := by
    let S_sub : Set (halfSpaceSet F) := Subtype.val ⁻¹' S
    have hS_sub_closed : IsClosed S_sub := by
      rw [← closure_subset_iff_isClosed]; rintro ⟨z, hz_half⟩ hz_cl
      exact hS_closed_in ⟨Metric.mem_closure_iff.mpr fun ε hε ↦
        let ⟨⟨w, _⟩, hw_cl, hw_dist⟩ := Metric.mem_closure_iff.mp hz_cl ε hε; ⟨w, hw_cl, hw_dist⟩, hz_half⟩
    have : ConnectedSpace (halfSpaceSet F) := isConnected_iff_connectedSpace.mp isConnected_halfSpaceSet
    have h_eq := IsClopen.eq_univ ⟨hS_sub_closed, isOpen_interior.preimage continuous_subtypeVal⟩
      ⟨⟨hS_ne.choose, hS_sub_half hS_ne.choose_spec⟩, hS_ne.choose_spec⟩
    intro z hz; exact show (⟨z, hz⟩ : halfSpaceSet F) ∈ S_sub from h_eq ▸ trivial
  have h_all : ∀ τ : HilbertHalfSpace F, pt τ (IsLocalRing.closedPoint ℂ) ∈ Zclosed := fun τ ↦ by
    simpa only [UpperHalfPlane.ofComplex_apply_of_im_pos (τ _).im_pos] using
      (interior_subset (hS_univ (fun w ↦ (τ w).im_pos))).2
  have h_rng_sub : Set.range (fun τ : HilbertHalfSpace F ↦ pt τ (IsLocalRing.closedPoint ℂ)) ⊆ Zclosed := by
    rintro _ ⟨τ, rfl⟩; exact h_all τ
  exact hZ_ne (Set.eq_univ_of_univ_subset (hsep.2.closure_range ▸ hZ_closed.closure_subset_iff.mpr h_rng_sub))
end Helpers
end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
