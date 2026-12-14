module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Product
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.RingTheory.Kaehler.BaseChange
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec

/-!
# Basic Relative Differential Helpers

Provides generic Kähler-differential and relative-differential lemmas independent of `Crystalline`:
1. `kaehlerIsPushoutEquiv` and `biprodSectionsEquiv`.
2. `isIso_biprodDesc_cotangentMap_prod`: `p₁^* Ω¹_{A/R} ⊞ p₂^* Ω¹_{A/R} ≅ Ω¹_{A ×_R A / R}`.
3. `isZero_relativeDifferentials_spec`: `Ω¹_{Spec R / R} = 0`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

def kaehlerIsPushoutEquiv {R B C D : Type u} [CommRing R] [CommRing B] [CommRing C]
    [CommRing D] [Algebra R B] [Algebra R C] [Algebra R D] [Algebra B D] [Algebra C D]
    [IsScalarTower R B D] [IsScalarTower R C D] [h : Algebra.IsPushout R B C D] :
    ((D ⊗[B] Ω[B⁄R]) × (D ⊗[C] Ω[C⁄R])) ≃ₗ[D] Ω[D⁄R] := by
  haveI : Algebra.IsPushout R C B D := h.symm
  let φ : (D ⊗[B] Ω[B⁄R]) × (D ⊗[C] Ω[C⁄R]) →ₗ[D] Ω[D⁄R] :=
    { toFun p := KaehlerDifferential.mapBaseChange R B D p.1 +
        KaehlerDifferential.mapBaseChange R C D p.2
      map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
      map_smul' d p := by simp [Prod.smul_fst, Prod.smul_snd] }
  let ψ : Ω[D⁄R] →ₗ[D] (D ⊗[B] Ω[B⁄R]) × (D ⊗[C] Ω[C⁄R]) :=
    { toFun ω := ((KaehlerDifferential.tensorKaehlerEquiv R C B D).symm
          (KaehlerDifferential.map R C D D ω),
        (KaehlerDifferential.tensorKaehlerEquiv R B C D).symm
          (KaehlerDifferential.map R B D D ω))
      map_add' x y := by ext <;> simp
      map_smul' d x := by ext <;> simp }
  have h1 (x : D ⊗[B] Ω[B⁄R]) :
      KaehlerDifferential.map R C D D (KaehlerDifferential.mapBaseChange R B D x) =
        KaehlerDifferential.tensorKaehlerEquiv R C B D x :=
    LinearMap.congr_fun (TauCeti.map_comp_mapBaseChange_eq_tensorKaehlerEquiv R B D C) x
  have h2 (y : D ⊗[C] Ω[C⁄R]) :
      KaehlerDifferential.map R B D D (KaehlerDifferential.mapBaseChange R C D y) =
        KaehlerDifferential.tensorKaehlerEquiv R B C D y :=
    LinearMap.congr_fun (TauCeti.map_comp_mapBaseChange_eq_tensorKaehlerEquiv R C D B) y
  have h10 : KaehlerDifferential.map R B D D ∘ₗ KaehlerDifferential.mapBaseChange R B D = 0 := by
    refine TauCeti.kaehlerBaseChange_linearMap_ext fun b ↦ ?_
    simp [KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D]
  have h20 : KaehlerDifferential.map R C D D ∘ₗ KaehlerDifferential.mapBaseChange R C D = 0 := by
    refine TauCeti.kaehlerBaseChange_linearMap_ext fun c ↦ ?_
    simp [KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D]
  refine LinearEquiv.ofLinearMap φ ψ ?_ ?_
  · refine LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation R D) fun d ↦ ?_
    induction d using h.out.inductionOn with
    | smul b d hd =>
      have hb : φ (ψ (KaehlerDifferential.D R D (algebraMap B D b))) =
          KaehlerDifferential.D R D (algebraMap B D b) := by
        dsimp [φ, ψ]
        have hbc : KaehlerDifferential.D C D (algebraMap B D b) =
            KaehlerDifferential.tensorKaehlerEquiv R C B D
              ((1 : D) ⊗ₜ[B] KaehlerDifferential.D R B b) := by
          rw [KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul]
        simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]
        rw [hbc, LinearEquiv.symm_apply_apply, Derivation.map_algebraMap, map_zero, map_zero,
          add_zero, KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D, one_smul]
      rw [Algebra.smul_def]
      change (φ ∘ₗ ψ) (KaehlerDifferential.D R D (algebraMap B D b * d)) = _
      rw [(KaehlerDifferential.D R D).leibniz, LinearMap.map_add, LinearMap.map_smul,
        LinearMap.map_smul, hd,
        show (φ ∘ₗ ψ) (KaehlerDifferential.D R D (algebraMap B D b)) =
          KaehlerDifferential.D R D (algebraMap B D b) from hb]
      rfl
    | add d₁ d₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul c =>
      dsimp [φ, ψ]
      have hcb : KaehlerDifferential.D B D (algebraMap C D c) =
          KaehlerDifferential.tensorKaehlerEquiv R B C D
            ((1 : D) ⊗ₜ[C] KaehlerDifferential.D R C c) := by
        rw [KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul]
      simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]
      rw [hcb, LinearEquiv.symm_apply_apply, Derivation.map_algebraMap, map_zero, map_zero,
        zero_add, KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D, one_smul]
  · refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
    change ψ (KaehlerDifferential.mapBaseChange R B D x +
        KaehlerDifferential.mapBaseChange R C D y) = (x, y)
    ext <;> dsimp [ψ]
    · rw [map_add, h1]
      have hy0 : KaehlerDifferential.map R C D D (KaehlerDifferential.mapBaseChange R C D y) = 0 :=
        LinearMap.congr_fun h20 y
      rw [hy0, add_zero, LinearEquiv.symm_apply_apply]
    · rw [map_add]
      have hx0 : KaehlerDifferential.map R B D D (KaehlerDifferential.mapBaseChange R B D x) = 0 :=
        LinearMap.congr_fun h10 x
      rw [hx0, zero_add, h2, LinearEquiv.symm_apply_apply]

def biprodSectionsEquiv {X : Scheme.{u}} (M N : X.Modules) (W : X.Opens) :
    (Γ(M, W) × Γ(N, W)) ≃ₗ[Γ(X, W)] Γ(M ⊞ N, W) where
  toFun p := (biprod.inl : M ⟶ M ⊞ N).app W p.1 + (biprod.inr : N ⟶ M ⊞ N).app W p.2
  invFun z := ((biprod.fst : M ⊞ N ⟶ M).app W z, (biprod.snd : M ⊞ N ⟶ N).app W z)
  left_inv p := by
    ext <;> dsimp only <;> rw [map_add] <;>
      simp [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
  right_inv z := by
    change ((biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr : M ⊞ N ⟶ M ⊞ N)).app W z = z
    rw [biprod.total, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' r p := by simp [Prod.smul_fst, Prod.smul_snd]

lemma isIso_biprodDesc_cotangentMap_prod (R : Type u) [CommRing R]
    (A : AbelianScheme (Spec (.of R))) :
    let P := (A.prod A).toScheme
    letI : P.Over (Spec (.of R)) := ⟨(A.prod A).toOver.hom⟩
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    let p₁ : P ⟶ A.toScheme := pullback.fst A.toOver.hom A.toOver.hom
    let p₂ : P ⟶ A.toScheme := pullback.snd A.toOver.hom A.toOver.hom
    haveI : p₁.IsOver (Spec (.of R)) := ⟨rfl⟩
    haveI : p₂.IsOver (Spec (.of R)) := ⟨pullback.condition.symm⟩
    IsIso (biprod.desc (cotangentMap R p₁) (cotangentMap R p₂)) := by
  let P := (A.prod A).toScheme
  let : P.Over (Spec (.of R)) := ⟨(A.prod A).toOver.hom⟩
  let : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let p₁ : P ⟶ A.toScheme := pullback.fst A.toOver.hom A.toOver.hom
  let p₂ : P ⟶ A.toScheme := pullback.snd A.toOver.hom A.toOver.hom
  have : p₁.IsOver (Spec (.of R)) := ⟨rfl⟩
  have : p₂.IsOver (Spec (.of R)) := ⟨pullback.condition.symm⟩
  let Ω := A.toScheme.relativeDifferentials R
  let W (UV : A.toScheme.affineOpens × A.toScheme.affineOpens) : P.Opens :=
    p₁ ⁻¹ᵁ UV.1.val ⊓ p₂ ⁻¹ᵁ UV.2.val
  have H := IsPullback.of_hasPullback A.toOver.hom A.toOver.hom
  have : IsAffine (⊤ : (Spec (.of R)).Opens).toScheme := isAffineOpen_top _
  have hW (UV : A.toScheme.affineOpens × A.toScheme.affineOpens) : IsAffineOpen (W UV) := by
    have hpb := Scheme.Hom.isPullback_resLE H (US := ⊤) (le_top : UV.2.val ≤ A.toOver.hom ⁻¹ᵁ ⊤)
      (le_top : UV.1.val ≤ A.toOver.hom ⁻¹ᵁ ⊤) (rfl : W UV = _)
    have : IsAffine UV.1.val.toScheme := UV.1.property
    have : IsAffine UV.2.val.toScheme := UV.2.property
    exact .of_isIso hpb.isoPullback.hom
  have hcover : ⨆ UV, W UV = ⊤ := by
    refine le_antisymm le_top fun z _ ↦ ?_
    have hz₁ : p₁ z ∈ ⨆ U : A.toScheme.affineOpens, U.val := by
      rw [iSup_affineOpens_eq_top]; trivial
    have hz₂ : p₂ z ∈ ⨆ V : A.toScheme.affineOpens, V.val := by
      rw [iSup_affineOpens_eq_top]; trivial
    obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hz₁
    obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.mp hz₂
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(U, V), hU, hV⟩
  refine _root_.AlgebraicGeometry.Scheme.Modules.Hom.isIso_of_bijective_app
    (biprod.desc (cotangentMap R p₁) (cotangentMap R p₂)) hW hcover fun UV ↦ ?_
  let U := UV.1; let V := UV.2; let W₀ := W UV
  let hW₀ := hW UV
  have hpush := (isIso_pushoutSection_iff H (US := ⊤) (le_top : V.val ≤ _) (le_top : U.val ≤ _)
    (rfl : W₀ = _)).mp (isIso_pushoutSection_of_isAffineOpen (H := H) (US := ⊤)
      (hUST := le_top) (hUSX := le_top) (hUY := rfl) (isAffineOpen_top _) V.property U.property)
  let : Algebra R Γ(A.toScheme, U) :=
    ((A.toScheme.baseRingToStructurePresheaf R).app (.op U.val)).hom.toAlgebra
  let : Algebra R Γ(A.toScheme, V) :=
    ((A.toScheme.baseRingToStructurePresheaf R).app (.op V.val)).hom.toAlgebra
  let : Algebra R Γ(P, W₀) := ((P.baseRingToStructurePresheaf R).app (.op W₀)).hom.toAlgebra
  let : Algebra Γ(A.toScheme, U) Γ(P, W₀) := (p₁.appLE U.val W₀ inf_le_left).hom.toAlgebra
  let : Algebra Γ(A.toScheme, V) Γ(P, W₀) := (p₂.appLE V.val W₀ inf_le_right).hom.toAlgebra
  have : IsScalarTower R Γ(A.toScheme, U) Γ(P, W₀) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R p₁ U.val W₀ inf_le_left
  have : IsScalarTower R Γ(A.toScheme, V) Γ(P, W₀) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R p₂ V.val W₀ inf_le_right
  have hpushR : IsPushout (CommRingCat.ofHom (algebraMap R Γ(A.toScheme, U)))
      (CommRingCat.ofHom (algebraMap R Γ(A.toScheme, V)))
      (p₁.appLE U.val W₀ inf_le_left) (p₂.appLE V.val W₀ inf_le_right) := by
    have heq₁ : CommRingCat.ofHom (algebraMap R Γ(A.toScheme, U)) =
        (Scheme.ΓSpecIso (.of R)).inv ≫ A.toOver.hom.appLE ⊤ U.val le_top := by
      change (A.toScheme.baseRingToStructurePresheaf R).app (.op U.val) =
        (Scheme.ΓSpecIso (.of R)).inv ≫ (A.toScheme ↘ Spec (.of R)).appLE ⊤ U.val le_top
      exact Scheme.baseRingToStructurePresheaf_app_eq_appLE R A.toScheme U.val
    have heq₂ : CommRingCat.ofHom (algebraMap R Γ(A.toScheme, V)) =
        (Scheme.ΓSpecIso (.of R)).inv ≫ A.toOver.hom.appLE ⊤ V.val le_top := by
      change (A.toScheme.baseRingToStructurePresheaf R).app (.op V.val) =
        (Scheme.ΓSpecIso (.of R)).inv ≫ (A.toScheme ↘ Spec (.of R)).appLE ⊤ V.val le_top
      exact Scheme.baseRingToStructurePresheaf_app_eq_appLE R A.toScheme V.val
    rw [heq₁, heq₂]
    refine hpush.of_iso (Scheme.ΓSpecIso (.of R)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by rfl) (by rfl)
  have : Algebra.IsPushout R Γ(A.toScheme, U) Γ(A.toScheme, V) Γ(P, W₀) :=
    CommRingCat.isPushout_iff_isPushout.mp hpushR
  let e₁ := pullbackRelativeDifferentialsSectionsEquiv R p₁ U ⟨W₀, hW₀⟩ inf_le_left
  let e₂ := pullbackRelativeDifferentialsSectionsEquiv R p₂ V ⟨W₀, hW₀⟩ inf_le_right
  let eL : ((Γ(P, W₀) ⊗[Γ(A.toScheme, U)] Ω[Γ(A.toScheme, U)⁄R]) ×
      (Γ(P, W₀) ⊗[Γ(A.toScheme, V)] Ω[Γ(A.toScheme, V)⁄R])) ≃ₗ[Γ(P, W₀)]
      Γ((Scheme.Modules.pullback p₁).obj Ω ⊞ (Scheme.Modules.pullback p₂).obj Ω, W₀) :=
    (LinearEquiv.prodCongr e₁ e₂).trans (biprodSectionsEquiv _ _ W₀)
  let eR := relativeDifferentialsSectionsEquiv R P ⟨W₀, hW₀⟩
  let eK : ((Γ(P, W₀) ⊗[Γ(A.toScheme, U)] Ω[Γ(A.toScheme, U)⁄R]) ×
      (Γ(P, W₀) ⊗[Γ(A.toScheme, V)] Ω[Γ(A.toScheme, V)⁄R])) ≃ₗ[Γ(P, W₀)] Ω[Γ(P, W₀)⁄R] :=
    kaehlerIsPushoutEquiv
  have hcomm (x) : (biprod.desc (cotangentMap R p₁) (cotangentMap R p₂)).app W₀ (eL x) =
      eR (eK x) := by
    let Y₁ := (Scheme.Modules.pullback p₁).obj Ω
    let Y₂ := (Scheme.Modules.pullback p₂).obj Ω
    have h1 : (biprod.desc (cotangentMap R p₁) (cotangentMap R p₂)).app W₀
        ((biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂).app W₀ (e₁ x.1)) = (cotangentMap R p₁).app W₀ (e₁ x.1) :=
      congrArg (fun (m : Y₁ ⟶ _) ↦ m.app W₀ (e₁ x.1)) (biprod.inl_desc _ _)
    have h2 : (biprod.desc (cotangentMap R p₁) (cotangentMap R p₂)).app W₀
        ((biprod.inr : Y₂ ⟶ Y₁ ⊞ Y₂).app W₀ (e₂ x.2)) = (cotangentMap R p₂).app W₀ (e₂ x.2) :=
      congrArg (fun (m : Y₂ ⟶ _) ↦ m.app W₀ (e₂ x.2)) (biprod.inr_desc _ _)
    dsimp [eL, biprodSectionsEquiv]
    rw [map_add, h1, h2,
      cotangentMap_app_pullbackRelativeDifferentialsSectionsEquiv R p₁ U ⟨W₀, hW₀⟩
        inf_le_left x.1,
      cotangentMap_app_pullbackRelativeDifferentialsSectionsEquiv R p₂ V ⟨W₀, hW₀⟩
        inf_le_right x.2]
    rw [← map_add eR]
    rfl
  have hfun : ((biprod.desc (cotangentMap R p₁) (cotangentMap R p₂)).app W₀ : _ → _) =
      eR ∘ eK ∘ eL.symm := by
    ext z
    simpa [eL] using hcomm (eL.symm z)
  rw [hfun]
  exact eR.bijective.comp (eK.bijective.comp eL.symm.bijective)

lemma isZero_relativeDifferentials_spec (R : Type u) [CommRing R] :
    IsZero ((Spec (.of R)).relativeDifferentials R) := by
  have hz1 : IsZero (tilde (R := .of R) (ModuleCat.of R Ω[R⁄R])) := by
    rw [IsZero.iff_id_eq_zero]
    refine tilde_hom_ext fun m ↦ ?_
    rw [Subsingleton.elim m 0, _root_.map_zero]
    exact (_root_.map_zero _).trans (_root_.map_zero _).symm
  exact hz1.of_iso (TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso R (.of R))

end Lib.HilbertModularForms.Geometry.Crystalline
