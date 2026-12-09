module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesModuleBase
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesRatio
public import Lib.HilbertModularForms.Silliman.DegreeOne.TildeGluing
public import TauCeti.AlgebraicGeometry.Modules.Gluing
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Modules.Restriction.FiniteType

/-!
# Abstract Chart Gluing for `root12Submodule` (`g = 1`)

Constructs:
- `root12OverlapEquivAux`: overlap isomorphism on `A_ov`.
- `chartGlueObj`, `chartGlueMap`, `chartGlueData` on `span (Spec.map rFin) (Spec.map rInf)`.
- `chartGlueData_map_bijective`: transition bijectivity on affine opens.
- `isQuasicoherent_and_isFiniteType_chartGlueData`: quasi-coherence and finite type of `D.glued`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits CongruenceSubgroup IsLocalRing Opposite
  TauCeti TauCeti.AlgebraicGeometry TopologicalSpace
open Lib.HilbertModularForms.Geometry.Engine
open scoped MatrixGroups nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section AbstractChartGluing

private lemma preimage_map_id_eq {F : WalkingSpan ⥤ Scheme}
    (k : WalkingSpan) (V : (F.obj k).Opens) :
    F.map (𝟙 k) ⁻¹ᵁ V = V := by
  rw [CategoryTheory.Functor.map_id]
  rfl

variable {A_fin A_inf A_ov K : Type}
  [CommRing A_fin] [IsDomain A_fin] [IsIntegrallyClosed A_fin]
  [CommRing A_inf] [IsDomain A_inf] [IsIntegrallyClosed A_inf]
  [CommRing A_ov] [IsDomain A_ov] [IsIntegrallyClosed A_ov]
  [Field K] [Algebra A_fin K] [IsFractionRing A_fin K]
  [Algebra A_inf K] [IsFractionRing A_inf K]
  [Algebra A_ov K] [IsFractionRing A_ov K]

def root12OverlapEquivAux (aFin_ov aInf_ov j_ov j_ovInv : A_ov) (w : ℕ)
    (hj_mul : algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv = 1)
    (hrel : algebraMap A_ov K aFin_ov = algebraMap A_ov K aInf_ov * algebraMap A_ov K j_ov ^ w) :
    root12Submodule A_ov K aInf_ov ≃ₗ[A_ov] root12Submodule A_ov K aFin_ov := by
  have hrel_inv : algebraMap A_ov K aInf_ov =
      algebraMap A_ov K aFin_ov * algebraMap A_ov K j_ovInv ^ w := by
    rw [hrel, mul_assoc, ← mul_pow, hj_mul, one_pow, mul_one]
  exact
    { toFun := fun x ↦ ⟨x.1, let ⟨r, hr⟩ := x.2; ⟨r * j_ov ^ w, by
        rw [hrel, ← mul_assoc, hr, map_mul, map_pow]⟩⟩
      invFun := fun x ↦ ⟨x.1, let ⟨r, hr⟩ := x.2; ⟨r * j_ovInv ^ w, by
        rw [hrel_inv, ← mul_assoc, hr, map_mul, map_pow]⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }

def chartGlueObj (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (aFin : A_fin) (aInf : A_inf) :
    (j : WalkingSpan) →
      ((span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))).obj j).Modules
  | .zero => tilde (ModuleCat.of A_ov (root12Submodule A_ov K (rFin aFin)))
  | .left => tilde (ModuleCat.of A_fin (root12Submodule A_fin K aFin))
  | .right => tilde (ModuleCat.of A_inf (root12Submodule A_inf K aInf))

def chartGlueMap (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
    (aFin : A_fin) (aInf : A_inf)
    (eOv : root12Submodule A_ov K (rInf aInf) ≃ₗ[A_ov] root12Submodule A_ov K (rFin aFin))
    {i j : WalkingSpan} (f : i ⟶ j) :
    chartGlueObj (K := K) rFin rInf aFin aInf j ⟶
      (Scheme.Modules.pushforward
        ((span (Spec.map (CommRingCat.ofHom rFin))
          (Spec.map (CommRingCat.ofHom rInf))).map f)).obj
        (chartGlueObj (K := K) rFin rInf aFin aInf i) :=
  let F := span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))
  let M_ov := ModuleCat.of A_ov (root12Submodule A_ov K (rFin aFin))
  match f with
  | .id k =>
    (Scheme.Modules.pushforwardId (F.obj k)).inv.app
        (chartGlueObj (K := K) rFin rInf aFin aInf k) ≫
      (Scheme.Modules.pushforwardCongr (F.map_id k).symm).hom.app
        (chartGlueObj (K := K) rFin rInf aFin aInf k)
  | .init .left =>
    tilde.map (root12RestrictHom rFin hFin aFin) ≫
      (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom rFin) M_ov).hom
  | .init .right =>
    let fInf := root12RestrictHom rInf hInf aInf ≫
      (ModuleCat.restrictScalars rInf).map eOv.toModuleIso.hom
    tilde.map fInf ≫ (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom rInf) M_ov).hom

private lemma chartGlueMap_id_eq (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
    (aFin : A_fin) (aInf : A_inf)
    (eOv : root12Submodule A_ov K (rInf aInf) ≃ₗ[A_ov] root12Submodule A_ov K (rFin aFin))
    (k : WalkingSpan) (V : ((span (Spec.map (CommRingCat.ofHom rFin))
      (Spec.map (CommRingCat.ofHom rInf))).obj k).Opens)
    (s : Γ(chartGlueObj (K := K) rFin rInf aFin aInf k, V)) :
    (chartGlueMap rFin rInf hFin hInf aFin aInf eOv (𝟙 k)).app V s =
      (chartGlueObj (K := K) rFin rInf aFin aInf k).presheaf.map
        (eqToHom (preimage_map_id_eq k V)).op s := by
  change ((chartGlueMap rFin rInf hFin hInf aFin aInf eOv
    (WidePushoutShape.Hom.id k)).app V) s = _
  dsimp only [chartGlueMap]
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.pushforwardId_inv_app_app,
    Scheme.Modules.pushforwardCongr_hom_app_app]
  rfl

def chartGlueData (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
    (aFin : A_fin) (aInf : A_inf)
    (eOv : root12Submodule A_ov K (rInf aInf) ≃ₗ[A_ov] root12Submodule A_ov K (rFin aFin)) :
    TauCeti.ModulesGlueData (span (Spec.map (CommRingCat.ofHom rFin))
      (Spec.map (CommRingCat.ofHom rInf))) where
  obj := chartGlueObj (K := K) rFin rInf aFin aInf
  map := chartGlueMap rFin rInf hFin hInf aFin aInf eOv
  map_id j V s := by
    rw [chartGlueMap_id_eq, ← CategoryTheory.Functor.map_comp_apply, ← op_comp,
      eqToHom_trans, eqToHom_refl, op_id]
    exact ConcreteCategory.congr_hom
      ((chartGlueObj (K := K) rFin rInf aFin aInf j).presheaf.map_id (.op V)) s
  map_comp {i j k} f g V s := by
    let F := span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))
    rcases (f : WidePushoutShape.Hom i j) with i | p
    · have key : ∀ (h : i ⟶ k) (hh : h = g) (e : F.map (𝟙 i) ⁻¹ᵁ F.map g ⁻¹ᵁ V = F.map h ⁻¹ᵁ V),
          (chartGlueObj (K := K) rFin rInf aFin aInf i).presheaf.map (eqToHom e).op
              ((chartGlueMap rFin rInf hFin hInf aFin aInf eOv h).app V s) =
            (chartGlueObj (K := K) rFin rInf aFin aInf i).presheaf.map
              (eqToHom (preimage_map_id_eq i (F.map g ⁻¹ᵁ V))).op
              ((chartGlueMap rFin rInf hFin hInf aFin aInf eOv g).app V s) := by
        rintro h rfl e; rfl
      rw [show (WidePushoutShape.Hom.id i : i ⟶ i) = 𝟙 i from rfl]
      rw [chartGlueMap_id_eq rFin rInf hFin hInf aFin aInf eOv i _
        ((chartGlueMap rFin rInf hFin hInf aFin aInf eOv g).app V s)]
      exact key (𝟙 i ≫ g) (Category.id_comp g) _
    · rcases (g : WidePushoutShape.Hom ((Option.some p : WalkingSpan)) k) with _ | q
      let sp : WalkingSpan := Option.some p
      have hcomp : ((WidePushoutShape.Hom.init p : WalkingSpan.zero ⟶ sp) ≫ 𝟙 sp) =
          WidePushoutShape.Hom.init p := Category.comp_id _
      rw [show (WidePushoutShape.Hom.id (Option.some p) : sp ⟶ sp) = 𝟙 sp from rfl]
      rw [chartGlueMap_id_eq rFin rInf hFin hInf aFin aInf eOv sp V s]
      have hnat := ConcreteCategory.congr_hom
        ((chartGlueMap rFin rInf hFin hInf aFin aInf eOv (.init p)).mapPresheaf.naturality
          (eqToHom (preimage_map_id_eq sp V)).op) s
      simp only [Scheme.Modules.mapPresheaf_app, ConcreteCategory.comp_apply] at hnat
      have key : ∀ (h : WalkingSpan.zero ⟶ sp) (hh : h = WidePushoutShape.Hom.init p)
          (e₁ : F.map (.init p) ⁻¹ᵁ F.map (𝟙 sp) ⁻¹ᵁ V = F.map h ⁻¹ᵁ V)
          (e₂ : F.map (.init p) ⁻¹ᵁ F.map (𝟙 sp) ⁻¹ᵁ V = F.map (.init p) ⁻¹ᵁ V),
          (chartGlueObj (K := K) rFin rInf aFin aInf .zero).presheaf.map (eqToHom e₁).op
              ((chartGlueMap rFin rInf hFin hInf aFin aInf eOv h).app V s) =
            (chartGlueObj (K := K) rFin rInf aFin aInf .zero).presheaf.map (eqToHom e₂).op
              ((chartGlueMap rFin rInf hFin hInf aFin aInf eOv (.init p)).app V s) := by
        rintro h rfl e₁ e₂; rfl
      change _ = ((chartGlueObj (K := K) rFin rInf aFin aInf .zero).presheaf.map
        ((Opens.map (F.map (.init p)).base).map
          (eqToHom (preimage_map_id_eq sp V))).op
        ((chartGlueMap rFin rInf hFin hInf aFin aInf eOv (.init p)).app V s)) at hnat
      rw [eqToHom_map] at hnat
      rw [hnat]
      exact key _ hcomp _ _

theorem chartGlueData_map_bijective (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
    (uFin : A_fin) (hlocFin : @IsLocalization A_fin _ (.powers uFin) A_ov _ rFin.toAlgebra)
    (uInf : A_inf) (hlocInf : @IsLocalization A_inf _ (.powers uInf) A_ov _ rInf.toAlgebra)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))]
    (aFin : A_fin) (aInf : A_inf)
    (eOv : root12Submodule A_ov K (rInf aInf) ≃ₗ[A_ov] root12Submodule A_ov K (rFin aFin))
    {i j : WalkingSpan} (f : i ⟶ j)
    (V : ((span (Spec.map (CommRingCat.ofHom rFin))
      (Spec.map (CommRingCat.ofHom rInf))).obj j).Opens)
    (hV : V ≤ ((span (Spec.map (CommRingCat.ofHom rFin))
      (Spec.map (CommRingCat.ofHom rInf))).map f).opensRange) :
    Function.Bijective (((chartGlueData rFin rInf hFin hInf aFin aInf eOv).map f).app V) := by
  rcases (f : WidePushoutShape.Hom i j) with _ | p
  · change Function.Bijective
      (((chartGlueData rFin rInf hFin hInf aFin aInf eOv).map (𝟙 i)).app V)
    have hfun : ((chartGlueData rFin rInf hFin hInf aFin aInf eOv).map (𝟙 i)).app V =
        ((chartGlueObj (K := K) rFin rInf aFin aInf i).presheaf.map
          (eqToHom (preimage_map_id_eq i V)).op : _) := by
      ext s; exact chartGlueMap_id_eq rFin rInf hFin hInf aFin aInf eOv i V s
    rw [hfun]
    exact ConcreteCategory.bijective_of_isIso
      (f := (chartGlueObj (K := K) rFin rInf aFin aInf i).presheaf.map
        (eqToHom (preimage_map_id_eq i V)).op)
  · let D := chartGlueData rFin rInf hFin hInf aFin aInf eOv
    have : (D.obj .zero).IsQuasicoherent := (inferInstance :
      (tilde (R := CommRingCat.of A_ov) (ModuleCat.of A_ov (root12Submodule A_ov K (rFin aFin)))).IsQuasicoherent)
    rcases p with left | right
    · have : (D.obj .left).IsQuasicoherent := (inferInstance :
        (tilde (R := CommRingCat.of A_fin) (ModuleCat.of A_fin (root12Submodule A_fin K aFin))).IsQuasicoherent)
      have : ((Scheme.Modules.pushforward
          ((span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))).map
            WalkingSpan.Hom.fst)).obj (D.obj .zero)).IsQuasicoherent := by
        change ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom rFin))).obj
          (D.obj .zero)).IsQuasicoherent
        exact (SheafOfModules.isQuasicoherent _).prop_of_iso
          (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom rFin)
            (ModuleCat.of A_ov (root12Submodule A_ov K (rFin aFin)))) inferInstance
      exact bijective_app_of_le_of_isAffineOpen (D.map WalkingSpan.Hom.fst)
        (isAffineOpen_opensRange _)
        (bijective_app_tilde_of_isLocalizedModule (CommRingCat.ofHom rFin) uFin hlocFin _
          (isLocalizedModule_root12RestrictHom rFin hFin uFin hlocFin aFin)) V hV
    · have : (D.obj .right).IsQuasicoherent := (inferInstance :
        (tilde (R := CommRingCat.of A_inf) (ModuleCat.of A_inf (root12Submodule A_inf K aInf))).IsQuasicoherent)
      have : ((Scheme.Modules.pushforward
          ((span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))).map
            WalkingSpan.Hom.snd)).obj (D.obj .zero)).IsQuasicoherent := by
        change ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom rInf))).obj
          (D.obj .zero)).IsQuasicoherent
        exact (SheafOfModules.isQuasicoherent _).prop_of_iso
          (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom rInf)
            (ModuleCat.of A_ov (root12Submodule A_ov K (rFin aFin)))) inferInstance
      have _ := isLocalizedModule_root12RestrictHom rInf hInf uInf hlocInf aInf
      have hloc_mod : IsLocalizedModule (Submonoid.powers uInf)
          (root12RestrictHom rInf hInf aInf ≫
            (ModuleCat.restrictScalars rInf).map eOv.toModuleIso.hom).hom :=
        IsLocalizedModule.of_linearEquiv (Submonoid.powers uInf)
          (root12RestrictHom rInf hInf aInf).hom
          ((ModuleCat.restrictScalars rInf).mapIso eOv.toModuleIso).toLinearEquiv
      exact bijective_app_of_le_of_isAffineOpen (D.map WalkingSpan.Hom.snd)
        (isAffineOpen_opensRange _)
        (bijective_app_tilde_of_isLocalizedModule (CommRingCat.ofHom rInf) uInf hlocInf _
          hloc_mod) V hV

theorem isQuasicoherent_and_isFiniteType_chartGlueData
    [IsNoetherianRing A_fin] [IsNoetherianRing A_inf]
    (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
    (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
    (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
    (uFin : A_fin) (hlocFin : @IsLocalization A_fin _ (.powers uFin) A_ov _ rFin.toAlgebra)
    (uInf : A_inf) (hlocInf : @IsLocalization A_inf _ (.powers uInf) A_ov _ rInf.toAlgebra)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))]
    {aFin : A_fin} (haFin0 : aFin ≠ 0) {aInf : A_inf} (haInf0 : aInf ≠ 0)
    (eOv : root12Submodule A_ov K (rInf aInf) ≃ₗ[A_ov] root12Submodule A_ov K (rFin aFin)) :
    let D := chartGlueData rFin rInf hFin hInf aFin aInf eOv
    D.glued.IsQuasicoherent ∧ D.glued.IsFiniteType := by
  let F := span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))
  let D := chartGlueData rFin rInf hFin hInf aFin aInf eOv
  have hbij : ∀ {i j : WalkingSpan} (f : i ⟶ j) (V : (F.obj j).Opens),
      V ≤ (F.map f).opensRange → Function.Bijective ((D.map f).app V) :=
    fun {i j} f V hV ↦
      chartGlueData_map_bijective rFin rInf hFin hInf uFin hlocFin uInf hlocInf aFin aInf eOv f V hV
  let eL := D.restrictGluedIso hbij .left
  let eR := D.restrictGluedIso hbij .right
  have _ := moduleFinite_root12Submodule A_fin K haFin0
  have _ := moduleFinite_root12Submodule A_inf K haInf0
  have : (D.obj .left).IsFiniteType := isFiniteType_tilde_of_finite _
  have : (D.obj .right).IsFiniteType := isFiniteType_tilde_of_finite _
  have : (D.glued.restrict (colimit.ι F .left)).IsFiniteType :=
    SheafOfModules.IsFiniteType.of_iso eL.symm
  have : (D.glued.restrict (colimit.ι F .right)).IsFiniteType :=
    SheafOfModules.IsFiniteType.of_iso eR.symm
  have hqcL_obj : (D.obj .left).IsQuasicoherent :=
    (inferInstance : (tilde (R := CommRingCat.of A_fin)
      (ModuleCat.of A_fin (root12Submodule A_fin K aFin))).IsQuasicoherent)
  have hqcR_obj : (D.obj .right).IsQuasicoherent :=
    (inferInstance : (tilde (R := CommRingCat.of A_inf)
      (ModuleCat.of A_inf (root12Submodule A_inf K aInf))).IsQuasicoherent)
  have hqcL : (D.glued.restrict (colimit.ι F .left)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso eL.symm hqcL_obj
  have hqcR : (D.glued.restrict (colimit.ι F .right)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso eR.symm hqcR_obj
  have hqc_open : ∀ {Z : Scheme} (f : Z ⟶ colimit F) [IsOpenImmersion f]
      [(D.glued.restrict f).IsQuasicoherent], (D.glued.restrict f.opensRange.ι).IsQuasicoherent :=
    fun f _ _ ↦ (SheafOfModules.isQuasicoherent _).prop_of_iso
      (((Scheme.Modules.restrictFunctorComp f.isoOpensRange.inv f).symm.app _) ≪≫
        (Scheme.Modules.restrictFunctorCongr f.isoOpensRange_inv_comp).app _)
      (Scheme.Modules.isQuasicoherent_restrictFunctor f.isoOpensRange.inv _)
  have hft_open : ∀ {Z : Scheme} (f : Z ⟶ colimit F) [IsOpenImmersion f]
      [(D.glued.restrict f).IsFiniteType], (D.glued.restrict f.opensRange.ι).IsFiniteType :=
    fun f _ _ ↦
      have : ((D.glued.restrict f).restrict f.isoOpensRange.inv).IsFiniteType := inferInstance
      SheafOfModules.IsFiniteType.of_iso (M := (D.glued.restrict f).restrict f.isoOpensRange.inv)
        (((Scheme.Modules.restrictFunctorComp f.isoOpensRange.inv f).symm.app _) ≪≫
          (Scheme.Modules.restrictFunctorCongr f.isoOpensRange_inv_comp).app _)
  let U : Fin 2 → (colimit F).Opens :=
    ![(colimit.ι F .left).opensRange, (colimit.ι F .right).opensRange]
  have hcov : ⨆ i, U i = ⊤ := le_antisymm le_top <| by
    calc (⊤ : (colimit F).Opens)
        = (pushout.inl (Spec.map (CommRingCat.ofHom rFin))
            (Spec.map (CommRingCat.ofHom rInf))).opensRange ⊔
          (pushout.inr (Spec.map (CommRingCat.ofHom rFin))
            (Spec.map (CommRingCat.ofHom rInf))).opensRange :=
          (Scheme.opensRange_pushout_inl_sup_opensRange_pushout_inr _ _).symm
      _ = U 0 ⊔ U 1 := rfl
      _ ≤ ⨆ i, U i := sup_le (le_iSup U 0) (le_iSup U 1)
  exact ⟨(D.glued.isQuasicoherent_iff_of_iSup_eq_top U hcov).2 fun i ↦ by
      fin_cases i <;> [exact hqc_open (colimit.ι F .left); exact hqc_open (colimit.ι F .right)],
    TauCeti.AlgebraicGeometry.isFiniteType_of_isFiniteType_restrict D.glued U hcov fun i ↦ by
      fin_cases i <;> [exact hft_open (colimit.ι F .left); exact hft_open (colimit.ι F .right)]⟩

end AbstractChartGluing

end Lib.HilbertModularForms.Silliman.DegreeOne
