module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistZeroBase
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Adjunction, Pullback-Section, and `tilde` Global-Section Helpers (`g = 1`)

Lightweight categorical and sectionwise helpers used for chartwise twist compatibility and gluing:
1. `adj_comp_congr_symm` and `adj_homEquiv_δ` for `pullbackPushforwardAdjunction`.
2. `pushforward_μ_app_top_tmul` and `pullback_unit_comp_pullbackComp_congr_top`.
3. `tildeGlobalLinearEquiv_chartTopEquiv` and `chartTopEquiv_smul`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open scoped TensorProduct

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section OverlapHelpers

lemma adj_comp_congr_symm {X Y Z : Scheme.{0}} (r : X ⟶ Y) (ι : Y ⟶ Z) (ι₀ : X ⟶ Z)
    (hw : r ≫ ι = ι₀) (M : Z.Modules) (N : X.Modules)
    (u : M ⟶ (Scheme.Modules.pushforward ι).obj ((Scheme.Modules.pushforward r).obj N)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction ι₀).homEquiv M N).symm
        (u ≫ (Scheme.Modules.pushforwardComp r ι).hom.app N ≫
          (Scheme.Modules.pushforwardCongr hw).hom.app N) =
      (Scheme.Modules.pullbackCongr hw.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp r ι).inv.app M ≫
        (((Scheme.Modules.pullbackPushforwardAdjunction ι).comp
          (Scheme.Modules.pullbackPushforwardAdjunction r)).homEquiv M N).symm u := by
  subst hw
  have h1 : (Scheme.Modules.pushforwardCongr (rfl : r ≫ ι = r ≫ ι)).hom.app N = 𝟙 _ := by
    ext U s; rw [Scheme.Modules.pushforwardCongr_hom_app_app, eqToHom_refl, op_id]
    exact (ConcreteCategory.congr_hom (N.presheaf.map_id _) _).trans rfl
  have h2 : (Scheme.Modules.pullbackCongr (rfl : r ≫ ι = r ≫ ι)).hom.app M = 𝟙 _ := by
    ext U s; simp [Scheme.Modules.pullbackCongr]
  rw [h1, h2, Category.comp_id, Category.id_comp]
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (r ≫ ι)).homEquiv M N).injective
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, Functor.map_comp,
    Scheme.Modules.unit_comp_pushforward_map_pullbackComp_inv_app_assoc r ι M]
  let adjComp := (Scheme.Modules.pullbackPushforwardAdjunction ι).comp
    (Scheme.Modules.pullbackPushforwardAdjunction r)
  have hu : (Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app M ≫
      (Scheme.Modules.pushforward ι).map
        ((Scheme.Modules.pullbackPushforwardAdjunction r).unit.app ((Scheme.Modules.pullback ι).obj M)) ≫
      (Scheme.Modules.pushforward ι).map ((Scheme.Modules.pushforward r).map
        ((adjComp.homEquiv M N).symm u)) = u := by
    have he := Equiv.apply_symm_apply (adjComp.homEquiv M N) u
    rw [Adjunction.homEquiv_unit] at he
    rw [Adjunction.comp_unit_app, Functor.comp_map, Category.assoc] at he
    exact he
  have hnat := (Scheme.Modules.pushforwardComp r ι).hom.naturality ((adjComp.homEquiv M N).symm u)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  have hu_assoc := reassoc_of% hu
  rw [← hnat, hu_assoc]

lemma adj_homEquiv_δ {X Y : Scheme.{0}} (f : X ⟶ Y) (A B : Y.Modules)
    {L' D' C : X.Modules} (u : (Scheme.Modules.pullback f).obj A ⟶ L')
    (v : (Scheme.Modules.pullback f).obj B ⟶ D') (h : L' ⊗ D' ⟶ C) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv (A ⊗ B) C
        (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) A B ≫ (u ⊗ₘ v) ≫ h) =
      (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv A L' u) ⊗ₘ
          ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv B D' v)) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.pushforward f) L' D' ≫
        (Scheme.Modules.pushforward f).map h := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  have hδ : adj.homEquiv (A ⊗ B) _ (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) A B) =
      (adj.unit.app A ⊗ₘ adj.unit.app B) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.pushforward f) _ _ := by
    rw [Scheme.Modules.pullback_δ]; exact Equiv.apply_symm_apply _ _
  rw [← Category.assoc (Functor.OplaxMonoidal.δ _ _ _), adj.homEquiv_naturality_right,
    adj.homEquiv_naturality_right, hδ, Category.assoc, Category.assoc,
    ← Category.assoc (Functor.LaxMonoidal.μ (Scheme.Modules.pushforward f) _ _),
    ← Functor.LaxMonoidal.μ_natural (Scheme.Modules.pushforward f) u v, Category.assoc,
    ← Category.assoc (adj.unit.app A ⊗ₘ adj.unit.app B), tensorHom_comp_tensorHom]
  have hu₁ : (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app A ≫
      (Scheme.Modules.pushforward f).map u =
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv A L' u :=
    (Adjunction.homEquiv_unit _ _ _ _).symm
  have hu₂ : (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app B ≫
      (Scheme.Modules.pushforward f).map v =
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv B D' v :=
    (Adjunction.homEquiv_unit _ _ _ _).symm
  rw [hu₁, hu₂]

lemma pushforward_μ_app_top_tmul {X Y : Scheme.{0}} (r : X ⟶ Y) (L' D' : X.Modules)
    (l : Γ(L', ⊤)) (d : Γ(D', ⊤)) :
    let eL := (L'.presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top r)).op).hom
    let eD := (D'.presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top r)).op).hom
    let eLD := ((L' ⊗ D').presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top r).symm).op).hom
    eLD ((Functor.LaxMonoidal.μ (Scheme.Modules.pushforward r) L' D').app ⊤
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (X := Y) ⊤)
          ((Scheme.Modules.pushforward r).obj L') ((Scheme.Modules.pushforward r).obj D')).hom
          (eL l ⊗ₜ[Γ(Y, ⊤)] eD d))) =
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (X := X) ⊤) L' D').hom
        (l ⊗ₜ[Γ(X, ⊤)] d) := by
  intro eL eD eLD
  have htm := _root_.SheafOfModules.pushforward_μ_app_tmul r.toRingCatSheafHom L' D'
    (op (⊤ : Y.Opens)) (eL l) (eD d)
  have hnat := ((Functor.LaxMonoidal.μ (SheafOfModules.forget X.ringCatSheaf) L' D').naturality
    (eqToHom (Scheme.Hom.preimage_top r).symm).op)
  have h_res : (((SheafOfModules.forget X.ringCatSheaf).obj L' ⊗
        (SheafOfModules.forget X.ringCatSheaf).obj D').map
      (eqToHom (Scheme.Hom.preimage_top r).symm).op) (eL l ⊗ₜ[Γ(X, r ⁻¹ᵁ ⊤)] eD d) =
      l ⊗ₜ[Γ(X, ⊤)] d := by
    erw [PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul]
    have hl : L'.presheaf.map (eqToHom (Scheme.Hom.preimage_top r).symm).op (eL l) = l :=
      ConcreteCategory.congr_hom (L'.presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top r)).op).hom_inv_id l
    have hd : D'.presheaf.map (eqToHom (Scheme.Hom.preimage_top r).symm).op (eD d) = d :=
      ConcreteCategory.congr_hom (D'.presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top r)).op).hom_inv_id d
    erw [hl, hd]; rfl
  change eLD ((Functor.LaxMonoidal.μ (_root_.SheafOfModules.pushforward r.toRingCatSheafHom) L' D').val.app
    (op ⊤) _) = _
  have hnat2 := ConcreteCategory.congr_hom hnat (eL l ⊗ₜ[Γ(X, r ⁻¹ᵁ ⊤)] eD d)
  refine (congrArg eLD htm).trans (hnat2.symm.trans ?_)
  exact congrArg ((ModuleCat.restrictScalars _).map
    ((Functor.LaxMonoidal.μ (SheafOfModules.forget X.ringCatSheaf) L' D').app (op ⊤))) h_res |>.trans rfl

lemma pullback_unit_comp_pullbackComp_congr_top {X Y Z : Scheme.{0}}
    (r : X ⟶ Y) (f : Y ⟶ Z) (f₀ : X ⟶ Z) (hw : r ≫ f = f₀) (M : Z.Modules)
    {U : Z.Opens} (hfU : f ⁻¹ᵁ U = ⊤) (hf₀U : f₀ ⁻¹ᵁ U = ⊤) (s : Γ(M, U)) :
    let l_iso := (Scheme.Modules.pullbackComp r f).app M ≪≫ (Scheme.Modules.pullbackCongr hw).app M
    let N₀ := (Scheme.Modules.pullback f₀).obj M
    (N₀.presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top r).symm).op).hom
        (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ l_iso.hom).app ⊤
          (f.pullbackSectionsLE M U ⊤ hfU.ge s)) =
      f₀.pullbackSectionsLE M U ⊤ hf₀U.ge s := by
  intro l_iso N₀
  have hnat := NatTrans.naturality_apply l_iso.hom.mapPresheaf
    (eqToHom (Scheme.Hom.preimage_top r).symm).op
    ((Scheme.Hom.pullbackSections r ((Scheme.Modules.pullback f).obj M) ⊤)
      (f.pullbackSectionsLE M U ⊤ hfU.ge s))
  rw [Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.pushforward_map_app, ← Scheme.Hom.pullbackSections_apply]
  dsimp only [Functor.mapIso_hom]
  change N₀.presheaf.map (eqToHom (Scheme.Hom.preimage_top r).symm).op
      ((l_iso.hom.mapPresheaf.app (op (r ⁻¹ᵁ ⊤)))
        (r.pullbackSections ((Scheme.Modules.pullback f).obj M) ⊤
          (f.pullbackSectionsLE M U ⊤ hfU.ge s))) = _
  rw [← hnat]
  have hr_eq : ((Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback f).obj M)).presheaf.map
        (eqToHom (Scheme.Hom.preimage_top r).symm).op
        (r.pullbackSections ((Scheme.Modules.pullback f).obj M) ⊤
          (f.pullbackSectionsLE M U ⊤ hfU.ge s)) =
      r.pullbackSectionsLE ((Scheme.Modules.pullback f).obj M) ⊤ ⊤ r.preimage_top.ge
        (f.pullbackSectionsLE M U ⊤ hfU.ge s) := by
    conv_rhs => rw [Scheme.Hom.pullbackSectionsLE_apply]
    exact congrArg (fun φ : op (⊤ : X.Opens) ⟶ op (r ⁻¹ᵁ (⊤ : Y.Opens)) ↦
      ((Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback f).obj M)).presheaf.map φ
        (r.pullbackSections ((Scheme.Modules.pullback f).obj M) ⊤
          (f.pullbackSectionsLE M U ⊤ hfU.ge s))) (Subsingleton.elim _ _)
  change (l_iso.hom.app ⊤) (((Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback f).obj M)).presheaf.map
    (eqToHom (Scheme.Hom.preimage_top r).symm).op _) = _
  rw [hr_eq]
  change ((Scheme.Modules.pullbackCongr hw).hom.app M).app ⊤
      (((Scheme.Modules.pullbackComp r f).hom.app M).app ⊤
        (r.pullbackSectionsLE ((Scheme.Modules.pullback f).obj M) ⊤ ⊤ r.preimage_top.ge
          (f.pullbackSectionsLE M U ⊤ hfU.ge s))) = _
  rw [Scheme.Hom.pullbackSectionsLE_comp_hom]
  exact Scheme.Hom.pullbackSectionsLE_congr (r ≫ f) M U ⊤ _ hw s

lemma tildeGlobalLinearEquiv_chartTopEquiv {R₀ K : Type} [CommRing R₀] [IsDomain R₀]
    [IsIntegrallyClosed R₀] [Field K] [Algebra R₀ K] [IsFractionRing R₀ K]
    {a b : R₀} (e : root12Submodule R₀ K a ≃ₗ[R₀] root12Submodule R₀ K b)
    (x : root12Submodule R₀ K a) :
    tildeGlobalLinearEquiv e (chartTopEquiv R₀ (K := K) a x) =
      chartTopEquiv R₀ (K := K) b (e x) := by
  let M := ModuleCat.of R₀ (root12Submodule R₀ K a)
  let N := ModuleCat.of R₀ (root12Submodule R₀ K b)
  let f : M ⟶ N := e.toModuleIso.hom
  have h1 := tilde_map_val_app_toOpen (R := CommRingCat.of R₀) f ⊤ x
  exact h1

lemma chartTopEquiv_smul {R₀ K : Type} [CommRing R₀] [IsDomain R₀] [IsIntegrallyClosed R₀]
    [Field K] [Algebra R₀ K] [IsFractionRing R₀ K] (a : R₀) (c : R₀)
    (m : root12Submodule R₀ K a) :
    (Scheme.ΓSpecIso (.of R₀)).inv c • chartTopEquiv R₀ (K := K) a m =
      chartTopEquiv R₀ (K := K) a (c • m) := by
  let M : ModuleCat.{0} (CommRingCat.of R₀) := ModuleCat.of R₀ (root12Submodule R₀ K a)
  let t : (_root_.AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R₀)).obj (tilde M) :=
    (tilde.toOpen (R := CommRingCat.of R₀) M ⊤) m
  have h1 := (tilde M).moduleSpecΓAddEquiv_smul c t
  have h2 : c • t = (tilde.toOpen (R := CommRingCat.of R₀) M ⊤) (c • m) :=
    ((tilde.toOpen (R := CommRingCat.of R₀) M ⊤).hom.map_smul c m).symm
  rw [h2, Scheme.Modules.moduleSpecΓAddEquiv_toOpen_top M (c • m),
    Scheme.Modules.moduleSpecΓAddEquiv_toOpen_top M m] at h1
  exact h1.symm

end OverlapHelpers

section AbstractRoot12Shifts

variable {A_fin A_inf A_ov K : Type}
  [CommRing A_fin] [IsDomain A_fin] [IsIntegrallyClosed A_fin]
  [CommRing A_inf] [IsDomain A_inf] [IsIntegrallyClosed A_inf]
  [CommRing A_ov] [IsDomain A_ov] [IsIntegrallyClosed A_ov]
  [Field K] [Algebra A_fin K] [IsFractionRing A_fin K]
  [Algebra A_inf K] [IsFractionRing A_inf K]
  [Algebra A_ov K] [IsFractionRing A_ov K]

def absRoot12ShiftFin {aFin aFin' : A_fin} (haFin : aFin' = aFin) :
    root12Submodule A_fin K aFin ≃ₗ[A_fin] root12Submodule A_fin K aFin' where
  toFun x := ⟨x.1, by rw [haFin]; exact x.2⟩
  invFun y := ⟨y.1, by rw [← haFin]; exact y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def absRoot12ShiftOv (rFin : A_fin →+* A_ov) {aFin aFin' : A_fin} (haFin : aFin' = aFin) :
    root12Submodule A_ov K (rFin aFin) ≃ₗ[A_ov] root12Submodule A_ov K (rFin aFin') where
  toFun x := ⟨x.1, by rw [haFin]; exact x.2⟩
  invFun y := ⟨y.1, by rw [← haFin]; exact y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def absRoot12ShiftInf {aInf aInf' : A_inf} (j_ov j_ovInv : A_ov) (n : ℕ)
    (hj_mul : algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv = 1)
    (haInf : algebraMap A_inf K aInf' =
      algebraMap A_inf K aInf * (algebraMap A_ov K j_ovInv) ^ (12 * n)) :
    root12Submodule A_inf K aInf ≃ₗ[A_inf] root12Submodule A_inf K aInf' where
  toFun x := ⟨x.1 * (algebraMap A_ov K j_ov) ^ n, let ⟨r, hr⟩ := x.2; ⟨r, by
    have h1 : (x.1 * (algebraMap A_ov K j_ov) ^ n) ^ 12 * algebraMap A_inf K aInf' =
        x.1 ^ 12 * algebraMap A_inf K aInf *
          (algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv) ^ (12 * n) := by
      rw [haInf]; ring
    rw [h1, hr, hj_mul, one_pow, mul_one]⟩⟩
  invFun y := ⟨y.1 * (algebraMap A_ov K j_ovInv) ^ n, let ⟨r, hr⟩ := y.2; ⟨r, by
    have h_inv : algebraMap A_ov K j_ovInv * algebraMap A_ov K j_ov = 1 :=
      (mul_comm _ _).trans hj_mul
    have haInf_inv : algebraMap A_inf K aInf =
        algebraMap A_inf K aInf' * (algebraMap A_ov K j_ov) ^ (12 * n) := by
      rw [haInf, mul_assoc, ← mul_pow, h_inv, one_pow, mul_one]
    have h1 : (y.1 * (algebraMap A_ov K j_ovInv) ^ n) ^ 12 * algebraMap A_inf K aInf =
        y.1 ^ 12 * algebraMap A_inf K aInf' *
          (algebraMap A_ov K j_ovInv * algebraMap A_ov K j_ov) ^ (12 * n) := by
      rw [haInf_inv]; ring
    rw [h1, hr, h_inv, one_pow, mul_one]⟩⟩
  left_inv x := Subtype.ext (by
    change x.1 * _ ^ n * _ ^ n = x.1; rw [mul_assoc, ← mul_pow, hj_mul, one_pow, mul_one])
  right_inv y := Subtype.ext (by
    have h_inv : algebraMap A_ov K j_ovInv * algebraMap A_ov K j_ov = 1 :=
      (mul_comm _ _).trans hj_mul
    change y.1 * _ ^ n * _ ^ n = y.1; rw [mul_assoc, ← mul_pow, h_inv, one_pow, mul_one])
  map_add' _ _ := Subtype.ext (add_mul _ _ _)
  map_smul' c x := Subtype.ext (by
    simp only [RingHom.id_apply, SetLike.val_smul, Algebra.smul_def]; ring)

lemma pullback_chartGen_one_eq_smul_zero {R_base A_ov : Type} [CommRing R_base] [CommRing A_ov]
    {X₁ : Scheme.{0}} (ν₀ : Spec (.of A_ov) ⟶ projectiveLine R_base)
    (ν₁ : X₁ ⟶ projectiveLine R_base) (r : Spec (.of A_ov) ⟶ X₁) (hw : r ≫ ν₁ = ν₀)
    (hpre₀0 : ν₀ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (hpre₀1 : ν₀ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1) = ⊤)
    (hpre₁1 : ν₁ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1) = ⊤)
    (j_ov : A_ov)
    (hcoord_ov : ν₀.appLE
        (Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0))
        ⊤ hpre₀0.ge (projectiveLine.affineCoordinate R_base 0) =
      (Scheme.ΓSpecIso (.of A_ov)).inv j_ov)
    (n : ℕ) :
    let 𝒜 := homogeneousSubmodule R_base (Fin 2 → R_base)
    let U₀ : (projectiveLine R_base).Opens := Proj.basicOpen 𝒜 (projectiveLine.coord R_base 0)
    let U₁ : (projectiveLine R_base).Opens := Proj.basicOpen 𝒜 (projectiveLine.coord R_base 1)
    let s₀ := Proj.twistingSheaf.chartGenerator (n : ℤ) (projectiveLine.coord R_base 0) (projectiveLine.coord_mem R_base 0) U₀ le_rfl
    let s₁ := Proj.twistingSheaf.chartGenerator (n : ℤ) (projectiveLine.coord R_base 1) (projectiveLine.coord_mem R_base 1) U₁ le_rfl
    let l_iso := (Scheme.Modules.pullbackComp r ν₁).app (𝒪_proj1 R_base (n : ℤ)).obj ≪≫
      (Scheme.Modules.pullbackCongr hw).app (𝒪_proj1 R_base (n : ℤ)).obj
    let L₀ := (Scheme.Modules.pullback ν₀).obj (𝒪_proj1 R_base (n : ℤ)).obj
    (L₀.presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top r).symm).op).hom
        (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ l_iso.hom).app ⊤
          (ν₁.pullbackSectionsLE (𝒪_proj1 R_base (n : ℤ)).obj U₁ ⊤ hpre₁1.ge s₁)) =
      (Scheme.ΓSpecIso (.of A_ov)).inv (j_ov ^ n) •
        (ν₀.pullbackSectionsLE (𝒪_proj1 R_base (n : ℤ)).obj U₀ ⊤ hpre₀0.ge s₀) := by
  intro 𝒜 U₀ U₁ s₀ s₁ l_iso L₀
  let V : (projectiveLine R_base).Opens := U₀ ⊓ U₁
  have hpreV : ν₀ ⁻¹ᵁ V = ⊤ := by
    dsimp only [V, U₀, U₁, 𝒜]; rw [Scheme.Hom.preimage_inf, hpre₀0, hpre₀1, top_inf_eq]
  have hpb := pullback_unit_comp_pullbackComp_congr_top r ν₁ ν₀ hw
    (𝒪_proj1 R_base (n : ℤ)).obj hpre₁1 hpre₀1 s₁
  refine hpb.trans ?_
  have hres1 : ν₀.pullbackSectionsLE (𝒪_proj1 R_base (n : ℤ)).obj U₁ ⊤ hpre₀1.ge s₁ =
      ν₀.pullbackSectionsLE (𝒪_proj1 R_base (n : ℤ)).obj V ⊤ hpreV.ge
        ((𝒪_proj1 R_base (n : ℤ)).obj.presheaf.map (homOfLE (inf_le_right : V ≤ U₁)).op s₁) :=
    (Scheme.Hom.pullbackSectionsLE_map ν₀ (𝒪_proj1 R_base (n : ℤ)).obj U₁ ⊤ hpre₀1.ge
      (homOfLE (inf_le_right : V ≤ U₁)) hpreV.ge s₁).symm
  have hres0 : ν₀.pullbackSectionsLE (𝒪_proj1 R_base (n : ℤ)).obj U₀ ⊤ hpre₀0.ge s₀ =
      ν₀.pullbackSectionsLE (𝒪_proj1 R_base (n : ℤ)).obj V ⊤ hpreV.ge
        ((𝒪_proj1 R_base (n : ℤ)).obj.presheaf.map (homOfLE (inf_le_left : V ≤ U₀)).op s₀) :=
    (Scheme.Hom.pullbackSectionsLE_map ν₀ (𝒪_proj1 R_base (n : ℤ)).obj U₀ ⊤ hpre₀0.ge
      (homOfLE (inf_le_left : V ≤ U₀)) hpreV.ge s₀).symm
  rw [hres1]
  have hres_eq := congrArg (ν₀.pullbackSectionsLE (𝒪_proj1 R_base (n : ℤ)).obj V ⊤ hpreV.ge)
    (res_chartGenerator_one_eq_affineCoordinate_pow_smul R_base n V inf_le_left inf_le_right)
  have hsm := (ν₀.pullbackSectionsLE (𝒪_proj1 R_base (n : ℤ)).obj V ⊤ hpreV.ge).map_smulₛₗ
    ((projectiveLine R_base).presheaf.map (homOfLE (inf_le_left : V ≤ U₀)).op
      (projectiveLine.affineCoordinate R_base 0) ^ n)
    ((𝒪_proj1 R_base (n : ℤ)).obj.presheaf.map (homOfLE (inf_le_left : V ≤ U₀)).op s₀)
  refine hres_eq.trans ((hsm.trans (congrArg _ hres0.symm)).trans ?_)
  congr 1
  rw [map_pow]
  change (((projectiveLine R_base).presheaf.map (homOfLE (inf_le_left : V ≤ U₀)).op ≫
    ν₀.appLE V ⊤ hpreV.ge) (projectiveLine.affineCoordinate R_base 0)) ^ n = _
  rw [Scheme.Hom.map_appLE, hcoord_ov, ← map_pow]

end AbstractRoot12Shifts

end Lib.HilbertModularForms.Silliman.DegreeOne
