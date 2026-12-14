module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueCuspCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueCuspMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueCuspStalks
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspMapO
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.LocalRetractCompletion
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.CompletedStalkEquiv
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspHartogs
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspHilbert
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeSheafO
import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.FormalCuspChartTransfer
import Mathlib.Tactic.Ext

/-!
# Formal Punctured-Cusp Transport and Cocycle Helpers

Scheme and module-sheaf transport utilities along punctured formal cusp spectra
`formalPuncturedCusp T I_aug`:
1. `formalCuspRingEquivOfAut` and `formalPuncturedCuspIsoOfRingEquiv`: induces ring and punctured
   scheme isomorphisms from an automorphism of `Y'` preserving `constCoeffHom`.
2. `pullbackPowUnitIso`, `formalCuspCocycleEnd`, `evalUnitEndTop`, `puncturedCuspGlobalRingHom`:
   weight-`k` cocycle evaluation for `SheafLinearization` on `H.ω`.
3. `range_adicCompletion_fromSpecStalk_subset` and `pullCuspSection`: restricts sections over
   open neighborhoods `W ∋ z` along `ι_z` and `triv_z`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing
  Limits MonoidalCategory NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section FormalPuncturedTransport

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Completed-stalk ring isomorphism induced by a scheme automorphism `f : Y ⟶ Y` sending
`z₁ ↦ z₂`, transported across `e₁ : Ô_{Y, z₁} ≃+* T₁` and `e₂ : Ô_{Y, z₂} ≃+* T₂`. -/
def formalCuspRingEquivOfAut {Y : Scheme.{0}} (f : Y ⟶ Y) [IsIso f] {z₁ z₂ : Y} (hz : f z₁ = z₂)
    {T₁ T₂ : Type} [CommRing T₁] [CommRing T₂]
    (e₁ : AdicCompletion (maximalIdeal (Y.presheaf.stalk z₁)) (Y.presheaf.stalk z₁) ≃+* T₁)
    (e₂ : AdicCompletion (maximalIdeal (Y.presheaf.stalk z₂)) (Y.presheaf.stalk z₂) ≃+* T₂) :
    T₂ ≃+* T₁ :=
  let φ_loc : Y.presheaf.stalk z₂ ≅ Y.presheaf.stalk z₁ :=
    eqToIso (congrArg Y.presheaf.stalk hz.symm) ≪≫ @asIso _ _ _ _ (f.stalkMap z₁) inferInstance
  have hloc2_f : IsLocalHom (f.stalkMap z₁).hom := inferInstance
  have hloc1 : IsLocalHom φ_loc.hom.hom := by
    change IsLocalHom ((eqToIso (congrArg Y.presheaf.stalk hz.symm)).hom ≫ f.stalkMap z₁).hom
    exact @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ hloc2_f (isLocalHom_stalk_eqToHom hz.symm)
  let hle1 : (maximalIdeal (Y.presheaf.stalk z₂)).map φ_loc.hom.hom ≤
      maximalIdeal (Y.presheaf.stalk z₁) :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      (mem_maximalIdeal _).mpr fun hu ↦
        (mem_maximalIdeal _).mp hx (hloc1.1 x hu)
  have hloc2 : IsLocalHom φ_loc.inv.hom := ⟨fun x hx ↦ by
    have h := hx.map φ_loc.hom.hom
    change IsUnit ((φ_loc.inv ≫ φ_loc.hom).hom x) at h
    rw [Iso.inv_hom_id] at h
    exact h⟩
  let hle2 : (maximalIdeal (Y.presheaf.stalk z₁)).map φ_loc.inv.hom ≤
      maximalIdeal (Y.presheaf.stalk z₂) :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      (mem_maximalIdeal _).mpr fun hu ↦
        (mem_maximalIdeal _).mp hx (hloc2.1 x hu)
  let φ_fwd := adicCompletionLiftQuotHom (maximalIdeal (Y.presheaf.stalk z₂))
    (maximalIdeal (Y.presheaf.stalk z₁)) φ_loc.hom.hom hle1
  let φ_bwd := adicCompletionLiftQuotHom (maximalIdeal (Y.presheaf.stalk z₁))
    (maximalIdeal (Y.presheaf.stalk z₂)) φ_loc.inv.hom hle2
  have hl : ∀ a, φ_bwd (φ_fwd a) = a := fun a ↦ by
    apply AdicCompletion.ext; intro n
    induction h : a.val n using Submodule.Quotient.induction_on with
    | H r =>
      have h1 := adicCompletionLiftQuotHom_val _ _ φ_loc.hom.hom hle1 a n r h
      have h2 := adicCompletionLiftQuotHom_val _ _ φ_loc.inv.hom hle2 (φ_fwd a) n (φ_loc.hom.hom r) h1
      have hcomp : φ_loc.inv.hom (φ_loc.hom.hom r) = r := by
        change (φ_loc.hom ≫ φ_loc.inv).hom r = r
        rw [Iso.hom_inv_id]; rfl
      rw [h2, hcomp, ← h]
  have hr : ∀ b, φ_fwd (φ_bwd b) = b := fun b ↦ by
    apply AdicCompletion.ext; intro n
    induction h : b.val n using Submodule.Quotient.induction_on with
    | H r =>
      have h1 := adicCompletionLiftQuotHom_val _ _ φ_loc.inv.hom hle2 b n r h
      have h2 := adicCompletionLiftQuotHom_val _ _ φ_loc.hom.hom hle1 (φ_bwd b) n (φ_loc.inv.hom r) h1
      have hcomp : φ_loc.hom.hom (φ_loc.inv.hom r) = r := by
        change (φ_loc.inv ≫ φ_loc.hom).hom r = r
        rw [Iso.inv_hom_id]; rfl
      rw [h2, hcomp, ← h]
  let φ_hat : AdicCompletion (maximalIdeal (Y.presheaf.stalk z₂)) (Y.presheaf.stalk z₂) ≃+*
      AdicCompletion (maximalIdeal (Y.presheaf.stalk z₁)) (Y.presheaf.stalk z₁) :=
    { toFun := φ_fwd
      invFun := φ_bwd
      left_inv := hl
      right_inv := hr
      map_add' := φ_fwd.map_add
      map_mul' := φ_fwd.map_mul }
  e₂.symm.trans (φ_hat.trans e₁)

theorem formalRingQ0Lat_mem_augIdeal_iff
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (A : Type) [CommRing A]
    (x : FormalRingQ0Lat L M_hi hL U hU hUL A) :
    x ∈ FormalRingQ0Lat.augIdeal A ↔ FormalRingQ0Lat.constCoeffHom A x = 0 :=
  Iff.rfl

/-- Punctured-cusp scheme isomorphism `U_form(T₁) ⟶ U_form(T₂)` induced by a ring isomorphism
`σ : T₂ ≃+* T₁` preserving `constCoeffHom` (hence mapping `augIdeal₂` onto `augIdeal₁`). -/
def formalPuncturedCuspIsoOfRingEquiv
    {L₁ L₂ : Submodule ℤ F} {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₁ : L₁ ≤ ((M₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₂ : L₂ ≤ ((M₂ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U₁ U₂ : Subgroup (𝓞 F)ˣ}
    {hU₁ : U₁ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hU₂ : U₂ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    {hUL₂ : ∀ u ∈ U₂, ∀ ν ∈ L₂, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₂}
    (A : Type) [CommRing A]
    (σ : FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A ≃+* FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ A)
    (hσ : ∀ x, FormalRingQ0Lat.constCoeffHom A (σ x) = FormalRingQ0Lat.constCoeffHom A x) :
    (formalPuncturedCusp (FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ A)
        (FormalRingQ0Lat.augIdeal A)).toScheme ⟶
      (formalPuncturedCusp (FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A)
        (FormalRingQ0Lat.augIdeal A)).toScheme :=
  let U_form₁ := formalPuncturedCusp (FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ A)
    (FormalRingQ0Lat.augIdeal A)
  let U_form₂ := formalPuncturedCusp (FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A)
    (FormalRingQ0Lat.augIdeal A)
  IsOpenImmersion.lift U_form₂.ι (U_form₁.ι ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)) <| by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change Spec.map (CommRingCat.ofHom σ.toRingHom) (U_form₁.ι x) ∈
      formalPuncturedCusp (FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A) (FormalRingQ0Lat.augIdeal A)
    rw [mem_formalPuncturedCusp_iff]
    intro hle
    apply (mem_formalPuncturedCusp_iff.mp x.2)
    intro y hy
    have hsy : σ.symm y ∈ FormalRingQ0Lat.augIdeal A := by
      rw [formalRingQ0Lat_mem_augIdeal_iff]
      rw [← hσ (σ.symm y), σ.apply_symm_apply]
      exact (formalRingQ0Lat_mem_augIdeal_iff A y).mp hy
    have hmem := hle hsy
    change σ (σ.symm y) ∈ (U_form₁.ι x).asIdeal at hmem
    rwa [σ.apply_symm_apply] at hmem

theorem formalPuncturedCuspIsoOfRingEquiv_comp_ι
    {L₁ L₂ : Submodule ℤ F} {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₁ : L₁ ≤ ((M₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₂ : L₂ ≤ ((M₂ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U₁ U₂ : Subgroup (𝓞 F)ˣ}
    {hU₁ : U₁ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hU₂ : U₂ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    {hUL₂ : ∀ u ∈ U₂, ∀ ν ∈ L₂, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₂}
    (A : Type) [CommRing A]
    (σ : FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A ≃+* FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ A)
    (hσ : ∀ x, FormalRingQ0Lat.constCoeffHom A (σ x) = FormalRingQ0Lat.constCoeffHom A x) :
    formalPuncturedCuspIsoOfRingEquiv A σ hσ ≫ (formalPuncturedCusp _ _).ι =
      (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) :=
  IsOpenImmersion.lift_fac _ _ _

/-- Canonical isomorphism `(TauCeti.tensorPow U m).obj ≅ 𝟙_ X.Modules` induced by a
trivialization `hU : U.obj ≅ 𝟙_ X.Modules`. -/
def tensorPowUnitObjIso {X : Scheme.{0}} (U : InvertibleSheaf X)
    (hU : U.obj ≅ (𝟙_ X.Modules : _)) :
    (m : ℕ) → (TauCeti.tensorPow U m).obj ≅ (𝟙_ X.Modules : _)
  | 0 => eqToIso ((InvertibleSheaf.tensorPow_obj U 0).trans (TauCeti.tensorPow_zero U.obj))
  | m + 1 =>
    eqToIso ((InvertibleSheaf.tensorPow_obj U (m + 1)).trans
      ((TauCeti.tensorPow_succ U.obj m).trans
        (congrArg (U.obj ⊗ ·) (InvertibleSheaf.tensorPow_obj U m).symm))) ≪≫
      tensorIso hU (tensorPowUnitObjIso U hU m) ≪≫
      leftUnitor (𝟙_ X.Modules)

/-- Canonical isomorphism `f^* (L^{⊗ m}) ≅ (f^* L)^{⊗ m}` on underlying `X.Modules`. -/
def pullbackTensorPowObjIso {X Y : Scheme.{0}} (f : X ⟶ Y) (L : InvertibleSheaf Y) :
    (m : ℕ) → (Scheme.Modules.pullback f).obj ((TauCeti.tensorPow L m).obj) ≅
      (TauCeti.tensorPow ((InvertibleSheaf.pullback f).obj L) m).obj
  | 0 =>
    (Scheme.Modules.pullback f).mapIso
      (eqToIso ((InvertibleSheaf.tensorPow_obj L 0).trans (TauCeti.tensorPow_zero L.obj))) ≪≫
      Scheme.Modules.pullbackObjUnitIso f ≪≫
      eqToIso ((TauCeti.tensorPow_zero _).symm.trans (InvertibleSheaf.tensorPow_obj _ 0).symm)
  | m + 1 =>
    (Scheme.Modules.pullback f).mapIso (eqToIso ((InvertibleSheaf.tensorPow_obj L (m + 1)).trans
      ((TauCeti.tensorPow_succ L.obj m).trans
        (congrArg (L.obj ⊗ ·) (InvertibleSheaf.tensorPow_obj L m).symm)))) ≪≫
      (Functor.Monoidal.μIso (Scheme.Modules.pullback f) L.obj (TauCeti.tensorPow L m).obj).symm ≪≫
      tensorIso (eqToIso (InvertibleSheaf.pullback_obj_obj f L).symm)
        (pullbackTensorPowObjIso f L m) ≪≫
      eqToIso ((congrArg (((InvertibleSheaf.pullback f).obj L).obj ⊗ ·)
        (InvertibleSheaf.tensorPow_obj ((InvertibleSheaf.pullback f).obj L) m)).trans
        ((TauCeti.tensorPow_succ _ m).symm.trans (InvertibleSheaf.tensorPow_obj _ (m + 1)).symm))

/-- Canonical isomorphism `((pullback pZ).obj (ω^{⊗ k})).obj ≅ 𝟙_ Z.Modules` induced by
`trivZ : (InvertibleSheaf.pullback pZ).obj ω ≅ InvertibleSheaf.trivial Z`. -/
def pullbackPowUnitIso {U' Z : Scheme.{0}} {ω : InvertibleSheaf U'}
    (pZ : Z ⟶ U') (trivZ : (InvertibleSheaf.pullback pZ).obj ω ≅ InvertibleSheaf.trivial Z)
    (k : ℕ) :
    (Scheme.Modules.pullback pZ).obj (TauCeti.tensorPow ω k).obj ≅ (𝟙_ Z.Modules : Z.Modules) :=
  let triv_unit : ((InvertibleSheaf.pullback pZ).obj ω).obj ≅ (𝟙_ Z.Modules : Z.Modules) :=
    ((SheafOfModules.isInvertible Z).ι.mapIso (trivZ ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z))
  pullbackTensorPowObjIso pZ ω k ≪≫ tensorPowUnitObjIso _ triv_unit k

/-- Endomorphism of `𝟙_ Z₁.Modules` encoding the `(lin.tensorPow k)`-cocycle comparing `triv₂`
(pulled back along `τ`) and `triv₁` for `g : G` satisfying `ι₁ ≫ σU g⁻¹ = τ ≫ ι₂`. -/
def formalCuspCocycleEnd {U' : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ω : InvertibleSheaf U'} (lin : SheafLinearization σU ω.obj) (k : ℕ) (g : G)
    {Z₁ Z₂ : Scheme.{0}} (ι₁ : Z₁ ⟶ U') (ι₂ : Z₂ ⟶ U') (τ : Z₁ ⟶ Z₂)
    (hτ : τ ≫ ι₂ = ι₁ ≫ (σU g⁻¹).asIso.hom)
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj ω ≅ InvertibleSheaf.trivial Z₁)
    (triv₂ : (InvertibleSheaf.pullback ι₂).obj ω ≅ InvertibleSheaf.trivial Z₂) :
    (𝟙_ Z₁.Modules : Z₁.Modules) ⟶ (𝟙_ Z₁.Modules : Z₁.Modules) :=
  let e_unit := (Scheme.Modules.pullbackObjUnitIso τ).symm.hom
  let e_pow2 := (Scheme.Modules.pullback τ).map (pullbackPowUnitIso ι₂ triv₂ k).inv
  let e_comp := (Scheme.Modules.pullbackComp τ ι₂).hom.app (TauCeti.tensorPow ω k).obj ≫
    (Scheme.Modules.pullbackCongr hτ).hom.app (TauCeti.tensorPow ω k).obj ≫
    (Scheme.Modules.pullbackComp ι₁ (σU g⁻¹).asIso.hom).inv.app (TauCeti.tensorPow ω k).obj
  let e_β := (Scheme.Modules.pullback ι₁).map ((lin.tensorPow k).β g)
  let e_pow1 := (pullbackPowUnitIso ι₁ triv₁ k).hom
  e_unit ≫ e_pow2 ≫ e_comp ≫ e_β ≫ e_pow1

/-- Evaluates a `Z₁`-module endomorphism of `𝟙_ Z₁.Modules` at `1 : Γ(Z₁, ⊤)`. -/
def evalUnitEndTop {Z₁ : Scheme.{0}}
    (φ : (𝟙_ Z₁.Modules : Z₁.Modules) ⟶ (𝟙_ Z₁.Modules : Z₁.Modules)) : Γ(Z₁, ⊤) :=
  φ.app ⊤ (1 : Γ(Z₁, ⊤))

/-- Canonical ring homomorphism `T →+* Γ((formalPuncturedCusp T I_aug).toScheme, ⊤)`. -/
def puncturedCuspGlobalRingHom (T : Type) [CommRing T] (I_aug : Ideal T) :
    T →+* Γ((formalPuncturedCusp T I_aug).toScheme, ⊤) :=
  ((formalPuncturedCusp T I_aug).ι.appTop).hom.comp (Scheme.ΓSpecIso (.of T)).inv.hom

/-- `formalPuncturedCuspIsoOfRingEquiv` intertwines `ι₁, ι₂` with `restrictAction L.σY' H.hU'_inv g⁻¹`. -/
theorem formalPuncturedCuspIsoOfAut_comp_ι
    {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
    (g : L.G) {z₁ z₂ : L.Y'} (hz : ((L.σY' g⁻¹).asIso.hom) z₁ = z₂)
    {L₁ L₂ : Submodule ℤ F} {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₁ : L₁ ≤ ((M₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₂ : L₂ ≤ ((M₂ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U₁ U₂ : Subgroup (𝓞 F)ˣ}
    {hU₁ : U₁ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hU₂ : U₂ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    {hUL₂ : ∀ u ∈ U₂, ∀ ν ∈ L₂, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₂}
    (A : Type) [CommRing A]
    (e₁ : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z₁)) (L.Y'.presheaf.stalk z₁) ≃+*
      FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ A)
    (e₂ : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z₂)) (L.Y'.presheaf.stalk z₂) ≃+*
      FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A)
    (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom A
        (formalCuspRingEquivOfAut ((L.σY' g⁻¹).asIso.hom) hz e₁ e₂ x) =
      FormalRingQ0Lat.constCoeffHom A x)
    (ι₁ : (formalPuncturedCusp (FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ A)
        (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (ι₂ : (formalPuncturedCusp (FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A)
        (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (hι₁ : ι₁ ≫ H.U'.ι =
      (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom (e₁.toRingHom.comp
        (algebraMap (L.Y'.presheaf.stalk z₁) _))) ≫ L.Y'.fromSpecStalk z₁)
    (hι₂ : ι₂ ≫ H.U'.ι =
      (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom (e₂.toRingHom.comp
        (algebraMap (L.Y'.presheaf.stalk z₂) _))) ≫ L.Y'.fromSpecStalk z₂) :
    formalPuncturedCuspIsoOfRingEquiv A (formalCuspRingEquivOfAut ((L.σY' g⁻¹).asIso.hom) hz e₁ e₂)
        hconst ≫ ι₂ =
      ι₁ ≫ (restrictAction L.σY' H.hU'_inv g⁻¹).asIso.hom := by
  let f := ((L.σY' g⁻¹).asIso.hom : L.Y' ⟶ L.Y')
  let τ := formalPuncturedCuspIsoOfRingEquiv A
    (formalCuspRingEquivOfAut f hz e₁ e₂) hconst
  rw [← cancel_mono H.U'.ι, Category.assoc, hι₂, Category.assoc,
    restrictAction_hom_ι L.σY' H.hU'_inv g⁻¹, ← Category.assoc ι₁, hι₁]
  rw [← Category.assoc τ, formalPuncturedCuspIsoOfRingEquiv_comp_ι A _ hconst]
  simp only [Category.assoc]
  congr 1
  have hnat : (Spec.map (CommRingCat.ofHom ((eqToIso (congrArg L.Y'.presheaf.stalk hz.symm) ≪≫
      @asIso _ _ _ _ (f.stalkMap z₁) inferInstance).hom.hom)) ≫ L.Y'.fromSpecStalk z₂) =
      L.Y'.fromSpecStalk z₁ ≫ f := by
    have hst : Spec.map (f.stalkMap z₁) ≫ L.Y'.fromSpecStalk (f z₁) = L.Y'.fromSpecStalk z₁ ≫ f :=
      Scheme.SpecMap_stalkMap_fromSpecStalk f
    have hinv : (Spec.map (CommRingCat.ofHom ((eqToIso (congrArg L.Y'.presheaf.stalk hz.symm) ≪≫
        @asIso _ _ _ _ (f.stalkMap z₁) inferInstance).hom.hom)) ≫ L.Y'.fromSpecStalk z₂) =
        Spec.map (f.stalkMap z₁) ≫ L.Y'.fromSpecStalk (f z₁) := by
      cases hz
      rw [eqToIso_refl, Iso.refl_trans]
      rfl
    exact hinv.trans hst
  dsimp only [f] at hnat
  rw [← hnat, ← Category.assoc (Spec.map _), ← Category.assoc (Spec.map _), ← Spec.map_comp,
    ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext; intro r
  change (formalCuspRingEquivOfAut f hz e₁ e₂) (e₂ (algebraMap (L.Y'.presheaf.stalk z₂) _ r)) =
    e₁ (algebraMap (L.Y'.presheaf.stalk z₁) _ ((eqToIso (congrArg L.Y'.presheaf.stalk hz.symm) ≪≫
      @asIso _ _ _ _ (f.stalkMap z₁) inferInstance).hom.hom r))
  dsimp only [formalCuspRingEquivOfAut, RingEquiv.trans_apply]
  rw [e₂.symm_apply_apply]
  congr 1

/-- Points in the image of `Spec(Ô_{Y, z}) → Spec(𝒪_{Y, z}) → Y` lie in any open neighborhood `W` of `z`. -/
theorem range_adicCompletion_fromSpecStalk_subset {Y : Scheme.{0}} (z : Y) (W : Y.Opens)
    (hzW : z ∈ W) (T : Type) [CommRing T]
    (e : AdicCompletion (maximalIdeal (Y.presheaf.stalk z)) (Y.presheaf.stalk z) ≃+* T)
    {Z : Scheme.{0}} (j : Z ⟶ Spec (.of T)) :
    Set.range ((j ≫ Spec.map (CommRingCat.ofHom (e.toRingHom.comp
        (algebraMap (Y.presheaf.stalk z) _))) ≫ Y.fromSpecStalk z).base) ⊆ (W : Set Y) := by
  obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hzW₀, hW₀W⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hzW W.isOpen
  have hfs := hW₀.fromSpecStalk_eq_fromSpecStalk hzW₀
  dsimp only [IsAffineOpen.fromSpecStalk] at hfs
  rintro _ ⟨u, rfl⟩
  change (Y.fromSpecStalk z) _ ∈ W
  rw [← hfs, Scheme.Hom.comp_apply]
  exact hW₀W (hW₀.range_fromSpec.le ⟨_, rfl⟩)

/-- Pullback of a section of `H.ω^{⊗ k}` over `(H.U'.ι ⁻¹ᵁ W)` along `ι_z : U_form ⟶ H.U'`
trivialized by `triv_z`, whenever `z ∈ W` and `hι_z` holds. -/
def pullCuspSection {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
    {z : L.Y'} {W : L.Y'.Opens} (hzW : z ∈ W)
    {T : Type} [CommRing T] {I_aug : Ideal T}
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) ≃+* T)
    (ι_z : (formalPuncturedCusp T I_aug).toScheme ⟶ H.U'.toScheme)
    (hι_z : ι_z ≫ H.U'.ι =
      (formalPuncturedCusp T I_aug).ι ≫
        Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))) ≫
        L.Y'.fromSpecStalk z)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H.ω ≅ InvertibleSheaf.trivial _)
    (k : ℕ) (s : Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ W)) :
    Γ((formalPuncturedCusp T I_aug).toScheme, ⊤) :=
  let U_form := formalPuncturedCusp T I_aug
  let W_U : H.U'.toScheme.Opens := H.U'.ι ⁻¹ᵁ W
  have hpre : (⊤ : U_form.toScheme.Opens) = ι_z ⁻¹ᵁ W_U := by
    ext u
    refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
    have hmem : H.U'.ι (ι_z u) ∈ W := by
      have hcomp := congrArg (fun f : U_form.toScheme ⟶ L.Y' ↦ f u) hι_z
      change H.U'.ι (ι_z u) = _ at hcomp
      rw [hcomp]
      exact range_adicCompletion_fromSpecStalk_subset z W hzW T e U_form.ι ⟨u, rfl⟩
    exact hmem
  let ℳ := (TauCeti.tensorPow H.ω k).obj
  let s_pb : Γ((Scheme.Modules.pullback ι_z).obj ℳ, ⊤) :=
    ((Scheme.Modules.pullback ι_z).obj ℳ).presheaf.map (eqToHom hpre).op
      (((Scheme.Modules.pullbackPushforwardAdjunction ι_z).unit.app ℳ).app W_U s)
  (pullbackPowUnitIso ι_z triv_z k).hom.app ⊤ s_pb

/-- Converts global sections of `(formalPuncturedCusp T I_aug).toScheme` to
`Γ(Spec (.of T), formalPuncturedCusp T I_aug)`. -/
def puncturedCuspToSpecSections (T : Type) [CommRing T] (I_aug : Ideal T) :
    Γ((formalPuncturedCusp T I_aug).toScheme, ⊤) ≃+*
      Γ(Spec (.of T), formalPuncturedCusp T I_aug) :=
  let U_form := formalPuncturedCusp T I_aug
  have himg : U_form.ι ''ᵁ ⊤ = U_form := by
    rw [Scheme.Hom.image_top_eq_opensRange, U_form.opensRange_ι]
  let iso : Γ((formalPuncturedCusp T I_aug).toScheme, ⊤) ≅
      Γ(Spec (.of T), formalPuncturedCusp T I_aug) :=
    (U_form.ι.appIso ⊤).symm ≪≫ (Spec (.of T)).presheaf.mapIso (eqToIso himg.symm).op
  { toFun := iso.hom
    invFun := iso.inv
    left_inv := fun x ↦ ConcreteCategory.congr_hom iso.hom_inv_id x
    right_inv := fun x ↦ ConcreteCategory.congr_hom iso.inv_hom_id x
    map_add' := iso.hom.hom.map_add
    map_mul' := iso.hom.hom.map_mul }

/-- Canonical `O'`-ring equivalence `cuspPointRing O' s z ≃+* FractionRing O'` when `s z` is the
generic point of `Spec (.of O')`. -/
def cuspGenericPointRingEquiv (O' : Type) [CommRing O'] [IsDomain O']
    {Y : Scheme.{0}} (s : Y ⟶ Spec (.of O')) (z : Y)
    (hz : s z = genericPoint (Spec (.of O'))) :
    cuspPointRing O' s z ≃+* FractionRing O' := by
  have hbot : (cuspPointPrime O' s z).asIdeal = ⊥ := by
    change (s z).asIdeal = ⊥
    rw [hz, genericPoint_eq_bot_of_affine (.of O')]
    rfl
  have hp : (cuspPointPrime O' s z).asIdeal.primeCompl = nonZeroDivisors O' := by
    ext x
    change x ∉ (cuspPointPrime O' s z).asIdeal ↔ x ∈ nonZeroDivisors O'
    rw [hbot]
    simp [mem_nonZeroDivisors_iff_ne_zero]
  have hloc : IsLocalization (nonZeroDivisors O') (cuspPointRing O' s z) := by
    rw [← hp]; infer_instance
  let _ := hloc
  exact (IsLocalization.algEquiv (nonZeroDivisors O') (cuspPointRing O' s z)
    (FractionRing O')).toRingEquiv

end FormalPuncturedTransport

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
