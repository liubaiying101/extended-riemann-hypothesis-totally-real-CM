module

public import Lib.HilbertModularForms.Geometry.Engine.HodgeBundleSheaf
public import Lib.HilbertModularForms.Geometry.Engine.ProjSectionGlue
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Lib.HilbertModularForms.Geometry.Engine.HartogsExtension

/-!
# Global Hodge Section Multiplication, Localization Base Change, and Mod-`p` Short Exactness

Extends `HodgeBundleSheaf` (`hodgeLine`, `hodgeLinePow`) with:
1. Explicit bilinear section multiplication `hodgeLinePowMul` via `ProjSectionGlue.mulGlobalSections`.
2. Affine localization base-change isomorphisms (`Localization.Away f`) for gluing `ω_A` across
   affine covers of `U_ab^{norm}`.
3. Monomorphism and exactness of the mod-`p` sequence `0 → ℒ → ℒ → coker(· p) → 0` for any
   invertible sheaf `ℒ` on an integral scheme `Y` with `(p : Γ(Y, ⊤)) ≠ 0` (`AuxFullLevelGeom.hSE`).
4. Hartogs extension of `ω^{⊗k}`-sections and isomorphisms across codimension-`≥ 2` cusps.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

universe u

/-- Explicit bilinear section multiplication `Γ(ω^{⊗k₁}) →ₗ Γ(ω^{⊗k₂}) →ₗ Γ(ω^{⊗(k₁+k₂)})`
attached to an invertible sheaf `ω` on a scheme `X`. -/
def invertibleTensorPowMul {X : Scheme.{u}} (ω : InvertibleSheaf X) (k₁ k₂ : ℕ) :
    Γ((TauCeti.tensorPow ω k₁).obj, ⊤) →ₗ[Γ(X, ⊤)]
      Γ((TauCeti.tensorPow ω k₂).obj, ⊤) →ₗ[Γ(X, ⊤)]
        Γ((TauCeti.tensorPow ω (k₁ + k₂)).obj, ⊤) :=
  let e : (TauCeti.tensorPow ω (k₁ + k₂)).obj ≅
      (TauCeti.tensorPow ω k₁).obj ⊗ (TauCeti.tensorPow ω k₂).obj :=
    (InvertibleSheaf.nonempty_tensorPow_add_iso ω k₁ k₂).some ≪≫
      InvertibleSheaf.tensorProductObjIso _ _
  LinearMap.mk₂ Γ(X, ⊤)
    (fun s t ↦ (e.inv.app ⊤).hom
      (mulGlobalSections (TauCeti.tensorPow ω k₁).obj (TauCeti.tensorPow ω k₂).obj s t))
    (fun s₁ s₂ t ↦ by simp [map_add])
    (fun r s t ↦ by simp)
    (fun s t₁ t₂ ↦ by simp [map_add])
    (fun r s t ↦ by simp)

/-- Explicit bilinear multiplication on global sections of `hodgeLinePow R A g`. -/
def hodgeLinePowMul (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (g k₁ k₂ : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    Γ((hodgeLinePow R A g k₁).obj, ⊤) →ₗ[Γ(Spec (.of R), ⊤)]
      Γ((hodgeLinePow R A g k₂).obj, ⊤) →ₗ[Γ(Spec (.of R), ⊤)]
        Γ((hodgeLinePow R A g (k₁ + k₂)).obj, ⊤) :=
  invertibleTensorPowMul (hodgeLine R A g) k₁ k₂

theorem hodgeLine_localization_away_iso {R : Type u} [CommRing R] (f : R)
    (A : AbelianScheme (Spec (.of R))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    let j : Spec (.of (Localization.Away f)) ⟶ Spec (.of R) :=
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))
    haveI : SmoothOfRelativeDimension g (A.baseChange j).toOver.hom :=
      inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd A.toOver.hom j))
    Nonempty (((InvertibleSheaf.pullback j).obj (hodgeLine R A g)).obj ≅
      (hodgeLine (Localization.Away f) (A.baseChange j) g).obj) :=
  hodgeLine_baseChange_iso (S := Localization.Away f) A g

theorem hodgeLinePow_localization_away_iso {R : Type u} [CommRing R] (f : R)
    (A : AbelianScheme (Spec (.of R))) (g k : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    let j : Spec (.of (Localization.Away f)) ⟶ Spec (.of R) :=
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))
    haveI : SmoothOfRelativeDimension g (A.baseChange j).toOver.hom :=
      inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd A.toOver.hom j))
    Nonempty (((InvertibleSheaf.pullback j).obj (hodgeLinePow R A g k)).obj ≅
      (hodgeLinePow (Localization.Away f) (A.baseChange j) g k).obj) :=
  hodgeLinePow_baseChange_iso (S := Localization.Away f) A g k

theorem hodgeLinePow_tensorPow_iso (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (g m q : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    Nonempty ((TauCeti.tensorPow (hodgeLinePow R A g m) q).obj ≅
      (hodgeLinePow R A g (m * q)).obj) :=
  InvertibleSheaf.nonempty_tensorPow_tensorPow_iso (hodgeLine R A g) m q

theorem mono_globalSectionsSmul_of_isIntegral_invertible {Y : Scheme.{0}} [IsIntegral Y]
    (ℒ : InvertibleSheaf Y) {f : Γ(Y, ⊤)} (hf : f ≠ 0) :
    Mono (ℒ.obj.globalSectionsSmul f) := by
  refine mono_globalSectionsSmul_of_app_injective ℒ.obj f fun U ↦ ?_
  rw [injective_iff_map_eq_zero]
  intro s hs
  refine TopCat.Presheaf.section_ext ⟨ℒ.obj.presheaf, ℒ.obj.isSheaf⟩ U s 0 fun y hy ↦ ?_
  obtain ⟨V, t, hyV⟩ := AlgebraicGeometry.Scheme.Modules.exists_mem_trivialization ℒ.obj y
  have hyW : y ∈ U ⊓ V := ⟨hy, hyV⟩
  have hW : Nonempty (U ⊓ V : Y.Opens) := ⟨⟨y, hyW⟩⟩
  let jU : U ⊓ V ⟶ U := homOfLE inf_le_left
  let jV : U ⊓ V ⟶ V := homOfLE inf_le_right
  have hres : (Y.presheaf.map (U ⊓ V).leTop.op f) • (ℒ.obj.presheaf.map jU.op s) = 0 := by
    have hnat := ConcreteCategory.congr_hom ((ℒ.obj.globalSectionsSmul f).val.naturality jU.op) s
    change (ℒ.obj.globalSectionsSmul f).app (U ⊓ V) (ℒ.obj.presheaf.map jU.op s) =
      ℒ.obj.presheaf.map jU.op ((ℒ.obj.globalSectionsSmul f).app U s) at hnat
    rw [← ℒ.obj.smul_apply, ← Scheme.Modules.globalSectionsSmul_app, hnat, hs, map_zero]
  have hcoord : Y.presheaf.map (U ⊓ V).leTop.op f *
      AlgebraicGeometry.Scheme.Modules.trivializationCoordinate ℒ.obj t jV
        (ℒ.obj.presheaf.map jU.op s) = 0 := by
    have h2 := congrArg (AlgebraicGeometry.Scheme.Modules.trivializationCoordinate ℒ.obj t jV) hres
    rw [LinearEquiv.map_smul, map_zero, smul_eq_mul] at h2
    exact h2
  have hfW : Y.presheaf.map (U ⊓ V).leTop.op f ≠ 0 := fun h0 ↦
    hf (map_injective_of_isIntegral Y (U ⊓ V).leTop (h0.trans (map_zero _).symm))
  have hcs : AlgebraicGeometry.Scheme.Modules.trivializationCoordinate ℒ.obj t jV
      (ℒ.obj.presheaf.map jU.op s) = 0 :=
    (mul_eq_zero.mp hcoord).resolve_left hfW
  have hsW : ℒ.obj.presheaf.map jU.op s = 0 :=
    (AlgebraicGeometry.Scheme.Modules.trivializationCoordinate ℒ.obj t jV).injective
      (hcs.trans (map_zero _).symm)
  rw [← ℒ.obj.presheaf.germ_res_apply jU y hyW s, hsW, map_zero, map_zero]

theorem shortExact_mod_globalSection_of_isIntegral_invertible {Y : Scheme.{0}} [IsIntegral Y]
    (ℒ : InvertibleSheaf Y) {f : Γ(Y, ⊤)} (hf : f ≠ 0) :
    ∃ (g : ℒ.obj ⟶ ℒ.obj) (hz : g ≫ cokernel.π (ℒ.obj.globalSectionsSmul f) = 0),
      (ShortComplex.mk g (cokernel.π (ℒ.obj.globalSectionsSmul f)) hz).ShortExact := by
  have : Mono (ℒ.obj.globalSectionsSmul f) :=
    mono_globalSectionsSmul_of_isIntegral_invertible ℒ hf
  exact ⟨ℒ.obj.globalSectionsSmul f, cokernel.condition _,
    shortExact_globalSectionsSmul_cokernel ℒ.obj f⟩

theorem exists_unique_tensorPow_hartogs_extend {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsNormalScheme Y] (ω : InvertibleSheaf Y) (k : ℕ) (U : Y.Opens)
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) (sU : Γ((TauCeti.tensorPow ω k).obj, U)) :
    ∃! s : Γ((TauCeti.tensorPow ω k).obj, ⊤),
      (TauCeti.tensorPow ω k).obj.presheaf.map U.leTop.op s = sU :=
  hartogs_extend_section_unique (TauCeti.tensorPow ω k) U hcodim sU

end Lib.HilbertModularForms.Geometry.Engine
