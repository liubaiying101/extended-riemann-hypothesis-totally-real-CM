module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolHodgeLineModel
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.HodgeLineLocalSections
import Mathlib.Tactic.Lemma

/-!
# Section-Level Local Model of `globalHodgeLine` on Affine Opens

`globalHodgeLineLocalModel`: the statement `GlobalHodgeLineLocalModel S A g`. For an affine open
`U ⊆ S` with chart `p_U = U.2.fromSpec`, the identification is
`s ↦ (e p_U) (p_U^* s)`, where `e` is the coherent family of isomorphisms
`p^* globalHodgeLine ≅ hodgeLine` provided by `exists_globalHodgeLine_with_data`. Compatibility
with restriction is the cocycle condition of `e` read on sections.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory
open Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

local macro "𝐅" : term => `(Descent.qcohPseudofunctor.{0})

/-- The cocycle condition of a coherent family `e` as in `exists_globalHodgeLine_with_data`, on
underlying morphisms of sheaves of modules. -/
lemma hodgeData_cocycle_modules {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (L : InvertibleSheaf S)
    (e : ∀ {R : CommRingCat.{0}} (p : Spec R ⟶ S),
      (𝐅.map p.op.toLoc).toFunctor.obj ((InvertibleSheaf.toQuasicoherent S).obj L) ≅
        qcohHodgeObj A g p)
    (he : ∀ {R₁ R₂ : CommRingCat.{0}} (p₁ : Spec R₁ ⟶ S) (p₂ : Spec R₂ ⟶ S)
      (φ : Spec R₂ ⟶ Spec R₁) (hφ : φ ≫ p₁ = p₂),
      (𝐅.map φ.op.toLoc).toFunctor.map (e p₁).hom ≫ (qcohHodgePullIso A g p₁ p₂ φ hφ).hom =
        (𝐅.mapComp' p₁.op.toLoc φ.op.toLoc p₂.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hφ])).inv.toNatTrans.app
            ((InvertibleSheaf.toQuasicoherent S).obj L) ≫ (e p₂).hom)
    {R₁ R₂ : CommRingCat.{0}} (p₁ : Spec R₁ ⟶ S) (p₂ : Spec R₂ ⟶ S)
    (φ : Spec R₂ ⟶ Spec R₁) (hφ : φ ≫ p₁ = p₂) :
    haveI := smooth_baseChange A g p₁
    haveI := smooth_baseChange A g p₂
    (Scheme.Modules.pullback φ).map ((e p₁).hom.hom : (Scheme.Modules.pullback p₁).obj L.obj ⟶
          (hodgeLine R₁ (A.baseChange p₁) g).obj) ≫
        (eqToHom (InvertibleSheaf.pullback_obj_obj φ (hodgeLine R₁ (A.baseChange p₁) g)) ≫
          (hodgeLinePullbackIso A g p₁ p₂ φ hφ).hom.hom) =
      (Scheme.Modules.pullbackComp φ p₁).hom.app L.obj ≫
        (Scheme.Modules.pullbackCongr hφ).hom.app L.obj ≫
        ((e p₂).hom.hom : (Scheme.Modules.pullback p₂).obj L.obj ⟶
          (hodgeLine R₂ (A.baseChange p₂) g).obj) := by
  have h := congrArg (fun k ↦ k.hom) (he p₁ p₂ φ hφ)
  have hm := Descent.qcohPseudofunctor_mapComp'_inv_toNatTrans_app_hom p₁ φ p₂ hφ
    ((InvertibleSheaf.toQuasicoherent S).obj L)
  exact h.trans ((congrArg (· ≫ (e p₂).hom.hom) hm).trans (Category.assoc _ _ _))

/-- **Section-level local model of `globalHodgeLine` on affine opens.** -/
theorem globalHodgeLineLocalModel (S : Scheme.{0}) (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] : GlobalHodgeLineLocalModel S A g := by
  obtain ⟨e, he⟩ := (exists_globalHodgeLine_with_data S A g).choose_spec
  let M : S.Modules := (globalHodgeLine S A g).obj
  let ε : ∀ U : S.affineOpens,
      (Scheme.Modules.pullback U.2.fromSpec).obj M ≅ (affineHodgeLine A g U).obj := fun U ↦
    (SheafOfModules.isQuasicoherent (Spec Γ(S, U.1)).ringCatSheaf).ι.mapIso (e U.2.fromSpec)
  have hle : ∀ U : S.affineOpens,
      (⊤ : (Spec Γ(S, U.1)).Opens) ≤ U.2.fromSpec ⁻¹ᵁ U.1 :=
    fun U ↦ U.2.fromSpec_preimage_self.ge
  refine ⟨fun U ↦ ((ε U).hom.app ⊤).hom.comp
      (U.2.fromSpec.pullbackSectionsLE M U.1 ⊤ (hle U)).toAddMonoidHom,
    fun U ↦ ?_, fun U r s ↦ ?_, fun U V hVU s ↦ ?_⟩
  · have : IsOpenImmersion U.2.fromSpec := (U.2 : IsAffineOpen U.1).isOpenImmersion_fromSpec
    exact (ConcreteCategory.bijective_of_isIso ((ε U).hom.app ⊤)).comp
      (bijective_pullbackSectionsLE_of_isOpenImmersion U.2.fromSpec M U.1
        (by rw [Scheme.Hom.image_top_eq_opensRange, U.2.opensRange_fromSpec]) (hle U))
  · show (ε U).hom.app ⊤ (U.2.fromSpec.pullbackSectionsLE M U.1 ⊤ (hle U) (r • s)) =
      (Scheme.ΓSpecIso Γ(S, U.1)).inv r •
        (ε U).hom.app ⊤ (U.2.fromSpec.pullbackSectionsLE M U.1 ⊤ (hle U) s)
    rw [map_smulₛₗ, Scheme.Modules.Hom.app_smul]
    exact congrArg (· • (ε U).hom.app ⊤ (U.2.fromSpec.pullbackSectionsLE M U.1 ⊤ (hle U) s))
      (congrArg (fun φ : Γ(S, U.1) ⟶ Γ(Spec Γ(S, U.1), ⊤) ↦ φ.hom r)
        (fromSpec_appLE_top U.2 (hle U)))
  · exact pullbackSections_restrict_of_cocycle M U.2.fromSpec V.2.fromSpec
      (affineRestrictSpec U V hVU) (affineRestrictSpec_fromSpec U V hVU) (ε U).hom (ε V).hom _
      (hodgeData_cocycle_modules A g (globalHodgeLine S A g) e he U.2.fromSpec V.2.fromSpec
        (affineRestrictSpec U V hVU) (affineRestrictSpec_fromSpec U V hVU))
      (homOfLE hVU) (hle U) (hle V) s

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
