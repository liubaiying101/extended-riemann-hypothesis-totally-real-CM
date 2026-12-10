module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartHodgeSection
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartHodgeMor

/-!
# Pullback & Complex Evaluation of Chart Differential Wedges (`ChartHodgePullback`)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.PointFn
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

variable {F : Type} [Field F] [NumberField F]

/-- Pullback of `chartHodgeSection` along `φ : Spec (.of ℂ) ⟶ Spec (.of R)` agrees under
`hodgeLineMapIso` with `hodgeAlternatingWedge` on `cotangentPullbackD`. -/
theorem pullback_chartHodgeSection {R : Type} [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] (U : A.toScheme.Opens)
    (f : Fin g → Γ(A.toScheme, U)) (φ : Spec (.of ℂ) ⟶ Spec (.of R))
    (hV : New.LandsIn φ (A.zeroSection ⁻¹ᵁ U))
    (B : AbelianScheme (Spec (.of ℂ))) [New.AddObj B.toOver]
    [SmoothOfRelativeDimension g B.toOver.hom] (p_φ : B.toScheme ⟶ A.toScheme)
    (H : IsPullback p_φ B.toOver.hom A.toOver.hom φ)
    (hz : B.zeroSection ≫ p_φ = φ ≫ A.zeroSection) :
    let hB_top : B.zeroSection ⁻¹ᵁ (p_φ ⁻¹ᵁ U) = ⊤ :=
      (landsIn_iff_preimage_eq_top B.zeroSection (p_φ ⁻¹ᵁ U)).mp
        (by rwa [New.landsIn_preimage, hz, ← New.landsIn_preimage])
    ((eqToIso (InvertibleSheaf.pullback_obj_obj φ (hodgeLine R A g)).symm ≪≫
        (SheafOfModules.isInvertible _).ι.mapIso (hodgeLineMapIso g φ p_φ H hz)).hom.app ⊤)
      (φ.pullbackSectionsLE (hodgeLine R A g).obj (A.zeroSection ⁻¹ᵁ U) ⊤
        ((landsIn_iff_preimage_eq_top φ (A.zeroSection ⁻¹ᵁ U)).mp hV).ge
        (chartHodgeSection R A g U f)) =
      hodgeAlternatingWedge B g fun j ↦
        (cotangentAtZero B).presheaf.map (eqToHom hB_top.symm).op
          (cotangentPullbackD B (p_φ ⁻¹ᵁ U) (p_φ.app U (f j))) := by
  intro hB_top
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let _ : B.toScheme.Over (Spec (.of ℂ)) := ⟨B.toOver.hom⟩
  have _ : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
  have _ : SmoothOfRelativeDimension g (B.toScheme ↘ Spec (.of ℂ)) := ‹_›
  let _ : Algebra R ℂ := (Spec.preimage φ).hom.toAlgebra
  apply (ConcreteCategory.bijective_of_isIso
    ((Scheme.Modules.sectionsFunctor ⊤).mapIso (cotangentDetIso B g)).inv).1
  have hR_eq : (Scheme.Modules.Hom.app (cotangentDetIso B g).inv ⊤)
      (hodgeAlternatingWedge B g fun j ↦
        (cotangentAtZero B).presheaf.map (eqToHom hB_top.symm).op
          (cotangentPullbackD B (p_φ ⁻¹ᵁ U) (p_φ.app U (f j)))) =
      (cotangentAtZero B).exteriorPowerMk (R := (Spec (.of ℂ)).sheaf) (op ⊤) fun j ↦
        (cotangentAtZero B).presheaf.map (eqToHom hB_top.symm).op
          (cotangentPullbackD B (p_φ ⁻¹ᵁ U) (p_φ.app U (f j))) := by
    dsimp only [hodgeAlternatingWedge]
    have hc : ∀ {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N) (V : X.Opens) (x : Γ(M, V)),
        Scheme.Modules.Hom.app e.inv V (Scheme.Modules.Hom.app e.hom V x) = x := by
      intro X M N e V x
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.hom_inv_id,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    have hmk : (cotangentAtZero B).exteriorPowerAlternatingMap (R := (Spec (.of ℂ)).sheaf) g (op ⊤)
        (fun j ↦ (cotangentAtZero B).presheaf.map (eqToHom hB_top.symm).op
          (cotangentPullbackD B (p_φ ⁻¹ᵁ U) (p_φ.app U (f j)))) =
        (cotangentAtZero B).exteriorPowerMk (R := (Spec (.of ℂ)).sheaf) (op ⊤)
          (fun j ↦ (cotangentAtZero B).presheaf.map (eqToHom hB_top.symm).op
            (cotangentPullbackD B (p_φ ⁻¹ᵁ U) (p_φ.app U (f j)))) :=
      SheafOfModules.exteriorPowerAlternatingMap_apply _ _ _ _
    change Scheme.Modules.Hom.app (cotangentDetIso B g).inv ⊤
      (Scheme.Modules.Hom.app (cotangentDetIso B g).hom ⊤
        ((cotangentAtZero B).exteriorPowerAlternatingMap (R := (Spec (.of ℂ)).sheaf) g (op ⊤) _)) = _
    erw [hmk]
    exact hc (cotangentDetIso B g) ⊤ _
  change (Scheme.Modules.Hom.app (cotangentDetIso B g).inv ⊤) _ =
    (Scheme.Modules.Hom.app (cotangentDetIso B g).inv ⊤) _
  rw [hR_eq, ← detPullbackIso_ℂ B g]
  let ΩA := A.toScheme.relativeDifferentials R
  let df : Fin g → Γ((Scheme.Modules.pullback A.zeroSection).obj ΩA, A.zeroSection ⁻¹ᵁ U) :=
    fun j ↦ A.zeroSection.pullbackSections ΩA U ((A.toScheme.universalDerivation R).d (X := op U) (f j))
  let hle := ((landsIn_iff_preimage_eq_top φ (A.zeroSection ⁻¹ᵁ U)).mp hV).ge
  let s₀ := φ.pullbackSectionsLE _ (A.zeroSection ⁻¹ᵁ U) ⊤ hle
    (((Scheme.Modules.pullback A.zeroSection).obj ΩA).exteriorPowerMk
      (R := (Spec (.of R)).sheaf) (op (A.zeroSection ⁻¹ᵁ U)) df)
  have hnat_chart : φ.pullbackSectionsLE (hodgeLine R A g).obj (A.zeroSection ⁻¹ᵁ U) ⊤ hle
      (chartHodgeSection R A g U f) =
      Scheme.Modules.Hom.app ((Scheme.Modules.pullback φ).map (detPullbackIso R A g).hom) ⊤ s₀ := by
    dsimp only [chartHodgeSection, s₀, df]
    exact (Scheme.Hom.pullbackSectionsLE_naturality _ _ _ _ _ _ _).symm
  rw [hnat_chart]
  dsimp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, ObjectProperty.ι_map]
  have happ3 : ∀ {M₁ M₂ M₃ M₄ N₁ : (Spec (.of ℂ)).Modules}
      {a : M₁ ⟶ M₂} {b : M₂ ⟶ M₃} {c : M₃ ⟶ M₄} {p : M₁ ⟶ N₁} {q : N₁ ⟶ M₄},
      a ≫ b ≫ c = p ≫ q → ∀ x : Γ(M₁, ⊤),
      Scheme.Modules.Hom.app c ⊤ (Scheme.Modules.Hom.app b ⊤ (Scheme.Modules.Hom.app a ⊤ x)) =
        Scheme.Modules.Hom.app q ⊤ (Scheme.Modules.Hom.app p ⊤ x) :=
    fun h x ↦ congrArg (fun α ↦ Scheme.Modules.Hom.app α ⊤ x) h
  have h_app := happ3 (pullback_chart_hcomp_mor A g φ B p_φ H hz) s₀
  rw [h_app, pullbackExteriorPowerComparison_app_pullbackSectionsLE_mk φ g
    ((Scheme.Modules.pullback A.zeroSection).obj ΩA) (A.zeroSection ⁻¹ᵁ U) ⊤ hle df]
  have hexmk := SheafOfModules.exteriorPower_map_val_app_mk (R := (Spec (.of ℂ)).sheaf) g
    (chartEtaRel A φ B p_φ H hz) (op ⊤)
    (fun j ↦ φ.pullbackSectionsLE ((Scheme.Modules.pullback A.zeroSection).obj ΩA)
      (A.zeroSection ⁻¹ᵁ U) ⊤ hle (df j))
  change Scheme.Modules.Hom.app
    ((SheafOfModules.exteriorPower (Spec (.of ℂ)).sheaf g).map (chartEtaRel A φ B p_φ H hz))
    ⊤ _ = _ at hexmk
  rw [hexmk]
  congr 1; funext j
  exact eta_rel_app_cotangent A U φ hV B p_φ H hz hB_top (f j)

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
