module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.MinorSeries.CotangentChartMor
import Mathlib.Tactic.Lemma

/-!
# Chart Wedge Pullback over Arbitrary Base Rings (`CotangentChartPullback`)

Generalises `eta_rel_app_cotangent` and `pullback_chartHodgeSection` from `ℂ` to arbitrary
commutative rings `R'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
  MonoidalCategory Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New
open scoped Classical nonZeroDivisors

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section GenChartPullback

lemma landsIn_iff_preimage_eq_top_gen {X S : Scheme.{0}} (f : X ⟶ S) (U : S.Opens) :
    New.LandsIn f U ↔ f ⁻¹ᵁ U = ⊤ :=
  ⟨fun h ↦ eq_top_iff.mpr fun x _ ↦ h (Set.mem_univ x),
   fun h x _ ↦ show x ∈ f ⁻¹ᵁ U by rw [h]; trivial⟩

lemma eta_rel_app_cotangent_gen {R R' : Type} [CommRing R] [CommRing R']
    (A : AbelianScheme (Spec (.of R))) (U : A.toScheme.Opens)
    (φ : Spec (.of R') ⟶ Spec (.of R)) (hV : New.LandsIn φ (A.zeroSection ⁻¹ᵁ U))
    (B : AbelianScheme (Spec (.of R'))) (p_φ : B.toScheme ⟶ A.toScheme)
    (H : IsPullback p_φ B.toOver.hom A.toOver.hom φ)
    (hz : B.zeroSection ≫ p_φ = φ ≫ A.zeroSection)
    (hB_top : B.zeroSection ⁻¹ᵁ (p_φ ⁻¹ᵁ U) = ⊤) (x : Γ(A.toScheme, U)) :
    let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    let _ : B.toScheme.Over (Spec (.of R')) := ⟨B.toOver.hom⟩
    let _ : Algebra R R' := (Spec.preimage φ).hom.toAlgebra
    let ΩA := A.toScheme.relativeDifferentials R
    Scheme.Modules.Hom.app (chartEtaRelGen A φ B p_φ H hz) ⊤
      (φ.pullbackSectionsLE ((Scheme.Modules.pullback A.zeroSection).obj ΩA)
        (A.zeroSection ⁻¹ᵁ U) ⊤ ((landsIn_iff_preimage_eq_top_gen φ (A.zeroSection ⁻¹ᵁ U)).mp hV).ge
        (A.zeroSection.pullbackSections ΩA U ((A.toScheme.universalDerivation R).d (X := op U) x))) =
      ((Scheme.Modules.pullback B.zeroSection).obj (B.toScheme.relativeDifferentials R')).presheaf.map
        (eqToHom hB_top.symm).op
        (B.zeroSection.pullbackSections (B.toScheme.relativeDifferentials R') (p_φ ⁻¹ᵁ U)
          ((B.toScheme.universalDerivation R').d (X := op (p_φ ⁻¹ᵁ U)) (p_φ.app U x))) := by
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let _ : B.toScheme.Over (Spec (.of R')) := ⟨B.toOver.hom⟩
  let _ : Algebra R R' := (Spec.preimage φ).hom.toAlgebra
  let H' := isPullback_of_spec_gen H
  let ΩA := A.toScheme.relativeDifferentials R
  let d := (A.toScheme.universalDerivation R).d (X := op U) x
  have h1 := Scheme.Hom.pullbackSectionsLE_comp_hom A.zeroSection ΩA U φ (A.zeroSection ⁻¹ᵁ U)
    le_rfl ((landsIn_iff_preimage_eq_top_gen φ (A.zeroSection ⁻¹ᵁ U)).mp hV).ge d
  have h2 := Scheme.Hom.pullbackSectionsLE_congr (φ ≫ A.zeroSection) ΩA U ⊤
    ((landsIn_iff_preimage_eq_top_gen (φ ≫ A.zeroSection) U).mp (by rwa [← New.landsIn_preimage])).ge
    hz.symm d
  have h3 := Scheme.Hom.pullbackSectionsLE_comp p_φ ΩA U B.zeroSection (p_φ ⁻¹ᵁ U) le_rfl
    hB_top.ge d
  dsimp only [chartEtaRelGen]
  have happ : ∀ {M N P : (Spec (.of R')).Modules} (α : M ⟶ N) (β : N ⟶ P) (s : Γ(M, ⊤)),
      Scheme.Modules.Hom.app (α ≫ β) ⊤ s =
        Scheme.Modules.Hom.app β ⊤ (Scheme.Modules.Hom.app α ⊤ s) := fun _ _ _ ↦ rfl
  erw [happ, happ, happ, ← Scheme.Hom.pullbackSectionsLE_self, h1, h2, h3,
    Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_naturality]
  dsimp only [ΩA, d]
  erw [relativeDifferentialsPullbackHom_app_pullbackSections_d H'.toCommSq U x,
    Scheme.Hom.pullbackSectionsLE_apply]
  rfl

/-- Pullback of `chartHodgeSection` along `φ : Spec (.of R') ⟶ Spec (.of R)` agrees under
`hodgeLineMapIso` with `detPullbackIso R' B g` applied to the exterior wedge of pulled-back
chart differentials. -/
theorem pullback_chartHodgeSection_gen {R R' : Type} [CommRing R] [CommRing R']
    (A : AbelianScheme (Spec (.of R))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (U : A.toScheme.Opens) (f : Fin g → Γ(A.toScheme, U))
    (φ : Spec (.of R') ⟶ Spec (.of R)) (hV : New.LandsIn φ (A.zeroSection ⁻¹ᵁ U))
    (B : AbelianScheme (Spec (.of R'))) [SmoothOfRelativeDimension g B.toOver.hom]
    (p_φ : B.toScheme ⟶ A.toScheme) (H : IsPullback p_φ B.toOver.hom A.toOver.hom φ)
    (hz : B.zeroSection ≫ p_φ = φ ≫ A.zeroSection) :
    let _ : B.toScheme.Over (Spec (.of R')) := ⟨B.toOver.hom⟩
    let hB_top : B.zeroSection ⁻¹ᵁ (p_φ ⁻¹ᵁ U) = ⊤ :=
      (landsIn_iff_preimage_eq_top_gen B.zeroSection (p_φ ⁻¹ᵁ U)).mp
        (by rwa [New.landsIn_preimage, hz, ← New.landsIn_preimage])
    Scheme.Modules.Hom.app ((eqToIso (InvertibleSheaf.pullback_obj_obj φ (hodgeLine R A g)).symm ≪≫
        (SheafOfModules.isInvertible _).ι.mapIso (hodgeLineMapIso g φ p_φ H hz)).hom) ⊤
      (φ.pullbackSectionsLE (hodgeLine R A g).obj (A.zeroSection ⁻¹ᵁ U) ⊤
        ((landsIn_iff_preimage_eq_top_gen φ (A.zeroSection ⁻¹ᵁ U)).mp hV).ge
        (chartHodgeSection R A g U f)) =
      Scheme.Modules.Hom.app (detPullbackIso R' B g).hom ⊤
        (((Scheme.Modules.pullback B.zeroSection).obj
            (B.toScheme.relativeDifferentials R')).exteriorPowerMk
          (R := (Spec (.of R')).sheaf) (op ⊤) fun j ↦
          ((Scheme.Modules.pullback B.zeroSection).obj
            (B.toScheme.relativeDifferentials R')).presheaf.map (eqToHom hB_top.symm).op
            (B.zeroSection.pullbackSections (B.toScheme.relativeDifferentials R') (p_φ ⁻¹ᵁ U)
              ((B.toScheme.universalDerivation R').d (X := op (p_φ ⁻¹ᵁ U)) (p_φ.app U (f j))))) := by
  intro _ hB_top
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let _ : B.toScheme.Over (Spec (.of R')) := ⟨B.toOver.hom⟩
  have _ : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
  have _ : SmoothOfRelativeDimension g (B.toScheme ↘ Spec (.of R')) := ‹_›
  let _ : Algebra R R' := (Spec.preimage φ).hom.toAlgebra
  have hinj : Function.Injective (Scheme.Modules.Hom.app (detPullbackIso R' B g).inv ⊤) :=
    fun x y hxy ↦ by
      have hx := congrArg (Scheme.Modules.Hom.app (detPullbackIso R' B g).hom ⊤) hxy
      erw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← Scheme.Modules.Hom.comp_app, (detPullbackIso R' B g).inv_hom_id,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply, ConcreteCategory.id_apply] at hx
      exact hx
  apply hinj
  conv_rhs =>
    erw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      (detPullbackIso R' B g).hom_inv_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  let ΩA := A.toScheme.relativeDifferentials R
  let df : Fin g → Γ((Scheme.Modules.pullback A.zeroSection).obj ΩA, A.zeroSection ⁻¹ᵁ U) :=
    fun j ↦ A.zeroSection.pullbackSections ΩA U ((A.toScheme.universalDerivation R).d (X := op U) (f j))
  let hle := ((landsIn_iff_preimage_eq_top_gen φ (A.zeroSection ⁻¹ᵁ U)).mp hV).ge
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
  have happ3 : ∀ {M₁ M₂ M₃ M₄ N₁ : (Spec (.of R')).Modules}
      {a : M₁ ⟶ M₂} {b : M₂ ⟶ M₃} {c : M₃ ⟶ M₄} {p : M₁ ⟶ N₁} {q : N₁ ⟶ M₄},
      a ≫ b ≫ c = p ≫ q → ∀ x : Γ(M₁, ⊤),
      Scheme.Modules.Hom.app c ⊤ (Scheme.Modules.Hom.app b ⊤ (Scheme.Modules.Hom.app a ⊤ x)) =
        Scheme.Modules.Hom.app q ⊤ (Scheme.Modules.Hom.app p ⊤ x) :=
    fun h x ↦ congrArg (fun α ↦ Scheme.Modules.Hom.app α ⊤ x) h
  have h_app := happ3 (pullback_chart_hcomp_mor_gen A g φ B p_φ H hz) s₀
  rw [h_app, pullbackExteriorPowerComparison_app_pullbackSectionsLE_mk φ g
    ((Scheme.Modules.pullback A.zeroSection).obj ΩA) (A.zeroSection ⁻¹ᵁ U) ⊤ hle df]
  have hexmk := SheafOfModules.exteriorPower_map_val_app_mk (R := (Spec (.of R')).sheaf) g
    (chartEtaRelGen A φ B p_φ H hz) (op ⊤)
    (fun j ↦ φ.pullbackSectionsLE ((Scheme.Modules.pullback A.zeroSection).obj ΩA)
      (A.zeroSection ⁻¹ᵁ U) ⊤ hle (df j))
  change Scheme.Modules.Hom.app
    ((SheafOfModules.exteriorPower (Spec (.of R')).sheaf g).map (chartEtaRelGen A φ B p_φ H hz))
    ⊤ _ = _ at hexmk
  rw [hexmk]
  congr 1; funext j
  exact eta_rel_app_cotangent_gen A U φ hV B p_φ H hz hB_top (f j)

end GenChartPullback

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme