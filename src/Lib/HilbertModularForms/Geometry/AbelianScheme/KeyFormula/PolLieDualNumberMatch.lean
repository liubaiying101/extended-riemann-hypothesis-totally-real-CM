module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieDualNumberAut
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange

/-!
# Matching Dual-Number Translation Automorphisms with `lieToPolDer`
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory MonObj Opposite TopologicalSpace DualNumber TrivSqZeroExt
open TauCeti TauCeti.AlgebraicGeometry Lib.HilbertModularForms.Geometry.Crystalline
open scoped DualNumber

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section ExtendToAllOpens

lemma pullbackSectionsLE_zero_open_eq {K : Type} [Field K]
    (B : AbelianScheme (Spec (.of K))) (v : lieAlg K B) :
    let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
    let y₀ := dualNumberPointOfLie_scheme K B v
    let g := dualNumberDeformationOver K B.toScheme ≫ y₀
    let g₀ := B.toOver.hom ≫ B.zeroSection
    have hg_over : g ≫ B.toOver.hom = dualNumberDeformationProj K B.toScheme ≫ B.toOver.hom := by
      rw [Category.assoc, dualNumberPointOfLie_scheme_over]
      exact pullback.condition.symm
    have hg₀ : dualNumberIncl K B.toScheme ≫ g = g₀ := by
      have h2 : dualNumberBaseIncl K ≫ y₀ = B.zeroSection := by
        dsimp only [y₀]; rw [← dualNumberPointOfLie_left_fst K B v]
        exact dualNumberPointOfLie_spec_incl K B v
      rw [← Category.assoc,
        show dualNumberIncl K B.toScheme ≫ dualNumberDeformationOver K B.toScheme =
          B.toOver.hom ≫ dualNumberBaseIncl K from dualNumberDeformationι_snd B.toOver.hom,
        Category.assoc, h2]
    let φ₁ := dualNumberLiftCotangentHom g g₀ hg_over hg₀
    let φ₂ : (Scheme.Modules.pullback g₀).obj (B.toScheme.relativeDifferentials K) ⟶
        𝟙_ B.toScheme.Modules :=
      (Scheme.Modules.pullbackComp B.toOver.hom B.zeroSection).inv.app _ ≫
        (Scheme.Modules.pullback B.toOver.hom).map (hodgeDualSheafHom K B v) ≫
        (Scheme.Modules.pullbackObjUnitIso B.toOver.hom).hom
    have hg₀_U : (⊤ : B.toScheme.Opens) ≤ g₀ ⁻¹ᵁ (zeroAffineOpen B).1 := by
      rw [show g₀ = B.toOver.hom ≫ B.zeroSection from rfl, Scheme.Hom.comp_preimage]
      exact (top_unique (Scheme.Hom.preimage_mono (f := B.toOver.hom)
        (zeroSection_preimage_zeroAffineOpen B))).ge
    ∀ (s : Γ(B.toScheme, (zeroAffineOpen B).1)),
      φ₁.app ⊤ (g₀.pullbackSectionsLE (B.toScheme.relativeDifferentials K)
          (zeroAffineOpen B).1 ⊤ hg₀_U
          ((B.toScheme.universalDerivation K).d (X := op (zeroAffineOpen B).1) s)) =
        φ₂.app ⊤ (g₀.pullbackSectionsLE (B.toScheme.relativeDifferentials K)
          (zeroAffineOpen B).1 ⊤ hg₀_U
          ((B.toScheme.universalDerivation K).d (X := op (zeroAffineOpen B).1) s)) := by
  intro _ y₀ g g₀ hg_over hg₀ φ₁ φ₂ hle s
  have hg₀_U : g₀ ⁻¹ᵁ (zeroAffineOpen B).1 = ⊤ := top_unique hle
  let x' := g₀.pullbackSectionsLE (B.toScheme.relativeDifferentials K)
    (zeroAffineOpen B).1 ⊤ hg₀_U.ge
    ((B.toScheme.universalDerivation K).d (X := op (zeroAffineOpen B).1) s)
  have h_eq := dualNumberLiftCotangentHom_zeroSection_comp_point_U B v s
  have h_back : ((Scheme.Modules.pullback g₀).obj
        (B.toScheme.relativeDifferentials K)).presheaf.map (eqToHom hg₀_U).op x' =
      g₀.pullbackSections (B.toScheme.relativeDifferentials K) (zeroAffineOpen B).1
        ((B.toScheme.universalDerivation K).d (X := op (zeroAffineOpen B).1) s) := by
    dsimp only [x']
    erw [Scheme.Hom.pullbackSectionsLE_apply]
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
      Subsingleton.elim (eqToHom hg₀_U ≫ homOfLE _) (𝟙 _), op_id,
      CategoryTheory.Functor.map_id]
    rfl
  rw [← h_back] at h_eq
  have hn1 := PresheafOfModules.naturality_apply φ₁.val (eqToHom hg₀_U).op x'
  have hn2 := PresheafOfModules.naturality_apply φ₂.val (eqToHom hg₀_U).op x'
  change φ₁.app (g₀ ⁻¹ᵁ (zeroAffineOpen B).1) _ = φ₂.app (g₀ ⁻¹ᵁ (zeroAffineOpen B).1) _ at h_eq
  erw [hn1, hn2] at h_eq
  exact (ConcreteCategory.bijective_of_isIso
    ((𝟙_ B.toScheme.Modules).presheaf.map (eqToHom hg₀_U).op)).injective h_eq

lemma dualNumberLiftCotangentHom_zeroSection_comp_point {K : Type} [Field K]
    (B : AbelianScheme (Spec (.of K))) (v : lieAlg K B) :
    let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
    let y₀ := dualNumberPointOfLie_scheme K B v
    let g := dualNumberDeformationOver K B.toScheme ≫ y₀
    let g₀ := B.toOver.hom ≫ B.zeroSection
    have hg_over : g ≫ B.toOver.hom = dualNumberDeformationProj K B.toScheme ≫ B.toOver.hom := by
      rw [Category.assoc, dualNumberPointOfLie_scheme_over]
      exact pullback.condition.symm
    have hg₀ : dualNumberIncl K B.toScheme ≫ g = g₀ := by
      have h2 : dualNumberBaseIncl K ≫ y₀ = B.zeroSection := by
        dsimp only [y₀]; rw [← dualNumberPointOfLie_left_fst K B v]
        exact dualNumberPointOfLie_spec_incl K B v
      rw [← Category.assoc,
        show dualNumberIncl K B.toScheme ≫ dualNumberDeformationOver K B.toScheme =
          B.toOver.hom ≫ dualNumberBaseIncl K from dualNumberDeformationι_snd B.toOver.hom,
        Category.assoc, h2]
    dualNumberLiftCotangentHom g g₀ hg_over hg₀ =
      (Scheme.Modules.pullbackComp B.toOver.hom B.zeroSection).inv.app
          (B.toScheme.relativeDifferentials K) ≫
        (Scheme.Modules.pullback B.toOver.hom).map (hodgeDualSheafHom K B v) ≫
        (Scheme.Modules.pullbackObjUnitIso B.toOver.hom).hom := by
  intro _ y₀ g g₀ hg_over hg₀
  let φ₁ := dualNumberLiftCotangentHom g g₀ hg_over hg₀
  let φ₂ : (Scheme.Modules.pullback g₀).obj (B.toScheme.relativeDifferentials K) ⟶
      𝟙_ B.toScheme.Modules :=
    (Scheme.Modules.pullbackComp B.toOver.hom B.zeroSection).inv.app _ ≫
      (Scheme.Modules.pullback B.toOver.hom).map (hodgeDualSheafHom K B v) ≫
      (Scheme.Modules.pullbackObjUnitIso B.toOver.hom).hom
  apply pullback_relativeDifferentials_hom_ext
  intro V b
  rcases zero_open_preimage_eq_bot_or_top B V with hbot | htop
  · have hg₀_bot : g₀ ⁻¹ᵁ V = ⊥ := by
      rw [show g₀ = B.toOver.hom ≫ B.zeroSection from rfl, Scheme.Hom.comp_preimage, hbot,
        Scheme.Hom.preimage_bot]
    exact (pullback_unit_subsingleton_of_eq_bot hg₀_bot).elim _ _
  · let U := zeroAffineOpen B
    let x₀ : B.toScheme := B.zeroSection.base ⟨⊥, Ideal.isPrime_bot⟩
    have hx₀V : x₀ ∈ V := show (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of K)) ∈ B.zeroSection ⁻¹ᵁ V from
      htop.symm ▸ trivial
    have hx₀U : x₀ ∈ U.1 := zeroAffineOpen_mem_zero B ⟨⊥, Ideal.isPrime_bot⟩
    obtain ⟨p₀, hp₀⟩ : x₀ ∈ Set.range U.2.fromSpec.base := by rw [U.2.range_fromSpec]; exact hx₀U
    have hp₀_mem : p₀ ∈ U.2.fromSpec.base ⁻¹' ((V ⊓ U.1 : B.toScheme.Opens) : Set B.toScheme) := by
      simpa [hp₀] using And.intro hx₀V hx₀U
    obtain ⟨_, hw, hpf, hfVU⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp₀_mem
      ((V ⊓ U.1).isOpen.preimage U.2.fromSpec.continuous)
    obtain ⟨_, ⟨f, rfl⟩, rfl⟩ := hw
    let D : B.toScheme.Opens := B.toScheme.basicOpen f
    have hDU : D ≤ U.1 := B.toScheme.basicOpen_le f
    have hD_eq : U.2.fromSpec ⁻¹ᵁ D = PrimeSpectrum.basicOpen f := U.2.fromSpec_preimage_basicOpen f
    have hDV : D ≤ V := fun z hzD ↦ by
      obtain ⟨q, rfl⟩ : z ∈ Set.range U.2.fromSpec.base := by rw [U.2.range_fromSpec]; exact hDU hzD
      exact (hfVU (show q ∈ PrimeSpectrum.basicOpen f by rw [← hD_eq]; exact hzD)).1
    have hx₀D : x₀ ∈ D := by
      rw [← hp₀]
      change p₀ ∈ U.2.fromSpec ⁻¹ᵁ D
      rw [hD_eq]
      exact hpf
    have hD_top : B.zeroSection ⁻¹ᵁ D = ⊤ := by
      rcases zero_open_preimage_eq_bot_or_top B D with h | h
      · exfalso
        have : (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of K)) ∈ B.zeroSection ⁻¹ᵁ D := hx₀D
        rw [h] at this; exact this
      · exact h
    have hg₀_D : g₀ ⁻¹ᵁ D = ⊤ := by
      rw [show g₀ = B.toOver.hom ≫ B.zeroSection from rfl, Scheme.Hom.comp_preimage, hD_top,
        Scheme.Hom.preimage_top]
    have hg₀_V : g₀ ⁻¹ᵁ V = ⊤ := by
      rw [show g₀ = B.toOver.hom ≫ B.zeroSection from rfl, Scheme.Hom.comp_preimage, htop,
        Scheme.Hom.preimage_top]
    let res := (B.toScheme.presheaf.map (homOfLE hDU).op).hom
    let : Algebra Γ(B.toScheme, U.1) Γ(B.toScheme, D) := res.toAlgebra
    have : IsLocalization.Away f Γ(B.toScheme, D) := U.2.isLocalization_basicOpen f
    let bD : Γ(B.toScheme, D) := (B.toScheme.presheaf.map (homOfLE hDV).op).hom b
    obtain ⟨⟨s, t⟩, hsn⟩ := IsLocalization.surj (Submonoid.powers f) bD
    obtain ⟨n, hn⟩ := t.2
    have hsn' : bD * res (f ^ n) = res s := by
      have hsn_eq : bD * res t = res s := by simpa [RingHom.algebraMap_toAlgebra] using hsn
      rw [← hn] at hsn_eq
      exact hsn_eq
    have hd_eq : (B.toScheme.universalDerivation K).d (X := op D) (res s) =
        bD • (B.toScheme.universalDerivation K).d (X := op D) (res (f ^ n)) +
          res (f ^ n) • (B.toScheme.universalDerivation K).d (X := op D) bD := by
      rw [← hsn', (B.toScheme.universalDerivation K).d_mul]
    have hd_map (a : Γ(B.toScheme, U.1)) :
        (B.toScheme.universalDerivation K).d (X := op D) (res a) =
          (B.toScheme.relativeDifferentials K).presheaf.map (homOfLE hDU).op
            ((B.toScheme.universalDerivation K).d (X := op U.1) a) := by
      erw [(B.toScheme.universalDerivation K).d_map (homOfLE hDU).op a]
      rfl
    have hg₀_U : (⊤ : B.toScheme.Opens) ≤ g₀ ⁻¹ᵁ U.1 := by
      rw [show g₀ = B.toOver.hom ≫ B.zeroSection from rfl, Scheme.Hom.comp_preimage]
      exact (top_unique (Scheme.Hom.preimage_mono (f := B.toOver.hom)
        (zeroSection_preimage_zeroAffineOpen B))).ge
    have hg₀_eq (a : Γ(B.toScheme, U.1)) :
        φ₁.app ⊤ (g₀.pullbackSectionsLE (B.toScheme.relativeDifferentials K) D ⊤ hg₀_D.ge
            ((B.toScheme.universalDerivation K).d (X := op D) (res a))) =
          φ₂.app ⊤ (g₀.pullbackSectionsLE (B.toScheme.relativeDifferentials K) D ⊤ hg₀_D.ge
            ((B.toScheme.universalDerivation K).d (X := op D) (res a))) := by
      rw [hd_map a]
      have hpb := g₀.pullbackSectionsLE_map (B.toScheme.relativeDifferentials K) U.1 ⊤ hg₀_U
        (homOfLE hDU) hg₀_D.ge ((B.toScheme.universalDerivation K).d (X := op U.1) a)
      erw [hpb]
      exact pullbackSectionsLE_zero_open_eq B v a
    have heval := congrArg (g₀.pullbackSectionsLE (B.toScheme.relativeDifferentials K) D ⊤ hg₀_D.ge)
      hd_eq
    erw [map_add, map_smulₛₗ, map_smulₛₗ] at heval
    have h1 := congrArg (φ₁.app ⊤) heval
    have h2 := congrArg (φ₂.app ⊤) heval
    rw [map_add, φ₁.app_smul, φ₁.app_smul] at h1
    rw [map_add, φ₂.app_smul, φ₂.app_smul] at h2
    have hsum := h1.symm.trans ((hg₀_eq s).trans h2)
    rw [hg₀_eq (f ^ n)] at hsum
    have hcancel := add_left_cancel hsum
    have hc : IsUnit ((g₀.appLE D ⊤ hg₀_D.ge).hom (res (f ^ n))) := by
      rw [map_pow]
      exact ((IsLocalization.Away.algebraMap_isUnit (S := Γ(B.toScheme, D)) f).pow n).map _
    have hbD_eq : φ₁.app ⊤ (g₀.pullbackSectionsLE (B.toScheme.relativeDifferentials K) D ⊤ hg₀_D.ge
          ((B.toScheme.universalDerivation K).d (X := op D) bD)) =
        φ₂.app ⊤ (g₀.pullbackSectionsLE (B.toScheme.relativeDifferentials K) D ⊤ hg₀_D.ge
          ((B.toScheme.universalDerivation K).d (X := op D) bD)) := by
      let z := g₀.pullbackSectionsLE (B.toScheme.relativeDifferentials K) D ⊤ hg₀_D.ge
        ((B.toScheme.universalDerivation K).d (X := op D) bD)
      let y₁ : Γ(B.toScheme, ⊤) := φ₁.app ⊤ z
      let y₂ : Γ(B.toScheme, ⊤) := φ₂.app ⊤ z
      change (hc.unit : Γ(B.toScheme, ⊤)) * y₁ = (hc.unit : Γ(B.toScheme, ⊤)) * y₂ at hcancel
      have hinv := congrArg (((hc.unit⁻¹ : Γ(B.toScheme, ⊤)ˣ) : Γ(B.toScheme, ⊤)) * ·) hcancel
      rw [← _root_.mul_assoc, ← _root_.mul_assoc] at hinv
      erw [hc.unit.inv_val, _root_.one_mul, _root_.one_mul] at hinv
      exact hinv
    have hbD_map : g₀.pullbackSectionsLE (B.toScheme.relativeDifferentials K) D ⊤ hg₀_D.ge
          ((B.toScheme.universalDerivation K).d (X := op D) bD) =
        g₀.pullbackSectionsLE (B.toScheme.relativeDifferentials K) V ⊤ hg₀_V.ge
          ((B.toScheme.universalDerivation K).d (X := op V) b) := by
      have hd_b : (B.toScheme.universalDerivation K).d (X := op D) bD =
          (B.toScheme.relativeDifferentials K).presheaf.map (homOfLE hDV).op
            ((B.toScheme.universalDerivation K).d (X := op V) b) := by
        erw [(B.toScheme.universalDerivation K).d_map (homOfLE hDV).op b]; rfl
      rw [hd_b]
      exact g₀.pullbackSectionsLE_map (B.toScheme.relativeDifferentials K) V ⊤ hg₀_V.ge
        (homOfLE hDV) hg₀_D.ge ((B.toScheme.universalDerivation K).d (X := op V) b)
    rw [hbD_map] at hbD_eq
    have h_back (ψ : (Scheme.Modules.pullback g₀).obj (B.toScheme.relativeDifferentials K) ⟶
          𝟙_ B.toScheme.Modules) :
        ψ.app (g₀ ⁻¹ᵁ V) (g₀.pullbackSections (B.toScheme.relativeDifferentials K) V
          ((B.toScheme.universalDerivation K).d (X := op V) b)) =
          ((𝟙_ B.toScheme.Modules).presheaf.map (eqToHom hg₀_V).op)
            (ψ.app ⊤ (g₀.pullbackSectionsLE (B.toScheme.relativeDifferentials K) V ⊤ hg₀_V.ge
              ((B.toScheme.universalDerivation K).d (X := op V) b))) := by
      have hsec : ((Scheme.Modules.pullback g₀).obj
            (B.toScheme.relativeDifferentials K)).presheaf.map (eqToHom hg₀_V).op
            (g₀.pullbackSectionsLE (B.toScheme.relativeDifferentials K) V ⊤ hg₀_V.ge
              ((B.toScheme.universalDerivation K).d (X := op V) b)) =
          g₀.pullbackSections (B.toScheme.relativeDifferentials K) V
            ((B.toScheme.universalDerivation K).d (X := op V) b) := by
        erw [Scheme.Hom.pullbackSectionsLE_apply]
        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
          Subsingleton.elim (eqToHom hg₀_V ≫ homOfLE _) (𝟙 _), op_id,
          CategoryTheory.Functor.map_id]
        rfl
      rw [← hsec]
      exact PresheafOfModules.naturality_apply ψ.val (eqToHom hg₀_V).op _
    rw [h_back φ₁, h_back φ₂, hbD_eq]

end ExtendToAllOpens

section MatchTheorem

private lemma dualNumberLiftCotangentHom_congr {K : Type} [Field K]
    {X Z : Scheme.{0}} [X.Over (Spec (.of K))] [Z.Over (Spec (.of K))]
    {g₁ g₂ : dualNumberDeformationScheme K X ⟶ Z} (hg : g₁ = g₂) (g₀ : X ⟶ Z)
    (hg₁_over : g₁ ≫ (Z ↘ Spec (.of K)) = dualNumberDeformationProj K X ≫ (X ↘ Spec (.of K)))
    (hg₁_0 : dualNumberIncl K X ≫ g₁ = g₀) :
    dualNumberLiftCotangentHom g₁ g₀ hg₁_over hg₁_0 =
      dualNumberLiftCotangentHom g₂ g₀ (hg ▸ hg₁_over) (hg ▸ hg₁_0) := by
  subst hg; rfl

theorem cotangentHomOfInfinitesimalAut_autOfDualNumberPoint_dualNumberPointOfLie
    {K : Type} [Field K] (B : AbelianScheme (Spec (.of K))) (v : lieAlg K B) :
    let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
    cotangentHomOfInfinitesimalAut K B.toScheme
        (autOfDualNumberPoint B (dualNumberPointOfLie K B v)
          (dualNumberPointOfLie_spec_incl K B v)) =
      lieToCotangentHom K B v := by
  let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
  let _ : (B.prod B).toScheme.Over (Spec (.of K)) := ⟨(B.prod B).toOver.hom⟩
  let y := dualNumberPointOfLie K B v
  let e := autOfDualNumberPoint B y (dualNumberPointOfLie_spec_incl K B v)
  let eHom := e.val.asIso.hom.left
  let π := dualNumberDeformationProj K B.toScheme
  let y₀ := dualNumberPointOfLie_scheme K B v
  let G := (B.baseChange (dualNumberBaseProj K)).toOver
  let σ₀ := prodZeroSectionLeft K B
  let p₁ : (B.prod B).toScheme ⟶ B.toScheme := pullback.fst B.toOver.hom B.toOver.hom
  let p₂ : (B.prod B).toScheme ⟶ B.toScheme := pullback.snd B.toOver.hom B.toOver.hom
  let m : (B.prod B).toScheme ⟶ B.toScheme := μ[B.toOver].left
  have : p₁.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : p₂.IsOver (Spec (.of K)) := ⟨pullback.condition.symm⟩
  have : m.IsOver (Spec (.of K)) := ⟨Over.w μ[B.toOver]⟩
  have hw_h : π ≫ B.toOver.hom = (dualNumberDeformationOver K B.toScheme ≫ y₀) ≫ B.toOver.hom := by
    rw [Category.assoc, dualNumberPointOfLie_scheme_over]; exact pullback.condition
  let h : dualNumberDeformationScheme K B.toScheme ⟶ (B.prod B).toScheme :=
    pullback.lift π (dualNumberDeformationOver K B.toScheme ≫ y₀) hw_h
  have hh_over : h ≫ (B.prod B).toOver.hom = π ≫ B.toOver.hom := by
    change h ≫ (p₁ ≫ B.toOver.hom) = π ≫ B.toOver.hom; rw [← Category.assoc, pullback.lift_fst]
  have hh_zero : dualNumberIncl K B.toScheme ≫ h = σ₀ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, dualNumberIncl_comp_proj]
      change 𝟙 B.toScheme = (lift (𝟙 B.toOver) (toUnit B.toOver ≫ η[B.toOver]) ≫ fst B.toOver B.toOver).left
      simp
    · erw [Category.assoc, pullback.lift_snd, prodZeroSectionLeft_comp_snd, ← Category.assoc,
        show dualNumberIncl K B.toScheme ≫ dualNumberDeformationOver K B.toScheme =
          B.toOver.hom ≫ dualNumberBaseIncl K from dualNumberDeformationι_snd B.toOver.hom,
        Category.assoc]
      congr 1; dsimp only [y₀]; rw [← dualNumberPointOfLie_left_fst K B v]
      exact dualNumberPointOfLie_spec_incl K B v
  have hh_mul : h ≫ m = eHom ≫ π := by
    have hmul := TauCeti.GroupScheme.pullback_mapGrp_mul_left_fst (dualNumberBaseProj K)
      (Grp.mk B.toOver) G (𝟙 G) (toUnit G ≫ y)
    have heq : (𝟙 G * (toUnit G ≫ y)).left = eHom := rfl
    erw [heq] at hmul; erw [hmul]; congr 1
    apply pullback.hom_ext
    · erw [pullback.lift_fst, pullback.lift_fst, Category.id_comp]; rfl
    · erw [pullback.lift_snd, pullback.lift_snd, Over.comp_left, Category.assoc,
        dualNumberPointOfLie_left_fst]
      have hunit : dualNumberDeformationOver K B.toScheme = (toUnit G).left := rfl
      rw [hunit]
      rfl
  let Ω := B.toScheme.relativeDifferentials K
  let φ_h := dualNumberLiftCotangentHom h σ₀ hh_over hh_zero
  have hcomp_m := dualNumberLiftCotangentHom_comp h σ₀ hh_over hh_zero m (𝟙 B.toScheme)
    (prodZeroSectionLeft_comp_mul K B)
  have he_cot : cotangentHomOfInfinitesimalAut K B.toScheme e =
      (Scheme.Modules.pullbackCompIsoId (prodZeroSectionLeft_comp_mul K B)).inv.app Ω ≫
        (Scheme.Modules.pullback σ₀).map (cotangentMap K m) ≫ φ_h := by
    dsimp only [cotangentHomOfInfinitesimalAut]
    rw [dualNumberLiftCotangentHom_congr hh_mul.symm _ _ _, hcomp_m]
    rw [Scheme.Modules.pullbackCompIsoId_inv_app, Category.assoc, Category.assoc]
    congr 1
  have := isIso_biprodDesc_cotangentMap_prod K B
  let b := asIso (biprod.desc (cotangentMap K p₁) (cotangentMap K p₂))
  have hsplit : (Scheme.Modules.pullback σ₀).map (cotangentMap K m) ≫ φ_h =
      (Scheme.Modules.pullback σ₀).map (cotangentMap K m ≫ b.inv ≫ biprod.fst) ≫
        ((Scheme.Modules.pullback σ₀).map (cotangentMap K p₁) ≫ φ_h) +
      (Scheme.Modules.pullback σ₀).map (cotangentMap K m ≫ b.inv ≫ biprod.snd) ≫
        ((Scheme.Modules.pullback σ₀).map (cotangentMap K p₂) ≫ φ_h) := by
    have htot : cotangentMap K m =
        (cotangentMap K m ≫ b.inv ≫ biprod.fst) ≫ cotangentMap K p₁ +
        (cotangentMap K m ≫ b.inv ≫ biprod.snd) ≫ cotangentMap K p₂ := by
      have hsum : (b.inv ≫ biprod.fst) ≫ cotangentMap K p₁ +
          (b.inv ≫ biprod.snd) ≫ cotangentMap K p₂ = 𝟙 _ := by
        have ht : b.inv ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ b.hom = 𝟙 _ := by
          rw [biprod.total, Category.id_comp, b.inv_hom_id]
        simpa only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, b,
          asIso_hom, biprod.inl_desc, biprod.inr_desc] using ht
      simp only [Category.assoc] at hsum ⊢
      rw [← Preadditive.comp_add, hsum, Category.comp_id]
    conv_lhs => rw [htot]
    simp only [Functor.map_add, Functor.map_comp, Preadditive.add_comp, Category.assoc]
  have hp1_zero : (Scheme.Modules.pullback σ₀).map (cotangentMap K p₁) ≫ φ_h = 0 := by
    have hσ₁ : σ₀ ≫ p₁ = 𝟙 B.toScheme := by
      change (lift (𝟙 B.toOver) (toUnit B.toOver ≫ η[B.toOver]) ≫ fst B.toOver B.toOver).left = _
      simp
    have hcomp1 := dualNumberLiftCotangentHom_comp h σ₀ hh_over hh_zero p₁ (𝟙 B.toScheme) hσ₁
    rw [dualNumberLiftCotangentHom_congr (pullback.lift_fst _ _ _) _ _ _,
      dualNumberLiftCotangentHom_proj_eq_zero] at hcomp1
    rw [← cancel_epi ((Scheme.Modules.pullbackComp σ₀ p₁).inv.app Ω),
      ← cancel_epi ((Scheme.Modules.pullbackCongr hσ₁.symm).hom.app Ω)]
    dsimp only [Ω, φ_h]
    rw [← hcomp1, Limits.comp_zero, Limits.comp_zero]
  have hp2_eq : (Scheme.Modules.pullback σ₀).map (cotangentMap K p₂) ≫ φ_h =
      (Scheme.Modules.pullbackCompIsoOfCommSq
        (⟨prodZeroSectionLeft_comp_snd K B⟩ : CommSq σ₀ B.toOver.hom p₂ B.zeroSection)).hom.app Ω ≫
        (Scheme.Modules.pullback B.toOver.hom).map (hodgeDualSheafHom K B v) ≫
        (Scheme.Modules.pullbackObjUnitIso B.toOver.hom).hom := by
    have hcomp2 := dualNumberLiftCotangentHom_comp h σ₀ hh_over hh_zero p₂
      (B.toOver.hom ≫ B.zeroSection) (prodZeroSectionLeft_comp_snd K B)
    rw [dualNumberLiftCotangentHom_congr (pullback.lift_snd _ _ _) _ _ _,
      dualNumberLiftCotangentHom_zeroSection_comp_point B v] at hcomp2
    rw [← cancel_epi ((Scheme.Modules.pullbackComp σ₀ p₂).inv.app Ω),
      ← cancel_epi ((Scheme.Modules.pullbackCongr
        (prodZeroSectionLeft_comp_snd K B).symm).hom.app Ω)]
    change (Scheme.Modules.pullbackCongr (prodZeroSectionLeft_comp_snd K B).symm).hom.app
        (B.toScheme.relativeDifferentials K) ≫
      (Scheme.Modules.pullbackComp σ₀ p₂).inv.app (B.toScheme.relativeDifferentials K) ≫
        (Scheme.Modules.pullback σ₀).map (cotangentMap K p₂) ≫
          dualNumberLiftCotangentHom h σ₀ hh_over hh_zero = _
    rw [← hcomp2]
    simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Category.assoc,
      Iso.inv_hom_id_app_assoc]
    have hcongr_id : (Scheme.Modules.pullbackCongr
          (prodZeroSectionLeft_comp_snd K B).symm).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr (prodZeroSectionLeft_comp_snd K B)).hom.app Ω = 𝟙 _ := by
      simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans, eqToHom_refl]
    rw [← Category.assoc ((Scheme.Modules.pullbackCongr _).hom.app _), hcongr_id, Category.id_comp]
  have h_proj : cotangentMap K m ≫ b.inv ≫ biprod.snd = prodCotangentMulProj K B := rfl
  rw [he_cot, hsplit, hp1_zero, Limits.comp_zero, zero_add, hp2_eq, h_proj]
  rfl

/-- Translation infinitesimal automorphism of `dualNumberPointOfLie K B v` yields `lieToPolDer K B v`. -/
theorem polDerOfInfinitesimalAut_autOfDualNumberPoint_dualNumberPointOfLie
    {K : Type} [Field K] (B : AbelianScheme (Spec (.of K))) (v : lieAlg K B) :
    let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
    polDerOfInfinitesimalAut K B.toScheme
        (autOfDualNumberPoint B (dualNumberPointOfLie K B v)
          (dualNumberPointOfLie_spec_incl K B v)) =
      lieToPolDer K B v := by
  dsimp only [polDerOfInfinitesimalAut, lieToPolDer, LinearMap.coe_mk, AddHom.coe_mk]
  rw [cotangentHomOfInfinitesimalAut_autOfDualNumberPoint_dualNumberPointOfLie]

end MatchTheorem

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
