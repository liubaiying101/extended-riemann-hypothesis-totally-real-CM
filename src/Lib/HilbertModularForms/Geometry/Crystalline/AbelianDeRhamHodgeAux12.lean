module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianDeRhamHodgeAux11
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianDeRhamHodgeAux10
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianDeRhamHodgeAux6
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianDeRhamHodgeAux8
import Mathlib.Tactic.Lemma

/-!
# Auxiliary Lemmas for Char-2-Safe Degree-1 Hodge Degeneration (Part 12)

Steps 1 and 2 of the Hodge degeneration proof: `hodge_dRow_eq_zero` (killing the `d₂` differential
on `H¹(A, 𝒪_A)`), `exists_d_of_homologyπ_eq_zero`, and `hodge_du_eq_zero` (killing `du` on any
Čech lift `u ∈ Č⁰(U, Ω¹)` with `δu = dc`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules MonoidalCategory
open CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- **Step 1.** On an abelian scheme with `H⁰(A, 𝒪_A) ≃ R` and `H¹(A, 𝒪_A)` projective, the de Rham
differential kills `Ȟ¹(U, 𝒪_A) ⟶ Ȟ¹(U, Ω¹_{A/R})`. -/
theorem hodge_dRow_eq_zero (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    {N : ℕ} (U : Fin N → A.toScheme.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (h0 : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 0
      Nonempty (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0 ≃ₗ[R] R))
    (hproj : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 1
      Module.Projective R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1)) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    ∀ x : (((HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) 0).mapHomologicalComplex (.up ℕ)).obj
        (cechDeRhamBicomplex R A.toScheme U)).homology 1,
      (HomologicalComplex.homologyMap (dRow R (cechDeRhamBicomplex R A.toScheme U)) 1).hom x = 0 := by
  intro x
  let X := A.toScheme; let π := A.toOver.hom; let P := (A.prod A).toScheme; let πP := (A.prod A).toOver.hom
  let p₁ : P ⟶ X := pullback.fst π π; let p₂ : P ⟶ X := pullback.snd π π; let m : P ⟶ X := μ[A.toOver].left
  let _ : X.Over (Spec (.of R)) := ⟨π⟩; let _ : P.Over (Spec (.of R)) := ⟨πP⟩
  have : IsProper π := A.isProper; have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have : IsSeparated (X ↘ Spec (.of R)) := inferInstanceAs (IsSeparated π)
  have : IsProper πP := (A.prod A).isProper; have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace πP
  have : IsSeparated (P ↘ Spec (.of R)) := inferInstanceAs (IsSeparated πP)
  have : p₁.IsOver (Spec (.of R)) := ⟨rfl⟩; have : p₂.IsOver (Spec (.of R)) := ⟨pullback.condition.symm⟩
  have : m.IsOver (Spec (.of R)) := ⟨Over.w μ[A.toOver]⟩
  let _ : Module R (Cohomology (unitMod X) 1) := cohomologyBaseModule R X (unitMod X) 1
  let _ : Module R (Cohomology (unitMod P) 1) := cohomologyBaseModule R P (unitMod P) 1
  let K := cechDeRhamBicomplex R X U
  obtain ⟨k, a, b, hab, hα⟩ := abelian_invariant_split R A h0
  obtain ⟨L, W, τm, τ₁, τ₂, hW, hWcov, hτm, hτ₁, hτ₂⟩ := abelian_prod_common_cover R A U hU hcover
  let E₀ := (HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) 0).mapHomologicalComplex (.up ℕ)
  let E₁ := (HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) 1).mapHomologicalComplex (.up ℕ)
  let KP := cechDeRhamBicomplex R P W
  have hdy (g : P ⟶ X) [g.IsOver (Spec (.of R))] (τ : Fin L → Fin N) (hτ : ∀ l, W l ≤ g ⁻¹ᵁ U (τ l)) :
      (HomologicalComplex.homologyMap (E₁.map (cechDeRhamBicomplexPullback R g U W τ hτ)) 1).hom
          ((HomologicalComplex.homologyMap (dRow R K) 1).hom x) =
        (HomologicalComplex.homologyMap (dRow R KP) 1).hom
          ((HomologicalComplex.homologyMap (E₀.map (cechDeRhamBicomplexPullback R g U W τ hτ)) 1).hom x) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
      dRow_naturality, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  have hadd : (HomologicalComplex.homologyMap (E₀.map (cechDeRhamBicomplexPullback R m U W τm hτm)) 1).hom x =
      (HomologicalComplex.homologyMap (E₀.map (cechDeRhamBicomplexPullback R p₁ U W τ₁ hτ₁)) 1).hom x +
      (HomologicalComplex.homologyMap (E₀.map (cechDeRhamBicomplexPullback R p₂ U W τ₂ hτ₂)) 1).hom x := by
    apply eRow0Coh_injective R P W hW hWcov
    erw [_root_.map_add]
    rw [row0_pullback_coh m U W hU hcover hW hWcov τm hτm x,
      row0_pullback_coh p₁ U W hU hcover hW hWcov τ₁ hτ₁ x, row0_pullback_coh p₂ U W hU hcover hW hWcov τ₂ hτ₂ x]
    exact abelian_pullbackHom_mul_degree_one_ring R A U hU hcover h0 hproj (eRow0Coh R X U hU hcover x)
  refine row1_sum_eq_zero X U hU hcover a b hab _ fun j ↦ ?_
  obtain ⟨αP, hp₁, hp₂, hm⟩ := hα j
  let y := (HomologicalComplex.homologyMap (dRow R K) 1).hom x
  let z := row1ToCoh R X U hU hcover (a j) y
  have hzm := row1_pullback_eq m U W hU hcover hW hWcov τm hτm (a j) αP hm y
  have hz₁ := row1_pullback_zero p₁ U W hW hWcov τ₁ hτ₁ αP hp₁ y
  have hz₂ := row1_pullback_eq p₂ U W hU hcover hW hWcov τ₂ hτ₂ (a j) αP hp₂ y
  rw [hdy] at hzm hz₁ hz₂
  rw [hadd, _root_.map_add, _root_.map_add, hz₁, zero_add, hz₂] at hzm
  -- `m^* z = p₂^* z`; pull back along `inL : a ↦ (a, 0)`.
  let inL : X ⟶ P := ((ρ_ A.toOver).inv ≫ (𝟙 A.toOver ⊗ₘ η[A.toOver])).left
  have : inL.IsOver (Spec (.of R)) := ⟨((ρ_ A.toOver).inv ≫ (𝟙 A.toOver ⊗ₘ η[A.toOver])).w⟩
  have hinL_m : inL ≫ m = 𝟙 X := by
    change ((ρ_ A.toOver).inv ≫ (𝟙 A.toOver ⊗ₘ η[A.toOver]) ≫ μ[A.toOver]).left = 𝟙 X
    rw [MonObj.mul_one_hom, Category.comp_id, Iso.inv_hom_id]; rfl
  have hinL_p₂ : inL ≫ p₂ = π ≫ A.zeroSection := by
    change ((ρ_ A.toOver).inv ≫ (𝟙 A.toOver ⊗ₘ η[A.toOver]) ≫ snd A.toOver A.toOver).left =
      (toUnit A.toOver ≫ η[A.toOver]).left
    simp
  have : A.zeroSection.IsOver (Spec (.of R)) := ⟨by
    erw [A.zeroSection_comp_toOver_hom]; change 𝟙 _ = Spec.map (CommRingCat.ofHom (algebraMap R R)); simp⟩
  have hL := congrArg (cechPullbackHom R inL 1) hzm
  rw [← LinearMap.comp_apply, ← cechPullbackHom_comp,
    cechPullbackHom_eq_zero_of_factors_through_spec R (inL ≫ p₂) A.zeroSection hinL_p₂ 0 z] at hL
  rw [← LinearMap.comp_apply, ← cechPullbackHom_comp, cechPullbackHom_congr R hinL_m,
    cechPullbackHom_id, LinearMap.id_apply] at hL
  exact hL.symm

/-- In a cochain complex of modules, a degree-`1` cycle with zero class is a boundary. -/
lemma exists_d_of_homologyπ_eq_zero {R : Type u} [CommRing R] (C : CochainComplex (ModuleCat.{u} R) ℕ)
    (z : C.cycles 1) (hz : (C.homologyπ 1).hom z = 0) : ∃ f : C.X 0, (C.d 0 1).hom f = (C.iCycles 1).hom z := by
  let T := CategoryTheory.ShortComplex.mk (C.toCycles 0 1) (C.homologyπ 1) (by simp)
  have hT : T.Exact := T.exact_of_g_is_cokernel (C.homologyIsCokernel 0 1 (by simp))
  obtain ⟨f, hf⟩ := (CategoryTheory.ShortComplex.moduleCat_exact_iff T).mp hT z hz
  refine ⟨f, ?_⟩
  rw [← hf, ← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i]

/-- **Step 2.** If `c ∈ Č¹(U, 𝒪)` is a cocycle and `u ∈ Č⁰(U, Ω¹)` satisfies `δu = dc`, then `du = 0`. -/
theorem hodge_du_eq_zero (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    {N : ℕ} (U : Fin N → A.toScheme.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (h0 : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 0
      Nonempty (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0 ≃ₗ[R] R))
    (hproj : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 1
      Module.Projective R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1)) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    ∀ (c : ((cechDeRhamBicomplex R A.toScheme U).X 1).X 0) (u : ((cechDeRhamBicomplex R A.toScheme U).X 0).X 1),
      (((cechDeRhamBicomplex R A.toScheme U).d 1 2).f 0).hom c = 0 →
      (((cechDeRhamBicomplex R A.toScheme U).d 0 1).f 1).hom u =
        (((cechDeRhamBicomplex R A.toScheme U).X 1).d 0 1).hom c →
      (((cechDeRhamBicomplex R A.toScheme U).X 0).d 1 2).hom u = 0 := by
  intro c u hc hu
  let X := A.toScheme; let π := A.toOver.hom; let P := (A.prod A).toScheme; let πP := (A.prod A).toOver.hom
  let p₁ : P ⟶ X := pullback.fst π π; let p₂ : P ⟶ X := pullback.snd π π; let m : P ⟶ X := μ[A.toOver].left
  let _ : X.Over (Spec (.of R)) := ⟨π⟩; let _ : P.Over (Spec (.of R)) := ⟨πP⟩
  have : IsProper π := A.isProper; have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have : IsSeparated (X ↘ Spec (.of R)) := inferInstanceAs (IsSeparated π)
  have : IsProper πP := (A.prod A).isProper; have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace πP
  have : IsSeparated (P ↘ Spec (.of R)) := inferInstanceAs (IsSeparated πP)
  have : p₁.IsOver (Spec (.of R)) := ⟨rfl⟩; have : p₂.IsOver (Spec (.of R)) := ⟨pullback.condition.symm⟩
  have : m.IsOver (Spec (.of R)) := ⟨Over.w μ[A.toOver]⟩
  let _ : Module R (Cohomology (unitMod X) 1) := cohomologyBaseModule R X (unitMod X) 1
  let _ : Module R (Cohomology (unitMod P) 1) := cohomologyBaseModule R P (unitMod P) 1
  let K := cechDeRhamBicomplex R X U
  obtain ⟨L, W, τm, τ₁, τ₂, hW, hWcov, hτm, hτ₁, hτ₂⟩ := abelian_prod_common_cover R A U hU hcover
  let KP := cechDeRhamBicomplex R P W
  let E₀ := (HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) 0).mapHomologicalComplex (.up ℕ)
  let z : (E₀.obj K).cycles 1 := (E₀.obj K).moduleCatCyclesMk c 2 (by simp) hc
  let x := ((E₀.obj K).homologyπ 1).hom z
  -- Classes and components of the pullbacks.
  let φ (g : P ⟶ X) [g.IsOver (Spec (.of R))] (τ : Fin L → Fin N) (hτ : ∀ l, W l ≤ g ⁻¹ᵁ U (τ l)) :=
    cechDeRhamBicomplexPullback R g U W τ hτ
  have hx (g : P ⟶ X) [g.IsOver (Spec (.of R))] (τ : Fin L → Fin N) (hτ : ∀ l, W l ≤ g ⁻¹ᵁ U (τ l)) :
      (HomologicalComplex.homologyMap (E₀.map (φ g τ hτ)) 1).hom x =
        ((E₀.obj KP).homologyπ 1).hom (HomologicalComplex.cyclesMap (E₀.map (φ g τ hτ)) 1 |>.hom z) := by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality]; rfl
  have hadd : (HomologicalComplex.homologyMap (E₀.map (φ m τm hτm)) 1).hom x =
      (HomologicalComplex.homologyMap (E₀.map (φ p₁ τ₁ hτ₁)) 1).hom x +
      (HomologicalComplex.homologyMap (E₀.map (φ p₂ τ₂ hτ₂)) 1).hom x := by
    apply eRow0Coh_injective R P W hW hWcov
    erw [_root_.map_add]
    rw [row0_pullback_coh m U W hU hcover hW hWcov τm hτm x,
      row0_pullback_coh p₁ U W hU hcover hW hWcov τ₁ hτ₁ x, row0_pullback_coh p₂ U W hU hcover hW hWcov τ₂ hτ₂ x]
    exact abelian_pullbackHom_mul_degree_one_ring R A U hU hcover h0 hproj (eRow0Coh R X U hU hcover x)
  rw [hx, hx, hx, ← _root_.map_add, ← sub_eq_zero, ← _root_.map_sub] at hadd
  obtain ⟨f, hf⟩ := exists_d_of_homologyπ_eq_zero (E₀.obj KP) _ hadd
  have hcyc (g : P ⟶ X) [g.IsOver (Spec (.of R))] (τ : Fin L → Fin N) (hτ : ∀ l, W l ≤ g ⁻¹ᵁ U (τ l)) :
      ((E₀.obj KP).iCycles 1).hom ((HomologicalComplex.cyclesMap (E₀.map (φ g τ hτ)) 1).hom z) =
        (((φ g τ hτ).f 1).f 0).hom c := by
    erw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, HomologicalComplex.iCycles_moduleCatCyclesMk]
    rfl
  simp only [_root_.map_sub, _root_.map_add, hcyc] at hf
  -- `hf : δ f = c_m - (c₁ + c₂)`.
  have hδu (g : P ⟶ X) [g.IsOver (Spec (.of R))] (τ : Fin L → Fin N) (hτ : ∀ l, W l ≤ g ⁻¹ᵁ U (τ l)) :
      ((KP.d 0 1).f 1).hom ((((φ g τ hτ).f 0).f 1).hom u) =
        ((KP.X 1).d 0 1).hom ((((φ g τ hτ).f 1).f 0).hom c) := by
    have h1 := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom ((φ g τ hτ).comm 0 1) 1) u
    have h2 := ConcreteCategory.congr_hom (((φ g τ hτ).f 1).comm 0 1) c
    simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at h1 h2
    rw [h1, hu, ← h2]
  let ug (g : P ⟶ X) [g.IsOver (Spec (.of R))] (τ : Fin L → Fin N) (hτ : ∀ l, W l ≤ g ⁻¹ᵁ U (τ l)) :=
    (((φ g τ hτ).f 0).f 1).hom u
  let t := ug m τm hτm - (ug p₁ τ₁ hτ₁ + ug p₂ τ₂ hτ₂) - ((KP.X 0).d 0 1).hom f
  have hδt : ((KP.d 0 1).f 1).hom t = 0 := by
    have hcomm := ConcreteCategory.congr_hom ((KP.d 0 1).comm 0 1) f
    simp only [ConcreteCategory.comp_apply] at hcomm
    simp only [t, ug, _root_.map_sub, _root_.map_add, hδu, ← hcomm]
    erw [hf]; rw [_root_.map_sub, _root_.map_add]; abel
  have hdt : ((KP.X 0).d 1 2).hom t = 0 :=
    abelian_cocycle_closed R (A.prod A) (abelian_prod_h0 R A h0).2 W hW hWcov t hδt
  have hdd : ((KP.X 0).d 1 2).hom (((KP.X 0).d 0 1).hom f) = 0 := by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]; rfl
  simp only [t, _root_.map_sub, _root_.map_add, hdd, sub_zero, sub_eq_zero] at hdt
  -- `hdt : d u_m = d u₁ + d u₂`; glue `v = du` to a global `2`-form.
  let v := ((K.X 0).d 1 2).hom u
  have hdv (g : P ⟶ X) [g.IsOver (Spec (.of R))] (τ : Fin L → Fin N) (hτ : ∀ l, W l ≤ g ⁻¹ᵁ U (τ l)) :
      (((φ g τ hτ).f 0).f 2).hom v = ((KP.X 0).d 1 2).hom (ug g τ hτ) := by
    have h := ConcreteCategory.congr_hom (((φ g τ hτ).f 0).comm 1 2) u
    simp only [ConcreteCategory.comp_apply] at h
    exact h.symm
  have hδv : ((cechDeRhamDelta R X U 0).f 2).hom v = 0 := by
    have h := ConcreteCategory.congr_hom ((K.d 0 1).comm 1 2) u
    simp only [ConcreteCategory.comp_apply] at h
    change ((K.d 0 1).f 2).hom v = 0
    rw [← h, hu, ← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]; rfl
  obtain ⟨β, hβ⟩ := exists_compRel hcover 2 v hδv
  have hrel (g : P ⟶ X) [g.IsOver (Spec (.of R))] (τ : Fin L → Fin N) (hτ : ∀ l, W l ≤ g ⁻¹ᵁ U (τ l)) :=
    compRel_pullback g U W τ hτ 2 hβ
  have hm := hrel m τm hτm
  rw [hdv, hdt, ← hdv, ← hdv] at hm
  have hβm := compRel_unique hWcov hm (compRel_add (hrel p₁ τ₁ hτ₁) (hrel p₂ τ₂ hτ₂))
  have hβ0 : β = 0 := abelian_twoForm_eq_zero R A h0 β hβm
  rw [hβ0] at hβ
  exact compRel_zero hU hβ

end Lib.HilbertModularForms.Geometry.Crystalline
