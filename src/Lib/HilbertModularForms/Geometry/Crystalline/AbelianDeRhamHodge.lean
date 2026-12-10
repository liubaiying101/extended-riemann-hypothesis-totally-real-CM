module

public import Lib.HilbertModularForms.Geometry.Crystalline.HodgeFiltrationSeq
public import Mathlib.Order.CompletePartialOrder
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianDeRhamHodgeAux12
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianDeRhamHodgeAux7

/-!
# Degree-1 Hodge-to-de Rham Degeneration for Abelian Schemes

Re-exports `AbelianHodgeOmega` and `AbelianOmegaPullback`, and establishes char-2-safe
degree-1 Hodge-to-de Rham degeneration `0 → ω_{A/R} → H¹_dR(A/R) → H¹(A, 𝒪_A) → 0` assuming
`H⁰(A, 𝒪_A) ≃ R` and `[Module.Projective R H¹(A, 𝒪_A)]`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- **Char-2-safe Hodge-to-de Rham degeneration in degree 1.**
Under `H⁰(A, 𝒪_A) ≃ R` and projectivity of `H¹(A, 𝒪_A)` (supplied by Grauert on reduced bases and
by base change on arbitrary bases), the degree-1 Hodge short complex induces a short exact sequence
`0 → H¹(F¹) → H¹_dR(A/R) → H¹(A, 𝒪_A) → 0`. -/
theorem hodge_degeneration_deg1 (R : Type u) [CommRing R]
    (A : AbelianScheme (Spec (.of R))) {N : ℕ} (U : Fin N → A.toScheme.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤)
    (h0 : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 0
      Nonempty (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0 ≃ₗ[R] R))
    (hproj : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 1
      Module.Projective R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1)) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    Function.Injective
      ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) 1).map
        (hodgeFiltrationShortComplex R A.toScheme U).f) ∧
    Function.Surjective
      ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) 1).map
        (hodgeFiltrationShortComplex R A.toScheme U).g) := by
  refine ⟨hodge_injective_deg1 R A U hcover h0, ?_⟩
  intro z
  let X := A.toScheme
  let _ : X.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let K := cechDeRhamBicomplex R X U
  let S := hodgeFiltrationShortComplex R X U
  obtain ⟨c_cyc, rfl⟩ := S.X₃.moduleCat_homologyπ_surjective 1 z
  let c : (K.X 1).X 0 := (S.X₃.iCycles 1).hom c_cyc
  have hc : ((K.d 1 2).f 0).hom c = 0 := by
    change (S.X₃.iCycles 1 ≫ S.X₃.d 1 2).hom c_cyc = 0
    rw [S.X₃.iCycles_d]; rfl
  have hdz : (HomologicalComplex.homologyMap (dRow R K) 1).hom (S.X₃.homologyπ 1 c_cyc) = 0 :=
    hodge_dRow_eq_zero R A U hU hcover h0 hproj (S.X₃.homologyπ 1 c_cyc)
  erw [← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality, ConcreteCategory.comp_apply] at hdz
  obtain ⟨u, hu⟩ := exists_d_of_homologyπ_eq_zero _ _ hdz
  erw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply] at hu
  change ((K.d 0 1).f 1).hom u = ((K.X 1).d 0 1).hom c at hu
  have hdu : ((K.X 0).d 1 2).hom u = 0 := hodge_du_eq_zero R A U hU hcover h0 hproj c u hc hu
  let ι₁₀ : (K.X 1).X 0 ⟶ (K.total (.up ℕ)).X 1 := K.ιTotal (.up ℕ) 1 0 1 rfl
  let ι₀₁ : (K.X 0).X 1 ⟶ (K.total (.up ℕ)).X 1 := K.ιTotal (.up ℕ) 0 1 1 rfl
  let w : (K.total (.up ℕ)).X 1 := ι₁₀.hom c + ι₀₁.hom u
  have hw_ker : (S.X₂.d 1 2).hom w = 0 := by
    change ((K.total (.up ℕ)).d 1 2).hom (ι₁₀.hom c + ι₀₁.hom u) = 0
    rw [_root_.map_add, K.total_d (.up ℕ) 1 2]
    have h10_1 : ι₁₀ ≫ K.D₁ (.up ℕ) 1 2 = (1 : ℤˣ) • ((K.d 1 2).f 0 ≫ K.ιTotal (.up ℕ) 2 0 2 rfl) := by
      rw [K.ι_D₁ (.up ℕ) 1 2 1 0 rfl, K.d₁_eq (.up ℕ) (ComplexShape.up_mk 1 2 rfl) 0 2 rfl]; rfl
    have h10_2 : ι₁₀ ≫ K.D₂ (.up ℕ) 1 2 = (-1 : ℤˣ) • (((K.X 1).d 0 1) ≫ K.ιTotal (.up ℕ) 1 1 2 rfl) := by
      rw [K.ι_D₂ (.up ℕ) 1 2 1 0 rfl, K.d₂_eq (.up ℕ) 1 (ComplexShape.up_mk 0 1 rfl) 2 rfl]; rfl
    have h01_1 : ι₀₁ ≫ K.D₁ (.up ℕ) 1 2 = (1 : ℤˣ) • ((K.d 0 1).f 1 ≫ K.ιTotal (.up ℕ) 1 1 2 rfl) := by
      rw [K.ι_D₁ (.up ℕ) 1 2 0 1 rfl, K.d₁_eq (.up ℕ) (ComplexShape.up_mk 0 1 rfl) 1 2 rfl]; rfl
    have h01_2 : ι₀₁ ≫ K.D₂ (.up ℕ) 1 2 = (1 : ℤˣ) • (((K.X 0).d 1 2) ≫ K.ιTotal (.up ℕ) 0 2 2 rfl) := by
      rw [K.ι_D₂ (.up ℕ) 1 2 0 1 rfl, K.d₂_eq (.up ℕ) 0 (ComplexShape.up_mk 1 2 rfl) 2 rfl]; rfl
    change ((ι₁₀ ≫ K.D₁ (.up ℕ) 1 2).hom c + (ι₁₀ ≫ K.D₂ (.up ℕ) 1 2).hom c) +
      ((ι₀₁ ≫ K.D₁ (.up ℕ) 1 2).hom u + (ι₀₁ ≫ K.D₂ (.up ℕ) 1 2).hom u) = 0
    rw [h10_1, h10_2, h01_1, h01_2]
    simp only [Units.smul_def, Units.val_neg, Units.val_one, one_smul, neg_smul,
      ModuleCat.hom_neg, LinearMap.neg_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
    erw [hc, hdu, hu, _root_.map_zero, _root_.map_zero]
    abel
  refine ⟨(K.total (.up ℕ)).homologyπ 1 ((K.total (.up ℕ)).moduleCatCyclesMk w 2
    ((ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk 1 2 rfl)) hw_ker), ?_⟩
  erw [HomologicalComplex.homologyFunctor_map, HomologicalComplex.moduleCat_homologyMap_homologyπ]
  congr 1; apply S.X₃.moduleCat_iCycles_injective
  erw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, HomologicalComplex.iCycles_moduleCatCyclesMk]
  dsimp only [S, hodgeFiltrationShortComplex, w, ι₁₀, ι₀₁]
  erw [_root_.map_add]
  change (ι₁₀ ≫ K.rowZeroUpπ.f 1).hom c + (ι₀₁ ≫ K.rowZeroUpπ.f 1).hom u = _
  dsimp only [ι₁₀, ι₀₁]
  erw [HomologicalComplex₂.ιTotal_rowZeroUpπ_f_zero K 1 1 rfl,
    HomologicalComplex₂.ιTotal_rowZeroUpπ_f_succ K 0 0 1 rfl]
  simp only [HomologicalComplex₂.XXIsoOfEq, eqToIso_refl, Iso.refl_hom, ModuleCat.hom_id,
    LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply, add_zero]; rfl

end Lib.HilbertModularForms.Geometry.Crystalline
