module

public import Lib.HilbertModularForms.Silliman.HasseOdd.AbelianH1SheafAux
public import Lib.HilbertModularForms.Silliman.HasseOdd.CartierHasseBuilder
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Quasicoherent
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Locally Free Rank-`g` Cohomology Sheaf `R¹ π_* 𝒪_{A_k}` on `sfU_k`

Using `abelianH1_free_baseChange` (Grauert over the reduced Noetherian normal open `pkg.U_unr`)
and `finite_cohomology_of_isProper`, constructs unconditionally:
1. `abelianH1Mod pkg`: `(rmAbelianSchemeSfU_k pkg).toOver.hom.higherDirectImage 1` of `𝒪_{A_k}`;
2. `abelianH1SectionsEquivCohomology`: `Γ(U_k, W)`-linear equivalence
   `Γ(abelianH1Mod pkg, W) ≃ₗ[Γ(U_k, W)] Cohomology (unitMod (A_k.baseChange hW.fromSpec).toScheme) 1`
   for every affine open `W` of `sfU_k pkg`;
3. `abelianH1FixedRank pkg : FiniteLocallyFreeSheaf.FixedRank (sfU_k pkg).toScheme (Module.finrank ℚ F)`
   and `abelianH1Det pkg := (FiniteLocallyFreeSheaf.determinant _ _).obj (abelianH1FixedRank pkg)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Limits
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Crystalline
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.HasseOdd

section AbstractAbelianH1FixedRank

private lemma abelianH1_sections_finite_projective_rank_of_base
    {U_unr U_k : Scheme.{0}} [IsLocallyNoetherian U_unr] [IsReduced U_unr]
    (sf : U_k ⟶ U_unr) (A_U : AbelianScheme U_unr) (g : ℕ)
    [SmoothOfRelativeDimension g A_U.toOver.hom]
    {V : U_unr.Opens} (hV : IsAffineOpen V)
    {W : U_k.Opens} (hW : IsAffineOpen W) (hWV : W ≤ sf ⁻¹ᵁ V) :
    let M : U_k.Modules :=
      ((A_U.baseChange sf).toOver.hom.higherDirectImage 1).obj (unitMod (A_U.baseChange sf).toScheme)
    Module.Finite Γ(U_k, W) Γ(M, W) ∧
      Module.Projective Γ(U_k, W) Γ(M, W) ∧
      ∀ q : PrimeSpectrum Γ(U_k, W), Module.rankAtStalk Γ(M, W) q = g := by
  intro M
  have : IsNoetherianRing Γ(U_unr, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : IsReduced Γ(U_unr, V) := IsReduced.component_reduced V
  have : SmoothOfRelativeDimension g (A_U.baseChange hV.fromSpec).toOver.hom :=
    inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd A_U.toOver.hom hV.fromSpec))
  let _ : Algebra Γ(U_unr, V) Γ(U_k, W) := (sf.appLE V W hWV).hom.toAlgebra
  let A_V_W := (A_U.baseChange hV.fromSpec).baseChange
    (Spec.map (CommRingCat.ofHom (algebraMap Γ(U_unr, V) Γ(U_k, W))))
  let _ : A_V_W.toScheme.Over (Spec (.of Γ(U_k, W))) := ⟨A_V_W.toOver.hom⟩
  let _ : Module Γ(U_k, W) (Cohomology (unitMod A_V_W.toScheme) 1) :=
    cohomologyBaseModule Γ(U_k, W) A_V_W.toScheme _ 1
  obtain ⟨hfin', hproj', hrank'⟩ := abelianH1_finite_projective_rank_baseChange
    Γ(U_unr, V) Γ(U_k, W) (A_U.baseChange hV.fromSpec) g
  let _ : Module.Finite Γ(U_k, W) (Cohomology (unitMod A_V_W.toScheme) 1) := hfin'
  let _ : Module.Projective Γ(U_k, W) (Cohomology (unitMod A_V_W.toScheme) 1) := hproj'
  let e1 := higherDirectImageOneSectionsEquivCohomology (A_U.baseChange sf) hW
  let e2 := cohomologyOneIsoOfBaseChangeFactor A_U sf hV hW hWV
  let e := e1.trans e2
  exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm, fun q ↦ by
    rw [congrFun (Module.rankAtStalk_eq_of_equiv e) q]
    exact hrank' q⟩

private theorem isFiniteLocallyFree_abelianH1Mod_of_base
    {U_unr U_k : Scheme.{0}} [IsLocallyNoetherian U_unr] [IsReduced U_unr]
    (sf : U_k ⟶ U_unr) [IsAffineHom sf] (A_U : AbelianScheme U_unr) (g : ℕ)
    [SmoothOfRelativeDimension g A_U.toOver.hom] :
    Scheme.Modules.isFiniteLocallyFree U_k
      (((A_U.baseChange sf).toOver.hom.higherDirectImage 1).obj
        (unitMod (A_U.baseChange sf).toScheme)) := by
  let M : U_k.Modules :=
    ((A_U.baseChange sf).toOver.hom.higherDirectImage 1).obj (unitMod (A_U.baseChange sf).toScheme)
  refine M.isFiniteLocallyFree_of_finite_projective_sections
    (fun V : U_unr.affineOpens ↦ sf ⁻¹ᵁ V.val)
    (fun V ↦ V.property.preimage sf) ?_ fun V ↦ ?_
  · rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
  · exact ⟨(abelianH1_sections_finite_projective_rank_of_base sf A_U g V.property
        (V.property.preimage sf) le_rfl).1,
      (abelianH1_sections_finite_projective_rank_of_base sf A_U g V.property
        (V.property.preimage sf) le_rfl).2.1⟩

private theorem abelianH1FLF_rank_of_base
    {U_unr U_k : Scheme.{0}} [IsLocallyNoetherian U_unr] [IsReduced U_unr]
    (sf : U_k ⟶ U_unr) [IsAffineHom sf] (A_U : AbelianScheme U_unr) (g : ℕ)
    [SmoothOfRelativeDimension g A_U.toOver.hom] (x : U_k) :
    FiniteLocallyFreeSheaf.rank (⟨_, isFiniteLocallyFree_abelianH1Mod_of_base sf A_U g⟩ :
      FiniteLocallyFreeSheaf U_k) x = g := by
  let M : U_k.Modules :=
    ((A_U.baseChange sf).toOver.hom.higherDirectImage 1).obj (unitMod (A_U.baseChange sf).toScheme)
  let E : FiniteLocallyFreeSheaf U_k := ⟨M, isFiniteLocallyFree_abelianH1Mod_of_base sf A_U g⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, _⟩ :=
    U_unr.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (sf x)) isOpen_univ
  let W := sf ⁻¹ᵁ V
  have hW : IsAffineOpen W := hV.preimage sf
  have hxW : x ∈ W := hxV
  let z : Spec (.of Γ(U_k, W)) := hW.isoSpec.hom ⟨x, hxW⟩
  have hz : hW.fromSpec z = x := by
    change (hW.isoSpec.hom ≫ (hW.isoSpec.inv ≫ W.ι)) ⟨x, hxW⟩ = x
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    rfl
  rw [← hz, ← FiniteLocallyFreeSheaf.rank_pullback_apply hW.fromSpec E z]
  let E_W := (FiniteLocallyFreeSheaf.pullback hW.fromSpec).obj E
  rw [FiniteLocallyFreeSheaf.rank_apply_eq_rankAtStalk E_W z]
  let e1 : (moduleSpecΓFunctor (R := .of Γ(U_k, W))).obj E_W.obj ≃ₗ[Γ(U_k, W)]
      (moduleSpecΓFunctor (R := .of Γ(U_k, W))).obj
        ((Scheme.Modules.restrictFunctor hW.fromSpec).obj M) :=
    ((moduleSpecΓFunctor (R := .of Γ(U_k, W))).mapIso
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj hW.fromSpec E) ≪≫
        ((Scheme.Modules.restrictFunctorIsoPullback hW.fromSpec).app M).symm)).toLinearEquiv
  let eΓ := e1.trans (M.fromSpecSectionsEquiv hW).symm
  rw [congrFun (Module.rankAtStalk_eq_of_equiv eΓ) z]
  exact (abelianH1_sections_finite_projective_rank_of_base sf A_U g hV hW le_rfl).2.2 z

end AbstractAbelianH1FixedRank

section AbelianH1FixedRank

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}
  {hpad : RMHasPadding F r 1} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
  {M_T m_cyc p : ℕ} [NeZero M_T] [NeZero m_cyc] [Fact p.Prime]
  {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M_T m_cyc}
  {hpD : ¬ p ∣ (Nat.card (RMLevelIndex P e (r * r * n)) * M_T * m_cyc)}
  [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M_T * m_cyc)]
  {S : LocalCompletionSetup (M_T * m_cyc)
    (Nat.card (RMLevelIndex P e (r * r * n)) * M_T * m_cyc) p hpD}

/-- The higher direct image sheaf `E_k := R¹ π_* 𝒪_{A_k}` on `sfU_k pkg`. -/
def abelianH1Mod (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) :
    (sfU_k pkg).toScheme.Modules :=
  ((rmAbelianSchemeSfU_k pkg).toOver.hom.higherDirectImage 1).obj
    (unitMod (rmAbelianSchemeSfU_k pkg).toScheme)

instance isQuasicoherent_abelianH1Mod (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) :
    (abelianH1Mod pkg).IsQuasicoherent :=
  have : QuasiCompact (rmAbelianSchemeSfU_k pkg).toOver.hom := inferInstance
  have : QuasiSeparated (rmAbelianSchemeSfU_k pkg).toOver.hom := inferInstance
  have : (unitMod (rmAbelianSchemeSfU_k pkg).toScheme).IsQuasicoherent :=
    AlgebraicGeometry.isQuasicoherent_structureSheaf _
  Scheme.Hom.isQuasicoherent_higherDirectImage _ _ _

/-- Pullback along an affine open `W` of `sfU_k pkg` identifies `Γ(abelianH1Mod pkg, W)` with
`H¹(A_k.baseChange hW.fromSpec, 𝒪)` over `Γ((sfU_k pkg).toScheme, W)`. -/
def abelianH1SectionsEquivCohomology
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    {W : (sfU_k pkg).toScheme.Opens} (hW : IsAffineOpen W) :
    let R := Γ((sfU_k pkg).toScheme, W)
    let A_W := (rmAbelianSchemeSfU_k pkg).baseChange hW.fromSpec
    letI : A_W.toScheme.Over (Spec (.of R)) := ⟨A_W.toOver.hom⟩
    letI : Module R (Cohomology (unitMod A_W.toScheme) 1) :=
      cohomologyBaseModule R A_W.toScheme _ 1
    Γ(abelianH1Mod pkg, W) ≃ₗ[R] Cohomology (unitMod A_W.toScheme) 1 :=
  higherDirectImageOneSectionsEquivCohomology (rmAbelianSchemeSfU_k pkg) hW

theorem isFiniteLocallyFree_abelianH1Mod
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) :
    Scheme.Modules.isFiniteLocallyFree (sfU_k pkg).toScheme (abelianH1Mod pkg) := by
  obtain ⟨_, _⟩ := isLocallyNoetherian_and_isReduced_unr pkg
  have := isAffineHom_sfU_k_hom pkg
  exact isFiniteLocallyFree_abelianH1Mod_of_base (sfU_k_hom pkg) (rmAbelianSchemeUnr pkg)
    (Module.finrank ℚ F)

/-- `R¹ π_* 𝒪_{A_k}` bundled as a `FiniteLocallyFreeSheaf (sfU_k pkg).toScheme`. -/
def abelianH1FLF (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) :
    FiniteLocallyFreeSheaf (sfU_k pkg).toScheme :=
  ⟨abelianH1Mod pkg, isFiniteLocallyFree_abelianH1Mod pkg⟩

theorem abelianH1FLF_rank (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (x : (sfU_k pkg).toScheme) :
    FiniteLocallyFreeSheaf.rank (abelianH1FLF pkg) x = Module.finrank ℚ F := by
  obtain ⟨_, _⟩ := isLocallyNoetherian_and_isReduced_unr pkg
  have := isAffineHom_sfU_k_hom pkg
  exact abelianH1FLF_rank_of_base (sfU_k_hom pkg) (rmAbelianSchemeUnr pkg) (Module.finrank ℚ F) x

/-- `R¹ π_* 𝒪_{A_k}` of constant rank `g = [F : ℚ]` on `sfU_k pkg`. -/
def abelianH1FixedRank (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) :
    FiniteLocallyFreeSheaf.FixedRank (sfU_k pkg).toScheme (Module.finrank ℚ F) :=
  ⟨abelianH1FLF pkg, (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr
    (abelianH1FLF_rank pkg)⟩

/-- Top exterior power `det(R¹ π_* 𝒪_{A_k}) = ⋀^g R¹ π_* 𝒪_{A_k}` on `sfU_k pkg`. -/
def abelianH1Det (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) :
    InvertibleSheaf (sfU_k pkg).toScheme :=
  (FiniteLocallyFreeSheaf.determinant (sfU_k pkg).toScheme (Module.finrank ℚ F)).obj
    (abelianH1FixedRank pkg)

end AbelianH1FixedRank

end Lib.HilbertModularForms.Silliman.HasseOdd
