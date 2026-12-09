module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianDeRhamHodgeAux1
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1BaseChange
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1CechPullback
public import Lib.HilbertModularForms.Geometry.Crystalline.ProperCohomologyFinite
public import Lib.HilbertModularForms.Silliman.HasseOdd.CartierHasseBuilder
public import Lib.HilbertModularForms.Silliman.HasseOdd.HasseSpecialFiber
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Spec
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Helpers for `AbelianH1Sheaf`

Provides:
1. `isLocallyNoetherian_and_isReduced_unr` and `isAffineHom_sfU_k_hom`;
2. `higherDirectImageOneSectionsEquivCohomology`: identifies `Γ((π.higherDirectImage 1).obj 𝒪, W)`
   with `H¹(A_W, 𝒪)` over `Γ(U_k, W)` for any affine open `W`;
3. `abelianH1_finite_projective_rank_baseChange`: base change of finite projectivity and rank `g`
   for `H¹(A, 𝒪)` along arbitrary `R → R'` from reduced Noetherian `R`;
4. `cohomologyOneIsoOfBaseChangeFactor`: `R'`-linear equivalence between the two orderings of
   `A_U.baseChange`.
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

theorem isLocallyNoetherian_and_isReduced_unr
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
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
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) :
    IsLocallyNoetherian pkg.U_unr.toScheme ∧ IsReduced pkg.U_unr.toScheme := by
  have : IsProper pkg.toBase_unr := pkg.h_proper
  have : LocallyOfFiniteType pkg.toBase_unr := inferInstance
  have : IsLocallyNoetherian (Spec (.of S.OUnr)) := inferInstance
  have : IsLocallyNoetherian pkg.Y_unr := LocallyOfFiniteType.isLocallyNoetherian pkg.toBase_unr
  have : IsLocallyNoetherian pkg.U_unr.toScheme := inferInstance
  have : AlgebraicGeometry.IsIntegral pkg.Y_unr := pkg.h_integral
  have : IsReduced pkg.Y_unr := inferInstance
  have : IsReduced pkg.U_unr.toScheme := inferInstance
  exact ⟨‹_›, ‹_›⟩

theorem isAffineHom_sfU_k_hom
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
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
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) :
    IsAffineHom (sfU_k_hom pkg) := by
  let sfι : (specialFiber S.OUnr pkg.toBase_unr).left ⟶ pkg.Y_unr :=
    specialFiberι S.OUnr pkg.toBase_unr
  have hres_aff : IsAffineHom (Spec.map (CommRingCat.ofHom (residue S.OUnr))) := inferInstance
  have hsf_aff : IsAffineHom sfι :=
    MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback pkg.toBase_unr (Spec.map (CommRingCat.ofHom (residue S.OUnr)))).flip
      hres_aff
  have h1 : IsAffineHom (sfι ∣_ pkg.U_unr) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict sfι pkg.U_unr).flip hsf_aff
  let e_dom : (sfU_k pkg).toScheme ≅ (sfι ⁻¹ᵁ pkg.U_unr).toScheme :=
    eqToIso (congrArg Scheme.Opens.toScheme (rfl : sfU_k pkg = sfι ⁻¹ᵁ pkg.U_unr))
  have heq : sfU_k_hom pkg = e_dom.hom ≫ (sfι ∣_ pkg.U_unr) := by
    rw [← cancel_mono pkg.U_unr.ι, sfU_k_hom_comp, Category.assoc,
      (isPullback_morphismRestrict sfι pkg.U_unr).w]
    rfl
  have : IsAffineHom (e_dom.hom ≫ (sfι ∣_ pkg.U_unr)) := inferInstance
  rwa [heq]

def higherDirectImageOneSectionsEquivCohomology
    {U_k : Scheme.{0}} (A_k : AbelianScheme U_k) {W : U_k.Opens} (hW : IsAffineOpen W) :
    let π := A_k.toOver.hom
    let M := (π.higherDirectImage 1).obj (unitMod A_k.toScheme)
    let R := Γ(U_k, W)
    let A_W := A_k.baseChange hW.fromSpec
    letI : A_W.toScheme.Over (Spec (.of R)) := ⟨A_W.toOver.hom⟩
    letI : Module R (Cohomology (unitMod A_W.toScheme) 1) :=
      cohomologyBaseModule R A_W.toScheme _ 1
    Γ(M, W) ≃ₗ[R] Cohomology (unitMod A_W.toScheme) 1 := by
  intro π M R A_W
  have : IsAffine W.toScheme := hW
  have : IsOpenImmersion hW.fromSpec := hW.isOpenImmersion_fromSpec
  have : QuasiCompact π := inferInstance
  have : QuasiSeparated π := inferInstance
  have : QuasiCompact (π ∣_ W) := inferInstance
  have : QuasiSeparated (π ∣_ W) := inferInstance
  have : (unitMod A_k.toScheme).IsQuasicoherent :=
    AlgebraicGeometry.isQuasicoherent_structureSheaf _
  let eΓ0 : Γ(M, W) ≃ₗ[R] (moduleSpecΓFunctor (R := .of R)).obj (M.restrict hW.fromSpec) :=
    M.fromSpecSectionsEquiv hW
  let eΓ : Γ(M, W) ≃ₗ[R]
      (moduleSpecΓFunctor (R := .of R)).obj ((Scheme.Modules.pullback hW.fromSpec).obj M) :=
    eΓ0.trans ((moduleSpecΓFunctor (R := .of R)).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback hW.fromSpec).app M)).toLinearEquiv
  have hfrom : hW.isoSpec.inv ≫ W.ι = hW.fromSpec := rfl
  let e1 : (Scheme.Modules.pullback hW.fromSpec).obj M ≅
      (Scheme.Modules.pullback hW.isoSpec.inv).obj ((Scheme.Modules.restrictFunctor W.ι).obj M) :=
    (Scheme.Modules.pullbackCongr hfrom.symm).app M ≪≫
      ((Scheme.Modules.pullbackComp hW.isoSpec.inv W.ι).app M).symm ≪≫
      (Scheme.Modules.pullback hW.isoSpec.inv).mapIso
        ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app M).symm
  let e2 : (Scheme.Modules.restrictFunctor W.ι).obj M ≅
      ((π ∣_ W).higherDirectImage 1).obj
        ((Scheme.Modules.restrictFunctor (π ⁻¹ᵁ W).ι).obj (unitMod A_k.toScheme)) :=
    (π.higherDirectImageRestrictIso W 1).app (unitMod A_k.toScheme)
  let p_fst : Limits.pullback π hW.fromSpec ⟶ A_k.toScheme := pullback.fst π hW.fromSpec
  let g_pb₀ : Limits.pullback π hW.fromSpec ⟶ (π ⁻¹ᵁ W).toScheme :=
    IsOpenImmersion.lift (π ⁻¹ᵁ W).ι p_fst (fun x ⟨z, hz⟩ ↦ by
      refine hz ▸ ⟨⟨p_fst z, ?_⟩, rfl⟩
      change π (p_fst z) ∈ W
      have hmem : ∀ w : Spec Γ(U_k, W), hW.fromSpec w ∈ W := fun w ↦ by
        rw [← hfrom, Scheme.Hom.comp_apply]
        exact (hW.isoSpec.inv w).2
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      exact hmem _)
  have hg_pb₀ : g_pb₀ ≫ (π ⁻¹ᵁ W).ι = p_fst := IsOpenImmersion.lift_fac _ _ _
  let g_pb : A_W.toScheme ⟶ (π ⁻¹ᵁ W).toScheme := g_pb₀
  have Hpb₀ : IsPullback g_pb₀ (pullback.snd π hW.fromSpec) (π ∣_ W) hW.isoSpec.inv := by
    refine IsPullback.of_right ?_ (by
      rw [← cancel_mono W.ι, Category.assoc, (isPullback_morphismRestrict π W).w,
        ← Category.assoc, hg_pb₀, Category.assoc, hfrom]
      exact pullback.condition) (isPullback_morphismRestrict π W).flip
    simpa only [hg_pb₀, hfrom] using IsPullback.of_hasPullback π hW.fromSpec
  have Hpb : IsPullback g_pb A_W.toOver.hom (π ∣_ W) hW.isoSpec.inv := Hpb₀
  have : Flat hW.isoSpec.inv := inferInstance
  have : ((Scheme.Modules.restrictFunctor (π ⁻¹ᵁ W).ι).obj (unitMod A_k.toScheme)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback (π ⁻¹ᵁ W).ι).app (unitMod A_k.toScheme) ≪≫
        Scheme.Modules.pullbackObjUnitIso (π ⁻¹ᵁ W).ι).symm
      (AlgebraicGeometry.isQuasicoherent_structureSheaf _)
  let e3 : (Scheme.Modules.pullback hW.isoSpec.inv).obj
        (((π ∣_ W).higherDirectImage 1).obj
          ((Scheme.Modules.restrictFunctor (π ⁻¹ᵁ W).ι).obj (unitMod A_k.toScheme))) ≅
      (A_W.toOver.hom.higherDirectImage 1).obj
        ((Scheme.Modules.pullback g_pb).obj
          ((Scheme.Modules.restrictFunctor (π ⁻¹ᵁ W).ι).obj (unitMod A_k.toScheme))) :=
    @asIso _ _ _ _ ((higherDirectImageBaseChange Hpb.w 1).app _)
      (Hpb.isIso_higherDirectImageBaseChange_app 1 _)
  let eU : (Scheme.Modules.pullback g_pb).obj
        ((Scheme.Modules.restrictFunctor (π ⁻¹ᵁ W).ι).obj (unitMod A_k.toScheme)) ≅
      unitMod A_W.toScheme :=
    (Scheme.Modules.pullback g_pb).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback (π ⁻¹ᵁ W).ι).app _ ≪≫
        Scheme.Modules.pullbackObjUnitIso (π ⁻¹ᵁ W).ι) ≪≫
      Scheme.Modules.pullbackObjUnitIso g_pb
  let e4 := (A_W.toOver.hom.higherDirectImage 1).mapIso eU
  let eTot : (Scheme.Modules.pullback hW.fromSpec).obj M ≅
      (A_W.toOver.hom.higherDirectImage 1).obj (unitMod A_W.toScheme) :=
    e1 ≪≫ (Scheme.Modules.pullback hW.isoSpec.inv).mapIso e2 ≪≫ e3 ≪≫ e4
  let eSec : (moduleSpecΓFunctor (R := .of R)).obj ((Scheme.Modules.pullback hW.fromSpec).obj M) ≃ₗ[R]
      (moduleSpecΓFunctor (R := .of R)).obj
        ((A_W.toOver.hom.higherDirectImage 1).obj (unitMod A_W.toScheme)) :=
    ((moduleSpecΓFunctor (R := .of R)).mapIso eTot).toLinearEquiv
  let _ : A_W.toScheme.Over (Spec (.of R)) := ⟨A_W.toOver.hom⟩
  have : QuasiCompact (A_W.toScheme ↘ Spec (.of R)) := (inferInstance : QuasiCompact A_W.toOver.hom)
  have : QuasiSeparated (A_W.toScheme ↘ Spec (.of R)) :=
    (inferInstance : QuasiSeparated A_W.toOver.hom)
  have : (A_W.toScheme ↘ Spec (.of R)).IsOver (Spec (.of R)) := inferInstance
  let eCoh := (unitMod A_W.toScheme).cohomologyHigherDirectImageSpecΓLinearEquiv R 1
  exact eΓ.trans (eSec.trans eCoh.symm)

private lemma rankAtStalk_baseChange_eq
    (R R' M : Type) [CommRing R] [CommRing R'] [Algebra R R']
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    (q : PrimeSpectrum R') :
    Module.rankAtStalk (R' ⊗[R] M) q =
      Module.rankAtStalk M (q.comap (algebraMap R R')) :=
  Module.rankAtStalk_baseChange q

theorem abelianH1_finite_projective_rank_baseChange
    (R R' : Type) [CommRing R] [IsNoetherianRing R] [IsReduced R]
    [CommRing R'] [Algebra R R'] (A : AbelianScheme (Spec (.of R))) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R R'))
    let A' := A.baseChange f
    letI : A'.toScheme.Over (Spec (.of R')) := ⟨A'.toOver.hom⟩
    letI : Module R' (Cohomology (unitMod A'.toScheme) 1) :=
      cohomologyBaseModule R' A'.toScheme _ 1
    Module.Finite R' (Cohomology (unitMod A'.toScheme) 1) ∧
      Module.Projective R' (Cohomology (unitMod A'.toScheme) 1) ∧
      ∀ q : PrimeSpectrum R', Module.rankAtStalk (Cohomology (unitMod A'.toScheme) 1) q = g := by
  intro f A'
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let _ : A'.toScheme.Over (Spec (.of R')) := ⟨A'.toOver.hom⟩
  let _ : Module R (Cohomology (unitMod A.toScheme) 1) := cohomologyBaseModule R A.toScheme _ 1
  let _ : Module R' (Cohomology (unitMod A'.toScheme) 1) := cohomologyBaseModule R' A'.toScheme _ 1
  have hfin : ∀ n, letI : Module R (Cohomology (unitMod A.toScheme) n) :=
      cohomologyBaseModule R A.toScheme _ n
    Module.Finite R (Cohomology (unitMod A.toScheme) n) := fun n ↦ by
    have : (unitMod A.toScheme).IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_structureSheaf _
    have : (unitMod A.toScheme).IsFiniteType := inferInstance
    have : IsProper (A.toScheme ↘ Spec (.of R)) := (inferInstance : IsProper A.toOver.hom)
    exact finite_cohomology_of_isProper R (unitMod A.toScheme) n
  obtain ⟨hfinM, hprojM, hrankM, ⟨eBC⟩⟩ := abelianH1_free_baseChange R R' A g hfin
  let M := Cohomology (unitMod A.toScheme) 1
  let M' := Cohomology (unitMod A'.toScheme) 1
  let _ : Module.Finite R M := hfinM
  let _ : Module.Projective R M := hprojM
  refine ⟨Module.Finite.equiv eBC, Module.Projective.of_equiv eBC, fun q ↦ ?_⟩
  rw [congrFun (Module.rankAtStalk_eq_of_equiv eBC.symm) q,
    rankAtStalk_baseChange_eq R R' M q]
  exact hrankM _

def cohomologyOneIsoOfBaseChangeFactor
    {U_unr U_k : Scheme.{0}} (A_U : AbelianScheme U_unr) (sf : U_k ⟶ U_unr)
    {V : U_unr.Opens} (hV : IsAffineOpen V) {W : U_k.Opens} (hW : IsAffineOpen W)
    (hWV : W ≤ sf ⁻¹ᵁ V) :
    let R := Γ(U_unr, V)
    let R' := Γ(U_k, W)
    letI : Algebra R R' := (sf.appLE V W hWV).hom.toAlgebra
    let A₁ := (A_U.baseChange sf).baseChange hW.fromSpec
    let A₂ := (A_U.baseChange hV.fromSpec).baseChange (Spec.map (CommRingCat.ofHom (algebraMap R R')))
    letI : A₁.toScheme.Over (Spec (.of R')) := ⟨A₁.toOver.hom⟩
    letI : A₂.toScheme.Over (Spec (.of R')) := ⟨A₂.toOver.hom⟩
    letI : Module R' (Cohomology (unitMod A₁.toScheme) 1) :=
      cohomologyBaseModule R' A₁.toScheme _ 1
    letI : Module R' (Cohomology (unitMod A₂.toScheme) 1) :=
      cohomologyBaseModule R' A₂.toScheme _ 1
    Cohomology (unitMod A₁.toScheme) 1 ≃ₗ[R'] Cohomology (unitMod A₂.toScheme) 1 := by
  let R := Γ(U_unr, V)
  let R' := Γ(U_k, W)
  let _ : Algebra R R' := (sf.appLE V W hWV).hom.toAlgebra
  let A₁ := (A_U.baseChange sf).baseChange hW.fromSpec
  let A₂ := (A_U.baseChange hV.fromSpec).baseChange (Spec.map (CommRingCat.ofHom (algebraMap R R')))
  let φ : CommRingCat.of R ⟶ CommRingCat.of R' := sf.appLE V W hWV
  have hsq : Spec.map φ ≫ hV.fromSpec = hW.fromSpec ≫ sf := by
    rw [IsAffineOpen.SpecMap_appLE_fromSpec sf hV hW hWV]
  let P₁ := Limits.pullback A_U.toOver.hom (hW.fromSpec ≫ sf)
  let P₂ := Limits.pullback (Limits.pullback.snd A_U.toOver.hom hV.fromSpec) (Spec.map φ)
  let P₁' := Limits.pullback (Limits.pullback.snd A_U.toOver.hom sf) hW.fromSpec
  let p₁₂ : P₁' ⟶ P₁ :=
    pullback.lift
      (pullback.fst (pullback.snd A_U.toOver.hom sf) hW.fromSpec ≫ pullback.fst A_U.toOver.hom sf)
      (pullback.snd (pullback.snd A_U.toOver.hom sf) hW.fromSpec)
      (by rw [Category.assoc, pullback.condition, pullback.condition_assoc])
  let p₂₁ : P₁ ⟶ P₁' :=
    pullback.lift
      (pullback.lift (pullback.fst A_U.toOver.hom (hW.fromSpec ≫ sf))
        (pullback.snd A_U.toOver.hom (hW.fromSpec ≫ sf) ≫ hW.fromSpec)
        (by rw [pullback.condition, Category.assoc]))
      (pullback.snd A_U.toOver.hom (hW.fromSpec ≫ sf))
      (by simp)
  let p₁₃ : P₁ ⟶ P₂ :=
    pullback.lift
      (pullback.lift (pullback.fst A_U.toOver.hom (hW.fromSpec ≫ sf))
        (pullback.snd A_U.toOver.hom (hW.fromSpec ≫ sf) ≫ Spec.map φ)
        (by rw [pullback.condition, Category.assoc, hsq]))
      (pullback.snd A_U.toOver.hom (hW.fromSpec ≫ sf))
      (by simp)
  let p₃₁ : P₂ ⟶ P₁ :=
    pullback.lift
      (pullback.fst (pullback.snd A_U.toOver.hom hV.fromSpec) (Spec.map φ) ≫
        pullback.fst A_U.toOver.hom hV.fromSpec)
      (pullback.snd (pullback.snd A_U.toOver.hom hV.fromSpec) (Spec.map φ))
      (by rw [Category.assoc, pullback.condition, pullback.condition_assoc, hsq])
  let p_hom₀ : P₁' ⟶ P₂ := p₁₂ ≫ p₁₃
  let p_inv₀ : P₂ ⟶ P₁' := p₃₁ ≫ p₂₁
  have hp12 : p₁₂ ≫ p₂₁ = 𝟙 P₁' := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp [p₁₂, p₂₁, Category.assoc]
      · simp [p₁₂, p₂₁, Category.assoc, ← pullback.condition]
    · simp [p₁₂, p₂₁]
  have hp21 : p₂₁ ≫ p₁₂ = 𝟙 P₁ := by
    apply pullback.hom_ext
    · simp [p₁₂, p₂₁, Category.assoc]
    · simp [p₁₂, p₂₁]
  have hp13 : p₁₃ ≫ p₃₁ = 𝟙 P₁ := by
    apply pullback.hom_ext
    · simp [p₁₃, p₃₁, Category.assoc]
    · simp [p₁₃, p₃₁]
  have hp31 : p₃₁ ≫ p₁₃ = 𝟙 P₂ := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp [p₁₃, p₃₁, Category.assoc]
      · simp [p₁₃, p₃₁, Category.assoc, ← pullback.condition]
    · simp [p₁₃, p₃₁]
  let eScheme : A₁.toScheme ≅ A₂.toScheme :=
    { hom := p_hom₀
      inv := p_inv₀
      hom_inv_id := by
        change (p₁₂ ≫ p₁₃) ≫ (p₃₁ ≫ p₂₁) = 𝟙 P₁'
        rw [Category.assoc, ← Category.assoc p₁₃, hp13, Category.id_comp, hp12]
      inv_hom_id := by
        change (p₃₁ ≫ p₂₁) ≫ (p₁₂ ≫ p₁₃) = 𝟙 P₂
        rw [Category.assoc, ← Category.assoc p₂₁, hp21, Category.id_comp, hp31] }
  let _ : A₁.toScheme.Over (Spec (.of R')) := ⟨A₁.toOver.hom⟩
  let _ : A₂.toScheme.Over (Spec (.of R')) := ⟨A₂.toOver.hom⟩
  have : eScheme.hom.IsOver (Spec (.of R')) := ⟨by
    change (p₁₂ ≫ p₁₃) ≫ pullback.snd _ (Spec.map φ) =
      pullback.snd (pullback.snd A_U.toOver.hom sf) hW.fromSpec
    simp [p₁₂, p₁₃]⟩
  have : eScheme.inv.IsOver (Spec (.of R')) := ⟨by
    change (p₃₁ ≫ p₂₁) ≫ pullback.snd (pullback.snd A_U.toOver.hom sf) hW.fromSpec =
      pullback.snd _ (Spec.map φ)
    simp [p₃₁, p₂₁]⟩
  have : CompactSpace A₁.toScheme := QuasiCompact.compactSpace_of_compactSpace A₁.toOver.hom
  have : CompactSpace A₂.toScheme := QuasiCompact.compactSpace_of_compactSpace A₂.toOver.hom
  have : IsSeparated (A₁.toScheme ↘ Spec (.of R')) := (inferInstance : IsSeparated A₁.toOver.hom)
  have : IsSeparated (A₂.toScheme ↘ Spec (.of R')) := (inferInstance : IsSeparated A₂.toOver.hom)
  exact LinearEquiv.ofLinearMap (cechPullbackHom R' eScheme.inv 1) (cechPullbackHom R' eScheme.hom 1)
    (by
      rw [← cechPullbackHom_comp]
      exact (cechPullbackHom_congr R' eScheme.inv_hom_id 1).trans (cechPullbackHom_id R' 1))
    (by
      rw [← cechPullbackHom_comp]
      exact (cechPullbackHom_congr R' eScheme.hom_inv_id 1).trans (cechPullbackHom_id R' 1))

end Lib.HilbertModularForms.Silliman.HasseOdd
