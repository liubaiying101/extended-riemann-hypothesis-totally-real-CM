module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.LineBundle.GroupPairing
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.FiberAmpleVanishing
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Cohomology.Grauert
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent

/-!
# Affine Relative Ample Vanishing and Grauert Base Change

Over any reduced Noetherian affine base `Spec R` with `IsUnit (2 : R)`:
for an abelian scheme `A → Spec R` and an invertible sheaf `M` with `ParallelogramLaw` and a
relative projective embedding (`RelProjEmbedding`):
1. Stalks of every invertible sheaf on `A` are flat over `R` (`abelian_invertible_flat_stalk`).
2. `Module.Finite R (Cohomology (M^{⊗ m}) q)` for all `m, q : ℕ`.
3. **`Subsingleton (Cohomology (M^{⊗ m}) q)`** for all `m ≥ 1, q > 0`.
4. **`Module.Projective R (Cohomology (M^{⊗ m}) 0)`** with rank equal to fiberwise `dim H⁰`, and
   arbitrary base change `R' ⊗[R] Cohomology (M^{⊗ m}) 0 ≃ₗ[R'] Cohomology (M_{R'}^{⊗ m}) 0`!
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct MonObj

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- Relative projective embedding of `M` on `A → S`: after base change to every affine `Spec R → S`,
`A_R` admits a closed immersion over `Spec R` into `Proj (Sym_R V)` (for a finite `R`-module `V`)
pulling back `𝒪(1)` to `M_R`. -/
def RelProjEmbedding {S : Scheme.{0}} (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme) : Prop :=
  ∀ (R : Type) [CommRing R] (f : Spec (.of R) ⟶ S),
    ∃ (V : Type) (_ : AddCommMonoid V) (_ : Module R V) (_ : Module.Finite R V)
      (j : (A.baseChange f).toScheme ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V)),
      IsClosedImmersion j ∧
        j ≫ (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V) ↘ Spec (.of R)) =
          (A.baseChange f).toOver.hom ∧
        Nonempty (((InvertibleSheaf.pullback (pullback.fst A.toOver.hom f)).obj M).obj ≅
          (Scheme.Modules.pullback j).obj
            (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V) 1))

/-- `RelProjEmbedding` is stable under arbitrary base change `g : S' ⟶ S`. -/
theorem RelProjEmbedding.baseChange {S S' : Scheme.{0}} {A : AbelianScheme S}
    {M : InvertibleSheaf A.toScheme} (h : RelProjEmbedding A M) (g : S' ⟶ S) :
    RelProjEmbedding (A.baseChange g)
      ((InvertibleSheaf.pullback (pullback.fst A.toOver.hom g)).obj M) := by
  intro R _ f
  obtain ⟨V, _, _, _, j, hj_cl, hj_spec, ⟨eM⟩⟩ := h R (f ≫ g)
  let eBC : ((A.baseChange g).baseChange f).toScheme ≅ (A.baseChange (f ≫ g)).toScheme :=
    pullbackLeftPullbackSndIso A.toOver.hom g f
  have heBC_snd : eBC.hom ≫ (A.baseChange (f ≫ g)).toOver.hom =
      ((A.baseChange g).baseChange f).toOver.hom := by
    change (pullbackLeftPullbackSndIso A.toOver.hom g f).hom ≫ pullback.snd A.toOver.hom (f ≫ g) =
      pullback.snd (pullback.snd A.toOver.hom g) f
    simp
  have heBC_fst : eBC.hom ≫ pullback.fst A.toOver.hom (f ≫ g) =
      pullback.fst (A.baseChange g).toOver.hom f ≫ pullback.fst A.toOver.hom g := by
    change (pullbackLeftPullbackSndIso A.toOver.hom g f).hom ≫ pullback.fst A.toOver.hom (f ≫ g) =
      pullback.fst (pullback.snd A.toOver.hom g) f ≫ pullback.fst A.toOver.hom g
    simp
  let j' : ((A.baseChange g).baseChange f).toScheme ⟶
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V) := eBC.hom ≫ j
  have : IsClosedImmersion j' := inferInstance
  refine ⟨V, inferInstance, inferInstance, inferInstance, j', inferInstance, ?_, ⟨?_⟩⟩
  · rw [Category.assoc, hj_spec, heBC_snd]
  · let e1 := (InvertibleSheaf.pullbackComp (pullback.fst (A.baseChange g).toOver.hom f)
      (pullback.fst A.toOver.hom g)).app M
    let e2 : (InvertibleSheaf.pullback
        (pullback.fst (A.baseChange g).toOver.hom f ≫ pullback.fst A.toOver.hom g)).obj M ≅
        (InvertibleSheaf.pullback (eBC.hom ≫ pullback.fst A.toOver.hom (f ≫ g))).obj M :=
      eqToIso (congrArg (fun u ↦ (InvertibleSheaf.pullback u).obj M) heBC_fst.symm)
    let e3 := ((InvertibleSheaf.pullbackComp eBC.hom (pullback.fst A.toOver.hom (f ≫ g))).app M).symm
    let e4 := (Scheme.Modules.pullback eBC.hom).mapIso eM
    let e5 := (Scheme.Modules.pullbackComp eBC.hom j).app
      (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V) 1)
    exact (SheafOfModules.isInvertible _).ι.mapIso (e1 ≪≫ e2 ≪≫ e3) ≪≫ e4 ≪≫ e5

/-- `ParallelogramLaw` is stable under arbitrary base change `g : S' ⟶ S`. -/
theorem parallelogramLaw_baseChange {S S' : Scheme.{0}} (A : AbelianScheme S)
    {M : LineBundleClass A.toScheme}
    (hM : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj M) (g : S' ⟶ S) :
    @LineBundleClass.ParallelogramLaw _ (A.baseChange g).toOver (A.baseChange g).grpObj
      (LineBundleClass.pullback (pullback.fst A.toOver.hom g) M) := by
  let _ : GrpObj A.toOver := A.grpObj
  let _ : GrpObj (A.baseChange g).toOver := (A.baseChange g).grpObj
  rw [LineBundleClass.parallelogramLaw_iff]
  intro T x y
  let push (Z : Over S') : (Z ⟶ (A.baseChange g).toOver) ≃* ((Over.map g).obj Z ⟶ A.toOver) :=
    TauCeti.GroupScheme.baseChangePointMulEquiv g (Grp.mk A.toOver) Z
  have hpush_left (f : T ⟶ (A.baseChange g).toOver) :
      (push T f).left = f.left ≫ pullback.fst A.toOver.hom g :=
    TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left g (Grp.mk A.toOver) T f
  have h := (LineBundleClass.parallelogramLaw_iff M).mp hM ((Over.map g).obj T) (push T x) (push T y)
  let p1 : (A.baseChange g).toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom g
  have hpb (u : T ⟶ (A.baseChange g).toOver) :
      LineBundleClass.pullback u.left (LineBundleClass.pullback p1 M) =
        LineBundleClass.pullback (push T u).left M :=
    (LineBundleClass.pullback_comp u.left p1 M).trans
      (congrArg (fun φ ↦ LineBundleClass.pullback φ M) (hpush_left u).symm)
  change (LineBundleClass.pullback (x * y).left (LineBundleClass.pullback p1 M) *
      LineBundleClass.pullback (x / y).left (LineBundleClass.pullback p1 M)) *
      LineBundleClass.pullback (1 : T ⟶ (A.baseChange g).toOver).left (LineBundleClass.pullback p1 M) ^ 2 =
      (LineBundleClass.pullback x.left (LineBundleClass.pullback p1 M) *
        LineBundleClass.pullback y.left (LineBundleClass.pullback p1 M)) ^ 2
  simp only [hpb, map_mul, map_div, map_one]
  exact h

/-- `RelProjEmbedding` implies `IsProjectiveOver R` over `Spec R`. -/
lemma isProjectiveOver_of_relProjEmbedding {R : Type} [CommRing R]
    (A : AbelianScheme (Spec (.of R))) (M : InvertibleSheaf A.toScheme)
    (hproj : RelProjEmbedding A M) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    A.toScheme.IsProjectiveOver R := by
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  obtain ⟨V, _, _, _, j, hj_cl, hj_spec, -⟩ := hproj R (𝟙 (Spec (.of R)))
  let e : A.toScheme ≅ (A.baseChange (𝟙 (Spec (.of R)))).toScheme :=
    (asIso (pullback.fst A.toOver.hom (𝟙 (Spec (.of R))))).symm
  have he_snd : e.hom ≫ (A.baseChange (𝟙 (Spec (.of R)))).toOver.hom = A.toOver.hom := by
    have hcond : pullback.fst A.toOver.hom (𝟙 (Spec (.of R))) ≫ A.toOver.hom =
        pullback.snd A.toOver.hom (𝟙 (Spec (.of R))) := by
      simpa using pullback.condition (f := A.toOver.hom) (g := 𝟙 (Spec (.of R)))
    have he_fst : (asIso (pullback.fst A.toOver.hom (𝟙 (Spec (.of R))))).inv ≫
        pullback.fst A.toOver.hom (𝟙 (Spec (.of R))) = 𝟙 A.toScheme :=
      (asIso (pullback.fst A.toOver.hom (𝟙 (Spec (.of R))))).inv_hom_id
    calc e.hom ≫ (A.baseChange (𝟙 (Spec (.of R)))).toOver.hom
        = (asIso (pullback.fst A.toOver.hom (𝟙 (Spec (.of R))))).inv ≫
            pullback.snd A.toOver.hom (𝟙 (Spec (.of R))) := rfl
      _ = ((asIso (pullback.fst A.toOver.hom (𝟙 (Spec (.of R))))).inv ≫
            pullback.fst A.toOver.hom (𝟙 (Spec (.of R)))) ≫ A.toOver.hom := by
          rw [← hcond, Category.assoc]
      _ = A.toOver.hom := by rw [he_fst, Category.id_comp]
  let j' : A.toScheme ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V) := e.hom ≫ j
  have : IsClosedImmersion j' := inferInstance
  have hj'_over : j'.IsOver (Spec (.of R)) := ⟨by
    change (e.hom ≫ j) ≫ (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V) ↘ Spec (.of R)) =
      A.toOver.hom
    rw [Category.assoc, hj_spec, he_snd]⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion R j'

/-- Every invertible sheaf on an abelian scheme `A → Spec R` has `R`-flat stalks (since `A → Spec R`
is flat and every invertible sheaf is locally isomorphic to `𝒪_A`). -/
lemma abelian_invertible_flat_stalk {R : Type} [CommRing R]
    (A : AbelianScheme (Spec (.of R))) (M : InvertibleSheaf A.toScheme) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    ∀ x : A.toScheme, Module.Flat R (M.obj.presheaf.stalk x) := by
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  intro x
  obtain ⟨U, t, hxU⟩ := M.obj.exists_mem_trivialization x
  obtain ⟨_, ⟨W₀, hW, rfl⟩, hxW, hWU⟩ :=
    A.toScheme.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
  let W : A.toScheme.Opens := W₀
  have hAffW : IsAffine W.toScheme := hW
  have hflat : Flat (W.ι ≫ A.toOver.hom) := inferInstance
  have hφFlat : ((Scheme.ΓSpecIso (.of R)).inv ≫ (W.ι ≫ A.toOver.hom).appTop).hom.Flat := by
    rw [CommRingCat.hom_comp]
    exact (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)).comp
      (Scheme.Hom.flat_appTop (W.ι ≫ A.toOver.hom))
  let _ : Algebra R Γ(W.toScheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (W.ι ≫ A.toOver.hom).appTop).hom.toAlgebra
  have : Module.Flat R Γ(W.toScheme, ⊤) := RingHom.flat_algebraMap_iff.mp hφFlat
  let V : A.toScheme.Opens := W.ι ''ᵁ ⊤
  have hVW : V = W := W.ι.image_top_eq_opensRange.trans W.opensRange_ι
  let _ : Module R Γ(M.obj, V) := sectionsBaseModule R M.obj V
  let coord : Γ(M.obj, V) ≃ₗ[Γ(A.toScheme, V)] Γ(A.toScheme, V) :=
    trivializationCoordinate M.obj t (homOfLE (hVW.le.trans hWU))
  let e : Γ(M.obj, V) ≃ₗ[R] Γ(W.toScheme, ⊤) :=
    { toFun := fun s ↦ coord s
      invFun := fun s ↦ coord.symm s
      left_inv := fun s ↦ coord.symm_apply_apply s
      right_inv := fun s ↦ coord.apply_symm_apply s
      map_add' := fun a b ↦ coord.map_add a b
      map_smul' := fun r s ↦ by
        rw [RingHom.id_apply]
        have hcoord : coord (r • s) =
            ((A.toScheme.baseRingToStructurePresheaf R).app (Opposite.op V)).hom r • coord s :=
          coord.map_smul _ s
        rw [hcoord, smul_eq_mul]
        have hact : ((A.toScheme.baseRingToStructurePresheaf R).app (Opposite.op V)).hom r =
            algebraMap R Γ(W.toScheme, ⊤) r := by
          rw [Scheme.baseRingToStructurePresheaf_app]
          have hbase : CommRingCat.ofHom (baseRingToGlobalSections R A.toScheme) =
              (Scheme.ΓSpecIso (.of R)).inv ≫ A.toOver.hom.appTop := by
            ext c; exact baseRingToGlobalSections_apply R A.toScheme c
          change A.toScheme.presheaf.map V.leTop.op (baseRingToGlobalSections R A.toScheme r) =
            ((Scheme.ΓSpecIso (.of R)).inv ≫ (W.ι ≫ A.toOver.hom).appTop).hom r
          rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← hbase,
            CommRingCat.comp_apply, CommRingCat.ofHom_apply, Scheme.Opens.ι_appTop]
          rfl
        exact congrArg (· * (show Γ(W.toScheme, ⊤) from coord s)) hact }
  have : Module.Flat R Γ(M.obj, V) := Module.Flat.of_linearEquiv e
  have : M.obj.IsFinitePresentation :=
    ((InvertibleSheaf.toFiniteLocallyFree A.toScheme).obj M).property.2
  have : M.obj.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M.obj
  have hVaff : IsAffineOpen V := by rw [hVW]; exact hW
  have hxV : x ∈ V := by rw [hVW]; exact hxW
  exact flat_stalk_of_flat_sections R M.obj hVaff ⟨x, hxV⟩

/-- **Affine Link 2 (Grauert Ample Vanishing & Base Change, arbitrary characteristic)**:
over any reduced Noetherian ring `R`, for an abelian scheme `A → Spec R` and `M` with
`ParallelogramLaw` and `RelProjEmbedding`, for every `m ≥ 1`:
1. `H^q(A, M^{⊗ m}) = 0` (`Subsingleton`) for all `q > 0`;
2. `H⁰(A, M^{⊗ m})` is finite projective over `R` of rank equal to fiberwise `dim H⁰`, and commutes
   with EVERY base change `R → R'`! -/
theorem grauert_ample_affine_anyChar {R : Type} [CommRing R] [IsNoetherianRing R] [IsReduced R]
    (A : AbelianScheme (Spec (.of R))) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {m : ℕ} (hm : 0 < m) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    letI : Module R (Cohomology (TauCeti.tensorPow M m).obj 0) :=
      cohomologyBaseModule R A.toScheme (TauCeti.tensorPow M m).obj 0
    (∀ q > 0, Subsingleton (Cohomology (TauCeti.tensorPow M m).obj q)) ∧
    Module.Finite R (Cohomology (TauCeti.tensorPow M m).obj 0) ∧
    Module.Projective R (Cohomology (TauCeti.tensorPow M m).obj 0) ∧
    (∀ p : PrimeSpectrum R,
      Module.rankAtStalk (R := R) (Cohomology (TauCeti.tensorPow M m).obj 0) p =
        Module.finrank p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (pullback.fst (A.toScheme ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj
              (TauCeti.tensorPow M m).obj) 0)) ∧
    (∀ (R' : Type) [CommRing R'] [Algebra R R'] {Y : Scheme.{0}} [Y.Over (Spec (.of R'))]
      {g : Y ⟶ A.toScheme}
      (_ : IsPullback g (Y ↘ Spec (.of R')) A.toOver.hom
        (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
      letI : Module R' (Cohomology ((Scheme.Modules.pullback g).obj
          (TauCeti.tensorPow M m).obj) 0) :=
        cohomologyBaseModule R' Y _ 0
      Nonempty (R' ⊗[R] Cohomology (TauCeti.tensorPow M m).obj 0 ≃ₗ[R']
        Cohomology ((Scheme.Modules.pullback g).obj (TauCeti.tensorPow M m).obj) 0)) := by
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  have : A.toScheme.IsProjectiveOver R := isProjectiveOver_of_relProjEmbedding A M hproj
  have : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
  have : A.toScheme.IsSeparated := Scheme.IsSeparated.of_isSeparated A.toOver.hom
  have : (TauCeti.tensorPow M m).obj.IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent A.toScheme).obj
      ((InvertibleSheaf.toFiniteLocallyFree A.toScheme).obj (TauCeti.tensorPow M m))).property
  have : (TauCeti.tensorPow M m).obj.IsFinitePresentation :=
    ((InvertibleSheaf.toFiniteLocallyFree A.toScheme).obj (TauCeti.tensorPow M m)).property.2
  have : (TauCeti.tensorPow M m).obj.IsFiniteType := inferInstance
  have hMflat := abelian_invertible_flat_stalk A (TauCeti.tensorPow M m)
  have hfin : ∀ q : ℕ, Module.Finite R (Cohomology (TauCeti.tensorPow M m).obj q) :=
    fun q ↦ Scheme.Modules.finite_cohomology_of_isProjectiveOver R (TauCeti.tensorPow M m).obj q
  -- Fiberwise vanishing for all primes `p : PrimeSpectrum R` and all `q > 0`!
  have hfib_van : ∀ (p : PrimeSpectrum R) (q : ℕ), 0 < q →
      Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst (A.toScheme ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj
          (TauCeti.tensorPow M m).obj) q) := by
    intro p q hq
    let K := p.asIdeal.ResidueField
    let fp : Spec (.of K) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let Ap := A.baseChange fp
    let Mp : InvertibleSheaf Ap.toScheme :=
      (InvertibleSheaf.pullback (pullback.fst A.toOver.hom fp)).obj M
    have hpar_p : @LineBundleClass.ParallelogramLaw _ Ap.toOver Ap.grpObj (LineBundleClass.mk Mp) := by
      rw [show LineBundleClass.mk Mp =
          LineBundleClass.pullback (pullback.fst A.toOver.hom fp) (LineBundleClass.mk M) from
        (LineBundleClass.pullback_mk (pullback.fst A.toOver.hom fp) M).symm]
      exact parallelogramLaw_baseChange A hpar fp
    obtain ⟨V, _, _, _, j, hj_cl, -, hMp⟩ := hproj K fp
    have hvan_p := subsingleton_cohomology_pos_of_veryAmple_parallelogram_anyChar Ap Mp hpar_p j hMp hm hq
    obtain ⟨ePow⟩ := InvertibleSheaf.nonempty_pullback_tensorPow_iso (pullback.fst A.toOver.hom fp) M m
    let eH := (cohomologyFunctor Ap.toScheme q).mapIso ePow
    exact ⟨fun x y ↦ by
      have hxy : eH.hom x = eH.hom y := @Subsingleton.elim _ hvan_p _ _
      have hxy' := congrArg eH.inv hxy
      have h1 : ∀ z, eH.inv (eH.hom z) = z := fun z ↦ ConcreteCategory.congr_hom eH.hom_inv_id z
      erw [h1, h1] at hxy'; exact hxy'⟩
  have hfib_zero : ∀ q > 0,
      (fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (A.toScheme ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj
            (TauCeti.tensorPow M m).obj) q)) =
      fun _ ↦ 0 := fun q hq ↦ funext fun p ↦ by
    have := hfib_van p q hq
    exact Module.finrank_zero_of_subsingleton
  have hlc_pos : ∀ q > 0, IsLocallyConstant (fun p : PrimeSpectrum R ↦
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (A.toScheme ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj
            (TauCeti.tensorPow M m).obj) q)) :=
    fun q hq ↦ by rw [hfib_zero q hq]; exact IsLocallyConstant.const 0
  -- Deduce `H^q(A, M^{⊗ m}) = 0` for all `q > 0`!
  have hvan_all : ∀ q > 0, Subsingleton (Cohomology (TauCeti.tensorPow M m).obj q) := by
    intro q hq
    let _ : Module R (Cohomology (TauCeti.tensorPow M m).obj q) :=
      cohomologyBaseModule R A.toScheme (TauCeti.tensorPow M m).obj q
    have hfin_q : Module.Finite R (Cohomology (TauCeti.tensorPow M m).obj q) := hfin q
    have hproj_q := projective_cohomology_of_isLocallyConstant_finrank_cohomology_fiber
      (TauCeti.tensorPow M m).obj hMflat hfin (hlc_pos q hq)
    refine (Module.support_eq_empty_iff (R := R)).mp (Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_)
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hp
    have hrank0 : Module.rankAtStalk (R := R) (Cohomology (TauCeti.tensorPow M m).obj q) p = 0 := by
      rw [rankAtStalk_cohomology_eq_finrank_cohomology_fiber (TauCeti.tensorPow M m).obj hMflat hfin
        (hlc_pos q hq) p, congrFun (hfib_zero q hq) p]
    have hdim0 : Module.finrank p.asIdeal.ResidueField
        (p.asIdeal.ResidueField ⊗[R] Cohomology (TauCeti.tensorPow M m).obj q) = 0 := by
      rwa [Module.rankAtStalk_eq] at hrank0
    have : Module.Finite p.asIdeal.ResidueField
        (p.asIdeal.ResidueField ⊗[R] Cohomology (TauCeti.tensorPow M m).obj q) :=
      Module.Finite.base_change R _ _
    exact not_nontrivial_iff_subsingleton.mpr (Module.finrank_zero_iff.mp hdim0) hp
  refine ⟨hvan_all, hfin 0,
    projective_cohomology_zero_of_isLocallyConstant_finrank_cohomology_one_fiber
      (TauCeti.tensorPow M m).obj hMflat hfin (hlc_pos 1 (by norm_num)),
    fun p ↦ rankAtStalk_cohomology_zero_eq_finrank_cohomology_fiber
      (TauCeti.tensorPow M m).obj hMflat hfin (hlc_pos 1 (by norm_num)) p, ?_⟩
  intro R' _ _ Y _ g H
  exact nonempty_linearEquiv_tensor_cohomology_pullback_of_succ
    (TauCeti.tensorPow M m).obj hMflat hfin (n := 0) (hlc_pos 1 (by norm_num)) R' H

/-- **Affine Link 2 (Grauert Ample Vanishing & Base Change)**:
backward-compatible wrapper taking `h2 : IsUnit (2 : R)`. -/
theorem grauert_ample_affine {R : Type} [CommRing R] [IsNoetherianRing R] [IsReduced R]
    (_h2 : IsUnit (2 : R)) (A : AbelianScheme (Spec (.of R))) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {m : ℕ} (hm : 0 < m) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    letI : Module R (Cohomology (TauCeti.tensorPow M m).obj 0) :=
      cohomologyBaseModule R A.toScheme (TauCeti.tensorPow M m).obj 0
    (∀ q > 0, Subsingleton (Cohomology (TauCeti.tensorPow M m).obj q)) ∧
    Module.Finite R (Cohomology (TauCeti.tensorPow M m).obj 0) ∧
    Module.Projective R (Cohomology (TauCeti.tensorPow M m).obj 0) ∧
    (∀ p : PrimeSpectrum R,
      Module.rankAtStalk (R := R) (Cohomology (TauCeti.tensorPow M m).obj 0) p =
        Module.finrank p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (pullback.fst (A.toScheme ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj
              (TauCeti.tensorPow M m).obj) 0)) ∧
    (∀ (R' : Type) [CommRing R'] [Algebra R R'] {Y : Scheme.{0}} [Y.Over (Spec (.of R'))]
      {g : Y ⟶ A.toScheme}
      (_ : IsPullback g (Y ↘ Spec (.of R')) A.toOver.hom
        (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
      letI : Module R' (Cohomology ((Scheme.Modules.pullback g).obj
          (TauCeti.tensorPow M m).obj) 0) :=
        cohomologyBaseModule R' Y _ 0
      Nonempty (R' ⊗[R] Cohomology (TauCeti.tensorPow M m).obj 0 ≃ₗ[R']
        Cohomology ((Scheme.Modules.pullback g).obj (TauCeti.tensorPow M m).obj) 0)) :=
  grauert_ample_affine_anyChar A M hpar hproj hm

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
