module

public import Lib.General.Groups.RationalGL2.BorelSchemeBridge
public import Lib.General.Groups.RationalGL2.RationalModules
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Adjunction
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Adjunction
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Identity
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Transitivity
public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Polynomial
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Induction `Ind_B^{GL₂}`, costandard/Weyl modules, and the tensor identity

This module specializes TauCeti's cotensor induction to `B ↪ GL₂` over any commutative ring `R`,
defines the costandard modules `∇(a, b)`, `∇(n)`, `∇₀(2k)`, the symmetric powers `Symⁿ(std)` with
their explicit monomial bases, and the Weyl modules `Δ₀(2k) := Sym^{2k}(std)∨ ⊗ det^k`, and states:

* Preservation of injectives (`indBToGL2_preserves_injectives`) and acyclicity of cofree
  `B`-modules (`indBToGL2_cofree_iso`, `rightDerivedInd_cofree_isZero`).
* The tensor identity `Ind_B^{GL₂}(V|_B ⊗ M) ≅ V ⊗ Ind_B^{GL₂}(M)` and its derived version
  `Rⁱ Ind_B^{GL₂}(V|_B ⊗ M) ≅ V ⊗ Rⁱ Ind_B^{GL₂}(M)` for every `R`-flat `GL₂`-module `V`
  (`tensor_identity`, `rightDerivedInd_tensor_identity_natural`).
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

/-! ### Induction functor, Frobenius reciprocity, and derived induction -/

/-- The algebraic induction functor `Ind_B^{GL₂} : BMod R ⥤ GL2Mod R`. -/
noncomputable abbrev indBToGL2 : BMod R ⥤ GL2Mod R :=
  TauCeti.ComoduleCat.inducedFunctor.{u, u, u, u} (gl2ToB R).hom.toCoalgHom

/-- **Frobenius reciprocity**: restriction `Res_B^{GL₂}` is left adjoint to `Ind_B^{GL₂}`. -/
noncomputable def frobeniusReciprocity : resB R ⊣ indBToGL2 R :=
  TauCeti.ComoduleCat.inducedAdjunction.{u, u, u, u} (gl2ToB R).hom.toCoalgHom

/-- Right derived induction functors `Rⁱ Ind_B^{GL₂} : BMod R ⥤ GL2Mod R`. -/
noncomputable abbrev rightDerivedInd (i : ℕ) : BMod R ⥤ GL2Mod R :=
  (indBToGL2 R).rightDerived i

/-! ### Costandard modules `∇(a, b)`, `∇(n)`, `∇₀(2k)`, symmetric powers, and Weyl modules -/

/-- The costandard module `∇(a, b) := Ind_B^{GL₂}(χ(a, b))`.
With upper-triangular `B`, `∇(a, b)` is nonzero iff `a ≤ b`. -/
noncomputable abbrev nablaWeight (a b : ℤ) : GL2Mod R :=
  (indBToGL2 R).obj (charModule R a b)

/-- The polynomial costandard module `∇(n) := Ind_B^{GL₂}(χ(0, n)) ≅ Symⁿ(std)`. -/
noncomputable abbrev nabla (n : ℕ) : GL2Mod R :=
  nablaWeight R 0 (n : ℤ)

/-- The trivial-central-character costandard module `∇₀(2k) := Ind_B^{GL₂}(χ(-k, k))`,
corresponding to `∇(2k)` for `SL₂` extended trivially on the center of `GL₂` (`BS2` §7.4). -/
noncomputable abbrev nablaSL (k : ℕ) : GL2Mod R :=
  nablaWeight R (-(k : ℤ)) (k : ℤ)

/-- The `n`-th symmetric power `Symⁿ(std)` as a rational `GL₂`-module via TauCeti's
`Comodule.symmetricPowerSubcomodule`. -/
noncomputable def symPowStd (n : ℕ) : GL2Mod R :=
  letI := stdComodule R
  letI := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  TauCeti.ComoduleCat.of R (OGL2 R)
    (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) n)

private lemma finite_degree_eq (n : ℕ) : Finite {d : Fin 2 →₀ ℕ // d.degree = n} := by
  have hsum : ∀ d : {d : Fin 2 →₀ ℕ // d.degree = n}, d.1 0 + d.1 1 = n := fun d ↦ by
    have h := d.2
    rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) (by simp),
      Fin.sum_univ_two] at h
    exact h
  refine Finite.of_injective
    (f := fun d : {d : Fin 2 →₀ ℕ // d.degree = n} ↦
      ((⟨d.1 0, Nat.lt_succ_of_le (by have := hsum d; omega)⟩,
        ⟨d.1 1, Nat.lt_succ_of_le (by have := hsum d; omega)⟩) : Fin (n + 1) × Fin (n + 1))) ?_
  intro a b hab
  apply Subtype.ext
  ext i
  fin_cases i
  · exact congrArg (fun p ↦ p.1.val) hab
  · exact congrArg (fun p ↦ p.2.val) hab

/-- Linear equivalence identifying `Symⁿ(std)` with the free module of homogeneous degree-`n`
monomials in two variables. -/
noncomputable def symPowStdEquivFinsupp (n : ℕ) :
    symPowStd R n ≃ₗ[R] ({d : Fin 2 →₀ ℕ // d.degree = n} →₀ R) :=
  letI := stdComodule R
  letI := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  let e : SymmetricAlgebra R (Std R) ≃ₗ[R] MvPolynomial (Fin 2) R :=
    (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin 2))).toLinearEquiv
  let e₀ : symPowStd R n ≃ₗ[R] TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Std R) n :=
    LinearEquiv.ofEq _ _
      (TauCeti.Comodule.symmetricPowerSubcomodule_toSubmodule (R := R) (H := OGL2 R) (M := Std R) n)
  let e₁ : TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Std R) n ≃ₗ[R]
      MvPolynomial.homogeneousSubmodule (Fin 2) R n :=
    (e.submoduleMap (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Std R) n)).trans
      (LinearEquiv.ofEq _ _ (TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial
        R (Std R) (Pi.basisFun R (Fin 2)) n))
  let e₂ : MvPolynomial.homogeneousSubmodule (Fin 2) R n ≃ₗ[R]
      AddMonoidAlgebra.supported R R {d : Fin 2 →₀ ℕ | d.degree = n} :=
    LinearEquiv.ofEq _ _ (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported (Fin 2) R n)
  e₀.trans (e₁.trans (e₂.trans (AddMonoidAlgebra.supportedEquivFinsupp _)))

/-- Explicit monomial basis of `Symⁿ(std)` over `R`. -/
noncomputable def symPowStdBasis (n : ℕ) :
    Module.Basis {d : Fin 2 →₀ ℕ // d.degree = n} R (symPowStd R n) :=
  Finsupp.basisSingleOne.map (symPowStdEquivFinsupp R n).symm

instance instFinite_symPowStd (n : ℕ) : Module.Finite R (symPowStd R n) := by
  have := finite_degree_eq n
  exact Module.Finite.of_basis (symPowStdBasis R n)

instance instProjective_symPowStd (n : ℕ) : Module.Projective R (symPowStd R n) :=
  Module.Projective.of_basis (symPowStdBasis R n)

/-- The trivial-central-character Weyl module `Δ₀(2k) := Sym^{2k}(std)∨ ⊗ det^k` (`BS2` L660). -/
noncomputable def weylSL (k : ℕ) : GL2Mod R :=
  letI : TauCeti.Comodule R (OGL2 R) (Module.Dual R (symPowStd R (2 * k))) :=
    TauCeti.Comodule.dual R (OGL2 R) (symPowStd R (2 * k))
  tensorGL2 R (TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R (symPowStd R (2 * k))))
    (detPowModule R (k : ℤ))

/-! ### Injectives, cofree acyclicity, and the tensor identity -/

private instance instPreservesMonomorphisms_resB : (resB R).PreservesMonomorphisms where
  preserves {V W} f _ := by
    have hinj : Function.Injective f := (ModuleCat.mono_iff_injective _).mp
      ((forget₂ (GL2Mod R) (ModuleCat.{u} R)).map_mono f)
    exact (forget₂ (BMod R) (ModuleCat.{u} R)).mono_of_mono_map
      ((ModuleCat.mono_iff_injective _).mpr hinj)

/-- `Ind_B^{GL₂}` preserves injective objects (being right adjoint to exact `resB`). -/
theorem indBToGL2_preserves_injectives (I : BMod R) [Injective I] :
    Injective ((indBToGL2 R).obj I) :=
  Injective.injective_of_adjoint (frobeniusReciprocity R) I

noncomputable def indCofreeAdj₁ :
    forget₂ (GL2Mod R) (ModuleCat.{u} R) ⊣
      TauCeti.ComoduleCat.cofreeFunctor R (OB R) ⋙ indBToGL2 R :=
  let e : resB R ⋙ forget₂ (BMod R) (ModuleCat.{u} R) ≅
      forget₂ (GL2Mod R) (ModuleCat.{u} R) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  ((frobeniusReciprocity R).comp (TauCeti.ComoduleCat.cofreeAdjunction R (OB R))).ofNatIsoLeft e

noncomputable def indCofreeNatIso :
    TauCeti.ComoduleCat.cofreeFunctor R (OB R) ⋙ indBToGL2 R ≅
      TauCeti.ComoduleCat.cofreeFunctor R (OGL2 R) :=
  (indCofreeAdj₁ R).rightAdjointUniq (TauCeti.ComoduleCat.cofreeAdjunction R (OGL2 R))

lemma indCofree_counit_hom (N : ModuleCat.{u} R) :
    (forget₂ (GL2Mod R) (ModuleCat.{u} R)).map ((indCofreeNatIso R).app N).hom ≫
        (TauCeti.ComoduleCat.cofreeAdjunction R (OGL2 R)).counit.app N =
      (indCofreeAdj₁ R).counit.app N :=
  (indCofreeAdj₁ R).rightAdjointUniq_hom_app_counit
    (TauCeti.ComoduleCat.cofreeAdjunction R (OGL2 R)) N

lemma indCofree_counit_inv (N : ModuleCat.{u} R) :
    (forget₂ (GL2Mod R) (ModuleCat.{u} R)).map ((indCofreeNatIso R).app N).inv ≫
        (indCofreeAdj₁ R).counit.app N =
      (TauCeti.ComoduleCat.cofreeAdjunction R (OGL2 R)).counit.app N := by
  rw [← indCofree_counit_hom R N, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

lemma indCofreeAdj₁_counit_hom (N : ModuleCat.{u} R) :
    ((indCofreeAdj₁ R).counit.app N).hom =
      ((TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).counit.app N).hom ∘ₗ
        ((frobeniusReciprocity R).counit.app
          ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N)).toLinearMap := by
  have h : (indCofreeAdj₁ R).counit.app N =
      (forget₂ (BMod R) (ModuleCat.{u} R)).map
          ((frobeniusReciprocity R).counit.app
            ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N)) ≫
        (TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).counit.app N := by
    dsimp only [indCofreeAdj₁, Adjunction.ofNatIsoLeft, Adjunction.comp, NatIso.ofComponents]
    exact Category.id_comp _
  exact congr_arg ModuleCat.Hom.hom h

lemma cofreeAdj_counit_hom {H : Type u} [CommRing H] [HopfAlgebra R H]
    (N : ModuleCat.{u} R) :
    ((TauCeti.ComoduleCat.cofreeAdjunction R H).counit.app N).hom =
      TauCeti.Comodule.cofreeCounit R H N := by
  ext x; simp

/-- Inducing a cofree `B`-comodule yields the cofree `GL₂`-comodule on the same underlying module. -/
theorem indBToGL2_cofree_iso (N : ModuleCat.{u} R) :
    Nonempty ((indBToGL2 R).obj ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N) ≅
      (TauCeti.ComoduleCat.cofreeFunctor R (OGL2 R)).obj N) :=
  ⟨(indCofreeNatIso R).app N⟩

private instance instAdditive_cofreeFunctor {C : Type u} [AddCommMonoid C] [Module R C]
    [Coalgebra R C] : (TauCeti.ComoduleCat.cofreeFunctor R C).Additive where
  map_add {M N f g} := TauCeti.Comodule.Hom.ext fun x ↦ by
    let x' : M ⊗[R] C := x
    change (f + g).hom.rTensor C x' = f.hom.rTensor C x' + g.hom.rTensor C x'
    rw [ModuleCat.hom_add, LinearMap.rTensor_add, LinearMap.add_apply]

private lemma exact_cofreeMap_of_exact {C : Type u} [AddCommGroup C] [Module R C] [Coalgebra R C]
    [Module.Flat R C] {X Y Z : ModuleCat.{u} R} {f : X ⟶ Y} {g : Y ⟶ Z} (hfg : f ≫ g = 0)
    (hex : (ShortComplex.mk f g hfg).Exact) :
    (ShortComplex.mk ((TauCeti.ComoduleCat.cofreeFunctor R C).map f)
      ((TauCeti.ComoduleCat.cofreeFunctor R C).map g)
      (by rw [← Functor.map_comp, hfg, Functor.map_zero])).Exact :=
  TauCeti.ComoduleCat.shortComplex_exact _
    (Module.Flat.rTensor_exact C (LinearMap.exact_iff.mpr hex.moduleCat_range_eq_ker.symm))

private lemma exactAt_cofreeMap_succ {C : Type u} [AddCommGroup C] [Module R C] [Coalgebra R C]
    [Module.Flat R C] {X : ModuleCat.{u} R} (J : InjectiveResolution X) (n : ℕ) :
    (((TauCeti.ComoduleCat.cofreeFunctor R C).mapHomologicalComplex _).obj J.cocomplex).ExactAt
      (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
  exact exact_cofreeMap_of_exact R _ (J.exact_succ n)

private noncomputable def cofreeResolution (N : ModuleCat.{u} R)
    (J : InjectiveResolution N) :
    InjectiveResolution ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N) :=
  let ι₀ : N ⟶ J.cocomplex.X 0 :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 N).inv ≫ J.ι.f 0
  have hι₀ : ι₀ ≫ J.cocomplex.d 0 1 = 0 := by simp [ι₀]
  { cocomplex := ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).mapHomologicalComplex _).obj
      J.cocomplex
    injective n := by
      change Injective (TauCeti.ComoduleCat.cofree R (OB R) (J.cocomplex.X n))
      infer_instance
    ι := (CochainComplex.fromSingle₀Equiv _ _).symm
      ⟨(TauCeti.ComoduleCat.cofreeFunctor R (OB R)).map ι₀,
        by dsimp; rw [← Functor.map_comp, hι₀, Functor.map_zero]⟩
    quasiIso := ⟨fun n ↦ by
      cases n with
      | zero =>
        rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros _ rfl rfl (by simp)]
        refine (ShortComplex.exact_and_mono_f_iff_of_iso
          (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp))).2 ⟨?_, ?_⟩
        · have hex₀ : (ShortComplex.mk ι₀ (J.cocomplex.d 0 1) hι₀).Exact := by
            refine ShortComplex.exact_of_iso ?_ J.exact₀
            exact ShortComplex.isoMk (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 N)
              (Iso.refl _) (Iso.refl _) (by simp [ι₀]) (by simp)
          exact exact_cofreeMap_of_exact R _ hex₀
        · have hinj : Function.Injective ι₀ := (ModuleCat.mono_iff_injective _).mp inferInstance
          exact (forget₂ (BMod R) (ModuleCat.{u} R)).mono_of_mono_map
            ((ModuleCat.mono_iff_injective _).mpr (Module.Flat.rTensor_preserves_injective_linearMap
              ι₀.hom hinj))
      | succ n =>
        rw [quasiIsoAt_iff_exactAt]
        · exact exactAt_cofreeMap_succ R J n
        · exact CochainComplex.exactAt_succ_single_obj _ _⟩ }

/-- Every cofree `B`-comodule is acyclic for `Ind_B^{GL₂}`: `R^{n+1} Ind_B^{GL₂}(N ⊗ O(B)) = 0`. -/
theorem rightDerivedInd_cofree_isZero (N : ModuleCat.{u} R) (n : ℕ) :
    Limits.IsZero ((rightDerivedInd R (n + 1)).obj
      ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N)) := by
  let J : InjectiveResolution N := injectiveResolution N
  let I := cofreeResolution R N J
  refine Limits.IsZero.of_iso ?_ (I.isoRightDerivedObj (indBToGL2 R) (n + 1))
  let e : ((indBToGL2 R).mapHomologicalComplex _).obj
        (((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).mapHomologicalComplex _).obj J.cocomplex) ≅
      ((TauCeti.ComoduleCat.cofreeFunctor R (OGL2 R)).mapHomologicalComplex _).obj J.cocomplex :=
    HomologicalComplex.Hom.isoOfComponents
      (fun k ↦ (indCofreeNatIso R).app (J.cocomplex.X k))
      (fun i j _ ↦ ((indCofreeNatIso R).hom.naturality (J.cocomplex.d i j)).symm)
  refine Limits.IsZero.of_iso ?_
    ((HomologicalComplex.homologyFunctor (GL2Mod R) _ (n + 1)).mapIso e)
  exact (exactAt_cofreeMap_succ R J n).isZero_homology


end RationalGL2
