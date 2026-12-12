module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolDer
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieAlgebra
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianOmegaPullbackAux1
import Mathlib.Tactic.Lemma
import TauCeti.CategoryTheory.Thin
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Global Invariant Derivations from the Lie Algebra

Constructs the `R`-linear map `lieToPolDer R A : lieAlg R A →ₗ[R] PolDer R A.toScheme` from
`v : Lie(A/R)` by:
1. Converting `v` to a sheaf morphism `hodgeDualSheafHom R A v : ω_{A/R} ⟶ 𝒪_{Spec R}`.
2. Pulling back along `π : A ⟶ Spec R` and precomposing with the canonical invariant cotangent
   projection `invCotangentProj R A : Ω¹_{A/R} ⟶ π^* ω_{A/R}` built from `σ = (id, 0)` and
   `cotangentMap R μ`.
3. Passing across `relativeDifferentialsHomEquiv` to `PolDer R A.toScheme`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules MonoidalCategory CartesianMonoidalCategory MonObj

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

open Lib.HilbertModularForms.Geometry.Crystalline

universe u

section DualSheafHom

/-- `R`-linear identification of `moduleSpecΓFunctor.obj (𝟙_ (Spec (.of R)).Modules)` with `R`. -/
def unitSpecΓEquiv (R : Type u) [CommRing R] :
    moduleSpecΓFunctor.obj (𝟙_ (Spec (.of R)).Modules) ≃ₗ[R] R :=
  let e : Γ(Spec (.of R), ⊤) ≃+* R := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  { toFun := fun y ↦ e (y : Γ(Spec (.of R), ⊤))
    invFun := fun r ↦ (e.symm r : moduleSpecΓFunctor.obj (𝟙_ (Spec (.of R)).Modules))
    left_inv := fun y ↦ e.symm_apply_apply _
    right_inv := fun r ↦ e.apply_symm_apply _
    map_add' := fun x y ↦ e.map_add _ _
    map_smul' := fun r y ↦ by
      let N := 𝟙_ (Spec (.of R)).Modules
      let y₀ : Γ(N, ⊤) := y
      have h1 : ((r : CommRingCat.of R) • y : Γ(N, ⊤)) =
          (Scheme.ΓSpecIso (.of R)).inv r • y₀ := by
        erw [Scheme.Modules.smul_Spec_def, Functor.map_apply_eq_self]
      let z : Γ(Spec (.of R), ⊤) := y
      have h2 : ((Scheme.ΓSpecIso (.of R)).inv r : Γ(Spec (.of R), ⊤)) • y₀ =
          ((Scheme.ΓSpecIso (.of R)).inv r * z : Γ(Spec (.of R), ⊤)) := rfl
      change e ((r : CommRingCat.of R) • y : Γ(N, ⊤)) = r * e z
      rw [h1]
      erw [h2]
      rw [map_mul]
      exact congrArg (· * _) ((Scheme.ΓSpecIso (.of R)).inv_hom_id_apply r) }

/-- Internal `moduleSpecΓFunctor` morphism representing `v : lieAlg R A`. -/
def dualSheafLin (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (v : lieAlg R A) :
    moduleSpecΓFunctor.obj (abelianHodgeSheaf R A) ⟶
      moduleSpecΓFunctor.obj (𝟙_ (Spec (.of R)).Modules) :=
  @ModuleCat.ofHom R _ (moduleSpecΓFunctor.obj (abelianHodgeSheaf R A))
    (moduleSpecΓFunctor.obj (𝟙_ (Spec (.of R)).Modules)) _ _ _ _
    ((unitSpecΓEquiv R).symm.toLinearMap ∘ₗ
      v ∘ₗ
      (abelianHodgeModuleSpecΓEquiv R A).symm.toLinearMap)

/-- Converts `v : lieAlg R A` to an `𝒪_{Spec R}`-module morphism `ω_{A/R} ⟶ 𝒪_{Spec R}`. -/
def hodgeDualSheafHom (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (v : lieAlg R A) : abelianHodgeSheaf R A ⟶ 𝟙_ (Spec (.of R)).Modules :=
  let M := abelianHodgeSheaf R A
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  have _ : (A.toScheme.relativeDifferentials R).IsQuasicoherent := inferInstance
  have _ : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback A.zeroSection _
  let ε := (tilde.adjunction (R := .of R)).counit.app M
  have _ : IsIso ε := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  inv ε ≫ ((tilde.adjunction (R := .of R)).homEquiv _ _).symm (dualSheafLin R A v)

lemma hodgeDualSheafHom_map_specΓ (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (v : lieAlg R A) :
    moduleSpecΓFunctor.map (hodgeDualSheafHom R A v) = dualSheafLin R A v := by
  let M := abelianHodgeSheaf R A
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  have _ : (A.toScheme.relativeDifferentials R).IsQuasicoherent := inferInstance
  have _ : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback A.zeroSection _
  let ε := (tilde.adjunction (R := .of R)).counit.app M
  have _ : IsIso ε := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  let g := ((tilde.adjunction (R := .of R)).homEquiv _ _).symm (dualSheafLin R A v)
  have h1 : (tilde.adjunction (R := .of R)).homEquiv _ _ (ε ≫ inv ε ≫ g) =
      (tilde.adjunction (R := .of R)).homEquiv _ _ g := by
    rw [IsIso.hom_inv_id_assoc]
  have h2 : (tilde.adjunction (R := .of R)).homEquiv _ _ (ε ≫ inv ε ≫ g) =
      moduleSpecΓFunctor.map (inv ε ≫ g) := by
    rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
      (tilde.adjunction (R := .of R)).right_triangle_components M, Category.id_comp]
  change moduleSpecΓFunctor.map (inv ε ≫ g) = _
  rw [← h2, h1, Equiv.apply_symm_apply]

@[simp]
lemma hodgeDualSheafHom_app_top (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (v : lieAlg R A) (x : abelianHodgeOmega R A) :
    (Scheme.ΓSpecIso (.of R)).hom ((hodgeDualSheafHom R A v).app ⊤ x) = v x := by
  let y : moduleSpecΓFunctor.obj (abelianHodgeSheaf R A) := abelianHodgeModuleSpecΓEquiv R A x
  have happ : ((hodgeDualSheafHom R A v).app ⊤ x : Γ(Spec (.of R), ⊤)) =
      (moduleSpecΓFunctor.map (hodgeDualSheafHom R A v) y : Γ(Spec (.of R), ⊤)) := rfl
  rw [happ, hodgeDualSheafHom_map_specΓ]
  exact (Scheme.ΓSpecIso (.of R)).inv_hom_id_apply (v x)

lemma hodgeDualSheafHom_add (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (v w : lieAlg R A) :
    hodgeDualSheafHom R A (v + w) = hodgeDualSheafHom R A v + hodgeDualSheafHom R A w := by
  let M := abelianHodgeSheaf R A
  let N := 𝟙_ (Spec (.of R)).Modules
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  have _ : (A.toScheme.relativeDifferentials R).IsQuasicoherent := inferInstance
  have _ : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback A.zeroSection _
  apply (Scheme.Modules.moduleSpecΓFunctor_map_bijective M N).1
  apply ModuleCat.hom_ext
  ext x
  have hmap (f g : M ⟶ N) :
      moduleSpecΓFunctor.map (f + g) x =
        moduleSpecΓFunctor.map f x + moduleSpecΓFunctor.map g x := by
    change (f + g).app ⊤ x = f.app ⊤ x + g.app ⊤ x
    rfl
  rw [hmap, hodgeDualSheafHom_map_specΓ, hodgeDualSheafHom_map_specΓ, hodgeDualSheafHom_map_specΓ]
  simp [dualSheafLin]

lemma hodgeDualSheafHom_smul (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (r : R) (v : lieAlg R A) :
    hodgeDualSheafHom R A (r • v) =
      hodgeDualSheafHom R A v ≫
        globalSectionsSmul (𝟙_ (Spec (.of R)).Modules)
          (baseRingToGlobalSections R (Spec (.of R)) r) := by
  let M := abelianHodgeSheaf R A
  let N := 𝟙_ (Spec (.of R)).Modules
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  have _ : (A.toScheme.relativeDifferentials R).IsQuasicoherent := inferInstance
  have _ : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback A.zeroSection _
  apply (Scheme.Modules.moduleSpecΓFunctor_map_bijective M N).1
  rw [Functor.map_comp, hodgeDualSheafHom_map_specΓ, hodgeDualSheafHom_map_specΓ]
  apply ModuleCat.hom_ext
  ext x
  let y : abelianHodgeOmega R A := (abelianHodgeModuleSpecΓEquiv R A).symm x
  have hL : (moduleSpecΓFunctor.map (hodgeDualSheafHom R A (r • v))) x = _ := rfl
  change (unitSpecΓEquiv R).symm (r * v y) =
    moduleSpecΓFunctor.map
      (globalSectionsSmul N (baseRingToGlobalSections R (Spec (.of R)) r))
      ((unitSpecΓEquiv R).symm (v y))
  apply (unitSpecΓEquiv R).injective
  rw [LinearEquiv.apply_symm_apply]
  have hsmul : moduleSpecΓFunctor.map
      (globalSectionsSmul N (baseRingToGlobalSections R (Spec (.of R)) r))
      ((unitSpecΓEquiv R).symm (v y)) = r • ((unitSpecΓEquiv R).symm (v y)) := by
    have hid_le : (⊤ : (Spec (.of R)).Opens).leTop.op = 𝟙 _ := rfl
    have hact : (globalSectionsSmul N (baseRingToGlobalSections R (Spec (.of R)) r)).app ⊤
        ((unitSpecΓEquiv R).symm (v y)) = r • ((unitSpecΓEquiv R).symm (v y)) := by
      have hid : ((Spec (.of R)) ↘ Spec (.of R)) = 𝟙 _ := by
        change Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 _; simp
      have hbase : baseRingToGlobalSections R (Spec (.of R)) r = (Scheme.ΓSpecIso (.of R)).inv r := by
        rw [baseRingToGlobalSections_apply, hid, Scheme.Hom.id_appTop, CommRingCat.id_apply]
      let y₀ : Γ(N, ⊤) := (unitSpecΓEquiv R).symm (v y)
      have h1 : (((r : CommRingCat.of R) • ((unitSpecΓEquiv R).symm (v y)) :
          moduleSpecΓFunctor.obj N) : Γ(N, ⊤)) =
          (Scheme.ΓSpecIso (.of R)).inv r • y₀ := by
        erw [Scheme.Modules.smul_Spec_def, Functor.map_apply_eq_self]
      rw [globalSectionsSmul_app]
      change ((N.smul ((Spec (.of R)).presheaf.map (⊤ : (Spec (.of R)).Opens).leTop.op
          (baseRingToGlobalSections R (Spec (.of R)) r))).asHom _) = _
      rw [hid_le, (Spec (.of R)).presheaf.map_id, ConcreteCategory.id_apply, hbase]
      exact h1.symm
    exact hact
  rw [hsmul, LinearEquiv.map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul]

end DualSheafHom

section InvCotangentProj

/-- The section `(id, 0) : A ⟶ A ×_R A` as a scheme morphism. -/
def prodZeroSectionLeft (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R))) :
    A.toScheme ⟶ (A.prod A).toScheme :=
  (lift (𝟙 A.toOver) (toUnit A.toOver ≫ η[A.toOver])).left

lemma prodZeroSectionLeft_isOver (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R))) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    letI : (A.prod A).toScheme.Over (Spec (.of R)) := ⟨(A.prod A).toOver.hom⟩
    (prodZeroSectionLeft R A).IsOver (Spec (.of R)) :=
  ⟨Over.w (lift (𝟙 A.toOver) (toUnit A.toOver ≫ η[A.toOver]))⟩

lemma prodZeroSectionLeft_comp_snd (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R))) :
    prodZeroSectionLeft R A ≫ pullback.snd A.toOver.hom A.toOver.hom =
      A.toOver.hom ≫ A.zeroSection := by
  change (lift (𝟙 A.toOver) (toUnit A.toOver ≫ η[A.toOver]) ≫ snd A.toOver A.toOver).left =
    (toUnit A.toOver ≫ η[A.toOver]).left
  simp

lemma prodZeroSectionLeft_comp_mul (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R))) :
    prodZeroSectionLeft R A ≫ μ[A.toOver].left = 𝟙 A.toScheme := by
  change (lift (𝟙 A.toOver) (toUnit A.toOver ≫ η[A.toOver]) ≫ μ[A.toOver]).left = _
  simp

/-- The middle projection `μ^* Ω¹_{A/R} ⟶ p₂^* Ω¹_{A/R}` on `A ×_R A`. -/
def prodCotangentMulProj (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R))) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    let P := (A.prod A).toScheme
    letI : P.Over (Spec (.of R)) := ⟨(A.prod A).toOver.hom⟩
    let p₂ : P ⟶ A.toScheme := pullback.snd A.toOver.hom A.toOver.hom
    let m : P ⟶ A.toScheme := μ[A.toOver].left
    (Scheme.Modules.pullback m).obj (A.toScheme.relativeDifferentials R) ⟶
      (Scheme.Modules.pullback p₂).obj (A.toScheme.relativeDifferentials R) := by
  let : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let P := (A.prod A).toScheme
  let : P.Over (Spec (.of R)) := ⟨(A.prod A).toOver.hom⟩
  let p₁ : P ⟶ A.toScheme := pullback.fst A.toOver.hom A.toOver.hom
  let p₂ : P ⟶ A.toScheme := pullback.snd A.toOver.hom A.toOver.hom
  have : p₁.IsOver (Spec (.of R)) := ⟨rfl⟩
  have : p₂.IsOver (Spec (.of R)) := ⟨pullback.condition.symm⟩
  let m : P ⟶ A.toScheme := μ[A.toOver].left
  have : m.IsOver (Spec (.of R)) := ⟨Over.w μ[A.toOver]⟩
  have := isIso_biprodDesc_cotangentMap_prod R A
  let b := asIso (biprod.desc (cotangentMap R p₁) (cotangentMap R p₂))
  exact cotangentMap R m ≫ b.inv ≫ biprod.snd

/-- Canonical invariant cotangent projection `Ω¹_{A/R} ⟶ π^* ω_{A/R}` induced by pulling back
`cotangentMap R μ` along `(id, 0) : A ⟶ A ×_R A`. -/
def invCotangentProj (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R))) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    A.toScheme.relativeDifferentials R ⟶
      (Scheme.Modules.pullback A.toOver.hom).obj (abelianHodgeSheaf R A) :=
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let Ω := A.toScheme.relativeDifferentials R
  (Scheme.Modules.pullbackCompIsoId (prodZeroSectionLeft_comp_mul R A)).inv.app Ω ≫
    (Scheme.Modules.pullback (prodZeroSectionLeft R A)).map (prodCotangentMulProj R A) ≫
    (Scheme.Modules.pullbackCompIsoOfCommSq
      (⟨prodZeroSectionLeft_comp_snd R A⟩ :
        CommSq (prodZeroSectionLeft R A) A.toOver.hom
          (pullback.snd A.toOver.hom A.toOver.hom) A.zeroSection)).hom.app Ω

end InvCotangentProj

section LieToPolDer

/-- Converts an `R`-derivation of `𝒪_X` with values in `𝟙_ X.Modules` to `PolDer R X`. -/
def polDerOfDerivation {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    (D : (𝟙_ X.Modules).Derivation R) : PolDer R X where
  d W := D.d (X := op W)
  d_mul W a b := D.d_mul (X := op W) a b
  d_map {W V} i a := D.d_map (X := op W) (Y := op V) i.op a
  d_base W r := D.d_app (X := op W) r

@[simp]
lemma polDerOfDerivation_d {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    (D : (𝟙_ X.Modules).Derivation R) (W : X.Opens) (a : Γ(X, W)) :
    (polDerOfDerivation D).d W a = D.d (X := op W) a :=
  rfl

/-- The sheaf morphism `Ω¹_{A/R} ⟶ 𝒪_A` associated to `v : Lie(A/R)`. -/
def lieToCotangentHom (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (v : lieAlg R A) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    A.toScheme.relativeDifferentials R ⟶ 𝟙_ A.toScheme.Modules :=
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  invCotangentProj R A ≫
    (Scheme.Modules.pullback A.toOver.hom).map (hodgeDualSheafHom R A v) ≫
    (Scheme.Modules.pullbackObjUnitIso A.toOver.hom).hom

/-- The `R`-linear map sending a tangent vector `v ∈ Lie(A/R)` to the corresponding global
invariant derivation `lieToPolDer R A v : PolDer R A.toScheme`. -/
def lieToPolDer (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R))) :
    lieAlg R A →ₗ[R] PolDer R A.toScheme := by
  let : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  refine
    { toFun := fun v ↦
        polDerOfDerivation (A.toScheme.relativeDifferentialsHomEquiv R _ (lieToCotangentHom R A v))
      map_add' := fun v w ↦ PolDer.ext' fun W a ↦ ?_
      map_smul' := fun r v ↦ PolDer.ext' fun W a ↦ ?_ }
  · have hadd : lieToCotangentHom R A (v + w) =
        lieToCotangentHom R A v + lieToCotangentHom R A w := by
      dsimp [lieToCotangentHom]
      simp only [hodgeDualSheafHom_add, Functor.map_add,
        Preadditive.comp_add, Preadditive.add_comp]
    simp only [polDerOfDerivation_d, Scheme.relativeDifferentialsHomEquiv_apply, hadd,
      PolDer.add_d]
    rfl
  · let φu : (Scheme.Modules.pullback A.toOver.hom).obj (𝟙_ (Spec (.of R)).Modules) ⟶
        𝟙_ A.toScheme.Modules := (Scheme.Modules.pullbackObjUnitIso A.toOver.hom).hom
    have hpb : (Scheme.Modules.pullback A.toOver.hom).map
          (globalSectionsSmul (𝟙_ (Spec (.of R)).Modules)
            (baseRingToGlobalSections R (Spec (.of R)) r)) ≫ φu =
        φu ≫ globalSectionsSmul (𝟙_ A.toScheme.Modules)
          (A.toOver.hom.appTop (baseRingToGlobalSections R (Spec (.of R)) r)) := by
      rw [Scheme.Modules.pullback_map_globalSectionsSmul]
      exact Scheme.Modules.globalSectionsSmul_naturality φu _
    have hsmul : lieToCotangentHom R A (r • v) =
        lieToCotangentHom R A v ≫ globalSectionsSmul (𝟙_ A.toScheme.Modules)
          (A.toOver.hom.appTop (baseRingToGlobalSections R (Spec (.of R)) r)) := by
      dsimp [lieToCotangentHom]
      simp only [hodgeDualSheafHom_smul, Functor.map_comp, Category.assoc]
      rw [hpb]
    simp only [polDerOfDerivation_d, hsmul, Scheme.relativeDifferentialsHomEquiv_comp,
      RingHom.id_apply, PolDer.smul_d]
    change (globalSectionsSmul (𝟙_ A.toScheme.Modules)
        (A.toOver.hom.appTop (baseRingToGlobalSections R (Spec (.of R)) r))).app W _ =
      baseSec R A.toScheme W r * _
    rw [globalSectionsSmul_app]
    change A.toScheme.presheaf.map W.leTop.op
        (A.toOver.hom.appTop (baseRingToGlobalSections R (Spec (.of R)) r)) * _ =
      baseSec R A.toScheme W r * _
    congr 1
    have hid : ((Spec (.of R)) ↘ Spec (.of R)) = 𝟙 _ := by
      change Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 _; simp
    have h1 : baseRingToGlobalSections R (Spec (.of R)) r = (Scheme.ΓSpecIso (.of R)).inv r := by
      rw [baseRingToGlobalSections_apply, hid, Scheme.Hom.id_appTop, CommRingCat.id_apply]
    rw [h1]
    change A.toScheme.presheaf.map W.leTop.op
        ((A.toScheme ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv r)) =
      baseSec R A.toScheme W r
    rw [← baseRingToGlobalSections_apply (X := A.toScheme) R]
    exact (congrArg (fun φ ↦ φ r)
      (Scheme.baseRingToStructurePresheaf_app R A.toScheme (op W))).symm

end LieToPolDer

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
