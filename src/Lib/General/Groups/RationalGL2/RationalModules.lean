module

public import Lib.General.Groups.RationalGL2.BorelSchemeBridge
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Averaging

/-!
# Rational `GL₂`- and `B`-modules: weight spaces, cohomology, and base-change definitions

This module builds the core weight-space, rational-cohomology, and coefficient base-change
definitions on top of `BorelSchemeBridge`, `TauCeti.Comodule.Cohomology`, and
`TauCeti.Comodule.Weight`:

* Torus weight spaces `borelWeightSpace R M a b`, internal weight decomposition
  (`isInternal_borelWeightSpace`), and finiteness of nonzero weights on finite modules
  (`finite_nonzero_borelWeightSpaces`).
* `GL₂`, `B`, and `T` rational cohomology (`gl2Cohomology`, `borelCohomology`, `torusCohomology`),
  restriction `resBCohomology : H^i(GL₂, V) ⟶ H^i(B, V|_B)`, and torus higher-cohomology vanishing
  (`torusCohomology_isZero_of_pos`).
* Coefficient base change `gl2BaseChange S V`, `borelBaseChange S M`, and functoriality maps
  along any commutative ring homomorphism `R → S`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

section WeightSpaces

variable (R : Type u) [CommRing R]

/-- Category of rational `T`-modules (right `O(T)`-comodules) over `R`. -/
abbrev TMod : Type (u + 1) :=
  TauCeti.ComoduleCat.{u, u, u} R (OT R)

/-- Category of rational `U`-modules (right `O(U)`-comodules) over `R`. -/
abbrev UMod : Type (u + 1) :=
  TauCeti.ComoduleCat.{u, u, u} R (OU R)

/-- Restriction from `B`-modules to the diagonal torus `T`. -/
noncomputable abbrev resT : BMod R ⥤ TMod R :=
  TauCeti.ComoduleCat.corestrict (bToT R).hom.toCoalgHom

/-- Restriction from `B`-modules to the unipotent radical `U`. -/
noncomputable abbrev resU : BMod R ⥤ UMod R :=
  TauCeti.ComoduleCat.corestrict (bToU R).hom.toCoalgHom

/-- The weight `(a, b) ∈ ℤ²` in the character group of `T = 𝔾_m²`. -/
noncomputable def torusWeight (a b : ℤ) : Multiplicative (ULift.{u} (Fin 2) →₀ ℤ) :=
  Multiplicative.ofAdd
    (Finsupp.single (ULift.up (0 : Fin 2)) a + Finsupp.single (ULift.up (1 : Fin 2)) b)

/-- The `(a, b)`-weight space `M_{(a, b)}` of a rational `B`-module `M`, obtained by restricting
to the diagonal torus `T`. -/
noncomputable def borelWeightSpace (M : BMod R) (a b : ℤ) : Submodule R M :=
  letI : TauCeti.Comodule R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ))) M :=
    ((resT R).obj M).instComodule
  TauCeti.Comodule.weightSpace R (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)) M (torusWeight a b)

private noncomputable def torusWeightEquiv :
    ℤ × ℤ ≃ Multiplicative (ULift.{u} (Fin 2) →₀ ℤ) where
  toFun p := torusWeight p.1 p.2
  invFun g := (Multiplicative.toAdd g (ULift.up 0), Multiplicative.toAdd g (ULift.up 1))
  left_inv p := by simp [torusWeight]
  right_inv g := by
    apply Multiplicative.toAdd.injective
    ext ⟨i⟩
    fin_cases i <;> simp [torusWeight]

/-- Every rational `B`-module over `R` decomposes as the internal direct sum of its `T`-weight
spaces. -/
theorem isInternal_borelWeightSpace (M : BMod R) :
    DirectSum.IsInternal (fun p : ℤ × ℤ ↦ borelWeightSpace R M p.1 p.2) := by
  let _ : TauCeti.Comodule R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ))) M :=
    ((resT R).obj M).instComodule
  exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨(TauCeti.Comodule.iSupIndep_weightSpace R _ M).comp (torusWeightEquiv.{u}).injective,
      (torusWeightEquiv.{u}).iSup_comp.trans (TauCeti.Comodule.iSup_weightSpace_eq_top R _ M)⟩

/-- A finitely generated `B`-module over `R` has only finitely many nonzero `T`-weight spaces. -/
theorem finite_nonzero_borelWeightSpaces (M : BMod R) [Module.Finite R M] :
    {p : ℤ × ℤ | borelWeightSpace R M p.1 p.2 ≠ ⊥}.Finite := by
  let _ : TauCeti.Comodule R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ))) M :=
    ((resT R).obj M).instComodule
  exact (TauCeti.Comodule.finite_setOf_weightSpace_ne_bot R
    (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)) M).preimage
    (torusWeightEquiv.{u}).injective.injOn

end WeightSpaces

section Cohomology

variable (R : Type u) [CommRing R]

/-- Rational cohomology `Hⁿ(GL₂, V)` via TauCeti's Hochschild complex. -/
noncomputable abbrev gl2Cohomology (V : GL2Mod R) (n : ℕ) : ModuleCat.{u} R :=
  TauCeti.Comodule.Cohomology.cohomology R (OGL2 R) V n

/-- Rational cohomology `Hⁿ(B, M)` via TauCeti's Hochschild complex. -/
noncomputable abbrev borelCohomology (M : BMod R) (n : ℕ) : ModuleCat.{u} R :=
  TauCeti.Comodule.Cohomology.cohomology R (OB R) M n

/-- Rational cohomology `Hⁿ(T, M)` of the diagonal torus. -/
noncomputable abbrev torusCohomology (M : TMod R) (n : ℕ) : ModuleCat.{u} R :=
  TauCeti.Comodule.Cohomology.cohomology R (OT R) M n

/-- The `GL₂`-cohomology functor `V ↦ Hⁿ(GL₂, V)`. -/
noncomputable abbrev gl2CohomologyFunctor (n : ℕ) : GL2Mod R ⥤ ModuleCat.{u} R :=
  TauCeti.Comodule.Cohomology.cohomologyFunctor R (OGL2 R) n

/-- The `B`-cohomology functor `M ↦ Hⁿ(B, M)`. -/
noncomputable abbrev borelCohomologyFunctor (n : ℕ) : BMod R ⥤ ModuleCat.{u} R :=
  TauCeti.Comodule.Cohomology.cohomologyFunctor R (OB R) n

/-- The map on Hochschild cochains `V ⊗ O(GL₂)^⊗n → V ⊗ O(B)^⊗n` induced by `O(GL₂) → O(B)`. -/
noncomputable def resBCochains (V : GL2Mod R) :
    (n : ℕ) →
      TauCeti.Comodule.Cohomology.cochains R (OGL2 R) V n →ₗ[R]
        TauCeti.Comodule.Cohomology.cochains R (OB R) ((resB R).obj V) n
  | 0 => LinearMap.id
  | n + 1 => TensorProduct.map (resBCochains V n) (gl2ToB R).hom.toLinearMap

/-- `resBCochains` commutes with the Hochschild differential. -/
theorem d_comp_resBCochains (V : GL2Mod R) (n : ℕ) :
    TauCeti.Comodule.Cohomology.d R (OB R) ((resB R).obj V) n ∘ₗ resBCochains R V n =
      resBCochains R V (n + 1) ∘ₗ TauCeti.Comodule.Cohomology.d R (OGL2 R) V n := by
  induction n with
  | zero =>
    refine LinearMap.ext fun (v : V) ↦ ?_
    have h1 := TauCeti.Comodule.Cohomology.d_zero_apply (R := R) (H := OB R) (M := (resB R).obj V) v
    have h2 := TauCeti.Comodule.Cohomology.d_zero_apply (R := R) (H := OGL2 R) (M := V) v
    change TauCeti.Comodule.Cohomology.d R (OB R) ((resB R).obj V) 0 v =
      TensorProduct.map LinearMap.id (gl2ToB R).hom.toLinearMap
        (TauCeti.Comodule.Cohomology.d R (OGL2 R) V 0 v)
    rw [h1, h2, map_sub, TensorProduct.map_tmul, LinearMap.id_apply]
    have h1' : (gl2ToB R).hom.toLinearMap (1 : OGL2 R) = (1 : OB R) := map_one (gl2ToB R).hom
    rw [h1']
    rfl
  | succ n ih =>
    refine TensorProduct.ext' fun x h ↦ ?_
    change TauCeti.Comodule.Cohomology.d R (OB R) ((resB R).obj V) (n + 1)
        (resBCochains R V n x ⊗ₜ[R] (gl2ToB R).hom h) =
      TensorProduct.map (resBCochains R V (n + 1)) (gl2ToB R).hom.toLinearMap
        (TauCeti.Comodule.Cohomology.d R (OGL2 R) V (n + 1) (x ⊗ₜ[R] h))
    rw [TauCeti.Comodule.Cohomology.d_succ_tmul, TauCeti.Comodule.Cohomology.d_succ_tmul,
      map_add, map_smul, map_sub, map_sub]
    have hih : TauCeti.Comodule.Cohomology.d R (OB R) ((resB R).obj V) n (resBCochains R V n x) =
        resBCochains R V (n + 1) (TauCeti.Comodule.Cohomology.d R (OGL2 R) V n x) :=
      LinearMap.congr_fun ih x
    rw [hih, TensorProduct.map_tmul]
    simp only [resBCochains, TensorProduct.map_tmul]
    have h1 : (gl2ToB R).hom.toLinearMap (1 : OGL2 R) = (1 : OB R) := map_one (gl2ToB R).hom
    have hh : (gl2ToB R).hom.toLinearMap h = (gl2ToB R).hom h := rfl
    rw [h1, hh]
    congr 2
    congr 2
    have hcomul : Coalgebra.comul (R := R) ((gl2ToB R).hom h) =
        TensorProduct.map (gl2ToB R).hom.toLinearMap (gl2ToB R).hom.toLinearMap
          (Coalgebra.comul (R := R) h) :=
      (LinearMap.congr_fun (gl2ToB R).hom.toCoalgHom.map_comp_comul h).symm
    rw [hcomul]
    generalize Coalgebra.comul (R := R) h = z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul]
    | add s t hs ht =>
      rw [map_add, TensorProduct.tmul_add, map_add, TensorProduct.tmul_add, map_add, map_add,
        hs, ht]

/-- The cochain map `C•(GL₂, V) ⟶ C•(B, V|_B)` induced by restriction `B ↪ GL₂`. -/
noncomputable def resBCochainComplexMap (V : GL2Mod R) :
    TauCeti.Comodule.Cohomology.cochainComplex R (OGL2 R) V ⟶
      TauCeti.Comodule.Cohomology.cochainComplex R (OB R) ((resB R).obj V) :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom (resBCochains R V n)) fun n ↦ by
    rw [TauCeti.Comodule.Cohomology.cochainComplex_d_succ,
      TauCeti.Comodule.Cohomology.cochainComplex_d_succ]
    exact ModuleCat.hom_ext (d_comp_resBCochains R V n)

/-- The restriction homomorphism `Hⁿ(GL₂, V) ⟶ Hⁿ(B, V|_B)`. -/
noncomputable def resBCohomology (V : GL2Mod R) (n : ℕ) :
    gl2Cohomology R V n ⟶ borelCohomology R ((resB R).obj V) n :=
  HomologicalComplex.homologyMap (resBCochainComplexMap R V) n

/-- Higher cohomology of the diagonal torus vanishes: `Hⁿ(T, M) = 0` for `n > 0`. -/
theorem torusCohomology_isZero_of_pos (M : TMod R) {n : ℕ} (hn : 0 < n) :
    Limits.IsZero (torusCohomology R M n) := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ k =>
    let G := Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)
    let I : OT R →ₗ[R] R := TauCeti.Comodule.monoidCoeff R G 1
    have hI : I.IsLeftInvariantIntegral := LinearMap.isLeftInvariantIntegral_iff.mpr fun a ↦ by
      rw [← Algebra.algebraMap_eq_smul_one]
      change ((TensorProduct.rid R (OT R)).toLinearMap ∘ₗ I.lTensor (OT R) ∘ₗ
        Coalgebra.comul) a = (Algebra.linearMap R (OT R) ∘ₗ I) a
      refine LinearMap.congr_fun (MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring ?_) a
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, MonoidAlgebra.lsingle_apply,
        MonoidAlgebra.comul_single, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, I,
        TauCeti.Comodule.monoidCoeff_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with hg <;> simp [hg, MonoidAlgebra.one_def]
    have h1 : IsUnit (I 1) := by simp [I]
    exact (TauCeti.Comodule.Cohomology.exactAt_succ_of_isLeftInvariantIntegral_of_isUnit
      (M := M) hI h1 k).isZero_homology

end Cohomology

section BaseChange

variable {R : Type u} (S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- Base-change isomorphism `S ⊗[R] O(GL₂, R) ≅ O(GL₂, S)`. -/
noncomputable abbrev ogl2BaseChangeIso :
    TauCeti.CommHopfAlgCat.baseChange (K := S) (OGL2 R) ≅ OGL2 S :=
  TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso R S 2

/-- Base-change isomorphism `S ⊗[R] O(B, R) ≅ O(B, S)`. -/
noncomputable def obBaseChangeIso :
    TauCeti.CommHopfAlgCat.baseChange (K := S) (OB R) ≅ OB S :=
  TauCeti.CommHopfAlgCat.baseChangeIsoOfEqQuotient
    (TauCeti.GeneralLinear.Borel.definingHopfIdeal R)
    (TauCeti.GeneralLinear.Borel.definingHopfIdeal S)
    rfl rfl (ogl2BaseChangeIso S)
    (TauCeti.GeneralLinear.UpperTriangular.map_baseChangeHopfIdeal_definingHopfIdeal R S)

/-- Base change `V ↦ S ⊗[R] V` of a rational `GL₂`-module from `R` to `S`. -/
noncomputable def gl2BaseChange (V : GL2Mod R) : GL2Mod S :=
  letI : TauCeti.Comodule S (S ⊗[R] OGL2 R) (S ⊗[R] V) :=
    TauCeti.Comodule.baseChange (R := R) (H := OGL2 R) (M := V) S
  letI : TauCeti.Comodule S (OGL2 S) (S ⊗[R] V) :=
    TauCeti.Comodule.Corestrict (ogl2BaseChangeIso (R := R) S).hom.hom.toCoalgHom
  TauCeti.ComoduleCat.of S (OGL2 S) (S ⊗[R] V)

/-- Base change `M ↦ S ⊗[R] M` of a rational `B`-module from `R` to `S`. -/
noncomputable def borelBaseChange (M : BMod R) : BMod S :=
  letI : TauCeti.Comodule S (S ⊗[R] OB R) (S ⊗[R] M) :=
    TauCeti.Comodule.baseChange (R := R) (H := OB R) (M := M) S
  letI : TauCeti.Comodule S (OB S) (S ⊗[R] M) :=
    TauCeti.Comodule.Corestrict (obBaseChangeIso (R := R) S).hom.hom.toCoalgHom
  TauCeti.ComoduleCat.of S (OB S) (S ⊗[R] M)

/-- Functoriality of `gl2BaseChange` on morphisms. -/
noncomputable def gl2BaseChangeMap {V W : GL2Mod R} (f : V ⟶ W) :
    gl2BaseChange S V ⟶ gl2BaseChange S W :=
  letI : TauCeti.Comodule S (S ⊗[R] OGL2 R) (S ⊗[R] V) :=
    TauCeti.Comodule.baseChange (R := R) (H := OGL2 R) (M := V) S
  letI : TauCeti.Comodule S (S ⊗[R] OGL2 R) (S ⊗[R] W) :=
    TauCeti.Comodule.baseChange (R := R) (H := OGL2 R) (M := W) S
  letI : TauCeti.Comodule S (OGL2 S) (S ⊗[R] V) :=
    TauCeti.Comodule.Corestrict (ogl2BaseChangeIso (R := R) S).hom.hom.toCoalgHom
  letI : TauCeti.Comodule S (OGL2 S) (S ⊗[R] W) :=
    TauCeti.Comodule.Corestrict (ogl2BaseChangeIso (R := R) S).hom.hom.toCoalgHom
  TauCeti.ComoduleCat.ofHom S (OGL2 S) (TauCeti.Comodule.corestrictHom
    (ogl2BaseChangeIso (R := R) S).hom.hom.toCoalgHom
    (TauCeti.Comodule.Hom.baseChange S f))

/-- Functoriality of `borelBaseChange` on morphisms. -/
noncomputable def borelBaseChangeMap {M N : BMod R} (f : M ⟶ N) :
    borelBaseChange S M ⟶ borelBaseChange S N :=
  letI : TauCeti.Comodule S (S ⊗[R] OB R) (S ⊗[R] M) :=
    TauCeti.Comodule.baseChange (R := R) (H := OB R) (M := M) S
  letI : TauCeti.Comodule S (S ⊗[R] OB R) (S ⊗[R] N) :=
    TauCeti.Comodule.baseChange (R := R) (H := OB R) (M := N) S
  letI : TauCeti.Comodule S (OB S) (S ⊗[R] M) :=
    TauCeti.Comodule.Corestrict (obBaseChangeIso (R := R) S).hom.hom.toCoalgHom
  letI : TauCeti.Comodule S (OB S) (S ⊗[R] N) :=
    TauCeti.Comodule.Corestrict (obBaseChangeIso (R := R) S).hom.hom.toCoalgHom
  TauCeti.ComoduleCat.ofHom S (OB S) (TauCeti.Comodule.corestrictHom
    (obBaseChangeIso (R := R) S).hom.hom.toCoalgHom
    (TauCeti.Comodule.Hom.baseChange S f))

end BaseChange

end RationalGL2
