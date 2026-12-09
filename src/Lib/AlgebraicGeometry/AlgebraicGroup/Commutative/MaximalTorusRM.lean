module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.MaximalTorus
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import Lib.HilbertModularForms.Geometry.Engine.RMToricDichotomyAlg
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Regularity
import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.CategoryTheory.Comma.Over

/-!
# Real-Multiplication Dichotomy and Splitting for the Chevalley Torus

Establishes the real-multiplication character-lattice dichotomy, dimension comparison, finite
separable splitting, and equal-dimension isomorphism for the Chevalley torus:
1. `rm_torus_characterLattice_rank_dvd` / `rm_torus_characterLattice_rank_dichotomy`: an `𝓞_F`-action
   on a torus `T` induces an `𝓞_F`-module structure on its geometric character lattice `X*(T)`,
   forcing `[F : ℚ] ∣ rank X*(T)`.
2. `torusDim_eq_topologicalKrullDim` and `rm_chevalley_torus_rank_dichotomy`: `torusDim k T` agrees
   with the Krull dimension of `T`, and for the Chevalley torus of an RM group `G`, `[F : ℚ] ∣ dim T`.
3. `exists_splitTorus_iso_of_torusDim_eq` and `isIso_chevalleyTorusInclusion_of_krullDim_le`: every
   torus splits over a finite Galois (hence separable) extension, and if `dim G ≤ dim T` then the
   Chevalley torus inclusion `T ↪ G` is an isomorphism.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj NumberField TauCeti TauCeti.AlgebraicGeometry Opposite WithConv
open scoped CategoryTheory.MonObj NumberField TensorProduct

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative
open Lib.HilbertModularForms.Geometry.Engine

/-- The coordinate finite-type commutative Hopf algebra of a finite-type affine group scheme. -/
abbrev torusCoordinateHopfAlg (k : Type) [Field k]
    (T : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)) :
    FiniteTypeCommHopfAlgCat.{0, 0} k :=
  ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k).inverse.obj T).unop

/-- The character-lattice rank `dim X*(T)` of a finite-type affine group scheme over `k`. -/
def torusDim (k : Type) [Field k]
    (T : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)) : ℕ :=
  Module.finrank ℤ (CommHopfAlgCat.additiveCharacterGroup (torusCoordinateHopfAlg k T).obj)

def hopfSpecCoordinateIso' {k : Type} [Field k]
    (S : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)) :
    (hopfSpec (CommRingCat.of k)).obj (.op (torusCoordinateHopfAlg k S).obj) ≅ S.obj.obj :=
  ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat.functorCompιIso k).app _).symm ≪≫
    ((finiteTypeAffineGroupSchemeProperty (CommRingCat.of k)).ι ⋙
      (affineGroupSchemeProperty (CommRingCat.of k)).ι).mapIso
        ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k).counitIso.app S)

/-! ### 1. Character-lattice `𝓞_F`-module structure and RM rank divisibility -/

def torusEndToHopfHom {k : Type} [Field k]
    (T : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hT : torusAffineGroupSchemeProperty k T)
    (φ : letI := isCommMonObj_of_torus T hT; End (CommGrp.mk T.obj.obj.X)) :
    (torusCoordinateHopfAlg k T).obj ⟶ (torusCoordinateHopfAlg k T).obj :=
  letI := isCommMonObj_of_torus T hT
  let eT := hopfSpecCoordinateIso' T
  let φGrp : T.obj.obj ⟶ T.obj.obj := ⟨⟨φ.asHom.hom.hom.hom⟩⟩
  ((hopfSpec.fullyFaithful (R := CommRingCat.of k)).preimage (eT.hom ≫ φGrp ≫ eT.inv)).unop

private lemma torusEndToHopfHom_one {k : Type} [Field k]
    (T : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)) (hT : torusAffineGroupSchemeProperty k T) :
    letI := isCommMonObj_of_torus T hT; torusEndToHopfHom T hT 1 = 𝟙 _ := by
  let := isCommMonObj_of_torus T hT; dsimp only [torusEndToHopfHom]
  have h1 : (hopfSpecCoordinateIso' T).hom ≫
      (⟨⟨(1 : End (CommGrp.mk T.obj.obj.X)).asHom.hom.hom.hom⟩⟩ : T.obj.obj ⟶ T.obj.obj) ≫
      (hopfSpecCoordinateIso' T).inv = 𝟙 _ := by
    apply Grp.hom_ext
    change (hopfSpecCoordinateIso' T).hom.hom.hom ≫ 𝟙 _ ≫ (hopfSpecCoordinateIso' T).inv.hom.hom = _
    rw [Category.id_comp]
    exact congrArg (fun u : (hopfSpec (CommRingCat.of k)).obj (.op (torusCoordinateHopfAlg k T).obj) ⟶ _ ↦
      u.hom.hom) (hopfSpecCoordinateIso' T).hom_inv_id
  rw [h1, (hopfSpec.fullyFaithful (R := CommRingCat.of k)).preimage_id]; rfl

private lemma torusEndToHopfHom_mul {k : Type} [Field k]
    (T : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)) (hT : torusAffineGroupSchemeProperty k T)
    (φ ψ : letI := isCommMonObj_of_torus T hT; End (CommGrp.mk T.obj.obj.X)) :
    letI := isCommMonObj_of_torus T hT
    torusEndToHopfHom T hT (φ * ψ) = torusEndToHopfHom T hT φ ≫ torusEndToHopfHom T hT ψ := by
  let := isCommMonObj_of_torus T hT; let eT := hopfSpecCoordinateIso' T
  let F := hopfSpec.fullyFaithful (R := CommRingCat.of k)
  let toGrp (u : End (CommGrp.mk T.obj.obj.X)) : T.obj.obj ⟶ T.obj.obj := ⟨⟨u.asHom.hom.hom.hom⟩⟩
  have hmk : toGrp (φ * ψ) = toGrp ψ ≫ toGrp φ := by apply Grp.hom_ext; simp [toGrp, End.mul_asHom]
  have hcomp : eT.hom ≫ toGrp (φ * ψ) ≫ eT.inv =
      (eT.hom ≫ toGrp ψ ≫ eT.inv) ≫ (eT.hom ≫ toGrp φ ≫ eT.inv) := by rw [hmk]; simp
  exact congrArg Quiver.Hom.unop (by dsimp only [torusEndToHopfHom]; rw [hcomp, F.preimage_comp]; rfl)

private lemma torusEndToHopfHom_zero {k : Type} [Field k]
    (T : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)) (hT : torusAffineGroupSchemeProperty k T) :
    letI := isCommMonObj_of_torus T hT
    torusEndToHopfHom T hT 0 = CommHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom k (torusCoordinateHopfAlg k T).obj).comp
        (Bialgebra.counitBialgHom k (torusCoordinateHopfAlg k T).obj)) := by
  let := isCommMonObj_of_torus T hT; let H := (torusCoordinateHopfAlg k T).obj
  let eT := hopfSpecCoordinateIso' T; let F := hopfSpec.fullyFaithful (R := CommRingCat.of k)
  let f0 := CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom k H).comp (Bialgebra.counitBialgHom k H))
  let mk0 : T.obj.obj ⟶ T.obj.obj := ⟨⟨(0 : End (CommGrp.mk T.obj.obj.X)).asHom.hom.hom.hom⟩⟩
  have hf0 : (hopfSpec (CommRingCat.of k)).map f0.op = eT.hom ≫ mk0 ≫ eT.inv := by
    apply Grp.hom_ext; apply Over.OverMorphism.ext
    simp only [mk0, Grp.comp_hom_hom, End.zero_asHom, CommGrp.zero_hom_hom_hom,
      Hom.one_def, Category.assoc, IsMonHom.one_hom]
    rw [← Category.assoc, toUnit_unique (eT.hom.hom.hom ≫ toUnit _) (toUnit _)]
    change Spec.map (CommRingCat.ofHom ((Bialgebra.unitBialgHom k H).comp
      (Bialgebra.counitBialgHom k H)).toAlgHom.toRingHom) =
        (toUnit ((Spec (.of H)).asOver (Spec (.of k))) ≫ η[(Spec (.of H)).asOver (Spec (.of k))]).left
    rw [Over.comp_left, AlgebraicGeometry.one_spec_asOver_spec_left]
    change _ = Spec.map (CommRingCat.ofHom (algebraMap k H)) ≫
      Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k H).toRingHom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  exact congrArg Quiver.Hom.unop (F.map_injective (by rw [F.map_preimage]; exact hf0.symm))

private lemma torusEndToHopfHom_add {k : Type} [Field k]
    (T : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)) (hT : torusAffineGroupSchemeProperty k T)
    (φ ψ : letI := isCommMonObj_of_torus T hT; End (CommGrp.mk T.obj.obj.X)) :
    letI := isCommMonObj_of_torus T hT
    (torusEndToHopfHom T hT (φ + ψ)).hom.toAlgHom =
      (toConv (torusEndToHopfHom T hT φ).hom.toAlgHom *
        toConv (torusEndToHopfHom T hT ψ).hom.toAlgHom).ofConv := by
  let := isCommMonObj_of_torus T hT; let H := (torusCoordinateHopfAlg k T).obj
  let eT := hopfSpecCoordinateIso' T; let F := hopfSpec.fullyFaithful (R := CommRingCat.of k)
  have hspec (f : H ⟶ H) : ((hopfSpec (CommRingCat.of k)).map f.op).hom.hom =
      Spec.mapMulEquiv (R := k) (S := H) (T := H) (toConv f.hom.toAlgHom) := by ext1; rfl
  let toGrp (u : End (CommGrp.mk T.obj.obj.X)) : T.obj.obj ⟶ T.obj.obj := ⟨⟨u.asHom.hom.hom.hom⟩⟩
  have hfg : (toGrp (φ + ψ)).hom.hom = (toGrp φ).hom.hom * (toGrp ψ).hom.hom :=
    CommGrp.add_hom_hom_hom φ.asHom ψ.asHom
  have hsum : eT.hom.hom.hom ≫ (toGrp (φ + ψ)).hom.hom ≫ eT.inv.hom.hom =
      (eT.hom.hom.hom ≫ (toGrp φ).hom.hom ≫ eT.inv.hom.hom) *
        (eT.hom.hom.hom ≫ (toGrp ψ).hom.hom ≫ eT.inv.hom.hom) := by
    rw [hfg, MonObj.mul_comp, MonObj.comp_mul]
  have h1 := congrArg (fun k : (hopfSpec (CommRingCat.of k)).obj (.op H) ⟶ _ ↦ k.hom.hom)
    (F.map_preimage (eT.hom ≫ toGrp (φ + ψ) ≫ eT.inv))
  have h2 := congrArg (fun k : (hopfSpec (CommRingCat.of k)).obj (.op H) ⟶ _ ↦ k.hom.hom)
    (F.map_preimage (eT.hom ≫ toGrp φ ≫ eT.inv))
  have h3 := congrArg (fun k : (hopfSpec (CommRingCat.of k)).obj (.op H) ⟶ _ ↦ k.hom.hom)
    (F.map_preimage (eT.hom ≫ toGrp ψ ≫ eT.inv))
  change ((hopfSpec (CommRingCat.of k)).map (torusEndToHopfHom T hT (φ + ψ)).op).hom.hom = _ at h1
  change ((hopfSpec (CommRingCat.of k)).map (torusEndToHopfHom T hT φ).op).hom.hom = _ at h2
  change ((hopfSpec (CommRingCat.of k)).map (torusEndToHopfHom T hT ψ).op).hom.hom = _ at h3
  rw [hspec] at h1 h2 h3
  have hmul : Spec.mapMulEquiv (R := k) (S := H) (T := H)
      (toConv (torusEndToHopfHom T hT (φ + ψ)).hom.toAlgHom) =
      Spec.mapMulEquiv (R := k) (S := H) (T := H)
        (toConv (torusEndToHopfHom T hT φ).hom.toAlgHom *
          toConv (torusEndToHopfHom T hT ψ).hom.toAlgHom) := by
    rw [map_mul, h1, h2, h3, Grp.comp_hom_hom, Grp.comp_hom_hom, Grp.comp_hom_hom,
      Grp.comp_hom_hom, Grp.comp_hom_hom, Grp.comp_hom_hom]; exact hsum
  exact congrArg WithConv.ofConv (Spec.mapMulEquiv.injective hmul)

/-- The `𝓞_F`-module structure on the geometric character lattice `X*(T)` induced by a ring
homomorphism `act_T : 𝓞 F →+* End (CommGrp.mk T.obj.obj.X)`. -/
@[instance_reducible]
def rmCharacterLatticeModule (F k : Type) [Field F] [NumberField F] [Field k]
    (T : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hT : torusAffineGroupSchemeProperty k T)
    (act_T : letI := isCommMonObj_of_torus T hT; 𝓞 F →+* End (CommGrp.mk T.obj.obj.X)) :
    Module (𝓞 F) (TauCeti.CommHopfAlgCat.additiveCharacterGroup (torusCoordinateHopfAlg k T).obj) :=
  letI := isCommMonObj_of_torus T hT; let H := (torusCoordinateHopfAlg k T).obj
  let K := AlgebraicClosure k
  let ρ : 𝓞 F →+* Module.End ℤ (TauCeti.CommHopfAlgCat.additiveCharacterGroup H) :=
    { toFun := fun c ↦ TauCeti.CommHopfAlgCat.additiveCharacterMap (torusEndToHopfHom T hT (act_T c))
      map_one' := by rw [map_one, torusEndToHopfHom_one, TauCeti.CommHopfAlgCat.additiveCharacterMap_id]; rfl
      map_mul' := fun c d ↦ by
        rw [mul_comm c d, map_mul, torusEndToHopfHom_mul, TauCeti.CommHopfAlgCat.additiveCharacterMap_comp]; rfl
      map_zero' := by
        apply LinearMap.ext; intro x; apply Additive.toMul.injective; apply _root_.GroupLike.val_injective
        rw [TauCeti.CommHopfAlgCat.toMul_additiveCharacterMap,
          TauCeti.CommHopfAlgCat.val_geometricCharacterMap, map_zero, torusEndToHopfHom_zero]
        change (TauCeti.CommHopfAlgCat.baseChangeMap (K := K) (_root_.CommHopfAlgCat.ofHom
          ((Bialgebra.unitBialgHom k H).comp (Bialgebra.counitBialgHom k H)))).hom x.toMul.val = _
        rw [TauCeti.CommHopfAlgCat.baseChangeMap_unit_comp_counit]
        simp [Bialgebra.unitBialgHom_apply, Bialgebra.counitBialgHom_apply,
          x.toMul.isGroupLikeElem_val.counit_eq_one]; rfl
      map_add' := fun c d ↦ by
        apply LinearMap.ext; intro x; apply Additive.toMul.injective; apply _root_.GroupLike.val_injective
        have hadd := torusEndToHopfHom_add T hT (act_T c) (act_T d)
        have hbc : (TauCeti.CommHopfAlgCat.baseChangeMap (K := K)
            (torusEndToHopfHom T hT (act_T c + act_T d))).hom.toAlgHom =
            (toConv (TauCeti.CommHopfAlgCat.baseChangeMap (K := K)
              (torusEndToHopfHom T hT (act_T c))).hom.toAlgHom *
            toConv (TauCeti.CommHopfAlgCat.baseChangeMap (K := K)
              (torusEndToHopfHom T hT (act_T d))).hom.toAlgHom).ofConv := by
          ext h
          change (1 : K) ⊗ₜ[k] (torusEndToHopfHom T hT (act_T c + act_T d)).hom.toAlgHom h = _
          have hh := congrArg (fun u : H →ₐ[k] H ↦ u h) hadd
          rw [hh, AlgHom.convMul_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
            Algebra.TensorProduct.includeRight_apply, AlgHom.convMul_apply,
            ← Bialgebra.comulAlgHom_apply, ← Bialgebra.comulAlgHom_apply,
            TensorProduct.comulAlgHom_baseChange, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
          generalize Bialgebra.comulAlgHom k H h = y
          induction y using TensorProduct.inductionOn with
          | tmul x₁ x₂ =>
            simp [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
              Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.tmul_mul_tmul]
          | add y₁ y₂ hy₁ hy₂ =>
            simp only [TensorProduct.tmul_add, map_add] at hy₁ hy₂ ⊢; rw [hy₁, hy₂]
        simp only [LinearMap.add_apply, toMul_add, _root_.GroupLike.val_mul,
          TauCeti.CommHopfAlgCat.toMul_additiveCharacterMap,
          TauCeti.CommHopfAlgCat.val_geometricCharacterMap]
        rw [map_add]
        change (TauCeti.CommHopfAlgCat.baseChangeMap (K := K)
          (torusEndToHopfHom T hT (act_T c + act_T d))).hom.toAlgHom x.toMul.val = _
        rw [hbc, AlgHom.convMul_apply, x.toMul.isGroupLikeElem_val.comul_eq_tmul_self,
          Algebra.TensorProduct.lift_tmul]; rfl }
  Module.compHom _ ρ

/-- **RM divisibility for tori**: if a torus `T` over `k` carries an `𝓞_F`-action, then
`[F : ℚ]` divides the character-lattice rank `torusDim k T`. -/
theorem rm_torus_characterLattice_rank_dvd {F k : Type} [Field F] [NumberField F] [Field k]
    (T : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hT : torusAffineGroupSchemeProperty k T)
    (act_T : letI := isCommMonObj_of_torus T hT; 𝓞 F →+* End (CommGrp.mk T.obj.obj.X)) :
    Module.finrank ℚ F ∣ torusDim k T := by
  let HT := torusCoordinateHopfAlg k T
  have hHT : torusCommHopfAlgProperty k HT := (torusAffineGroupSchemeProperty_iff k T).mp hT
  let : Module.Free ℤ (CommHopfAlgCat.additiveCharacterGroup HT.obj) :=
    characterLattice_module_free_of_torus k HT hHT
  let : Module.Finite ℤ (CommHopfAlgCat.additiveCharacterGroup HT.obj) :=
    characterLattice_module_finite_of_torus k HT hHT
  let : Module (𝓞 F) (CommHopfAlgCat.additiveCharacterGroup HT.obj) :=
    rmCharacterLatticeModule F k T hT act_T
  exact degree_dvd_finrank_int_of_rm (F := F) (X := CommHopfAlgCat.additiveCharacterGroup HT.obj)

/-- **RM rank dichotomy for tori**: if `T` carries an `𝓞_F`-action and `torusDim k T ≤ [F : ℚ]`,
then `torusDim k T = 0` or `torusDim k T = [F : ℚ]`. -/
theorem rm_torus_characterLattice_rank_dichotomy {F k : Type} [Field F] [NumberField F] [Field k]
    (T : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hT : torusAffineGroupSchemeProperty k T)
    (act_T : letI := isCommMonObj_of_torus T hT; 𝓞 F →+* End (CommGrp.mk T.obj.obj.X))
    (hle : torusDim k T ≤ Module.finrank ℚ F) :
    torusDim k T = 0 ∨ torusDim k T = Module.finrank ℚ F := by
  let HT := torusCoordinateHopfAlg k T
  have hHT : torusCommHopfAlgProperty k HT := (torusAffineGroupSchemeProperty_iff k T).mp hT
  let : Module.Free ℤ (CommHopfAlgCat.additiveCharacterGroup HT.obj) :=
    characterLattice_module_free_of_torus k HT hHT
  let : Module.Finite ℤ (CommHopfAlgCat.additiveCharacterGroup HT.obj) :=
    characterLattice_module_finite_of_torus k HT hHT
  let : Module (𝓞 F) (CommHopfAlgCat.additiveCharacterGroup HT.obj) :=
    rmCharacterLatticeModule F k T hT act_T
  exact rm_toric_rank_dichotomy (F := F) (X := CommHopfAlgCat.additiveCharacterGroup HT.obj) hle

/-! ### 2. Dimension comparison and Chevalley torus RM dichotomy -/

/-- For a torus `T` over `k`, `(torusDim k T : WithBot ℕ∞) = topologicalKrullDim T.obj.obj.X.left`. -/
theorem torusDim_eq_topologicalKrullDim {k : Type} [Field k]
    (T : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hT : torusAffineGroupSchemeProperty k T) :
    (torusDim k T : WithBot ℕ∞) = topologicalKrullDim T.obj.obj.X.left := by
  let HT := torusCoordinateHopfAlg k T
  have hHT : torusCommHopfAlgProperty k HT := (torusAffineGroupSchemeProperty_iff k T).mp hT
  obtain ⟨n, ⟨i⟩⟩ := (torusCommHopfAlgProperty_iff k HT).mp hHT
  let eChar : CommHopfAlgCat.additiveCharacterGroup HT.obj ≃+ (Fin n →₀ ℤ) :=
    (MulEquiv.toAdditive (CommHopfAlgCat.geometricCharacterGroupEquivOfIso k HT
      (SplitTorus.characterGroup (ULift.{0} (Fin n))) i)).trans
      ((AddEquiv.additiveMultiplicative (ULift.{0} (Fin n) →₀ ℤ)).trans
        (Finsupp.domCongr Equiv.ulift))
  have hdim_char : torusDim k T = n := by
    rw [torusDim, eChar.toIntLinearEquiv.finrank_eq, (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).finrank_eq,
      Module.finrank_pi, Fintype.card_fin]
  let K := AlgebraicClosure k
  let A := DiagonalizableGroup.coordinateRing K (SplitTorus.characterGroup (ULift.{0} (Fin n)))
  have hAsmooth : Algebra.Smooth K A := (smoothCommHopfAlgProperty_iff _).mp
    ((SplitTorus.splitTorus_coordinateRing K (ULift.{0} (Fin n))).torus K A |>.smooth K A)
  have hAlie := (HopfAlgebra.smooth_iff_finrank_lie_eq_ringKrullDim (k := K) (H := A)).mp hAsmooth
  have hAfin : Module.finrank K (Derivation K A (Bialgebra.CounitAlgebra K A K)) = n := by
    rw [(SplitTorus.tangentLinearEquiv (R := K) (B := K) (I := ULift.{0} (Fin n))).finrank_eq,
      Module.finrank_pi, Fintype.card_ulift, Fintype.card_fin]
  have hbc : ringKrullDim (K ⊗[k] HT.obj) = ringKrullDim HT.obj :=
    ringKrullDim_tensorProduct_field_of_finiteType K HT.obj
  let eR : ↑HT.baseChange.obj ≃+* ↑A.obj :=
    (CommHopfAlgCat.ofIso ((forget₂ (FiniteTypeCommHopfAlgCat K) (CommHopfAlgCat K)).mapIso
      i)).toAlgEquiv.toRingEquiv.symm
  have hdim_ring : ringKrullDim HT.obj = (n : WithBot ℕ∞) := by
    rw [← hbc]
    change ringKrullDim ↑HT.baseChange.obj = (n : WithBot ℕ∞)
    rw [ringKrullDim_eq_of_ringEquiv eR, ← hAlie, hAfin]
  let hscheme : T.obj.obj.X.left ≅ Spec (CommRingCat.of HT.obj) :=
    ((Over.forget _).mapIso ((Grp.forget _).mapIso (hopfSpecCoordinateIso' T))).symm ≪≫
      eqToIso (hopfSpec_obj_X_left k HT.obj)
  rw [hdim_char, hscheme.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq, topologicalKrullDim_Spec,
    hdim_ring]

/-- **RM divisibility and dichotomy for the Chevalley torus**: given a `ChevalleyLite` decomposition
of a smooth connected commutative group scheme `G` with `𝓞_F`-action, `[F : ℚ] ∣ torusDim k T`,
and if `torusDim k T ≤ [F : ℚ]` then `torusDim k T = 0 ∨ torusDim k T = [F : ℚ]`. -/
theorem rm_chevalley_torus_rank_dichotomy {F k : Type} [Field F] [NumberField F]
    [Field k] [PerfectField k]
    (G : Over (Spec (CommRingCat.of k)))
    [GrpObj G] [IsCommMonObj G] [Smooth G.hom] [GeometricallyConnected G.hom]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    {B : AbelianVariety k} (q : Grp.mk G ⟶ Grp.mk B.toOver)
    {T U : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)}
    (hT : torusAffineGroupSchemeProperty k T) (hU : smoothUnipotentAffineGroupSchemeProperty k U)
    (e : Limits.kernel q ≅ Grp.mk (T.obj.obj.X ⊗ U.obj.obj.X))
    (act : 𝓞 F →+* End (CommGrp.mk G)) :
    Module.finrank ℚ F ∣ torusDim k T ∧
      (torusDim k T ≤ Module.finrank ℚ F →
        torusDim k T = 0 ∨ torusDim k T = Module.finrank ℚ F) := by
  let := isCommMonObj_of_torus T hT
  let act_T : 𝓞 F →+* End (CommGrp.mk T.obj.obj.X) := (chevalleyTorusEndRingHom q e hT hU).comp act
  exact ⟨rm_torus_characterLattice_rank_dvd T hT act_T,
    fun hle ↦ rm_torus_characterLattice_rank_dichotomy T hT act_T hle⟩

/-! ### 3. Finite separable splitting and equal-dimension isomorphism -/

/-- Every torus `T` over `k` of `torusDim k T = g` splits over a finite Galois (hence finite
separable) extension `k'` of `k`. -/
theorem exists_splitTorus_iso_of_torusDim_eq {k : Type} [Field k]
    (T : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hT : torusAffineGroupSchemeProperty k T) {g : ℕ} (hg : torusDim k T = g) :
    ∃ (k' : Type) (_ : Field k') (_ : Algebra k k') (_ : FiniteDimensional k k')
      (_ : Algebra.IsSeparable k k'),
      Nonempty ((Over.pullback (Spec.algebraMap k k')).mapGrp.obj T.obj.obj ≅
        SplitTorus.groupScheme k' (Fin g)) := by
  let HT := torusCoordinateHopfAlg k T
  have hHT : torusCommHopfAlgProperty k HT := (torusAffineGroupSchemeProperty_iff k T).mp hT
  obtain ⟨L, hspanL⟩ := hHT.multiplicativeType.exists_finiteGalois_groupLikeSpanned_baseChange
  rw [← DiagonalizableGroup.essImage_coordinateRingFunctor L] at hspanL
  obtain ⟨A, ⟨i⟩⟩ := hspanL
  let K := AlgebraicClosure k
  let iK : DiagonalizableGroup.coordinateRing K A ≅ FiniteTypeCommHopfAlgCat.baseChange (K := K) HT :=
    (DiagonalizableGroup.baseChangeCoordinateRingIso L K A).symm ≪≫
      (FiniteTypeCommHopfAlgCat.baseChangeFunctor (K := K)).mapIso i ≪≫
      FiniteTypeCommHopfAlgCat.baseChangeTowerIso k K HT
  let eCharA : CommHopfAlgCat.geometricCharacterGroup HT.obj ≃* A :=
    CommHopfAlgCat.geometricCharacterGroupEquivOfIso k HT A iK
  obtain ⟨n, ⟨eCharN⟩⟩ := exists_characterLattice_addEquiv_of_torus k HT hHT
  have hng : n = g := by
    rw [← hg, torusDim, eCharN.toIntLinearEquiv.finrank_eq,
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  subst hng
  let eAmul : A ≃* SplitTorus.characterGroup (Fin n) :=
    ((MulEquiv.toAdditive eCharA).symm.trans eCharN).toMultiplicative
  let eA : A ≅ FGCommGrpCat.of (SplitTorus.characterGroup (Fin n)) :=
    { hom := ObjectProperty.homMk (CommGrpCat.ofHom eAmul.toMonoidHom)
      inv := ObjectProperty.homMk (CommGrpCat.ofHom eAmul.symm.toMonoidHom)
      hom_inv_id := ObjectProperty.hom_ext _ (CommGrpCat.hom_ext (MonoidHom.ext fun x ↦ eAmul.symm_apply_apply x))
      inv_hom_id := ObjectProperty.hom_ext _ (CommGrpCat.hom_ext (MonoidHom.ext fun x ↦ eAmul.apply_symm_apply x)) }
  let j := (DiagonalizableGroup.coordinateRingFunctor L).mapIso eA.symm ≪≫ i
  let j' := (forget₂ (FiniteTypeCommHopfAlgCat L) (CommHopfAlgCat L)).mapIso j
  let isoGrp : (Over.pullback (Spec.algebraMap k L)).mapGrp.obj T.obj.obj ≅
      SplitTorus.groupScheme L (Fin n) :=
    (Over.pullback (Spec.algebraMap k L)).mapGrp.mapIso (hopfSpecCoordinateIso' T).symm ≪≫
      AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso HT.obj ≪≫
      (hopfSpec (CommRingCat.of L)).mapIso j'.op ≪≫
      (eqToIso (DiagonalizableGroup.groupScheme_def L _)).symm
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ⟨isoGrp⟩⟩

/-- If `G` is smooth and geometrically connected over `k` with `topologicalKrullDim G.left ≤ g`
and its Chevalley torus `T` has `torusDim k T = g`, then `chevalleyTorusInclusion q e` is an
isomorphism. -/
theorem isIso_chevalleyTorusInclusion_of_krullDim_le {k : Type} [Field k]
    (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [Smooth G.hom] [GeometricallyConnected G.hom]
    {B : AbelianVariety k} (q : Grp.mk G ⟶ Grp.mk B.toOver)
    {T U : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)}
    (hT : torusAffineGroupSchemeProperty k T)
    (e : Limits.kernel q ≅ Grp.mk (T.obj.obj.X ⊗ U.obj.obj.X))
    {g : ℕ} (hdimT : torusDim k T = g) (hdimG : topologicalKrullDim G.left ≤ (g : WithBot ℕ∞)) :
    IsIso (chevalleyTorusInclusion q e) := by
  let incl := chevalleyTorusInclusion q e
  have : IsClosedImmersion incl.hom.hom.left := isClosedImmersion_chevalleyTorusInclusion q e
  have : GeometricallyIntegral G.hom := Smooth.geometricallyIntegral G.hom
  have : IsIntegral G.left := GeometricallyIntegral.isIntegral_of_subsingleton G.hom
  have hTdim : topologicalKrullDim T.obj.obj.X.left = (g : WithBot ℕ∞) := by
    rw [← torusDim_eq_topologicalKrullDim T hT, hdimT]
  have hsurj : Surjective incl.hom.hom.left := by
    refine ⟨fun y ↦ ?_⟩; by_contra hy
    have hnd : ¬ DenseRange incl.hom.hom.left := fun hd ↦ hy <| by
      have hcl : Set.range incl.hom.hom.left = Set.univ := by
        rw [← incl.hom.hom.left.isClosedEmbedding.isClosed_range.closure_eq, hd.closure_eq]
      rw [← Set.mem_range, hcl]; trivial
    have hlt := incl.hom.hom.left.isClosedEmbedding.isInducing.topologicalKrullDim_lt hnd
      (by rw [hTdim]; exact fun h ↦ absurd (WithBot.coe_inj.mp h) (ENat.natCast_ne_top g))
    rw [hTdim] at hlt; exact (lt_of_lt_of_le hlt hdimG).false
  have : IsIso incl.hom.hom.left := isIso_of_isClosedImmersion_of_surjective incl.hom.hom.left
  have : IsIso ((Mon.forget _).map incl.hom) := Over.isIso_of_isIso_left incl.hom.hom
  have : IsIso incl.hom := isIso_of_reflects_iso incl.hom (Mon.forget _)
  exact ⟨⟨⟨inv incl.hom⟩, Grp.hom_ext _ _ (congrArg Mon.Hom.hom (IsIso.hom_inv_id incl.hom)),
    Grp.hom_ext _ _ (congrArg Mon.Hom.hom (IsIso.inv_hom_id incl.hom))⟩⟩

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative
