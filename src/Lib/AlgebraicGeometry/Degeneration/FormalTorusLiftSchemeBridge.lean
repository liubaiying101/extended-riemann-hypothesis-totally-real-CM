module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.GlobalSections
import Lib.AlgebraicGeometry.Degeneration.FormalTorusLiftHopfBridge
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Coordinate

/-!
# Affine Group-Scheme Bridge for Square-Zero Torus Lifting

Bridges `FormalTorusLiftHopfBridge` to `Grp (Over (Spec R))` and `TauCeti.SplitTorus.groupScheme`:
* `splitTorusIsoHopfSpec`: identifies `SplitTorus.groupScheme R (Fin g)` with `hopfSpec` of
  `MonoidAlgebra R (Multiplicative (Fin g →₀ ℤ))`.
* `splitTorusBaseChangeIso`: base change isomorphism `T_R ×_{Spec R} Spec S ≅ T_S`.
* `existsUnique_affineGrpHom_lift_of_sqZero` & `isIso_of_sqZero_affineGrpHom_lift`: unique lifting
  and automatic invertibility for flat affine group schemes along square-zero surjections.
* `overGrpAlgEquivOfIso` & `overGrpAlgEquivOfIso_compat`: extracts the coordinate-ring
  `AlgEquiv` `Γ(G.left, ⊤) ≃ₐ[R] R[Multiplicative (Fin g →₀ ℤ)]` and proves base-change
  compatibility.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Lib.AlgebraicGeometry.Degeneration

/-- Identification of `TauCeti.SplitTorus.groupScheme R (Fin g)` with the Hopf spectrum of the
Laurent polynomial ring `R[Multiplicative (Fin g →₀ ℤ)]`. -/
noncomputable def splitTorusIsoHopfSpec (R : Type) [CommRing R] (g : ℕ) :
    TauCeti.SplitTorus.groupScheme R (Fin g) ≅
      (hopfSpec (CommRingCat.of R)).obj
        (.op (CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (Fin g →₀ ℤ))))) :=
  eqToIso (TauCeti.DiagonalizableGroup.groupScheme_def R (TauCeti.SplitTorus.characterGroup (Fin g)))

/-- Base change isomorphism `T_R ×_{Spec R} Spec S ≅ T_S` for split tori along `R → S`. -/
noncomputable def splitTorusBaseChangeIso (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (g : ℕ) :
    (Over.pullback (Spec.algebraMap R S)).mapGrp.obj (TauCeti.SplitTorus.groupScheme R (Fin g)) ≅
      TauCeti.SplitTorus.groupScheme S (Fin g) :=
  (Over.pullback (Spec.algebraMap R S)).mapGrp.mapIso (splitTorusIsoHopfSpec R g) ≪≫
    TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso _ ≪≫
    (hopfSpec (CommRingCat.of S)).mapIso
      (TauCeti.DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso R S
        (TauCeti.SplitTorus.characterGroup (Fin g))).symm.op ≪≫
    (splitTorusIsoHopfSpec S g).symm

/-- Bundled-ring shim for synthesizing `HopfAlgebra (CommRingCat.of R) Γ(X, ⊤)`. -/
@[instance_reducible] noncomputable def overGrpHopfAlgebraAux (S : CommRingCat.{0}) (X : Scheme.{0})
    [X.Over (Spec S)] [GrpObj (X.asOver (Spec S))] [IsAffine X] : HopfAlgebra S Γ(X, ⊤) :=
  inferInstanceAs (HopfAlgebra S Γ(X, ⊤))

/-- The `R`-Hopf algebra structure on global sections of an affine group scheme over `Spec R`. -/
@[instance_reducible] noncomputable def overGrpHopfAlgebra {R : Type} [CommRing R]
    (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsAffine G.left] :
    HopfAlgebra R Γ(G.left, ⊤) :=
  letI : G.left.Over (Spec (CommRingCat.of R)) := ⟨G.hom⟩
  letI : GrpObj (G.left.asOver (Spec (CommRingCat.of R))) := ‹GrpObj G›
  overGrpHopfAlgebraAux (CommRingCat.of R) G.left

/-- The `R`-algebra structure on global sections of an affine group scheme over `Spec R`,
matching `overGrpHopfAlgebra`. -/
@[instance_reducible] noncomputable def overGrpAlgebra {R : Type} [CommRing R]
    (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsAffine G.left] :
    Algebra R Γ(G.left, ⊤) :=
  (overGrpHopfAlgebra G).toAlgebra

/-- Canonical isomorphism `Grp.mk G ≅ hopfSpec (Γ(G.left, ⊤))` for an affine group scheme
`G` over `Spec R`. -/
noncomputable def overGrpIsoHopfSpec {R : Type} [CommRing R]
    (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsAffine G.left] :
    letI : HopfAlgebra R Γ(G.left, ⊤) := overGrpHopfAlgebra G
    Grp.mk G ≅ (hopfSpec (CommRingCat.of R)).obj (.op (CommHopfAlgCat.of R Γ(G.left, ⊤))) :=
  letI : G.left.Over (Spec (CommRingCat.of R)) := ⟨G.hom⟩
  letI : GrpObj (G.left.asOver (Spec (CommRingCat.of R))) := ‹GrpObj G›
  eqToIso (by rcases G with ⟨_, ⟨⟨⟩⟩, _⟩; rfl) ≪≫
    CommRingCat.globalSectionsSpecIso (CommRingCat.of R) G.left

private lemma overGrpIsoHopfSpec_hom_left {R : Type} [CommRing R]
    (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsAffine G.left] :
    (overGrpIsoHopfSpec G).hom.hom.hom.left = G.left.isoSpec.hom := by
  rcases G with ⟨X, ⟨⟨⟩⟩, f⟩
  let _ : X.Over (Spec (CommRingCat.of R)) := ⟨f⟩
  let _ : GrpObj (X.asOver (Spec (CommRingCat.of R))) := ‹GrpObj _›
  change (eqToHom rfl : Grp.mk (X.asOver (Spec (CommRingCat.of R))) ⟶ _).hom.hom.left ≫
      (CommRingCat.globalSectionsSpecIso (CommRingCat.of R) X).hom.hom.hom.left = X.isoSpec.hom
  rw [eqToHom_refl, CommRingCat.globalSectionsSpecIso_hom_left]
  exact Category.id_comp X.isoSpec.hom

private lemma moduleFlat_overGrpGamma {R : Type} [CommRing R]
    (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsAffine G.left] [Flat G.hom] :
    letI : HopfAlgebra R Γ(G.left, ⊤) := overGrpHopfAlgebra G
    Module.Flat R (CommHopfAlgCat.of R Γ(G.left, ⊤)) := by
  let _ : HopfAlgebra R Γ(G.left, ⊤) := overGrpHopfAlgebra G
  let gIso := overGrpIsoHopfSpec G
  rw [TauCeti.moduleFlat_iff_flat_hopfSpec]
  have h1 : gIso.inv.hom.hom.left ≫ G.hom =
      ((hopfSpec (CommRingCat.of R)).obj (.op (CommHopfAlgCat.of R Γ(G.left, ⊤)))).X.hom :=
    Over.w gIso.inv.hom.hom
  rw [← h1]
  have : IsIso gIso.inv.hom.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map ((Grp.forget _).map gIso.inv)))
  exact Flat.comp gIso.inv.hom.hom.left G.hom

private theorem exists_iso_and_unique_affineGrpHom_lift_of_sqZero {R S : Type} [CommRing R]
    [CommRing S] [Algebra R S] (hπ : Function.Surjective (algebraMap R S))
    (hker : (RingHom.ker (algebraMap R S)) ^ 2 = ⊥)
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsAffine G.left] [Flat G.hom] (g : ℕ)
    (eS : TauCeti.SplitTorus.groupScheme S (Fin g) ≅
      (Over.pullback (Spec.algebraMap R S)).mapGrp.obj (Grp.mk G)) :
    ∃ φ : TauCeti.SplitTorus.groupScheme R (Fin g) ⟶ Grp.mk G,
      ((splitTorusBaseChangeIso R S g).inv ≫
          (Over.pullback (Spec.algebraMap R S)).mapGrp.map φ = eS.hom) ∧
      IsIso φ ∧
      ∀ φ' : TauCeti.SplitTorus.groupScheme R (Fin g) ⟶ Grp.mk G,
        ((splitTorusBaseChangeIso R S g).inv ≫
          (Over.pullback (Spec.algebraMap R S)).mapGrp.map φ' = eS.hom) → φ' = φ := by
  let _ : HopfAlgebra R Γ(G.left, ⊤) := overGrpHopfAlgebra G
  let B : CommHopfAlgCat.{0} R := CommHopfAlgCat.of R Γ(G.left, ⊤)
  let gIso : Grp.mk G ≅ (hopfSpec (CommRingCat.of R)).obj (.op B) := overGrpIsoHopfSpec G
  have _ : Module.Flat R B := moduleFlat_overGrpGamma G
  let tR := splitTorusIsoHopfSpec R g
  let tS := splitTorusIsoHopfSpec S g
  let bIso := TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := R) (S := S) B
  let eS_hopf : TauCeti.CommHopfAlgCat.baseChange (K := S) B ≅
      .of S (MonoidAlgebra S (Multiplicative (Fin g →₀ ℤ))) :=
    (hopfSpec.fullyFaithful (R := CommRingCat.of S)).preimageIso
      (tS.symm ≪≫ eS ≪≫ (Over.pullback (Spec.algebraMap R S)).mapGrp.mapIso gIso ≪≫ bIso) |>.unop
  have heS_hopf_map : (hopfSpec (CommRingCat.of S)).map eS_hopf.hom.op =
      tS.inv ≫ eS.hom ≫ (Over.pullback (Spec.algebraMap R S)).mapGrp.map gIso.hom ≫ bIso.hom := by
    simpa [eS_hopf, Category.assoc] using
      (hopfSpec.fullyFaithful (R := CommRingCat.of S)).map_preimage
        (tS.inv ≫ eS.hom ≫ (Over.pullback (Spec.algebraMap R S)).mapGrp.map gIso.hom ≫ bIso.hom)
  let bcT := TauCeti.DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso R S
    (TauCeti.SplitTorus.characterGroup (Fin g))
  have hiff : ∀ ψ : B ⟶ CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (Fin g →₀ ℤ))),
      ((splitTorusBaseChangeIso R S g).inv ≫
        (Over.pullback (Spec.algebraMap R S)).mapGrp.map
          (tR.hom ≫ (hopfSpec (CommRingCat.of R)).map ψ.op ≫ gIso.inv) = eS.hom) ↔
      (∀ b : B, MonoidAlgebra.mapRingHom (Multiplicative (Fin g →₀ ℤ)) (algebraMap R S) (ψ b) =
        eS_hopf.hom (1 ⊗ₜ[R] b)) := by
    intro ψ
    have hLHS : tS.inv ≫ (splitTorusBaseChangeIso R S g).inv ≫
        (Over.pullback (Spec.algebraMap R S)).mapGrp.map
          (tR.hom ≫ (hopfSpec (CommRingCat.of R)).map ψ.op ≫ gIso.inv) ≫
        (Over.pullback (Spec.algebraMap R S)).mapGrp.map gIso.hom ≫ bIso.hom =
        (hopfSpec (CommRingCat.of S)).map
          (TauCeti.CommHopfAlgCat.baseChangeMap (K := S) ψ ≫ bcT.hom).op := by
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
        ← Functor.map_comp_assoc _ gIso.inv gIso.hom, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
      rw [TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_hom_naturality (R := R) (S := S) ψ]
      simp only [splitTorusBaseChangeIso, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv,
        Iso.symm_inv, Category.assoc, tS, tR, Iso.inv_hom_id_assoc]
      rw [← Functor.map_comp_assoc _ (splitTorusIsoHopfSpec R g).inv (splitTorusIsoHopfSpec R g).hom,
        Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc,
        ← Functor.map_comp, ← op_comp]
    have h1 : ((splitTorusBaseChangeIso R S g).inv ≫
        (Over.pullback (Spec.algebraMap R S)).mapGrp.map
          (tR.hom ≫ (hopfSpec (CommRingCat.of R)).map ψ.op ≫ gIso.inv) = eS.hom) ↔
        (hopfSpec (CommRingCat.of S)).map (TauCeti.CommHopfAlgCat.baseChangeMap (K := S) ψ ≫
          bcT.hom).op = (hopfSpec (CommRingCat.of S)).map eS_hopf.hom.op := by
      rw [heS_hopf_map, ← cancel_mono ((Over.pullback (Spec.algebraMap R S)).mapGrp.map gIso.hom),
        ← cancel_mono bIso.hom, ← cancel_epi tS.inv]
      simp only [Category.assoc]
      rw [hLHS]
    have h2 : (hopfSpec (CommRingCat.of S)).map (TauCeti.CommHopfAlgCat.baseChangeMap (K := S) ψ ≫
          bcT.hom).op = (hopfSpec (CommRingCat.of S)).map eS_hopf.hom.op ↔
        TauCeti.CommHopfAlgCat.baseChangeMap (K := S) ψ ≫ bcT.hom = eS_hopf.hom :=
      ⟨fun h ↦ Quiver.Hom.op_inj ((hopfSpec.fullyFaithful (R := CommRingCat.of S)).map_injective h),
        fun h ↦ by rw [h]⟩
    have hmap_eq : ∀ p : MonoidAlgebra R (Multiplicative (Fin g →₀ ℤ)),
        MonoidAlgebra.mapAlgHom (Multiplicative (Fin g →₀ ℤ)) (Algebra.ofId R S) p =
          MonoidAlgebra.mapRingHom (Multiplicative (Fin g →₀ ℤ)) (algebraMap R S) p := fun p ↦ by
      induction p using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | single m r => simp
    rw [h1, h2]
    constructor
    · intro h b
      have hb := congrArg (fun f : TauCeti.CommHopfAlgCat.baseChange (K := S) B ⟶ _ ↦ f (1 ⊗ₜ[R] b)) h
      change bcT.hom.hom ((TauCeti.CommHopfAlgCat.baseChangeMap (K := S) ψ).hom (1 ⊗ₜ[R] b)) = _ at hb
      rw [TauCeti.CommHopfAlgCat.baseChangeMap_apply_tmul,
        TauCeti.DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso_hom_apply,
        MonoidAlgebra.scalarTensorBialgEquiv_tmul, one_smul] at hb
      exact (hmap_eq (ψ b)).symm.trans hb
    · intro h
      apply CommHopfAlgCat.hom_ext; apply BialgHom.coe_toAlgHom_injective
      apply Algebra.TensorProduct.ext'
      intro s b
      change bcT.hom.hom ((TauCeti.CommHopfAlgCat.baseChangeMap (K := S) ψ).hom (s ⊗ₜ[R] b)) =
        eS_hopf.hom (s ⊗ₜ[R] b)
      rw [TauCeti.CommHopfAlgCat.baseChangeMap_apply_tmul,
        TauCeti.DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso_hom_apply,
        MonoidAlgebra.scalarTensorBialgEquiv_tmul, hmap_eq]
      have hs : s ⊗ₜ[R] b = s • (1 ⊗ₜ[R] b) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hs, map_smul, ← h b]
  obtain ⟨ψ, hψ, hψ_uniq⟩ := existsUnique_hopfHom_lift_of_sqZero hπ hker eS_hopf
  have _ : IsIso ψ := isIso_of_sqZero_hopfHom_lift hπ hker eS_hopf ψ hψ
  refine ⟨tR.hom ≫ (hopfSpec (CommRingCat.of R)).map ψ.op ≫ gIso.inv, (hiff ψ).mpr hψ,
    inferInstance, fun φ hφ ↦ ?_⟩
  let ψ' := ((hopfSpec.fullyFaithful (R := CommRingCat.of R)).preimage
    (tR.inv ≫ φ ≫ gIso.hom)).unop
  have hφ_eq : φ = tR.hom ≫ (hopfSpec (CommRingCat.of R)).map ψ'.op ≫ gIso.inv := by
    rw [Quiver.Hom.op_unop, (hopfSpec.fullyFaithful (R := CommRingCat.of R)).map_preimage,
      Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hφ_eq] at hφ ⊢
  rw [hψ_uniq ψ' ((hiff ψ').mp hφ)]

/-- Unique lifting of a group-scheme isomorphism `T_S ≅ G_S` for a flat affine group scheme `G`
over `Spec R` along a surjective square-zero ring map `R → S`. -/
theorem existsUnique_affineGrpHom_lift_of_sqZero {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] (hπ : Function.Surjective (algebraMap R S))
    (hker : (RingHom.ker (algebraMap R S)) ^ 2 = ⊥)
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsAffine G.left] [Flat G.hom] (g : ℕ)
    (eS : TauCeti.SplitTorus.groupScheme S (Fin g) ≅
      (Over.pullback (Spec.algebraMap R S)).mapGrp.obj (Grp.mk G)) :
    ∃! φ : TauCeti.SplitTorus.groupScheme R (Fin g) ⟶ Grp.mk G,
      (splitTorusBaseChangeIso R S g).inv ≫
        (Over.pullback (Spec.algebraMap R S)).mapGrp.map φ = eS.hom := by
  obtain ⟨φ, hφ, _, huniq⟩ := exists_iso_and_unique_affineGrpHom_lift_of_sqZero hπ hker g eS
  exact ⟨φ, hφ, huniq⟩

/-- Any `Grp` lift in `existsUnique_affineGrpHom_lift_of_sqZero` is automatically an isomorphism. -/
theorem isIso_of_sqZero_affineGrpHom_lift {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] (hπ : Function.Surjective (algebraMap R S))
    (hker : (RingHom.ker (algebraMap R S)) ^ 2 = ⊥)
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsAffine G.left] [Flat G.hom] (g : ℕ)
    (eS : TauCeti.SplitTorus.groupScheme S (Fin g) ≅
      (Over.pullback (Spec.algebraMap R S)).mapGrp.obj (Grp.mk G))
    (φ : TauCeti.SplitTorus.groupScheme R (Fin g) ⟶ Grp.mk G)
    (hφ : (splitTorusBaseChangeIso R S g).inv ≫
      (Over.pullback (Spec.algebraMap R S)).mapGrp.map φ = eS.hom) :
    IsIso φ := by
  obtain ⟨φ₀, _, hIso, huniq⟩ := exists_iso_and_unique_affineGrpHom_lift_of_sqZero hπ hker g eS
  rwa [huniq φ hφ]

/-- Coordinate-ring `AlgEquiv` `Γ(G.left, ⊤) ≃ₐ[R] R[Multiplicative (Fin g →₀ ℤ)]` extracted from
a group-scheme isomorphism `T_R ≅ G`. -/
noncomputable def overGrpAlgEquivOfIso {R : Type} [CommRing R]
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsAffine G.left] {g : ℕ}
    (e : TauCeti.SplitTorus.groupScheme R (Fin g) ≅ Grp.mk G) :
    letI : Algebra R Γ(G.left, ⊤) := overGrpAlgebra G
    Γ(G.left, ⊤) ≃ₐ[R] MonoidAlgebra R (Multiplicative (Fin g →₀ ℤ)) :=
  letI : HopfAlgebra R Γ(G.left, ⊤) := overGrpHopfAlgebra G
  let ψIso := ((hopfSpec.fullyFaithful (R := CommRingCat.of R)).preimageIso
    ((splitTorusIsoHopfSpec R g).symm ≪≫ e ≪≫ overGrpIsoHopfSpec G)).unop
  AlgEquiv.ofAlgHom ψIso.hom.hom.toAlgHom ψIso.inv.hom.toAlgHom
    (AlgHom.ext fun p ↦ show (ψIso.inv ≫ ψIso.hom) p = p by rw [ψIso.inv_hom_id]; rfl)
    (AlgHom.ext fun b ↦ show (ψIso.hom ≫ ψIso.inv) b = b by rw [ψIso.hom_inv_id]; rfl)

private lemma specMap_overGrpAlgEquivOfIso {R : Type} [CommRing R]
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsAffine G.left] {g : ℕ}
    (e : TauCeti.SplitTorus.groupScheme R (Fin g) ≅ Grp.mk G) :
    letI : Algebra R Γ(G.left, ⊤) := overGrpAlgebra G
    Spec.map (CommRingCat.ofHom (overGrpAlgEquivOfIso e).toRingHom) =
      (splitTorusIsoHopfSpec R g).inv.hom.hom.left ≫ e.hom.hom.hom.left ≫ G.left.isoSpec.hom := by
  let _ : HopfAlgebra R Γ(G.left, ⊤) := overGrpHopfAlgebra G
  have h := congrArg (fun f ↦ f.hom.hom.left)
    ((hopfSpec.fullyFaithful (R := CommRingCat.of R)).map_preimage
      ((splitTorusIsoHopfSpec R g).inv ≫ e.hom ≫ (overGrpIsoHopfSpec G).hom))
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, Over.comp_left, Over.comp_left,
    overGrpIsoHopfSpec_hom_left] at h
  exact h

private lemma overPullback_mapGrp_map_fst {X Y : Scheme} (f : X ⟶ Y) {A B : Grp (Over Y)}
    (φ : A ⟶ B) :
    ((Over.pullback f).mapGrp.map φ).hom.hom.left ≫ Limits.pullback.fst B.X.hom f =
      Limits.pullback.fst A.X.hom f ≫ φ.hom.hom.left :=
  Limits.pullback.lift_fst _ _ _

private lemma hopfSpecBaseChangeGrpIso_inv_fst {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (H : CommHopfAlgCat.{0} R) :
    (TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := R) (S := S) H).inv.hom.hom.left ≫
      Limits.pullback.fst ((hopfSpec (CommRingCat.of R)).obj (.op H)).X.hom (Spec.algebraMap R S) =
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := H)).toRingHom) := by
  rw [TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_inv_hom_hom_left, Iso.trans_inv]
  erw [Category.assoc, pullbackSymmetry_inv_comp_fst, pullbackSpecIso_inv_snd]; rfl

private lemma splitTorusBaseChangeIso_inv_fst (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (g : ℕ) :
    (splitTorusIsoHopfSpec S g).inv.hom.hom.left ≫
      (splitTorusBaseChangeIso R S g).inv.hom.hom.left ≫
      Limits.pullback.fst (TauCeti.SplitTorus.groupScheme R (Fin g)).X.hom (Spec.algebraMap R S) ≫
      (splitTorusIsoHopfSpec R g).hom.hom.hom.left =
    Spec.map (CommRingCat.ofHom
      (MonoidAlgebra.mapRingHom (Multiplicative (Fin g →₀ ℤ)) (algebraMap R S))) := by
  let bcT := TauCeti.DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso R S
    (TauCeti.SplitTorus.characterGroup (Fin g))
  have hstep : (splitTorusIsoHopfSpec S g).inv.hom.hom.left ≫
      (splitTorusBaseChangeIso R S g).inv.hom.hom.left ≫
      Limits.pullback.fst (TauCeti.SplitTorus.groupScheme R (Fin g)).X.hom (Spec.algebraMap R S) ≫
      (splitTorusIsoHopfSpec R g).hom.hom.hom.left =
      ((hopfSpec (CommRingCat.of S)).map bcT.hom.op).hom.hom.left ≫
        (TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := R) (S := S)
          (CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (Fin g →₀ ℤ))))).inv.hom.hom.left ≫
        Limits.pullback.fst
          ((hopfSpec (CommRingCat.of R)).obj
            (.op (CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (Fin g →₀ ℤ)))))).X.hom
          (Spec.algebraMap R S) := by
    have hS : (splitTorusIsoHopfSpec S g).inv.hom.hom.left ≫
        (splitTorusIsoHopfSpec S g).hom.hom.hom.left = 𝟙 _ :=
      congrArg (fun f ↦ f.hom.hom.left) (splitTorusIsoHopfSpec S g).inv_hom_id
    have hR : (splitTorusIsoHopfSpec R g).inv.hom.hom.left ≫
        (splitTorusIsoHopfSpec R g).hom.hom.hom.left = 𝟙 _ :=
      congrArg (fun f ↦ f.hom.hom.left) (splitTorusIsoHopfSpec R g).inv_hom_id
    simp only [splitTorusBaseChangeIso, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv,
      Iso.symm_inv, Grp.comp_hom_hom, Over.comp_left, Category.assoc]
    rw [← Category.assoc (splitTorusIsoHopfSpec S g).inv.hom.hom.left
      (splitTorusIsoHopfSpec S g).hom.hom.hom.left, hS, Category.id_comp]
    congr 2
    erw [← Category.assoc, overPullback_mapGrp_map_fst, Category.assoc, hR, Category.comp_id]
  rw [hstep, hopfSpecBaseChangeGrpIso_inv_fst]
  change Spec.map (CommRingCat.ofHom bcT.hom.hom.toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := R) (A := S)
          (B := MonoidAlgebra R (Multiplicative (Fin g →₀ ℤ)))).toRingHom) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext p
  · simp [bcT, MonoidAlgebra.scalarTensorBialgEquiv_tmul]
  · simp [bcT, MonoidAlgebra.scalarTensorBialgEquiv_tmul]

/-- Base-change compatibility of the extracted coordinate-ring equivalences `overGrpAlgEquivOfIso`. -/
theorem overGrpAlgEquivOfIso_compat {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsAffine G.left]
    {GS : Over (Spec (CommRingCat.of S))} [GrpObj GS] [IsAffine GS.left] {g : ℕ}
    (eR : TauCeti.SplitTorus.groupScheme R (Fin g) ≅ Grp.mk G)
    (eS : TauCeti.SplitTorus.groupScheme S (Fin g) ≅ Grp.mk GS)
    (eStep : (Over.pullback (Spec.algebraMap R S)).mapGrp.obj (Grp.mk G) ≅ Grp.mk GS)
    (hcompat : (splitTorusBaseChangeIso R S g).inv ≫
      (Over.pullback (Spec.algebraMap R S)).mapGrp.map eR.hom ≫ eStep.hom = eS.hom)
    (b : Γ(G.left, ⊤)) :
    letI : Algebra R Γ(G.left, ⊤) := overGrpAlgebra G
    letI : Algebra S Γ(GS.left, ⊤) := overGrpAlgebra GS
    overGrpAlgEquivOfIso eS
      ((eStep.inv.hom.hom.left ≫ Limits.pullback.fst G.hom (Spec.algebraMap R S)).appTop b) =
    MonoidAlgebra.mapRingHom (Multiplicative (Fin g →₀ ℤ)) (algebraMap R S)
      (overGrpAlgEquivOfIso eR b) := by
  let _ : Algebra R Γ(G.left, ⊤) := overGrpAlgebra G
  let _ : Algebra S Γ(GS.left, ⊤) := overGrpAlgebra GS
  let p : GS.left ⟶ G.left := eStep.inv.hom.hom.left ≫ Limits.pullback.fst G.hom (Spec.algebraMap R S)
  suffices hring :
      p.appTop ≫ CommRingCat.ofHom (overGrpAlgEquivOfIso eS).toRingHom =
      CommRingCat.ofHom (overGrpAlgEquivOfIso eR).toRingHom ≫
        CommRingCat.ofHom (MonoidAlgebra.mapRingHom (Multiplicative (Fin g →₀ ℤ))
          (algebraMap R S)) by
    exact congrArg (fun f : Γ(G.left, ⊤) ⟶ _ ↦ f b) hring
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_comp, specMap_overGrpAlgEquivOfIso eS,
    specMap_overGrpAlgEquivOfIso eR, ← splitTorusBaseChangeIso_inv_fst R S g]
  have hp_iso : p ≫ G.left.isoSpec.hom = GS.left.isoSpec.hom ≫ Spec.map p.appTop :=
    Scheme.toSpecΓ_naturality p
  have hcomp_left : eS.hom.hom.hom.left ≫ p =
      (splitTorusBaseChangeIso R S g).inv.hom.hom.left ≫
        Limits.pullback.fst (TauCeti.SplitTorus.groupScheme R (Fin g)).X.hom (Spec.algebraMap R S) ≫
        eR.hom.hom.hom.left := by
    have h1 := congrArg (fun f ↦ f.hom.hom.left) hcompat
    simp only [Grp.comp_hom_hom, Over.comp_left] at h1
    rw [← h1, Category.assoc, Category.assoc]
    dsimp only [p]
    have hStep : eStep.hom.hom.hom.left ≫ eStep.inv.hom.hom.left = 𝟙 _ :=
      congrArg (fun f ↦ f.hom.hom.left) eStep.hom_inv_id
    erw [← Category.assoc eStep.hom.hom.hom.left eStep.inv.hom.hom.left, hStep, Category.id_comp,
      overPullback_mapGrp_map_fst]
    rfl
  have hR : (splitTorusIsoHopfSpec R g).hom.hom.hom.left ≫
      (splitTorusIsoHopfSpec R g).inv.hom.hom.left = 𝟙 _ :=
    congrArg (fun f ↦ f.hom.hom.left) (splitTorusIsoHopfSpec R g).hom_inv_id
  calc
    ((splitTorusIsoHopfSpec S g).inv.hom.hom.left ≫ eS.hom.hom.hom.left ≫ GS.left.isoSpec.hom) ≫
        Spec.map p.appTop
      = (splitTorusIsoHopfSpec S g).inv.hom.hom.left ≫ (eS.hom.hom.hom.left ≫ p) ≫
          G.left.isoSpec.hom := by
        simp only [Category.assoc, ← hp_iso]
    _ = (splitTorusIsoHopfSpec S g).inv.hom.hom.left ≫
          (splitTorusBaseChangeIso R S g).inv.hom.hom.left ≫
          Limits.pullback.fst (TauCeti.SplitTorus.groupScheme R (Fin g)).X.hom (Spec.algebraMap R S) ≫
          eR.hom.hom.hom.left ≫ G.left.isoSpec.hom := by
        rw [hcomp_left]; erw [Category.assoc, Category.assoc]
    _ = ((splitTorusIsoHopfSpec S g).inv.hom.hom.left ≫
          (splitTorusBaseChangeIso R S g).inv.hom.hom.left ≫
          Limits.pullback.fst (TauCeti.SplitTorus.groupScheme R (Fin g)).X.hom (Spec.algebraMap R S) ≫
          (splitTorusIsoHopfSpec R g).hom.hom.hom.left) ≫
        (splitTorusIsoHopfSpec R g).inv.hom.hom.left ≫ eR.hom.hom.hom.left ≫ G.left.isoSpec.hom := by
        symm
        rw [Category.assoc]; congr 1
        rw [Category.assoc]; congr 1
        erw [Category.assoc, ← Category.assoc (splitTorusIsoHopfSpec R g).hom.hom.hom.left,
          hR, Category.id_comp]

end Lib.AlgebraicGeometry.Degeneration
