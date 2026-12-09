module

public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIso
import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoComp
import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoPull
import Mathlib.Tactic.CongrExclamation
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Base-Change Scalar Coherence for `hodgeIso_of_etaleIsog`

Proves `hodgeIso_of_etaleIsog_baseChange_globalSectionsSmul`: if an étale endomorphism `φ : A₀ ⟶ A₀`
over `S₀` acts on `globalHodgeLine S₀ A₀ g` by `globalSectionsSmul r₀`, then its pullback along
any morphism `q : S' ⟶ S₀` acts on `globalHodgeLine S' (A₀.baseChange q) g` by
`globalSectionsSmul (q.appTop r₀)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
  MonoidalCategory CartesianMonoidalCategory MonObj TauCeti TauCeti.AlgebraicGeometry
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

section BaseChangeScalar

private lemma isMonHom_overPullbackComp_hom_app {S₀ S' : Scheme.{0}} (A₀ : AbelianScheme S₀)
    (q : S' ⟶ S₀) {R : Type} [CommRing R] (p : Spec (.of R) ⟶ S') :
    let e : (A₀.baseChange (p ≫ q)).toOver ⟶ ((A₀.baseChange q).baseChange p).toOver :=
      (Over.pullbackComp p q).hom.app A₀.toOver
    IsMonHom e := by
  intro e
  let α := (Over.pullbackComp p q).hom
  have : NatTrans.IsMonoidal α := inferInstance
  let _ : GrpObj ((Over.pullback q).obj A₀.toOver) := (A₀.baseChange q).grpObj
  constructor
  · change (Functor.LaxMonoidal.ε (Over.pullback (p ≫ q)) ≫
        (Over.pullback (p ≫ q)).map η[A₀.toOver]) ≫ α.app A₀.toOver =
      Functor.LaxMonoidal.ε (Over.pullback p) ≫
        (Over.pullback p).map (Functor.LaxMonoidal.ε (Over.pullback q) ≫
          (Over.pullback q).map η[A₀.toOver])
    rw [Category.assoc, α.naturality, ← Category.assoc, NatTrans.IsMonoidal.unit]
    simp only [Functor.comp_obj, Functor.comp_map, Functor.LaxMonoidal.comp_ε, Category.assoc,
      CategoryTheory.Functor.map_comp]
  · change (Functor.LaxMonoidal.μ (Over.pullback (p ≫ q)) A₀.toOver A₀.toOver ≫
        (Over.pullback (p ≫ q)).map μ[A₀.toOver]) ≫ α.app A₀.toOver =
      (α.app A₀.toOver ⊗ₘ α.app A₀.toOver) ≫
        Functor.LaxMonoidal.μ (Over.pullback p) _ _ ≫
        (Over.pullback p).map (Functor.LaxMonoidal.μ (Over.pullback q) A₀.toOver A₀.toOver ≫
          (Over.pullback q).map μ[A₀.toOver])
    rw [Category.assoc, α.naturality, ← Category.assoc, NatTrans.IsMonoidal.tensor]
    simp only [Functor.comp_obj, Functor.comp_map, Functor.LaxMonoidal.comp_μ, Category.assoc,
      CategoryTheory.Functor.map_comp]

private def abelianBaseChangeCompIso {S₀ S' : Scheme.{0}} (A₀ : AbelianScheme S₀) (q : S' ⟶ S₀)
    {R : Type} [CommRing R] (p : Spec (.of R) ⟶ S') :
    A₀.baseChange (p ≫ q) ≅ (A₀.baseChange q).baseChange p :=
  let isoOver : (A₀.baseChange (p ≫ q)).toOver ≅ ((A₀.baseChange q).baseChange p).toOver :=
    (Over.pullbackComp p q).app A₀.toOver
  haveI : IsMonHom isoOver.hom := isMonHom_overPullbackComp_hom_app A₀ q p
  { hom := AbelianScheme.homMk isoOver.hom (IsMonHom.one_hom isoOver.hom) (IsMonHom.mul_hom isoOver.hom)
    inv := AbelianScheme.homMk isoOver.inv
      (by
        rw [← cancel_mono isoOver.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          IsMonHom.one_hom isoOver.hom])
      (by
        rw [← cancel_mono isoOver.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          Category.assoc, IsMonHom.mul_hom isoOver.hom,
          ← Category.assoc _ (isoOver.hom ⊗ₘ isoOver.hom), tensorHom_comp_tensorHom,
          Iso.inv_hom_id, tensorHom_id, id_whiskerRight, Category.id_comp])
    hom_inv_id := AbelianScheme.toOverHom_injective (by
      rw [AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_id,
        AbelianScheme.toOverHom_homMk _ _ _, AbelianScheme.toOverHom_homMk _ _ _, Iso.hom_inv_id])
    inv_hom_id := AbelianScheme.toOverHom_injective (by
      rw [AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_id,
        AbelianScheme.toOverHom_homMk _ _ _, AbelianScheme.toOverHom_homMk _ _ _, Iso.inv_hom_id]) }

private lemma abelianBaseChangeCompIso_naturality {S₀ S' : Scheme.{0}} (A₀ : AbelianScheme S₀)
    (q : S' ⟶ S₀) (φ : A₀ ⟶ A₀) {R : Type} [CommRing R] (p : Spec (.of R) ⟶ S') :
    let A' : AbelianScheme S' := A₀.baseChange q
    let B₂ : AbelianScheme (Spec (.of R)) := A'.baseChange p
    let φ' : A' ⟶ A' := (AbelianScheme.baseChangeFunctor q).map φ
    let φ'_p : B₂ ⟶ B₂ := (AbelianScheme.baseChangeFunctor p).map φ'
    let φ_pq : A₀.baseChange (p ≫ q) ⟶ A₀.baseChange (p ≫ q) :=
      (AbelianScheme.baseChangeFunctor (p ≫ q)).map φ
    (abelianBaseChangeCompIso A₀ q p).hom ≫ φ'_p =
      φ_pq ≫ (abelianBaseChangeCompIso A₀ q p).hom := by
  intro A' B₂ φ' φ'_p φ_pq
  apply AbelianScheme.toOverHom_injective
  rw [AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_comp]
  dsimp only [abelianBaseChangeCompIso]
  rw [AbelianScheme.toOverHom_homMk _ _ _]
  exact ((Over.pullbackComp p q).hom.naturality (AbelianScheme.toOverHom φ)).symm

private lemma globalSectionsSmul_eqToHom_conj' {S : Scheme.{0}} {M N : S.Modules}
    (h : M = N) (r : Γ(S, ⊤)) :
    eqToHom h ≫ N.globalSectionsSmul r ≫ eqToHom h.symm = M.globalSectionsSmul r := by
  subst h; simp

private lemma hodgeLineEtaleIso_congr' (R : Type) [CommRing R]
    {A B : AbelianScheme (Spec (.of R))} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    {φ₁ φ₂ : A ⟶ B} (h : φ₁ = φ₂)
    [Etale (AbelianScheme.toOverHom φ₁).left] [Etale (AbelianScheme.toOverHom φ₂).left] :
    hodgeLineEtaleIso R g φ₁ = hodgeLineEtaleIso R g φ₂ := by
  subst h; congr!

lemma hodgeIso_of_etaleIsog_baseChange_globalSectionsSmul {S₀ S' : Scheme.{0}}
    {A₀ : AbelianScheme S₀} (g : ℕ) [SmoothOfRelativeDimension g A₀.toOver.hom]
    (φ : A₀ ⟶ A₀) [Etale (AbelianScheme.toOverHom φ).left]
    (q : S' ⟶ S₀) (r₀ : Γ(S₀, ⊤))
    (hact : (hodgeIso_of_etaleIsog S₀ g φ).hom.hom =
      (globalHodgeLine S₀ A₀ g).obj.globalSectionsSmul r₀) :
    let A' : AbelianScheme S' := A₀.baseChange q
    let φ' : A' ⟶ A' := (AbelianScheme.baseChangeFunctor q).map φ
    ∀ [SmoothOfRelativeDimension g A'.toOver.hom] [Etale (AbelianScheme.toOverHom φ').left],
    (hodgeIso_of_etaleIsog S' g φ').hom.hom =
      (globalHodgeLine S' A' g).obj.globalSectionsSmul (q.appTop r₀) := by
  intro A' φ' _ _
  let ψ : globalHodgeLine S' A' g ⟶ globalHodgeLine S' A' g :=
    ObjectProperty.homMk ((globalHodgeLine S' A' g).obj.globalSectionsSmul (q.appTop r₀))
  suffices h : (hodgeIso_of_etaleIsog S' g φ').hom = ψ from congrArg (·.hom) h
  apply invertible_hom_ext_spec
  intro R _ p
  apply ObjectProperty.hom_ext
  rw [hodgeIso_of_etaleIsog_pullback_spec]
  have := smooth_baseChange A₀ g (p ≫ q)
  have := smooth_baseChange A' g p
  let φ_pq : A₀.baseChange (p ≫ q) ⟶ A₀.baseChange (p ≫ q) :=
    (AbelianScheme.baseChangeFunctor (p ≫ q)).map φ
  let φ'_p : A'.baseChange p ⟶ A'.baseChange p :=
    (AbelianScheme.baseChangeFunctor p).map φ'
  have : Etale (AbelianScheme.toOverHom φ_pq).left := etale_baseChangeFunctor_map φ (p ≫ q)
  have : Etale (AbelianScheme.toOverHom φ'_p).left := etale_baseChangeFunctor_map φ' p
  let e := abelianBaseChangeCompIso A₀ q p
  have : Etale (AbelianScheme.toOverHom e.hom).left := isIso_toOverHom_of_isIso e.hom
  have : Etale (AbelianScheme.toOverHom e.inv).left := isIso_toOverHom_of_isIso e.inv
  have h_loc_pq : (hodgeLineEtaleIso R g φ_pq).hom.hom =
      (hodgeLine R (A₀.baseChange (p ≫ q)) g).obj.globalSectionsSmul ((p ≫ q).appTop r₀) := by
    have hact_hom : (hodgeIso_of_etaleIsog S₀ g φ).hom =
        ObjectProperty.homMk ((globalHodgeLine S₀ A₀ g).obj.globalSectionsSmul r₀) := by
      apply ObjectProperty.hom_ext; exact hact
    have hpb := congrArg (fun k ↦ ((InvertibleSheaf.pullback (p ≫ q)).map k).hom) hact_hom
    rw [hodgeIso_of_etaleIsog_pullback_spec] at hpb
    let gIso := globalHodgeLinePullbackIso S₀ A₀ g R (p ≫ q)
    change (gIso.hom ≫ (hodgeLineEtaleIso R g φ_pq).hom ≫ gIso.inv).hom =
      ((InvertibleSheaf.pullback (p ≫ q)).map
        (ObjectProperty.homMk ((globalHodgeLine S₀ A₀ g).obj.globalSectionsSmul r₀))).hom at hpb
    rw [InvertibleSheaf.pullback_map] at hpb
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom] at hpb
    rw [Scheme.Modules.pullback_map_globalSectionsSmul,
      globalSectionsSmul_eqToHom_conj' (InvertibleSheaf.pullback_obj_obj (p ≫ q) _)] at hpb
    have hpb' := congrArg (fun k ↦ gIso.inv.hom ≫ k ≫ gIso.hom.hom) hpb
    simp only [Category.assoc] at hpb'
    rw [← Category.assoc _ gIso.hom.hom, ← ObjectProperty.FullSubcategory.comp_hom,
      Iso.inv_hom_id, ObjectProperty.FullSubcategory.id_hom, Category.id_comp,
      Category.comp_id, Scheme.Modules.globalSectionsSmul_naturality,
      ← Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id,
      ObjectProperty.FullSubcategory.id_hom, Category.id_comp] at hpb'
    exact hpb'
  have hnat_e : e.hom ≫ φ'_p = φ_pq ≫ e.hom := abelianBaseChangeCompIso_naturality A₀ q φ p
  have het_comp1 : Etale (AbelianScheme.toOverHom (e.hom ≫ φ'_p)).left := by
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
  have het_comp2 : Etale (AbelianScheme.toOverHom (φ_pq ≫ e.hom)).left := by
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
  have h_e_conj := hodgeLineEtaleIso_congr' R g hnat_e
  rw [hodgeLineEtaleIso_comp, hodgeLineEtaleIso_comp] at h_e_conj
  have h_e_hom : (hodgeLineEtaleIso R g φ'_p).hom =
      (hodgeLineEtaleIso R g e.hom).hom ≫ (hodgeLineEtaleIso R g φ_pq).hom ≫
        (hodgeLineEtaleIso R g e.hom).inv := by
    have heq := congrArg (fun k : _ ≅ _ ↦ k.hom ≫ (hodgeLineEtaleIso R g e.hom).inv) h_e_conj
    dsimp only [Iso.trans_hom] at heq
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id] at heq
    exact heq
  have h_loc_p : (hodgeLineEtaleIso R g φ'_p).hom.hom =
      (hodgeLine R (A'.baseChange p) g).obj.globalSectionsSmul (p.appTop (q.appTop r₀)) := by
    have heh := congrArg (·.hom) h_e_hom
    simp only [ObjectProperty.FullSubcategory.comp_hom, h_loc_pq] at heh
    rw [Scheme.Modules.globalSectionsSmul_naturality, ← Category.assoc,
      ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id,
      ObjectProperty.FullSubcategory.id_hom, Category.id_comp] at heh
    rw [heh, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  let gIso' := globalHodgeLinePullbackIso S' A' g R p
  change (gIso'.hom ≫ (hodgeLineEtaleIso R g φ'_p).hom ≫ gIso'.inv).hom = _
  simp only [ObjectProperty.FullSubcategory.comp_hom, h_loc_p]
  rw [Scheme.Modules.globalSectionsSmul_naturality, ← Category.assoc,
    ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id,
    ObjectProperty.FullSubcategory.id_hom, Category.id_comp, InvertibleSheaf.pullback_map]
  simp only [ψ, ObjectProperty.homMk_hom]
  rw [Scheme.Modules.pullback_map_globalSectionsSmul,
    globalSectionsSmul_eqToHom_conj' (InvertibleSheaf.pullback_obj_obj p _)]

private lemma isMonHom_overPullbackId_hom_app {S : Scheme.{0}} (B : AbelianScheme S) :
    let e : (B.baseChange (𝟙 S)).toOver ⟶ B.toOver := (Over.pullbackId).hom.app B.toOver
    IsMonHom e := by
  intro e
  let α := (Over.pullbackId (X := S)).hom
  have : NatTrans.IsMonoidal α := inferInstance
  let _ : GrpObj ((Over.pullback (𝟙 S)).obj B.toOver) := (B.baseChange (𝟙 S)).grpObj
  constructor
  · change (Functor.LaxMonoidal.ε (Over.pullback (𝟙 S)) ≫
        (Over.pullback (𝟙 S)).map η[B.toOver]) ≫ α.app B.toOver = η[B.toOver]
    rw [Category.assoc, α.naturality, ← Category.assoc, NatTrans.IsMonoidal.unit]
    simp
  · change (Functor.LaxMonoidal.μ (Over.pullback (𝟙 S)) B.toOver B.toOver ≫
        (Over.pullback (𝟙 S)).map μ[B.toOver]) ≫ α.app B.toOver =
      (α.app B.toOver ⊗ₘ α.app B.toOver) ≫ μ[B.toOver]
    rw [Category.assoc, α.naturality, ← Category.assoc, NatTrans.IsMonoidal.tensor]
    simp

private def abelianBaseChangeIdIso {S : Scheme.{0}} (B : AbelianScheme S) :
    B.baseChange (𝟙 S) ≅ B :=
  let isoOver : (B.baseChange (𝟙 S)).toOver ≅ B.toOver := (Over.pullbackId).app B.toOver
  haveI : IsMonHom isoOver.hom := isMonHom_overPullbackId_hom_app B
  { hom := AbelianScheme.homMk isoOver.hom (IsMonHom.one_hom isoOver.hom) (IsMonHom.mul_hom isoOver.hom)
    inv := AbelianScheme.homMk isoOver.inv
      (by
        rw [← cancel_mono isoOver.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          IsMonHom.one_hom isoOver.hom])
      (by
        rw [← cancel_mono isoOver.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          Category.assoc, IsMonHom.mul_hom isoOver.hom,
          ← Category.assoc _ (isoOver.hom ⊗ₘ isoOver.hom), tensorHom_comp_tensorHom,
          Iso.inv_hom_id, tensorHom_id, id_whiskerRight, Category.id_comp])
    hom_inv_id := AbelianScheme.toOverHom_injective (by
      rw [AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_id,
        AbelianScheme.toOverHom_homMk _ _ _, AbelianScheme.toOverHom_homMk _ _ _, Iso.hom_inv_id])
    inv_hom_id := AbelianScheme.toOverHom_injective (by
      rw [AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_id,
        AbelianScheme.toOverHom_homMk _ _ _, AbelianScheme.toOverHom_homMk _ _ _, Iso.inv_hom_id]) }

private lemma abelianBaseChangeIdIso_naturality {S : Scheme.{0}} (B : AbelianScheme S)
    (φ : B ⟶ B) :
    let φ₁ : B.baseChange (𝟙 S) ⟶ B.baseChange (𝟙 S) :=
      (AbelianScheme.baseChangeFunctor (𝟙 S)).map φ
    (abelianBaseChangeIdIso B).hom ≫ φ = φ₁ ≫ (abelianBaseChangeIdIso B).hom := by
  intro φ₁
  apply AbelianScheme.toOverHom_injective
  rw [AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_comp]
  dsimp only [abelianBaseChangeIdIso]
  rw [AbelianScheme.toOverHom_homMk _ _ _]
  exact ((Over.pullbackId).hom.naturality (AbelianScheme.toOverHom φ)).symm

lemma hodgeLineEtaleIso_eq_globalSectionsSmul_of_spec (R : Type) [CommRing R]
    {B : AbelianScheme (Spec (.of R))} (g : ℕ) [SmoothOfRelativeDimension g B.toOver.hom]
    (φ : B ⟶ B) [Etale (AbelianScheme.toOverHom φ).left]
    (r : Γ(Spec (.of R), ⊤))
    (hact : (hodgeIso_of_etaleIsog (Spec (.of R)) g φ).hom.hom =
      (globalHodgeLine (Spec (.of R)) B g).obj.globalSectionsSmul r) :
    (hodgeLineEtaleIso R g φ).hom.hom =
      (hodgeLine R B g).obj.globalSectionsSmul r := by
  have := smooth_baseChange B g (𝟙 (Spec (.of R)))
  let φ₁ : B.baseChange (𝟙 (Spec (.of R))) ⟶ B.baseChange (𝟙 (Spec (.of R))) :=
    (AbelianScheme.baseChangeFunctor (𝟙 (Spec (.of R)))).map φ
  have : Etale (AbelianScheme.toOverHom φ₁).left := etale_baseChangeFunctor_map φ (𝟙 _)
  let e := abelianBaseChangeIdIso B
  have : Etale (AbelianScheme.toOverHom e.hom).left := isIso_toOverHom_of_isIso e.hom
  have : Etale (AbelianScheme.toOverHom e.inv).left := isIso_toOverHom_of_isIso e.inv
  have hact_hom : (hodgeIso_of_etaleIsog (Spec (.of R)) g φ).hom =
      ObjectProperty.homMk ((globalHodgeLine (Spec (.of R)) B g).obj.globalSectionsSmul r) := by
    apply ObjectProperty.hom_ext; exact hact
  have hpb := congrArg (fun k ↦ ((InvertibleSheaf.pullback (𝟙 (Spec (.of R)))).map k).hom) hact_hom
  rw [hodgeIso_of_etaleIsog_pullback_spec] at hpb
  let gIso := globalHodgeLinePullbackIso (Spec (.of R)) B g R (𝟙 (Spec (.of R)))
  change (gIso.hom ≫ (hodgeLineEtaleIso R g φ₁).hom ≫ gIso.inv).hom =
    ((InvertibleSheaf.pullback (𝟙 (Spec (.of R)))).map
      (ObjectProperty.homMk ((globalHodgeLine (Spec (.of R)) B g).obj.globalSectionsSmul r))).hom at hpb
  rw [InvertibleSheaf.pullback_map] at hpb
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom] at hpb
  rw [Scheme.Modules.pullback_map_globalSectionsSmul,
    globalSectionsSmul_eqToHom_conj' (InvertibleSheaf.pullback_obj_obj (𝟙 _) _)] at hpb
  have hpb' := congrArg (fun k ↦ gIso.inv.hom ≫ k ≫ gIso.hom.hom) hpb
  simp only [Category.assoc] at hpb'
  rw [← Category.assoc _ gIso.hom.hom, ← ObjectProperty.FullSubcategory.comp_hom,
    Iso.inv_hom_id, ObjectProperty.FullSubcategory.id_hom, Category.id_comp,
    Category.comp_id, Scheme.Modules.globalSectionsSmul_naturality,
    ← Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id,
    ObjectProperty.FullSubcategory.id_hom, Category.id_comp] at hpb'
  have hnat : e.hom ≫ φ = φ₁ ≫ e.hom := abelianBaseChangeIdIso_naturality B φ
  have het_comp1 : Etale (AbelianScheme.toOverHom (e.hom ≫ φ)).left := by
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
  have het_comp2 : Etale (AbelianScheme.toOverHom (φ₁ ≫ e.hom)).left := by
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
  have h_e_conj := hodgeLineEtaleIso_congr' R g hnat
  rw [hodgeLineEtaleIso_comp, hodgeLineEtaleIso_comp] at h_e_conj
  have h_e_hom : (hodgeLineEtaleIso R g φ).hom =
      (hodgeLineEtaleIso R g e.hom).hom ≫ (hodgeLineEtaleIso R g φ₁).hom ≫
        (hodgeLineEtaleIso R g e.hom).inv := by
    have heq := congrArg (fun k : _ ≅ _ ↦ k.hom ≫ (hodgeLineEtaleIso R g e.hom).inv) h_e_conj
    dsimp only [Iso.trans_hom] at heq
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id] at heq
    exact heq
  have heh := congrArg (·.hom) h_e_hom
  simp only [ObjectProperty.FullSubcategory.comp_hom, hpb'] at heh
  rw [Scheme.Hom.id_appTop] at heh
  dsimp at heh
  rw [Scheme.Modules.globalSectionsSmul_naturality, ← Category.assoc,
    ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id,
    ObjectProperty.FullSubcategory.id_hom, Category.id_comp] at heh
  exact heh

end BaseChangeScalar

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
