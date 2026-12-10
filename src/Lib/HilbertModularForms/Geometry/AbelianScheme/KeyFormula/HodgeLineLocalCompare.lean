module

public import Lib.HilbertModularForms.Geometry.Engine.HodgeBundlePullbackCoh
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Hodge Line Comparison for Iterated Base Change

For an abelian scheme `A` over `S`, a morphism `f : S' ⟶ S` and an affine point
`u : Spec R ⟶ S'`, the abelian schemes `(A.baseChange f).baseChange u` and
`A.baseChange (u ≫ f)` over `Spec R` are canonically isomorphic. This file constructs the induced
isomorphism of Hodge lines `qcohHodgeBaseChangeIso` in `Descent.qcohPseudofunctor` and proves its
naturality `qcohHodgeBaseChangeIso_natural` with respect to the pullback coherence isomorphisms
`qcohHodgePullIso` of `A` and of `A.baseChange f`.

The key tool is `qcohHodgeMapIso`, the quasi-coherent version of `hodgeLineMapIso` for an arbitrary
cartesian square of abelian schemes over a morphism of affine bases, with its composition law
`qcohHodgeMapIso_comp`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

local macro "𝐅" : term => `(Descent.qcohPseudofunctor.{0})

section Pseudofunctor

variable {C : Type*} [Category C] (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)

private lemma mapComp'_comp_id_app {X₁ X₂ : C} (p : X₂ ⟶ X₁) (E : F.obj ⟨Opposite.op X₁⟩)
    (hp : p.op.toLoc ≫ (𝟙 X₂).op.toLoc = p.op.toLoc) :
    (F.mapComp' p.op.toLoc (𝟙 X₂).op.toLoc p.op.toLoc hp).hom.toNatTrans.app E =
      (F.mapId ⟨Opposite.op X₂⟩).inv.toNatTrans.app ((F.map p.op.toLoc).toFunctor.obj E) := by
  simpa [Functor.comp_obj] using F.mapComp'_comp_id_hom_app p.op.toLoc E

private lemma mapComp'_id_comp_app {X₁ X₂ : C} (p : X₂ ⟶ X₁) (E : F.obj ⟨Opposite.op X₁⟩)
    (hp : (𝟙 X₁).op.toLoc ≫ p.op.toLoc = p.op.toLoc) :
    (F.mapComp' (𝟙 X₁).op.toLoc p.op.toLoc p.op.toLoc hp).hom.toNatTrans.app E =
      (F.map p.op.toLoc).toFunctor.map ((F.mapId ⟨Opposite.op X₁⟩).inv.toNatTrans.app E) := by
  simpa [Functor.comp_obj] using F.mapComp'_id_comp_hom_app p.op.toLoc E

private lemma mapId_inv_naturality {X : C} {M M' : F.obj ⟨Opposite.op X⟩} (a : M ⟶ M') :
    (F.mapId ⟨Opposite.op X⟩).inv.toNatTrans.app M ≫ (F.map (𝟙 X).op.toLoc).toFunctor.map a =
      a ≫ (F.mapId ⟨Opposite.op X⟩).inv.toNatTrans.app M' := by
  simpa [Cat.Hom.toNatIso_inv, Functor.id_map] using
    ((Cat.Hom.toNatIso (F.mapId ⟨Opposite.op X⟩)).inv.naturality a).symm

end Pseudofunctor

section MapIso

/-- The Hodge line of an abelian scheme over `Spec R` as an object of `qcohPseudofunctor`. -/
abbrev qcohHodge {R : CommRingCat.{0}} (A : AbelianScheme (Spec R)) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] : 𝐅.obj ⟨Opposite.op (Spec R)⟩ :=
  (InvertibleSheaf.toQuasicoherent (Spec R)).obj (hodgeLine R A g)

lemma qcohHodgeMap_obj_eq {R S : CommRingCat.{0}} (A : AbelianScheme (Spec R)) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (φ : Spec S ⟶ Spec R) :
    (((𝐅.map φ.op.toLoc).toFunctor.obj (qcohHodge A g) : QuasicoherentSheaf (Spec S)).obj) =
      ((InvertibleSheaf.pullback φ).obj (hodgeLine R A g)).obj :=
  (Descent.qcohPseudofunctor_map_toFunctor_obj_obj φ.op.toLoc (qcohHodge A g)).trans
    (InvertibleSheaf.pullback_obj_obj φ (hodgeLine R A g)).symm

/-- Quasi-coherent version of `hodgeLineMapIso`: a cartesian square of abelian schemes over
`φ : Spec S ⟶ Spec R` compatible with zero sections identifies `φ^* ω_A` with `ω_B`. -/
def qcohHodgeMapIso {R S : CommRingCat.{0}} {A : AbelianScheme (Spec R)}
    {B : AbelianScheme (Spec S)} (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    [SmoothOfRelativeDimension g B.toOver.hom] (φ : Spec S ⟶ Spec R)
    (p : B.toScheme ⟶ A.toScheme) (H : IsPullback p B.toOver.hom A.toOver.hom φ)
    (hz : B.zeroSection ≫ p = φ ≫ A.zeroSection) :
    (𝐅.map φ.op.toLoc).toFunctor.obj (qcohHodge A g) ≅ qcohHodge B g :=
  ObjectProperty.isoMk _ (eqToIso (qcohHodgeMap_obj_eq A g φ)) ≪≫
    (InvertibleSheaf.toQuasicoherent (Spec S)).mapIso (hodgeLineMapIso g φ p H hz)

lemma qcohHodgePullIso_eq_mapIso {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] {R₁ R₂ : CommRingCat.{0}}
    (p₁ : Spec R₁ ⟶ S) (p₂ : Spec R₂ ⟶ S) (φ : Spec R₂ ⟶ Spec R₁) (hφ : φ ≫ p₁ = p₂) :
    haveI := smooth_baseChange A g p₁
    haveI := smooth_baseChange A g p₂
    qcohHodgePullIso A g p₁ p₂ φ hφ =
      qcohHodgeMapIso g φ (baseChangeLift A p₁ p₂ φ hφ) (isPullback_baseChangeLift A p₁ p₂ φ hφ)
        (zeroSection_baseChangeLift A p₁ p₂ φ hφ) :=
  rfl

lemma qcohHodgeMapIso_comp {R S₁ S₂ : CommRingCat.{0}} {A : AbelianScheme (Spec R)}
    {B₁ : AbelianScheme (Spec S₁)} {B₂ : AbelianScheme (Spec S₂)} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B₁.toOver.hom]
    [SmoothOfRelativeDimension g B₂.toOver.hom]
    (φ : Spec S₁ ⟶ Spec R) (ψ : Spec S₂ ⟶ Spec S₁) (χ : Spec S₂ ⟶ Spec R) (hχ : ψ ≫ φ = χ)
    (p₁ : B₁.toScheme ⟶ A.toScheme) (p₂ : B₂.toScheme ⟶ B₁.toScheme)
    (p₁₂ : B₂.toScheme ⟶ A.toScheme) (hp : p₂ ≫ p₁ = p₁₂)
    (H₁ : IsPullback p₁ B₁.toOver.hom A.toOver.hom φ)
    (H₂ : IsPullback p₂ B₂.toOver.hom B₁.toOver.hom ψ)
    (H₁₂ : IsPullback p₁₂ B₂.toOver.hom A.toOver.hom χ)
    (hz₁ : B₁.zeroSection ≫ p₁ = φ ≫ A.zeroSection)
    (hz₂ : B₂.zeroSection ≫ p₂ = ψ ≫ B₁.zeroSection)
    (hz₁₂ : B₂.zeroSection ≫ p₁₂ = χ ≫ A.zeroSection) :
    (qcohHodgeMapIso g χ p₁₂ H₁₂ hz₁₂).hom =
      (𝐅.mapComp' φ.op.toLoc ψ.op.toLoc χ.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hχ])).hom.toNatTrans.app (qcohHodge A g) ≫
      (𝐅.map ψ.op.toLoc).toFunctor.map (qcohHodgeMapIso g φ p₁ H₁ hz₁).hom ≫
      (qcohHodgeMapIso g ψ p₂ H₂ hz₂).hom := by
  subst hχ hp
  exact ObjectProperty.hom_ext _
    (qcohPullIso_comp_modules φ ψ (hodgeLine R A g) (hodgeLine S₁ B₁ g) (hodgeLine S₂ B₂ g)
      (hodgeLineMapIso g φ p₁ H₁ hz₁) (hodgeLineMapIso g ψ p₂ H₂ hz₂)
      (hodgeLineMapIso g (ψ ≫ φ) (p₂ ≫ p₁) H₁₂ hz₁₂)
      (hodgeLineMapIso_comp g φ ψ p₁ p₂ H₁ H₂ H₁₂ hz₁ hz₂ hz₁₂)
      (qcohHodgeMap_obj_eq A g (ψ ≫ φ)) (qcohHodgeMap_obj_eq A g φ) (qcohHodgeMap_obj_eq B₁ g ψ))

/-- The isomorphism of Hodge lines induced by an isomorphism of abelian schemes over the same
affine base (encoded as a cartesian square over the identity). -/
def qcohHodgeIdIso {R : CommRingCat.{0}} {A B : AbelianScheme (Spec R)} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (θ : B.toScheme ⟶ A.toScheme) (H : IsPullback θ B.toOver.hom A.toOver.hom (𝟙 (Spec R)))
    (hz : B.zeroSection ≫ θ = 𝟙 (Spec R) ≫ A.zeroSection) :
    qcohHodge A g ≅ qcohHodge B g :=
  ((Cat.Hom.toNatIso (𝐅.mapId ⟨Opposite.op (Spec R)⟩)).app (qcohHodge A g)).symm ≪≫
    qcohHodgeMapIso g (𝟙 (Spec R)) θ H hz

lemma qcohHodgeIdIso_hom {R : CommRingCat.{0}} {A B : AbelianScheme (Spec R)} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (θ : B.toScheme ⟶ A.toScheme) (H : IsPullback θ B.toOver.hom A.toOver.hom (𝟙 (Spec R)))
    (hz : B.zeroSection ≫ θ = 𝟙 (Spec R) ≫ A.zeroSection) :
    (qcohHodgeIdIso g θ H hz).hom =
      (𝐅.mapId ⟨Opposite.op (Spec R)⟩).inv.toNatTrans.app (qcohHodge A g) ≫
        (qcohHodgeMapIso g (𝟙 (Spec R)) θ H hz).hom :=
  rfl

/-- Precomposing the top arrow of a cartesian square with an isomorphism `θ` of abelian schemes
over the source base changes `qcohHodgeMapIso` by `qcohHodgeIdIso θ`. -/
lemma qcohHodgeMapIso_idIso_comp {R S : CommRingCat.{0}} {A : AbelianScheme (Spec R)}
    {B B' : AbelianScheme (Spec S)} (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    [SmoothOfRelativeDimension g B.toOver.hom] [SmoothOfRelativeDimension g B'.toOver.hom]
    (φ : Spec S ⟶ Spec R) (p : B.toScheme ⟶ A.toScheme) (θ : B'.toScheme ⟶ B.toScheme)
    (q : B'.toScheme ⟶ A.toScheme) (hq : θ ≫ p = q)
    (H : IsPullback p B.toOver.hom A.toOver.hom φ) (hz : B.zeroSection ≫ p = φ ≫ A.zeroSection)
    (Hθ : IsPullback θ B'.toOver.hom B.toOver.hom (𝟙 (Spec S)))
    (hzθ : B'.zeroSection ≫ θ = 𝟙 (Spec S) ≫ B.zeroSection)
    (Hq : IsPullback q B'.toOver.hom A.toOver.hom φ)
    (hzq : B'.zeroSection ≫ q = φ ≫ A.zeroSection) :
    (qcohHodgeMapIso g φ q Hq hzq).hom =
      (qcohHodgeMapIso g φ p H hz).hom ≫ (qcohHodgeIdIso g θ Hθ hzθ).hom := by
  have h1 := qcohHodgeMapIso_comp g φ (𝟙 (Spec S)) φ (Category.id_comp φ) p θ q hq H Hθ Hq
    hz hzθ hzq
  have h2 := mapComp'_comp_id_app 𝐅 φ (qcohHodge A g)
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, Category.id_comp])
  have h3 := mapId_inv_naturality 𝐅 (qcohHodgeMapIso g φ p H hz).hom
  rw [h1, h2, qcohHodgeIdIso_hom]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3).trans (Category.assoc _ _ _))

/-- Postcomposing the top arrow of a cartesian square with an isomorphism `θ` of abelian schemes
over the target base changes `qcohHodgeMapIso` by the pullback of `qcohHodgeIdIso θ`. -/
lemma qcohHodgeMapIso_comp_idIso {R S : CommRingCat.{0}} {A A' : AbelianScheme (Spec R)}
    {B : AbelianScheme (Spec S)} (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    [SmoothOfRelativeDimension g A'.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (φ : Spec S ⟶ Spec R) (θ : A'.toScheme ⟶ A.toScheme) (p : B.toScheme ⟶ A'.toScheme)
    (q : B.toScheme ⟶ A.toScheme) (hq : p ≫ θ = q)
    (Hθ : IsPullback θ A'.toOver.hom A.toOver.hom (𝟙 (Spec R)))
    (hzθ : A'.zeroSection ≫ θ = 𝟙 (Spec R) ≫ A.zeroSection)
    (H : IsPullback p B.toOver.hom A'.toOver.hom φ) (hz : B.zeroSection ≫ p = φ ≫ A'.zeroSection)
    (Hq : IsPullback q B.toOver.hom A.toOver.hom φ)
    (hzq : B.zeroSection ≫ q = φ ≫ A.zeroSection) :
    (qcohHodgeMapIso g φ q Hq hzq).hom =
      (𝐅.map φ.op.toLoc).toFunctor.map (qcohHodgeIdIso g θ Hθ hzθ).hom ≫
        (qcohHodgeMapIso g φ p H hz).hom := by
  have h1 := qcohHodgeMapIso_comp g (𝟙 (Spec R)) φ φ (Category.comp_id φ) θ p q hq Hθ H Hq
    hzθ hz hzq
  have h2 := mapComp'_id_comp_app 𝐅 φ (qcohHodge A g)
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, Category.comp_id])
  rw [h1, h2, qcohHodgeIdIso_hom]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Functor.map_comp _ _ _).symm)

end MapIso

section PullbackLemmas

variable {C : Type*} [Category C] [HasPullbacks C] {X S S' T T' : C} (a : X ⟶ S) (f : S' ⟶ S)
  (u : T ⟶ S') (v : T' ⟶ T)

private lemma pullback_lift_comp_lift_comm
    (h₁ : pullback.fst (pullback.snd a f) (v ≫ u) ≫ pullback.snd a f =
      (pullback.snd (pullback.snd a f) (v ≫ u) ≫ v) ≫ u)
    (h₂ : (pullback.fst (pullback.snd a f) u ≫ pullback.fst a f) ≫ a =
      pullback.snd (pullback.snd a f) u ≫ u ≫ f)
    (h₃ : (pullback.fst (pullback.snd a f) (v ≫ u) ≫ pullback.fst a f) ≫ a =
      pullback.snd (pullback.snd a f) (v ≫ u) ≫ (v ≫ u) ≫ f)
    (h₄ : pullback.fst a ((v ≫ u) ≫ f) ≫ a = (pullback.snd a ((v ≫ u) ≫ f) ≫ v) ≫ u ≫ f) :
    pullback.lift (pullback.fst (pullback.snd a f) (v ≫ u))
        (pullback.snd (pullback.snd a f) (v ≫ u) ≫ v) h₁ ≫
      pullback.lift (pullback.fst (pullback.snd a f) u ≫ pullback.fst a f)
        (pullback.snd (pullback.snd a f) u) h₂ =
    pullback.lift (pullback.fst (pullback.snd a f) (v ≫ u) ≫ pullback.fst a f)
        (pullback.snd (pullback.snd a f) (v ≫ u)) h₃ ≫
      pullback.lift (pullback.fst a ((v ≫ u) ≫ f)) (pullback.snd a ((v ≫ u) ≫ f) ≫ v) h₄ := by
  refine pullback.hom_ext ?_ ?_ <;> simp

private lemma pullback_lift_comp_lift_zero (z : S ⟶ X) (z' : S' ⟶ pullback a f)
    (hz : z' ≫ pullback.fst a f = f ≫ z)
    (h₁ : (u ≫ z') ≫ pullback.snd a f = 𝟙 T ≫ u)
    (h₂ : (pullback.fst (pullback.snd a f) u ≫ pullback.fst a f) ≫ a =
      pullback.snd (pullback.snd a f) u ≫ u ≫ f)
    (h₃ : ((u ≫ f) ≫ z) ≫ a = 𝟙 T ≫ u ≫ f) :
    pullback.lift (u ≫ z') (𝟙 T) h₁ ≫
      pullback.lift (pullback.fst (pullback.snd a f) u ≫ pullback.fst a f)
        (pullback.snd (pullback.snd a f) u) h₂ =
    pullback.lift ((u ≫ f) ≫ z) (𝟙 T) h₃ := by
  refine pullback.hom_ext ?_ ?_ <;> simp [hz]

end PullbackLemmas

section BaseChangeComp

variable {S S' T : Scheme.{0}} (A : AbelianScheme S) (f : S' ⟶ S) (u : T ⟶ S')

/-- The canonical comparison `(A ×_S S') ×_{S'} T ⟶ A ×_S T`. -/
def baseChangeCompHom :
    ((A.baseChange f).baseChange u).toScheme ⟶ (A.baseChange (u ≫ f)).toScheme :=
  show pullback (pullback.snd A.toOver.hom f) u ⟶ pullback A.toOver.hom (u ≫ f) from
    pullback.lift (pullback.fst (pullback.snd A.toOver.hom f) u ≫ pullback.fst A.toOver.hom f)
      (pullback.snd (pullback.snd A.toOver.hom f) u)
      (by rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
        Category.assoc])

lemma baseChangeCompHom_fst :
    (baseChangeCompHom A f u : pullback (pullback.snd A.toOver.hom f) u ⟶
        pullback A.toOver.hom (u ≫ f)) ≫ pullback.fst A.toOver.hom (u ≫ f) =
      pullback.fst (pullback.snd A.toOver.hom f) u ≫ pullback.fst A.toOver.hom f :=
  pullback.lift_fst _ _ _

lemma isPullback_baseChangeCompHom :
    IsPullback (baseChangeCompHom A f u) ((A.baseChange f).baseChange u).toOver.hom
      (A.baseChange (u ≫ f)).toOver.hom (𝟙 T) := by
  have hp : IsPullback
      (pullback.fst (pullback.snd A.toOver.hom f) u ≫ pullback.fst A.toOver.hom f)
      (pullback.snd (pullback.snd A.toOver.hom f) u) A.toOver.hom (u ≫ f) :=
    (IsPullback.of_hasPullback (pullback.snd A.toOver.hom f) u).paste_horiz
      (IsPullback.of_hasPullback A.toOver.hom f)
  have hp' : IsPullback
      ((baseChangeCompHom A f u : pullback (pullback.snd A.toOver.hom f) u ⟶
        pullback A.toOver.hom (u ≫ f)) ≫ pullback.fst A.toOver.hom (u ≫ f))
      (pullback.snd (pullback.snd A.toOver.hom f) u) A.toOver.hom (𝟙 T ≫ u ≫ f) := by
    rw [Category.id_comp, baseChangeCompHom_fst]; exact hp
  exact IsPullback.of_right hp' (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback A.toOver.hom (u ≫ f))

lemma zeroSection_baseChangeCompHom :
    ((A.baseChange f).baseChange u).zeroSection ≫ baseChangeCompHom A f u =
      𝟙 T ≫ (A.baseChange (u ≫ f)).zeroSection := by
  have h0 : ((A.baseChange f).zeroSection : S' ⟶ pullback A.toOver.hom f) ≫
      pullback.fst A.toOver.hom f = f ≫ A.zeroSection := by
    rw [A.zeroSection_baseChange f]; exact pullback.lift_fst _ _ _
  rw [(A.baseChange f).zeroSection_baseChange u, A.zeroSection_baseChange (u ≫ f)]
  exact (pullback_lift_comp_lift_zero A.toOver.hom f u A.zeroSection
    (A.baseChange f).zeroSection h0 _ _ _).trans (Category.id_comp _).symm

lemma baseChangeLift_baseChangeCompHom {T' : Scheme.{0}} (x : T' ⟶ S') (v : T' ⟶ T)
    (hx : v ≫ u = x) :
    baseChangeLift (A.baseChange f) u x v hx ≫ baseChangeCompHom A f u =
      baseChangeCompHom A f x ≫
        baseChangeLift A (u ≫ f) (x ≫ f) v (by rw [← hx, Category.assoc]) := by
  subst hx
  exact pullback_lift_comp_lift_comm A.toOver.hom f u v _ _ _ _

end BaseChangeComp

section Natural

variable {S S' : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
  [SmoothOfRelativeDimension g A.toOver.hom] (f : S' ⟶ S)
  [SmoothOfRelativeDimension g (A.baseChange f).toOver.hom]

/-- The canonical isomorphism of Hodge lines `ω_{A ×_S Spec R} ≅ ω_{(A ×_S S') ×_{S'} Spec R}` for
an affine point `u : Spec R ⟶ S'`. -/
def qcohHodgeBaseChangeIso {R : CommRingCat.{0}} (u : Spec R ⟶ S') :
    qcohHodgeObj A g (u ≫ f) ≅ qcohHodgeObj (A.baseChange f) g u :=
  haveI := smooth_baseChange A g (u ≫ f)
  haveI := smooth_baseChange (A.baseChange f) g u
  qcohHodgeIdIso g (baseChangeCompHom A f u) (isPullback_baseChangeCompHom A f u)
    (zeroSection_baseChangeCompHom A f u)

/-- Naturality of `qcohHodgeBaseChangeIso` with respect to the pullback coherence isomorphisms. -/
lemma qcohHodgeBaseChangeIso_natural {R R' : CommRingCat.{0}} (u : Spec R ⟶ S')
    (x : Spec R' ⟶ S') (v : Spec R' ⟶ Spec R) (hx : v ≫ u = x) :
    (𝐅.map v.op.toLoc).toFunctor.map (qcohHodgeBaseChangeIso A g f u).hom ≫
        (qcohHodgePullIso (A.baseChange f) g u x v hx).hom =
      (qcohHodgePullIso A g (u ≫ f) (x ≫ f) v (by rw [← hx, Category.assoc])).hom ≫
        (qcohHodgeBaseChangeIso A g f x).hom := by
  have := smooth_baseChange A g (u ≫ f)
  have := smooth_baseChange A g (x ≫ f)
  have := smooth_baseChange (A.baseChange f) g u
  have := smooth_baseChange (A.baseChange f) g x
  have hxf : v ≫ u ≫ f = x ≫ f := by rw [← hx, Category.assoc]
  have hq := baseChangeLift_baseChangeCompHom A f u x v hx
  have Hq : IsPullback (baseChangeLift (A.baseChange f) u x v hx ≫ baseChangeCompHom A f u)
      ((A.baseChange f).baseChange x).toOver.hom (A.baseChange (u ≫ f)).toOver.hom v := by
    have := (isPullback_baseChangeLift (A.baseChange f) u x v hx).paste_horiz
      (isPullback_baseChangeCompHom A f u)
    rwa [Category.comp_id] at this
  have hzq : ((A.baseChange f).baseChange x).zeroSection ≫
      (baseChangeLift (A.baseChange f) u x v hx ≫ baseChangeCompHom A f u) =
      v ≫ (A.baseChange (u ≫ f)).zeroSection := by
    rw [← Category.assoc, zeroSection_baseChangeLift, Category.assoc,
      zeroSection_baseChangeCompHom, Category.id_comp]
  have hL := qcohHodgeMapIso_comp_idIso g v (baseChangeCompHom A f u)
    (baseChangeLift (A.baseChange f) u x v hx) _ rfl (isPullback_baseChangeCompHom A f u)
    (zeroSection_baseChangeCompHom A f u) (isPullback_baseChangeLift (A.baseChange f) u x v hx)
    (zeroSection_baseChangeLift (A.baseChange f) u x v hx) Hq hzq
  have hR := qcohHodgeMapIso_idIso_comp g v (baseChangeLift A (u ≫ f) (x ≫ f) v hxf)
    (baseChangeCompHom A f x) _ hq.symm (isPullback_baseChangeLift A (u ≫ f) (x ≫ f) v hxf)
    (zeroSection_baseChangeLift A (u ≫ f) (x ≫ f) v hxf) (isPullback_baseChangeCompHom A f x)
    (zeroSection_baseChangeCompHom A f x) Hq hzq
  exact hL.symm.trans hR

end Natural

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
