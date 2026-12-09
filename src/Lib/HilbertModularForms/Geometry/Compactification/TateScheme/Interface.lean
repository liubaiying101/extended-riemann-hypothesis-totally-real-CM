module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FormalPunctured
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.PowDescent
import Mathlib.Tactic.TypeStar

/-!
# Formal Tate Trivialisations of a Line Bundle at a Cusp

`TateFormalHodgeTriv ω T I` packages what the constant-term and completed-stalk constructions need
at one cusp:

* a morphism `ι : U_formal ⟶ X` from the formal punctured spectrum `U_formal = Spec T \ V(I)`, and
* a trivialisation `triv : ι^* ω ≅ trivial`.

From these data we get:

* `trivPow k : ι^*(ω^{⊗k}) ≅ trivial`,
* the formal `q`-expansion `tateQExp k V hV : Γ(ω^{⊗k}, V) →+ T` of sections over any open
  `V ⊇ ι(U_formal)`, defined by pullback, `trivPow k`, and Hartogs `Γ(U_formal, 𝒪) ≃+* T`,
* `tateQExp_smul`: `tateQExp` is semilinear over `ι^* : Γ(X, V) →+* T`, and
* the normalisation predicate `IsNormalisedBy`: agreement with a reference `q`-expansion family,
  typically the complex Fourier expansion normalised by `(2πi)^{gk} N(𝔞)^{-k}` supplied by the
  analytic chart comparison.

`ofGenerator` and `ofPowGenerator` construct `TateFormalHodgeTriv` from trivialising sections.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section MonoidalPow

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]

/-- A monoidal functor commutes with tensor powers: `F (X^{⊗n}) ≅ (F X)^{⊗n}`. -/
def mapTensorPowIso (F : C ⥤ D) [F.Monoidal] (X : C) :
    (n : ℕ) → F.obj (TauCeti.tensorPow X n) ≅ TauCeti.tensorPow (F.obj X) n
  | 0 => eqToIso (congrArg F.obj (TauCeti.tensorPow_zero X)) ≪≫
      (Functor.Monoidal.εIso F).symm ≪≫ eqToIso (TauCeti.tensorPow_zero (F.obj X)).symm
  | n + 1 => eqToIso (congrArg F.obj (TauCeti.tensorPow_succ X n)) ≪≫
      (Functor.Monoidal.μIso F X (TauCeti.tensorPow X n)).symm ≪≫
      (Iso.refl (F.obj X) ⊗ᵢ mapTensorPowIso F X n) ≪≫
      eqToIso (TauCeti.tensorPow_succ (F.obj X) n).symm

end MonoidalPow

section Sections

variable {Y : Scheme.{0}}

/-- An isomorphism of `𝒪`-modules induces a `Γ(Y, U)`-linear equivalence on sections over `U`. -/
def appLinearEquiv {M N : Y.Modules} (φ : M ≅ N) (U : Y.Opens) :
    Γ(M, U) ≃ₗ[Γ(Y, U)] Γ(N, U) where
  toFun := φ.hom.app U
  invFun := φ.inv.app U
  map_add' := map_add _
  map_smul' := Scheme.Modules.Hom.app_smul _
  left_inv x := by
    change (φ.hom ≫ φ.inv).app U x = x
    rw [φ.hom_inv_id, Scheme.Modules.Hom.id_app]
    rfl
  right_inv x := by
    change (φ.inv ≫ φ.hom).app U x = x
    rw [φ.inv_hom_id, Scheme.Modules.Hom.id_app]
    rfl

/-- Sections of a line bundle with a chosen trivialisation are functions:
`Γ(L, U) ≃ₗ Γ(Y, U)`. -/
def sectionsEquivOfTriv {L : AlgebraicGeometry.InvertibleSheaf Y}
    (e : L ≅ AlgebraicGeometry.InvertibleSheaf.trivial Y) (U : Y.Opens) :
    Γ(L.obj, U) ≃ₗ[Γ(Y, U)] Γ(Y, U) :=
  appLinearEquiv ((ObjectProperty.ι _).mapIso e ≪≫
    AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit Y) U

theorem sectionsEquivOfTriv_smul {L : AlgebraicGeometry.InvertibleSheaf Y}
    (e : L ≅ AlgebraicGeometry.InvertibleSheaf.trivial Y) (U : Y.Opens) (a : Γ(Y, U))
    (x : Γ(L.obj, U)) :
    sectionsEquivOfTriv e U (a • x) = a * sectionsEquivOfTriv e U x :=
  (sectionsEquivOfTriv e U).map_smul a x

end Sections

/-- **Formal Tate trivialisation of a line bundle `ω` at a cusp:** a morphism from the formal
punctured spectrum `U_formal = Spec T \ V(I)` and a trivialisation of the pullback of `ω`. -/
structure TateFormalHodgeTriv {X : Scheme.{0}} (ω : AlgebraicGeometry.InvertibleSheaf X)
    (T : Type) [CommRing T] (I : Ideal T) where
  /-- The formal punctured neighbourhood of the cusp, mapped to `X`. -/
  ι : (formalPunctured T I).toScheme ⟶ X
  /-- The trivialisation of `ι^* ω`, e.g. the canonical `dlog` frame. -/
  triv : (AlgebraicGeometry.InvertibleSheaf.pullback ι).obj ω ≅
    AlgebraicGeometry.InvertibleSheaf.trivial _

namespace TateFormalHodgeTriv

variable {X : Scheme.{0}} {ω : AlgebraicGeometry.InvertibleSheaf X} {T : Type} [CommRing T]
  {I : Ideal T}

/-- A formal Tate trivialisation from a nowhere-vanishing section of `ι^* ω`. -/
def ofGenerator (ι : (formalPunctured T I).toScheme ⟶ X)
    (σ : Γ(((AlgebraicGeometry.InvertibleSheaf.pullback ι).obj ω).obj, ⊤))
    (hσ : ((AlgebraicGeometry.InvertibleSheaf.pullback ι).obj ω).obj.nonvanishingLocus σ = ⊤) :
    TateFormalHodgeTriv ω T I where
  ι := ι
  triv := InvertibleSheaf.isoTrivialOfGenerator _ σ hσ

/-- A formal Tate trivialisation from a section `σ` of `ι^* ω` whose `N`-th power is a unit with
respect to a given trivialisation of `(ι^* ω)^{⊗N}` (`N > 0`): weight-one descent. -/
def ofPowGenerator (ι : (formalPunctured T I).toScheme ⟶ X) {N : ℕ} (hN : 0 < N)
    (e : TauCeti.tensorPow ((AlgebraicGeometry.InvertibleSheaf.pullback ι).obj ω).obj N ≅
      (𝟙_ (formalPunctured T I).toScheme.Modules : (formalPunctured T I).toScheme.Modules))
    (σ : Γ(((AlgebraicGeometry.InvertibleSheaf.pullback ι).obj ω).obj, ⊤))
    (hu : IsUnit (show Γ((formalPunctured T I).toScheme, ⊤) from
      Scheme.Modules.Hom.app e.hom ⊤ (Scheme.Modules.tensorPowSection σ N))) :
    TateFormalHodgeTriv ω T I where
  ι := ι
  triv := InvertibleSheaf.isoTrivialOfPowGenerator _ hN e σ hu

/-- Transport along an isomorphism of line bundles `ω ≅ ω'` (e.g. a linearisation). -/
def transport {ω' : AlgebraicGeometry.InvertibleSheaf X} (D : TateFormalHodgeTriv ω T I)
    (ψ : ω ≅ ω') : TateFormalHodgeTriv ω' T I where
  ι := D.ι
  triv := (AlgebraicGeometry.InvertibleSheaf.pullback D.ι).mapIso ψ.symm ≪≫ D.triv

variable (D : TateFormalHodgeTriv ω T I)

/-- The induced trivialisation of `ι^*(ω^{⊗k})`. -/
def trivPow (k : ℕ) :
    (AlgebraicGeometry.InvertibleSheaf.pullback D.ι).obj (TauCeti.tensorPow ω k) ≅
      AlgebraicGeometry.InvertibleSheaf.trivial _ :=
  mapTensorPowIso (AlgebraicGeometry.InvertibleSheaf.pullback D.ι) ω k ≪≫
    TauCeti.tensorPowMapIso D.triv k ≪≫
    AlgebraicGeometry.InvertibleSheaf.tensorPowTrivialIso _ k

/-- Pullback of functions along `ι`, landing in `Γ(U_formal, ⊤)`. -/
def pullbackFun (V : X.Opens) (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) :
    Γ(X, V) →+* Γ((formalPunctured T I).toScheme, ⊤) :=
  (D.ι.appLE V ⊤ hV).hom

/-- Pullback of sections of `ω^{⊗k}` along `ι`, read in the trivialisation `trivPow k`, as
functions on `U_formal`. -/
def trivSections (k : ℕ) (V : X.Opens) (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) :
    Γ((TauCeti.tensorPow ω k).obj, V) →+ Γ((formalPunctured T I).toScheme, ⊤) :=
  (sectionsEquivOfTriv (D.trivPow k) ⊤).toLinearMap.toAddMonoidHom.comp
    ((Scheme.Modules.Hom.app
        (eqToHom (AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj D.ι
          (TauCeti.tensorPow ω k)).symm) ⊤).hom.comp
      (D.ι.pullbackSectionsLE (TauCeti.tensorPow ω k).obj V ⊤ hV).toAddMonoidHom)

theorem trivSections_smul (k : ℕ) (V : X.Opens) (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) (a : Γ(X, V))
    (s : Γ((TauCeti.tensorPow ω k).obj, V)) :
    D.trivSections k V hV (a • s) = D.pullbackFun V hV a * D.trivSections k V hV s := by
  change sectionsEquivOfTriv (D.trivPow k) ⊤ (Scheme.Modules.Hom.app
      (eqToHom (AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj D.ι
        (TauCeti.tensorPow ω k)).symm) ⊤
      (D.ι.pullbackSectionsLE (TauCeti.tensorPow ω k).obj V ⊤ hV (a • s))) = _
  rw [map_smulₛₗ, Scheme.Modules.Hom.app_smul, sectionsEquivOfTriv_smul]
  rfl

/-- Weight-one version of `trivSections`: pullback of sections of `ω` itself, read in `triv`. -/
def trivSections₁ (V : X.Opens) (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) :
    Γ(ω.obj, V) →+ Γ((formalPunctured T I).toScheme, ⊤) :=
  (sectionsEquivOfTriv D.triv ⊤).toLinearMap.toAddMonoidHom.comp
    ((Scheme.Modules.Hom.app
        (eqToHom (AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj D.ι ω).symm) ⊤).hom.comp
      (D.ι.pullbackSectionsLE ω.obj V ⊤ hV).toAddMonoidHom)

/-- The pulled-back section of `ι^* ω` attached to a section of `ω` over `V ⊇ ι(U_formal)`. -/
def pullbackSection₁ (V : X.Opens) (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) (s : Γ(ω.obj, V)) :
    Γ(((AlgebraicGeometry.InvertibleSheaf.pullback D.ι).obj ω).obj, ⊤) :=
  Scheme.Modules.Hom.app
    (eqToHom (AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj D.ι ω).symm) ⊤
    (D.ι.pullbackSectionsLE ω.obj V ⊤ hV s)

theorem trivSections₁_apply (V : X.Opens) (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) (s : Γ(ω.obj, V)) :
    D.trivSections₁ V hV s = sectionsEquivOfTriv D.triv ⊤ (D.pullbackSection₁ V hV s) :=
  rfl

end TateFormalHodgeTriv

/-- For the trivialisation by a generator `σ`, the coordinate of `σ` is `1`. -/
theorem sectionsEquivOfTriv_isoTrivialOfGenerator {Y : Scheme.{0}}
    (L : AlgebraicGeometry.InvertibleSheaf Y) (σ : Γ(L.obj, ⊤))
    (hσ : L.obj.nonvanishingLocus σ = ⊤) :
    sectionsEquivOfTriv (InvertibleSheaf.isoTrivialOfGenerator L σ hσ) ⊤ σ = 1 := by
  have h : (sectionsEquivOfTriv (InvertibleSheaf.isoTrivialOfGenerator L σ hσ) ⊤).symm
      (1 : Γ(Y, ⊤)) = σ := by
    change Scheme.Modules.Hom.app ((AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit Y).inv ≫
      (AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit Y).hom ≫
        (isoUnitOfGenerator L.obj σ hσ).hom) ⊤
      (show Γ(𝟙_ Y.Modules, ⊤) from (1 : Γ(Y, ⊤))) = σ
    rw [Iso.inv_hom_id_assoc, isoUnitOfGenerator_hom_app_one]
  conv_lhs => arg 2; rw [← h]
  exact LinearEquiv.apply_symm_apply _ _

/-- For the trivialisation by a generator `σ`, the coordinate of `f • σ` is `f`. -/
theorem sectionsEquivOfTriv_isoTrivialOfGenerator_smul {Y : Scheme.{0}}
    (L : AlgebraicGeometry.InvertibleSheaf Y) (σ : Γ(L.obj, ⊤))
    (hσ : L.obj.nonvanishingLocus σ = ⊤) (f : Γ(Y, ⊤)) :
    sectionsEquivOfTriv (InvertibleSheaf.isoTrivialOfGenerator L σ hσ) ⊤ (f • σ) = f := by
  rw [sectionsEquivOfTriv_smul, sectionsEquivOfTriv_isoTrivialOfGenerator, mul_one]

namespace TateFormalHodgeTriv

variable {X : Scheme.{0}} {ω : AlgebraicGeometry.InvertibleSheaf X} {T : Type} [CommRing T]
  {I : Ideal T}

/-- **Normalisation by a generator.** For `D = ofGenerator ι σ hσ`, a section `s` of `ω` whose
pullback is `f • σ` has weight-one coordinate `f`. In the application `σ = dlog t₁ ∧ … ∧ dlog t_g`
and `s = s_S` is a theta-Jacobian minor, so `f = h_S` is its explicit `q`-expansion. -/
theorem ofGenerator_trivSections₁ (ι : (formalPunctured T I).toScheme ⟶ X)
    (σ : Γ(((AlgebraicGeometry.InvertibleSheaf.pullback ι).obj ω).obj, ⊤))
    (hσ : ((AlgebraicGeometry.InvertibleSheaf.pullback ι).obj ω).obj.nonvanishingLocus σ = ⊤)
    (V : X.Opens) (hV : ⊤ ≤ ι ⁻¹ᵁ V) (s : Γ(ω.obj, V)) (f : Γ((formalPunctured T I).toScheme, ⊤))
    (hs : (ofGenerator (ω := ω) ι σ hσ).pullbackSection₁ V hV s = f • σ) :
    (ofGenerator (ω := ω) ι σ hσ).trivSections₁ V hV s = f := by
  show sectionsEquivOfTriv (ofGenerator (ω := ω) ι σ hσ).triv ⊤
    ((ofGenerator (ω := ω) ι σ hσ).pullbackSection₁ V hV s) = f
  rw [hs]
  exact sectionsEquivOfTriv_isoTrivialOfGenerator_smul _ σ hσ f

variable (D : TateFormalHodgeTriv ω T I)

variable [IsNoetherianRing T] [IsDomain T] [IsIntegrallyClosed T]

/-- **Formal Tate `q`-expansion** of sections of `ω^{⊗k}` over an open `V ⊇ ι(U_formal)`. -/
def tateQExp (hcodim : ∀ x ∉ formalPunctured T I, 2 ≤ Order.coheight x) (k : ℕ) (V : X.Opens)
    (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) : Γ((TauCeti.tensorPow ω k).obj, V) →+ T :=
  (formalPuncturedTopEquiv T I hcodim).toRingHom.toAddMonoidHom.comp (D.trivSections k V hV)

/-- Weight-one formal Tate `q`-expansion of sections of `ω` over `V ⊇ ι(U_formal)`. -/
def tateQExp₁ (hcodim : ∀ x ∉ formalPunctured T I, 2 ≤ Order.coheight x) (V : X.Opens)
    (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) : Γ(ω.obj, V) →+ T :=
  (formalPuncturedTopEquiv T I hcodim).toRingHom.toAddMonoidHom.comp (D.trivSections₁ V hV)

/-- Pullback of functions along `ι`, read in `T` via Hartogs. -/
def pullbackFunT (hcodim : ∀ x ∉ formalPunctured T I, 2 ≤ Order.coheight x) (V : X.Opens)
    (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) : Γ(X, V) →+* T :=
  (formalPuncturedTopEquiv T I hcodim).toRingHom.comp (D.pullbackFun V hV)

/-- `tateQExp` is semilinear over the pullback of functions. -/
theorem tateQExp_smul (hcodim : ∀ x ∉ formalPunctured T I, 2 ≤ Order.coheight x) (k : ℕ)
    (V : X.Opens) (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) (a : Γ(X, V)) (s : Γ((TauCeti.tensorPow ω k).obj, V)) :
    D.tateQExp hcodim k V hV (a • s) =
      D.pullbackFunT hcodim V hV a * D.tateQExp hcodim k V hV s := by
  simp only [tateQExp, pullbackFunT, AddMonoidHom.coe_comp, Function.comp_apply,
    trivSections_smul, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, RingHom.coe_comp,
    map_mul]

/-- Constant-term evaluation `ε ∘ tateQExp` for any ring map `ε : T →+* A` (e.g. the
augmentation `FormalRingQ0Lat.constCoeffHom`). -/
def tateConstTerm {A : Type*} [CommRing A] (ε : T →+* A)
    (hcodim : ∀ x ∉ formalPunctured T I, 2 ≤ Order.coheight x) (k : ℕ) (V : X.Opens)
    (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) : Γ((TauCeti.tensorPow ω k).obj, V) →+ A :=
  ε.toAddMonoidHom.comp (D.tateQExp hcodim k V hV)

theorem tateConstTerm_smul {A : Type*} [CommRing A] (ε : T →+* A)
    (hcodim : ∀ x ∉ formalPunctured T I, 2 ≤ Order.coheight x) (k : ℕ) (V : X.Opens)
    (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) (a : Γ(X, V)) (s : Γ((TauCeti.tensorPow ω k).obj, V)) :
    D.tateConstTerm ε hcodim k V hV (a • s) =
      ε (D.pullbackFunT hcodim V hV a) * D.tateConstTerm ε hcodim k V hV s := by
  simp only [tateConstTerm, AddMonoidHom.coe_comp, Function.comp_apply,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, tateQExp_smul, map_mul]

/-- **Normalisation predicate (`hnorm`).** `D` is normalised by a reference `q`-expansion family
`qRef` if its formal `q`-expansions agree with `qRef` in every weight, on every admissible open.
`qRef` is meant to be the complex Fourier expansion normalised by `(2πi)^{gk} N(𝔞)^{-k}`, i.e.
`dlog ↦ (2πi)^g N(𝔞)^{-1} dz₁ ∧ … ∧ dz_g`, supplied by the analytic chart work. -/
def IsNormalisedBy (hcodim : ∀ x ∉ formalPunctured T I, 2 ≤ Order.coheight x)
    (qRef : ∀ (k : ℕ) (V : X.Opens), ⊤ ≤ D.ι ⁻¹ᵁ V → Γ((TauCeti.tensorPow ω k).obj, V) → T) :
    Prop :=
  ∀ (k : ℕ) (V : X.Opens) (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) (s : Γ((TauCeti.tensorPow ω k).obj, V)),
    D.tateQExp hcodim k V hV s = qRef k V hV s

/-- Normalisation up to a unit `u ∈ Tˣ` (weight `k` scaled by `u^k`), for comparisons in which a
`G_dia`-invariant unit such as `N(𝔟)^{-1}` is absorbed. -/
def IsNormalisedByUpTo (hcodim : ∀ x ∉ formalPunctured T I, 2 ≤ Order.coheight x) (u : Tˣ)
    (qRef : ∀ (k : ℕ) (V : X.Opens), ⊤ ≤ D.ι ⁻¹ᵁ V → Γ((TauCeti.tensorPow ω k).obj, V) → T) :
    Prop :=
  ∀ (k : ℕ) (V : X.Opens) (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) (s : Γ((TauCeti.tensorPow ω k).obj, V)),
    D.tateQExp hcodim k V hV s = (u : T) ^ k * qRef k V hV s

theorem isNormalisedByUpTo_one_iff (hcodim : ∀ x ∉ formalPunctured T I, 2 ≤ Order.coheight x)
    (qRef : ∀ (k : ℕ) (V : X.Opens), ⊤ ≤ D.ι ⁻¹ᵁ V → Γ((TauCeti.tensorPow ω k).obj, V) → T) :
    D.IsNormalisedByUpTo hcodim 1 qRef ↔ D.IsNormalisedBy hcodim qRef := by
  simp only [IsNormalisedByUpTo, IsNormalisedBy, Units.val_one, one_pow, one_mul]

end TateFormalHodgeTriv

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
