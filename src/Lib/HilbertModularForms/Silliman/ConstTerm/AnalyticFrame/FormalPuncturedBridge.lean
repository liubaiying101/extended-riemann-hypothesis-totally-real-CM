module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Lib.HilbertModularForms.Geometry.Engine.HartogsExtension
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Modules.CoherentHartogs

/-!
# Formal Punctured-Spectrum Tate Trivialisation Interface

Provides a self-contained formal punctured-spectrum Tate trivialisation interface compatible
field-for-field with `TateScheme.TateFormalHodgeTriv`:
1. `formalPuncturedSpec T I : (Spec (.of T)).Opens` and `formalPuncturedTopEquiv T I hcodim :
   Γ((formalPuncturedSpec T I).toScheme, ⊤) ≃+* T` via algebraic Hartogs (`HartogsExtension.lean`).
2. `FormalTateHodgeTriv ω T I` (fields `ι` and `triv`, matching `TateScheme.TateFormalHodgeTriv`),
   together with `trivPow`, `tateQExp`, `tateQExp_smul`, `tateConstTerm`, `IsNormalisedBy`, and
   `IsNormalisedByUpTo`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame

/-! ### 1. Formal Punctured Spectrum `Spec T \ V(I)` and Hartogs Equivalence -/

section FormalPunctured

variable (T : Type) [CommRing T] (I : Ideal T)

/-- The formal punctured spectrum `Spec T \ V(I)`, an open subscheme of `Spec T` (identical to
`TateScheme.formalPunctured`). -/
def formalPuncturedSpec : (Spec (.of T)).Opens :=
  ⟨(PrimeSpectrum.zeroLocus (I : Set T))ᶜ, (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

theorem mem_formalPuncturedSpec_iff {T : Type} [CommRing T] {I : Ideal T} (x : PrimeSpectrum T) :
    (x : Spec (.of T)) ∈ formalPuncturedSpec T I ↔ ¬ I ≤ x.asIdeal :=
  Iff.rfl

theorem formalPuncturedSpec_restrict_bijective [IsNoetherianRing T] [IsDomain T]
    [IsIntegrallyClosed T] (hcodim : ∀ x ∉ formalPuncturedSpec T I, 2 ≤ Order.coheight x) :
    Function.Bijective ((Spec (.of T)).presheaf.map (formalPuncturedSpec T I).leTop.op) := by
  have : IsNormalScheme (Spec (.of T)) := (isNormalScheme_Spec_iff (.of T)).mpr ‹_›
  exact Scheme.Modules.presheaf_map_leTop_bijective_of_two_le_depth
    (SheafOfModules.unit (Spec (.of T)).ringCatSheaf) (formalPuncturedSpec T I)
    fun x hx ↦ Geometry.Engine.two_le_stalkDepth_unit_of_isNormalScheme (hcodim x hx)

/-- Algebraic Hartogs equivalence `Γ(Spec T \ V(I), 𝒪) ≃+* T`. -/
def formalPuncturedSectionsEquiv [IsNoetherianRing T] [IsDomain T] [IsIntegrallyClosed T]
    (hcodim : ∀ x ∉ formalPuncturedSpec T I, 2 ≤ Order.coheight x) :
    Γ(Spec (.of T), formalPuncturedSpec T I) ≃+* T :=
  (RingEquiv.ofBijective ((Spec (.of T)).presheaf.map (formalPuncturedSpec T I).leTop.op).hom
    (formalPuncturedSpec_restrict_bijective T I hcodim)).symm.trans
    (Scheme.ΓSpecIso (.of T)).commRingCatIsoToRingEquiv

/-- Algebraic Hartogs equivalence `Γ((Spec T \ V(I)).toScheme, ⊤) ≃+* T`. -/
def formalPuncturedTopEquiv [IsNoetherianRing T] [IsDomain T] [IsIntegrallyClosed T]
    (hcodim : ∀ x ∉ formalPuncturedSpec T I, 2 ≤ Order.coheight x) :
    Γ((formalPuncturedSpec T I).toScheme, ⊤) ≃+* T :=
  ((formalPuncturedSpec T I).topIso).commRingCatIsoToRingEquiv.trans
    (formalPuncturedSectionsEquiv T I hcodim)

theorem formalPuncturedTopEquiv_pullback_const [IsNoetherianRing T] [IsDomain T]
    [IsIntegrallyClosed T] (hcodim : ∀ x ∉ formalPuncturedSpec T I, 2 ≤ Order.coheight x) (t : T) :
    formalPuncturedTopEquiv T I hcodim
      (((formalPuncturedSpec T I).ι.appTop.hom) ((Scheme.ΓSpecIso (.of T)).inv t)) = t := by
  have hsymm : (formalPuncturedTopEquiv T I hcodim).symm t =
      ((formalPuncturedSpec T I).ι.appTop.hom) ((Scheme.ΓSpecIso (.of T)).inv t) := by
    change (formalPuncturedSpec T I).topIso.inv.hom
        ((Spec (.of T)).presheaf.map (formalPuncturedSpec T I).leTop.op
          ((Scheme.ΓSpecIso (.of T)).inv t)) = _
    have hι := ConcreteCategory.congr_hom ((formalPuncturedSpec T I).ι_appTop)
      ((Scheme.ΓSpecIso (.of T)).inv t)
    exact hι.symm
  rw [← hsymm, RingEquiv.apply_symm_apply]

end FormalPunctured

/-! ### 2. `FormalTateHodgeTriv` -/

section TateTrivInterface

/-- Monoidal functor commuting with tensor powers: `F (X^{⊗ n}) ≅ (F X)^{⊗ n}`. -/
def mapTensorPowIso {C D : Type*} [Category C] [MonoidalCategory C] [Category D]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (X : C) :
    (n : ℕ) → F.obj (TauCeti.tensorPow X n) ≅ TauCeti.tensorPow (F.obj X) n
  | 0 => eqToIso (congrArg F.obj (TauCeti.tensorPow_zero X)) ≪≫
      (Functor.Monoidal.εIso F).symm ≪≫ eqToIso (TauCeti.tensorPow_zero (F.obj X)).symm
  | n + 1 => eqToIso (congrArg F.obj (TauCeti.tensorPow_succ X n)) ≪≫
      (Functor.Monoidal.μIso F X (TauCeti.tensorPow X n)).symm ≪≫
      (Iso.refl (F.obj X) ⊗ᵢ mapTensorPowIso F X n) ≪≫
      eqToIso (TauCeti.tensorPow_succ (F.obj X) n).symm

/-- Linear equivalence on sections induced by an isomorphism of `𝒪`-modules. -/
def appLinearEquiv {Y : Scheme.{0}} {M N : Y.Modules} (φ : M ≅ N) (U : Y.Opens) :
    Γ(M, U) ≃ₗ[Γ(Y, U)] Γ(N, U) where
  toFun := φ.hom.app U
  invFun := φ.inv.app U
  map_add' := map_add _
  map_smul' := Scheme.Modules.Hom.app_smul _
  left_inv x := by
    change (φ.hom ≫ φ.inv).app U x = x
    rw [φ.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl
  right_inv x := by
    change (φ.inv ≫ φ.hom).app U x = x
    rw [φ.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl

/-- Sections of a trivialized invertible sheaf identified with `Γ(Y, U)`. -/
def sectionsEquivOfTriv {Y : Scheme.{0}} {L : InvertibleSheaf Y}
    (e : L ≅ InvertibleSheaf.trivial Y) (U : Y.Opens) : Γ(L.obj, U) ≃ₗ[Γ(Y, U)] Γ(Y, U) :=
  appLinearEquiv ((ObjectProperty.ι _).mapIso e ≪≫ InvertibleSheaf.trivialObjIsoUnit Y) U

theorem sectionsEquivOfTriv_smul {Y : Scheme.{0}} {L : InvertibleSheaf Y}
    (e : L ≅ InvertibleSheaf.trivial Y) (U : Y.Opens) (a : Γ(Y, U)) (x : Γ(L.obj, U)) :
    sectionsEquivOfTriv e U (a • x) = a * sectionsEquivOfTriv e U x :=
  (sectionsEquivOfTriv e U).map_smul a x

/-- **Formal Tate trivialisation of an invertible sheaf `ω` at a cusp** (exact mirror of
`TateScheme.TateFormalHodgeTriv`). -/
structure FormalTateHodgeTriv {X : Scheme.{0}} (ω : InvertibleSheaf X)
    (T : Type) [CommRing T] (I : Ideal T) where
  ι : (formalPuncturedSpec T I).toScheme ⟶ X
  triv : (InvertibleSheaf.pullback ι).obj ω ≅ InvertibleSheaf.trivial _

namespace FormalTateHodgeTriv

variable {X : Scheme.{0}} {ω : InvertibleSheaf X} {T : Type} [CommRing T] {I : Ideal T}
  (D : FormalTateHodgeTriv ω T I)

/-- Transport along an isomorphism of invertible sheaves `ω ≅ ω'`. -/
def transport {ω' : InvertibleSheaf X} (ψ : ω ≅ ω') : FormalTateHodgeTriv ω' T I where
  ι := D.ι
  triv := (InvertibleSheaf.pullback D.ι).mapIso ψ.symm ≪≫ D.triv

/-- Tensor power of the trivial invertible sheaf is trivial. -/
def tensorPowTrivialIso (Y : Scheme.{0}) (k : ℕ) :
    TauCeti.tensorPow (InvertibleSheaf.trivial Y) k ≅ InvertibleSheaf.trivial Y :=
  TauCeti.tensorPowMapIso (InvertibleSheaf.trivialIsoTensorUnit Y) k ≪≫
    TauCeti.tensorPowUnitIso k ≪≫ (InvertibleSheaf.trivialIsoTensorUnit Y).symm

/-- Induced trivialisation of `ι^* (ω^{⊗ k})`. -/
def trivPow (k : ℕ) :
    (InvertibleSheaf.pullback D.ι).obj (TauCeti.tensorPow ω k) ≅ InvertibleSheaf.trivial _ :=
  mapTensorPowIso (InvertibleSheaf.pullback D.ι) ω k ≪≫
    TauCeti.tensorPowMapIso D.triv k ≪≫ tensorPowTrivialIso _ k

/-- Pullback of functions along `ι`, landing in `Γ(U_formal, ⊤)`. -/
def pullbackFun (V : X.Opens) (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) :
    Γ(X, V) →+* Γ((formalPuncturedSpec T I).toScheme, ⊤) :=
  (D.ι.appLE V ⊤ hV).hom

/-- Pullback of sections of `ω^{⊗ k}` along `ι`, read in `trivPow k`. -/
def trivSections (k : ℕ) (V : X.Opens) (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) :
    Γ((TauCeti.tensorPow ω k).obj, V) →+ Γ((formalPuncturedSpec T I).toScheme, ⊤) :=
  (sectionsEquivOfTriv (D.trivPow k) ⊤).toLinearMap.toAddMonoidHom.comp
    ((Scheme.Modules.Hom.app
        (eqToHom (InvertibleSheaf.pullback_obj_obj D.ι (TauCeti.tensorPow ω k)).symm) ⊤).hom.comp
      (D.ι.pullbackSectionsLE (TauCeti.tensorPow ω k).obj V ⊤ hV).toAddMonoidHom)

theorem trivSections_smul (k : ℕ) (V : X.Opens) (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) (a : Γ(X, V))
    (s : Γ((TauCeti.tensorPow ω k).obj, V)) :
    D.trivSections k V hV (a • s) = D.pullbackFun V hV a * D.trivSections k V hV s := by
  change sectionsEquivOfTriv (D.trivPow k) ⊤ (Scheme.Modules.Hom.app
      (eqToHom (InvertibleSheaf.pullback_obj_obj D.ι (TauCeti.tensorPow ω k)).symm) ⊤
      (D.ι.pullbackSectionsLE (TauCeti.tensorPow ω k).obj V ⊤ hV (a • s))) = _
  rw [map_smulₛₗ, Scheme.Modules.Hom.app_smul, sectionsEquivOfTriv_smul]; rfl

variable [IsNoetherianRing T] [IsDomain T] [IsIntegrallyClosed T]

/-- **Formal Tate `q`-expansion** of sections of `ω^{⊗ k}` over `V ⊇ ι(U_formal)` via Hartogs. -/
def tateQExp (hcodim : ∀ x ∉ formalPuncturedSpec T I, 2 ≤ Order.coheight x) (k : ℕ) (V : X.Opens)
    (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) : Γ((TauCeti.tensorPow ω k).obj, V) →+ T :=
  (formalPuncturedTopEquiv T I hcodim).toRingHom.toAddMonoidHom.comp (D.trivSections k V hV)

/-- Pullback of functions along `ι`, read in `T` via Hartogs. -/
def pullbackFunT (hcodim : ∀ x ∉ formalPuncturedSpec T I, 2 ≤ Order.coheight x) (V : X.Opens)
    (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) : Γ(X, V) →+* T :=
  (formalPuncturedTopEquiv T I hcodim).toRingHom.comp (D.pullbackFun V hV)

theorem tateQExp_smul (hcodim : ∀ x ∉ formalPuncturedSpec T I, 2 ≤ Order.coheight x) (k : ℕ)
    (V : X.Opens) (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) (a : Γ(X, V)) (s : Γ((TauCeti.tensorPow ω k).obj, V)) :
    D.tateQExp hcodim k V hV (a • s) =
      D.pullbackFunT hcodim V hV a * D.tateQExp hcodim k V hV s := by
  simp only [tateQExp, pullbackFunT, AddMonoidHom.coe_comp, Function.comp_apply,
    trivSections_smul, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, RingHom.coe_comp,
    map_mul]

/-- Constant-term evaluation `ε ∘ tateQExp` for any ring hom `ε : T →+* A`. -/
def tateConstTerm {A : Type*} [CommRing A] (ε : T →+* A)
    (hcodim : ∀ x ∉ formalPuncturedSpec T I, 2 ≤ Order.coheight x) (k : ℕ) (V : X.Opens)
    (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) : Γ((TauCeti.tensorPow ω k).obj, V) →+ A :=
  ε.toAddMonoidHom.comp (D.tateQExp hcodim k V hV)

/-- Normalisation predicate matching `TateScheme.TateFormalHodgeTriv.IsNormalisedBy`. -/
def IsNormalisedBy (hcodim : ∀ x ∉ formalPuncturedSpec T I, 2 ≤ Order.coheight x)
    (qRef : ∀ (k : ℕ) (V : X.Opens), ⊤ ≤ D.ι ⁻¹ᵁ V → Γ((TauCeti.tensorPow ω k).obj, V) → T) :
    Prop :=
  ∀ (k : ℕ) (V : X.Opens) (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) (s : Γ((TauCeti.tensorPow ω k).obj, V)),
    D.tateQExp hcodim k V hV s = qRef k V hV s

/-- Normalisation up to a unit `u ∈ Tˣ` matching `TateScheme.TateFormalHodgeTriv.IsNormalisedByUpTo`. -/
def IsNormalisedByUpTo (hcodim : ∀ x ∉ formalPuncturedSpec T I, 2 ≤ Order.coheight x) (u : Tˣ)
    (qRef : ∀ (k : ℕ) (V : X.Opens), ⊤ ≤ D.ι ⁻¹ᵁ V → Γ((TauCeti.tensorPow ω k).obj, V) → T) :
    Prop :=
  ∀ (k : ℕ) (V : X.Opens) (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) (s : Γ((TauCeti.tensorPow ω k).obj, V)),
    D.tateQExp hcodim k V hV s = (u : T) ^ k * qRef k V hV s

end FormalTateHodgeTriv

end TateTrivInterface

end Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
