module

public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleAbelianQuotientPrincipal
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoComp
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoGlue
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoMult
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoMultAux
import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoPull
import Mathlib.Tactic.CongrExclamation
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Global Canonical Hodge-Line Isomorphisms from Étale Isogenies

Glues `localGlobalHodgeEtaleIso` via `EtaleHodgeIsoGlue` to define `hodgeIso_of_etaleIsog`
over any base scheme `S : Scheme.{0}`, and establishes identity, composition, ideal-quotient
composition, `[m]`-multiplication, and principal-ideal coherence.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

section MainAPI

/-- Canonical isomorphism `globalHodgeLine S B g ≅ globalHodgeLine S A g` over an arbitrary
base scheme `S : Scheme.{0}` induced by an étale morphism of abelian schemes `φ : A ⟶ B`. -/
def hodgeIso_of_etaleIsog (S : Scheme.{0}) {A B : AbelianScheme S} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (φ : A ⟶ B) [Etale (AbelianScheme.toOverHom φ).left] :
    globalHodgeLine S B g ≅ globalHodgeLine S A g where
  hom := glueInvertibleHom
    (fun R p ↦ (localGlobalHodgeEtaleIso S g φ R p).hom)
    (fun p₁ u ↦ localGlobalHodgeEtaleIso_pull_comm S g φ p₁ u)
  inv := glueInvertibleHom
    (fun R p ↦ (localGlobalHodgeEtaleIso S g φ R p).inv)
    (fun p₁ u ↦ localGlobalHodgeEtaleIso_inv_pull_comm S g φ p₁ u)
  hom_inv_id := by
    apply invertible_hom_ext_spec
    intro R _ p
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
      glueInvertibleHom_pullback_spec _ _ (.of R) p,
      glueInvertibleHom_pullback_spec _ _ (.of R) p]
    exact Iso.hom_inv_id _
  inv_hom_id := by
    apply invertible_hom_ext_spec
    intro R _ p
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
      glueInvertibleHom_pullback_spec _ _ (.of R) p,
      glueInvertibleHom_pullback_spec _ _ (.of R) p]
    exact Iso.inv_hom_id _

lemma hodgeIso_of_etaleIsog_pullback_spec (S : Scheme.{0}) {A B : AbelianScheme S} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (φ : A ⟶ B) [Etale (AbelianScheme.toOverHom φ).left]
    (R : Type) [CommRing R] (p : Spec (.of R) ⟶ S) :
    (InvertibleSheaf.pullback p).map (hodgeIso_of_etaleIsog S g φ).hom =
      (localGlobalHodgeEtaleIso S g φ R p).hom :=
  glueInvertibleHom_pullback_spec
    (fun R p ↦ (localGlobalHodgeEtaleIso S g φ R p).hom)
    (fun p₁ u ↦ localGlobalHodgeEtaleIso_pull_comm S g φ p₁ u) (.of R) p

private lemma hodgeLineEtaleIso_congr (R : Type) [CommRing R]
    {A B : AbelianScheme (Spec (.of R))} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    {φ₁ φ₂ : A ⟶ B} (h : φ₁ = φ₂)
    [Etale (AbelianScheme.toOverHom φ₁).left] [Etale (AbelianScheme.toOverHom φ₂).left] :
    hodgeLineEtaleIso R g φ₁ = hodgeLineEtaleIso R g φ₂ := by
  subst h; congr!

lemma hodgeIso_of_etaleIsog_congr (S : Scheme.{0}) {A B : AbelianScheme S} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    {φ₁ φ₂ : A ⟶ B} (h : φ₁ = φ₂)
    [Etale (AbelianScheme.toOverHom φ₁).left] [Etale (AbelianScheme.toOverHom φ₂).left] :
    hodgeIso_of_etaleIsog S g φ₁ = hodgeIso_of_etaleIsog S g φ₂ := by
  subst h; congr!

lemma hodgeIso_of_etaleIsog_id (S : Scheme.{0}) (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] :
    ∀ [Etale (AbelianScheme.toOverHom (𝟙 A)).left],
    hodgeIso_of_etaleIsog S g (𝟙 A) = Iso.refl _ := by
  intro _
  apply Iso.ext
  apply invertible_hom_ext_spec
  intro R _ p
  rw [hodgeIso_of_etaleIsog_pullback_spec, Iso.refl_hom, CategoryTheory.Functor.map_id]
  let φ_p : A.baseChange p ⟶ A.baseChange p := (AbelianScheme.baseChangeFunctor p).map (𝟙 A)
  have : SmoothOfRelativeDimension g (A.baseChange p).toOver.hom := smooth_baseChange A g p
  have : Etale (AbelianScheme.toOverHom φ_p).left := etale_baseChangeFunctor_map (𝟙 A) p
  have hid : φ_p = 𝟙 (A.baseChange p) := (AbelianScheme.baseChangeFunctor p).map_id A
  have : Etale (AbelianScheme.toOverHom (𝟙 (A.baseChange p))).left := by
    rw [AbelianScheme.toOverHom_id, Over.id_left]; infer_instance
  change (globalHodgeLinePullbackIso S A g R p ≪≫ hodgeLineEtaleIso R g φ_p ≪≫
    (globalHodgeLinePullbackIso S A g R p).symm).hom = _
  rw [hodgeLineEtaleIso_congr R g hid, hodgeLineEtaleIso_id]
  simp

lemma hodgeIso_of_etaleIsog_comp (S : Scheme.{0}) {A B C : AbelianScheme S} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    [SmoothOfRelativeDimension g C.toOver.hom] (φ : A ⟶ B) (ψ : B ⟶ C)
    [Etale (AbelianScheme.toOverHom φ).left] [Etale (AbelianScheme.toOverHom ψ).left] :
    ∀ [Etale (AbelianScheme.toOverHom (φ ≫ ψ)).left],
    hodgeIso_of_etaleIsog S g (φ ≫ ψ) =
      hodgeIso_of_etaleIsog S g ψ ≪≫ hodgeIso_of_etaleIsog S g φ := by
  intro _
  apply Iso.ext
  apply invertible_hom_ext_spec
  intro R _ p
  rw [Iso.trans_hom, CategoryTheory.Functor.map_comp, hodgeIso_of_etaleIsog_pullback_spec,
    hodgeIso_of_etaleIsog_pullback_spec, hodgeIso_of_etaleIsog_pullback_spec]
  have := smooth_baseChange A g p
  have := smooth_baseChange B g p
  have := smooth_baseChange C g p
  let φ_p : A.baseChange p ⟶ B.baseChange p := (AbelianScheme.baseChangeFunctor p).map φ
  let ψ_p : B.baseChange p ⟶ C.baseChange p := (AbelianScheme.baseChangeFunctor p).map ψ
  let φψ_p : A.baseChange p ⟶ C.baseChange p := (AbelianScheme.baseChangeFunctor p).map (φ ≫ ψ)
  have : Etale (AbelianScheme.toOverHom φ_p).left := etale_baseChangeFunctor_map φ p
  have : Etale (AbelianScheme.toOverHom ψ_p).left := etale_baseChangeFunctor_map ψ p
  have : Etale (AbelianScheme.toOverHom (φ_p ≫ ψ_p)).left := by
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
  have : Etale (AbelianScheme.toOverHom φψ_p).left := etale_baseChangeFunctor_map (φ ≫ ψ) p
  have hmc : φψ_p = φ_p ≫ ψ_p := (AbelianScheme.baseChangeFunctor p).map_comp φ ψ
  change (globalHodgeLinePullbackIso S C g R p ≪≫ hodgeLineEtaleIso R g φψ_p ≪≫
    (globalHodgeLinePullbackIso S A g R p).symm).hom =
    (globalHodgeLinePullbackIso S C g R p ≪≫ hodgeLineEtaleIso R g ψ_p ≪≫
      (globalHodgeLinePullbackIso S B g R p).symm).hom ≫
    (globalHodgeLinePullbackIso S B g R p ≪≫ hodgeLineEtaleIso R g φ_p ≪≫
      (globalHodgeLinePullbackIso S A g R p).symm).hom
  rw [hodgeLineEtaleIso_congr R g hmc, hodgeLineEtaleIso_comp]
  simp

lemma isIso_toOverHom_of_isIso {S : Scheme.{0}} {A B : AbelianScheme S} (e : A ⟶ B)
    [IsIso e] : Etale (AbelianScheme.toOverHom e).left := by
  have : IsIso (AbelianScheme.toOverHom e) := CategoryTheory.Functor.map_isIso AbelianScheme.toOverFunctor e
  have : IsIso (AbelianScheme.toOverHom e).left := inferInstance
  infer_instance

lemma hodgeIso_of_idealQuotientComp {F : Type*} [Field F] [NumberField F]
    {S : Scheme.{0}} (g : ℕ) (A : AbelianScheme S) [IsCommMonObj A.toOver]
    [SmoothOfRelativeDimension g A.toOver.hom] (rm : RMAction F A)
    (C : ClosedInProjSpace A.toScheme A.toOver.hom)
    (𝔞 𝔟 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥)
    (hNa : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤)))
    (hNb : IsUnit ((Ideal.absNorm 𝔟 : ℕ) : Γ(S, ⊤))) :
    let Qa := idealQuotient g A rm C 𝔞 h𝔞 hNa
    letI : SmoothOfRelativeDimension g Qa.quotient.toOver.hom := Qa.smoothDim
    let Qab := idealQuotient g A rm C (𝔞 * 𝔟) (mul_ne_zero h𝔞 h𝔟) (by
      rw [map_mul, Nat.cast_mul]; exact hNa.mul hNb)
    letI : SmoothOfRelativeDimension g Qab.quotient.toOver.hom := Qab.smoothDim
    let compHom := idealQuotientComp g A rm C h𝔞 h𝔟 hNa hNb
    have : Etale (AbelianScheme.toOverHom Qa.π).left := Qa.etale
    have : Etale (AbelianScheme.toOverHom Qab.π).left := Qab.etale
    have : Etale (AbelianScheme.toOverHom compHom).left :=
      etale_idealQuotientComp g A rm C h𝔞 h𝔟 hNa hNb
    hodgeIso_of_etaleIsog S g Qab.π =
      hodgeIso_of_etaleIsog S g compHom ≪≫ hodgeIso_of_etaleIsog S g Qa.π := by
  intro Qa Qab compHom _ _ _
  have hfac : Qa.π ≫ compHom = Qab.π :=
    idealQuotientComp_fac g A rm C h𝔞 h𝔟 hNa hNb
  have : Etale (AbelianScheme.toOverHom (Qa.π ≫ compHom)).left := by
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
  rw [hodgeIso_of_etaleIsog_congr S g hfac.symm, hodgeIso_of_etaleIsog_comp]

private lemma globalSectionsSmul_eqToHom_conj {S : Scheme.{0}} {M N : S.Modules}
    (h : M = N) (r : Γ(S, ⊤)) :
    eqToHom h ≫ N.globalSectionsSmul r ≫ eqToHom h.symm = M.globalSectionsSmul r := by
  subst h; simp

private lemma mulByNatAbelian_baseChange_eq {S : Scheme.{0}} (A : AbelianScheme S)
    [IsCommMonObj A.toOver] (m : ℕ) {R : Type} [CommRing R] (p : Spec (.of R) ⟶ S) :
    (AbelianScheme.baseChangeFunctor p).map (mulByNatAbelian A m) =
      mulByNatAbelian (A.baseChange p) m := by
  apply AbelianScheme.toOverHom_injective
  have h1 := A.endBaseChange_apply_asHom_hom_hom_hom p ((m : ℤ) : End (CommGrp.mk A.toOver))
  rw [map_intCast] at h1
  have hL : AbelianScheme.toOverHom ((AbelianScheme.baseChangeFunctor p).map (mulByNatAbelian A m)) =
      (Over.pullback p).map (AbelianScheme.toOverHom (mulByNatAbelian A m)) := rfl
  have hA : AbelianScheme.toOverHom (mulByNatAbelian A m) =
      ((m : ℤ) : End (CommGrp.mk A.toOver)).asHom.hom.hom.hom :=
    AbelianScheme.toOverHom_homMk _ _ _
  have hB : AbelianScheme.toOverHom (mulByNatAbelian (A.baseChange p) m) =
      ((m : ℤ) : End (CommGrp.mk (A.baseChange p).toOver)).asHom.hom.hom.hom :=
    AbelianScheme.toOverHom_homMk _ _ _
  exact hL.trans ((congrArg (Over.pullback p).map hA).trans (h1.symm.trans hB.symm))

lemma hodgeIso_of_etaleIsog_mulByNat (S : Scheme.{0}) (A : AbelianScheme S)
    [IsCommMonObj A.toOver] (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] (m : ℕ)
    [Etale (AbelianScheme.toOverHom (mulByNatAbelian A m)).left] :
    (hodgeIso_of_etaleIsog S g (mulByNatAbelian A m)).hom.hom =
      (globalHodgeLine S A g).obj.globalSectionsSmul ((m : Γ(S, ⊤)) ^ g) := by
  let ψ : globalHodgeLine S A g ⟶ globalHodgeLine S A g :=
    ObjectProperty.homMk ((globalHodgeLine S A g).obj.globalSectionsSmul ((m : Γ(S, ⊤)) ^ g))
  suffices h : (hodgeIso_of_etaleIsog S g (mulByNatAbelian A m)).hom = ψ from
    congrArg (·.hom) h
  apply invertible_hom_ext_spec
  intro R _ p
  apply ObjectProperty.hom_ext
  rw [hodgeIso_of_etaleIsog_pullback_spec]
  let φ_p : A.baseChange p ⟶ A.baseChange p :=
    (AbelianScheme.baseChangeFunctor p).map (mulByNatAbelian A m)
  have : SmoothOfRelativeDimension g (A.baseChange p).toOver.hom := smooth_baseChange A g p
  have : Etale (AbelianScheme.toOverHom φ_p).left :=
    etale_baseChangeFunctor_map (mulByNatAbelian A m) p
  have hbc : φ_p = mulByNatAbelian (A.baseChange p) m := mulByNatAbelian_baseChange_eq A m p
  have : Etale (AbelianScheme.toOverHom (mulByNatAbelian (A.baseChange p) m)).left := by
    rw [← hbc]; exact inferInstance
  change (globalHodgeLinePullbackIso S A g R p ≪≫ hodgeLineEtaleIso R g φ_p ≪≫
    (globalHodgeLinePullbackIso S A g R p).symm).hom.hom = _
  rw [hodgeLineEtaleIso_congr R g hbc]
  simp only [Iso.trans_hom, Iso.symm_hom, ObjectProperty.FullSubcategory.comp_hom]
  rw [hodgeLineEtaleIso_mulByNat R (A.baseChange p) g m,
    Scheme.Modules.globalSectionsSmul_naturality
      (globalHodgeLinePullbackIso S A g R p).inv.hom ((m : Γ(Spec (.of R), ⊤)) ^ g)]
  rw [← Category.assoc ((globalHodgeLinePullbackIso S A g R p).hom.hom),
    ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id,
    ObjectProperty.FullSubcategory.id_hom, Category.id_comp]
  rw [InvertibleSheaf.pullback_map]
  simp only [ψ, ObjectProperty.homMk_hom]
  rw [Scheme.Modules.pullback_map_globalSectionsSmul,
    globalSectionsSmul_eqToHom_conj (InvertibleSheaf.pullback_obj_obj p _)]
  simp only [map_pow, map_natCast]

lemma hodgeIso_of_etaleIsog_principal_fac {F : Type*} [Field F] [NumberField F]
    {S : Scheme.{0}} (g : ℕ) (A : AbelianScheme S) [IsCommMonObj A.toOver]
    [SmoothOfRelativeDimension g A.toOver.hom] (rm : RMAction F A)
    (C : ClosedInProjSpace A.toScheme A.toOver.hom) {α : 𝓞 F} (hα : α ≠ 0)
    (hN : IsUnit ((Ideal.absNorm (Ideal.span {α}) : ℕ) : Γ(S, ⊤))) :
    let Qa := idealQuotient g A rm C (Ideal.span {α})
      (Ideal.span_singleton_eq_bot.not.mpr hα) hN
    letI : SmoothOfRelativeDimension g Qa.quotient.toOver.hom := Qa.smoothDim
    let isoP := idealQuotientPrincipalIso g A rm C hα hN
    have : Etale (AbelianScheme.toOverHom Qa.π).left := Qa.etale
    have : Etale (AbelianScheme.toOverHom isoP.hom).left := isIso_toOverHom_of_isIso isoP.hom
    ∀ [Etale (AbelianScheme.toOverHom (rm.act α)).left],
    hodgeIso_of_etaleIsog S g (rm.act α) =
      hodgeIso_of_etaleIsog S g isoP.hom ≪≫ hodgeIso_of_etaleIsog S g Qa.π := by
  intro Qa isoP _ _ _
  have hfac : Qa.π ≫ isoP.hom = rm.act α :=
    idealQuotientPrincipalIso_hom_fac g A rm C hα hN
  have : Etale (AbelianScheme.toOverHom (Qa.π ≫ isoP.hom)).left := by
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
  rw [hodgeIso_of_etaleIsog_congr S g hfac.symm, hodgeIso_of_etaleIsog_comp]

lemma hodgeIso_of_etaleIsog_principal_normalized {F : Type*} [Field F] [NumberField F]
    {S : Scheme.{0}} (g : ℕ) (A : AbelianScheme S) [IsCommMonObj A.toOver]
    [SmoothOfRelativeDimension g A.toOver.hom] (rm : RMAction F A)
    (C : ClosedInProjSpace A.toScheme A.toOver.hom) {α : 𝓞 F} (hα : α ≠ 0)
    (hN : IsUnit ((Ideal.absNorm (Ideal.span {α}) : ℕ) : Γ(S, ⊤)))
    {r : (Γ(S, ⊤))ˣ}
    (hdet :
      let Qa := idealQuotient g A rm C (Ideal.span {α})
        (Ideal.span_singleton_eq_bot.not.mpr hα) hN
      letI : SmoothOfRelativeDimension g Qa.quotient.toOver.hom := Qa.smoothDim
      let isoP := idealQuotientPrincipalIso g A rm C hα hN
      have : Etale (AbelianScheme.toOverHom Qa.π).left := Qa.etale
      have : Etale (AbelianScheme.toOverHom isoP.hom).left := isIso_toOverHom_of_isIso isoP.hom
      ∀ [Etale (AbelianScheme.toOverHom (rm.act α)).left],
      (hodgeIso_of_etaleIsog S g (rm.act α)).hom.hom =
        (globalHodgeLine S A g).obj.globalSectionsSmul (r : Γ(S, ⊤))) :
    let Qa := idealQuotient g A rm C (Ideal.span {α})
      (Ideal.span_singleton_eq_bot.not.mpr hα) hN
    letI : SmoothOfRelativeDimension g Qa.quotient.toOver.hom := Qa.smoothDim
    let isoP := idealQuotientPrincipalIso g A rm C hα hN
    have : Etale (AbelianScheme.toOverHom Qa.π).left := Qa.etale
    have : Etale (AbelianScheme.toOverHom isoP.hom).left := isIso_toOverHom_of_isIso isoP.hom
    (globalHodgeLine S A g).obj.globalSectionsSmul (r⁻¹ : (Γ(S, ⊤))ˣ) ≫
      (hodgeIso_of_etaleIsog S g isoP.hom ≪≫ hodgeIso_of_etaleIsog S g Qa.π).hom.hom = 𝟙 _ := by
  intro Qa isoP _ _
  have : Etale (AbelianScheme.toOverHom (rm.act α)).left := by
    rw [← idealQuotientPrincipalIso_hom_fac g A rm C hα hN,
      AbelianScheme.toOverHom_comp, Over.comp_left]
    infer_instance
  rw [← hodgeIso_of_etaleIsog_principal_fac g A rm C hα hN, hdet,
    ← Scheme.Modules.globalSectionsSmul_mul, Units.mul_inv, Scheme.Modules.globalSectionsSmul_one]

end MainAPI

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
