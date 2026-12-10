module

public import Mathlib.AlgebraicGeometry.Limits
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm
import Mathlib.Tactic.Lemma

/-!
# Affine Complex Base Helpers and Diamond-Free `TateRing`

Provides:
1. `TateRing`: a type wrapper around `WeierstrassCurve.UniversalTate.Ring` so `Algebra ℤ TateRing`
   is uniquely `Ring.toIntAlgebra` (avoiding `OreLocalization.instAlgebra` diamonds in tensor products).
2. `prodSpecIso`: canonical isomorphism `(Spec (.of A) ⨯ Spec (.of B) : Scheme.{0}) ≅ Spec (.of (A ⊗[ℤ] B))`.
3. `algHomOfSection` & `exists_section_of_algHom`: correspondence between `ℂ`-sections of an
   affine `ℂ`-scheme and `ℂ`-algebra homomorphisms `Γ(X, ⊤) →ₐ[ℂ] ℂ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits WeierstrassCurve
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Classical.X1

/-- Diamond-free wrapper around `UniversalTate.Ring` so `Algebra ℤ` is uniquely `Ring.toIntAlgebra`. -/
def TateRing : Type := UniversalTate.Ring

instance : CommRing TateRing := inferInstanceAs (CommRing UniversalTate.Ring)

/-- Ring isomorphism identifying `ULift.{0} UniversalTate.Ring` with `TateRing`. -/
def tateRingEquivULift : ULift.{0} UniversalTate.Ring ≃+* TateRing :=
  ULift.ringEquiv

/-- Ring isomorphism identifying `UniversalTate.Ring` with `TateRing`. -/
def tateRingEquiv : UniversalTate.Ring ≃+* TateRing :=
  RingEquiv.refl _

/-- Binary product of affine schemes in `Scheme.{0}` as `Spec (A ⊗[ℤ] B)` via `specZIsTerminal`. -/
def prodSpecIso (A B : Type) [CommRing A] [CommRing B] :
    (Spec (.of A) ⨯ Spec (.of B) : Scheme.{0}) ≅ Spec (.of (A ⊗[ℤ] B)) :=
  letI p : pullback (Spec.map (CommRingCat.ofHom (algebraMap ℤ A)))
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ B))) ≅ Spec (.of A) ⨯ Spec (.of B) := by
    refine {
      hom := Limits.prod.lift (Limits.pullback.fst _ _) (Limits.pullback.snd _ _)
      inv := Limits.pullback.lift Limits.prod.fst Limits.prod.snd (specZIsTerminal.hom_ext _ _)
      hom_inv_id := by ext <;> simp
      inv_hom_id := by ext <;> simp }
  p.symm ≪≫ pullbackSpecIso ℤ A B

lemma prodSpecIso_inv_fst (A B : Type) [CommRing A] [CommRing B] :
    (prodSpecIso A B).inv ≫ (Limits.prod.fst : Spec (.of A) ⨯ Spec (.of B) ⟶ Spec (.of A)) =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := by
  dsimp [prodSpecIso]; rw [Category.assoc, Limits.prod.lift_fst, pullbackSpecIso_inv_fst]

lemma prodSpecIso_inv_snd (A B : Type) [CommRing A] [CommRing B] :
    (prodSpecIso A B).inv ≫ (Limits.prod.snd : Spec (.of A) ⨯ Spec (.of B) ⟶ Spec (.of B)) =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) := by
  dsimp [prodSpecIso]; rw [Category.assoc, Limits.prod.lift_snd, pullbackSpecIso_inv_snd]

/-- `R`-algebra structure on global sections of a scheme over `Spec (.of R)`. -/
@[instance_reducible]
def ringAlgebraOfOver (R : Type) [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) :
    Algebra R Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop).hom.toAlgebra

/-- `R`-algebra evaluation map attached to an `R`-section `s : Spec R ⟶ X`. -/
def algHomOfSection {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (s : Spec (CommRingCat.of R) ⟶ X) (hs : s ≫ f = 𝟙 (Spec (CommRingCat.of R))) :
    letI := ringAlgebraOfOver R f
    Γ(X, ⊤) →ₐ[R] R :=
  letI := ringAlgebraOfOver R f
  { toRingHom := (s.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom
    commutes' := fun c ↦ by
      have h1 : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (s ≫ f).appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of R)).hom = 𝟙 (CommRingCat.of R) := by
        rw [hs, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
      rw [Scheme.Hom.comp_appTop] at h1
      have h2 := congrArg (fun (h : CommRingCat.of R ⟶ CommRingCat.of R) ↦ h.hom c) h1
      exact h2 }

/-- Every `R`-algebra homomorphism `Γ(X, ⊤) →ₐ[R] R` on an affine `R`-scheme comes from an `R`-section. -/
lemma exists_section_of_algHom {R : Type} [CommRing R] {X : Scheme.{0}} [IsAffine X]
    (f : X ⟶ Spec (CommRingCat.of R))
    (φ : @AlgHom R Γ(X, ⊤) R _ _ _ (ringAlgebraOfOver R f) _) :
    ∃ (s : Spec (CommRingCat.of R) ⟶ X) (hs : s ≫ f = 𝟙 (Spec (CommRingCat.of R))),
      algHomOfSection f s hs = φ := by
  let _ := ringAlgebraOfOver R f
  let s : Spec (CommRingCat.of R) ⟶ X := Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.isoSpec.inv
  have hf_eq : f = X.isoSpec.hom ≫ Spec.map f.appTop ≫
      Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv := by
    have h1 := Scheme.isoSpec_hom_naturality f
    change X.isoSpec.hom ≫ Spec.map f.appTop = f ≫ (Spec (CommRingCat.of R)).toSpecΓ at h1
    have h3 := congrArg (· ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv) h1
    rw [Category.assoc f, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id] at h3
    exact h3.symm
  have hsf : s ≫ f = 𝟙 (Spec (CommRingCat.of R)) := by
    calc s ≫ f
        = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.isoSpec.inv ≫
            (X.isoSpec.hom ≫ Spec.map f.appTop ≫
              Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv) := by
          simpa only [s, Category.assoc] using
            congrArg (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.isoSpec.inv ≫ ·) hf_eq
      _ = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (X.isoSpec.inv ≫ X.isoSpec.hom) ≫
            Spec.map f.appTop ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv := by
          simp only [Category.assoc]
      _ = Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop ≫
            CommRingCat.ofHom φ.toRingHom) := by
          rw [Iso.inv_hom_id, Category.id_comp, ← Spec.map_comp, ← Spec.map_comp, Category.assoc]
      _ = Spec.map (𝟙 (CommRingCat.of R)) := by
          congr 1; apply CommRingCat.hom_ext; ext c
          exact φ.commutes c
      _ = 𝟙 _ := Spec.map_id _
  refine ⟨s, hsf, AlgHom.ext fun x ↦ ?_⟩
  have htop : s.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom =
      CommRingCat.ofHom φ.toRingHom := by
    have hmono : Mono X.isoSpec.hom.appTop := by
      have htop' : X.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).hom := Scheme.toSpecΓ_appTop X
      rw [htop']; infer_instance
    have hinv : X.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).inv := by
      rw [← cancel_mono X.isoSpec.hom.appTop, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id,
        Scheme.Hom.id_appTop]
      symm; change (Scheme.ΓSpecIso Γ(X, ⊤)).inv ≫ X.toSpecΓ.appTop = 𝟙 _
      rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
    have hnat : (Scheme.ΓSpecIso Γ(X, ⊤)).inv ≫
        (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop =
        CommRingCat.ofHom φ.toRingHom ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).inv :=
      (Scheme.ΓSpecIso_inv_naturality _).symm
    dsimp only [s]
    rw [Scheme.Hom.comp_appTop, hinv, hnat, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun (h : CommRingCat.of Γ(X, ⊤) ⟶ CommRingCat.of R) ↦ h.hom x) htop

end Lib.HilbertModularForms.Geometry.Classical.X1
