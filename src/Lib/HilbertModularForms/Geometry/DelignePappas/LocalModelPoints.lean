module

public import Lib.HilbertModularForms.Geometry.DelignePappas.LocalModelDef
public import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.Tactic.Lemma

/-!
# Functor of Points and Transport Lemmas for `dpLocalModel`

Defines `DPPoint`, `dpPointToHom`, `dpHomOfPoints`, and `dpBaseChangeEquiv`, and states the
functor-of-points extensionality and transport lemmas used to prove `LocalModelProd` and
`LocalModelFunctoriality`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace Lib.HilbertModularForms.Geometry.DelignePappas

universe u

/-- A `B`-valued point of `dpLocalModel R A g`: a point `N` of the Grassmannian
`G(g, B ⊗[R] (A × A*); B)` on which `dpPointIdeal N = ⊥`. -/
abbrev DPPoint (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (g : ℕ)
    (B : Type u) [CommRing B] [Algebra R B] : Type u :=
  {N : Module.Grassmannian B (B ⊗[R] (A × Module.Dual R A)) g // dpPointIdeal N = ⊥}

/-- The morphism `Spec B ⟶ dpLocalModel R A g` over `Spec R` classified by a `DPPoint`. -/
def dpPointToHom {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {g : ℕ}
    {B : Type u} [CommRing B] [Algebra R B] (P : DPPoint R A g B) :
    Spec (.of B) ⟶ dpLocalModel R A g :=
  (Module.Grassmannian.schemeIdealLocusHomEquiv
    (dpPointIdeal (R := R) (A := A) (g := g)) dpPointIdeal_map B P).val

/-- Characterization of `dpPointIdeal N = ⊥` as isotropy for `canonicalSymplecticForm` together
with `A`-stability under `algActionEnd`. -/
theorem dpPointIdeal_eq_bot_iff {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] {g : ℕ}
    (N : Module.Grassmannian B (B ⊗[R] (A × Module.Dual R A)) g) :
    dpPointIdeal N = ⊥ ↔
      N.toSubmodule ≤ ((canonicalSymplecticForm R A).baseChange B).orthogonal N.toSubmodule ∧
      ∀ a : A, N.toSubmodule ∈ Module.End.invtSubmodule ((algActionEnd R A a).baseChange B) := by
  rw [dpPointIdeal, sup_eq_bot_iff, iSup_eq_bot,
    Module.Grassmannian.isotropicLocus_eq_bot_iff]
  simp_rw [Module.Grassmannian.stableLocus_eq_bot_iff]

/-- Two morphisms out of `dpLocalModel R A g` agree if they agree on all affine `DPPoint`s. -/
theorem dpHom_ext {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {g : ℕ}
    {X : Scheme.{u}} {f₁ f₂ : dpLocalModel R A g ⟶ X}
    (h : ∀ (B : Type u) [CommRing B] [Algebra R B] (P : DPPoint R A g B),
      dpPointToHom P ≫ f₁ = dpPointToHom P ≫ f₂) :
    f₁ = f₂ := by
  refine Scheme.hom_ext_of_forall_spec fun B a ↦ ?_
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (a ≫ dpLocalModelToSpec R A g)
  let _ : Algebra R B := φ.hom.toAlgebra
  have ha : a ≫ (dpLocalModelIdeal R A g).subschemeι ≫
      Module.Grassmannian.toSpec R (A × Module.Dual R A) g =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    rw [← dpLocalModelToSpec, ← hφ, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  let P : DPPoint R A g B :=
    (Module.Grassmannian.schemeIdealLocusHomEquiv
      (dpPointIdeal (R := R) (A := A) (g := g)) dpPointIdeal_map B).symm ⟨a, ha⟩
  have hP : dpPointToHom P = a := by
    rw [dpPointToHom, Equiv.apply_symm_apply]
  rw [← hP]
  exact h B P

private def dpHomOfPointsAux {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {g : ℕ}
    {X : Scheme.{u}}
    (F : ∀ (B : Type u) [CommRing B] [Algebra R B], DPPoint R A g B → (Spec (.of B) ⟶ X))
    (B : Type u) [CommRing B] (_ : Algebra R B) (a : Spec (.of B) ⟶ dpLocalModel R A g)
    (ha : a ≫ dpLocalModelToSpec R A g = Spec.map (CommRingCat.ofHom (algebraMap R B))) :
    Spec (.of B) ⟶ X :=
  F B ((Module.Grassmannian.schemeIdealLocusHomEquiv
    (dpPointIdeal (R := R) (A := A) (g := g)) dpPointIdeal_map B).symm ⟨a, ha⟩)

private lemma dpHomOfPointsAux_congr {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {g : ℕ} {X : Scheme.{u}}
    (F : ∀ (B : Type u) [CommRing B] [Algebra R B], DPPoint R A g B → (Spec (.of B) ⟶ X))
    (B : Type u) [CommRing B] (i j : Algebra R B) (h : i = j)
    (a : Spec (.of B) ⟶ dpLocalModel R A g) (ha ha') :
    dpHomOfPointsAux F B i a ha = dpHomOfPointsAux F B j a ha' := by
  subst h
  rfl

private def dpHomOfPointsPoint {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {g : ℕ}
    {X : Scheme.{u}}
    (F : ∀ (B : Type u) [CommRing B] [Algebra R B], DPPoint R A g B → (Spec (.of B) ⟶ X))
    {B : CommRingCat.{u}} (a : Spec B ⟶ dpLocalModel R A g) : Spec B ⟶ X :=
  letI : Algebra R B := (Spec.preimage (a ≫ dpLocalModelToSpec R A g)).hom.toAlgebra
  dpHomOfPointsAux F B ‹_› a <| by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]

private lemma dpHomOfPointsPoint_dpPointToHom {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] {g : ℕ} {X : Scheme.{u}}
    (F : ∀ (B : Type u) [CommRing B] [Algebra R B], DPPoint R A g B → (Spec (.of B) ⟶ X))
    {B : Type u} [CommRing B] [Algebra R B] (P : DPPoint R A g B) :
    dpHomOfPointsPoint F (dpPointToHom P) = F B P := by
  have hP := (Module.Grassmannian.schemeIdealLocusHomEquiv
    (dpPointIdeal (R := R) (A := A) (g := g)) dpPointIdeal_map B P).property
  change dpPointToHom P ≫ dpLocalModelToSpec R A g =
    Spec.map (CommRingCat.ofHom (algebraMap R B)) at hP
  have hφ : (Spec.preimage (dpPointToHom P ≫ dpLocalModelToSpec R A g)).hom = algebraMap R B := by
    rw [hP, Spec.preimage_map, CommRingCat.hom_ofHom]
  have hi : (Spec.preimage (dpPointToHom P ≫ dpLocalModelToSpec R A g)).hom.toAlgebra =
      ‹Algebra R B› := by
    rw [hφ, toAlgebra_algebraMap]
  unfold dpHomOfPointsPoint
  rw [dpHomOfPointsAux_congr F B _ _ hi _ _ hP, dpHomOfPointsAux]
  congr 1
  exact (Equiv.symm_apply_eq _).2 (Subtype.ext rfl)

private lemma dpHomOfPointsPoint_comp {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {g : ℕ} {X : Scheme.{u}}
    (F : ∀ (B : Type u) [CommRing B] [Algebra R B], DPPoint R A g B → (Spec (.of B) ⟶ X))
    (hF : ∀ (B C : Type u) [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
      (f : B →ₐ[R] C) (P : DPPoint R A g B),
      F C ⟨Module.Grassmannian.map f P.1, by rw [dpPointIdeal_map, P.2, Ideal.map_bot]⟩ =
        Spec.map (CommRingCat.ofHom (f : B →+* C)) ≫ F B P)
    {B C : CommRingCat.{u}} (ψ : Spec C ⟶ Spec B) (a : Spec B ⟶ dpLocalModel R A g) :
    dpHomOfPointsPoint F (ψ ≫ a) = ψ ≫ dpHomOfPointsPoint F a := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (a ≫ dpLocalModelToSpec R A g)
  obtain ⟨χ, rfl⟩ := Spec.map_surjective ψ
  let _ : Algebra R B := φ.hom.toAlgebra
  let _ : Algebra R C := (χ.hom.comp φ.hom).toAlgebra
  let χ' : B →ₐ[R] C := { χ.hom with commutes' := fun _ ↦ rfl }
  have hχ : CommRingCat.ofHom (χ' : B →+* C) = χ := CommRingCat.ofHom_hom χ
  have ha : a ≫ dpLocalModelToSpec R A g = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    rw [← hφ, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  let P : DPPoint R A g B :=
    (Module.Grassmannian.schemeIdealLocusHomEquiv
      (dpPointIdeal (R := R) (A := A) (g := g)) dpPointIdeal_map B).symm ⟨a, ha⟩
  have hPa : dpPointToHom P = a := by rw [dpPointToHom, Equiv.apply_symm_apply]
  let P' : DPPoint R A g C :=
    ⟨Module.Grassmannian.map χ' P.1, by rw [dpPointIdeal_map, P.2, Ideal.map_bot]⟩
  have hP' : Spec.map (CommRingCat.ofHom (χ' : B →+* C)) ≫ dpPointToHom P = dpPointToHom P' := by
    apply (cancel_mono (dpLocalModelIdeal R A g).subschemeι).1
    dsimp only [dpPointToHom, dpLocalModelIdeal]
    erw [Category.assoc]
    rw [Module.Grassmannian.schemeIdealLocusHomEquiv_apply_comp_subschemeι,
      Module.Grassmannian.schemeIdealLocusHomEquiv_apply_comp_subschemeι,
      ← Module.Grassmannian.toSchemeHom_map]
  rw [← hPa, ← hχ, hP', dpHomOfPointsPoint_dpPointToHom, dpHomOfPointsPoint_dpPointToHom, hF]

/-- Construct a morphism `dpLocalModel R A g ⟶ X` from a natural transformation on `DPPoint`s. -/
theorem exists_dpHomOfPoints {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {g : ℕ}
    {X : Scheme.{u}}
    (F : ∀ (B : Type u) [CommRing B] [Algebra R B], DPPoint R A g B → (Spec (.of B) ⟶ X))
    (hF : ∀ (B C : Type u) [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
      (f : B →ₐ[R] C) (P : DPPoint R A g B),
      F C ⟨Module.Grassmannian.map f P.1, by rw [dpPointIdeal_map, P.2, Ideal.map_bot]⟩ =
        Spec.map (CommRingCat.ofHom (f : B →+* C)) ≫ F B P) :
    ∃ φ : dpLocalModel R A g ⟶ X,
      ∀ (B : Type u) [CommRing B] [Algebra R B] (P : DPPoint R A g B),
        dpPointToHom P ≫ φ = F B P :=
  ⟨Scheme.homOfAffinePoints (dpHomOfPointsPoint F) (dpHomOfPointsPoint_comp F hF),
    fun _ _ _ P ↦ (Scheme.comp_homOfAffinePoints _ _ _).trans (dpHomOfPointsPoint_dpPointToHom F P)⟩

/-- Transport of isotropy along a linear equivalence preserving the bilinear form. -/
theorem le_orthogonal_grassmannianCongr {B M M' : Type u} [CommRing B]
    [AddCommGroup M] [Module B M] [AddCommGroup M'] [Module B M'] {g : ℕ}
    (e : M ≃ₗ[B] M') (ω : LinearMap.BilinForm B M) (ω' : LinearMap.BilinForm B M')
    (hω : ∀ x y, ω' (e x) (e y) = ω x y) (N : Module.Grassmannian B M g) :
    (e.grassmannianCongr N).toSubmodule ≤ ω'.orthogonal (e.grassmannianCongr N).toSubmodule ↔
      N.toSubmodule ≤ ω.orthogonal N.toSubmodule := by
  rw [LinearEquiv.toSubmodule_grassmannianCongr_apply, Submodule.map_le_iff_le_comap]
  refine ⟨fun h x hx ↦ LinearMap.BilinForm.mem_orthogonal_iff.2 fun y hy ↦ ?_,
    fun h x hx ↦ LinearMap.BilinForm.mem_orthogonal_iff.2 fun y' hy' ↦ ?_⟩
  · simpa [hω] using
      LinearMap.BilinForm.mem_orthogonal_iff.1 (h hx) (e y) (Submodule.mem_map_of_mem hy)
  · rcases Submodule.mem_map.mp hy' with ⟨y, hy, rfl⟩
    simpa [hω] using LinearMap.BilinForm.mem_orthogonal_iff.1 (h hx) y hy

/-- Transport of endomorphism stability along an equivariant linear equivalence. -/
theorem mem_invtSubmodule_grassmannianCongr {B M M' : Type u} [CommRing B]
    [AddCommGroup M] [Module B M] [AddCommGroup M'] [Module B M'] {g : ℕ}
    (e : M ≃ₗ[B] M') (t : Module.End B M) (t' : Module.End B M')
    (ht : ∀ x, t' (e x) = e (t x)) (N : Module.Grassmannian B M g) :
    (e.grassmannianCongr N).toSubmodule ∈ Module.End.invtSubmodule t' ↔
      N.toSubmodule ∈ Module.End.invtSubmodule t := by
  rw [Module.End.mem_invtSubmodule, Module.End.mem_invtSubmodule,
    LinearEquiv.toSubmodule_grassmannianCongr_apply]
  refine ⟨fun h x hx ↦ ?_, fun h _ hx' ↦ ?_⟩
  · obtain ⟨y, hy, hy'⟩ := Submodule.mem_map.mp (h (Submodule.mem_map_of_mem hx))
    have hy'' : e y = e (t x) := by simpa [ht] using hy'
    change t x ∈ N.toSubmodule
    exact e.injective hy'' ▸ hy
  · rcases Submodule.mem_map.mp hx' with ⟨x, hx, rfl⟩
    exact Submodule.mem_map.mpr ⟨t x, h hx, by simp [ht]⟩

/-- Canonical `R'`-linear equivalence identifying `(R' ⊗ A) × Dual R' (R' ⊗ A)` with
`R' ⊗ (A × Dual R A)` for a finite free `R`-algebra `A`. -/
def dpBaseChangeEquiv (R R' A : Type u) [CommRing R] [CommRing R'] [Algebra R R']
    [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Free R A] :
    ((R' ⊗[R] A) × Module.Dual R' (R' ⊗[R] A)) ≃ₗ[R'] R' ⊗[R] (A × Module.Dual R A) :=
  ((LinearEquiv.refl R' (R' ⊗[R] A)).prodCongr
      (TensorProduct.isBaseChange R A R').toDualBaseChange.symm).trans
    (TensorProduct.prodRight R R' R' A (Module.Dual R A)).symm

end Lib.HilbertModularForms.Geometry.DelignePappas
