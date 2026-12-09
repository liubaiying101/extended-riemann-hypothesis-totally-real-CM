module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Tactic.Lemma

/-!
# Closed subschemes representing affine-locally ideal-cut properties

Let `P` be a property of morphisms `T ⟶ X` that is stable under precomposition, Zariski-local on the
source, and such that on every affine open `V ⊆ X` there is an ideal `I V ⊆ Γ(X, V)` with
`P (Spec R ⟶ V ⟶ X) ↔ I V ≤ ker (Γ(X, V) ⟶ R)`. Then the ideals `I V` assemble into a
quasi-coherent ideal sheaf on `X`, and the associated closed subscheme represents `P`
(`exists_isClosedImmersion_of_affine_ideals`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- Two ideals of a commutative ring that are contained in the kernels of the same ring
homomorphisms are equal. -/
lemma ideal_eq_of_forall_le_ker_iff {A : CommRingCat.{u}} {J₁ J₂ : Ideal A}
    (Q : ∀ R : CommRingCat.{u}, (A ⟶ R) → Prop)
    (h₁ : ∀ (R : CommRingCat.{u}) (φ : A ⟶ R), J₁ ≤ RingHom.ker φ.hom ↔ Q R φ)
    (h₂ : ∀ (R : CommRingCat.{u}) (φ : A ⟶ R), J₂ ≤ RingHom.ker φ.hom ↔ Q R φ) : J₁ = J₂ := by
  have key : ∀ J J' : Ideal A, (∀ (R : CommRingCat.{u}) (φ : A ⟶ R),
      J ≤ RingHom.ker φ.hom ↔ J' ≤ RingHom.ker φ.hom) → J ≤ J' := by
    intro J J' h
    have h' := (h (CommRingCat.of (A ⧸ J')) (CommRingCat.ofHom (Ideal.Quotient.mk J'))).mpr
      (by rw [CommRingCat.hom_ofHom, Ideal.mk_ker])
    rwa [CommRingCat.hom_ofHom, Ideal.mk_ker] at h'
  exact le_antisymm (key _ _ fun R φ ↦ (h₁ R φ).trans (h₂ R φ).symm)
    (key _ _ fun R φ ↦ (h₂ R φ).trans (h₁ R φ).symm)

variable {X : Scheme.{u}}

/-- The ideals cutting out `P` on affine charts are compatible with restriction to basic opens. -/
lemma map_ideal_basicOpen_of_affine_ideals (P : ∀ ⦃T : Scheme.{u}⦄, (T ⟶ X) → Prop)
    (I : ∀ V : X.affineOpens, Ideal Γ(X, V.1))
    (hI : ∀ (V : X.affineOpens) (R : CommRingCat.{u}) (φ : Γ(X, V.1) ⟶ R),
      I V ≤ RingHom.ker φ.hom ↔ P (Spec.map φ ≫ V.2.fromSpec))
    (V : X.affineOpens) (f : Γ(X, V.1)) :
    (I V).map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom = I (X.affineBasicOpen f) := by
  refine ideal_eq_of_forall_le_ker_iff
    (fun R ψ ↦ P (Spec.map ψ ≫ (X.affineBasicOpen f).2.fromSpec)) (fun R ψ ↦ ?_) (hI (X.affineBasicOpen f))
  have key : Spec.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op) ≫ V.2.fromSpec =
      (X.affineBasicOpen f).2.fromSpec :=
    IsAffineOpen.map_fromSpec V.2 (X.affineBasicOpen f).2 _
  rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, ← CommRingCat.hom_comp, hI V R _,
    Spec.map_comp, Category.assoc, key]

/-- On an affine open `W` of the source mapping into an affine open `V` of `X`, the property `P`
of the restriction is detected by the ideal `I V`. -/
lemma P_ι_comp_iff_le_ker_appLE (P : ∀ ⦃T : Scheme.{u}⦄, (T ⟶ X) → Prop)
    (hcomp : ∀ ⦃T' T : Scheme.{u}⦄ (f : T' ⟶ T) (a : T ⟶ X), P a → P (f ≫ a))
    (I : ∀ V : X.affineOpens, Ideal Γ(X, V.1))
    (hI : ∀ (V : X.affineOpens) (R : CommRingCat.{u}) (φ : Γ(X, V.1) ⟶ R),
      I V ≤ RingHom.ker φ.hom ↔ P (Spec.map φ ≫ V.2.fromSpec))
    {T : Scheme.{u}} (a : T ⟶ X) (V : X.affineOpens) {W : T.Opens} (hW : IsAffineOpen W)
    (e : W ≤ a ⁻¹ᵁ V.1) :
    P (W.ι ≫ a) ↔ I V ≤ RingHom.ker (a.appLE V.1 W e).hom := by
  rw [hI V _ (a.appLE V.1 W e), IsAffineOpen.SpecMap_appLE_fromSpec a V.2 hW e]
  constructor
  · intro h
    have h' := hcomp hW.isoSpec.inv _ h
    rwa [IsAffineOpen.isoSpec_inv_ι_assoc] at h'
  · intro h
    have h' := hcomp hW.isoSpec.hom _ h
    rwa [IsAffineOpen.isoSpec_hom_fromSpec_assoc] at h'

/-- The property `P` of a morphism `a : T ⟶ X` is equivalent to the ideals `I V` being killed by
all the comorphisms `a.app V`. -/
lemma P_iff_forall_le_ker_app (P : ∀ ⦃T : Scheme.{u}⦄, (T ⟶ X) → Prop)
    (hcomp : ∀ ⦃T' T : Scheme.{u}⦄ (f : T' ⟶ T) (a : T ⟶ X), P a → P (f ≫ a))
    (hlocal : ∀ ⦃T : Scheme.{u}⦄ (a : T ⟶ X), (∀ x : T, ∃ U : T.Opens, x ∈ U ∧ P (U.ι ≫ a)) → P a)
    (I : ∀ V : X.affineOpens, Ideal Γ(X, V.1))
    (hI : ∀ (V : X.affineOpens) (R : CommRingCat.{u}) (φ : Γ(X, V.1) ⟶ R),
      I V ≤ RingHom.ker φ.hom ↔ P (Spec.map φ ≫ V.2.fromSpec))
    {T : Scheme.{u}} (a : T ⟶ X) :
    P a ↔ ∀ V : X.affineOpens, I V ≤ RingHom.ker (a.app V.1).hom := by
  constructor
  · intro hP V r hr
    rw [RingHom.mem_ker]
    refine T.sheaf.eq_of_locally_eq' (fun W : {W : T.affineOpens // W.1 ≤ a ⁻¹ᵁ V.1} ↦ W.1.1)
      (a ⁻¹ᵁ V.1) (fun W ↦ homOfLE W.2) ?_ _ _ fun W ↦ ?_
    · intro x hx
      obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
        T.isBasis_affineOpens.exists_subset_of_mem_open hx (a ⁻¹ᵁ V.1).2
      exact Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, hWV⟩, hxW⟩
    · have h := (P_ι_comp_iff_le_ker_appLE P hcomp I hI a V W.1.2 W.2).mp (hcomp _ _ hP) hr
      rw [RingHom.mem_ker] at h
      exact h.trans (map_zero _).symm
  · intro h
    refine hlocal a fun x ↦ ?_
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (a x)) isOpen_univ
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
      T.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ a ⁻¹ᵁ V from hxV) (a ⁻¹ᵁ V).2
    have hW' : IsAffineOpen W := hW
    have hWV' : W ≤ a ⁻¹ᵁ V := hWV
    refine ⟨W, hxW, (P_ι_comp_iff_le_ker_appLE P hcomp I hI a ⟨V, hV⟩ hW' hWV').mpr fun r hr ↦ ?_⟩
    have h0 : (a.app V).hom r = 0 := h ⟨V, hV⟩ hr
    have hc : a.app V ≫ T.presheaf.map (homOfLE hWV').op = a.appLE V W hWV' := by
      rw [← a.appLE_eq_app, Scheme.Hom.appLE_map]
    rw [RingHom.mem_ker, ← hc, CommRingCat.hom_comp, RingHom.comp_apply, h0, map_zero]

/-- A property of morphisms into `X` that is stable under precomposition, Zariski-local on the source,
and cut out by an ideal on every affine chart of `X`, is represented by a closed subscheme of `X`. -/
theorem exists_isClosedImmersion_of_affine_ideals {X : Scheme.{u}}
    (P : ∀ ⦃T : Scheme.{u}⦄, (T ⟶ X) → Prop)
    (hcomp : ∀ ⦃T' T : Scheme.{u}⦄ (f : T' ⟶ T) (a : T ⟶ X), P a → P (f ≫ a))
    (hlocal : ∀ ⦃T : Scheme.{u}⦄ (a : T ⟶ X), (∀ x : T, ∃ U : T.Opens, x ∈ U ∧ P (U.ι ≫ a)) → P a)
    (haff : ∀ V : X.affineOpens, ∃ I : Ideal Γ(X, V.1), ∀ (R : CommRingCat.{u}) (φ : Γ(X, V.1) ⟶ R),
      I ≤ RingHom.ker φ.hom ↔ P (Spec.map φ ≫ V.2.fromSpec)) :
    ∃ (H : Scheme.{u}) (ι : H ⟶ X), IsClosedImmersion ι ∧
      ∀ ⦃T : Scheme.{u}⦄ (a : T ⟶ X), P a ↔ ∃ a' : T ⟶ H, a' ≫ ι = a := by
  choose I hI using haff
  let ℐ : X.IdealSheafData :=
    { ideal := I
      map_ideal_basicOpen := map_ideal_basicOpen_of_affine_ideals P I hI }
  refine ⟨ℐ.subscheme, ℐ.subschemeι, inferInstance, fun T a ↦ ?_⟩
  rw [P_iff_forall_le_ker_app P hcomp hlocal I hI a]
  constructor
  · intro h
    have hle : ℐ.subschemeι.ker ≤ a.ker := by
      rw [ℐ.ker_subschemeι]
      exact Scheme.IdealSheafData.le_ofIdeals_iff.mpr h
    exact ⟨IsClosedImmersion.lift ℐ.subschemeι a hle, IsClosedImmersion.lift_fac _ _ _⟩
  · rintro ⟨a', rfl⟩ V
    have hle := a'.le_ker_comp ℐ.subschemeι
    rw [ℐ.ker_subschemeι] at hle
    exact (hle V).trans ((a' ≫ ℐ.subschemeι).ideal_ker_le V)

end Lib.HilbertModularForms.Geometry.Crystalline
