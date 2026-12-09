module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1DualNumPicAux1
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1DualNumPicAux2
import Mathlib.Tactic.Lemma

/-!
# Dual-Number Sections Equivalence on Arbitrary Opens

Over a field `K` and a scheme `X` over `Spec K`:
- `dualNumberToSections_bijective_of_open`: `dualNumberToSections K X W : (Γ(X, W))[ε] →+* Γ(X[ε], π⁻¹ W)`
  is bijective for every open `W : X.Opens` (by gluing from affine opens).
- `dualNumberSectionsEquiv`: the resulting `RingEquiv` `(Γ(X, W))[ε] ≃+* Γ(X[ε], π⁻¹ W)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite DualNumber TrivSqZeroExt
open TopologicalSpace TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section DualNumberSections

variable (K : Type) [Field K] (X : Scheme.{0}) [X.Over (Spec (.of K))]

private lemma sheaf_ext_of_affine {Y : Scheme.{0}} {W : Y.Opens} (a b : Γ(Y, W))
    (h : ∀ (V : Y.Opens) (_ : IsAffineOpen V) (hV : V ≤ W),
      (Y.presheaf.map (homOfLE hV).op).hom a = (Y.presheaf.map (homOfLE hV).op).hom b) :
    a = b := by
  apply TopCat.Presheaf.section_ext ⟨(𝟙_ Y.Modules).presheaf, (𝟙_ Y.Modules).isSheaf⟩ W
  intro pt hpt
  obtain ⟨_, ⟨V, hV, rfl⟩, hptV, hVW⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hpt W.isOpen
  rw [← TopCat.Presheaf.germ_res_apply (𝟙_ Y.Modules).presheaf (homOfLE hVW) pt hptV a,
    ← TopCat.Presheaf.germ_res_apply (𝟙_ Y.Modules).presheaf (homOfLE hVW) pt hptV b]
  exact congrArg (TopCat.Presheaf.germ (𝟙_ Y.Modules).presheaf V pt hptV) (h V hV hVW)

private lemma dualNumberToSections_natural_split (U V : X.Opens) (j : V ⟶ U)
    (x : (Γ(X, U))[ε]) :
    ((dualNumberDeformationScheme K X).presheaf.map
        ((Opens.map (dualNumberDeformationProj K X).base).map j).op).hom
        (dualNumberToSections K X U x) =
      dualNumberToSections K X V
        (inl ((X.presheaf.map j.op).hom x.fst) + inr ((X.presheaf.map j.op).hom x.snd)) := by
  have hn := RingHom.congr_fun (dualNumberToSections_natural K X j) x
  have hx : x = inl x.fst + inl x.snd * ε := by ext <;> simp
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hn
  conv_rhs at hn =>
    rw [hx, map_add, map_mul, AlgHom.dualNumberMap_inl, AlgHom.dualNumberMap_inl,
      AlgHom.dualNumberMap_eps]
  exact hn.trans (congrArg (dualNumberToSections K X V) (by ext <;> simp))

/-- For every open `W : X.Opens`, `dualNumberToSections K X W` is bijective. -/
lemma dualNumberToSections_bijective_of_open (W : X.Opens) :
    Function.Bijective (dualNumberToSections K X W) := by
  let π := dualNumberDeformationProj K X
  let Xε := dualNumberDeformationScheme K X
  let I := { U : X.Opens // IsAffineOpen U ∧ U ≤ W }
  let cov : I → X.Opens := fun i ↦ i.1
  have hcov : W ≤ ⨆ i : I, cov i := fun x hxW ↦ by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxW W.isOpen
    exact Opens.mem_iSup.mpr ⟨⟨U, hU, hUW⟩, hxU⟩
  let covε : I → Xε.Opens := fun i ↦ π ⁻¹ᵁ (cov i)
  have hcovε : π ⁻¹ᵁ W ≤ ⨆ i : I, covε i := fun z hz ↦ by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov hz)
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  let eAff (i : I) : (Γ(X, cov i))[ε] ≃+* Γ(Xε, covε i) :=
    RingEquiv.ofBijective _ (bijective_dualNumberToSections K X i.2.1)
  refine ⟨fun x y hxy ↦ ?_, fun s ↦ ?_⟩
  · have haff (V : X.Opens) (hV : IsAffineOpen V) (hVW : V ≤ W) :
        (X.presheaf.map (homOfLE hVW).op).hom x.fst =
          (X.presheaf.map (homOfLE hVW).op).hom y.fst ∧
        (X.presheaf.map (homOfLE hVW).op).hom x.snd =
          (X.presheaf.map (homOfLE hVW).op).hom y.snd := by
      let eV : (Γ(X, V))[ε] ≃+* Γ(Xε, π ⁻¹ᵁ V) :=
        RingEquiv.ofBijective _ (bijective_dualNumberToSections K X hV)
      have hres := congrArg (Xε.presheaf.map ((Opens.map π.base).map (homOfLE hVW)).op).hom hxy
      rw [dualNumberToSections_natural_split, dualNumberToSections_natural_split] at hres
      have hinj := eV.injective hres
      exact ⟨by simpa using congrArg TrivSqZeroExt.fst hinj,
        by simpa using congrArg TrivSqZeroExt.snd hinj⟩
    exact TrivSqZeroExt.ext
      (sheaf_ext_of_affine x.fst y.fst fun V hV hVW ↦ (haff V hV hVW).1)
      (sheaf_ext_of_affine x.snd y.snd fun V hV hVW ↦ (haff V hV hVW).2)
  · let xi (i : I) : (Γ(X, cov i))[ε] :=
      (eAff i).symm ((Xε.presheaf.map ((Opens.map π.base).map (homOfLE i.2.2)).op).hom s)
    have hcomp_aff (i j : I) (V : X.Opens) (hV : IsAffineOpen V) (hVij : V ≤ cov i ⊓ cov j) :
        (X.presheaf.map (homOfLE (hVij.trans inf_le_left)).op).hom (xi i).fst =
          (X.presheaf.map (homOfLE (hVij.trans inf_le_right)).op).hom (xi j).fst ∧
        (X.presheaf.map (homOfLE (hVij.trans inf_le_left)).op).hom (xi i).snd =
          (X.presheaf.map (homOfLE (hVij.trans inf_le_right)).op).hom (xi j).snd := by
      have hVi : V ≤ cov i := hVij.trans inf_le_left
      have hVj : V ≤ cov j := hVij.trans inf_le_right
      let eV : (Γ(X, V))[ε] ≃+* Γ(Xε, π ⁻¹ᵁ V) :=
        RingEquiv.ofBijective _ (bijective_dualNumberToSections K X hV)
      have hres_eq : eV (inl ((X.presheaf.map (homOfLE hVi).op).hom (xi i).fst) +
            inr ((X.presheaf.map (homOfLE hVi).op).hom (xi i).snd)) =
          eV (inl ((X.presheaf.map (homOfLE hVj).op).hom (xi j).fst) +
            inr ((X.presheaf.map (homOfLE hVj).op).hom (xi j).snd)) := by
        change dualNumberToSections K X V _ = dualNumberToSections K X V _
        rw [← dualNumberToSections_natural_split K X (cov i) V (homOfLE hVi) (xi i),
          ← dualNumberToSections_natural_split K X (cov j) V (homOfLE hVj) (xi j)]
        change (Xε.presheaf.map ((Opens.map π.base).map (homOfLE hVi)).op).hom (eAff i (xi i)) =
          (Xε.presheaf.map ((Opens.map π.base).map (homOfLE hVj)).op).hom (eAff j (xi j))
        dsimp only [xi]
        rw [(eAff i).apply_symm_apply, (eAff j).apply_symm_apply,
          ← ConcreteCategory.comp_apply, ← Xε.presheaf.map_comp,
          ← ConcreteCategory.comp_apply, ← Xε.presheaf.map_comp]
        rfl
      have hinj := eV.injective hres_eq
      exact ⟨by simpa using congrArg TrivSqZeroExt.fst hinj,
        by simpa using congrArg TrivSqZeroExt.snd hinj⟩
    have hcomp_xi (i j : I) :
        (X.presheaf.map (Opens.infLELeft (cov i) (cov j)).op).hom (xi i).fst =
          (X.presheaf.map (Opens.infLERight (cov i) (cov j)).op).hom (xi j).fst ∧
        (X.presheaf.map (Opens.infLELeft (cov i) (cov j)).op).hom (xi i).snd =
          (X.presheaf.map (Opens.infLERight (cov i) (cov j)).op).hom (xi j).snd := by
      refine ⟨sheaf_ext_of_affine _ _ fun V hV hVij ↦ ?_,
          sheaf_ext_of_affine _ _ fun V hV hVij ↦ ?_⟩ <;>
        · rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp,
            ← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
          first | exact (hcomp_aff i j V hV hVij).1 | exact (hcomp_aff i j V hV hVij).2
    obtain ⟨a, ha, -⟩ := TopCat.Sheaf.existsUnique_gluing'
      (⟨(𝟙_ X.Modules).presheaf, (𝟙_ X.Modules).isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
      cov W (fun i ↦ homOfLE i.2.2) hcov (fun i ↦ (xi i).fst) fun i j ↦ (hcomp_xi i j).1
    obtain ⟨b, hb, -⟩ := TopCat.Sheaf.existsUnique_gluing'
      (⟨(𝟙_ X.Modules).presheaf, (𝟙_ X.Modules).isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
      cov W (fun i ↦ homOfLE i.2.2) hcov (fun i ↦ (xi i).snd) fun i j ↦ (hcomp_xi i j).2
    let a' : Γ(X, W) := a
    let b' : Γ(X, W) := b
    refine ⟨inl a' + inr b', ?_⟩
    apply TopCat.Presheaf.section_ext
      ⟨(𝟙_ Xε.Modules).presheaf, (𝟙_ Xε.Modules).isSheaf⟩ (π ⁻¹ᵁ W)
    intro z hz
    obtain ⟨i, hzi⟩ := Opens.mem_iSup.mp (hcovε hz)
    have hres : (Xε.presheaf.map ((Opens.map π.base).map (homOfLE i.2.2)).op).hom
          (dualNumberToSections K X W (inl a' + inr b')) =
        (Xε.presheaf.map ((Opens.map π.base).map (homOfLE i.2.2)).op).hom s := by
      rw [dualNumberToSections_natural_split]
      have hfst : (inl a' + inr b' : (Γ(X, W))[ε]).fst = a' := by simp
      have hsnd : (inl a' + inr b' : (Γ(X, W))[ε]).snd = b' := by simp
      have ha' : (X.presheaf.map (homOfLE i.2.2).op).hom a' = (xi i).fst := ha i
      have hb' : (X.presheaf.map (homOfLE i.2.2).op).hom b' = (xi i).snd := hb i
      rw [hfst, hsnd, ha', hb', show inl (xi i).fst + inr (xi i).snd = xi i from by ext <;> simp]
      exact (eAff i).apply_symm_apply _
    erw [← TopCat.Presheaf.germ_res_apply (𝟙_ Xε.Modules).presheaf
        ((Opens.map π.base).map (homOfLE i.2.2)) z hzi,
      ← TopCat.Presheaf.germ_res_apply (𝟙_ Xε.Modules).presheaf
        ((Opens.map π.base).map (homOfLE i.2.2)) z hzi]
    exact congrArg (TopCat.Presheaf.germ (𝟙_ Xε.Modules).presheaf (covε i) z hzi) hres

/-- Canonical ring isomorphism `(Γ(X, W))[ε] ≃+* Γ(X[ε], π⁻¹ W)` for every open `W : X.Opens`. -/
def dualNumberSectionsEquiv (W : X.Opens) :
    (Γ(X, W))[ε] ≃+*
      Γ(dualNumberDeformationScheme K X, dualNumberDeformationProj K X ⁻¹ᵁ W) :=
  RingEquiv.ofBijective (dualNumberToSections K X W) (dualNumberToSections_bijective_of_open K X W)

@[simp]
lemma dualNumberSectionsEquiv_apply (W : X.Opens) (x : (Γ(X, W))[ε]) :
    dualNumberSectionsEquiv K X W x = dualNumberToSections K X W x := rfl

lemma dualNumberSectionsEquiv_symm_inl (W : X.Opens) (a : Γ(X, W)) :
    (dualNumberSectionsEquiv K X W).symm ((dualNumberDeformationProj K X).app W a) = inl a :=
  (dualNumberSectionsEquiv K X W).symm_apply_eq.mpr (dualNumberToSections_inl K X W a).symm

lemma dualNumberSectionsEquiv_symm_eps (W : X.Opens) :
    letI := dualNumberOver K X
    (dualNumberSectionsEquiv K X W).symm
        (((dualNumberDeformationScheme K X).baseRingToStructurePresheaf K[ε] |>.app
          (op (dualNumberDeformationProj K X ⁻¹ᵁ W))).hom ε) = ε :=
  (dualNumberSectionsEquiv K X W).symm_apply_eq.mpr (dualNumberToSections_eps K X W).symm

lemma dualNumberSectionsEquiv_symm_natural {U V : X.Opens} (i : V ⟶ U)
    (s : Γ(dualNumberDeformationScheme K X, dualNumberDeformationProj K X ⁻¹ᵁ U)) :
    (dualNumberSectionsEquiv K X V).symm
        (((dualNumberDeformationScheme K X).presheaf.map
          ((TopologicalSpace.Opens.map (dualNumberDeformationProj K X).base).map i).op).hom s) =
      inl ((X.presheaf.map i.op).hom ((dualNumberSectionsEquiv K X U).symm s).fst) +
        inr ((X.presheaf.map i.op).hom ((dualNumberSectionsEquiv K X U).symm s).snd) := by
  refine (dualNumberSectionsEquiv K X V).injective ?_
  rw [(dualNumberSectionsEquiv K X V).apply_symm_apply, dualNumberSectionsEquiv_apply,
    ← dualNumberToSections_natural_split K X U V i ((dualNumberSectionsEquiv K X U).symm s)]
  rw [← dualNumberSectionsEquiv_apply K X U, (dualNumberSectionsEquiv K X U).apply_symm_apply]

end DualNumberSections

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
