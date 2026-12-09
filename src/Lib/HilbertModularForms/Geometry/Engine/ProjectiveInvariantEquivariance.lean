module

public import Lib.HilbertModularForms.Geometry.Engine.ProjectiveInvariantMap
import Mathlib.Tactic.Lemma

/-!
# `G`-Invariance of `projToVeronese`

Proves `projPermAction_hom_comp_projToVeronese`: `projToVeronese O κ G vg` is invariant under
`projPermAction O κ G`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization MvPolynomial
  TauCeti.MvPolynomial

namespace Lib.HilbertModularForms.Geometry.Engine

attribute [local instance] MvPolynomial.gradedAlgebra

section Equivariance

variable (O κ G : Type) [CommRing O] [Group G] [MulAction G κ] [Fintype G]
  (vg : GradedVeroneseData O κ G)

private lemma exists_awayι_equivOfEq {f₁ f₂ : MvPolynomial κ O} {d : ℕ} (hd : 0 < d)
    (h₁ : f₁ ∈ homogeneousSubmodule κ O d) (h₂ : f₂ ∈ homogeneousSubmodule κ O d)
    (he : f₁ = f₂) :
    ∃ e : Away (homogeneousSubmodule κ O) f₁ ≃+* Away (homogeneousSubmodule κ O) f₂,
      (∀ (a : MvPolynomial κ O) (ha : a ∈ homogeneousSubmodule κ O (1 • d)),
        e (Away.mk _ h₁ 1 a ha) = Away.mk _ h₂ 1 a ha) ∧
      (∀ r : O, e (algebraMap O _ r) = algebraMap O _ r) ∧
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫
          Proj.awayι (homogeneousSubmodule κ O) f₁ h₁ hd =
        Proj.awayι (homogeneousSubmodule κ O) f₂ h₂ hd := by
  subst he
  exact ⟨RingEquiv.refl _, fun _ _ ↦ rfl, fun _ ↦ rfl, by simp⟩

omit [Group G] [MulAction G κ] [Fintype G] in
private lemma algebraMap_away_eq_mk_zero {f : MvPolynomial κ O} {d : ℕ}
    (hf : f ∈ homogeneousSubmodule κ O d) (r : O)
    (hzero : C r ∈ homogeneousSubmodule κ O (0 • d)) :
    algebraMap O (Away (homogeneousSubmodule κ O) f) r = Away.mk _ hf 0 (C r) hzero := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_algebraMap, Away.val_mk,
    IsScalarTower.algebraMap_apply O (MvPolynomial κ O) _, ← Localization.mk_one_eq_algebraMap]
  simp only [pow_zero]
  rfl

/-- `projToVeronese` is `G`-invariant for `projPermAction O κ G`. -/
@[reassoc]
theorem projPermAction_hom_comp_projToVeronese (g : G) :
    (projPermAction O κ G g).asIso.hom ≫ projToVeronese O κ G vg =
      projToVeronese O κ G vg := by
  refine (vgOpenCover O κ G vg).hom_ext _ _ fun (t : vg.T) ↦ ?_
  change Proj.awayι (homogeneousSubmodule κ O) (vgElem O κ G vg t) (vgElem_mem O κ G vg t) vg.hD ≫
      (projPermAction O κ G g).asIso.hom ≫ projToVeronese O κ G vg =
    Proj.awayι (homogeneousSubmodule κ O) (vgElem O κ G vg t) (vgElem_mem O κ G vg t) vg.hD ≫
      projToVeronese O κ G vg
  let ePerm := MulAction.toPermHom G κ g⁻¹
  let F := mvGradedRename O κ ePerm
  have hfix (s : vg.T) : F (vgElem O κ G vg s) = vgElem O κ G vg s := by
    let := mvPolyAction O κ G
    have hinv := (vg.gens s).1.2 g⁻¹
    change (rename (fun x ↦ g⁻¹ • x)) (vgElem O κ G vg s) = vgElem O κ G vg s
    simpa [mvPolyAction_smul_def, vgElem] using hinv
  obtain ⟨eEq, he_mk, he_alg, he_ι⟩ := exists_awayι_equivOfEq O κ vg.hD
    (F.map_mem (vgElem_mem O κ G vg t)) (vgElem_mem O κ G vg t) (hfix t)
  have hL : Proj.awayι (homogeneousSubmodule κ O) (vgElem O κ G vg t)
        (vgElem_mem O κ G vg t) vg.hD ≫
      (projPermAction O κ G g).asIso.hom =
      Spec.map (CommRingCat.ofHom (eEq.toRingHom.comp
          (Away.map F (vgElem O κ G vg t)))) ≫
        Proj.awayι (homogeneousSubmodule κ O) (vgElem O κ G vg t)
          (vgElem_mem O κ G vg t) vg.hD := by
    change Proj.awayι (homogeneousSubmodule κ O) (vgElem O κ G vg t)
        (vgElem_mem O κ G vg t) vg.hD ≫ projRename O κ ePerm = _
    conv_lhs => rw [← he_ι, Category.assoc]
    rw [projRename]
    have hmap := Proj.awayι_comp_map F (mvGradedRename_irrelevant_le O κ ePerm) vg.hD
      (vgElem O κ G vg t) (vgElem_mem O κ G vg t)
    erw [hmap]
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [← Category.assoc, hL, Category.assoc, awayι_comp_projToVeronese, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  have hcomp_eval : (eEq.toRingHom.comp (Away.map F (vgElem O κ G vg t))).comp
        (veroneseEval O κ G vg t) = veroneseEval O κ G vg t := by
    apply ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, veroneseEval, eval₂Hom_C, RingEquiv.toRingHom_eq_coe]
      have hmap_r : Away.map F (vgElem O κ G vg t)
          (algebraMap O (Away (homogeneousSubmodule κ O) (vgElem O κ G vg t)) r) =
          algebraMap O _ r := by
        have hzero : C r ∈ homogeneousSubmodule κ O (0 • vg.D) := by
          rw [zero_smul, mem_homogeneousSubmodule]
          exact isHomogeneous_C κ r
        have h1 := algebraMap_away_eq_mk_zero O κ (vgElem_mem O κ G vg t) r hzero
        have h2 := algebraMap_away_eq_mk_zero O κ (F.map_mem (vgElem_mem O κ G vg t)) r hzero
        rw [h1]
        change _ = (algebraMap O (Away (homogeneousSubmodule κ O)
          (F.toRingHom (vgElem O κ G vg t)))) r
        rw [h2, Away.map_mk]
        congr 1; simp [F, mvGradedRename]
      rw [hmap_r]
      exact (he_alg r : _)
    · intro s
      simp only [RingHom.comp_apply, veroneseEval, eval₂Hom_X', RingEquiv.toRingHom_eq_coe]
      rw [Away.map_mk]
      have he_eq : Away.mk (homogeneousSubmodule κ O) (F.map_mem (vgElem_mem O κ G vg t)) 1
          (F (vgElem O κ G vg s)) (F.map_mem (by simpa using vgElem_mem O κ G vg s)) =
          Away.mk (homogeneousSubmodule κ O) (F.map_mem (vgElem_mem O κ G vg t)) 1
            (vgElem O κ G vg s) (by simpa using vgElem_mem O κ G vg s) := by
        congr 1; exact hfix s
      rw [he_eq]
      exact (he_mk (vgElem O κ G vg s) (by simpa using vgElem_mem O κ G vg s) : _)
  have hunit : (eEq.toRingHom.comp (Away.map F (vgElem O κ G vg t))).comp
      (veroneseLift O κ G vg t) = veroneseLift O κ G vg t := by
    rw [veroneseLift, awayLift_comp_ringHom (homogeneousSubmodule vg.T O) (d := 1) (mem_X O t)]
    congr 1
  exact congrArg CommRingCat.ofHom hunit

end Equivariance

end Lib.HilbertModularForms.Geometry.Engine
