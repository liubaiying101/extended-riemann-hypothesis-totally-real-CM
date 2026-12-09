module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GoodReductionCover.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCodim.OrbitAugClosure
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.YOrbPoint

/-!
# Orbit Cusp Dichotomy on `Z_{c₀}`, `Y_orb(c₀, T)`, and `Y_orb^μ(c₀)`

Instantiates `forall_not_mem_cuspLocus_of_exists` on `orbitAugScheme M 𝔫 c₀`
and descends along `orbitAugToBase M 𝔫 c₀` to obtain:
1. `orbitBase_cusp_dichotomy` on `Z_{c₀}`;
2. `yOrbOfField_cusp_dichotomy` for any `D : OrbitFieldData M 𝔫 c₀`, specialized to both
   `yOrb_cusp_dichotomy` (generic `T`) and `yOrbμ_cusp_dichotomy` (twisted `L^μ`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm New New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section CuspDichotomy

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

theorem orbitAug_forall_not_mem_cuspLocus_of_exists (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (y : orbitAugScheme M 𝔫 c₀)
    (j₁ : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    (h₁ : (rmAugProjNull (M.C_aug (orbitClass 𝔫 c₀ j₁.2))).left
        (((orbitAugClosure M 𝔫 c₀).proj j₁).left y) ∉
      rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j₁.2)))
    (j₀ : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    (rmAugProjNull (M.C_aug (orbitClass 𝔫 c₀ j₀.2))).left
        (((orbitAugClosure M 𝔫 c₀).proj j₀).left y) ∉
      rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j₀.2)) := by
  have : LocallyOfFiniteType (orbitAugBase M 𝔫 c₀) := locallyOfFiniteType_orbitAugBase M 𝔫 c₀
  have : IsReduced (orbitAugScheme M 𝔫 c₀) := (orbitAugClosure M 𝔫 c₀).isSeparatingFamily.1
  obtain ⟨τ₁, -, hηY⟩ := exists_generic_orbitAugClosure M 𝔫 c₀
  exact forall_not_mem_cuspLocus_of_exists M (orbitAugBase M 𝔫 c₀) hηY
    (fun j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫 ↦ orbitClass 𝔫 c₀ j.2)
    (fun j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫 ↦ orbitElem M 𝔫 c₀ j.1 j.2)
    (fun j ↦ orbitElem_mem_GL2Plus M 𝔫 c₀ j.1 j.2)
    τ₁
    (fun j ↦ ((orbitAugClosure M 𝔫 c₀).proj j).left)
    (fun j ↦ by rw [← Over.comp_left, ReducedClosure.point_comp_proj]; rfl)
    (fun j ↦ isDominant_orbitAugClosure_proj M 𝔫 c₀ j)
    y j₁ h₁ j₀

theorem orbitBase_forall_not_mem_cuspLocus_of_exists (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (z : orbitBaseScheme M 𝔫 c₀)
    (j₁ : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    (h₁ : ((orbitBaseClosure M 𝔫 c₀).proj j₁).left z ∉
      rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j₁.2)))
    (j₀ : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    ((orbitBaseClosure M 𝔫 c₀).proj j₀).left z ∉
      rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j₀.2)) :=
  forall_not_mem_of_surjective (orbitAugToBase M 𝔫 c₀).left (surjective_orbitAugToBase M 𝔫 c₀)
    (fun j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫 ↦ ((orbitBaseClosure M 𝔫 c₀).proj j).left)
    (fun j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫 ↦ rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j.2)))
    (fun y j₁' h₁' j₀' ↦ by
      have hcomm (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
          ((orbitAugToBase M 𝔫 c₀).left ≫ ((orbitBaseClosure M 𝔫 c₀).proj j).left) y =
            (rmAugProjNull (M.C_aug (orbitClass 𝔫 c₀ j.2))).left
              (((orbitAugClosure M 𝔫 c₀).proj j).left y) := by
        rw [← Over.comp_left, orbitAugToBase_proj M 𝔫 c₀ j, Over.comp_left, Scheme.Hom.comp_apply]
      rw [hcomm j₀']
      rw [hcomm j₁'] at h₁'
      exact orbitAug_forall_not_mem_cuspLocus_of_exists M 𝔫 c₀ y j₁' h₁' j₀')
    z j₁ h₁ j₀

/-- **Cusp dichotomy on `Z_{c₀}`**: for every `z : orbitBaseScheme M 𝔫 c₀`, either all factor
images lie in their cusp loci or none does. -/
theorem orbitBase_cusp_dichotomy (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (z : orbitBaseScheme M 𝔫 c₀) :
    (∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
      ((orbitBaseClosure M 𝔫 c₀).proj j).left z ∈
        rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j.2))) ∨
    (∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
      ((orbitBaseClosure M 𝔫 c₀).proj j).left z ∉
        rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j.2))) := by
  by_cases h : ∃ j₁ : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
      ((orbitBaseClosure M 𝔫 c₀).proj j₁).left z ∉
        rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j₁.2))
  · obtain ⟨j₁, h₁⟩ := h
    exact Or.inr fun j₀ ↦ orbitBase_forall_not_mem_cuspLocus_of_exists M 𝔫 c₀ z j₁ h₁ j₀
  · exact Or.inl fun j ↦ not_not.mp fun hj ↦ h ⟨j, hj⟩

theorem yOrbOfField_forall_not_mem_cuspLocus_of_exists (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (D : OrbitFieldData M 𝔫 c₀)
    (x : yOrbOfField M 𝔫 c₀ D) (j₁ : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    (h₁ : yOrbFactorOfField M 𝔫 c₀ D j₁ x ∉ rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j₁.2)))
    (j₀ : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    yOrbFactorOfField M 𝔫 c₀ D j₀ x ∉ rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j₀.2)) :=
  orbitBase_forall_not_mem_cuspLocus_of_exists M 𝔫 c₀ (yOrbToBaseOfField M 𝔫 c₀ D x) j₁ h₁ j₀

/-- **Cusp dichotomy on `yOrbOfField M 𝔫 c₀ D`**: either all factor images lie in their cusp loci
or none does. -/
theorem yOrbOfField_cusp_dichotomy (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (D : OrbitFieldData M 𝔫 c₀)
    (x : yOrbOfField M 𝔫 c₀ D) :
    (∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
      yOrbFactorOfField M 𝔫 c₀ D j x ∈ rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j.2))) ∨
    (∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
      yOrbFactorOfField M 𝔫 c₀ D j x ∉ rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j.2))) :=
  orbitBase_cusp_dichotomy M 𝔫 c₀ (yOrbToBaseOfField M 𝔫 c₀ D x)

theorem yOrb_forall_not_mem_cuspLocus_of_exists (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) (x : yOrb M 𝔫 c₀ T)
    (j₁ : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    (h₁ : yOrbFactor M 𝔫 c₀ T j₁ x ∉ rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j₁.2)))
    (j₀ : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    yOrbFactor M 𝔫 c₀ T j₀ x ∉ rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j₀.2)) :=
  yOrbOfField_forall_not_mem_cuspLocus_of_exists M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T) x j₁ h₁ j₀

/-- **Cusp dichotomy on `Y_orb(c₀, T)`**. -/
theorem yOrb_cusp_dichotomy (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) (x : yOrb M 𝔫 c₀ T) :
    (∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
      yOrbFactor M 𝔫 c₀ T j x ∈ rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j.2))) ∨
    (∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
      yOrbFactor M 𝔫 c₀ T j x ∉ rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j.2))) :=
  yOrbOfField_cusp_dichotomy M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T) x

theorem yOrbμ_forall_not_mem_cuspLocus_of_exists (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (x : yOrbμ M 𝔫 c₀)
    (j₁ : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    (h₁ : yOrbFactorμ M 𝔫 c₀ j₁ x ∉ rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j₁.2)))
    (j₀ : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    yOrbFactorμ M 𝔫 c₀ j₀ x ∉ rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j₀.2)) :=
  yOrbOfField_forall_not_mem_cuspLocus_of_exists M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀) x j₁ h₁ j₀

/-- **Cusp dichotomy on `Y_orb^μ(c₀) = Norm_{Z_{c₀}}(L^μ)`**. -/
theorem yOrbμ_cusp_dichotomy (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (x : yOrbμ M 𝔫 c₀) :
    (∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
      yOrbFactorμ M 𝔫 c₀ j x ∈ rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j.2))) ∨
    (∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
      yOrbFactorμ M 𝔫 c₀ j x ∉ rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j.2))) :=
  yOrbOfField_cusp_dichotomy M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀) x

end CuspDichotomy

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
