module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CodimFrame.CodimTwo
public import Lib.HilbertModularForms.Silliman.ConstTerm.CodimFrame.CuspLocus
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitAbelianOpen
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCodim.CuspDichotomy
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.YOrbPoint
import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactKrullAux
import Mathlib.Tactic.HaveI

/-!
# Abelian Open and Codimension `≥ 2` on `Y_orb` and `Y_orb^μ`

Proved once for any `D : OrbitFieldData M 𝔫 c₀` (`*OfField`), then specialized both to any
untwisted torsion family `T` (`yOrbAbelianOpen`, `two_le_coheight_yOrb_boundary`, …) and to the
twisted `μ`-model field `L^μ` (`yOrbAbelianOpenμ`, `two_le_coheight_yOrbμ_boundary`, …).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm New New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section YOrbAbelianOpenOfField

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma mem_finset_inf_opens {α : Type*} {X : Scheme.{0}} [DecidableEq α]
    (s : Finset α) (f : α → X.Opens) (x : X) :
    x ∈ s.inf f ↔ ∀ a ∈ s, x ∈ f a := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.inf_insert]
    change (x ∈ f a ∧ x ∈ s.inf f) ↔ ∀ b ∈ insert a s, x ∈ f b
    rw [ih]; simp only [Finset.mem_insert, forall_eq_or_imp]

/-- Strictly `OrbitG0`-invariant abelian open subscheme `⋂_j π_j⁻¹(C0_aug \ cusps)` of
`yOrbOfField M 𝔫 c₀ D`. -/
def yOrbAbelianOpenOfField (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (D : OrbitFieldData M 𝔫 c₀) : (yOrbOfField M 𝔫 c₀ D).Opens :=
  letI : DecidableEq (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Classical.decEq _
  letI : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  Finset.univ.inf fun j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫 ↦
    yOrbFactorOfField M 𝔫 c₀ D j ⁻¹ᵁ rmAugCuspLocusCompl (M.C0_aug (orbitClass 𝔫 c₀ j.2))

theorem mem_yOrbAbelianOpenOfField_iff (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (D : OrbitFieldData M 𝔫 c₀)
    (x : yOrbOfField M 𝔫 c₀ D) :
    x ∈ yOrbAbelianOpenOfField M 𝔫 c₀ D ↔
      ∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
        yOrbFactorOfField M 𝔫 c₀ D j x ∈ rmAugCuspLocusCompl (M.C0_aug (orbitClass 𝔫 c₀ j.2)) := by
  classical
  let : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  dsimp only [yOrbAbelianOpenOfField]
  rw [mem_finset_inf_opens]
  simp only [Finset.mem_univ, forall_true_left, Scheme.Hom.mem_preimage]

theorem yOrbAbelianOpenOfField_eq_preimage (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (D : OrbitFieldData M 𝔫 c₀) :
    yOrbAbelianOpenOfField M 𝔫 c₀ D =
      yOrbToBaseOfField M 𝔫 c₀ D ⁻¹ᵁ orbitBaseAbelianOpen M 𝔫 c₀ := by
  apply SetLike.ext; intro x
  rw [mem_yOrbAbelianOpenOfField_iff, Scheme.Hom.mem_preimage, mem_orbitBaseAbelianOpen_iff]
  rfl

theorem yOrbAbelianOpenOfField_le_preimage (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (D : OrbitFieldData M 𝔫 c₀)
    (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    yOrbAbelianOpenOfField M 𝔫 c₀ D ≤
      yOrbFactorOfField M 𝔫 c₀ D j ⁻¹ᵁ rmAugCuspLocusCompl (M.C0_aug (orbitClass 𝔫 c₀ j.2)) :=
  fun x hx ↦ (mem_yOrbAbelianOpenOfField_iff M 𝔫 c₀ D x).mp hx j

theorem yOrbActOfField_preimage_abelianOpen (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (D : OrbitFieldData M 𝔫 c₀)
    (h : OrbitG0 M 𝔫 c₀) :
    (yOrbActOfField M 𝔫 c₀ D h).asIso.hom ⁻¹ᵁ yOrbAbelianOpenOfField M 𝔫 c₀ D =
      yOrbAbelianOpenOfField M 𝔫 c₀ D := by
  rw [yOrbAbelianOpenOfField_eq_preimage]
  apply SetLike.ext; intro x
  change yOrbToBaseOfField M 𝔫 c₀ D (yOrbActHomOfField M 𝔫 c₀ D h x) ∈
      orbitBaseAbelianOpen M 𝔫 c₀ ↔
    yOrbToBaseOfField M 𝔫 c₀ D x ∈ orbitBaseAbelianOpen M 𝔫 c₀
  rw [← Scheme.Hom.comp_apply, yOrbActHomOfField_toBase, Scheme.Hom.comp_apply]
  exact SetLike.ext_iff.mp (orbitBaseAct_preimage_abelianOpen M 𝔫 c₀ h)
    (yOrbToBaseOfField M 𝔫 c₀ D x)

theorem isInvariant_yOrbAbelianOpenOfField (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (D : OrbitFieldData M 𝔫 c₀) :
    (yOrbAbelianOpenOfField M 𝔫 c₀ D).IsInvariant (yOrbActOfField M 𝔫 c₀ D) :=
  Scheme.Opens.isInvariant_iff.mpr fun h ↦ yOrbActOfField_preimage_abelianOpen M 𝔫 c₀ D h

theorem genericPoint_mem_yOrbAbelianOpenOfField (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (D : OrbitFieldData M 𝔫 c₀) :
    letI : AlgebraicGeometry.IsIntegral (yOrbOfField M 𝔫 c₀ D) := isIntegral_yOrbOfField M 𝔫 c₀ D
    genericPoint (yOrbOfField M 𝔫 c₀ D) ∈ yOrbAbelianOpenOfField M 𝔫 c₀ D := by
  let : AlgebraicGeometry.IsIntegral (yOrbOfField M 𝔫 c₀ D) := isIntegral_yOrbOfField M 𝔫 c₀ D
  rw [mem_yOrbAbelianOpenOfField_iff]; intro j
  let c_q := orbitClass 𝔫 c₀ j.2
  rw [← yOrbPtOfField_genericPoint M 𝔫 c₀ D, ← Scheme.Hom.comp_apply, yOrbPtOfField_factor,
    ← rmAugNullMapToC0_comp_ηU (M.X c_q) (M.C0_aug c_q), Scheme.Hom.comp_apply]
  change ((M.C0_aug c_q).proj ()).left (rmAugNullMapToC0 (M.X c_q) (M.C0_aug c_q) _) ∉
    rmAugCuspCharLocus M.OGlob _
  rw [← Scheme.Hom.comp_apply, rmAugNullMapToC0_comp_proj]
  exact rmAugNullMap_disjoint_rmAugCuspCharLocus (M.X c_q) _

theorem nonempty_yOrbAbelianOpenOfField (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (D : OrbitFieldData M 𝔫 c₀) :
    (yOrbAbelianOpenOfField M 𝔫 c₀ D : Set (yOrbOfField M 𝔫 c₀ D)).Nonempty :=
  letI : AlgebraicGeometry.IsIntegral (yOrbOfField M 𝔫 c₀ D) := isIntegral_yOrbOfField M 𝔫 c₀ D
  ⟨genericPoint (yOrbOfField M 𝔫 c₀ D), genericPoint_mem_yOrbAbelianOpenOfField M 𝔫 c₀ D⟩

theorem dense_yOrbAbelianOpenOfField (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (D : OrbitFieldData M 𝔫 c₀) :
    Dense (yOrbAbelianOpenOfField M 𝔫 c₀ D : Set (yOrbOfField M 𝔫 c₀ D)) :=
  letI : AlgebraicGeometry.IsIntegral (yOrbOfField M 𝔫 c₀ D) := isIntegral_yOrbOfField M 𝔫 c₀ D
  (yOrbAbelianOpenOfField M 𝔫 c₀ D).isOpen.dense (nonempty_yOrbAbelianOpenOfField M 𝔫 c₀ D)

theorem forall_mem_cuspLocus_of_not_mem_yOrbAbelianOpenOfField
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (D : OrbitFieldData M 𝔫 c₀) {x : yOrbOfField M 𝔫 c₀ D}
    (hx : x ∉ yOrbAbelianOpenOfField M 𝔫 c₀ D) :
    ∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
      yOrbFactorOfField M 𝔫 c₀ D j x ∈ rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j.2)) :=
  (yOrbOfField_cusp_dichotomy M 𝔫 c₀ D x).resolve_right fun hall ↦
    hx ((mem_yOrbAbelianOpenOfField_iff M 𝔫 c₀ D x).mpr hall)

theorem yOrbBaseOfField_genericPoint (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (D : OrbitFieldData M 𝔫 c₀) :
    letI : AlgebraicGeometry.IsIntegral (yOrbOfField M 𝔫 c₀ D) := isIntegral_yOrbOfField M 𝔫 c₀ D
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    yOrbBaseOfField M 𝔫 c₀ D (genericPoint (yOrbOfField M 𝔫 c₀ D)) =
      genericPoint (Spec (.of M.OGlob)) := by
  let : AlgebraicGeometry.IsIntegral (yOrbOfField M 𝔫 c₀ D) := isIntegral_yOrbOfField M 𝔫 c₀ D
  let : IsDomain M.OGlob := M.isDomain_OGlob
  rw [← yOrbPtOfField_genericPoint M 𝔫 c₀ D, ← Scheme.Hom.comp_apply, yOrbPtOfField_base]
  have : IsDominant (Spec.map (CommRingCat.ofHom M.ιO)) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
      (by simp [(RingHom.injective_iff_ker_eq_bot _).mp M.hιO])⟩
  rw [Subsingleton.elim specCPt (genericPoint (Spec (CommRingCat.of ℂ)))]
  exact genericPoint_map_of_isDominant _

theorem isDominant_orbitBaseClosure_proj (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    IsDominant ((orbitBaseClosure M 𝔫 c₀).proj j).left := by
  let c_q := orbitClass 𝔫 c₀ j.2
  refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset (closure_mono ?_)
    (M.C0_aug c_q).isSeparatingFamily.2.closure_range)⟩
  rintro _ ⟨τ, rfl⟩
  let γ := orbitElem M 𝔫 c₀ j.1 j.2
  let τ' : HilbertHalfSpace F := γ⁻¹ • τ
  have hγτ : γ • τ' = τ := by dsimp only [τ']; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
  refine ⟨((orbitBaseClosure M 𝔫 c₀).point τ').left specCPt, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ReducedClosure.point_comp_proj]
  change ((M.C0_aug c_q).point (γ • τ')).left specCPt = _; rw [hγτ]

theorem isProper_yOrbFactorOfField (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (D : OrbitFieldData M 𝔫 c₀) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    IsProper (yOrbFactorOfField M 𝔫 c₀ D j) := by
  have : IsProper (M.C0_aug (orbitClass 𝔫 c₀ j.2)).scheme.hom := isProper_rmAugNullClosure _
  have : IsProper (yOrbFactorOfField M 𝔫 c₀ D j ≫ (M.C0_aug (orbitClass 𝔫 c₀ j.2)).scheme.hom) := by
    rw [yOrbFactorOfField, Category.assoc, Over.w]; exact isProper_yOrbBaseOfField M 𝔫 c₀ D
  exact IsProper.of_comp (yOrbFactorOfField M 𝔫 c₀ D j) (M.C0_aug (orbitClass 𝔫 c₀ j.2)).scheme.hom

theorem surjective_yOrbFactorOfField (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (D : OrbitFieldData M 𝔫 c₀) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    Surjective (yOrbFactorOfField M 𝔫 c₀ D j) := by
  have hdom1 : IsDominant (yOrbToBaseOfField M 𝔫 c₀ D) :=
    ⟨(surjective_yOrbToBaseOfField M 𝔫 c₀ D).denseRange⟩
  have hdom2 : IsDominant ((orbitBaseClosure M 𝔫 c₀).proj j).left :=
    isDominant_orbitBaseClosure_proj M 𝔫 c₀ j
  have : IsDominant (yOrbFactorOfField M 𝔫 c₀ D j) :=
    ⟨hdom2.denseRange.comp hdom1.denseRange ((orbitBaseClosure M 𝔫 c₀).proj j).left.continuous⟩
  have : IsProper (yOrbFactorOfField M 𝔫 c₀ D j) := isProper_yOrbFactorOfField M 𝔫 c₀ D j
  exact surjective_of_isDominant_of_isClosed_range _
    (Scheme.Hom.isClosedMap (yOrbFactorOfField M 𝔫 c₀ D j)).isClosed_range

theorem two_le_topologicalKrullDim_yOrbOfField_genericFiber (hg : 2 ≤ Module.finrank ℚ F)
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (D : OrbitFieldData M 𝔫 c₀) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    2 ≤ topologicalKrullDim
      (pullback (yOrbBaseOfField M 𝔫 c₀ D)
        ((Spec (.of M.OGlob)).fromSpecStalk (genericPoint (Spec (.of M.OGlob)))) : Scheme.{0}) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsDedekindDomain M.OGlob := M.isDedekindDomain_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  let j₀ : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫 := (1, 1)
  let c_q := orbitClass 𝔫 c₀ j₀.2
  let ι := (Spec (.of M.OGlob)).fromSpecStalk (genericPoint (Spec (.of M.OGlob)))
  have h1 : 2 ≤ topologicalKrullDim
      (pullback (rmMinCompactAugToNull (M.X c_q) (M.C_aug c_q) ≫ (M.C0_aug c_q).scheme.hom) ι :
        Scheme.{0}) :=
    two_le_topologicalKrullDim_genericFiber_rmMinCompactAug M.hιO hg (M.X c_q) (M.C_aug c_q)
      (M.hA3 c_q)
  have : IsFinite (rmMinCompactAugToNull (M.X c_q) (M.C_aug c_q)) :=
    (isFinite_and_isProper_rmMinCompactAug (M.X c_q) (M.C_aug c_q) (M.hA3 c_q)).1
  have h2 : 2 ≤ topologicalKrullDim (pullback (M.C0_aug c_q).scheme.hom ι : Scheme.{0}) :=
    h1.trans (topologicalKrullDim_pullback_le_of_isIntegralHom
      (rmMinCompactAugToNull (M.X c_q) (M.C_aug c_q)) (M.C0_aug c_q).scheme.hom ι)
  let f := yOrbFactorOfField M 𝔫 c₀ D j₀
  let s := (M.C0_aug c_q).scheme.hom
  have hfs : f ≫ s = yOrbBaseOfField M 𝔫 c₀ D := by
    dsimp only [f, s]; rw [yOrbFactorOfField, Category.assoc, Over.w]; rfl
  have : IsProper f := isProper_yOrbFactorOfField M 𝔫 c₀ D j₀
  have : Surjective f := surjective_yOrbFactorOfField M 𝔫 c₀ D j₀
  let f_η := pullback.fst (pullback.snd ι s) f
  have : IsProper f_η := inferInstance
  have : Surjective f_η := inferInstance
  have h3 : topologicalKrullDim (pullback s ι : Scheme.{0}) ≤
      topologicalKrullDim (pullback (f ≫ s) ι : Scheme.{0}) := by
    rw [(pullbackCompIso f s ι).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
    exact (pullbackSymmetry ι s).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm.le.trans
      (topologicalKrullDim_le_of_isClosedMap_of_surjective f_η
        (Scheme.Hom.isClosedMap f_η) (inferInstance : Surjective f_η).1)
  exact h2.trans (hfs ▸ h3)

/-- **Unconditional boundary codimension `≥ 2` on `yOrbOfField M 𝔫 c₀ D`** (`2 ≤ [F : ℚ]`). -/
theorem two_le_coheight_yOrbOfField_boundary (hg : 2 ≤ Module.finrank ℚ F)
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (D : OrbitFieldData M 𝔫 c₀)
    {x : yOrbOfField M 𝔫 c₀ D} (hx : x ∉ yOrbAbelianOpenOfField M 𝔫 c₀ D) :
    2 ≤ Order.coheight x := by
  let : IsDedekindDomain M.OGlob := M.isDedekindDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (yOrbOfField M 𝔫 c₀ D) := isIntegral_yOrbOfField M 𝔫 c₀ D
  have : LocallyOfFiniteType (yOrbBaseOfField M 𝔫 c₀ D) :=
    locallyOfFiniteType_yOrbBaseOfField M 𝔫 c₀ D
  have : IsFinite (yOrbToProdOfField M 𝔫 c₀ D) := isFinite_yOrbToProdOfField M 𝔫 c₀ D
  have : ∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, IsSeparated (orbitBaseTarget M 𝔫 c₀ j).hom := fun j ↦
    have : IsProper (M.C0_aug (orbitClass 𝔫 c₀ j.2)).scheme.hom := isProper_rmAugNullClosure _
    inferInstance
  have hΦ : yOrbToProdOfField M 𝔫 c₀ D ≫ (∏ᶜ orbitBaseTarget M 𝔫 c₀).hom =
      yOrbBaseOfField M 𝔫 c₀ D := by
    rw [yOrbToProdOfField, Category.assoc, Over.w]; rfl
  exact two_le_coheight_of_not_mem (orbitBaseTarget M 𝔫 c₀)
    (fun j ↦ rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j.2)))
    (fun j ↦ finiteClosedCovered_rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j.2)))
    (yOrbBaseOfField M 𝔫 c₀ D)
    (yOrbBaseOfField_genericPoint M 𝔫 c₀ D)
    (two_le_topologicalKrullDim_yOrbOfField_genericFiber hg M 𝔫 c₀ D)
    (yOrbFactorOfField M 𝔫 c₀ D) (yOrbToProdOfField M 𝔫 c₀ D) hΦ (yOrbToProdOfField_π M 𝔫 c₀ D)
    (yOrbAbelianOpenOfField M 𝔫 c₀ D : Set (yOrbOfField M 𝔫 c₀ D))
    (fun _ hy ↦ forall_mem_cuspLocus_of_not_mem_yOrbAbelianOpenOfField M 𝔫 c₀ D hy) hx

end YOrbAbelianOpenOfField

section YOrbOpenSpecializations

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)

/-! ### Generic torsion family `T` (untwisted `yOrb M 𝔫 c₀ T`) -/

section UntwistedFam
variable (T : TorsFam P 𝔫)

abbrev yOrbAbelianOpen : (yOrb M 𝔫 c₀ T).Opens :=
  yOrbAbelianOpenOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)
theorem mem_yOrbAbelianOpen_iff (x : yOrb M 𝔫 c₀ T) :
    x ∈ yOrbAbelianOpen M 𝔫 c₀ T ↔ ∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
      yOrbFactor M 𝔫 c₀ T j x ∈ rmAugCuspLocusCompl (M.C0_aug (orbitClass 𝔫 c₀ j.2)) :=
  mem_yOrbAbelianOpenOfField_iff M 𝔫 c₀ _ x
theorem yOrbAbelianOpen_eq_preimage :
    yOrbAbelianOpen M 𝔫 c₀ T = yOrbToBase M 𝔫 c₀ T ⁻¹ᵁ orbitBaseAbelianOpen M 𝔫 c₀ :=
  yOrbAbelianOpenOfField_eq_preimage M 𝔫 c₀ _
theorem yOrbAbelianOpen_le_preimage (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    yOrbAbelianOpen M 𝔫 c₀ T ≤
      yOrbFactor M 𝔫 c₀ T j ⁻¹ᵁ rmAugCuspLocusCompl (M.C0_aug (orbitClass 𝔫 c₀ j.2)) :=
  yOrbAbelianOpenOfField_le_preimage M 𝔫 c₀ _ j
theorem yOrbAct_preimage_abelianOpen (h : OrbitG0 M 𝔫 c₀) :
    (yOrbAct M 𝔫 c₀ T h).asIso.hom ⁻¹ᵁ yOrbAbelianOpen M 𝔫 c₀ T = yOrbAbelianOpen M 𝔫 c₀ T :=
  yOrbActOfField_preimage_abelianOpen M 𝔫 c₀ _ h
theorem isInvariant_yOrbAbelianOpen :
    (yOrbAbelianOpen M 𝔫 c₀ T).IsInvariant (yOrbAct M 𝔫 c₀ T) :=
  isInvariant_yOrbAbelianOpenOfField M 𝔫 c₀ _
theorem genericPoint_mem_yOrbAbelianOpen :
    letI : AlgebraicGeometry.IsIntegral (yOrb M 𝔫 c₀ T) := isIntegral_yOrb M 𝔫 c₀ T
    genericPoint (yOrb M 𝔫 c₀ T) ∈ yOrbAbelianOpen M 𝔫 c₀ T :=
  genericPoint_mem_yOrbAbelianOpenOfField M 𝔫 c₀ _
theorem nonempty_yOrbAbelianOpen : (yOrbAbelianOpen M 𝔫 c₀ T : Set (yOrb M 𝔫 c₀ T)).Nonempty :=
  nonempty_yOrbAbelianOpenOfField M 𝔫 c₀ _
theorem dense_yOrbAbelianOpen : Dense (yOrbAbelianOpen M 𝔫 c₀ T : Set (yOrb M 𝔫 c₀ T)) :=
  dense_yOrbAbelianOpenOfField M 𝔫 c₀ _
theorem forall_mem_cuspLocus_of_not_mem_yOrbAbelianOpen {x : yOrb M 𝔫 c₀ T}
    (hx : x ∉ yOrbAbelianOpen M 𝔫 c₀ T) : ∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
      yOrbFactor M 𝔫 c₀ T j x ∈ rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j.2)) :=
  forall_mem_cuspLocus_of_not_mem_yOrbAbelianOpenOfField M 𝔫 c₀ _ hx
theorem yOrbBase_genericPoint :
    letI : AlgebraicGeometry.IsIntegral (yOrb M 𝔫 c₀ T) := isIntegral_yOrb M 𝔫 c₀ T
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    yOrbBase M 𝔫 c₀ T (genericPoint (yOrb M 𝔫 c₀ T)) = genericPoint (Spec (.of M.OGlob)) :=
  yOrbBaseOfField_genericPoint M 𝔫 c₀ _
theorem isProper_yOrbFactor (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) : IsProper (yOrbFactor M 𝔫 c₀ T j) :=
  isProper_yOrbFactorOfField M 𝔫 c₀ _ j
theorem surjective_yOrbFactor (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    Surjective (yOrbFactor M 𝔫 c₀ T j) :=
  surjective_yOrbFactorOfField M 𝔫 c₀ _ j
theorem two_le_topologicalKrullDim_yOrb_genericFiber (hg : 2 ≤ Module.finrank ℚ F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    2 ≤ topologicalKrullDim (pullback (yOrbBase M 𝔫 c₀ T)
        ((Spec (.of M.OGlob)).fromSpecStalk (genericPoint (Spec (.of M.OGlob)))) : Scheme.{0}) :=
  two_le_topologicalKrullDim_yOrbOfField_genericFiber hg M 𝔫 c₀ _
theorem two_le_coheight_yOrb_boundary (hg : 2 ≤ Module.finrank ℚ F) {x : yOrb M 𝔫 c₀ T}
    (hx : x ∉ yOrbAbelianOpen M 𝔫 c₀ T) : 2 ≤ Order.coheight x :=
  two_le_coheight_yOrbOfField_boundary hg M 𝔫 c₀ _ hx

end UntwistedFam

/-! ### Twisted `μ`-model `yOrbμ M 𝔫 c₀ = Norm_{Z_{c₀}}(L^μ)` -/

abbrev yOrbAbelianOpenμ : (yOrbμ M 𝔫 c₀).Opens :=
  yOrbAbelianOpenOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)
theorem mem_yOrbAbelianOpenμ_iff (x : yOrbμ M 𝔫 c₀) :
    x ∈ yOrbAbelianOpenμ M 𝔫 c₀ ↔ ∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
      yOrbFactorμ M 𝔫 c₀ j x ∈ rmAugCuspLocusCompl (M.C0_aug (orbitClass 𝔫 c₀ j.2)) :=
  mem_yOrbAbelianOpenOfField_iff M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀) x
theorem yOrbAbelianOpenμ_eq_preimage :
    yOrbAbelianOpenμ M 𝔫 c₀ = yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ orbitBaseAbelianOpen M 𝔫 c₀ :=
  yOrbAbelianOpenOfField_eq_preimage M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)
theorem yOrbAbelianOpenμ_le_preimage (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    yOrbAbelianOpenμ M 𝔫 c₀ ≤
      yOrbFactorμ M 𝔫 c₀ j ⁻¹ᵁ rmAugCuspLocusCompl (M.C0_aug (orbitClass 𝔫 c₀ j.2)) :=
  yOrbAbelianOpenOfField_le_preimage M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀) j
theorem isInvariant_yOrbAbelianOpenμ :
    (yOrbAbelianOpenμ M 𝔫 c₀).IsInvariant (yOrbActμ M 𝔫 c₀) :=
  isInvariant_yOrbAbelianOpenOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)
theorem genericPoint_mem_yOrbAbelianOpenμ :
    letI : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
    genericPoint (yOrbμ M 𝔫 c₀) ∈ yOrbAbelianOpenμ M 𝔫 c₀ :=
  genericPoint_mem_yOrbAbelianOpenOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)
theorem nonempty_yOrbAbelianOpenμ : (yOrbAbelianOpenμ M 𝔫 c₀ : Set (yOrbμ M 𝔫 c₀)).Nonempty :=
  nonempty_yOrbAbelianOpenOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)
theorem dense_yOrbAbelianOpenμ : Dense (yOrbAbelianOpenμ M 𝔫 c₀ : Set (yOrbμ M 𝔫 c₀)) :=
  dense_yOrbAbelianOpenOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)
theorem yOrbBaseμ_genericPoint :
    letI : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    yOrbBaseμ M 𝔫 c₀ (genericPoint (yOrbμ M 𝔫 c₀)) = genericPoint (Spec (.of M.OGlob)) :=
  yOrbBaseOfField_genericPoint M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)
theorem two_le_topologicalKrullDim_yOrbμ_genericFiber (hg : 2 ≤ Module.finrank ℚ F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    2 ≤ topologicalKrullDim (pullback (yOrbBaseμ M 𝔫 c₀)
        ((Spec (.of M.OGlob)).fromSpecStalk (genericPoint (Spec (.of M.OGlob)))) : Scheme.{0}) :=
  two_le_topologicalKrullDim_yOrbOfField_genericFiber hg M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)
theorem two_le_coheight_yOrbμ_boundary (hg : 2 ≤ Module.finrank ℚ F) {x : yOrbμ M 𝔫 c₀}
    (hx : x ∉ yOrbAbelianOpenμ M 𝔫 c₀) : 2 ≤ Order.coheight x :=
  two_le_coheight_yOrbOfField_boundary hg M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀) hx

end YOrbOpenSpecializations

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
