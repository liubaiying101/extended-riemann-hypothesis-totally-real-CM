module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GenericExt
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.StalkNeron
import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMul0
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.WMapExt
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Gluing Local `W`-Maps with a Common Generic Restriction

`exists_glued_wmap`: on an integral locally Noetherian `W`, let `A ⟶ W` be smooth and proper with
`A` reduced, and `B ⟶ W` locally of finite type and separated. Local `W`-maps
`ψ i : A ×_W D_i ⟶ B` over open immersions `g i : D_i ⟶ W`, all restricting to the same generic
`W`-map `Ψ : A ×_W Spec K(W) ⟶ B`, glue to a `W`-map `A ×_W U ⟶ B` over
`U = ⨆ i, (g i).opensRange` restricting to `Ψ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

open Lib.AlgebraicGeometry.Neron.Existence.StrictBirationalGroupLaw
  (opensLift opensLift_ι opensLift_ι_assoc)
open Lib.AlgebraicGeometry.Neron.Existence.StrictBirationalGroupLaw.TransGlueSystem
  (glueOverOfDenseAgree)

universe u

variable {W : Scheme.{u}} [IsIntegral W]

lemma genericPt_apply_eq (p : Spec W.functionField) : genericPt W p = genericPoint W := by
  have : p = IsLocalRing.closedPoint W.functionField := Subsingleton.elim _ _
  subst this
  exact Scheme.fromSpecStalk_closedPoint

lemma genericPoint_mem_opensRange {D : Scheme.{u}} (g : D ⟶ W) [IsOpenImmersion g]
    (j : Spec W.functionField ⟶ D) (hj : j ≫ g = genericPt W) :
    genericPoint W ∈ g.opensRange := by
  let p : Spec W.functionField := IsLocalRing.closedPoint W.functionField
  refine ⟨j p, ?_⟩
  rw [← Scheme.Hom.comp_apply, hj, genericPt_apply_eq]

/-- **Gluing of local `W`-maps with a common generic restriction.** -/
theorem exists_glued_wmap [IsLocallyNoetherian W] (A B : Over W) [Smooth A.hom] [IsProper A.hom]
    [IsReduced A.left] [LocallyOfFiniteType B.hom] [IsSeparated B.hom]
    (Ψ : pullback A.hom (genericPt W) ⟶ B.left) {ι : Type u} (D : ι → Scheme.{u})
    (g : ∀ i, D i ⟶ W) [∀ i, IsOpenImmersion (g i)]
    (ψ : ∀ i, pullback A.hom (g i) ⟶ B.left) (hψ : ∀ i, IsOverMap A B (g i) (ψ i))
    (j : ∀ i, Spec W.functionField ⟶ D i) (hj : ∀ i, j i ≫ g i = genericPt W)
    (hc : ∀ i, pbMap A (j i) (hj i) ≫ ψ i = Ψ) (i₀ : ι) :
    ∃ ψU : pullback A.hom (⨆ i, (g i).opensRange).ι ⟶ B.left,
      IsOverMap A B (⨆ i, (g i).opensRange).ι ψU ∧
      ∀ (jU : Spec W.functionField ⟶ (⨆ i, (g i).opensRange).toScheme)
        (hjU : jU ≫ (⨆ i, (g i).opensRange).ι = genericPt W), pbMap A jU hjU ≫ ψU = Ψ := by
  set U := ⨆ i, (g i).opensRange with hU
  let f : pullback A.hom U.ι ⟶ W := pullback.snd A.hom U.ι ≫ U.ι
  let Z : Over W := Over.mk f
  have : IsReduced U.toScheme := isReduced_of_isOpenImmersion U.ι
  have : IsReduced Z.left := (pullback.snd A.hom U.ι).isReduced_of_smooth
  have : LocallyOfFiniteType f := inferInstanceAs (LocallyOfFiniteType (_ ≫ _))
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian f
  let O (i : ι) : Z.left.Opens := f ⁻¹ᵁ (g i).opensRange
  have hO : iSup O = ⊤ := by
    refine top_unique fun z _ ↦ ?_
    have hz : f z ∈ U := by
      change U.ι (pullback.snd A.hom U.ι z) ∈ U
      exact (pullback.snd A.hom U.ι z).2
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hz
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  have hrange (i : ι) : Set.range ((O i).ι ≫ f) ⊆ Set.range (g i) := by
    rintro _ ⟨z, rfl⟩
    exact z.2
  let lift (i : ι) : (O i).toScheme ⟶ pullback A.hom (g i) :=
    pullback.lift ((O i).ι ≫ pullback.fst A.hom U.ι) (IsOpenImmersion.lift (g i) _ (hrange i))
      (by rw [IsOpenImmersion.lift_fac, Category.assoc, pullback.condition])
  have hlift_fst (i : ι) : lift i ≫ pullback.fst A.hom (g i) =
      (O i).ι ≫ pullback.fst A.hom U.ι := pullback.lift_fst ..
  have hlift_snd (i : ι) : lift i ≫ pullback.snd A.hom (g i) ≫ g i = (O i).ι ≫ f := by
    rw [pullback.lift_snd_assoc, IsOpenImmersion.lift_fac]
  let gl (i : ι) : (O i).toScheme ⟶ B.left := lift i ≫ ψ i
  have hgl (i : ι) : gl i ≫ B.hom = (O i).ι ≫ Z.hom := by
    change lift i ≫ ψ i ≫ B.hom = _
    rw [hψ i, hlift_snd]; rfl
  -- The generic fibre of any open `Ω ≤ O i` maps to `A ×_W Spec K(W)`.
  have hagree (Ω : Z.left.Opens) (i : ι) (hΩ : Ω ≤ O i) :
      pullback.fst (Ω.ι ≫ f) (genericPt W) ≫ Z.left.homOfLE hΩ ≫ lift i =
        pullback.lift (pullback.fst (Ω.ι ≫ f) (genericPt W) ≫ Ω.ι ≫ pullback.fst A.hom U.ι)
          (pullback.snd _ (genericPt W)) (by
            simp only [Category.assoc]; rw [pullback.condition]; exact pullback.condition) ≫
          pbMap A (j i) (hj i) := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pbMap_fst, pullback.lift_fst, hlift_fst, Scheme.homOfLE_ι_assoc]
    · rw [← cancel_mono (g i)]
      simp only [Category.assoc, pbMap_snd_assoc, pullback.lift_snd_assoc, hj, hlift_snd,
        Scheme.homOfLE_ι_assoc]
      exact pullback.condition
  have hagree' (Ω : Z.left.Opens) (i : ι) (hΩ : Ω ≤ O i) :
      pullback.fst (Ω.ι ≫ f) (genericPt W) ≫ Z.left.homOfLE hΩ ≫ gl i =
        pullback.lift (pullback.fst (Ω.ι ≫ f) (genericPt W) ≫ Ω.ι ≫ pullback.fst A.hom U.ι)
          (pullback.snd _ (genericPt W)) (by
            simp only [Category.assoc]; rw [pullback.condition]; exact pullback.condition) ≫ Ψ := by
    calc _ = (pullback.fst (Ω.ι ≫ f) (genericPt W) ≫ Z.left.homOfLE hΩ ≫ lift i) ≫ ψ i := by
          simp only [gl, Category.assoc]
      _ = _ := by rw [hagree Ω i hΩ, Category.assoc, hc]
  have hdense (i : ι) : Dense ((O i).ι ⁻¹ᵁ (O i ⊓ O i₀) : (O i).toScheme.Opens).carrier := by
    have : ((O i).ι ⁻¹ᵁ (O i ⊓ O i₀) : (O i).toScheme.Opens).carrier =
        ((O i).ι ≫ f) ⁻¹' (Set.range (g i₀)) := by
      ext z
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨z.2, h⟩⟩
    rw [this]
    have : Nonempty (D i₀) := ⟨j i₀ (IsLocalRing.closedPoint W.functionField)⟩
    exact (dense_opensRange_of_nonempty (g i₀)).preimage ((O i).ι ≫ f).isOpenMap
  obtain ⟨m, hm, -⟩ := glueOverOfDenseAgree (Z := Z) (Y := B) O hO gl hgl (O i₀) (gl i₀) (hgl i₀)
    fun i ↦ ⟨O i ⊓ O i₀, inf_le_left, inf_le_right, hdense i, by
      let Ω := O i ⊓ O i₀
      let Z' : Over W := Over.mk (Ω.ι ≫ f)
      have : QuasiCompact Z'.hom := inferInstanceAs (QuasiCompact (Ω.ι ≫ f))
      have : UniversallyOpen Z'.hom := inferInstanceAs (UniversallyOpen (Ω.ι ≫ f))
      have : IsReduced Z'.left := isReduced_of_isOpenImmersion Ω.ι
      refine wmap_ext_of_generic Z' B ?_ ?_ ?_
      · rw [Category.assoc, hgl, Scheme.homOfLE_ι_assoc]; rfl
      · rw [Category.assoc, hgl, Scheme.homOfLE_ι_assoc]; rfl
      · exact (hagree' Ω i inf_le_left).trans (hagree' Ω i₀ inf_le_right).symm⟩
  refine ⟨m.left, Over.w m, fun jU hjU ↦ ?_⟩
  -- The generic fibre lies in `O i₀`.
  have hmem (p : ↥(pullback A.hom (genericPt W))) : pbMap A jU hjU p ∈ O i₀ := by
    change (pbMap A jU hjU ≫ f) p ∈ (g i₀).opensRange
    rw [show pbMap A jU hjU ≫ f = pullback.snd A.hom (genericPt W) ≫ genericPt W by
      simp only [f, pbMap_snd_assoc, hjU], Scheme.Hom.comp_apply, genericPt_apply_eq]
    exact genericPoint_mem_opensRange (g i₀) (j i₀) (hj i₀)
  have hfac : pbMap A jU hjU = opensLift (O i₀) (pbMap A jU hjU) hmem ≫ (O i₀).ι :=
    (opensLift_ι _ _ _).symm
  have hlift : opensLift (O i₀) (pbMap A jU hjU) hmem ≫ lift i₀ = pbMap A (j i₀) (hj i₀) := by
    apply pullback.hom_ext
    · simp only [Category.assoc, hlift_fst, opensLift_ι_assoc, pbMap_fst]
    · rw [← cancel_mono (g i₀)]
      simp only [Category.assoc, hlift_snd, opensLift_ι_assoc, pbMap_snd_assoc, hj]
      simp only [f, pbMap_snd_assoc, hjU]
  rw [hfac, Category.assoc, hm i₀]
  change opensLift (O i₀) (pbMap A jU hjU) hmem ≫ lift i₀ ≫ ψ i₀ = Ψ
  rw [← Category.assoc, hlift, hc]

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
