module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.MinorSeries.CotangentChartPullback
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SectionClearedDenomAux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma

/-!
# Sheet Section Ratio and Open-Immersion Evaluation

Provides:
1. `exists_chart_and_local_section_rel`: given an open immersion `r : W ⟶ Y₀` between integral
   schemes, an invertible sheaf `L'` on `W`, sections `x, y ∈ Γ(L', E)` with `y` nonvanishing at
   `x₀ : Spec ℂ ⟶ W`, and a nonempty affine open `W_D ⊆ Y₀`, finds `A, B ∈ Γ(Y₀, W_D)` (`A ≠ 0`)
   and a local sub-open `V₁ ≤ E` around `x₀` with `b₁ • x|_{V₁} = a₁ • y|_{V₁}`,
   `A • x|_{E ⊓ r⁻¹ W_D} = B • y|_{E ⊓ r⁻¹ W_D}`, and the function-field ratio identity on `Y₀`.
2. `landsIn_comp_image_of_isOpenImmersion` and `ofSection_eq_ofSection_appIso_inv`: `LandsIn` and
   `PointFn.ofSection` transport along `r : W ⟶ Y₀`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme New
open scoped nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section SheetSectionRatio

/-- Abstract chart and local section ratio for an invertible sheaf `L'` along an open immersion
`r : W ⟶ Y₀` between integral schemes. -/
theorem exists_chart_and_local_section_rel
    {W Y₀ : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y₀] [AlgebraicGeometry.IsIntegral W]
    (r : W ⟶ Y₀) [IsOpenImmersion r] (L' : InvertibleSheaf W) {E : W.Opens} (x y : Γ(L'.obj, E))
    {W_D : Y₀.Opens} (hW_D : IsAffineOpen W_D) [Nonempty W_D]
    (x₀ : Spec (.of ℂ) ⟶ W) (hx₀ : LandsIn x₀ E)
    (hy_nz : x₀.pullbackSectionsLE L'.obj E ⊤ ((landsIn_iff_preimage_eq_top_gen x₀ E).mp hx₀).ge y ≠ 0) :
    ∃ (A B : Γ(Y₀, W_D)) (_ : A ≠ 0) (V₁ : W.Opens) (hV₁E : V₁ ≤ E) (_ : LandsIn x₀ V₁)
      (a₁ b₁ : Γ(W, V₁)) (_ : b₁ ≠ 0),
      (r.appLE W_D (E ⊓ r ⁻¹ᵁ W_D) inf_le_right).hom A •
          L'.obj.presheaf.map (homOfLE (inf_le_left : E ⊓ r ⁻¹ᵁ W_D ≤ E)).op x =
        (r.appLE W_D (E ⊓ r ⁻¹ᵁ W_D) inf_le_right).hom B •
          L'.obj.presheaf.map (homOfLE (inf_le_left : E ⊓ r ⁻¹ᵁ W_D ≤ E)).op y ∧
      b₁ • L'.obj.presheaf.map (homOfLE hV₁E).op x =
        a₁ • L'.obj.presheaf.map (homOfLE hV₁E).op y ∧
      ∀ [Nonempty (r ''ᵁ V₁)],
        (Y₀.germToFunctionField W_D).hom A *
            (Y₀.germToFunctionField (r ''ᵁ V₁)).hom ((r.appIso V₁).inv.hom a₁) =
          (Y₀.germToFunctionField W_D).hom B *
            (Y₀.germToFunctionField (r ''ᵁ V₁)).hom ((r.appIso V₁).inv.hom b₁) := by
  obtain ⟨V₁, hV₁E, hx₀V₁, a₁, b₁, hb₁_ne, hrel₁, hcancel⟩ :=
    exists_local_section_rel L' x y x₀ hx₀ hy_nz
  have : Nonempty V₁ := ⟨⟨_, landsIn_iff_mem.mp hx₀V₁⟩⟩
  have : Nonempty (r ''ᵁ V₁) :=
    ⟨⟨r _, _, landsIn_iff_mem.mp hx₀V₁, rfl⟩⟩
  let a₁' : Γ(Y₀, r ''ᵁ V₁) := (r.appIso V₁).inv.hom a₁
  let b₁' : Γ(Y₀, r ''ᵁ V₁) := (r.appIso V₁).inv.hom b₁
  have hb₁'_ne : b₁' ≠ 0 := fun h0 ↦ hb₁_ne <| by
    have h1 : b₁ = (r.appIso V₁).hom.hom b₁' := by
      dsimp only [b₁']
      rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
    rw [h1, h0, map_zero]
  have hb₁'_germ : (Y₀.germToFunctionField (r ''ᵁ V₁)).hom b₁' ≠ 0 :=
    (map_ne_zero_iff _ (Y₀.germToFunctionField_injective (r ''ᵁ V₁))).mpr hb₁'_ne
  let : Algebra Γ(Y₀, W_D) Y₀.functionField := (Y₀.germToFunctionField W_D).hom.toAlgebra
  have : IsFractionRing Γ(Y₀, W_D) Y₀.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y₀ W_D hW_D
  obtain ⟨B, A, hA_mem, hdiv⟩ := IsFractionRing.div_surjective (A := Γ(Y₀, W_D))
    ((Y₀.germToFunctionField (r ''ᵁ V₁)).hom a₁' / (Y₀.germToFunctionField (r ''ᵁ V₁)).hom b₁')
  have hA_ne : A ≠ 0 := nonZeroDivisors.ne_zero hA_mem
  have hA_germ : (Y₀.germToFunctionField W_D).hom A ≠ 0 :=
    (map_ne_zero_iff _ (Y₀.germToFunctionField_injective W_D)).mpr hA_ne
  have hff_eq : (Y₀.germToFunctionField W_D).hom A *
        (Y₀.germToFunctionField (r ''ᵁ V₁)).hom a₁' =
      (Y₀.germToFunctionField W_D).hom B *
        (Y₀.germToFunctionField (r ''ᵁ V₁)).hom b₁' := by
    change algebraMap Γ(Y₀, W_D) Y₀.functionField A * _ =
      algebraMap Γ(Y₀, W_D) Y₀.functionField B * _
    have hmul : algebraMap Γ(Y₀, W_D) Y₀.functionField B =
        (Y₀.germToFunctionField (r ''ᵁ V₁)).hom a₁' /
          (Y₀.germToFunctionField (r ''ᵁ V₁)).hom b₁' *
          algebraMap Γ(Y₀, W_D) Y₀.functionField A :=
      (div_eq_iff (show algebraMap Γ(Y₀, W_D) Y₀.functionField A ≠ 0 from hA_germ)).mp hdiv
    rw [hmul]
    field_simp [hb₁'_germ]
  refine ⟨A, B, hA_ne, V₁, hV₁E, hx₀V₁, a₁, b₁, hb₁_ne, ?_, hrel₁, fun {_} ↦ hff_eq⟩
  let U₀ : W.Opens := E ⊓ r ⁻¹ᵁ W_D
  by_cases hne : Nonempty U₀
  · have : Nonempty U₀ := hne
    let U : W.Opens := V₁ ⊓ U₀
    have hU_V₁ : U ≤ V₁ := inf_le_left
    have hU_U₀ : U ≤ U₀ := inf_le_right
    have hU_rW : U ≤ r ⁻¹ᵁ W_D := hU_U₀.trans inf_le_right
    have : Nonempty U :=
      ⟨⟨genericPoint W, Scheme.genericPoint_mem V₁, Scheme.genericPoint_mem U₀⟩⟩
    have : Nonempty (r ''ᵁ U) :=
      ⟨⟨r (genericPoint W), genericPoint W,
        ⟨Scheme.genericPoint_mem V₁, Scheme.genericPoint_mem U₀⟩, rfl⟩⟩
    have h_rU_W : r ''ᵁ U ≤ W_D := by rintro _ ⟨u, hu, rfl⟩; exact hU_rW hu
    have h_rU_V : r ''ᵁ U ≤ r ''ᵁ V₁ := r.image_mono hU_V₁
    have him_eq : Y₀.presheaf.map (homOfLE h_rU_W).op A * Y₀.presheaf.map (homOfLE h_rU_V).op a₁' =
        Y₀.presheaf.map (homOfLE h_rU_W).op B * Y₀.presheaf.map (homOfLE h_rU_V).op b₁' := by
      apply Y₀.germToFunctionField_injective (r ''ᵁ U)
      rw [map_mul, map_mul]
      have hgW (c : Γ(Y₀, W_D)) : (Y₀.germToFunctionField (r ''ᵁ U)).hom
            (Y₀.presheaf.map (homOfLE h_rU_W).op c) = (Y₀.germToFunctionField W_D).hom c :=
        ConcreteCategory.congr_hom (Y₀.presheaf.germ_res (homOfLE h_rU_W)
          (genericPoint Y₀) (Scheme.genericPoint_mem (r ''ᵁ U))) c
      have hgV (c : Γ(Y₀, r ''ᵁ V₁)) : (Y₀.germToFunctionField (r ''ᵁ U)).hom
            (Y₀.presheaf.map (homOfLE h_rU_V).op c) =
          (Y₀.germToFunctionField (r ''ᵁ V₁)).hom c :=
        ConcreteCategory.congr_hom (Y₀.presheaf.germ_res (homOfLE h_rU_V)
          (genericPoint Y₀) (Scheme.genericPoint_mem (r ''ᵁ U))) c
      rw [hgW A, hgW B, hgV a₁', hgV b₁']
      exact hff_eq
    have happ_W (c : Γ(Y₀, W_D)) :
        (r.appIso U).hom.hom (Y₀.presheaf.map (homOfLE h_rU_W).op c) =
          (r.appLE W_D U hU_rW).hom c := by
      have hmor : Y₀.presheaf.map (homOfLE h_rU_W).op ≫ (r.appIso U).hom =
          r.appLE W_D U hU_rW := by
        rw [r.appIso_hom' U, Scheme.Hom.appLE, Scheme.Hom.appLE, ← Category.assoc,
          r.naturality (homOfLE h_rU_W).op, Category.assoc, ← Functor.map_comp]
        rfl
      exact ConcreteCategory.congr_hom hmor c
    have happ_V (c : Γ(W, V₁)) :
        (r.appIso U).hom.hom (Y₀.presheaf.map (homOfLE h_rU_V).op ((r.appIso V₁).inv.hom c)) =
          W.presheaf.map (homOfLE hU_V₁).op c := by
      have hnat := r.appIso_hom_naturality (homOfLE hU_V₁).op
      change Y₀.presheaf.map (homOfLE h_rU_V).op ≫ (r.appIso U).hom =
          (r.appIso V₁).hom ≫ W.presheaf.map (homOfLE hU_V₁).op at hnat
      rw [← ConcreteCategory.comp_apply, hnat, ConcreteCategory.comp_apply]
      exact congrArg (W.presheaf.map (homOfLE hU_V₁).op)
        (ConcreteCategory.congr_hom (r.appIso V₁).inv_hom_id c)
    have hW_eq : (r.appLE W_D U hU_rW).hom A * W.presheaf.map (homOfLE hU_V₁).op a₁ =
        (r.appLE W_D U hU_rW).hom B * W.presheaf.map (homOfLE hU_V₁).op b₁ := by
      have h2 := congrArg (r.appIso U).hom.hom him_eq
      rw [map_mul, map_mul, happ_W A, happ_W B, happ_V a₁, happ_V b₁] at h2
      exact h2
    apply invertibleSheaf_res_injective_of_isIntegral L' hU_U₀
    rw [L'.obj.map_smul, L'.obj.map_smul]
    have h_res_r (c : Γ(Y₀, W_D)) :
        W.presheaf.map (homOfLE hU_U₀).op ((r.appLE W_D U₀ inf_le_right).hom c) =
          (r.appLE W_D U hU_rW).hom c := by
      change (r.appLE W_D U₀ inf_le_right ≫ W.presheaf.map (homOfLE hU_U₀).op) c = _
      rw [Scheme.Hom.appLE, Category.assoc, ← Functor.map_comp]; rfl
    have h_res_L (z : Γ(L'.obj, E)) :
        L'.obj.presheaf.map (homOfLE hU_U₀).op (L'.obj.presheaf.map (homOfLE inf_le_left).op z) =
          L'.obj.presheaf.map (homOfLE hU_V₁).op (L'.obj.presheaf.map (homOfLE hV₁E).op z) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    rw [h_res_r A, h_res_r B, h_res_L x, h_res_L y]
    apply hcancel U hU_V₁
    have hrelU : W.presheaf.map (homOfLE hU_V₁).op b₁ •
          L'.obj.presheaf.map (homOfLE hU_V₁).op (L'.obj.presheaf.map (homOfLE hV₁E).op x) =
        W.presheaf.map (homOfLE hU_V₁).op a₁ •
          L'.obj.presheaf.map (homOfLE hU_V₁).op (L'.obj.presheaf.map (homOfLE hV₁E).op y) := by
      rw [← L'.obj.map_smul, ← L'.obj.map_smul, hrel₁]
    rw [smul_comm (W.presheaf.map (homOfLE hU_V₁).op b₁), hrelU,
      smul_smul, smul_smul, hW_eq, mul_comm (W.presheaf.map (homOfLE hU_V₁).op b₁)]
  · exact TopCat.Presheaf.section_ext ⟨L'.obj.presheaf, L'.obj.isSheaf⟩ _ _ _
      fun p hp ↦ False.elim (hne ⟨⟨p, hp⟩⟩)

/-- A morphism `x₁ : Spec ℂ ⟶ W` landing in `V₁` composes with an open immersion `r : W ⟶ Y₀`
to a morphism landing in `r ''ᵁ V₁`. -/
lemma landsIn_comp_image_of_isOpenImmersion {W Y₀ : Scheme.{0}}
    (r : W ⟶ Y₀) [IsOpenImmersion r] {V₁ : W.Opens} {x₁ : Spec (.of ℂ) ⟶ W}
    (hx₁ : LandsIn x₁ V₁) :
    LandsIn (x₁ ≫ r) (r ''ᵁ V₁) :=
  landsIn_preimage.mp (by rwa [r.preimage_image_eq V₁])

/-- Evaluating a section `a₁ ∈ Γ(W, V₁)` at `x₁ : Spec ℂ ⟶ W` (with `LandsIn x₁ V₁`) equals
evaluating `(r.appIso V₁).inv.hom a₁ ∈ Γ(Y₀, r ''ᵁ V₁)` at `x₁ ≫ r`. -/
lemma ofSection_eq_ofSection_appIso_inv {W Y₀ : Scheme.{0}}
    (r : W ⟶ Y₀) [IsOpenImmersion r] {V₁ : W.Opens} (a₁ : Γ(W, V₁))
    {x₁ : Spec (.of ℂ) ⟶ W} (hx₁ : LandsIn x₁ V₁) :
    PointFn.ofSection a₁ (.of ℂ) x₁ =
      PointFn.ofSection ((r.appIso V₁).inv.hom a₁) (.of ℂ) (x₁ ≫ r) := by
  have h_app : r.appLE (r ''ᵁ V₁) V₁ (r.preimage_image_eq V₁).ge ((r.appIso V₁).inv.hom a₁) = a₁ := by
    rw [← r.appIso_hom' V₁]
    exact ConcreteCategory.congr_hom (r.appIso V₁).inv_hom_id a₁
  conv_lhs => rw [← h_app]
  exact PointFn.ofSection_appLE r (r.preimage_image_eq V₁).ge ((r.appIso V₁).inv.hom a₁) hx₁

end SheetSectionRatio

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
