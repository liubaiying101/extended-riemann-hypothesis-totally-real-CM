module

public import Lib.AlgebraicGeometry.Neron.Existence.NeronShGlueSub
public import Lib.AlgebraicGeometry.Neron.Existence.NeronShIdentityGenericIso
import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupTrans
import Lib.AlgebraicGeometry.Neron.Existence.InvariantDiffFormMin
import Lib.AlgebraicGeometry.Neron.Existence.NeronStrictLawOpenIso
import Lib.AlgebraicGeometry.Neron.Existence.Setup
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic

/-!
# Identity Component and Finiteness of the Component Quotient (BLR §7.1)

Proves that for the glued group scheme `G = T.gluedOver` constructed from a strict birational
group law model `S : StrictLawModelData R K A`, the component quotient `ComponentQuotient G eK`
is finite by injecting it into the finite set `Fin S.C.D.r × { η : S.C.M.W // IsGenericPointOfSpecialFiber _ η }`,
and bundles the result as `IdentityComponentModelData` and `exists_identityComponentModelData`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  IsLocalRing TopologicalSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

open BiratAux StrictBirationalGroupLaw StrictBirationalGroupLaw.TransGlueSystem

section ComponentQuotientFinite

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TauCeti.IsStrictlyHenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  {A : TauCeti.AlgebraicGeometry.AbelianVariety K}

private lemma leftTranslation_comp_inv (a b : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
    (TauCeti.leftTranslation a).hom ≫ (TauCeti.leftTranslation b).inv =
      (TauCeti.leftTranslation (b⁻¹ * a)).hom := by
  rw [TauCeti.leftTranslation_inv, TauCeti.leftTranslation_hom, TauCeti.leftTranslation_hom,
    TauCeti.leftTranslation_hom, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
    toUnit_unique ((toUnit A.toOver ≫ a * 𝟙 A.toOver) ≫ toUnit A.toOver) (toUnit A.toOver),
    ← _root_.mul_assoc, ← MonObj.comp_mul]

private lemma exists_translate_openImmersion_data (S : StrictLawModelData R K A)
    {η₀ : S.M.W} (hη₀ : IsGenericPointOfSpecialFiber (S.M.W ↘ Spec (.of R)) η₀)
    (a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
    ∃ (i₀ : Fin S.C.D.r) (η₁ : S.C.M.W)
      (_ : IsGenericPointOfSpecialFiber (S.C.M.W ↘ Spec (.of R)) η₁)
      (V : S.C.M.W.Opens) (_ : η₁ ∈ V)
      (j : V.toScheme ⟶ S.M.W) (hj : j ≫ (S.M.W ↘ Spec (.of R)) = V.ι ≫ (S.C.M.W ↘ Spec (.of R))),
      ((Over.pullback (Spec.algebraMap R K)).map (Over.homMk j hj :
          Over.mk (V.ι ≫ (S.C.M.W ↘ Spec (.of R))) ⟶ S.X)) ≫
        S.mark ≫ (TauCeti.leftTranslation ((S.C.D.a i₀)⁻¹ * a)).hom =
      ((Over.pullback (Spec.algebraMap R K)).map (Over.homMk V.ι rfl :
          Over.mk (V.ι ≫ (S.C.M.W ↘ Spec (.of R))) ⟶ Over.mk (S.C.M.W ↘ Spec (.of R)))) ≫
        S.C.M.genericIso.hom ≫ Over.homMk S.C.M.U.ι rfl := by
  let F := Over.pullback (Spec.algebraMap R K)
  obtain ⟨i₀, U, hη₀U, f, hf, hcompat⟩ :=
    exists_translate_extension_at_specialFiber_generic S.C S.X.hom
      (S.mark ≫ (TauCeti.leftTranslation a).hom) hη₀
  let M_U := restrictOpenAny S.M U ⟨η₀, hη₀U⟩
  let η_U : M_U.W := ⟨η₀, hη₀U⟩
  have hη_U : IsGenericPointOfSpecialFiber (M_U.W ↘ Spec (.of R)) η_U :=
    ⟨hη₀.1, fun z hz hfz ↦ U.ι.isOpenEmbedding.injective (hη₀.2 _ (hz.map U.ι.continuous) hfz)⟩
  have hcompat' :
      (F.map (Over.homMk f hf :
          Over.mk (U.ι ≫ S.X.hom) ⟶ Over.mk (S.C.M.W ↘ Spec (.of R)))).left ≫
        S.C.M.genericIso.hom.left ≫ S.C.M.U.ι =
      (F.map (Over.homMk U.ι rfl : Over.mk (U.ι ≫ S.X.hom) ⟶ S.X)).left ≫
        S.mark.left ≫ (TauCeti.leftTranslation ((S.C.D.a i₀)⁻¹ * a)).hom.left := by
    have h1 := hcompat
    change (F.map (Over.homMk f hf :
          Over.mk (U.ι ≫ S.X.hom) ⟶ Over.mk (S.C.M.W ↘ Spec (.of R)))).left ≫
        S.C.M.genericIso.hom.left ≫ S.C.M.U.ι =
      (F.map (Over.homMk U.ι rfl : Over.mk (U.ι ≫ S.X.hom) ⟶ S.X)).left ≫
        S.mark.left ≫ ((TauCeti.leftTranslation a).hom ≫
          (TauCeti.leftTranslation (S.C.D.a i₀)).inv).left at h1
    rw [leftTranslation_comp_inv] at h1
    exact h1
  have hf_gen :
      (F.map (Over.homMk f hf :
          Over.mk (M_U.W ↘ Spec (.of R)) ⟶ Over.mk (S.C.M.W ↘ Spec (.of R)))).left ≫
        S.C.M.genericIso.hom.left ≫ S.C.M.U.ι =
      M_U.genericIso.hom.left ≫ M_U.U.ι ≫
        (TauCeti.leftTranslation ((S.C.D.a i₀)⁻¹ * a)).hom.left := by
    have h1 := hcompat'
    change _ = (gFMap (K := K) (fX := U.ι ≫ (S.M.W ↘ Spec (.of R))) U.ι rfl ≫
        S.M.genericIso.hom.left ≫ S.M.U.ι) ≫
      (TauCeti.leftTranslation ((S.C.D.a i₀)⁻¹ * a)).hom.left at h1
    rw [← restrictOpenAny_mark S.M U ⟨η₀, hη₀U⟩] at h1
    exact h1.trans (Category.assoc _ _ _)
  have hord : diffFormOrder M_U S.ω η_U hη_U ≤ S.n₀ :=
    ((diffFormOrder_restrictOpenAny S.M S.ω U ⟨η₀, hη₀U⟩ hη_U hη₀).trans
      (S.diffFormOrder_M_eq η₀ hη₀)).le
  obtain ⟨hfη, W, V, -, hfηV, e, he⟩ := exists_openIso_at_genericPoint_of_diffFormOrder_le
    M_U S.C.M S.ω f (hf_over := ⟨hf⟩) ((S.C.D.a i₀)⁻¹ * a) hf_gen hη_U S.n₀
    S.diffFormOrder_C_ge hord
  let Wι : W.toScheme ⟶ U.toScheme := W.ι
  have hWf : Wι ≫ f = e.hom ≫ V.ι := he.symm
  let j : V.toScheme ⟶ S.M.W := e.inv ≫ Wι ≫ U.ι
  have hj : j ≫ (S.M.W ↘ Spec (.of R)) = V.ι ≫ (S.C.M.W ↘ Spec (.of R)) := by
    dsimp only [j]
    rw [Category.assoc, Category.assoc,
      show U.ι ≫ (S.M.W ↘ Spec (.of R)) = f ≫ (S.C.M.W ↘ Spec (.of R)) from hf.symm,
      ← Category.assoc Wι, hWf, Category.assoc, Iso.inv_hom_id_assoc]
  refine ⟨i₀, f η_U, hfη, V, hfηV, j, hj, ?_⟩
  let Z : Over (Spec (.of R)) := Over.mk (V.ι ≫ (S.C.M.W ↘ Spec (.of R)))
  let jZ : Z ⟶ S.X := Over.homMk j hj
  let eW : Z ⟶ Over.mk (U.ι ≫ S.X.hom) :=
    Over.homMk (e.inv ≫ Wι) (by
      change (e.inv ≫ Wι) ≫ U.ι ≫ (S.M.W ↘ Spec (.of R)) = V.ι ≫ (S.C.M.W ↘ Spec (.of R))
      rw [Category.assoc]; exact hj)
  have hjZ : jZ = eW ≫ Over.homMk U.ι rfl := Over.OverMorphism.ext rfl
  have heWf : eW ≫ (Over.homMk f hf :
      Over.mk (U.ι ≫ S.X.hom) ⟶ Over.mk (S.C.M.W ↘ Spec (.of R))) = Over.homMk V.ι rfl :=
    Over.OverMorphism.ext (by
      change (e.inv ≫ Wι) ≫ f = V.ι
      rw [Category.assoc, hWf, Iso.inv_hom_id_assoc])
  apply Over.OverMorphism.ext
  calc (F.map jZ ≫ S.mark ≫ (TauCeti.leftTranslation ((S.C.D.a i₀)⁻¹ * a)).hom).left
    _ = (F.map eW).left ≫ (F.map (Over.homMk U.ι rfl :
          Over.mk (U.ι ≫ S.X.hom) ⟶ S.X)).left ≫ S.mark.left ≫
        (TauCeti.leftTranslation ((S.C.D.a i₀)⁻¹ * a)).hom.left := by
      rw [hjZ, Functor.map_comp]; simp only [Over.comp_left, Category.assoc]
    _ = (F.map eW).left ≫ (F.map (Over.homMk f hf :
          Over.mk (U.ι ≫ S.X.hom) ⟶ Over.mk (S.C.M.W ↘ Spec (.of R)))).left ≫
        S.C.M.genericIso.hom.left ≫ S.C.M.U.ι := by rw [← hcompat']
    _ = (F.map (Over.homMk V.ι rfl :
          Z ⟶ Over.mk (S.C.M.W ↘ Spec (.of R)))).left ≫
        S.C.M.genericIso.hom.left ≫ S.C.M.U.ι := by
      rw [← Category.assoc (F.map eW).left, ← Over.comp_left, ← Functor.map_comp, heWf]
    _ = (F.map (Over.homMk V.ι rfl :
          Z ⟶ Over.mk (S.C.M.W ↘ Spec (.of R))) ≫
        S.C.M.genericIso.hom ≫ Over.homMk S.C.M.U.ι rfl).left := by
      simp only [Over.comp_left, Over.homMk_left]

theorem finite_componentQuotient (S : StrictLawModelData R K A) (T : S.L.TransGlueSystem) :
    letI : GrpObj T.gluedOver := T.grpObj S.hDense
    letI : IsMonHom (S.genericIsoK T).hom := S.isMonHom_genericIsoK_hom T
    Finite (ComponentQuotient T.gluedOver (S.genericIsoK T)) := by
  let : GrpObj T.gluedOver := T.grpObj S.hDense
  let : IsMonHom (S.genericIsoK T).hom := S.isMonHom_genericIsoK_hom T
  let G := T.gluedOver
  let eK := S.genericIsoK T
  let F := Over.pullback (Spec.algebraMap R K)
  obtain ⟨x₀, hx₀⟩ := S.surjective_X.1 (closedPoint R)
  obtain ⟨η₀, hη₀, -⟩ := exists_isGenericPointOfSpecialFiber_specializes S.X.hom hx₀
  let idx : ComponentQuotient G eK →
      Fin S.C.D.r × { η₁ : S.C.M.W // IsGenericPointOfSpecialFiber (S.C.M.W ↘ Spec (.of R)) η₁ } :=
    fun c ↦
      let h := exists_translate_openImmersion_data S hη₀ (cosetRep G eK c)
      (h.choose, ⟨h.choose_spec.choose, h.choose_spec.choose_spec.choose⟩)
  have : CompactSpace S.C.M.W := QuasiCompact.compactSpace_of_compactSpace (S.C.M.W ↘ Spec (.of R))
  have : Finite { η₁ : S.C.M.W // IsGenericPointOfSpecialFiber (S.C.M.W ↘ Spec (.of R)) η₁ } :=
    (finite_isGenericPointOfSpecialFiber S.C.M).to_subtype
  refine Finite.of_injective idx fun c₁ c₂ hEq ↦ ?_
  let h₁ := exists_translate_openImmersion_data S hη₀ (cosetRep G eK c₁)
  let h₂ := exists_translate_openImmersion_data S hη₀ (cosetRep G eK c₂)
  set i₁ := h₁.choose
  set η₁ := h₁.choose_spec.choose
  set hη₁ := h₁.choose_spec.choose_spec.choose
  obtain ⟨V₁, hV₁, j₁, hj₁, hc₁⟩ := h₁.choose_spec.choose_spec.choose_spec
  set i₂ := h₂.choose
  set η₂ := h₂.choose_spec.choose
  set hη₂ := h₂.choose_spec.choose_spec.choose
  obtain ⟨V₂, hV₂, j₂, hj₂, hc₂⟩ := h₂.choose_spec.choose_spec.choose_spec
  have hi : i₁ = i₂ := congrArg Prod.fst hEq
  have hη : η₁ = η₂ := congrArg Subtype.val (congrArg Prod.snd hEq)
  let V₁₂ : S.C.M.W.Opens := V₁ ⊓ V₂
  have hV₁₂ : η₁ ∈ V₁₂ := ⟨hV₁, hη ▸ hV₂⟩
  let Z : Over (Spec (.of R)) := Over.mk (V₁₂.ι ≫ (S.C.M.W ↘ Spec (.of R)))
  have : Smooth (S.C.M.W ↘ Spec (.of R)) := S.C.M.smooth
  have : Smooth Z.hom := inferInstanceAs (Smooth (V₁₂.ι ≫ (S.C.M.W ↘ Spec (.of R))))
  obtain ⟨z_s, -⟩ : (⟨η₁, hV₁₂⟩ : Z.left) ∈ Set.range (TauCeti.specialFiberι R Z.hom) := by
    rw [TauCeti.range_specialFiberι]; exact hη₁.1
  obtain ⟨_, -, s, hs, -⟩ :=
    (dense_specialFiber_sections_of_smooth Z.hom).inter_open_nonempty ⊤ isOpen_univ ⟨z_s, trivial⟩
  let sOver : 𝟙_ (Over (Spec (.of R))) ⟶ Z := Over.homMk s hs
  let inc₁ : Z ⟶ Over.mk (V₁.ι ≫ (S.C.M.W ↘ Spec (.of R))) :=
    Over.homMk (S.C.M.W.homOfLE inf_le_left) (by
      change S.C.M.W.homOfLE inf_le_left ≫ V₁.ι ≫ (S.C.M.W ↘ Spec (.of R)) =
        V₁₂.ι ≫ (S.C.M.W ↘ Spec (.of R))
      rw [← Category.assoc, Scheme.homOfLE_ι])
  let inc₂ : Z ⟶ Over.mk (V₂.ι ≫ (S.C.M.W ↘ Spec (.of R))) :=
    Over.homMk (S.C.M.W.homOfLE inf_le_right) (by
      change S.C.M.W.homOfLE inf_le_right ≫ V₂.ι ≫ (S.C.M.W ↘ Spec (.of R)) =
        V₁₂.ι ≫ (S.C.M.W ↘ Spec (.of R))
      rw [← Category.assoc, Scheme.homOfLE_ι])
  let g₁ : 𝟙_ (Over (Spec (.of R))) ⟶ G :=
    sOver ≫ inc₁ ≫ (Over.homMk j₁ hj₁ : _ ⟶ S.X) ≫ T.chartι none
  let g₂ : 𝟙_ (Over (Spec (.of R))) ⟶ G :=
    sOver ≫ inc₂ ≫ (Over.homMk j₂ hj₂ : _ ⟶ S.X) ≫ T.chartι none
  let x₁ : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver := Functor.LaxMonoidal.ε F ≫ F.map g₁ ≫ eK.hom
  let x₂ : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver := Functor.LaxMonoidal.ε F ≫ F.map g₂ ≫ eK.hom
  have hx₁ : x₁ ∈ sectionSubgroup G eK := ⟨g₁, by
    dsimp only [x₁]; rw [← Functor.Monoidal.εIso_inv, ← Functor.Monoidal.εIso_hom, Iso.inv_hom_id_assoc]⟩
  have hx₂ : x₂ ∈ sectionSubgroup G eK := ⟨g₂, by
    dsimp only [x₂]; rw [← Functor.Monoidal.εIso_inv, ← Functor.Monoidal.εIso_hom, Iso.inv_hom_id_assoc]⟩
  have htarget :
      inc₁ ≫ (Over.homMk V₁.ι rfl :
        Over.mk (V₁.ι ≫ (S.C.M.W ↘ Spec (.of R))) ⟶ Over.mk (S.C.M.W ↘ Spec (.of R))) =
      inc₂ ≫ (Over.homMk V₂.ι rfl :
        Over.mk (V₂.ι ≫ (S.C.M.W ↘ Spec (.of R))) ⟶ Over.mk (S.C.M.W ↘ Spec (.of R))) :=
    Over.OverMorphism.ext (by simp [inc₁, inc₂])
  have hx_tr :
      x₁ ≫ (TauCeti.leftTranslation ((S.C.D.a i₁)⁻¹ * cosetRep G eK c₁)).hom =
      x₂ ≫ (TauCeti.leftTranslation ((S.C.D.a i₁)⁻¹ * cosetRep G eK c₂)).hom := by
    have eval {V : S.C.M.W.Opens} (k_inc : Z ⟶ Over.mk (V.ι ≫ (S.C.M.W ↘ Spec (.of R))))
        (k_j : V.toScheme ⟶ S.M.W)
        (k_hj : k_j ≫ (S.M.W ↘ Spec (.of R)) = V.ι ≫ (S.C.M.W ↘ Spec (.of R)))
        (k_a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver)
        (k_hc : F.map (Over.homMk k_j k_hj : Over.mk (V.ι ≫ (S.C.M.W ↘ Spec (.of R))) ⟶ S.X) ≫
            S.mark ≫ (TauCeti.leftTranslation k_a).hom =
          F.map (Over.homMk V.ι rfl :
            Over.mk (V.ι ≫ (S.C.M.W ↘ Spec (.of R))) ⟶ Over.mk (S.C.M.W ↘ Spec (.of R))) ≫
            S.C.M.genericIso.hom ≫ Over.homMk S.C.M.U.ι rfl) :
        Functor.LaxMonoidal.ε F ≫
            F.map (sOver ≫ k_inc ≫ (Over.homMk k_j k_hj : _ ⟶ S.X) ≫ T.chartι none) ≫
            eK.hom ≫ (TauCeti.leftTranslation k_a).hom =
          Functor.LaxMonoidal.ε F ≫ F.map sOver ≫
            F.map (k_inc ≫ (Over.homMk V.ι rfl :
              Over.mk (V.ι ≫ (S.C.M.W ↘ Spec (.of R))) ⟶ Over.mk (S.C.M.W ↘ Spec (.of R)))) ≫
            S.C.M.genericIso.hom ≫ Over.homMk S.C.M.U.ι rfl := by
      dsimp only [eK]
      simp only [Functor.map_comp, Category.assoc]
      rw [← Category.assoc (F.map (T.chartι none)), S.map_chartι_none_genericIsoK_hom T, k_hc]
    have hL₁ := eval inc₁ j₁ hj₁ ((S.C.D.a i₁)⁻¹ * cosetRep G eK c₁) hc₁
    have hL₂ := eval inc₂ j₂ hj₂ ((S.C.D.a i₂)⁻¹ * cosetRep G eK c₂) hc₂
    rw [← hi] at hL₂
    change x₁ ≫ _ = _ at hL₁
    change x₂ ≫ _ = _ at hL₂
    rw [hL₁, hL₂, htarget]
  have hmul_eq : ((S.C.D.a i₁)⁻¹ * cosetRep G eK c₁) * x₁ =
      ((S.C.D.a i₁)⁻¹ * cosetRep G eK c₂) * x₂ := by
    simpa only [TauCeti.leftTranslation_hom, MonObj.comp_mul, Category.comp_id,
      ← Category.assoc (x₁), ← Category.assoc (x₂),
      toUnit_unique (_ ≫ toUnit A.toOver) (𝟙 _), Category.id_comp] using hx_tr
  have hmem : (cosetRep G eK c₂)⁻¹ * cosetRep G eK c₁ ∈ sectionSubgroup G eK := by
    have ha : cosetRep G eK c₁ * x₁ = cosetRep G eK c₂ * x₂ := by
      apply mul_left_cancel (a := (S.C.D.a i₁)⁻¹)
      simpa only [_root_.mul_assoc] using hmul_eq
    have heq : (cosetRep G eK c₂)⁻¹ * cosetRep G eK c₁ = x₂ * x₁⁻¹ := by
      calc (cosetRep G eK c₂)⁻¹ * cosetRep G eK c₁
        _ = (cosetRep G eK c₂)⁻¹ * (cosetRep G eK c₁ * x₁) * x₁⁻¹ := by
          rw [_root_.mul_assoc, _root_.mul_assoc, mul_inv_cancel, _root_.mul_one]
        _ = (cosetRep G eK c₂)⁻¹ * (cosetRep G eK c₂ * x₂) * x₁⁻¹ := by rw [ha]
        _ = x₂ * x₁⁻¹ := by rw [← _root_.mul_assoc _ (cosetRep G eK c₂), inv_mul_cancel, _root_.one_mul]
    rw [heq]
    exact (sectionSubgroup G eK).mul_mem hx₂ ((sectionSubgroup G eK).inv_mem hx₁)
  exact ((cosetRep_inv_mul_mem_iff G eK c₁ c₂).mp hmem).symm

end ComponentQuotientFinite

section Bundle

variable (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TauCeti.IsStrictlyHenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- Bundled identity-component model data of an abelian variety `A` over `K = Frac(R)`. -/
structure IdentityComponentModelData (A : TauCeti.AlgebraicGeometry.AbelianVariety K) where
  S : StrictLawModelData R K A
  G : Over (Spec (.of R))
  grpObj : GrpObj G
  smooth : Smooth G.hom
  isSeparated : IsSeparated G.hom
  quasiCompact : QuasiCompact G.hom
  eK : (Over.pullback (Spec.algebraMap R K)).obj G ≅ A.toOver
  isMonHom_eK : let := grpObj; IsMonHom eK.hom
  finite_componentQuotient :
    let := grpObj; let := isMonHom_eK; Finite (ComponentQuotient G eK)
  chart0 : S.X ⟶ G
  isOpenImmersion_chart0 : IsOpenImmersion chart0.left
  map_chart0_eK : (Over.pullback (Spec.algebraMap R K)).map chart0 ≫ eK.hom = S.mark

/-- Construction of `IdentityComponentModelData R K A` for any abelian variety `A / K`. -/
theorem exists_identityComponentModelData (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    Nonempty (IdentityComponentModelData R K A) := by
  obtain ⟨S⟩ := exists_strictLawModelData R K A
  obtain ⟨T⟩ := S.L.exists_transGlueSystem S.hDense
  let : GrpObj T.gluedOver := T.grpObj S.hDense
  let : IsMonHom (S.genericIsoK T).hom := S.isMonHom_genericIsoK_hom T
  have : QuasiCompact T.gluedOver.hom := T.quasiCompact_gluedOver S.hDense
  have : Finite (ComponentQuotient T.gluedOver (S.genericIsoK T)) :=
    finite_componentQuotient S T
  exact ⟨{
    S := S
    G := T.gluedOver
    grpObj := T.grpObj S.hDense
    smooth := T.smooth_gluedOver
    isSeparated := T.isSeparated_gluedOver
    quasiCompact := T.quasiCompact_gluedOver S.hDense
    eK := S.genericIsoK T
    isMonHom_eK := S.isMonHom_genericIsoK_hom T
    finite_componentQuotient := finite_componentQuotient S T
    chart0 := T.chartι none
    isOpenImmersion_chart0 := T.isOpenImmersion_chartι none
    map_chart0_eK := S.map_chartι_none_genericIsoK_hom T
  }⟩

end Bundle

end Lib.AlgebraicGeometry.Neron.Existence
