module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupLaw
public import Lib.AlgebraicGeometry.Neron.Existence.InvariantDiffForm
public import Lib.AlgebraicGeometry.Neron.Existence.NeronStrictLawCodim1
import Lib.AlgebraicGeometry.Neron.Existence.NeronStrictLawBiratAux
import Lib.AlgebraicGeometry.Neron.Existence.NeronStrictLawOpenIso
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.AbelianVariety.Product
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic

/-! # Symmetric Multiplication and Left Shear for Birational Group Law (BLR §§4.3–4.4, 5.1) -/
@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped CategoryTheory.MonObj

universe u
namespace Lib.AlgebraicGeometry.Neron.Existence.BiratAux

section MulAndShear

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TauCeti.IsStrictlyHenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  {A : TauCeti.AlgebraicGeometry.AbelianVariety K}

omit [TauCeti.IsStrictlyHenselianLocalRing R] in
lemma generic_leftGraph_mul {M : SmoothGenericModel R K A}
    (x : Spec (.of R) ⟶ M.W) (hx : x ≫ (M.W ↘ Spec (.of R)) = 𝟙 (Spec (.of R))) :
    let X := Over.mk (M.W ↘ Spec (.of R)); let F := Over.pullback (Spec.algebraMap R K)
    let j : F.obj X ⟶ A.toOver := M.genericIso.hom ≫ Over.homMk M.U.ι rfl
    let sK : 𝟙_ (Over (Spec (.of K))) ⟶ F.obj X := Over.homMk (pullback.lift (Spec.algebraMap R K ≫ x) (𝟙 _) (by dsimp [X]; simp [Category.assoc, hx])) (by simp [F, X])
    let γ : X ⟶ X ⊗ X := Over.homMk (pullback.lift (X.hom ≫ x) (𝟙 X.left) (by dsimp [X]; rw [Category.assoc, hx, Category.comp_id, Category.id_comp]))
      (by dsimp [X]; change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ (M.W ↘ Spec (.of R)) = _; rw [pullback.lift_fst_assoc, Category.assoc, hx, Category.comp_id])
    F.map γ ≫ lift (F.map (fst X X) ≫ j) (F.map (snd X X) ≫ j) ≫ μ[A.toOver] = j ≫ (TauCeti.leftTranslation (sK ≫ j)).hom := by
  intro X F j sK γ
  rw [comp_lift_assoc, ← Category.assoc (F.map γ), ← F.map_comp, ← Category.assoc (F.map γ), ← F.map_comp]
  have h1 : γ ≫ fst X X = Over.homMk (X.hom ≫ x) (by dsimp [X]; rw [Category.assoc, hx, Category.comp_id]) := Over.OverMorphism.ext (pullback.lift_fst ..)
  have h2 : γ ≫ snd X X = 𝟙 X := Over.OverMorphism.ext (pullback.lift_snd ..)
  have h1F : F.map (γ ≫ fst X X) = toUnit (F.obj X) ≫ sK := by
    rw [h1]; ext1; apply pullback.hom_ext
    · change gFMap (K := K) (X.hom ≫ x) _ ≫ TauCeti.genericFiberι R K X.hom = _
      rw [gFMap_ι, Over.comp_left, Category.assoc, show sK.left ≫ pullback.fst X.hom (Spec.algebraMap R K) = Spec.algebraMap R K ≫ x from pullback.lift_fst ..,
        ← Category.assoc, show (toUnit (F.obj X)).left = (F.obj X).hom from rfl, TauCeti.genericFiberι_toBase, Category.assoc]; rfl
    · simp [F, X, sK]
  rw [h1F, h2, F.map_id, Category.id_comp, TauCeti.comp_leftTranslation_hom, Hom.mul_def, Category.assoc]

lemma exists_symm_mul (C : SmoothProperCoverData R K A) (ω : InvariantKaehlerBasis K A)
    (M₀ : SmoothGenericModel R K A) [IsSeparated (M₀.W ↘ Spec (.of R))] (n₀ : ℤ)
    (η₀ : M₀.W) (hη₀ : IsGenericPointOfSpecialFiber (M₀.W ↘ Spec (.of R)) η₀)
    (hsp₀ : ∀ y : M₀.W, (M₀.W ↘ Spec (.of R)) y = closedPoint R → η₀ ⤳ y)
    (hn₀_le : ∀ (y : C.M.W) (hy : IsGenericPointOfSpecialFiber (C.M.W ↘ Spec (.of R)) y), n₀ ≤ diffFormOrder C.M ω y hy)
    (hord₀ : diffFormOrder M₀ ω η₀ hη₀ = n₀)
    (ξ : (Over.mk (M₀.W ↘ Spec (.of R)) ⊗ Over.mk (M₀.W ↘ Spec (.of R))).left)
    (hξ : IsGenericPointOfSpecialFiber (Over.mk (M₀.W ↘ Spec (.of R)) ⊗ Over.mk (M₀.W ↘ Spec (.of R))).hom ξ)
    (hξ_sp : ∀ y, (Over.mk (M₀.W ↘ Spec (.of R)) ⊗ Over.mk (M₀.W ↘ Spec (.of R))).hom y = closedPoint R → ξ ⤳ y) :
    let X₀ := Over.mk (M₀.W ↘ Spec (.of R)); let F := Over.pullback (Spec.algebraMap R K)
    ∃ (x₁K : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) (U_sym : (X₀ ⊗ X₀).left.Opens) (_ : ξ ∈ U_sym)
      (m : U_sym.toScheme ⟶ X₀.left) (hm_over : m ≫ X₀.hom = U_sym.ι ≫ (X₀ ⊗ X₀).hom),
      ((β_ X₀ X₀).hom.left ⁻¹ᵁ U_sym = U_sym) ∧
      (let M₁ := M₀.translate x₁K⁻¹; let j₁ : F.obj X₀ ⟶ A.toOver := M₁.genericIso.hom ≫ Over.homMk M₁.U.ι rfl
       F.map (Over.homMk m hm_over : Over.mk (U_sym.ι ≫ (X₀ ⊗ X₀).hom) ⟶ X₀) ≫ j₁ =
        (F.map (Over.homMk (U_sym.ι ≫ prodFst X₀) (by rw [Category.assoc, Over.w]; rfl) : Over.mk (U_sym.ι ≫ (X₀ ⊗ X₀).hom) ⟶ X₀) ≫ j₁) *
        (F.map (Over.homMk (U_sym.ι ≫ prodSnd X₀) (by rw [Category.assoc, Over.w]; rfl) : Over.mk (U_sym.ι ≫ (X₀ ⊗ X₀).hom) ⟶ X₀) ≫ j₁)) ∧
      ∃ (swSym : U_sym.toScheme ⟶ U_sym.toScheme), swSym ≫ U_sym.ι = U_sym.ι ≫ (β_ X₀ X₀).hom.left ∧ swSym ≫ m = m := by
  let X₀ := Over.mk (M₀.W ↘ Spec (.of R)); let Y := (X₀ ⊗ X₀).left; let fY := (X₀ ⊗ X₀).hom
  have : Smooth X₀.hom := M₀.smooth; have : Smooth fY := inferInstanceAs (Smooth (pullback.fst X₀.hom X₀.hom ≫ X₀.hom))
  let F := Over.pullback (Spec.algebraMap R K); let j₀ : F.obj X₀ ⟶ A.toOver := M₀.genericIso.hom ≫ Over.homMk M₀.U.ι rfl
  let gK : F.obj (X₀ ⊗ X₀) ⟶ A.toOver := lift (F.map (fst X₀ X₀) ≫ j₀) (F.map (snd X₀ X₀) ≫ j₀) ≫ μ[A.toOver]
  obtain ⟨i₀, U, hξU, f, hf, hfK⟩ := exists_translate_extension_at_specialFiber_generic C fY gK hξ
  obtain ⟨x₁, hx₁, hγ₁U⟩ := exists_section_leftGraph_mem X₀ η₀ hsp₀ U hξU hξ.1
  let γ₁ : X₀.left ⟶ Y := pullback.lift (X₀.hom ≫ x₁) (𝟙 X₀.left) (by rw [Category.assoc, hx₁, Category.comp_id, Category.id_comp])
  have hγ₁_over : γ₁ ≫ fY = X₀.hom := by change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ X₀.hom = _; rw [pullback.lift_fst_assoc, Category.assoc, hx₁, Category.comp_id]
  let W₁ := γ₁ ⁻¹ᵁ U; let M_W₁ := restrictOpenAny M₀ W₁ ⟨η₀, hγ₁U⟩; let f₁ : W₁.toScheme ⟶ C.M.W := (γ₁ ∣_ U) ≫ f
  have hγ₁U_over : (γ₁ ∣_ U) ≫ U.ι ≫ fY = W₁.ι ≫ X₀.hom := by rw [morphismRestrict_ι_assoc, hγ₁_over]
  have hf₁ : f₁ ≫ (C.M.W ↘ Spec (.of R)) = W₁.ι ≫ X₀.hom := by dsimp only [f₁]; rw [Category.assoc, hf, hγ₁U_over]
  let sK₁ : 𝟙_ (Over (Spec (.of K))) ⟶ F.obj X₀ := Over.homMk (pullback.lift (Spec.algebraMap R K ≫ x₁) (𝟙 _) (by simp [Category.assoc, hx₁])) (by simp [F, X₀])
  let x₁K : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver := sK₁ ≫ j₀
  have hfK' : F.map (Over.homMk f hf : Over.mk (U.ι ≫ fY) ⟶ Over.mk (C.M.W ↘ Spec (.of R))) ≫ C.M.genericIso.hom ≫ Over.homMk C.M.U.ι rfl =
      F.map (Over.homMk U.ι rfl : Over.mk (U.ι ≫ fY) ⟶ X₀ ⊗ X₀) ≫ gK ≫ (TauCeti.leftTranslation (C.D.a i₀)).inv := Over.OverMorphism.ext hfK
  let f₁' : M_W₁.W ⟶ C.M.W := f₁
  have hf₁' : f₁' ≫ (C.M.W ↘ Spec (.of R)) = M_W₁.W ↘ Spec (.of R) := hf₁
  have hf₁_gen : gFMap (K := K) (fX := M_W₁.W ↘ Spec (.of R)) f₁' hf₁' ≫ C.M.genericIso.hom.left ≫ C.M.U.ι =
      M_W₁.genericIso.hom.left ≫ M_W₁.U.ι ≫ (TauCeti.leftTranslation ((C.D.a i₀)⁻¹ * x₁K)).hom.left := by
    have h1 : F.map (Over.homMk f₁ hf₁ : Over.mk (W₁.ι ≫ X₀.hom) ⟶ Over.mk (C.M.W ↘ Spec (.of R))) ≫ C.M.genericIso.hom ≫ Over.homMk C.M.U.ι rfl =
        F.map (Over.homMk W₁.ι rfl : Over.mk (W₁.ι ≫ X₀.hom) ⟶ X₀) ≫ j₀ ≫ (TauCeti.leftTranslation ((C.D.a i₀)⁻¹ * x₁K)).hom := by
      change F.map ((Over.homMk (γ₁ ∣_ U) hγ₁U_over : Over.mk (W₁.ι ≫ X₀.hom) ⟶ Over.mk (U.ι ≫ fY)) ≫
        (Over.homMk f hf : Over.mk (U.ι ≫ fY) ⟶ Over.mk (C.M.W ↘ Spec (.of R)))) ≫ _ = _
      rw [F.map_comp, Category.assoc, hfK', ← Category.assoc, ← F.map_comp,
        show ((Over.homMk (γ₁ ∣_ U) hγ₁U_over : Over.mk (W₁.ι ≫ X₀.hom) ⟶ Over.mk (U.ι ≫ fY)) ≫ Over.homMk U.ι rfl : Over.mk (W₁.ι ≫ X₀.hom) ⟶ X₀ ⊗ X₀) =
          (Over.homMk W₁.ι rfl : Over.mk (W₁.ι ≫ X₀.hom) ⟶ X₀) ≫ Over.homMk γ₁ hγ₁_over from Over.OverMorphism.ext (morphismRestrict_ι γ₁ U),
        F.map_comp, Category.assoc, ← Category.assoc _ gK, generic_leftGraph_mul (M := M₀) x₁ hx₁, Category.assoc]
      refine congrArg (F.map _ ≫ ·) (congrArg (j₀ ≫ ·) ?_)
      rw [TauCeti.leftTranslation_inv, TauCeti.comp_leftTranslation_hom, TauCeti.leftTranslation_hom,
        TauCeti.leftTranslation_hom, ← _root_.mul_assoc]
      congr 1; rw [MonObj.comp_mul]
    have h1L := congrArg Over.Hom.left h1; dsimp only [j₀, F] at h1L; simp only [Over.comp_left, Over.homMk_left, Category.assoc] at h1L
    change gFMap (K := K) (fX := M_W₁.W ↘ Spec (.of R)) f₁' hf₁' ≫ C.M.genericIso.hom.left ≫ C.M.U.ι =
        (gFMap (K := K) (fX := W₁.ι ≫ (M₀.W ↘ Spec (.of R))) W₁.ι rfl ≫ M₀.genericIso.hom.left ≫ M₀.U.ι) ≫
        (TauCeti.leftTranslation ((C.D.a i₀)⁻¹ * x₁K)).hom.left at h1L
    rw [← restrictOpenAny_mark M₀ W₁ ⟨η₀, hγ₁U⟩] at h1L
    exact h1L.trans (Category.assoc ..)
  let η₁ : M_W₁.W := ⟨η₀, hγ₁U⟩
  have hη₁ : IsGenericPointOfSpecialFiber (M_W₁.W ↘ Spec (.of R)) η₁ :=
    ⟨hη₀.1, fun z hz hfz ↦ W₁.ι.isOpenEmbedding.injective (hη₀.2 _ (hz.map W₁.ι.continuous) hfz)⟩
  obtain ⟨-, U₁, V₁, _, hη'V₁, e₁, he₁⟩ := exists_openIso_at_genericPoint_of_diffFormOrder_le M_W₁ C.M ω
    f₁' (hf_over := ⟨hf₁'⟩) ((C.D.a i₀)⁻¹ * x₁K) hf₁_gen hη₁ n₀ hn₀_le
    ((diffFormOrder_restrictOpenAny M₀ ω W₁ ⟨η₀, hγ₁U⟩ hη₁ hη₀).trans hord₀).le
  let M₁ := M₀.translate x₁K⁻¹; let j₁ : F.obj X₀ ⟶ A.toOver := M₁.genericIso.hom ≫ Over.homMk M₁.U.ι rfl
  have hj₁ : j₁ = j₀ ≫ (TauCeti.leftTranslation x₁K⁻¹).hom := by
    ext1; simp only [j₁, j₀, M₁, SmoothGenericModel.translate, Iso.trans_hom, Over.comp_left, Over.homMk_left, Category.assoc]; rw [IsOpenImmersion.lift_fac]
  have hξV₁ : f ⟨ξ, hξU⟩ ∈ V₁ := by
    have hsp : (⟨ξ, hξU⟩ : U.toScheme) ⤳ ⟨γ₁ η₀, hγ₁U⟩ := U.ι.isOpenEmbedding.isInducing.specializes_iff.mp
      (hξ_sp (γ₁ η₀) (by rw [← Scheme.Hom.comp_apply, hγ₁_over]; exact hη₀.1))
    exact (hsp.map f.continuous).mem_open V₁.isOpen (by
      have heq : f ⟨γ₁ η₀, hγ₁U⟩ = f₁' η₁ := by
        change f ⟨γ₁ η₀, hγ₁U⟩ = f ((γ₁ ∣_ U) ⟨η₀, hγ₁U⟩); congr 1
        exact U.ι.isOpenEmbedding.injective (by change U.ι _ = ((γ₁ ∣_ U) ≫ U.ι) _; rw [morphismRestrict_ι]; rfl)
      rwa [heq])
  let U_h : Y.Opens := U.ι ''ᵁ (f ⁻¹ᵁ V₁); let u₁ : U₁.toScheme ⟶ X₀.left := (U₁.ι : U₁.toScheme ⟶ W₁.toScheme) ≫ W₁.ι
  let h : U_h.toScheme ⟶ X₀.left := (U.ι.isoImage (f ⁻¹ᵁ V₁)).inv ≫ (f ∣_ V₁) ≫ e₁.inv ≫ u₁
  have he₁_w : (e₁.inv ≫ U₁.ι) ≫ (M_W₁.W ↘ Spec (.of R)) = V₁.ι ≫ (C.M.W ↘ Spec (.of R)) := by
    rw [Category.assoc, ← hf₁', ← Category.assoc U₁.ι f₁', ← he₁, Category.assoc, Iso.inv_hom_id_assoc]
  have he₁_over : (e₁.inv ≫ u₁) ≫ X₀.hom = V₁.ι ≫ (C.M.W ↘ Spec (.of R)) := by
    change (e₁.inv ≫ U₁.ι) ≫ (M_W₁.W ↘ Spec (.of R)) = _; exact he₁_w
  have hh_over : h ≫ X₀.hom = U_h.ι ≫ fY := by dsimp only [h]; rw [Category.assoc, Category.assoc, he₁_over, morphismRestrict_ι_assoc, hf, Scheme.Hom.isoImage_inv_ι_assoc]
  have hh_compat : F.map (Over.homMk h hh_over : Over.mk (U_h.ι ≫ fY) ⟶ X₀) ≫ j₁ =
      (F.map (Over.homMk (U_h.ι ≫ prodFst X₀) (by rw [Category.assoc, Over.w]; rfl) : Over.mk (U_h.ι ≫ fY) ⟶ X₀) ≫ j₁) *
      (F.map (Over.homMk (U_h.ι ≫ prodSnd X₀) (by rw [Category.assoc, Over.w]; rfl) : Over.mk (U_h.ι ≫ fY) ⟶ X₀) ≫ j₁) := by
    have he₁_gen : F.map (Over.homMk (e₁.inv ≫ u₁) he₁_over : Over.mk (V₁.ι ≫ (C.M.W ↘ Spec (.of R))) ⟶ X₀) ≫ j₀ =
        F.map (Over.homMk V₁.ι rfl : Over.mk (V₁.ι ≫ (C.M.W ↘ Spec (.of R))) ⟶ Over.mk (C.M.W ↘ Spec (.of R))) ≫
          C.M.genericIso.hom ≫ Over.homMk C.M.U.ι rfl ≫ (TauCeti.leftTranslation ((C.D.a i₀)⁻¹ * x₁K)).inv := by
      rw [← cancel_mono (TauCeti.leftTranslation ((C.D.a i₀)⁻¹ * x₁K)).hom]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      ext1
      have : F.map (Over.homMk (e₁.inv ≫ u₁) he₁_over : Over.mk (V₁.ι ≫ (C.M.W ↘ Spec (.of R))) ⟶ X₀) =
          F.map (Over.homMk (e₁.inv ≫ U₁.ι) he₁_w :
            Over.mk (V₁.ι ≫ (C.M.W ↘ Spec (.of R))) ⟶ Over.mk (M_W₁.W ↘ Spec (.of R))) ≫
            F.map (Over.homMk W₁.ι rfl : Over.mk (M_W₁.W ↘ Spec (.of R)) ⟶ X₀) := by rw [← F.map_comp]; rfl
      rw [this]; dsimp only [j₀]; simp only [Over.comp_left, Over.homMk_left, Category.assoc]
      have hrm : gFMap (K := K) (fX := M_W₁.W ↘ Spec (.of R)) W₁.ι rfl ≫ M₀.genericIso.hom.left ≫ M₀.U.ι =
          M_W₁.genericIso.hom.left ≫ M_W₁.U.ι := (restrictOpenAny_mark M₀ W₁ ⟨η₀, hγ₁U⟩).symm
      have hcomp : ((Over.homMk (e₁.inv ≫ U₁.ι) he₁_w : Over.mk (V₁.ι ≫ (C.M.W ↘ Spec (.of R))) ⟶ Over.mk (M_W₁.W ↘ Spec (.of R))) ≫
          (Over.homMk f₁' hf₁' : Over.mk (M_W₁.W ↘ Spec (.of R)) ⟶ Over.mk (C.M.W ↘ Spec (.of R)))) = Over.homMk V₁.ι rfl :=
        Over.OverMorphism.ext (by change (e₁.inv ≫ U₁.ι) ≫ f₁' = V₁.ι; rw [Category.assoc, ← he₁, Iso.inv_hom_id_assoc])
      rw [← Category.assoc M₀.genericIso.hom.left M₀.U.ι, ← Category.assoc _ (M₀.genericIso.hom.left ≫ M₀.U.ι),
        hrm, Category.assoc, ← hf₁_gen, ← Category.assoc, ← Category.assoc, ← Over.comp_left, ← F.map_comp, hcomp, Category.assoc]
    have hfV_ov : ((U.ι.isoImage (f ⁻¹ᵁ V₁)).inv ≫ (f ∣_ V₁)) ≫ V₁.ι ≫ (C.M.W ↘ Spec (.of R)) = U_h.ι ≫ fY := by
      rw [Category.assoc, morphismRestrict_ι_assoc, hf, Scheme.Hom.isoImage_inv_ι_assoc]
    have hUhU_ov : ((U.ι.isoImage (f ⁻¹ᵁ V₁)).inv ≫ (f ⁻¹ᵁ V₁).ι) ≫ U.ι ≫ fY = U_h.ι ≫ fY := by rw [Category.assoc, Scheme.Hom.isoImage_inv_ι_assoc]
    have hh_j0 : F.map (Over.homMk h hh_over : Over.mk (U_h.ι ≫ fY) ⟶ X₀) ≫ j₀ =
        F.map (Over.homMk U_h.ι rfl : Over.mk (U_h.ι ≫ fY) ⟶ X₀ ⊗ X₀) ≫ gK ≫ (TauCeti.leftTranslation x₁K⁻¹).hom := by
      rw [show (Over.homMk h hh_over : Over.mk (U_h.ι ≫ fY) ⟶ X₀) =
        (Over.homMk ((U.ι.isoImage (f ⁻¹ᵁ V₁)).inv ≫ (f ∣_ V₁)) hfV_ov : Over.mk (U_h.ι ≫ fY) ⟶ Over.mk (V₁.ι ≫ (C.M.W ↘ Spec (.of R)))) ≫
        Over.homMk (e₁.inv ≫ u₁) he₁_over from Over.OverMorphism.ext (by simp [h, Category.assoc]),
        F.map_comp, Category.assoc, he₁_gen, ← Category.assoc, ← F.map_comp,
        show ((Over.homMk ((U.ι.isoImage (f ⁻¹ᵁ V₁)).inv ≫ (f ∣_ V₁)) hfV_ov : Over.mk (U_h.ι ≫ fY) ⟶ Over.mk (V₁.ι ≫ (C.M.W ↘ Spec (.of R)))) ≫ Over.homMk V₁.ι rfl : Over.mk (U_h.ι ≫ fY) ⟶ Over.mk (C.M.W ↘ Spec (.of R))) =
          (Over.homMk ((U.ι.isoImage (f ⁻¹ᵁ V₁)).inv ≫ (f ⁻¹ᵁ V₁).ι) hUhU_ov : Over.mk (U_h.ι ≫ fY) ⟶ Over.mk (U.ι ≫ fY)) ≫
          (Over.homMk f hf : Over.mk (U.ι ≫ fY) ⟶ Over.mk (C.M.W ↘ Spec (.of R))) from Over.OverMorphism.ext (by
            change ((U.ι.isoImage (f ⁻¹ᵁ V₁)).inv ≫ (f ∣_ V₁)) ≫ V₁.ι = ((U.ι.isoImage (f ⁻¹ᵁ V₁)).inv ≫ (f ⁻¹ᵁ V₁).ι) ≫ f
            rw [Category.assoc, morphismRestrict_ι, Category.assoc]),
        F.map_comp, Category.assoc, reassoc_of% hfK', ← Category.assoc, ← F.map_comp,
        show ((Over.homMk ((U.ι.isoImage (f ⁻¹ᵁ V₁)).inv ≫ (f ⁻¹ᵁ V₁).ι) hUhU_ov : Over.mk (U_h.ι ≫ fY) ⟶ Over.mk (U.ι ≫ fY)) ≫ Over.homMk U.ι rfl : Over.mk (U_h.ι ≫ fY) ⟶ X₀ ⊗ X₀) =
          Over.homMk U_h.ι rfl from Over.OverMorphism.ext (by change ((U.ι.isoImage (f ⁻¹ᵁ V₁)).inv ≫ (f ⁻¹ᵁ V₁).ι) ≫ U.ι = U_h.ι; rw [Category.assoc, Scheme.Hom.isoImage_inv_ι])]
      refine congrArg (F.map (Over.homMk U_h.ι rfl : Over.mk (U_h.ι ≫ fY) ⟶ X₀ ⊗ X₀) ≫ ·) (congrArg (gK ≫ ·) ?_)
      rw [TauCeti.leftTranslation_inv, TauCeti.leftTranslation_inv, TauCeti.comp_leftTranslation_hom,
        TauCeti.leftTranslation_hom, TauCeti.leftTranslation_hom, ← _root_.mul_assoc]
      congr 1; rw [← MonObj.comp_mul]; congr 1; simp only [mul_inv_rev, inv_inv, _root_.mul_assoc, mul_inv_cancel, mul_one]
    have hgK_mul : F.map (Over.homMk U_h.ι rfl : Over.mk (U_h.ι ≫ fY) ⟶ X₀ ⊗ X₀) ≫ gK =
        (F.map (Over.homMk (U_h.ι ≫ prodFst X₀) (by rw [Category.assoc, Over.w]; rfl) : Over.mk (U_h.ι ≫ fY) ⟶ X₀) ≫ j₀) *
        (F.map (Over.homMk (U_h.ι ≫ prodSnd X₀) (by rw [Category.assoc, Over.w]; rfl) : Over.mk (U_h.ι ≫ fY) ⟶ X₀) ≫ j₀) := by
      dsimp only [gK]; rw [comp_lift_assoc, Hom.mul_def]; congr 1; congr 1 <;> (rw [← Category.assoc, ← F.map_comp]; rfl)
    rw [hj₁, ← Category.assoc, hh_j0, Category.assoc, Category.assoc, ← Category.assoc _ gK, hgK_mul,
      ← Category.assoc _ (TauCeti.leftTranslation x₁K⁻¹).hom, TauCeti.comp_leftTranslation_hom, TauCeti.comp_leftTranslation_hom,
      ← Category.assoc _ j₀, ← Category.assoc _ j₀, TauCeti.comp_leftTranslation_hom, TauCeti.comp_leftTranslation_hom]
    set c := toUnit (F.obj (Over.mk (U_h.ι ≫ fY))) ≫ x₁K⁻¹
    set a := F.map (Over.homMk (U_h.ι ≫ prodFst X₀) (by rw [Category.assoc, Over.w]; rfl) : Over.mk (U_h.ι ≫ fY) ⟶ X₀) ≫ j₀
    set b := F.map (Over.homMk (U_h.ι ≫ prodSnd X₀) (by rw [Category.assoc, Over.w]; rfl) : Over.mk (U_h.ι ≫ fY) ⟶ X₀) ≫ j₀
    calc c * (c * (a * b)) = c * ((c * a) * b) := by rw [← _root_.mul_assoc c a b]
      _ = c * ((a * c) * b) := by rw [mul_comm c a]
      _ = c * (a * (c * b)) := by rw [_root_.mul_assoc a c b]
      _ = (c * a) * (c * b) := by rw [← _root_.mul_assoc c a (c * b)]
  let sw : Y ⟶ Y := (β_ X₀ X₀).hom.left; have hsw_id : sw ≫ sw = 𝟙 Y := congrArg Over.Hom.left (SymmetricCategory.symmetry X₀ X₀)
  have hξ_sw : sw ξ = ξ := by
    have hsp : ξ ⤳ sw ξ := hξ_sp (sw ξ) (by rw [← Scheme.Hom.comp_apply, Over.w (β_ X₀ X₀).hom]; exact hξ.1)
    exact (hsp.antisymm (by have := hsp.map sw.continuous; rwa [← Scheme.Hom.comp_apply, hsw_id] at this)).eq.symm
  let U_sym : Y.Opens := U_h ⊓ sw ⁻¹ᵁ U_h; have hξ_sym : ξ ∈ U_sym := ⟨⟨⟨ξ, hξU⟩, hξV₁, rfl⟩, show sw ξ ∈ U_h by rw [hξ_sw]; exact ⟨⟨ξ, hξU⟩, hξV₁, rfl⟩⟩
  let m : U_sym.toScheme ⟶ X₀.left := Y.homOfLE inf_le_left ≫ h
  have hm_over : m ≫ X₀.hom = U_sym.ι ≫ fY := by dsimp only [m]; rw [Category.assoc, hh_over, Scheme.homOfLE_ι_assoc]
  have hm_compat : F.map (Over.homMk m hm_over : Over.mk (U_sym.ι ≫ fY) ⟶ X₀) ≫ j₁ =
      (F.map (Over.homMk (U_sym.ι ≫ prodFst X₀) (by rw [Category.assoc, Over.w]; rfl) : Over.mk (U_sym.ι ≫ fY) ⟶ X₀) ≫ j₁) *
      (F.map (Over.homMk (U_sym.ι ≫ prodSnd X₀) (by rw [Category.assoc, Over.w]; rfl) : Over.mk (U_sym.ι ≫ fY) ⟶ X₀) ≫ j₁) := by
    have hm_fac : (Over.homMk m hm_over : Over.mk (U_sym.ι ≫ fY) ⟶ X₀) =
        (Over.homMk (Y.homOfLE inf_le_left) (by change Y.homOfLE _ ≫ U_h.ι ≫ fY = U_sym.ι ≫ fY; rw [Scheme.homOfLE_ι_assoc]) : Over.mk (U_sym.ι ≫ fY) ⟶ Over.mk (U_h.ι ≫ fY)) ≫
        Over.homMk h hh_over := rfl
    rw [hm_fac, F.map_comp, Category.assoc, hh_compat, MonObj.comp_mul, ← Category.assoc (F.map _), ← F.map_comp, ← Category.assoc (F.map _), ← F.map_comp]
    congr 1 <;> [congr 1; congr 1] <;> congr 1 <;> exact Over.OverMorphism.ext (by simp only [Over.comp_left, Over.homMk_left, Scheme.homOfLE_ι_assoc])
  have hsw_inv : sw ⁻¹ᵁ U_sym = U_sym := Opens.ext (Set.ext fun z ↦ by
    have hsw2 : sw (sw z) = z := by rw [← Scheme.Hom.comp_apply, hsw_id]; rfl
    change (sw z ∈ U_h ∧ sw (sw z) ∈ U_h) ↔ (z ∈ U_h ∧ sw z ∈ U_h); rw [hsw2, and_comm])
  let swSym : U_sym.toScheme ⟶ U_sym.toScheme := IsOpenImmersion.lift U_sym.ι (U_sym.ι ≫ sw) (by
    rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; change U_sym.ι z ∈ sw ⁻¹ᵁ U_sym; rw [hsw_inv]; exact z.2)
  have hswSym_ι : swSym ≫ U_sym.ι = U_sym.ι ≫ sw := IsOpenImmersion.lift_fac ..
  have hswSym_m : swSym ≫ m = m := by
    have h1 : (swSym ≫ m) ≫ X₀.hom = U_sym.ι ≫ fY := by rw [Category.assoc, hm_over, ← Category.assoc, hswSym_ι, Category.assoc, Over.w (β_ X₀ X₀).hom]
    have : IsSeparated (M₁.W ↘ Spec (.of R)) := inferInstanceAs (IsSeparated (M₀.W ↘ Spec (.of R)))
    refine @ext_of_generic_mark R K _ _ _ _ _ _ A _ (U_sym.ι ≫ fY) inferInstance M₁ inferInstance _ _ h1 hm_over ?_
    change F.map (Over.homMk (swSym ≫ m) h1 : Over.mk (U_sym.ι ≫ fY) ⟶ X₀) ≫ j₁ = F.map (Over.homMk m hm_over : Over.mk (U_sym.ι ≫ fY) ⟶ X₀) ≫ j₁
    have hfac : (Over.homMk (swSym ≫ m) h1 : Over.mk (U_sym.ι ≫ fY) ⟶ X₀) =
        (Over.homMk swSym (by change swSym ≫ U_sym.ι ≫ fY = U_sym.ι ≫ fY; rw [← Category.assoc, hswSym_ι, Category.assoc, Over.w (β_ X₀ X₀).hom]) : Over.mk (U_sym.ι ≫ fY) ⟶ Over.mk (U_sym.ι ≫ fY)) ≫
        Over.homMk m hm_over := rfl
    rw [hfac, F.map_comp, Category.assoc, hm_compat, MonObj.comp_mul, ← Category.assoc (F.map _), ← F.map_comp, ← Category.assoc (F.map _), ← F.map_comp, mul_comm]
    congr 1 <;> [congr 1; congr 1] <;> congr 1 <;> apply Over.OverMorphism.ext
    · change swSym ≫ U_sym.ι ≫ prodSnd X₀ = U_sym.ι ≫ prodFst X₀; rw [← Category.assoc, hswSym_ι, Category.assoc]; exact congrArg (U_sym.ι ≫ ·) (congrArg Over.Hom.left (braiding_hom_snd X₀ X₀))
    · change swSym ≫ U_sym.ι ≫ prodFst X₀ = U_sym.ι ≫ prodSnd X₀; rw [← Category.assoc, hswSym_ι, Category.assoc]; exact congrArg (U_sym.ι ≫ ·) (congrArg Over.Hom.left (braiding_hom_fst X₀ X₀))
  exact ⟨x₁K, U_sym, hξ_sym, m, hm_over, hsw_inv, hm_compat, swSym, hswSym_ι, hswSym_m⟩

lemma leftShear_of_symm_mul (ω : InvariantKaehlerBasis K A) (M₀ : SmoothGenericModel R K A)
    (x₁K : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) (n₀ : ℤ)
    (η₀ : M₀.W) (hη₀ : IsGenericPointOfSpecialFiber (M₀.W ↘ Spec (.of R)) η₀)
    (hsp₀ : ∀ y : M₀.W, (M₀.W ↘ Spec (.of R)) y = closedPoint R → η₀ ⤳ y) (hord₀ : diffFormOrder M₀ ω η₀ hη₀ = n₀)
    [IrreducibleSpace (TauCeti.specialFiber R (Over.mk (M₀.W ↘ Spec (.of R)) ⊗ Over.mk (M₀.W ↘ Spec (.of R))).hom).left]
    [IrreducibleSpace (TauCeti.genericFiber R K (Over.mk (M₀.W ↘ Spec (.of R)) ⊗ Over.mk (M₀.W ↘ Spec (.of R))).hom).left]
    [IsIntegral (Over.mk (M₀.W ↘ Spec (.of R)) ⊗ Over.mk (M₀.W ↘ Spec (.of R))).left]
    (ξ : (Over.mk (M₀.W ↘ Spec (.of R)) ⊗ Over.mk (M₀.W ↘ Spec (.of R))).left)
    (hξ : IsGenericPointOfSpecialFiber (Over.mk (M₀.W ↘ Spec (.of R)) ⊗ Over.mk (M₀.W ↘ Spec (.of R))).hom ξ)
    (hξ_sp : ∀ y, (Over.mk (M₀.W ↘ Spec (.of R)) ⊗ Over.mk (M₀.W ↘ Spec (.of R))).hom y = closedPoint R → ξ ⤳ y)
    (U_sym : (Over.mk (M₀.W ↘ Spec (.of R)) ⊗ Over.mk (M₀.W ↘ Spec (.of R))).left.Opens) (hξ_sym : ξ ∈ U_sym)
    (m : U_sym.toScheme ⟶ M₀.W) (hm_over : m ≫ (M₀.W ↘ Spec (.of R)) = U_sym.ι ≫ (Over.mk (M₀.W ↘ Spec (.of R)) ⊗ Over.mk (M₀.W ↘ Spec (.of R))).hom)
    (hm_compat :
      let X₀ := Over.mk (M₀.W ↘ Spec (.of R)); let F := Over.pullback (Spec.algebraMap R K)
      let M₁ := M₀.translate x₁K⁻¹; let j₁ : F.obj X₀ ⟶ A.toOver := M₁.genericIso.hom ≫ Over.homMk M₁.U.ι rfl
      F.map (Over.homMk m hm_over : Over.mk (U_sym.ι ≫ (X₀ ⊗ X₀).hom) ⟶ X₀) ≫ j₁ =
        (F.map (Over.homMk (U_sym.ι ≫ prodFst X₀) (by rw [Category.assoc, Over.w]; rfl) : Over.mk (U_sym.ι ≫ (X₀ ⊗ X₀).hom) ⟶ X₀) ≫ j₁) *
        (F.map (Over.homMk (U_sym.ι ≫ prodSnd X₀) (by rw [Category.assoc, Over.w]; rfl) : Over.mk (U_sym.ι ≫ (X₀ ⊗ X₀).hom) ⟶ X₀) ≫ j₁)) :
    let X₀ := Over.mk (M₀.W ↘ Spec (.of R))
    ∃ (ls : SBirationalIso (X₀ ⊗ X₀) (X₀ ⊗ X₀)) (hls_le : ls.source ≤ U_sym),
      ls.iso.hom ≫ ls.target.ι ≫ prodFst X₀ = ls.source.ι ≫ prodFst X₀ ∧
      ls.iso.hom ≫ ls.target.ι ≫ prodSnd X₀ = (X₀ ⊗ X₀).left.homOfLE hls_le ≫ m := by
  let X₀ := Over.mk (M₀.W ↘ Spec (.of R)); let Y := (X₀ ⊗ X₀).left; let fY := (X₀ ⊗ X₀).hom
  let F := Over.pullback (Spec.algebraMap R K); let M₁ := M₀.translate x₁K⁻¹; let j₁ : F.obj X₀ ⟶ A.toOver := M₁.genericIso.hom ≫ Over.homMk M₁.U.ι rfl
  have hm_over' : m ≫ X₀.hom = U_sym.ι ≫ fY := hm_over
  have : Smooth X₀.hom := M₀.smooth; have : Smooth fY := inferInstanceAs (Smooth (pullback.fst X₀.hom X₀.hom ≫ X₀.hom))
  let σ : U_sym.toScheme ⟶ Y := pullback.lift (U_sym.ι ≫ prodFst X₀) m (by rw [Category.assoc, Over.w (fst X₀ X₀), hm_over'])
  have hσ_fst : σ ≫ prodFst X₀ = U_sym.ι ≫ prodFst X₀ := pullback.lift_fst ..; have hσ_snd : σ ≫ prodSnd X₀ = m := pullback.lift_snd ..
  have hσ_over : σ ≫ fY = U_sym.ι ≫ fY := by change σ ≫ prodFst X₀ ≫ X₀.hom = _; rw [← Category.assoc, hσ_fst, Category.assoc]; rfl
  let ξ_U : U_sym.toScheme := ⟨ξ, hξ_sym⟩; let cR : Spec (.of R) := closedPoint R
  have hσ_ξ : σ ξ_U = ξ := by
    by_contra hne
    have hsp1 : ξ ⤳ σ ξ_U := hξ_sp (σ ξ_U) (by rw [← Scheme.Hom.comp_apply, hσ_over, Scheme.Hom.comp_apply]; exact hξ.1)
    let O : Y.Opens := ⟨(closure {σ ξ_U})ᶜ, isClosed_closure.isOpen_compl⟩
    have hξO : ξ ∈ O ⊓ U_sym := ⟨fun hcl ↦ hne ((hsp1.antisymm (specializes_iff_mem_closure.mpr hcl)).eq.symm), hξ_sym⟩
    obtain ⟨x, hx, hγη⟩ := exists_section_leftGraph_mem X₀ η₀ hsp₀ (O ⊓ U_sym) hξO hξ.1
    let γ : X₀.left ⟶ Y := pullback.lift (X₀.hom ≫ x) (𝟙 X₀.left) (by rw [Category.assoc, hx, Category.comp_id, Category.id_comp])
    have hγ_over : γ ≫ fY = X₀.hom := by change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ X₀.hom = _; rw [pullback.lift_fst_assoc, Category.assoc, hx, Category.comp_id]
    let Wx : X₀.left.Opens := γ ⁻¹ᵁ U_sym; let Wx' : M₁.W.Opens := Wx
    let M_Wx := restrictOpenAny M₁ Wx' ⟨η₀, hγη.2⟩; let mx : Wx.toScheme ⟶ X₀.left := (γ ∣_ U_sym) ≫ m
    have hγU_over : (γ ∣_ U_sym) ≫ U_sym.ι ≫ fY = Wx.ι ≫ X₀.hom := by rw [morphismRestrict_ι_assoc, hγ_over]
    have hmx_over : mx ≫ X₀.hom = Wx.ι ≫ X₀.hom := by dsimp only [mx]; rw [Category.assoc, hm_over', hγU_over]
    let mx' : M_Wx.W ⟶ M₁.W := mx
    have hmx'_over : mx' ≫ (M₁.W ↘ Spec (.of R)) = M_Wx.W ↘ Spec (.of R) := hmx_over
    let sKx : 𝟙_ (Over (Spec (.of K))) ⟶ F.obj X₀ := Over.homMk (pullback.lift (Spec.algebraMap R K ≫ x) (𝟙 _) (by simp [Category.assoc, hx])) (by simp [F, X₀])
    have hmx_gen : gFMap (K := K) (fX := M_Wx.W ↘ Spec (.of R)) mx' hmx'_over ≫ M₁.genericIso.hom.left ≫ M₁.U.ι =
        M_Wx.genericIso.hom.left ≫ M_Wx.U.ι ≫ (TauCeti.leftTranslation (sKx ≫ j₁)).hom.left := by
      have h1 : F.map (Over.homMk mx hmx_over : Over.mk (Wx.ι ≫ X₀.hom) ⟶ X₀) ≫ j₁ =
          F.map (Over.homMk Wx.ι rfl : Over.mk (Wx.ι ≫ X₀.hom) ⟶ X₀) ≫ j₁ ≫ (TauCeti.leftTranslation (sKx ≫ j₁)).hom := by
        change F.map ((Over.homMk (γ ∣_ U_sym) hγU_over : Over.mk (Wx.ι ≫ X₀.hom) ⟶ Over.mk (U_sym.ι ≫ fY)) ≫
          (Over.homMk m hm_over' : Over.mk (U_sym.ι ≫ fY) ⟶ X₀)) ≫ j₁ = _
        rw [F.map_comp, Category.assoc, hm_compat, MonObj.comp_mul, ← Category.assoc (F.map _), ← F.map_comp, ← Category.assoc (F.map _), ← F.map_comp,
          show ((Over.homMk (γ ∣_ U_sym) hγU_over : Over.mk (Wx.ι ≫ X₀.hom) ⟶ Over.mk (U_sym.ι ≫ fY)) ≫ Over.homMk (U_sym.ι ≫ prodFst X₀) (by rw [Category.assoc, Over.w]; rfl) : Over.mk (Wx.ι ≫ X₀.hom) ⟶ X₀) =
            (Over.homMk Wx.ι rfl : Over.mk (Wx.ι ≫ X₀.hom) ⟶ X₀) ≫ Over.homMk (X₀.hom ≫ x) (by rw [Category.assoc, hx, Category.comp_id]) from Over.OverMorphism.ext (by dsimp only [Wx]; simp [morphismRestrict_ι_assoc, γ]),
          show ((Over.homMk (γ ∣_ U_sym) hγU_over : Over.mk (Wx.ι ≫ X₀.hom) ⟶ Over.mk (U_sym.ι ≫ fY)) ≫ Over.homMk (U_sym.ι ≫ prodSnd X₀) (by rw [Category.assoc, Over.w]; rfl) : Over.mk (Wx.ι ≫ X₀.hom) ⟶ X₀) =
            Over.homMk Wx.ι rfl from Over.OverMorphism.ext (by dsimp only [Wx]; simp [morphismRestrict_ι_assoc, γ]),
          F.map_comp, Category.assoc, TauCeti.comp_leftTranslation_hom, MonObj.comp_mul]
        congr 1; rw [← Category.assoc (toUnit (F.obj X₀))]
        refine congrArg (F.map (Over.homMk Wx.ι rfl : Over.mk (Wx.ι ≫ X₀.hom) ⟶ X₀) ≫ ·) (congrArg (· ≫ j₁) ?_)
        ext1; apply pullback.hom_ext
        · change gFMap (K := K) (X₀.hom ≫ x) _ ≫ TauCeti.genericFiberι R K X₀.hom = _
          rw [gFMap_ι, Over.comp_left, Category.assoc, show sKx.left ≫ pullback.fst X₀.hom (Spec.algebraMap R K) = Spec.algebraMap R K ≫ x from pullback.lift_fst ..,
            ← Category.assoc, show (toUnit (F.obj X₀)).left = (F.obj X₀).hom from rfl, TauCeti.genericFiberι_toBase, Category.assoc]; rfl
        · simp [F, X₀, sKx]
      have h1L := congrArg Over.Hom.left h1; dsimp only [j₁, F] at h1L; simp only [Over.comp_left] at h1L
      change gFMap (K := K) (fX := M_Wx.W ↘ Spec (.of R)) mx' hmx'_over ≫ M₁.genericIso.hom.left ≫ M₁.U.ι =
          (gFMap (K := K) (fX := Wx'.ι ≫ (M₁.W ↘ Spec (.of R))) Wx'.ι rfl ≫ M₁.genericIso.hom.left ≫ M₁.U.ι) ≫
          (TauCeti.leftTranslation (sKx ≫ j₁)).hom.left at h1L
      rw [← restrictOpenAny_mark M₁ Wx' ⟨η₀, hγη.2⟩] at h1L
      exact h1L.trans (Category.assoc ..)
    let ηx : M_Wx.W := ⟨η₀, hγη.2⟩
    have hηx : IsGenericPointOfSpecialFiber (M_Wx.W ↘ Spec (.of R)) ηx := ⟨hη₀.1, fun z hz hfz ↦ Wx'.ι.isOpenEmbedding.injective (hη₀.2 _ (hz.map Wx'.ι.continuous) hfz)⟩
    have hordM₁ : ∀ (η' : M₁.W) (hη' : IsGenericPointOfSpecialFiber (M₁.W ↘ Spec (.of R)) η'), n₀ ≤ diffFormOrder M₁ ω η' hη' := fun η' hη' ↦ by
      have heq : η' = η₀ := (hη'.2 η₀ (hsp₀ η' hη'.1) hη₀.1).symm; subst heq; exact (diffFormOrder_translate M₀ ω x₁K⁻¹ η' hη').symm ▸ hord₀.ge
    have hmx_gen_pt : IsGenericPointOfSpecialFiber X₀.hom (mx' ηx) :=
      (exists_openIso_at_genericPoint_of_diffFormOrder_le M_Wx M₁ ω mx' (hf_over := ⟨hmx'_over⟩) (sKx ≫ j₁) hmx_gen hηx n₀ hordM₁
        ((diffFormOrder_restrictOpenAny M₁ ω Wx' ⟨η₀, hγη.2⟩ hηx hη₀).trans ((diffFormOrder_translate M₀ ω x₁K⁻¹ η₀ hη₀).trans hord₀)).le).1
    have hmx_eq : mx ηx = η₀ := (hmx_gen_pt.2 η₀ (hsp₀ _ hmx_gen_pt.1) hη₀.1).symm
    have hσ_fix : σ ⟨γ η₀, hγη.2⟩ = γ η₀ := by
      have hfst : prodFst X₀ (σ ⟨γ η₀, hγη.2⟩) = x cR := by
        change (σ ≫ prodFst X₀) ⟨γ η₀, hγη.2⟩ = x cR; rw [hσ_fst]; change (γ ≫ prodFst X₀) η₀ = _
        rw [show γ ≫ prodFst X₀ = X₀.hom ≫ x from pullback.lift_fst .., Scheme.Hom.comp_apply]; exact congrArg x hη₀.1
      obtain ⟨y, hy⟩ : σ ⟨γ η₀, hγη.2⟩ ∈ Set.range γ := by dsimp only [γ]; rw [range_leftGraph X₀ x hx]; exact ⟨cR, hfst.symm⟩
      have hy_eq : y = η₀ := by
        have h1 : prodSnd X₀ (γ y) = y := by rw [← Scheme.Hom.comp_apply, show γ ≫ prodSnd X₀ = 𝟙 _ from pullback.lift_snd ..]; rfl
        rw [← h1, hy]; change (σ ≫ prodSnd X₀) ⟨γ η₀, hγη.2⟩ = η₀; rw [hσ_snd]; convert hmx_eq using 1
        change m ⟨γ η₀, hγη.2⟩ = m ((γ ∣_ U_sym) ⟨η₀, hγη.2⟩); congr 1
        exact U_sym.ι.isOpenEmbedding.injective (by change U_sym.ι _ = ((γ ∣_ U_sym) ≫ U_sym.ι) _; rw [morphismRestrict_ι]; rfl)
      rw [← hy, hy_eq]
    have hsp_u : ξ_U ⤳ ⟨γ η₀, hγη.2⟩ := U_sym.ι.isOpenEmbedding.isInducing.specializes_iff.mp (hξ_sp (γ η₀) (by rw [← Scheme.Hom.comp_apply, hγ_over]; exact hη₀.1))
    exact hγη.1 (specializes_iff_mem_closure.mp (hσ_fix ▸ hsp_u.map σ.continuous))
  have : Nonempty U_sym.toScheme := ⟨ξ_U⟩; have : IsIntegral U_sym.toScheme := isIntegral_of_isOpenImmersion U_sym.ι
  have hξU_sp : IsGenericPointOfSpecialFiber (U_sym.ι ≫ fY) ξ_U := ⟨hξ.1, fun z hz hfz ↦ U_sym.ι.isOpenEmbedding.injective (hξ.2 _ (hz.map U_sym.ι.continuous) hfz)⟩
  have : IsDomain (U_sym.toScheme.presheaf.stalk ξ_U) := isDomain_stalk_of_smooth_dvr (U_sym.ι ≫ fY) ξ_U
  have : IsDiscreteValuationRing (U_sym.toScheme.presheaf.stalk ξ_U) := isDiscreteValuationRing_stalk_of_isGenericPointOfSpecialFiber _ hξU_sp
  have : IsDomain (Y.presheaf.stalk (σ ξ_U)) := isDomain_stalk_of_smooth_dvr fY (σ ξ_U)
  have : IsDiscreteValuationRing (Y.presheaf.stalk (σ ξ_U)) := isDiscreteValuationRing_stalk_of_isGenericPointOfSpecialFiber fY (hσ_ξ.symm ▸ hξ)
  have : IsOpenImmersion (TauCeti.genericFiberι R K fY) := TauCeti.isOpenImmersion_genericFiberι R K fY
  have : IsOpenImmersion (TauCeti.genericFiberι R K (U_sym.ι ≫ fY)) := TauCeti.isOpenImmersion_genericFiberι R K _
  have : IsOpenImmersion (gFMap (K := K) (fX := U_sym.ι ≫ fY) U_sym.ι rfl) := isOpenImmersion_gFMap U_sym.ι rfl
  let jY : F.obj (X₀ ⊗ X₀) ⟶ A.toOver ⊗ A.toOver := lift (F.map (fst X₀ X₀) ≫ j₁) (F.map (snd X₀ X₀) ≫ j₁)
  have hjY_eq : jY = inv (Functor.LaxMonoidal.μ F X₀ X₀) ≫ (j₁ ⊗ₘ j₁) :=
    (IsIso.eq_inv_comp _).mpr (by apply CartesianMonoidalCategory.hom_ext <;> simp [jY])
  have : IsOpenImmersion j₁.left := by have : IsIso M₁.genericIso.hom.left := ((Over.forget _).mapIso M₁.genericIso).isIso_hom; change IsOpenImmersion (M₁.genericIso.hom.left ≫ M₁.U.ι); infer_instance
  have : IsOpenImmersion (j₁ ⊗ₘ j₁).left := by have : (j₁ ⊗ₘ j₁).left = pullback.map _ _ _ _ j₁.left j₁.left (𝟙 _) (by simp [Over.w]) (by simp [Over.w]) := rfl; rw [this]; infer_instance
  have : IsIso (inv (Functor.LaxMonoidal.μ F X₀ X₀)).left := ((Over.forget _).mapIso (asIso (inv (Functor.LaxMonoidal.μ F X₀ X₀)))).isIso_hom
  have : IsOpenImmersion jY.left := by
    rw [hjY_eq]; change IsOpenImmersion ((inv (Functor.LaxMonoidal.μ F X₀ X₀)).left ≫ (j₁ ⊗ₘ j₁).left); infer_instance
  have : IsIntegral (A.toOver ⊗ A.toOver).left := show IsIntegral (pullback A.toOver.hom A.toOver.hom) from TauCeti.AlgebraicGeometry.AbelianVariety.prod_toScheme A A ▸ inferInstance
  have hne_UK : Nonempty (TauCeti.genericFiber R K (U_sym.ι ≫ fY)).left := by
    obtain ⟨_, hyU, z, hz⟩ := (SmoothGenericModel.isDominant_genericFiberι_of_flat (K := K) fY).denseRange.inter_open_nonempty U_sym U_sym.isOpen ⟨ξ, hξ_sym⟩
    obtain ⟨u, hu⟩ : TauCeti.genericFiberι R K fY z ∈ Set.range U_sym.ι := by rw [Scheme.Opens.range_ι, hz]; exact hyU
    obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback u ((TauCeti.genericFiber R K fY).hom z)
      (by rw [Scheme.Hom.comp_apply, hu, ← Scheme.Hom.comp_apply, TauCeti.genericFiberι_toBase, Scheme.Hom.comp_apply])
    exact ⟨w⟩
  have : IrreducibleSpace (F.obj (X₀ ⊗ X₀)).left := inferInstanceAs (IrreducibleSpace (TauCeti.genericFiber R K fY).left)
  have : Nonempty (F.obj (X₀ ⊗ X₀)).left := inferInstance
  have : IsIntegral (TauCeti.genericFiber R K (U_sym.ι ≫ fY)).left := isIntegral_of_isOpenImmersion (TauCeti.genericFiberι R K (U_sym.ι ≫ fY))
  have : IsIntegral (F.obj (X₀ ⊗ X₀)).left := isIntegral_of_isOpenImmersion (TauCeti.genericFiberι R K fY)
  let lsA : A.toOver ⊗ A.toOver ≅ A.toOver ⊗ A.toOver :=
    { hom := lift (fst A.toOver A.toOver) μ[A.toOver]
      inv := lift (fst A.toOver A.toOver) (lift (fst A.toOver A.toOver ≫ ι[A.toOver]) (snd A.toOver A.toOver) ≫ μ[A.toOver])
      hom_inv_id := by apply CartesianMonoidalCategory.hom_ext; simp; rw [Category.assoc, lift_snd, Category.id_comp, comp_lift_assoc, ← Category.assoc, lift_fst, lift_snd]; exact (GrpObj.lift_inv_left_eq _ _ _).mpr (by simp)
      inv_hom_id := by apply CartesianMonoidalCategory.hom_ext; simp; rw [Category.assoc, lift_snd, Category.id_comp]; exact (GrpObj.eq_lift_inv_left _ _ _).mp rfl }
  have hσK : gFMap (K := K) σ hσ_over ≫ jY.left = (gFMap (K := K) (fX := U_sym.ι ≫ fY) U_sym.ι rfl ≫ jY.left) ≫ lsA.hom.left := by
    have hO : F.map (Over.homMk σ hσ_over : Over.mk (U_sym.ι ≫ fY) ⟶ X₀ ⊗ X₀) ≫ jY =
        F.map (Over.homMk U_sym.ι rfl : Over.mk (U_sym.ι ≫ fY) ⟶ X₀ ⊗ X₀) ≫ jY ≫ lsA.hom := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [jY, lsA, Category.assoc, lift_fst]; rw [← Category.assoc, ← F.map_comp, ← Category.assoc, ← F.map_comp]; congr 2; exact Over.OverMorphism.ext hσ_fst
      · simp only [jY, lsA, Category.assoc, lift_snd]; rw [← Category.assoc, ← F.map_comp,
          show (Over.homMk σ hσ_over : Over.mk (U_sym.ι ≫ fY) ⟶ X₀ ⊗ X₀) ≫ snd X₀ X₀ = Over.homMk m hm_over' from Over.OverMorphism.ext hσ_snd, hm_compat,
          comp_lift_assoc, ← Category.assoc (F.map _), ← F.map_comp, ← Category.assoc (F.map _), ← F.map_comp, Hom.mul_def]; rfl
    simpa only [Over.comp_left, Category.assoc] using congrArg Over.Hom.left hO
  let jU := gFMap (K := K) (fX := U_sym.ι ≫ fY) U_sym.ι rfl ≫ jY.left
  have : IsDominant jU := SmoothGenericModel.isDominant_of_isOpenImmersion_nonempty jU
  have : IsDominant jY.left := SmoothGenericModel.isDominant_of_isOpenImmersion_nonempty jY.left
  have : IsIso lsA.hom.left := ((Over.forget _).mapIso lsA).isIso_hom
  have : IsDominant (gFMap (K := K) σ hσ_over) := ⟨by
    rw [DenseRange, dense_iff_inter_open]; intro O hO ⟨y₀, hy₀⟩
    have hd : IsDominant (gFMap (K := K) σ hσ_over ≫ jY.left) := hσK ▸ inferInstance
    obtain ⟨_, ⟨x, hxO, rfl⟩, z, hz⟩ := hd.denseRange.inter_open_nonempty _ (jY.left.isOpenEmbedding.isOpenMap _ hO) ⟨jY.left y₀, y₀, hy₀, rfl⟩
    exact ⟨x, hxO, z, jY.left.isOpenEmbedding.injective ((Scheme.Hom.comp_apply _ jY.left z).symm.trans hz)⟩⟩
  have : IsDominant (TauCeti.genericFiberι R K fY) := SmoothGenericModel.isDominant_genericFiberι_of_flat fY
  have : IsDominant (TauCeti.genericFiberι R K (U_sym.ι ≫ fY)) := SmoothGenericModel.isDominant_genericFiberι_of_flat _
  have : IsDominant σ := by
    have hdom : IsDominant (gFMap (K := K) σ hσ_over ≫ TauCeti.genericFiberι R K fY) := inferInstance
    rw [gFMap_ι (K := K) σ hσ_over] at hdom
    exact IsDominant.of_comp (TauCeti.genericFiberι R K (U_sym.ι ≫ fY)) σ
  have hff1 : jY.left.functionFieldMap ≫ (gFMap (K := K) σ hσ_over).functionFieldMap = lsA.hom.left.functionFieldMap ≫ jU.functionFieldMap := by
    rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp]; exact functionFieldMap_congr hσK
  have hff2 : (TauCeti.genericFiberι R K fY).functionFieldMap ≫ (gFMap (K := K) σ hσ_over).functionFieldMap =
      σ.functionFieldMap ≫ (TauCeti.genericFiberι R K (U_sym.ι ≫ fY)).functionFieldMap := by
    rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp]; exact functionFieldMap_congr (gFMap_ι σ hσ_over)
  have : IsIso (gFMap (K := K) σ hσ_over).functionFieldMap := by
    have : IsIso (jY.left.functionFieldMap ≫ (gFMap (K := K) σ hσ_over).functionFieldMap) := hff1 ▸ inferInstance; exact IsIso.of_isIso_comp_left jY.left.functionFieldMap _
  have : IsIso σ.functionFieldMap := by
    have : IsIso (σ.functionFieldMap ≫ (TauCeti.genericFiberι R K (U_sym.ι ≫ fY)).functionFieldMap) := hff2 ▸ inferInstance
    exact IsIso.of_isIso_comp_right σ.functionFieldMap (TauCeti.genericFiberι R K (U_sym.ι ≫ fY)).functionFieldMap
  have : IsIso (σ.stalkMap ξ_U) := (ConcreteCategory.isIso_iff_bijective (σ.stalkMap ξ_U)).mpr <|
    ringEquiv_of_isLocalHom_dvr (σ.stalkMap ξ_U).hom (asIso σ.functionFieldMap).commRingCatIsoToRingEquiv (σ.functionFieldMap_algebraMap_stalk ξ_U)
  have : LocallyOfFiniteType (σ ≫ fY) := hσ_over.symm ▸ inferInstance; have : LocallyOfFiniteType σ := locallyOfFiniteType_of_comp σ fY
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian fY; have : IsLocallyNoetherian U_sym.toScheme := LocallyOfFiniteType.isLocallyNoetherian (U_sym.ι ≫ fY)
  obtain ⟨U_ls, V_ls, hξ_Uls, hξ_Vls, e_ls, he_ls⟩ := openIso_of_isIso_stalkMap σ ξ_U
  let src_ls : Y.Opens := U_sym.ι ''ᵁ U_ls; have hls_le : src_ls ≤ U_sym := fun _ ⟨u, _, hx⟩ ↦ hx ▸ u.2
  have hls_hom : (U_sym.ι.isoImage U_ls).inv ≫ U_ls.ι = Y.homOfLE hls_le := by rw [← cancel_mono U_sym.ι, Category.assoc, Scheme.Hom.isoImage_inv_ι, Scheme.homOfLE_ι]
  refine ⟨{ source := src_ls, sDense_source := isSDense_of_irreducible_fibers (K := K) fY src_ls ⟨ξ_U, hξ_Uls, rfl⟩ hξ.1
            target := V_ls, sDense_target := isSDense_of_irreducible_fibers (K := K) fY V_ls (hσ_ξ ▸ hξ_Vls) hξ.1
            iso := (U_sym.ι.isoImage U_ls).symm ≪≫ e_ls
            over := by dsimp only [Iso.trans_hom, Iso.symm_hom]; rw [Category.assoc, reassoc_of% he_ls, ← Category.assoc, hls_hom, hσ_over, Scheme.homOfLE_ι_assoc] },
    hls_le,
    by dsimp only [Iso.trans_hom, Iso.symm_hom]; rw [Category.assoc, reassoc_of% he_ls, ← Category.assoc, hls_hom, hσ_fst, Scheme.homOfLE_ι_assoc],
    by dsimp only [Iso.trans_hom, Iso.symm_hom]; rw [Category.assoc, reassoc_of% he_ls, ← Category.assoc, hls_hom, hσ_snd]⟩

end MulAndShear
end Lib.AlgebraicGeometry.Neron.Existence.BiratAux
