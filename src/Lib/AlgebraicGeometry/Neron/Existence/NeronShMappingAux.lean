module

public import Lib.AlgebraicGeometry.Neron.Existence.NeronShGlue
public import Lib.AlgebraicGeometry.Neron.Existence.NeronShIdentity
public import Lib.AlgebraicGeometry.Neron.Existence.NeronShIdentityChart
public import Lib.AlgebraicGeometry.Neron.Existence.NeronShSliceOpen
import Lib.AlgebraicGeometry.Neron.Existence.NeronShSlice
import Lib.AlgebraicGeometry.Neron.Existence.NeronStrictLawBiratAux
import Lib.AlgebraicGeometry.Neron.Existence.NeronStrictLawOpenIso
import Lib.AlgebraicGeometry.Neron.Existence.SpreadOutHelpers
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Over

/-!
# Local Codimension-1 Extension for Smooth Test Schemes (BLR §4.4, §7.1)

Proves `exists_local_extension_at_specialFiber_generic`: for any smooth `R`-scheme `Y`, generic
point `η` of `Y_s`, and generic-fibre morphism `fK : Y_K ⟶ A`, there exist an open `U_η ∋ η`
and an `R`-morphism `h_η : U_η ⟶ GD.N` extending `fK` via `GD.eN`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  IsLocalRing MonObj
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

open BiratAux StrictBirationalGroupLaw StrictBirationalGroupLaw.TransGlueSystem

section LocalMapping

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
  {A : TauCeti.AlgebraicGeometry.AbelianVariety K}

private lemma map_toUnit_eq (Z : Over (Spec (.of R))) :
    (Over.pullback (Spec.algebraMap R K)).map (toUnit Z) =
      toUnit ((Over.pullback (Spec.algebraMap R K)).obj Z) ≫
        Functor.LaxMonoidal.ε (Over.pullback (Spec.algebraMap R K)) := by
  let F := Over.pullback (Spec.algebraMap R K)
  rw [← Category.comp_id (F.map (toUnit Z)), ← Functor.Monoidal.η_ε F, ← Category.assoc]
  exact congrArg (· ≫ Functor.LaxMonoidal.ε F) (toUnit_unique _ _)

private lemma leftTranslation_comp_inv' (a b : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
    (TauCeti.leftTranslation a).hom ≫ (TauCeti.leftTranslation b).inv =
      (TauCeti.leftTranslation (b⁻¹ * a)).hom := by
  rw [TauCeti.leftTranslation_inv, TauCeti.leftTranslation_hom, TauCeti.leftTranslation_hom,
    TauCeti.leftTranslation_hom, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
    toUnit_unique ((toUnit A.toOver ≫ a * 𝟙 A.toOver) ≫ toUnit A.toOver) (toUnit A.toOver),
    ← _root_.mul_assoc, ← MonObj.comp_mul]

section SwapSlice

variable [IsDomain R] [IsDiscreteValuationRing R] [TauCeti.IsStrictlyHenselianLocalRing R]

private lemma exists_swap_slice_mem_open {Y X : Over (Spec (.of R))} [Smooth Y.hom]
    {ηY : Y.left} (hη : IsGenericPointOfSpecialFiber Y.hom ηY)
    {η₀ : X.left} (hη₀ : IsGenericPointOfSpecialFiber X.hom η₀)
    {ξ : (Y ⊗ X).left} (hfst : (fst Y X).left ξ = ηY) (hsnd : (snd Y X).left ξ = η₀)
    {U : (Y ⊗ X).left.Opens} (hξU : ξ ∈ U) {V_Y : Y.left.Opens} (hη_VY : ηY ∈ V_Y) :
    ∃ y₀ : 𝟙_ (Over (Spec (.of R))) ⟶ Y, y₀.left (closedPoint R) ∈ V_Y ∧
      ∀ w, pullback.lift (X.hom ≫ y₀.left) (𝟙 X.left) w η₀ ∈ U := by
  let e_swap : (X ⊗ Y).left ⟶ (Y ⊗ X).left :=
    pullback.lift (pullback.snd X.hom Y.hom) (pullback.fst X.hom Y.hom) pullback.condition.symm
  let e_swap_inv : (Y ⊗ X).left ⟶ (X ⊗ Y).left :=
    pullback.lift (pullback.snd Y.hom X.hom) (pullback.fst Y.hom X.hom) pullback.condition.symm
  have he_swap_inv : e_swap_inv ≫ e_swap = 𝟙 (Y ⊗ X).left := by
    apply pullback.hom_ext <;> dsimp only [e_swap, e_swap_inv]
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.id_comp]
  let ξ' : (X ⊗ Y).left := e_swap_inv ξ
  have hξ'_fst : (fst X Y).left ξ' = η₀ := by
    change (e_swap_inv ≫ pullback.fst X.hom Y.hom) ξ = η₀
    dsimp only [e_swap_inv]; rw [pullback.lift_fst]; exact hsnd
  have hξ'_snd : (snd X Y).left ξ' = ηY := by
    change (e_swap_inv ≫ pullback.snd X.hom Y.hom) ξ = ηY
    dsimp only [e_swap_inv]; rw [pullback.lift_snd]; exact hfst
  let U' : (X ⊗ Y).left.Opens := (e_swap ⁻¹ᵁ U) ⊓ ((snd X Y).left ⁻¹ᵁ V_Y)
  have hξ'_U' : ξ' ∈ U' := ⟨by
    change e_swap (e_swap_inv ξ) ∈ U
    rw [← Scheme.Hom.comp_apply, he_swap_inv]
    exact hξU,
    by change (snd X Y).left ξ' ∈ V_Y; rw [hξ'_snd]; exact hη_VY⟩
  obtain ⟨y₀, hy₀_mem⟩ := exists_section_slice_mem_open hη₀ hη hξ'_fst hξ'_snd hξ'_U'
  refine ⟨y₀, ?_, fun w ↦ ?_⟩
  · have hm : (snd X Y).left (pullback.lift (𝟙 X.left) (X.hom ≫ y₀.left) _ η₀) ∈ V_Y :=
      hy₀_mem.2
    have h_snd : ∀ w₀, pullback.lift (𝟙 X.left) (X.hom ≫ y₀.left) w₀ ≫ (snd X Y).left =
        X.hom ≫ y₀.left := fun w₀ ↦ pullback.lift_snd _ _ _
    rw [← Scheme.Hom.comp_apply _ (snd X Y).left, h_snd _, Scheme.Hom.comp_apply, hη₀.1] at hm
    exact hm
  · have hm : e_swap (pullback.lift (𝟙 X.left) (X.hom ≫ y₀.left) _ η₀) ∈ U := hy₀_mem.1
    have hfac : ∀ w₀, pullback.lift (𝟙 X.left) (X.hom ≫ y₀.left) w₀ ≫ e_swap =
        pullback.lift (X.hom ≫ y₀.left) (𝟙 X.left) w := fun w₀ ↦ by
      apply pullback.hom_ext <;> dsimp only [e_swap]
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, pullback.lift_snd]
    rwa [← Scheme.Hom.comp_apply _ e_swap, hfac _] at hm

end SwapSlice

section DVRSection

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

/-- Local codimension-1 extension at a generic point `ηY` of the special fibre of a smooth
`R`-scheme `Y`, into the glued Néron model `GD.N`. -/
theorem exists_local_extension_at_specialFiber_generic
    [TauCeti.IsStrictlyHenselianLocalRing R]
    (S : StrictLawModelData R K A)
    {G : Over (Spec (.of R))} [GrpObj G] [Smooth G.hom] [IsSeparated G.hom] [QuasiCompact G.hom]
    {eK : (Over.pullback (Spec.algebraMap R K)).obj G ≅ A.toOver} [IsMonHom eK.hom]
    [Finite (ComponentQuotient G eK)]
    (chart0 : S.X ⟶ G)
    (hchart0 : (Over.pullback (Spec.algebraMap R K)).map chart0 ≫ eK.hom = S.mark)
    (GD : GluedNeronGroupData G eK)
    (Y : Over (Spec (.of R))) [Smooth Y.hom]
    (fK : (Over.pullback (Spec.algebraMap R K)).obj Y ⟶ A.toOver)
    {ηY : Y.left} (hη : IsGenericPointOfSpecialFiber Y.hom ηY) :
    ∃ (U_η : Y.left.Opens) (_ : ηY ∈ U_η) (h_η : Over.mk (U_η.ι ≫ Y.hom) ⟶ GD.N),
      (Over.pullback (Spec.algebraMap R K)).map h_η ≫ GD.eN.hom =
        (Over.pullback (Spec.algebraMap R K)).map (Over.homMk U_η.ι rfl :
          Over.mk (U_η.ι ≫ Y.hom) ⟶ Y) ≫ fK := by
  let : GrpObj GD.N := GD.grpObj
  let : IsMonHom GD.eN.hom := GD.isMonHom_eN
  let F := Over.pullback (Spec.algebraMap R K)
  obtain ⟨x₀, hx₀⟩ := S.surjective_X.1 (closedPoint R)
  obtain ⟨η₀, hη₀, -⟩ := exists_isGenericPointOfSpecialFiber_specializes S.X.hom hx₀
  obtain ⟨V_Y, hη_VY, ξ, hξ, hfst_ξ, hsnd_ξ, hspec_slice⟩ :=
    exists_specialFiber_product_genericPoint S hη hη₀
  let P := Y ⊗ S.X
  let mK : F.obj P ⟶ A.toOver := (F.map (fst Y S.X) ≫ fK) * (F.map (snd Y S.X) ≫ S.mark)
  obtain ⟨i₀, U_P, hξ_UP, F_hom, hF_hom, hF_compat⟩ :=
    exists_translate_extension_at_specialFiber_generic S.C P.hom mK hξ
  obtain ⟨y₀, hy₀_VY, hη₀_Us_mem⟩ :=
    exists_swap_slice_mem_open hη hη₀ hfst_ξ hsnd_ξ hξ_UP hη_VY
  let σ_s_left : S.M.W ⟶ P.left :=
    pullback.lift (S.X.hom ≫ y₀.left) (𝟙 S.M.W) (by
      rw [Category.assoc, show y₀.left ≫ Y.hom = 𝟙 (Spec (.of R)) from Over.w y₀,
        Category.comp_id, Category.id_comp])
  have hσ_s_over : σ_s_left ≫ P.hom = S.X.hom := by
    change σ_s_left ≫ pullback.fst Y.hom S.X.hom ≫ Y.hom = _
    rw [← Category.assoc, pullback.lift_fst, Category.assoc,
      show y₀.left ≫ Y.hom = 𝟙 (Spec (.of R)) from Over.w y₀, Category.comp_id]
  let σ_s : S.X ⟶ P := Over.homMk σ_s_left hσ_s_over
  have hσ_s_ξ : ξ ⤳ σ_s_left η₀ := hspec_slice y₀ hy₀_VY
  let U_s : S.M.W.Opens := σ_s_left ⁻¹ᵁ U_P
  have hη₀_Us : η₀ ∈ U_s := hη₀_Us_mem _
  let F_s : U_s.toScheme ⟶ S.C.M.W := (σ_s_left ∣_ U_P) ≫ F_hom
  have hF_s : F_s ≫ (S.C.M.W ↘ Spec (.of R)) = U_s.ι ≫ S.X.hom := by
    dsimp only [F_s]
    rw [Category.assoc, hF_hom, ← Category.assoc, morphismRestrict_ι, Category.assoc, hσ_s_over]
  let M_Us := restrictOpenAny S.M U_s ⟨η₀, hη₀_Us⟩
  let η_Us : M_Us.W := ⟨η₀, hη₀_Us⟩
  have hη_Us : IsGenericPointOfSpecialFiber (M_Us.W ↘ Spec (.of R)) η_Us :=
    ⟨hη₀.1, fun z hz hfz ↦ U_s.ι.isOpenEmbedding.injective (hη₀.2 _ (hz.map U_s.ι.continuous) hfz)⟩
  let fKs : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver := Functor.LaxMonoidal.ε F ≫ F.map y₀ ≫ fK
  have hσs_fst : σ_s ≫ fst Y S.X = toUnit S.X ≫ y₀ :=
    Over.OverMorphism.ext (by
      change σ_s_left ≫ pullback.fst Y.hom S.X.hom = (toUnit S.X).left ≫ y₀.left
      exact pullback.lift_fst _ _ _)
  have hσs_snd : σ_s ≫ snd Y S.X = 𝟙 S.X :=
    Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  have hFs_gen :
      ((F.map (Over.homMk F_s hF_s :
          Over.mk (M_Us.W ↘ Spec (.of R)) ⟶ Over.mk (S.C.M.W ↘ Spec (.of R)))).left ≫
        S.C.M.genericIso.hom.left ≫ S.C.M.U.ι) =
      M_Us.genericIso.hom.left ≫ M_Us.U.ι ≫
        (TauCeti.leftTranslation ((S.C.D.a i₀)⁻¹ * fKs)).hom.left := by
    let Zs : Over (Spec (.of R)) := Over.mk (U_s.ι ≫ S.X.hom)
    let σ_res : Zs ⟶ Over.mk (U_P.ι ≫ P.hom) := Over.homMk (σ_s_left ∣_ U_P) (by
      change (σ_s_left ∣_ U_P) ≫ U_P.ι ≫ P.hom = _
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hσ_s_over]; rfl)
    have hσ_res_fac : σ_res ≫ Over.homMk U_P.ι rfl = (Over.homMk U_s.ι rfl : Zs ⟶ S.X) ≫ σ_s :=
      Over.OverMorphism.ext (morphismRestrict_ι _ _)
    have hF_s_eq : (Over.homMk F_s hF_s : Zs ⟶ Over.mk (S.C.M.W ↘ Spec (.of R))) =
        σ_res ≫ (Over.homMk F_hom hF_hom :
          Over.mk (U_P.ι ≫ P.hom) ⟶ Over.mk (S.C.M.W ↘ Spec (.of R))) :=
      Over.OverMorphism.ext rfl
    have hcompat_s : F.map σ_s ≫ mK = S.mark ≫ (TauCeti.leftTranslation fKs).hom := by
      have hL : F.map σ_s ≫ F.map (fst Y S.X) ≫ fK = toUnit (F.obj S.X) ≫ fKs := by
        rw [← Category.assoc, ← Functor.map_comp, hσs_fst, Functor.map_comp, map_toUnit_eq,
          Category.assoc, Category.assoc]
      have hR : F.map σ_s ≫ F.map (snd Y S.X) ≫ S.mark = S.mark := by
        rw [← Category.assoc, ← Functor.map_comp, hσs_snd, CategoryTheory.Functor.map_id,
          Category.id_comp]
      dsimp only [mK]
      rw [MonObj.comp_mul, hL, hR, TauCeti.leftTranslation_hom, MonObj.comp_mul,
        Category.comp_id]
      congr 1
      rw [← Category.assoc S.mark, toUnit_unique (S.mark ≫ toUnit A.toOver) (toUnit (F.obj S.X))]
    have h1 :
        (F.map (Over.homMk F_s hF_s : Zs ⟶ Over.mk (S.C.M.W ↘ Spec (.of R)))).left ≫
          S.C.M.genericIso.hom.left ≫ S.C.M.U.ι =
        (gFMap (K := K) (fX := U_s.ι ≫ (S.M.W ↘ Spec (.of R))) U_s.ι rfl ≫
          S.M.genericIso.hom.left ≫ S.M.U.ι) ≫
          (TauCeti.leftTranslation ((S.C.D.a i₀)⁻¹ * fKs)).hom.left := by
      have h1' :
          (F.map (Over.homMk F_s hF_s : Zs ⟶ Over.mk (S.C.M.W ↘ Spec (.of R)))).left ≫
            S.C.M.genericIso.hom.left ≫ S.C.M.U.ι =
          (F.map (Over.homMk U_s.ι rfl : Zs ⟶ S.X)).left ≫ S.mark.left ≫
            (TauCeti.leftTranslation ((S.C.D.a i₀)⁻¹ * fKs)).hom.left := by
        rw [hF_s_eq, Functor.map_comp, Over.comp_left, Category.assoc, hF_compat,
          ← Category.assoc (F.map σ_res).left, ← Over.comp_left, ← Functor.map_comp,
          hσ_res_fac, Functor.map_comp, Over.comp_left, Category.assoc,
          ← Category.assoc (F.map σ_s).left, ← Over.comp_left, hcompat_s,
          Over.comp_left, Category.assoc, ← Over.comp_left, leftTranslation_comp_inv']
      rw [← Category.assoc _ S.mark.left] at h1'
      change _ = _ at h1'
      exact h1'
    rw [← restrictOpenAny_mark S.M U_s ⟨η₀, hη₀_Us⟩] at h1
    exact h1.trans (Category.assoc _ _ _)
  have hord : diffFormOrder M_Us S.ω η_Us hη_Us ≤ S.n₀ :=
    ((diffFormOrder_restrictOpenAny S.M S.ω U_s ⟨η₀, hη₀_Us⟩ hη_Us hη₀).trans
      (S.diffFormOrder_M_eq η₀ hη₀)).le
  obtain ⟨_, W₁, V₁, hη₀_W₁, hFs_V₁, e_s, he_s⟩ :=
    exists_openIso_at_genericPoint_of_diffFormOrder_le M_Us S.C.M S.ω F_s (hf_over := ⟨hF_s⟩)
      ((S.C.D.a i₀)⁻¹ * fKs) hFs_gen hη_Us S.n₀ S.diffFormOrder_C_ge hord
  let W_P : P.left.Opens := U_P.ι ''ᵁ (F_hom ⁻¹ᵁ V₁)
  have hξ_WP : ξ ∈ W_P := by
    have hsp_U : (⟨ξ, hξ_UP⟩ : U_P.toScheme) ⤳ ⟨σ_s_left η₀, hη₀_Us⟩ :=
      U_P.ι.isOpenEmbedding.isInducing.specializes_iff.mp hσ_s_ξ
    have hFs_pt : (F_s : U_s.toScheme ⟶ S.C.M.W) ⟨η₀, hη₀_Us⟩ = F_hom ⟨σ_s_left η₀, hη₀_Us⟩ := by
      change F_hom ((σ_s_left ∣_ U_P) ⟨η₀, hη₀_Us⟩) = _
      congr 1; apply Subtype.ext
      change ((σ_s_left ∣_ U_P) ≫ U_P.ι) ⟨η₀, hη₀_Us⟩ = _; rw [morphismRestrict_ι]; rfl
    have hmem_V₁ : F_hom ⟨ξ, hξ_UP⟩ ∈ V₁ :=
      (hsp_U.map F_hom.continuous).mem_open V₁.isOpen
        (hFs_pt ▸ (show (F_s : U_s.toScheme ⟶ S.C.M.W) ⟨η₀, hη₀_Us⟩ ∈ V₁ from hFs_V₁))
    exact ⟨⟨ξ, hξ_UP⟩, hmem_V₁, rfl⟩
  let m_P : W_P.toScheme ⟶ U_P.toScheme := (U_P.ι.isoImage (F_hom ⁻¹ᵁ V₁)).inv ≫ (F_hom ⁻¹ᵁ V₁).ι
  have hm_P_ι : m_P ≫ U_P.ι = W_P.ι := by
    dsimp only [m_P]; rw [Category.assoc, Scheme.Hom.isoImage_inv_ι]
  let H₀ : W_P.toScheme ⟶ W₁.toScheme :=
    (U_P.ι.isoImage (F_hom ⁻¹ᵁ V₁)).inv ≫ (F_hom ∣_ V₁) ≫ e_s.inv
  have hH₀_Fs : H₀ ≫ W₁.ι ≫ F_s = m_P ≫ F_hom := by
    dsimp only [H₀, m_P]
    rw [Category.assoc, Category.assoc, ← he_s, Iso.inv_hom_id_assoc,
      morphismRestrict_ι, ← Category.assoc]
  let U_s_ι : M_Us.W ⟶ S.M.W := U_s.ι
  let F_s_M : M_Us.W ⟶ S.C.M.W := F_s
  have hF_s_M : F_s_M ≫ (S.C.M.W ↘ Spec (.of R)) = U_s_ι ≫ S.X.hom := hF_s
  have hH₀_Fs_M : H₀ ≫ W₁.ι ≫ F_s_M = m_P ≫ F_hom := hH₀_Fs
  let H : W_P.toScheme ⟶ S.M.W := H₀ ≫ W₁.ι ≫ U_s_ι
  have hH_over : H ≫ S.X.hom = W_P.ι ≫ P.hom := by
    change H₀ ≫ (W₁.ι ≫ U_s_ι) ≫ S.X.hom = W_P.ι ≫ P.hom
    rw [Category.assoc W₁.ι U_s_ι S.X.hom, ← hF_s_M, ← Category.assoc W₁.ι F_s_M,
      ← Category.assoc H₀ (W₁.ι ≫ F_s_M), hH₀_Fs_M, Category.assoc m_P, hF_hom,
      ← Category.assoc m_P, hm_P_ι]
  let W_P_over : Over (Spec (.of R)) := Over.mk (W_P.ι ≫ P.hom)
  let H_over : W_P_over ⟶ S.X := Over.homMk H hH_over
  have hH_mark :
      F.map H_over ≫ S.mark =
        (F.map (Over.homMk W_P.ι rfl : W_P_over ⟶ P) ≫ mK) ≫
          (TauCeti.leftTranslation fKs).inv := by
    let Zs : Over (Spec (.of R)) := Over.mk (M_Us.W ↘ Spec (.of R))
    let H₁ : W_P_over ⟶ Zs := Over.homMk (H₀ ≫ W₁.ι) (by
      change (H₀ ≫ W₁.ι) ≫ U_s_ι ≫ S.X.hom = W_P.ι ≫ P.hom
      rw [Category.assoc]; exact hH_over)
    have hH_fac : H_over = H₁ ≫ (Over.homMk U_s_ι rfl : Zs ⟶ S.X) := Over.OverMorphism.ext rfl
    have hFs_left :
        (F.map H₁ ≫ F.map (Over.homMk F_s_M hF_s_M : Zs ⟶ Over.mk (S.C.M.W ↘ Spec (.of R)))).left ≫
          S.C.M.genericIso.hom.left ≫ S.C.M.U.ι =
        (F.map H_over ≫ S.mark ≫
          (TauCeti.leftTranslation ((S.C.D.a i₀)⁻¹ * fKs)).hom).left := by
      have h_mrk : M_Us.genericIso.hom.left ≫ M_Us.U.ι =
          (F.map (Over.homMk U_s_ι rfl : Zs ⟶ S.X)).left ≫ S.mark.left := by
        refine (restrictOpenAny_mark S.M U_s (by exact ⟨η₀, hη₀_Us⟩)).trans ?_
        dsimp only [gFMap, U_s_ι, Zs]; rfl
      rw [Over.comp_left, Category.assoc, hFs_gen, ← Category.assoc M_Us.genericIso.hom.left,
        h_mrk, hH_fac, Functor.map_comp]
      simp only [Over.comp_left, Category.assoc]
    have hFs_right :
        (F.map H₁ ≫ F.map (Over.homMk F_s_M hF_s_M : Zs ⟶ Over.mk (S.C.M.W ↘ Spec (.of R)))).left ≫
          S.C.M.genericIso.hom.left ≫ S.C.M.U.ι =
        (F.map (Over.homMk W_P.ι rfl : W_P_over ⟶ P) ≫ mK ≫
          (TauCeti.leftTranslation (S.C.D.a i₀)).inv).left := by
      let m_P_over : W_P_over ⟶ Over.mk (U_P.ι ≫ P.hom) := Over.homMk m_P (by
        change m_P ≫ U_P.ι ≫ P.hom = _; rw [← Category.assoc, hm_P_ι]; rfl)
      have h1 : H₁ ≫ (Over.homMk F_s_M hF_s_M : Zs ⟶ Over.mk (S.C.M.W ↘ Spec (.of R))) =
          m_P_over ≫ (Over.homMk F_hom hF_hom :
            Over.mk (U_P.ι ≫ P.hom) ⟶ Over.mk (S.C.M.W ↘ Spec (.of R))) :=
        Over.OverMorphism.ext (by
          change (H₀ ≫ W₁.ι) ≫ F_s_M = m_P ≫ F_hom; rw [Category.assoc]; exact hH₀_Fs_M)
      have h2 : m_P_over ≫ Over.homMk U_P.ι rfl = (Over.homMk W_P.ι rfl : W_P_over ⟶ P) :=
        Over.OverMorphism.ext hm_P_ι
      rw [← Functor.map_comp, h1, Functor.map_comp, Over.comp_left, Category.assoc, hF_compat,
        ← Category.assoc (F.map m_P_over).left, ← Over.comp_left, ← Functor.map_comp, h2]
      simp only [Over.comp_left]
    have hcomb := hFs_left.symm.trans hFs_right
    have htr :
        F.map H_over ≫ S.mark ≫ (TauCeti.leftTranslation fKs).hom ≫
          (TauCeti.leftTranslation (S.C.D.a i₀)).inv =
        F.map (Over.homMk W_P.ι rfl : W_P_over ⟶ P) ≫ mK ≫
          (TauCeti.leftTranslation (S.C.D.a i₀)).inv := by
      rw [leftTranslation_comp_inv']
      exact Over.OverMorphism.ext hcomb
    have htr2 : F.map H_over ≫ S.mark ≫ (TauCeti.leftTranslation fKs).hom =
        F.map (Over.homMk W_P.ι rfl : W_P_over ⟶ P) ≫ mK :=
      (cancel_mono (TauCeti.leftTranslation (S.C.D.a i₀)).inv).mp (by
        simpa only [Category.assoc] using htr)
    exact ((Iso.eq_comp_inv (TauCeti.leftTranslation fKs)).mpr
      (by simpa only [Category.assoc] using htr2)).trans (Category.assoc _ _ _)
  obtain ⟨g₁, hg₁_WP⟩ := exists_section_slice_mem_open hη hη₀ hfst_ξ hsnd_ξ hξ_WP
  let σ_g₁_left : Y.left ⟶ P.left :=
    pullback.lift (𝟙 Y.left) (Y.hom ≫ g₁.left) (by
      rw [Category.id_comp, Category.assoc,
        show g₁.left ≫ S.X.hom = 𝟙 (Spec (.of R)) from by simpa using Over.w g₁,
        Category.comp_id])
  have hσ_g₁_over : σ_g₁_left ≫ P.hom = Y.hom := by
    change σ_g₁_left ≫ pullback.fst Y.hom S.X.hom ≫ Y.hom = Y.hom
    rw [← Category.assoc, pullback.lift_fst, Category.id_comp]
  let σ_g₁ : Y ⟶ P := Over.homMk σ_g₁_left hσ_g₁_over
  let U_η : Y.left.Opens := σ_g₁_left ⁻¹ᵁ W_P
  have hη_Uη : ηY ∈ U_η := hg₁_WP
  let Y_U : Over (Spec (.of R)) := Over.mk (U_η.ι ≫ Y.hom)
  let σ_g₁_U : Y_U ⟶ W_P_over := Over.homMk (σ_g₁_left ∣_ W_P) (by
    change (σ_g₁_left ∣_ W_P) ≫ W_P.ι ≫ P.hom = U_η.ι ≫ Y.hom
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hσ_g₁_over])
  have hσ_g₁_fac : σ_g₁_U ≫ Over.homMk W_P.ι rfl =
      (Over.homMk U_η.ι rfl : Y_U ⟶ Y) ≫ σ_g₁ :=
    Over.OverMorphism.ext (morphismRestrict_ι _ _)
  let h_S : Y_U ⟶ S.X := σ_g₁_U ≫ H_over
  let h_G0 : Y_U ⟶ G := h_S ≫ chart0
  let g₁K : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver := Functor.LaxMonoidal.ε F ≫ F.map g₁ ≫ S.mark
  have hσg₁_fst : σ_g₁ ≫ fst Y S.X = 𝟙 Y := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hσg₁_snd : σ_g₁ ≫ snd Y S.X = toUnit Y ≫ g₁ := Over.OverMorphism.ext (by
    change σ_g₁_left ≫ pullback.snd Y.hom S.X.hom = (toUnit Y).left ≫ g₁.left
    exact pullback.lift_snd _ _ _)
  have hh_G0_gen :
      F.map h_G0 ≫ eK.hom =
        (toUnit (F.obj Y_U) ≫ (g₁K * fKs⁻¹)) * (F.map (Over.homMk U_η.ι rfl : Y_U ⟶ Y) ≫ fK) := by
    calc F.map h_G0 ≫ eK.hom
      _ = F.map h_S ≫ F.map chart0 ≫ eK.hom := by
        dsimp only [h_G0]; rw [Functor.map_comp, Category.assoc]
      _ = F.map σ_g₁_U ≫ F.map H_over ≫ S.mark := by
        dsimp only [h_S]; rw [hchart0, Functor.map_comp, Category.assoc]
      _ = (F.map (Over.homMk U_η.ι rfl : Y_U ⟶ Y) ≫ F.map σ_g₁ ≫ mK) ≫
            (TauCeti.leftTranslation fKs).inv := by
        rw [hH_mark, ← Category.assoc (F.map σ_g₁_U), ← Category.assoc (F.map σ_g₁_U),
          ← Functor.map_comp, hσ_g₁_fac, Functor.map_comp]
        simp only [Category.assoc]
      _ = ((F.map (Over.homMk U_η.ι rfl : Y_U ⟶ Y) ≫ fK) * (toUnit (F.obj Y_U) ≫ g₁K)) ≫
            (TauCeti.leftTranslation fKs).inv := by
        have hL' : F.map (Over.homMk U_η.ι rfl : Y_U ⟶ Y) ≫ F.map σ_g₁ ≫ F.map (fst Y S.X) ≫ fK =
            F.map (Over.homMk U_η.ι rfl : Y_U ⟶ Y) ≫ fK := by
          rw [← Category.assoc (F.map σ_g₁), ← Functor.map_comp, hσg₁_fst,
            CategoryTheory.Functor.map_id, Category.id_comp]
        have hR' : F.map (Over.homMk U_η.ι rfl : Y_U ⟶ Y) ≫ F.map σ_g₁ ≫ F.map (snd Y S.X) ≫ S.mark =
            toUnit (F.obj Y_U) ≫ g₁K := by
          rw [← Category.assoc (F.map σ_g₁), ← Functor.map_comp, hσg₁_snd, Functor.map_comp,
            Category.assoc (F.map (toUnit Y)),
            ← Category.assoc (F.map (Over.homMk U_η.ι rfl : Y_U ⟶ Y)), ← Functor.map_comp,
            toUnit_unique ((Over.homMk U_η.ι rfl : Y_U ⟶ Y) ≫ toUnit Y) (toUnit Y_U), map_toUnit_eq,
            Category.assoc]
        congr 1; dsimp only [mK]
        rw [MonObj.comp_mul, MonObj.comp_mul, hL', hR']
      _ = (toUnit (F.obj Y_U) ≫ (g₁K * fKs⁻¹)) *
            (F.map (Over.homMk U_η.ι rfl : Y_U ⟶ Y) ≫ fK) := by
        rw [TauCeti.leftTranslation_inv, TauCeti.leftTranslation_hom, MonObj.comp_mul,
          Category.comp_id, ← Category.assoc,
          toUnit_unique ((_ * _) ≫ toUnit A.toOver) (toUnit (F.obj Y_U)),
          _root_.mul_comm ((F.map (Over.homMk U_η.ι rfl : Y_U ⟶ Y) ≫ fK)) (toUnit (F.obj Y_U) ≫ g₁K),
          ← _root_.mul_assoc, ← MonObj.comp_mul, _root_.mul_comm fKs⁻¹ g₁K]
  let a₀ : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver := g₁K⁻¹ * fKs
  let c : ComponentQuotient G eK := QuotientGroup.mk a₀
  have hz_mem : (cosetRep G eK c)⁻¹ * a₀ ∈ sectionSubgroup G eK := by
    rw [← QuotientGroup.eq, mk_cosetRep]
  let s_c := sectionOf G eK hz_mem
  let h_η : Y_U ⟶ GD.N := ((toUnit Y_U ≫ s_c) * h_G0) ≫ GD.cosetChart c
  refine ⟨U_η, hη_Uη, h_η, ?_⟩
  dsimp only [h_η]
  have hs_c : F.map (toUnit Y_U ≫ s_c) ≫ eK.hom =
      toUnit (F.obj Y_U) ≫ ((cosetRep G eK c)⁻¹ * a₀) := by
    rw [Functor.map_comp, Category.assoc, sectionOf_spec G eK hz_mem,
      ← Category.assoc (F.map (toUnit Y_U)),
      toUnit_unique (F.map (toUnit Y_U) ≫ Functor.OplaxMonoidal.η F) (toUnit (F.obj Y_U))]
  rw [Functor.map_comp, Category.assoc, GD.map_cosetChart_eN c, ← Category.assoc,
    Functor.map_mul, MonObj.mul_comp, hs_c, hh_G0_gen, mul_leftTranslation_hom]
  have hrep : (toUnit (F.obj Y_U) ≫ cosetRep G eK c) *
      (toUnit (F.obj Y_U) ≫ ((cosetRep G eK c)⁻¹ * a₀)) *
      (toUnit (F.obj Y_U) ≫ (g₁K * fKs⁻¹)) = 1 := by
    simp only [← MonObj.comp_mul, a₀, _root_.mul_assoc, mul_inv_cancel_left]
    rw [_root_.mul_left_comm fKs g₁K fKs⁻¹, mul_inv_cancel, _root_.mul_one, inv_mul_cancel,
      MonObj.comp_one]
  rw [← _root_.mul_assoc, ← _root_.mul_assoc, hrep, _root_.one_mul]

end DVRSection
end LocalMapping

end Lib.AlgebraicGeometry.Neron.Existence
