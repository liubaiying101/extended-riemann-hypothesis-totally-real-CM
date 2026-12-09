module

public import Lib.AlgebraicGeometry.Neron.Existence.NeronShIdentityGenericHom
import Lib.AlgebraicGeometry.Neron.Existence.DenseRatPoints
import Lib.AlgebraicGeometry.Neron.Existence.FiberwiseSections
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.CategoryTheory.Comma.Over

/-! # Generic-Fibre Isomorphism `G_K ≅ A` of the Glued Group (BLR §5.1–§5.3)

Over a strictly henselian DVR `R`, `A(K)` is Zariski-dense in `A`, so finitely many translates
of `S.U` cover `A` (`exists_finite_translate_cover`), and `S.U(K) * S.U(K) = A(K)` gives lifts of
all `K`-points to `G_K`. Gluing the local inverses `y ↦ g_i * ψ₀(a_i⁻¹ * y)` yields the inverse to
`S.genericHom T : G_K ⟶ A` and hence a group isomorphism `S.genericIsoK T : G_K ≅ A`. -/

@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry IsLocalRing
  TopologicalSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u
namespace Lib.AlgebraicGeometry.Neron.Existence
open BiratAux StrictBirationalGroupLaw StrictBirationalGroupLaw.TransGlueSystem

namespace StrictLawModelData

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TauCeti.IsStrictlyHenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  {A : TauCeti.AlgebraicGeometry.AbelianVariety K} (S : StrictLawModelData R K A)
  (T : S.L.TransGlueSystem)

/-! ### 1. Lifting `K`-points via `U(K) * U(K) = A(K)` -/

/-- Lift of the base open chart `S.U ⊆ A` to the generic fibre of `T.gluedOver`. -/
def baseLift :
    Over.mk (S.U.ι ≫ A.toOver.hom) ⟶ (Over.pullback (Spec.algebraMap R K)).obj T.gluedOver :=
  S.genericIso.inv ≫ (Over.pullback (Spec.algebraMap R K)).map (T.chartι none)

omit [TauCeti.IsStrictlyHenselianLocalRing R] in
lemma baseLift_comp_genericHom :
    S.baseLift T ≫ S.genericHom T = Over.homMk S.U.ι rfl := by
  dsimp only [baseLift]
  rw [Category.assoc, S.map_chartι_none_genericHom T, StrictLawModelData.mark, ← Category.assoc,
    S.genericIso.inv_hom_id, Category.id_comp]

omit [TauCeti.IsStrictlyHenselianLocalRing R] in
private lemma lift_pointK_of_mem_U (x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver)
    (hx : x.left (closedPoint K) ∈ S.U) :
    ∃ u : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (S.U.ι ≫ A.toOver.hom),
      u ≫ Over.homMk S.U.ι rfl = x := by
  have hsub : Set.range x.left ⊆ Set.range S.U.ι := by
    rintro _ ⟨p, rfl⟩
    change Spec (.of K) at p
    rw [Scheme.Opens.range_ι, Subsingleton.elim p (closedPoint K)]
    exact hx
  let uL := IsOpenImmersion.lift S.U.ι x.left hsub
  have huL : uL ≫ S.U.ι = x.left := IsOpenImmersion.lift_fac ..
  exact ⟨Over.homMk uL (by change uL ≫ S.U.ι ≫ A.toOver.hom = _; rw [← Category.assoc, huL, Over.w x]),
    Over.OverMorphism.ext huL⟩

/-- Every `K`-rational point of `A` lifts along `S.genericHom T : G_K ⟶ A`. -/
theorem exists_lift_pointK (a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
    ∃ g : 𝟙_ (Over (Spec (.of K))) ⟶ (Over.pullback (Spec.algebraMap R K)).obj T.gluedOver,
      g ≫ S.genericHom T = a := by
  let : GrpObj T.gluedOver := T.grpObj S.hDense
  let : IsMonHom (S.genericHom T) := S.isMonHom_genericHom T
  let r : A.toOver ⟶ A.toOver := ι[A.toOver] ≫ (TauCeti.leftTranslation a).hom
  have : IsIso r := inferInstance
  let O : A.toScheme.Opens := S.U ⊓ (r.left ⁻¹ᵁ S.U)
  obtain ⟨u₀, hu₀⟩ := S.M.nonempty_U
  have hO_ne : (O : Set A.toScheme).Nonempty :=
    nonempty_preirreducible_inter S.U.isOpen (r.left ⁻¹ᵁ S.U).isOpen ⟨u₀, hu₀⟩
      ⟨(inv r).left u₀, by
        change r.left ((inv r).left u₀) ∈ S.U
        rw [← Scheme.Hom.comp_apply, ← Over.comp_left, IsIso.inv_hom_id, Over.id_left]; exact hu₀⟩
  obtain ⟨_, hpO, p, rfl⟩ :=
    (denseRange_ratPoints_abelianVariety R A).inter_open_nonempty O O.isOpen hO_ne
  let u₂ : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver :=
    Over.homMk p.val (by simpa [Over.tensorUnit_hom] using p.property)
  let u₁ : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver := u₂ ≫ r
  have hu_mul : u₁ * u₂ = a := by
    have hu₁_eq : u₁ = a * u₂⁻¹ := by
      change (u₂ ≫ ι[A.toOver]) ≫ (TauCeti.leftTranslation a).hom = _
      rw [show u₂ ≫ ι[A.toOver] = u₂⁻¹ from rfl, TauCeti.comp_leftTranslation_hom]
      rw [toUnit_unique (toUnit (𝟙_ (Over (Spec (.of K))))) (𝟙 _), Category.id_comp]
    rw [hu₁_eq, mul_assoc, inv_mul_cancel, mul_one]
  obtain ⟨u₁', hu₁'⟩ := S.lift_pointK_of_mem_U u₁ hpO.2
  obtain ⟨u₂', hu₂'⟩ := S.lift_pointK_of_mem_U u₂ hpO.1
  refine ⟨(u₁' ≫ S.baseLift T) * (u₂' ≫ S.baseLift T), ?_⟩
  rw [MonObj.mul_comp, Category.assoc, Category.assoc, S.baseLift_comp_genericHom T,
    hu₁', hu₂', hu_mul]

/-! ### 2. Uniqueness of open-immersion sections over `S.genericHom T` -/

omit [TauCeti.IsStrictlyHenselianLocalRing R] in
lemma eq_of_comp_genericHom {Z : Over (Spec (.of K))}
    [PreirreducibleSpace Z.left] [IsReduced Z.left]
    (f₁ f₂ : Z ⟶ (Over.pullback (Spec.algebraMap R K)).obj T.gluedOver)
    [IsOpenImmersion f₁.left] [IsOpenImmersion f₂.left]
    (h : f₁ ≫ S.genericHom T = f₂ ≫ S.genericHom T) : f₁ = f₂ := by
  let F := Over.pullback (Spec.algebraMap R K)
  let G := T.gluedOver
  let jK := F.map (T.chartι none)
  have hSep : IsSeparated (F.obj G).hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback G.hom (Spec.algebraMap R K)) inferInstance
  by_cases hne : Nonempty Z.left
  · have : IsOpenImmersion jK.left := isOpenImmersion_gFMap (T.chartι none).left (Over.w _)
    have hdom_jK : IsDominant jK.left :=
      isDominant_gFMap_of_isSDense (K := K) (T.chartι none) (T.isSDense_chartι_opensRange S.hDense none)
    let U := jK.left.opensRange
    let W₁ := f₁.left ⁻¹ᵁ U; let W₂ := f₂.left ⁻¹ᵁ U; let W := W₁ ⊓ W₂
    have hne₁ : (W₁ : Set Z.left).Nonempty := by
      obtain ⟨_, ⟨z, rfl⟩, w, hw⟩ := hdom_jK.denseRange.inter_open_nonempty
        f₁.left.opensRange f₁.left.opensRange.isOpen ⟨f₁.left hne.some, hne.some, rfl⟩
      exact ⟨z, ⟨w, hw⟩⟩
    have hne₂ : (W₂ : Set Z.left).Nonempty := by
      obtain ⟨_, ⟨z, rfl⟩, w, hw⟩ := hdom_jK.denseRange.inter_open_nonempty
        f₂.left.opensRange f₂.left.opensRange.isOpen ⟨f₂.left hne.some, hne.some, rfl⟩
      exact ⟨z, ⟨w, hw⟩⟩
    have hW_ne : (W : Set Z.left).Nonempty :=
      nonempty_preirreducible_inter W₁.isOpen W₂.isOpen hne₁ hne₂
    have hW_dom : IsDominant W.ι := ⟨by
      rw [DenseRange, Scheme.Opens.range_ι, dense_iff_inter_open]
      intro V hV ⟨v, hv⟩
      exact nonempty_preirreducible_inter hV W.isOpen ⟨v, hv⟩ hW_ne⟩
    let g₁ := IsOpenImmersion.lift jK.left (W.ι ≫ f₁.left)
      (by rintro _ ⟨w, rfl⟩; exact w.2.1)
    let g₂ := IsOpenImmersion.lift jK.left (W.ι ≫ f₂.left)
      (by rintro _ ⟨w, rfl⟩; exact w.2.2)
    have hg₁ : g₁ ≫ jK.left = W.ι ≫ f₁.left := IsOpenImmersion.lift_fac ..
    have hg₂ : g₂ ≫ jK.left = W.ι ≫ f₂.left := IsOpenImmersion.lift_fac ..
    have : IsIso S.genericIso.hom.left := ((Over.forget _).mapIso S.genericIso).isIso_hom
    have : IsOpenImmersion S.mark.left := by
      change IsOpenImmersion (S.genericIso.hom.left ≫ S.U.ι); infer_instance
    have hg_eq : g₁ = g₂ := (cancel_mono S.mark.left).mp <| by
      rw [← S.map_chartι_none_genericHom T, Over.comp_left, ← Category.assoc, hg₁,
        ← Category.assoc, hg₂, Category.assoc, Category.assoc]
      exact congrArg (W.ι ≫ ·) (congrArg Over.Hom.left h)
    refine Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (F.obj G).hom
      ((Over.w f₁).trans (Over.w f₂).symm) W.ι ?_)
    rw [← hg₁, hg_eq, hg₂]
  · have : IsEmpty Z.left := not_nonempty_iff.mp hne
    let 𝒰 : Z.left.OpenCover :=
      { I₀ := PEmpty.{u + 1}, X := fun x ↦ x.elim, f := fun x ↦ x.elim
        mem₀ := by
          rw [Scheme.presieve₀_mem_precoverage_iff]
          exact ⟨fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩ }
    exact Over.OverMorphism.ext (𝒰.hom_ext _ _ fun x ↦ x.elim)

/-! ### 3. Glued inverse `G_K ≅ A` -/

lemma exists_genericIsoK_inv :
    ∃ ψK : A.toOver ⟶ (Over.pullback (Spec.algebraMap R K)).obj T.gluedOver,
      S.genericHom T ≫ ψK = 𝟙 _ ∧ ψK ≫ S.genericHom T = 𝟙 A.toOver := by
  let : GrpObj T.gluedOver := T.grpObj S.hDense
  let : IsMonHom (S.genericHom T) := S.isMonHom_genericHom T
  let F := Over.pullback (Spec.algebraMap R K)
  let G := T.gluedOver
  let φK := S.genericHom T
  let jK := F.map (T.chartι none)
  obtain ⟨r, a, hcov⟩ := exists_finite_translate_cover A (denseRange_ratPoints_abelianVariety R A) S.U
    ⟨S.M.nonempty_U.some.1, S.M.nonempty_U.some.2⟩
  let V : Fin r → A.toScheme.Opens := fun i ↦ (TauCeti.leftTranslation (a i)).inv.left ⁻¹ᵁ S.U
  let g : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ F.obj G) := fun i ↦ (S.exists_lift_pointK T (a i)).choose
  have hg : ∀ i, g i ≫ φK = a i := fun i ↦ (S.exists_lift_pointK T (a i)).choose_spec
  let V_over : Fin r → Over (Spec (.of K)) := fun i ↦ Over.mk ((V i).ι ≫ A.toOver.hom)
  let ιV : ∀ i, V_over i ⟶ A.toOver := fun i ↦ Over.homMk (V i).ι rfl
  let U₀ := Over.mk (S.U.ι ≫ A.toOver.hom)
  let tL : ∀ i, (V i).toScheme ⟶ S.U.toScheme := fun i ↦
    IsOpenImmersion.lift S.U.ι ((V i).ι ≫ (TauCeti.leftTranslation (a i)).inv.left)
      (fun _ ⟨v, hv⟩ ↦ hv ▸ ⟨⟨_, v.2⟩, rfl⟩)
  have htL : ∀ i, tL i ≫ S.U.ι = (V i).ι ≫ (TauCeti.leftTranslation (a i)).inv.left := fun i ↦
    IsOpenImmersion.lift_fac ..
  let t : ∀ i, V_over i ⟶ U₀ := fun i ↦
    Over.homMk (tL i) (by
      change tL i ≫ S.U.ι ≫ A.toOver.hom = (V i).ι ≫ A.toOver.hom
      rw [← Category.assoc, htL i, Category.assoc, Over.w])
  have ht_fac : ∀ i, t i ≫ Over.homMk S.U.ι rfl = ιV i ≫ (TauCeti.leftTranslation (a i)).inv := fun i ↦
    Over.OverMorphism.ext (htL i)
  let ψ : ∀ i, V_over i ⟶ F.obj G := fun i ↦ t i ≫ S.baseLift T ≫ (TauCeti.leftTranslation (g i)).hom
  have hψ_φ : ∀ i, ψ i ≫ φK = ιV i := fun i ↦ by
    dsimp only [ψ]
    rw [Category.assoc, Category.assoc, TauCeti.leftTranslation_hom_comp φK (g i), hg i,
      ← Category.assoc (S.baseLift T), S.baseLift_comp_genericHom T,
      ← Category.assoc (t i), ht_fac i, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have ht_open : ∀ i, IsOpenImmersion (t i).left := fun i ↦ by
    have hcomp : (t i).left ≫ S.U.ι = (V i).ι ≫ (TauCeti.leftTranslation (a i)).inv.left :=
      congrArg Over.Hom.left (ht_fac i)
    have : IsOpenImmersion ((t i).left ≫ S.U.ι) := by rw [hcomp]; infer_instance
    exact IsOpenImmersion.of_comp (t i).left S.U.ι
  have hψ_open : ∀ i, IsOpenImmersion (ψ i).left := fun i ↦ by
    have : IsOpenImmersion (t i).left := ht_open i
    have : IsIso S.genericIso.inv.left := ((Over.forget _).mapIso S.genericIso).isIso_inv
    have : IsOpenImmersion jK.left := isOpenImmersion_gFMap (T.chartι none).left (Over.w _)
    have : IsOpenImmersion (S.baseLift T).left := by
      change IsOpenImmersion (S.genericIso.inv.left ≫ jK.left); infer_instance
    change IsOpenImmersion ((t i).left ≫ (S.baseLift T).left ≫ (TauCeti.leftTranslation (g i)).hom.left)
    infer_instance
  let 𝒰 := openCoverOfISup V hcov
  have hglue : ∀ i k : Fin r, pullback.fst (V i).ι (V k).ι ≫ (ψ i).left =
      pullback.snd (V i).ι (V k).ι ≫ (ψ k).left := fun i k ↦ by
    have hpb := isPullback_opens_inf (V i) (V k)
    rw [← cancel_epi hpb.isoPullback.hom, hpb.isoPullback_hom_fst_assoc, hpb.isoPullback_hom_snd_assoc]
    let Z := Over.mk ((V i ⊓ V k).ι ≫ A.toOver.hom)
    let ι₁ : Z ⟶ V_over i := Over.homMk (A.toScheme.homOfLE inf_le_left)
      (by dsimp only [Z, V_over, Over.mk_hom]; rw [Scheme.homOfLE_ι_assoc])
    let ι₂ : Z ⟶ V_over k := Over.homMk (A.toScheme.homOfLE inf_le_right)
      (by dsimp only [Z, V_over, Over.mk_hom]; rw [Scheme.homOfLE_ι_assoc])
    have : IsReduced Z.left := isReduced_of_isOpenImmersion (V i ⊓ V k).ι
    have : PreirreducibleSpace Z.left :=
      ⟨(PreirreducibleSpace.isPreirreducible_univ (X := A.toScheme)).preimage
        (V i ⊓ V k).ι.isOpenEmbedding⟩
    have : IsOpenImmersion ι₁.left := by
      change IsOpenImmersion (A.toScheme.homOfLE inf_le_left); infer_instance
    have : IsOpenImmersion ι₂.left := by
      change IsOpenImmersion (A.toScheme.homOfLE inf_le_right); infer_instance
    have : IsOpenImmersion (ι₁ ≫ ψ i).left := by
      have := hψ_open i; rw [Over.comp_left]; infer_instance
    have : IsOpenImmersion (ι₂ ≫ ψ k).left := by
      have := hψ_open k; rw [Over.comp_left]; infer_instance
    have heq : ι₁ ≫ ψ i = ι₂ ≫ ψ k := S.eq_of_comp_genericHom T (ι₁ ≫ ψ i) (ι₂ ≫ ψ k) <| by
      rw [Category.assoc, hψ_φ i, Category.assoc, hψ_φ k]
      exact Over.OverMorphism.ext (by
        change A.toScheme.homOfLE inf_le_left ≫ (V i).ι = A.toScheme.homOfLE inf_le_right ≫ (V k).ι
        rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι])
    simpa [ι₁, ι₂] using congrArg Over.Hom.left heq
  let ψK_left : A.toScheme ⟶ (F.obj G).left := 𝒰.glueMorphisms (fun i ↦ (ψ i).left) hglue
  let ψK : A.toOver ⟶ F.obj G := Over.homMk ψK_left (𝒰.hom_ext _ _ fun i ↦ by
    dsimp only [ψK_left]; rw [𝒰.ι_glueMorphisms_assoc, Over.w (ψ i)]; rfl)
  have hV_ψK : ∀ i, ιV i ≫ ψK = ψ i := fun i ↦
    Over.OverMorphism.ext (𝒰.ι_glueMorphisms _ hglue i)
  have hψφ : ψK ≫ φK = 𝟙 A.toOver := Over.OverMorphism.ext <| 𝒰.hom_ext _ _ fun i ↦ by
    have h := congrArg Over.Hom.left (by rw [← Category.assoc, hV_ψK i, hψ_φ i] :
      ιV i ≫ ψK ≫ φK = ιV i)
    change (V i).ι ≫ (ψK ≫ φK).left = (V i).ι ≫ 𝟙 A.toScheme
    rw [Category.comp_id]
    simpa only [ιV, Over.comp_left, Over.homMk_left] using h
  have hjK_eq : jK ≫ φK ≫ ψK = jK := by
    rw [← Category.assoc, S.map_chartι_none_genericHom T]
    refine Over.OverMorphism.ext <|
      (openCoverOfISup (fun i ↦ S.mark.left ⁻¹ᵁ V i) (iSup_preimage_eq_top S.mark.left V hcov)).hom_ext
        _ _ fun i ↦ ?_
    let W := S.mark.left ⁻¹ᵁ V i
    let Z := Over.mk (W.ι ≫ (F.obj S.X).hom)
    let ιW : Z ⟶ F.obj S.X := Over.homMk W.ι rfl
    let mL := IsOpenImmersion.lift (V i).ι (W.ι ≫ S.mark.left)
      (fun _ ⟨w, hw⟩ ↦ hw ▸ ⟨⟨_, w.2⟩, rfl⟩)
    have hmL : mL ≫ (V i).ι = W.ι ≫ S.mark.left := IsOpenImmersion.lift_fac ..
    let m : Z ⟶ V_over i :=
      Over.homMk mL (by
        change mL ≫ (V i).ι ≫ A.toOver.hom = _
        rw [← Category.assoc, hmL, Category.assoc, Over.w S.mark]; rfl)
    have hm : m ≫ ιV i = ιW ≫ S.mark := Over.OverMorphism.ext hmL
    have : IsIso S.genericIso.hom.left := ((Over.forget _).mapIso S.genericIso).isIso_hom
    have : IsOpenImmersion S.mark.left := by
      change IsOpenImmersion (S.genericIso.hom.left ≫ S.U.ι); infer_instance
    have : IsOpenImmersion m.left := by
      have h1 : m.left ≫ (V i).ι = W.ι ≫ S.mark.left := IsOpenImmersion.lift_fac ..
      have : IsOpenImmersion (m.left ≫ (V i).ι) := by rw [h1]; infer_instance
      exact IsOpenImmersion.of_comp m.left (V i).ι
    have : IsOpenImmersion (m ≫ ψ i).left := by
      have := hψ_open i; rw [Over.comp_left]; infer_instance
    have : IsOpenImmersion jK.left := isOpenImmersion_gFMap (T.chartι none).left (Over.w _)
    have : IsOpenImmersion ιW.left := by
      change IsOpenImmersion W.ι; infer_instance
    have : IsOpenImmersion (ιW ≫ jK).left := by rw [Over.comp_left]; infer_instance
    have : IsReduced Z.left := isReduced_of_isOpenImmersion (W.ι ≫ S.mark.left)
    have : PreirreducibleSpace Z.left :=
      ⟨(PreirreducibleSpace.isPreirreducible_univ (X := A.toScheme)).preimage
        (W.ι ≫ S.mark.left).isOpenEmbedding⟩
    have heq : m ≫ ψ i = ιW ≫ jK := S.eq_of_comp_genericHom T (m ≫ ψ i) (ιW ≫ jK) <| by
      rw [Category.assoc, hψ_φ i, hm, Category.assoc, S.map_chartι_none_genericHom T]
    have h_step : ιW ≫ S.mark ≫ ψK = ιW ≫ jK := by
      rw [← Category.assoc, ← hm, Category.assoc m, hV_ψK i, heq]
    simpa only [ιW, Over.comp_left, Over.homMk_left] using congrArg Over.Hom.left h_step
  have hφψ : φK ≫ ψK = 𝟙 (F.obj G) := by
    have hdom_jK : IsDominant jK.left :=
      isDominant_gFMap_of_isSDense (K := K) (T.chartι none) (T.isSDense_chartι_opensRange S.hDense none)
    have hSep : IsSeparated (F.obj G).hom :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback G.hom (Spec.algebraMap R K)) inferInstance
    have hSm : Smooth (F.obj G).hom :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback G.hom (Spec.algebraMap R K)) inferInstance
    have hRed : IsReduced (F.obj G).left := (F.obj G).hom.isReduced_of_smooth
    refine Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (F.obj G).hom
      ((Over.w _).trans (Over.w _).symm) jK.left ?_)
    have h1 := congrArg Over.Hom.left hjK_eq
    simpa only [Over.comp_left, Over.id_left] using h1.trans (Category.comp_id jK.left).symm
  exact ⟨ψK, hφψ, hψφ⟩

/-- The glued generic-fibre isomorphism `(Over.pullback (Spec.algebraMap R K)).obj T.gluedOver ≅ A.toOver`. -/
def genericIsoK :
    (Over.pullback (Spec.algebraMap R K)).obj T.gluedOver ≅ A.toOver where
  hom := S.genericHom T
  inv := (S.exists_genericIsoK_inv T).choose
  hom_inv_id := (S.exists_genericIsoK_inv T).choose_spec.1
  inv_hom_id := (S.exists_genericIsoK_inv T).choose_spec.2

lemma genericIsoK_hom : (S.genericIsoK T).hom = S.genericHom T := rfl

/-- `(S.genericIsoK T).hom` is a morphism of group schemes over `Spec K`. -/
theorem isMonHom_genericIsoK_hom :
    let : GrpObj T.gluedOver := T.grpObj S.hDense
    IsMonHom (S.genericIsoK T).hom :=
  S.isMonHom_genericHom T

theorem map_chartι_none_genericIsoK_hom :
    (Over.pullback (Spec.algebraMap R K)).map (T.chartι none) ≫ (S.genericIsoK T).hom = S.mark :=
  S.map_chartι_none_genericHom T

end StrictLawModelData
end Lib.AlgebraicGeometry.Neron.Existence
