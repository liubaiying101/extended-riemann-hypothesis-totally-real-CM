module

public import Lib.AlgebraicGeometry.Neron.Existence.NeronShGlueScheme
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Separatedness of the Glued Néron Model (BLR §7.1)

Proves `IsSeparated (gluedN G eK).hom` via `IsSeparated.of_openCover`. For distinct cosets
`c ≠ c'`, the overlap graph `Γ : G_K ⟶ G ×_R G` (`x ↦ (x, transOver z x)` with
`z = (cosetRep c')⁻¹ * cosetRep c ∉ sectionSubgroup G eK`) is a closed immersion: any point of its
closure in the special fibre projects under `(x, y) ↦ y * x⁻¹` to a special-fibre specialization
of the `K`-point `z_G`, which by `exists_section_of_specializes` would extend to an `R`-section
of `G`, contradicting `z ∉ sectionSubgroup G eK`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  IsLocalRing
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

section Separated

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {A : TauCeti.AlgebraicGeometry.AbelianVariety K}
  (G : Over (Spec (.of R))) [GrpObj G] [IsSeparated G.hom]
  (eK : (Over.pullback (Spec.algebraMap R K)).obj G ≅ A.toOver)
  [IsMonHom eK.hom]

omit [GrpObj G] [IsSeparated G.hom] in
private lemma genericFiber_μ_fst :
    Functor.LaxMonoidal.μ (Over.pullback (Spec.algebraMap R K)) G G ≫
      (Over.pullback (Spec.algebraMap R K)).map (fst G G) =
      fst ((Over.pullback (Spec.algebraMap R K)).obj G) _ := by
  ext1
  have := TauCeti.isOpenImmersion_genericFiberι R K G.hom
  rw [← cancel_mono (TauCeti.genericFiberι R K G.hom), Over.comp_left, Category.assoc]
  simp only [Over.pullback_map_left, pullback.lift_fst]
  exact Over.μ_pullback_left_fst_fst G G

omit [GrpObj G] [IsSeparated G.hom] in
private lemma genericFiber_μ_snd :
    Functor.LaxMonoidal.μ (Over.pullback (Spec.algebraMap R K)) G G ≫
      (Over.pullback (Spec.algebraMap R K)).map (snd G G) =
      snd ((Over.pullback (Spec.algebraMap R K)).obj G) _ := by
  ext1
  have := TauCeti.isOpenImmersion_genericFiberι R K G.hom
  rw [← cancel_mono (TauCeti.genericFiberι R K G.hom), Over.comp_left, Category.assoc]
  simp only [Over.pullback_map_left, pullback.lift_fst]
  exact Over.μ_pullback_left_fst_snd G G

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [GrpObj G] [IsSeparated G.hom]
  [IsMonHom eK.hom] in
private lemma transOver_graph_toBase (z : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
    TauCeti.genericFiberι R K G.hom ≫ G.hom =
      ((transOver G eK z).left ≫ TauCeti.genericFiberι R K G.hom) ≫ G.hom := by
  have h1 : TauCeti.genericFiberι R K G.hom ≫ G.hom =
      ((Over.pullback (Spec.algebraMap R K)).obj G).hom ≫ Spec.algebraMap R K :=
    pullback.condition
  rw [Category.assoc, h1, ← Category.assoc (transOver G eK z).left, Over.w, ← h1]

private lemma isClosed_range_transOver_graph {z : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver}
    (hz : z ∉ sectionSubgroup G eK) :
    IsClosed (Set.range (pullback.lift (TauCeti.genericFiberι R K G.hom)
      ((transOver G eK z).left ≫ TauCeti.genericFiberι R K G.hom)
      (transOver_graph_toBase G eK z))) := by
  let F := Over.pullback (Spec.algebraMap R K)
  let G_K := F.obj G
  let Γ : G_K.left ⟶ pullback G.hom G.hom :=
    pullback.lift (TauCeti.genericFiberι R K G.hom)
      ((transOver G eK z).left ≫ TauCeti.genericFiberι R K G.hom)
      (transOver_graph_toBase G eK z)
  let γK : G_K ⟶ G_K ⊗ G_K := lift (𝟙 G_K) (transOver G eK z)
  let μK := Functor.LaxMonoidal.μ F G G
  have hΓ : (γK ≫ μK).left ≫ TauCeti.genericFiberι R K (G ⊗ G).hom = Γ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Over.comp_left, Category.assoc,
        show TauCeti.genericFiberι R K (G ⊗ G).hom ≫ pullback.fst G.hom G.hom =
          (F.map (fst G G)).left ≫ TauCeti.genericFiberι R K G.hom from
          (pullback.lift_fst _ _ _).symm,
        ← Category.assoc μK.left, ← Over.comp_left, genericFiber_μ_fst,
        ← Category.assoc γK.left, ← Over.comp_left, lift_fst, Over.id_left, Category.id_comp,
        pullback.lift_fst]
    · rw [Category.assoc, Over.comp_left, Category.assoc,
        show TauCeti.genericFiberι R K (G ⊗ G).hom ≫ pullback.snd G.hom G.hom =
          (F.map (snd G G)).left ≫ TauCeti.genericFiberι R K G.hom from
          (pullback.lift_fst _ _ _).symm,
        ← Category.assoc μK.left, ← Over.comp_left, genericFiber_μ_snd,
        ← Category.assoc γK.left, ← Over.comp_left, lift_snd, pullback.lift_snd]
  have hset : Set.range Γ = TauCeti.genericFiberι R K (G ⊗ G).hom '' Set.range (γK ≫ μK).left := by
    rw [← hΓ, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  refine closure_subset_iff_isClosed.mp fun p hp ↦ ?_
  have hp_gen : (G ⊗ G).hom p = genericPoint (Spec (.of R)) := by
    by_contra hp_ne
    have hp_cl : (G ⊗ G).hom p = closedPoint R := eq_closedPoint_of_ne_genericPoint _ hp_ne
    let diff : G ⊗ G ⟶ G := snd G G * (fst G G)⁻¹
    have hdiff : γK ≫ μK ≫ F.map diff = toUnit G_K ≫ z ≫ eK.inv := by
      dsimp only [diff]
      rw [Functor.map_mul, Functor.map_inv', MonObj.comp_mul, GrpObj.comp_inv,
        genericFiber_μ_snd, genericFiber_μ_fst, MonObj.comp_mul, GrpObj.comp_inv]
      dsimp only [γK, G_K]
      rw [lift_snd, lift_fst, transOver_eq, mul_assoc, mul_inv_cancel, mul_one]
    let zG : Spec (.of K) ⟶ G.left := (z ≫ eK.inv).left ≫ TauCeti.genericFiberι R K G.hom
    have hzG_over : zG ≫ G.hom = Spec.algebraMap R K := by
      dsimp only [zG]
      rw [Category.assoc, show TauCeti.genericFiberι R K G.hom ≫ G.hom =
          G_K.hom ≫ Spec.algebraMap R K from pullback.condition,
        ← Category.assoc, Over.w]
      exact Category.id_comp _
    have hΓ_diff : Γ ≫ diff.left = G_K.hom ≫ zG := by
      rw [← hΓ, Category.assoc,
        show TauCeti.genericFiberι R K (G ⊗ G).hom ≫ diff.left =
          (F.map diff).left ≫ TauCeti.genericFiberι R K G.hom from (pullback.lift_fst _ _ _).symm,
        ← Category.assoc (γK ≫ μK).left, ← Over.comp_left, Category.assoc, hdiff]
      simp [zG]
    have hspec : zG (closedPoint K) ⤳ diff.left p := by
      rw [specializes_iff_mem_closure]
      have himg : diff.left '' Set.range Γ ⊆ {zG (closedPoint K)} := by
        rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
        rw [← Scheme.Hom.comp_apply, hΓ_diff, Scheme.Hom.comp_apply,
          Subsingleton.elim (G_K.hom w) (closedPoint K)]
        rfl
      exact closure_mono himg (image_closure_subset_closure_image diff.left.continuous ⟨p, hp, rfl⟩)
    have hdp_cl : G.hom (diff.left p) = closedPoint R := by
      rw [← Scheme.Hom.comp_apply, Over.w diff]; exact hp_cl
    obtain ⟨s, hs₁, hs₂⟩ := exists_section_of_specializes G.hom zG hzG_over hspec hdp_cl
    refine hz ⟨Over.homMk s hs₁, ?_⟩
    rw [← cancel_mono eK.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    ext1
    have := TauCeti.isOpenImmersion_genericFiberι R K G.hom
    rw [← cancel_mono (TauCeti.genericFiberι R K G.hom), Over.comp_left, Category.assoc]
    have hL : ((Over.pullback (Spec.algebraMap R K)).map (Over.homMk s hs₁ :
        𝟙_ (Over (Spec (.of R))) ⟶ G)).left ≫ TauCeti.genericFiberι R K G.hom =
        pullback.fst (𝟙 (Spec (.of R))) (Spec.algebraMap R K) ≫ s :=
      pullback.lift_fst _ _ _
    rw [hL, show pullback.fst (𝟙 (Spec (.of R))) (Spec.algebraMap R K) =
        pullback.snd (𝟙 _) (Spec.algebraMap R K) ≫ Spec.algebraMap R K by
        rw [← pullback.condition, Category.comp_id],
      Category.assoc, hs₂]
    simp only [zG, Over.comp_left, Category.assoc, Over.η_pullback_left]
  obtain ⟨pK, rfl⟩ : p ∈ Set.range (TauCeti.genericFiberι R K (G ⊗ G).hom) := by
    rw [TauCeti.range_genericFiberι]; exact hp_gen
  have : IsSeparated G_K.hom := inferInstanceAs (IsSeparated (pullback.snd G.hom (Spec.algebraMap R K)))
  have : IsSeparated (fst G_K G_K).left := inferInstanceAs (IsSeparated (pullback.fst G_K.hom G_K.hom))
  have hcl_γK : IsClosedImmersion γK.left :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id γK.left
      (by rw [← Over.comp_left, lift_fst, Over.id_left])
  have hiso_μK : IsIso μK.left := ((Over.forget _).mapIso (Functor.Monoidal.μIso F G G)).isIso_hom
  have hcl_comp : IsClosedImmersion (γK ≫ μK).left := by rw [Over.comp_left]; infer_instance
  have : IsOpenImmersion (TauCeti.genericFiberι R K (G ⊗ G).hom) :=
    TauCeti.isOpenImmersion_genericFiberι R K (G ⊗ G).hom
  have hpK : pK ∈ Set.range (γK ≫ μK).left := by
    rw [← (TauCeti.genericFiberι R K (G ⊗ G).hom).isOpenEmbedding.isOpenMap.preimage_closure_image
      (TauCeti.genericFiberι R K (G ⊗ G).hom).isOpenEmbedding.injective
      (TauCeti.genericFiberι R K (G ⊗ G).hom).continuous
      (Set.range (γK ≫ μK).left) hcl_comp.isClosedEmbedding.isClosed_range, ← hset]
    exact hp
  obtain ⟨w, hw⟩ := hpK
  exact ⟨w, by change Γ w = _; rw [← hΓ, Scheme.Hom.comp_apply, hw]⟩

instance isSeparated_gluedN : IsSeparated (gluedN G eK).hom := by
  have hsep : ∀ c, IsSeparated ((gluedNOpenCover G eK).f c ≫ (gluedN G eK).hom) := fun c ↦ by
    dsimp only [gluedNOpenCover]; rw [cosetChart_left_hom]; infer_instance
  refine IsSeparated.of_openCover (gluedN G eK).hom (gluedNOpenCover G eK) fun c c' hne ↦ ?_
  dsimp only [gluedNOpenCover]
  let e₀ : ((Over.pullback (Spec.algebraMap R K)).obj G).left ≅ shGlueV G eK c c' :=
    (eqToIso (shGlueV_ne G eK hne)).symm
  let e₁ : shGlueV G eK c c' ≅ pullback (cosetChart G eK c).left (cosetChart G eK c').left :=
    ((shGlueData G eK).vPullbackConeIsLimit c c').conePointUniqueUpToIso (pullback.isLimit _ _)
  let e₂ : pullback ((cosetChart G eK c).left ≫ (gluedN G eK).hom)
      ((cosetChart G eK c').left ≫ (gluedN G eK).hom) ≅ pullback G.hom G.hom :=
    pullback.congrHom (cosetChart_left_hom G eK c) (cosetChart_left_hom G eK c')
  let z := (cosetRep G eK c')⁻¹ * cosetRep G eK c
  have hz : z ∉ sectionSubgroup G eK := by
    rw [cosetRep_inv_mul_mem_iff]; exact hne.symm
  let Γ := pullback.lift (TauCeti.genericFiberι R K G.hom)
    ((transOver G eK z).left ≫ TauCeti.genericFiberι R K G.hom) (transOver_graph_toBase G eK z)
  have heq : e₀.hom ≫ e₁.hom ≫
      pullback.mapDesc (cosetChart G eK c).left (cosetChart G eK c').left (gluedN G eK).hom ≫
      e₂.hom = Γ := by
    apply pullback.hom_ext
    · have h2 : e₂.hom ≫ pullback.fst G.hom G.hom = pullback.fst _ _ := by
        rw [pullback.congrHom_hom]; dsimp only [pullback.map]; rw [pullback.lift_fst, Category.comp_id]
      have hmd : pullback.mapDesc (cosetChart G eK c).left (cosetChart G eK c').left
          (gluedN G eK).hom ≫ pullback.fst _ _ = pullback.fst _ _ := by
        dsimp only [pullback.mapDesc, pullback.map]; rw [pullback.lift_fst, Category.comp_id]
      rw [Category.assoc, Category.assoc, Category.assoc, h2, hmd, pullback.lift_fst,
        show e₁.hom ≫ pullback.fst _ _ = shGlueF G eK c c' from
          ((shGlueData G eK).vPullbackConeIsLimit c c').conePointUniqueUpToIso_hom_comp
            (pullback.isLimit _ _) WalkingCospan.left,
        shGlueF_ne G eK hne]
      simp [e₀]
    · have h2 : e₂.hom ≫ pullback.snd G.hom G.hom = pullback.snd _ _ := by
        rw [pullback.congrHom_hom]; dsimp only [pullback.map]; rw [pullback.lift_snd, Category.comp_id]
      have hmd : pullback.mapDesc (cosetChart G eK c).left (cosetChart G eK c').left
          (gluedN G eK).hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
        dsimp only [pullback.mapDesc, pullback.map]; rw [pullback.lift_snd, Category.comp_id]
      rw [Category.assoc, Category.assoc, Category.assoc, h2, hmd, pullback.lift_snd,
        show e₁.hom ≫ pullback.snd _ _ = shGlueT G eK c c' ≫ shGlueF G eK c' c from
          ((shGlueData G eK).vPullbackConeIsLimit c c').conePointUniqueUpToIso_hom_comp
            (pullback.isLimit _ _) WalkingCospan.right,
        shGlueT_ne G eK hne, shGlueF_ne G eK (Ne.symm hne)]
      simp [e₀, z]
  have hcl : IsClosedImmersion (e₀.hom ≫ e₁.hom ≫
      pullback.mapDesc (cosetChart G eK c).left (cosetChart G eK c').left (gluedN G eK).hom ≫
      e₂.hom) := by
    rw [heq]
    have : IsImmersion Γ := by rw [← heq]; infer_instance
    exact IsClosedImmersion.of_isPreimmersion Γ (isClosed_range_transOver_graph G eK hz)
  rw [MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion,
    MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion,
    MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion] at hcl
  exact hcl

end Separated

end Lib.AlgebraicGeometry.Neron.Existence
