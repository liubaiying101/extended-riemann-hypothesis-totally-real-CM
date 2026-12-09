module

public import Lib.AlgebraicGeometry.Neron.Existence.NeronShGlueSub
public import TauCeti.AlgebraicGeometry.Fibers
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Gluing the Full Néron Model from the Identity Component (BLR §7.1, Scheme Structure)

Given a smooth separated quasi-compact group scheme `G` over a DVR `R` with generic fibre
identified with `A / K` via `eK` and finite component quotient `J := ComponentQuotient G eK`,
we glue copies of `G` indexed by `J` along `G_K` using `transOver`. We construct `shGlueData`,
`gluedN`, `cosetChart`, prove smoothness, quasi-compactness, and reducedness of `gluedN`, and
construct the generic fibre isomorphism `eN : (gluedN)_K ≅ A`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  IsLocalRing
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

section GlueConstruction

open Classical

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
  {A : TauCeti.AlgebraicGeometry.AbelianVariety K}
  (G : Over (Spec (.of R))) [GrpObj G]
  (eK : (Over.pullback (Spec.algebraMap R K)).obj G ≅ A.toOver)
  [IsMonHom eK.hom]

/-- Overlap scheme between chart `c` and chart `c'`: `G` when `c = c'` and `G_K` when `c ≠ c'`. -/
abbrev shGlueV (c c' : ComponentQuotient G eK) : Scheme.{u} :=
  if c = c' then G.left else ((Over.pullback (Spec.algebraMap R K)).obj G).left

lemma shGlueV_eq {c c' : ComponentQuotient G eK} (h : c = c') :
    shGlueV G eK c c' = G.left := by simp [shGlueV, h]

lemma shGlueV_ne {c c' : ComponentQuotient G eK} (h : c ≠ c') :
    shGlueV G eK c c' = ((Over.pullback (Spec.algebraMap R K)).obj G).left := by simp [shGlueV, h]

/-- Inclusion of the overlap `shGlueV G eK c c'` into chart `c` (`G.left`). -/
def shGlueF (c c' : ComponentQuotient G eK) : shGlueV G eK c c' ⟶ G.left :=
  if h : c = c' then eqToHom (shGlueV_eq G eK h)
  else eqToHom (shGlueV_ne G eK h) ≫ TauCeti.genericFiberι R K G.hom

lemma shGlueF_eq {c c' : ComponentQuotient G eK} (h : c = c') :
    shGlueF G eK c c' = eqToHom (shGlueV_eq G eK h) := by simp [shGlueF, h]

lemma shGlueF_ne {c c' : ComponentQuotient G eK} (h : c ≠ c') :
    shGlueF G eK c c' = eqToHom (shGlueV_ne G eK h) ≫ TauCeti.genericFiberι R K G.hom := by
  simp [shGlueF, h]

lemma isIso_shGlueF_self (c : ComponentQuotient G eK) : IsIso (shGlueF G eK c c) := by
  rw [shGlueF_eq G eK rfl]; infer_instance

/-- Transition isomorphism `shGlueV G eK c c' ⟶ shGlueV G eK c' c`. -/
def shGlueT (c c' : ComponentQuotient G eK) :
    shGlueV G eK c c' ⟶ shGlueV G eK c' c :=
  if h : c = c' then eqToHom (by rw [h])
  else eqToHom (shGlueV_ne G eK h) ≫
    (transOver G eK ((cosetRep G eK c')⁻¹ * cosetRep G eK c)).left ≫
    eqToHom (shGlueV_ne G eK (Ne.symm h)).symm

@[simp]
lemma shGlueT_self (c : ComponentQuotient G eK) : shGlueT G eK c c = 𝟙 _ := by simp [shGlueT]

lemma shGlueT_ne {c c' : ComponentQuotient G eK} (h : c ≠ c') :
    shGlueT G eK c c' = eqToHom (shGlueV_ne G eK h) ≫
      (transOver G eK ((cosetRep G eK c')⁻¹ * cosetRep G eK c)).left ≫
      eqToHom (shGlueV_ne G eK (Ne.symm h)).symm := by simp [shGlueT, h]

@[reassoc (attr := simp)]
lemma shGlueT_symm (c c' : ComponentQuotient G eK) :
    shGlueT G eK c c' ≫ shGlueT G eK c' c = 𝟙 _ := by
  by_cases h : c = c'
  · subst h; simp [shGlueT]
  · rw [shGlueT_ne G eK h, shGlueT_ne G eK (Ne.symm h)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (transOver _ _ _).left, ← Over.comp_left, transOver_comp]
    have hm : (cosetRep G eK c)⁻¹ * cosetRep G eK c' *
        ((cosetRep G eK c')⁻¹ * cosetRep G eK c) = 1 := by group
    rw [hm, transOver_one]; simp

lemma shGlueT_triple {a b c : ComponentQuotient G eK}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    shGlueT G eK a b ≫ eqToHom ((shGlueV_ne G eK (Ne.symm hab)).trans (shGlueV_ne G eK hbc).symm) ≫
      shGlueT G eK b c ≫ eqToHom ((shGlueV_ne G eK (Ne.symm hbc)).trans (shGlueV_ne G eK hca).symm) ≫
      shGlueT G eK c a = eqToHom ((shGlueV_ne G eK hab).trans (shGlueV_ne G eK (Ne.symm hca)).symm) := by
  rw [shGlueT_ne G eK hab, shGlueT_ne G eK hbc, shGlueT_ne G eK hca]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (transOver _ _ _).left, ← Over.comp_left, transOver_comp,
    ← Category.assoc (transOver _ _ _).left, ← Over.comp_left, transOver_comp]
  have hm : (cosetRep G eK a)⁻¹ * cosetRep G eK c *
      ((cosetRep G eK c)⁻¹ * cosetRep G eK b * ((cosetRep G eK b)⁻¹ * cosetRep G eK a)) = 1 := by
    group
  rw [hm, transOver_one, Over.id_left, Category.id_comp, eqToHom_trans]

lemma shGlueT_over (c c' : ComponentQuotient G eK) :
    shGlueT G eK c c' ≫ shGlueF G eK c' c ≫ G.hom = shGlueF G eK c c' ≫ G.hom := by
  by_cases h : c = c'
  · subst h; simp [shGlueT]
  · rw [shGlueT_ne G eK h, shGlueF_ne G eK (Ne.symm h), shGlueF_ne G eK h]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have h1 : TauCeti.genericFiberι R K G.hom ≫ G.hom =
        ((Over.pullback (Spec.algebraMap R K)).obj G).hom ≫ Spec.algebraMap R K :=
      pullback.condition
    rw [h1, ← Category.assoc (transOver _ _ _).left, Over.w]

/-- Left projection for the triple-overlap transition `shGlueT'`. -/
def shGlueT'Fst (i j k : ComponentQuotient G eK) :
    pullback (shGlueF G eK i j) (shGlueF G eK i k) ⟶ shGlueV G eK j k :=
  if hjk : j = k then
    pullback.fst _ _ ≫ shGlueT G eK i j ≫ shGlueF G eK j i ≫ eqToHom (shGlueV_eq G eK hjk).symm
  else if hij : i = j then
    pullback.snd _ _ ≫ eqToHom ((shGlueV_ne G eK (hij ▸ hjk)).trans (shGlueV_ne G eK hjk).symm)
  else
    pullback.fst _ _ ≫ shGlueT G eK i j ≫
      eqToHom ((shGlueV_ne G eK (Ne.symm hij)).trans (shGlueV_ne G eK hjk).symm)

lemma shGlueT'Fst_comp (i j k : ComponentQuotient G eK) :
    shGlueT'Fst G eK i j k ≫ shGlueF G eK j k =
      (pullback.fst _ _ ≫ shGlueT G eK i j) ≫ shGlueF G eK j i := by
  unfold shGlueT'Fst
  split_ifs with hjk hij
  · simp only [Category.assoc, shGlueF_eq G eK hjk, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · simp only [Category.assoc, shGlueF_ne G eK hjk, eqToHom_trans_assoc,
      ← shGlueF_ne G eK (hij ▸ hjk)]
    subst hij; rw [shGlueT_self, Category.id_comp, pullback.condition]
  · simp only [Category.assoc, shGlueF_ne G eK hjk, eqToHom_trans_assoc,
      ← shGlueF_ne G eK (Ne.symm hij)]

/-- Triple-overlap transition morphism `V i j ×_{U i} V i k ⟶ V j k ×_{U j} V j i`. -/
def shGlueT' (i j k : ComponentQuotient G eK) :
    pullback (shGlueF G eK i j) (shGlueF G eK i k) ⟶
      pullback (shGlueF G eK j k) (shGlueF G eK j i) :=
  pullback.lift (shGlueT'Fst G eK i j k) (pullback.fst _ _ ≫ shGlueT G eK i j)
    (shGlueT'Fst_comp G eK i j k)

@[reassoc]
lemma shGlueT'_snd (i j k : ComponentQuotient G eK) :
    shGlueT' G eK i j k ≫ pullback.snd _ _ = pullback.fst _ _ ≫ shGlueT G eK i j :=
  pullback.lift_snd _ _ _

@[reassoc]
lemma shGlueT'_fst_eq_ne {i k : ComponentQuotient G eK} (hik : i ≠ k) :
    shGlueT' G eK i i k ≫ pullback.fst _ _ =
      pullback.snd _ _ ≫ eqToHom ((shGlueV_ne G eK hik).trans (shGlueV_ne G eK hik).symm) := by
  simp [shGlueT', shGlueT'Fst, hik]

@[reassoc]
lemma shGlueT'_fst_ne_ne {i j k : ComponentQuotient G eK} (hij : i ≠ j) (hjk : j ≠ k) :
    shGlueT' G eK i j k ≫ pullback.fst _ _ = pullback.fst _ _ ≫ shGlueT G eK i j ≫
      eqToHom ((shGlueV_ne G eK (Ne.symm hij)).trans (shGlueV_ne G eK hjk).symm) := by
  simp [shGlueT', shGlueT'Fst, hij, hjk]

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

lemma isOpenImmersion_shGlueF (c c' : ComponentQuotient G eK) :
    IsOpenImmersion (shGlueF G eK c c') := by
  by_cases h : c = c'
  · rw [shGlueF_eq G eK h]; infer_instance
  · rw [shGlueF_ne G eK h]
    have := TauCeti.isOpenImmersion_genericFiberι R K G.hom; infer_instance

lemma shGlueCocycle (i j k : ComponentQuotient G eK) :
    shGlueT' G eK i j k ≫ shGlueT' G eK j k i ≫ shGlueT' G eK k i j = 𝟙 _ := by
  have (a b : ComponentQuotient G eK) : Mono (shGlueF G eK a b) :=
    (isOpenImmersion_shGlueF G eK a b).mono
  by_cases hij : i = j <;> by_cases hjk : j = k <;> by_cases hki : k = i
  · subst hij; subst hjk
    rw [← cancel_mono (pullback.snd (shGlueF G eK i i) (shGlueF G eK i i)), Category.id_comp,
      Category.assoc, Category.assoc, shGlueT'_snd, shGlueT_self, Category.comp_id]
    have hf : shGlueT' G eK i i i ≫ pullback.fst _ _ = pullback.fst _ _ := by
      simp [shGlueT', shGlueT'Fst, shGlueF_eq]
    rw [hf, hf, ← cancel_mono (shGlueF G eK i i), pullback.condition]
  · exact absurd (hij.trans hjk).symm hki
  · exact absurd (hki.trans hij).symm hjk
  · subst hij
    rw [← cancel_mono (pullback.snd (shGlueF G eK i i) (shGlueF G eK i k)), Category.id_comp,
      Category.assoc, Category.assoc, shGlueT'_snd,
      shGlueT'_fst_ne_ne_assoc G eK (Ne.symm hki) hki,
      shGlueT'_fst_eq_ne_assoc G eK (Ne.symm hki)]
    simp
  · exact absurd (hjk.trans hki).symm hij
  · subst hjk
    rw [← cancel_mono (pullback.snd (shGlueF G eK i j) (shGlueF G eK i j)), Category.id_comp,
      Category.assoc, Category.assoc, shGlueT'_snd,
      shGlueT'_fst_eq_ne_assoc G eK (Ne.symm hij)]
    simp only [eqToHom_refl, Category.id_comp]
    rw [shGlueT'_snd_assoc, shGlueT_symm, Category.comp_id,
      ← cancel_mono (shGlueF G eK i j), pullback.condition]
  · subst hki
    rw [← cancel_mono (pullback.fst (shGlueF G eK k j) (shGlueF G eK k k)), Category.id_comp,
      Category.assoc, Category.assoc, shGlueT'_fst_eq_ne G eK hij]
    simp only [eqToHom_refl, Category.comp_id]
    rw [shGlueT'_snd, shGlueT'_fst_ne_ne_assoc G eK hij hjk]
    simp
  · rw [← cancel_mono (pullback.snd (shGlueF G eK i j) (shGlueF G eK i k)), Category.id_comp,
      Category.assoc, Category.assoc, shGlueT'_snd,
      shGlueT'_fst_ne_ne_assoc G eK hjk hki, shGlueT'_fst_ne_ne_assoc G eK hij hjk,
      shGlueT_triple G eK hij hjk hki]
    have : Mono (TauCeti.genericFiberι R K G.hom) :=
      (TauCeti.isOpenImmersion_genericFiberι R K G.hom).mono
    rw [← cancel_mono (shGlueF G eK i k), Category.assoc, shGlueF_ne G eK (Ne.symm hki),
      eqToHom_trans_assoc, ← shGlueF_ne G eK hij, pullback.condition]

/-- The `Scheme.GlueData` gluing copies of `G` indexed by `ComponentQuotient G eK`. -/
def shGlueData : Scheme.GlueData.{u} where
  J := ComponentQuotient G eK
  U _ := G.left
  V p := shGlueV G eK p.1 p.2
  f c c' := shGlueF G eK c c'
  f_id c := isIso_shGlueF_self G eK c
  f_open c c' := isOpenImmersion_shGlueF G eK c c'
  f_mono c c' := (isOpenImmersion_shGlueF G eK c c').mono
  t c c' := shGlueT G eK c c'
  t_id c := shGlueT_self G eK c
  t' i j k := shGlueT' G eK i j k
  t_fac i j k := shGlueT'_snd G eK i j k
  cocycle i j k := shGlueCocycle G eK i j k

@[simp] lemma shGlueData_J : (shGlueData G eK).J = ComponentQuotient G eK := rfl
@[simp] lemma shGlueData_U (c : ComponentQuotient G eK) : (shGlueData G eK).U c = G.left := rfl
@[simp] lemma shGlueData_f (c c' : ComponentQuotient G eK) :
    (shGlueData G eK).f c c' = shGlueF G eK c c' := rfl
@[simp] lemma shGlueData_t (c c' : ComponentQuotient G eK) :
    (shGlueData G eK).t c c' = shGlueT G eK c c' := rfl

/-- The structure morphism `(shGlueData G eK).glued ⟶ Spec (.of R)` glued from `G.hom`. -/
def gluedNHom : (shGlueData G eK).glued ⟶ Spec (.of R) :=
  Multicoequalizer.desc (shGlueData G eK).diagram (Spec (.of R)) (fun _ ↦ G.hom) fun ⟨c, c'⟩ ↦
    (shGlueT_over G eK c c').symm

lemma shGlueData_ι_gluedNHom (c : ComponentQuotient G eK) :
    (shGlueData G eK).ι c ≫ gluedNHom G eK = G.hom :=
  Multicoequalizer.π_desc (shGlueData G eK).toGlueData.diagram _ (fun _ ↦ G.hom) _ c

/-- The glued `R`-scheme obtained by gluing `ComponentQuotient G eK`-many copies of `G`. -/
def gluedN : Over (Spec (.of R)) := Over.mk (gluedNHom G eK)

@[simp] lemma gluedN_left : (gluedN G eK).left = (shGlueData G eK).glued := rfl
@[simp] lemma gluedN_hom : (gluedN G eK).hom = gluedNHom G eK := rfl

/-- The open chart `G ⟶ gluedN G eK` over `Spec R` indexed by `c : ComponentQuotient G eK`. -/
def cosetChart (c : ComponentQuotient G eK) : G ⟶ gluedN G eK :=
  Over.homMk ((shGlueData G eK).ι c) (shGlueData_ι_gluedNHom G eK c)

@[simp] lemma cosetChart_left (c : ComponentQuotient G eK) :
    (cosetChart G eK c).left = (shGlueData G eK).ι c := rfl

@[reassoc (attr := simp)]
lemma cosetChart_left_hom (c : ComponentQuotient G eK) :
    (cosetChart G eK c).left ≫ (gluedN G eK).hom = G.hom := Over.w (cosetChart G eK c)

instance isOpenImmersion_cosetChart (c : ComponentQuotient G eK) :
    IsOpenImmersion (cosetChart G eK c).left := (shGlueData G eK).ι_isOpenImmersion c

/-- Scheme-level overlap transition between distinct charts `c ≠ c'`. -/
@[reassoc]
theorem cosetChart_trans {c c' : ComponentQuotient G eK} (h : c ≠ c') :
    (transOver G eK ((cosetRep G eK c')⁻¹ * cosetRep G eK c)).left ≫
      TauCeti.genericFiberι R K G.hom ≫ (cosetChart G eK c').left =
        TauCeti.genericFiberι R K G.hom ≫ (cosetChart G eK c).left := by
  have hc : shGlueT G eK c c' ≫ shGlueF G eK c' c ≫ (cosetChart G eK c').left =
      shGlueF G eK c c' ≫ (cosetChart G eK c).left := (shGlueData G eK).glue_condition c c'
  rw [shGlueT_ne G eK h, shGlueF_ne G eK (Ne.symm h), shGlueF_ne G eK h] at hc
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hc
  exact (cancel_epi (eqToHom (shGlueV_ne G eK h))).mp hc

/-- Generic-fibre overlap transition between any two charts `c` and `c'`. -/
@[reassoc]
theorem transOver_comp_map_cosetChart (c c' : ComponentQuotient G eK) :
    transOver G eK ((cosetRep G eK c')⁻¹ * cosetRep G eK c) ≫
      (Over.pullback (Spec.algebraMap R K)).map (cosetChart G eK c') =
        (Over.pullback (Spec.algebraMap R K)).map (cosetChart G eK c) := by
  by_cases h : c = c'
  · subst h; rw [inv_mul_cancel, transOver_one, Category.id_comp]
  · ext1
    have := TauCeti.isOpenImmersion_genericFiberι R K (gluedN G eK).hom
    rw [← cancel_mono (TauCeti.genericFiberι R K (gluedN G eK).hom), Over.comp_left, Category.assoc]
    simp only [Over.pullback_map_left, pullback.lift_fst]
    exact cosetChart_trans G eK h

/-- The open cover of `(gluedN G eK).left` by the charts `cosetChart G eK c`. -/
abbrev gluedNOpenCover : (gluedN G eK).left.OpenCover where
  I₀ := ComponentQuotient G eK
  X _ := G.left
  f c := (cosetChart G eK c).left
  mem₀ := (shGlueData G eK).openCover.mem₀

theorem gluedN_hom_ext {Y : Over (Spec (.of R))} {f₁ f₂ : gluedN G eK ⟶ Y}
    (h : ∀ c, cosetChart G eK c ≫ f₁ = cosetChart G eK c ≫ f₂) : f₁ = f₂ :=
  Over.OverMorphism.ext ((gluedNOpenCover G eK).hom_ext _ _ fun c ↦ congrArg Over.Hom.left (h c))

/-- Open cover of `(gluedN G eK ⊗ gluedN G eK).left` by product charts `(G ⊗ G).left`. -/
def gluedNProdOpenCover : (gluedN G eK ⊗ gluedN G eK).left.OpenCover where
  I₀ := ComponentQuotient G eK × ComponentQuotient G eK
  X _ := (G ⊗ G).left
  f ij := (cosetChart G eK ij.1 ⊗ₘ cosetChart G eK ij.2).left
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun p ↦ ?_, fun ij ↦ by dsimp only; rw [Over.tensorHom_left]; infer_instance⟩
    obtain ⟨c₁, x₁, hx₁⟩ := (shGlueData G eK).ι_jointly_surjective
      (pullback.fst (gluedN G eK).hom (gluedN G eK).hom p)
    obtain ⟨c₂, x₂, hx₂⟩ := (shGlueData G eK).ι_jointly_surjective
      (pullback.snd (gluedN G eK).hom (gluedN G eK).hom p)
    have hp : p ∈ Set.range (cosetChart G eK c₁ ⊗ₘ cosetChart G eK c₂).left := by
      rw [Over.tensorHom_left, Scheme.Pullback.range_map]
      exact ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
    obtain ⟨q, hq⟩ := hp; exact ⟨⟨c₁, c₂⟩, q, hq⟩

instance smooth_gluedN [Smooth G.hom] : Smooth (gluedN G eK).hom :=
  @IsZariskiLocalAtSource.of_openCover (@Smooth.{u})
    (@HasRingHomProperty.instIsZariskiLocalAtSource @Smooth.{u} _ inferInstance)
    _ _ _ (gluedNOpenCover G eK) fun c ↦ by
    dsimp only [gluedNOpenCover]; rw [cosetChart_left_hom]; infer_instance

instance quasiCompact_gluedN [Finite (ComponentQuotient G eK)] [QuasiCompact G.hom] :
    QuasiCompact (gluedN G eK).hom :=
  QuasiCompact.of_openCover (gluedN G eK).hom (gluedNOpenCover G eK) fun c ↦ by
    dsimp only [gluedNOpenCover]; rw [cosetChart_left_hom]; infer_instance

instance isReduced_gluedN [Smooth G.hom] : IsReduced (gluedN G eK).left :=
  (gluedN G eK).hom.isReduced_of_smooth

instance isIso_map_cosetChart (c : ComponentQuotient G eK) :
    IsIso ((Over.pullback (Spec.algebraMap R K)).map (cosetChart G eK c)) := by
  have := TauCeti.isOpenImmersion_genericFiberι R K G.hom
  have := TauCeti.isOpenImmersion_genericFiberι R K (gluedN G eK).hom
  have ho : IsOpenImmersion
      ((Over.pullback (Spec.algebraMap R K)).map (cosetChart G eK c)).left := by
    have : IsOpenImmersion
        (((Over.pullback (Spec.algebraMap R K)).map (cosetChart G eK c)).left ≫
          TauCeti.genericFiberι R K (gluedN G eK).hom) := by
      simp only [Over.pullback_map_left, pullback.lift_fst]; infer_instance
    exact IsOpenImmersion.of_comp _ (TauCeti.genericFiberι R K (gluedN G eK).hom)
  have : IsIso ((Over.forget (Spec (.of K))).map
      ((Over.pullback (Spec.algebraMap R K)).map (cosetChart G eK c))) := by
    refine (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨ho, ⟨fun p ↦ ?_⟩⟩
    obtain ⟨c', x, hx⟩ := (shGlueData G eK).ι_jointly_surjective
      (TauCeti.genericFiberι R K (gluedN G eK).hom p)
    have hxK : x ∈ Set.range (TauCeti.genericFiberι R K G.hom) := by
      rw [TauCeti.range_genericFiberι, ← cosetChart_left_hom G eK c']
      change (gluedN G eK).hom ((shGlueData G eK).ι c' x) = _
      rw [hx]
      exact (TauCeti.range_genericFiberι R K (gluedN G eK).hom).le ⟨p, rfl⟩
    obtain ⟨w, rfl⟩ := hxK
    refine ⟨(transOver G eK ((cosetRep G eK c)⁻¹ * cosetRep G eK c')).left w,
      (TauCeti.genericFiberι R K (gluedN G eK).hom).isOpenEmbedding.injective ?_⟩
    simp only [← Scheme.Hom.comp_apply, Category.assoc, Over.forget_map, Over.pullback_map_left,
      pullback.lift_fst]
    change ((transOver G eK ((cosetRep G eK c)⁻¹ * cosetRep G eK c')).left ≫
      TauCeti.genericFiberι R K G.hom ≫ (cosetChart G eK c).left) w = _
    by_cases hcc : c' = c
    · subst hcc; simp only [inv_mul_cancel, transOver_one, Over.id_left, Category.id_comp,
        Scheme.Hom.comp_apply]; exact hx
    · rw [cosetChart_trans G eK hcc, Scheme.Hom.comp_apply]; exact hx
  exact isIso_of_reflects_iso _ (Over.forget (Spec (.of K)))

/-- Generic-fibre isomorphism `(Over.pullback (Spec.algebraMap R K)).obj (gluedN G eK) ≅ A.toOver`. -/
def eN : (Over.pullback (Spec.algebraMap R K)).obj (gluedN G eK) ≅ A.toOver :=
  (asIso ((Over.pullback (Spec.algebraMap R K)).map (cosetChart G eK 1))).symm ≪≫ eK

/-- On the generic fibre of chart `c`, `eN` agrees with `eK` composed with left translation by
`cosetRep G eK c`. -/
theorem map_cosetChart_eN (c : ComponentQuotient G eK) :
    (Over.pullback (Spec.algebraMap R K)).map (cosetChart G eK c) ≫ (eN G eK).hom =
      eK.hom ≫ (TauCeti.leftTranslation (cosetRep G eK c)).hom := by
  rw [← transOver_comp_map_cosetChart G eK c 1, Category.assoc]
  have h1 : (Over.pullback (Spec.algebraMap R K)).map (cosetChart G eK 1) ≫ (eN G eK).hom =
      eK.hom := by simp [eN]
  rw [h1, transOver, cosetRep_one, inv_one, one_mul, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

end GlueConstruction

end Lib.AlgebraicGeometry.Neron.Existence
