module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupTransHelpers
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Gluing of Formal Translates (BLR §5.2)

Constructs the `Scheme.GlueData` from a `TransGlueSystem`, the glued `S`-scheme `gluedOver`
with open charts `chartι α : X ⟶ gluedOver`, establishes smoothness, reducedness, separatedness,
and `S`-density of every chart in `gluedOver`, and provides gluing helpers for morphisms out of
`gluedOver` and `gluedOver ⊗ gluedOver`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

namespace StrictBirationalGroupLaw

variable {S : Scheme.{u}} {X : Over S}

/-- For a smooth `S`-scheme `X` with fibrewise-dense `S`-sections, every transition domain
`L.transDom α β` is `S`-dense in `X`. -/
theorem isSDense_transDom [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (hDense : HasFiberwiseDenseSections X) (α β : Option (OverSection X)) :
    IsSDense X.hom (L.transDom α β) := by
  by_cases hne : Nonempty X.left
  · obtain ⟨y, _⟩ := hDense (X.hom hne.some) ⊤ ⟨hne.some, trivial, rfl⟩
    exact (transShift L α β y).sDense_source.mono (transShift_le L α β y)
  · rw [not_nonempty_iff] at hne
    intro s
    have hEmp : IsEmpty (X.hom.fiber s) := Function.isEmpty (X.hom.fiberι s)
    rw [dense_iff_inter_open]
    intro U _ ⟨x, _⟩
    exact hEmp.elim x

namespace TransGlueSystem

variable [Smooth X.hom] {L : StrictBirationalGroupLaw X} (T : L.TransGlueSystem)

/-! ### 1. GlueData for formal translates -/

lemma transDom_pb_mem {α β γ : Option (OverSection X)} :
    Set.range (pullback.fst (L.transDom α β).ι (L.transDom α γ).ι ≫
      (T.iso α β).hom ≫ (L.transDom β α).ι) ⊆ Set.range (L.transDom β γ).ι := by
  rintro _ ⟨p, rfl⟩
  rw [Scheme.Opens.range_ι]
  have hp : (L.transDom α β).ι ((pullback.fst (L.transDom α β).ι (L.transDom α γ).ι) p) ∈
      L.transDom α γ := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact ((pullback.snd (L.transDom α β).ι (L.transDom α γ).ι) p).2
  have hinv : ((T.iso β α).hom ≫ (L.transDom α β).ι)
      ((T.iso α β).hom ((pullback.fst (L.transDom α β).ι (L.transDom α γ).ι) p)) ∈
      L.transDom α γ := by
    rw [← Scheme.Hom.comp_apply, ← Category.assoc, ← T.iso_symm, Iso.symm_hom,
      Iso.inv_hom_id, Category.id_comp]
    exact hp
  exact T.cocycle_preimage β α γ hinv

def glueT' (α β γ : Option (OverSection X)) :
    pullback (L.transDom α β).ι (L.transDom α γ).ι ⟶
      pullback (L.transDom β γ).ι (L.transDom β α).ι :=
  pullback.lift
    (IsOpenImmersion.lift (L.transDom β γ).ι _ T.transDom_pb_mem)
    (pullback.fst _ _ ≫ (T.iso α β).hom)
    (by rw [IsOpenImmersion.lift_fac, Category.assoc])

lemma glueT'_fst_ι (α β γ : Option (OverSection X)) :
    T.glueT' α β γ ≫ pullback.fst _ _ ≫ (L.transDom β γ).ι =
      pullback.fst _ _ ≫ (T.iso α β).hom ≫ (L.transDom β α).ι := by
  rw [← Category.assoc, glueT', pullback.lift_fst, IsOpenImmersion.lift_fac]

lemma glueT'_snd (α β γ : Option (OverSection X)) :
    T.glueT' α β γ ≫ pullback.snd _ _ = pullback.fst _ _ ≫ (T.iso α β).hom :=
  pullback.lift_snd _ _ _

lemma glueCocycle_snd (α β γ : Option (OverSection X)) :
    T.glueT' α β γ ≫ T.glueT' β γ α ≫ T.glueT' γ α β ≫ pullback.snd _ _ =
      pullback.snd _ _ := by
  let V : (L.transDom α β).toScheme.Opens :=
    ((T.iso α β).hom ≫ (L.transDom β α).ι) ⁻¹ᵁ L.transDom β γ
  let m : pullback (L.transDom α β).ι (L.transDom α γ).ι ⟶ V.toScheme :=
    IsOpenImmersion.lift V.ι (pullback.fst _ _) (by
      rintro _ ⟨p, rfl⟩
      rw [Scheme.Opens.range_ι]
      change ((pullback.fst _ _ ≫ (T.iso α β).hom ≫ (L.transDom β α).ι) p) ∈
        (L.transDom β γ : Set X.left)
      rw [← Scheme.Opens.range_ι]
      exact T.transDom_pb_mem ⟨p, rfl⟩)
  have hm_ι : m ≫ V.ι = pullback.fst _ _ := IsOpenImmersion.lift_fac _ _ _
  have hr₁ : Set.range (V.ι ≫ (T.iso α β).hom ≫ (L.transDom β α).ι) ⊆
      Set.range (L.transDom β γ).ι := by
    rintro _ ⟨v, rfl⟩; rw [Scheme.Opens.range_ι]; exact v.2
  have hr₂ : Set.range (V.ι ≫ (L.transDom α β).ι) ⊆ Set.range (L.transDom α γ).ι := by
    rintro _ ⟨v, rfl⟩; rw [Scheme.Opens.range_ι]; exact T.cocycle_preimage α β γ v.2
  have hm₁ : m ≫ IsOpenImmersion.lift (L.transDom β γ).ι
      (V.ι ≫ (T.iso α β).hom ≫ (L.transDom β α).ι) hr₁ =
      T.glueT' α β γ ≫ pullback.fst _ _ := by
    rw [← cancel_mono (L.transDom β γ).ι, Category.assoc, IsOpenImmersion.lift_fac,
      ← Category.assoc m, hm_ι, Category.assoc, T.glueT'_fst_ι]
  have hm₂ : m ≫ IsOpenImmersion.lift (L.transDom α γ).ι (V.ι ≫ (L.transDom α β).ι) hr₂ =
      pullback.snd _ _ := by
    rw [← cancel_mono (L.transDom α γ).ι, Category.assoc, IsOpenImmersion.lift_fac,
      ← Category.assoc m, hm_ι, pullback.condition]
  have hcoc := congrArg (m ≫ ·) (T.cocycle α β γ)
  rw [← Category.assoc m, ← Category.assoc m, hm₁, hm₂, Category.assoc (T.glueT' α β γ)] at hcoc
  have hfst : T.glueT' α β γ ≫ T.glueT' β γ α ≫ pullback.fst _ _ =
      pullback.snd _ _ ≫ (T.iso α γ).hom := by
    rw [← cancel_mono (L.transDom γ α).ι]
    simp only [Category.assoc, T.glueT'_fst_ι]
    simpa only [Category.assoc] using hcoc
  rw [T.glueT'_snd, reassoc_of% hfst, ← T.iso_symm, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]

lemma glueCocycle_fst (α β γ : Option (OverSection X)) :
    T.glueT' α β γ ≫ T.glueT' β γ α ≫ T.glueT' γ α β ≫ pullback.fst _ _ =
      pullback.fst _ _ := by
  rw [← cancel_mono (T.iso α β).hom]
  calc (T.glueT' α β γ ≫ T.glueT' β γ α ≫ T.glueT' γ α β ≫ pullback.fst _ _) ≫ (T.iso α β).hom
    _ = T.glueT' α β γ ≫ T.glueT' β γ α ≫ T.glueT' γ α β ≫ (pullback.fst _ _ ≫ (T.iso α β).hom) := by
      simp only [Category.assoc]
    _ = T.glueT' α β γ ≫ (T.glueT' β γ α ≫ T.glueT' γ α β ≫ T.glueT' α β γ ≫ pullback.snd _ _) := by
      rw [← T.glueT'_snd α β γ]
    _ = T.glueT' α β γ ≫ pullback.snd _ _ := by rw [T.glueCocycle_snd β γ α]
    _ = pullback.fst _ _ ≫ (T.iso α β).hom := T.glueT'_snd α β γ

/-- The `Scheme.GlueData` gluing copies of `X.left` indexed by `Option (OverSection X)` along
the transition isomorphisms `T.iso α β`. -/
def glueData : Scheme.GlueData.{u} where
  J := Option (OverSection X)
  U _ := X.left
  V p := (L.transDom p.1 p.2).toScheme
  f α β := (L.transDom α β).ι
  f_id α := isIso_of_isOpenImmersion_of_opensRange_eq_top _
    (by rw [Scheme.Opens.opensRange_ι, T.transDom_self α])
  f_open _ _ := inferInstance
  t α β := (T.iso α β).hom
  t_id α := by rw [← cancel_mono (L.transDom α α).ι, T.iso_self α, Category.id_comp]
  t' α β γ := T.glueT' α β γ
  t_fac α β γ := T.glueT'_snd α β γ
  cocycle α β γ := by
    apply pullback.hom_ext <;> rw [Category.id_comp, Category.assoc, Category.assoc]
    · exact T.glueCocycle_fst α β γ
    · exact T.glueCocycle_snd α β γ

@[simp] lemma glueData_J : T.glueData.J = Option (OverSection X) := rfl
@[simp] lemma glueData_U (α : Option (OverSection X)) : T.glueData.U α = X.left := rfl
@[simp] lemma glueData_V (p : Option (OverSection X) × Option (OverSection X)) :
    T.glueData.V p = (L.transDom p.1 p.2).toScheme := rfl
@[simp] lemma glueData_f (α β : Option (OverSection X)) :
    T.glueData.f α β = (L.transDom α β).ι := rfl
@[simp] lemma glueData_t (α β : Option (OverSection X)) :
    T.glueData.t α β = (T.iso α β).hom := rfl

/-! ### 2. The glued `S`-scheme and chart immersions -/

/-- The structure morphism `T.glueData.glued ⟶ S` glued from `X.hom`. -/
def gluedHom : T.glueData.glued ⟶ S :=
  Multicoequalizer.desc T.glueData.diagram S (fun _ ↦ X.hom) (by
    rintro ⟨α, β⟩
    exact (T.iso_over α β).symm)

lemma glueData_ι_gluedHom (α : Option (OverSection X)) :
    T.glueData.ι α ≫ T.gluedHom = X.hom :=
  Multicoequalizer.π_desc T.glueData.toGlueData.diagram S (fun _ ↦ X.hom) _ α

/-- The glued `S`-scheme `X̄` of formal translates (BLR §5.2). -/
def gluedOver : Over S := Over.mk T.gluedHom

@[simp] lemma gluedOver_left : T.gluedOver.left = T.glueData.glued := rfl
@[simp] lemma gluedOver_hom : T.gluedOver.hom = T.gluedHom := rfl

/-- The canonical open immersion `X ⟶ T.gluedOver` over `S` for the chart indexed by `α`. -/
def chartι (α : Option (OverSection X)) : X ⟶ T.gluedOver :=
  Over.homMk (T.glueData.ι α) (T.glueData_ι_gluedHom α)

@[simp] lemma chartι_left (α : Option (OverSection X)) :
    (T.chartι α).left = T.glueData.ι α := rfl

@[reassoc (attr := simp)]
lemma chartι_left_hom (α : Option (OverSection X)) :
    (T.chartι α).left ≫ T.gluedOver.hom = X.hom :=
  Over.w (T.chartι α)

instance isOpenImmersion_chartι (α : Option (OverSection X)) :
    IsOpenImmersion (T.chartι α).left :=
  T.glueData.ι_isOpenImmersion α

/-- The chart transition identity on `L.transDom α β`. -/
@[reassoc]
theorem trans_chartι (α β : Option (OverSection X)) :
    (L.transDom α β).ι ≫ (T.chartι α).left =
      (T.iso α β).hom ≫ (L.transDom β α).ι ≫ (T.chartι β).left :=
  (T.glueData.glue_condition α β).symm

/-- The open cover of `T.gluedOver.left` by the charts `(T.chartι α).left : X.left ⟶ T.gluedOver.left`. -/
abbrev openCover : T.gluedOver.left.OpenCover where
  I₀ := Option (OverSection X)
  X _ := X.left
  f α := (T.chartι α).left
  mem₀ := T.glueData.openCover.mem₀

/-! ### 3. Scheme properties and `S`-density of charts -/

instance smooth_gluedOver : Smooth T.gluedOver.hom :=
  @IsZariskiLocalAtSource.of_openCover (@Smooth.{u})
    (@HasRingHomProperty.instIsZariskiLocalAtSource @Smooth.{u} _ inferInstance)
    _ _ _ T.openCover fun α ↦ by
    dsimp only [openCover]
    rw [T.chartι_left_hom α]
    infer_instance

instance isReduced_gluedOver [IsReduced X.left] : IsReduced T.gluedOver.left :=
  IsReduced.of_openCover T.gluedOver.left T.openCover

instance isSeparated_gluedOver [IsSeparated X.hom] : IsSeparated T.gluedOver.hom := by
  have hsep : ∀ α, IsSeparated (T.openCover.f α ≫ T.gluedOver.hom) := fun α ↦ by
    dsimp only [openCover]
    rw [T.chartι_left_hom α]
    infer_instance
  refine IsSeparated.of_openCover T.gluedOver.hom T.openCover fun α β _ ↦ ?_
  dsimp only [openCover]
  let e₁ : (L.transDom α β).toScheme ≅ pullback (T.chartι α).left (T.chartι β).left :=
    (T.glueData.vPullbackConeIsLimit α β).conePointUniqueUpToIso (pullback.isLimit _ _)
  let e₂ : pullback ((T.chartι α).left ≫ T.gluedOver.hom) ((T.chartι β).left ≫ T.gluedOver.hom) ≅
      pullback X.hom X.hom :=
    pullback.congrHom (T.chartι_left_hom α) (T.chartι_left_hom β)
  have heq : e₁.hom ≫ pullback.mapDesc (T.chartι α).left (T.chartι β).left T.gluedOver.hom ≫
      e₂.hom = pullback.lift (L.transDom α β).ι ((T.iso α β).hom ≫ (L.transDom β α).ι)
      (by rw [Category.assoc, T.iso_over]) := by
    apply pullback.hom_ext
    · have h2 : e₂.hom ≫ pullback.fst X.hom X.hom = pullback.fst _ _ := by
        rw [pullback.congrHom_hom]
        dsimp only [pullback.map]
        rw [pullback.lift_fst, Category.comp_id]
      have hmd : pullback.mapDesc (T.chartι α).left (T.chartι β).left T.gluedOver.hom ≫
          pullback.fst _ _ = pullback.fst _ _ := by
        dsimp only [pullback.mapDesc, pullback.map]
        rw [pullback.lift_fst, Category.comp_id]
      rw [Category.assoc, Category.assoc, h2, hmd, pullback.lift_fst]
      exact (T.glueData.vPullbackConeIsLimit α β).conePointUniqueUpToIso_hom_comp
        (pullback.isLimit _ _) WalkingCospan.left
    · have h2 : e₂.hom ≫ pullback.snd X.hom X.hom = pullback.snd _ _ := by
        rw [pullback.congrHom_hom]
        dsimp only [pullback.map]
        rw [pullback.lift_snd, Category.comp_id]
      have hmd : pullback.mapDesc (T.chartι α).left (T.chartι β).left T.gluedOver.hom ≫
          pullback.snd _ _ = pullback.snd _ _ := by
        dsimp only [pullback.mapDesc, pullback.map]
        rw [pullback.lift_snd, Category.comp_id]
      rw [Category.assoc, Category.assoc, h2, hmd, pullback.lift_snd]
      exact (T.glueData.vPullbackConeIsLimit α β).conePointUniqueUpToIso_hom_comp
        (pullback.isLimit _ _) WalkingCospan.right
  have hcl : IsClosedImmersion (e₁.hom ≫
      pullback.mapDesc (T.chartι α).left (T.chartι β).left T.gluedOver.hom ≫ e₂.hom) := by
    rw [heq]; exact T.closed_graph α β
  rw [MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion,
    MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion] at hcl
  exact hcl

/-- Pulling back the open range of chart `α` to chart `β` recovers `L.transDom β α`. -/
theorem chartι_preimage_opensRange (α β : Option (OverSection X)) :
    (T.chartι β).left ⁻¹ᵁ (T.chartι α).left.opensRange = L.transDom β α := by
  ext x
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ?_⟩
  · change T.glueData.ι α y = T.glueData.ι β x at hy
    obtain ⟨z, hz1, _⟩ := (T.glueData.ι_eq_iff β α x y).mp hy.symm
    dsimp only [glueData_f] at hz1
    exact hz1 ▸ z.2
  · let z : (L.transDom β α).toScheme := ⟨x, hx⟩
    refine ⟨((T.iso β α).hom ≫ (L.transDom α β).ι) z, ?_⟩
    change T.glueData.ι α (((T.iso β α).hom ≫ (L.transDom α β).ι) z) = T.glueData.ι β x
    exact ((T.glueData.ι_eq_iff β α x _).mpr ⟨z, rfl, rfl⟩).symm

/-- Every chart `(T.chartι α).left.opensRange` is `S`-dense in `T.gluedOver`. -/
theorem isSDense_chartι_opensRange (hDense : HasFiberwiseDenseSections X)
    (α : Option (OverSection X)) :
    IsSDense T.gluedOver.hom (T.chartι α).left.opensRange := by
  rw [IsSDense.iff_dense_subspace]
  intro s
  rw [dense_iff_inter_open]
  rintro O hO ⟨⟨z, hzs⟩, hzO⟩
  rcases isOpen_induced_iff.mp hO with ⟨(W : Set T.gluedOver.left), hW, rfl⟩
  obtain ⟨(β : Option (OverSection X)), (x : X.left), rfl⟩ := T.glueData.ι_jointly_surjective z
  have hxs : X.hom x = s := by
    change T.gluedOver.hom ((T.chartι β).left x) = s at hzs
    rw [← Scheme.Hom.comp_apply, T.chartι_left_hom β] at hzs
    exact hzs
  have hD := (IsSDense.iff_dense_subspace (L.transDom β α)).mp
    (L.isSDense_transDom hDense β α) s
  obtain ⟨⟨x', hx's⟩, hx'W, hx'D⟩ := hD.inter_open_nonempty
    ((Subtype.val : X.hom ⁻¹' {s} → X.left) ⁻¹' ((T.chartι β).left ⁻¹' W))
    ((hW.preimage (T.chartι β).left.continuous).preimage continuous_subtypeVal)
    ⟨⟨x, hxs⟩, hzO⟩
  have hx'ran : (T.chartι β).left x' ∈ (T.chartι α).left.opensRange := by
    change x' ∈ (T.chartι β).left ⁻¹ᵁ (T.chartι α).left.opensRange
    rw [T.chartι_preimage_opensRange α β]
    exact hx'D
  have hx'fib : T.gluedOver.hom ((T.chartι β).left x') = s := by
    rw [← Scheme.Hom.comp_apply, T.chartι_left_hom β]; exact hx's
  exact ⟨⟨(T.chartι β).left x', hx'fib⟩, hx'W, hx'ran⟩

/-! ### 4. Gluing morphisms out of `gluedOver` and product charts -/

/-- Glue a compatible family of `S`-morphisms `g α : X ⟶ Y` into an `S`-morphism
`T.gluedOver ⟶ Y`. -/
def glueHom {Y : Over S} (g : Option (OverSection X) → (X ⟶ Y))
    (hg : ∀ α β, (L.transDom α β).ι ≫ (g α).left =
      (T.iso α β).hom ≫ (L.transDom β α).ι ≫ (g β).left) :
    T.gluedOver ⟶ Y :=
  let f : ∀ α : (MultispanShape.prod T.glueData.toGlueData.J).R,
      T.glueData.toGlueData.diagram.right α ⟶ Y.left :=
    fun α ↦ (g α).left
  let m : T.gluedOver.left ⟶ Y.left :=
    Multicoequalizer.desc T.glueData.toGlueData.diagram Y.left f (fun ⟨α, β⟩ ↦ by
      dsimp only [CategoryTheory.GlueData.diagram, f, glueData]
      rw [Category.assoc]
      exact hg α β)
  Over.homMk m (by
    dsimp only [m, gluedOver, Over.mk_left, Over.mk_hom, Scheme.GlueData.glued,
      CategoryTheory.GlueData.glued]
    refine Multicoequalizer.hom_ext _ _ _ fun α ↦ ?_
    rw [Multicoequalizer.π_desc_assoc]
    dsimp only [CategoryTheory.GlueData.diagram, f, glueData]
    rw [Over.w]
    exact (T.glueData_ι_gluedHom α).symm)

@[simp]
lemma chartι_glueHom {Y : Over S} (g : Option (OverSection X) → (X ⟶ Y))
    (hg : ∀ α β, (L.transDom α β).ι ≫ (g α).left =
      (T.iso α β).hom ≫ (L.transDom β α).ι ≫ (g β).left)
    (α : Option (OverSection X)) :
    T.chartι α ≫ T.glueHom g hg = g α := by
  ext1
  dsimp only [chartι, glueHom, Over.homMk_left, Scheme.GlueData.ι, CategoryTheory.GlueData.ι]
  exact Multicoequalizer.π_desc T.glueData.toGlueData.diagram Y.left _ _ α

theorem gluedOver_hom_ext {Y : Over S} {f₁ f₂ : T.gluedOver ⟶ Y}
    (h : ∀ α, T.chartι α ≫ f₁ = T.chartι α ≫ f₂) : f₁ = f₂ :=
  Over.OverMorphism.ext (T.openCover.hom_ext _ _ fun α ↦ congrArg Over.Hom.left (h α))

/-- The open cover of `(T.gluedOver ⊗ T.gluedOver).left` by product charts `(X ⊗ X).left`. -/
def chartProdOpenCover : (T.gluedOver ⊗ T.gluedOver).left.OpenCover where
  I₀ := Option (OverSection X) × Option (OverSection X)
  X _ := (X ⊗ X).left
  f ij := (T.chartι ij.1 ⊗ₘ T.chartι ij.2).left
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun p ↦ ?_, fun ij ↦ by dsimp only; rw [Over.tensorHom_left]; infer_instance⟩
    obtain ⟨(α : Option (OverSection X)), (x₁ : X.left), hx₁⟩ :=
      T.glueData.ι_jointly_surjective (pullback.fst T.gluedOver.hom T.gluedOver.hom p)
    obtain ⟨(β : Option (OverSection X)), (x₂ : X.left), hx₂⟩ :=
      T.glueData.ι_jointly_surjective (pullback.snd T.gluedOver.hom T.gluedOver.hom p)
    have hp : p ∈ Set.range (T.chartι α ⊗ₘ T.chartι β).left := by
      rw [Over.tensorHom_left, Scheme.Pullback.range_map]
      exact ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
    obtain ⟨q, hq⟩ := hp
    exact ⟨⟨α, β⟩, q, hq⟩

@[simp] lemma chartProdOpenCover_I₀ :
    T.chartProdOpenCover.I₀ = (Option (OverSection X) × Option (OverSection X)) := rfl

@[simp] lemma chartProdOpenCover_X (ij : Option (OverSection X) × Option (OverSection X)) :
    T.chartProdOpenCover.X ij = (X ⊗ X).left := rfl

@[simp] lemma chartProdOpenCover_f (ij : Option (OverSection X) × Option (OverSection X)) :
    T.chartProdOpenCover.f ij = (T.chartι ij.1 ⊗ₘ T.chartι ij.2).left := rfl

instance isOpenImmersion_chartProd (α β : Option (OverSection X)) :
    IsOpenImmersion (T.chartι α ⊗ₘ T.chartι β).left := by
  rw [Over.tensorHom_left]
  infer_instance

end TransGlueSystem

end StrictBirationalGroupLaw

end Lib.AlgebraicGeometry.Neron.Existence
