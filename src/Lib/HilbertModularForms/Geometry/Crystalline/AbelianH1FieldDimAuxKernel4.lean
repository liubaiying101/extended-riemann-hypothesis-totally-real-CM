module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Mumford
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxSeesaw2
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf

/-!
# Functoriality and Zariski Descent for the Mumford Kernel Predicate

Proves functoriality (`mumfordKernelProp_comp`), `Over`-comparison
(`mumfordKernelProp_over_iff`), and Zariski-local descent (`mumfordKernelProp_local`)
for the functor-of-points predicate `mumfordKernelProp B ℒ` cutting out `K(ℒ)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry TauCeti.GroupScheme
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- Functor-of-points predicate cutting out `K(ℒ)` on arbitrary `Scheme.{u}` test objects
`a : T ⟶ B.toScheme`, equipping `T` with `T.hom := a ≫ B.toOver.hom`. -/
def mumfordKernelProp {L : Type u} [Field L] (B : AbelianVariety L) (ℒ : InvertibleSheaf B.toScheme) :
    ∀ ⦃T : Scheme.{u}⦄, (T ⟶ B.toScheme) → Prop :=
  fun {_T} a ↦
    (mumfordPicardMap ℒ).app (op (Over.mk (a ≫ B.toOver.hom))) ⟨Over.homMk a rfl⟩ = 1

/-- Equivalence between `mumfordKernelProp` on `a.left` and vanishing in `mumfordPicardMap ℒ`
for `Over (Spec (.of L))` test schemes. -/
lemma mumfordKernelProp_over_iff {L : Type u} [Field L] (B : AbelianVariety L)
    (ℒ : InvertibleSheaf B.toScheme) {T : Over (Spec (.of L))} (a : T ⟶ B.toOver) :
    mumfordKernelProp B ℒ a.left ↔ (mumfordPicardMap ℒ).app (op T) ⟨a⟩ = 1 := by
  let e : T ≅ Over.mk (a.left ≫ B.toOver.hom) :=
    Over.isoMk (Iso.refl T.left) (by simp [a.w])
  have hcomp : e.hom ≫ Over.homMk a.left rfl = a := by
    ext1; simp [e]
  have hnat := ConcreteCategory.congr_hom ((mumfordPicardMap ℒ).naturality e.hom.op)
    ⟨Over.homMk a.left rfl⟩
  change ((uliftYoneda.obj B.toOver).map e.hom.op ≫ (mumfordPicardMap ℒ).app (op T))
    ⟨Over.homMk a.left rfl⟩ = _ at hnat
  have heq : (uliftYoneda.obj B.toOver).map e.hom.op ⟨Over.homMk a.left rfl⟩ = ⟨a⟩ := by
    apply congrArg ULift.up
    exact hcomp
  rw [ConcreteCategory.comp_apply, heq] at hnat
  let F := rigidifiedPicardFunctor B.toOver.hom η[B.toOver].left (η[B.toOver].w.trans Over.tensorUnit_hom)
  let eF := F.mapIso e.op
  constructor
  · intro h
    rw [mumfordKernelProp] at h
    have hmap : ((mumfordPicardMap ℒ).app (op T)) ⟨a⟩ = eF.hom.hom
        ((mumfordPicardMap ℒ).app (op (Over.mk (a.left ≫ B.toOver.hom))) ⟨Over.homMk a.left rfl⟩) :=
      hnat
    rw [hmap, h, map_one]
  · intro h
    rw [mumfordKernelProp]
    have hmap : eF.hom.hom ((mumfordPicardMap ℒ).app (op (Over.mk (a.left ≫ B.toOver.hom)))
        ⟨Over.homMk a.left rfl⟩) = ((mumfordPicardMap ℒ).app (op T)) ⟨a⟩ := hnat.symm
    have heq1 : eF.hom.hom ((mumfordPicardMap ℒ).app (op (Over.mk (a.left ≫ B.toOver.hom)))
        ⟨Over.homMk a.left rfl⟩) = eF.hom.hom 1 := by
      rw [hmap, h, map_one]
    have hinj := congrArg eF.inv.hom heq1
    simpa [← ConcreteCategory.comp_apply, eF] using hinj

/-- `mumfordKernelProp` is stable under precomposition on the test scheme. -/
lemma mumfordKernelProp_comp {L : Type u} [Field L] (B : AbelianVariety L)
    (ℒ : InvertibleSheaf B.toScheme) ⦃T' T : Scheme.{u}⦄ (f : T' ⟶ T) (a : T ⟶ B.toScheme)
    (ha : mumfordKernelProp B ℒ a) : mumfordKernelProp B ℒ (f ≫ a) := by
  let T'O := Over.mk ((f ≫ a) ≫ B.toOver.hom)
  let a'O : T'O ⟶ B.toOver := Over.homMk (f ≫ a) rfl
  let g : T'O ⟶ Over.mk (a ≫ B.toOver.hom) := Over.homMk f (by simp [T'O, Category.assoc])
  have hnat := ConcreteCategory.congr_hom ((mumfordPicardMap ℒ).naturality g.op) ⟨Over.homMk a rfl⟩
  have hleft : (uliftYoneda.obj B.toOver).map g.op ⟨Over.homMk a rfl⟩ = ⟨a'O⟩ := by
    apply congrArg ULift.up
    exact Over.OverMorphism.ext (by simp [g, a'O])
  rw [ConcreteCategory.comp_apply, hleft] at hnat
  change (mumfordPicardMap ℒ).app (op T'O) ⟨a'O⟩ = 1
  let φ := (rigidifiedPicardFunctor B.toOver.hom η[B.toOver].left
    (η[B.toOver].w.trans Over.tensorUnit_hom)).map g.op
  change (mumfordPicardMap ℒ).app (op T'O) ⟨a'O⟩ =
    φ.hom ((mumfordPicardMap ℒ).app (op (Over.mk (a ≫ B.toOver.hom))) ⟨Over.homMk a rfl⟩) at hnat
  rw [hnat, ha, map_one]

private lemma isPullback_fst_tensor_over {S : Scheme.{u}} (T G : Over S) :
    IsPullback (fst T G).left (snd T G).left T.hom G.hom :=
  ⟨⟨by rw [Over.w (fst T G), Over.w (snd T G)]⟩,
    ⟨PullbackCone.IsLimit.mk _ (fun s ↦
      let f : Over.mk (s.fst ≫ T.hom) ⟶ T := Over.homMk s.fst rfl
      let g : Over.mk (s.fst ≫ T.hom) ⟶ G :=
        Over.homMk s.snd (by rw [← s.condition]; simp)
      (lift f g).left)
      (fun s ↦ by dsimp only; rw [← Over.comp_left, lift_fst]; rfl)
      (fun s ↦ by dsimp only; rw [← Over.comp_left, lift_snd]; rfl)
      (fun s m hm₁ hm₂ ↦ by
        let f : Over.mk (s.fst ≫ T.hom) ⟶ T := Over.homMk s.fst rfl
        let g : Over.mk (s.fst ≫ T.hom) ⟶ G :=
          Over.homMk s.snd (by rw [← s.condition]; simp)
        let mO : Over.mk (s.fst ≫ T.hom) ⟶ T ⊗ G :=
          Over.homMk m (by rw [← hm₁]; simp)
        have hmO : mO = lift f g := by
          apply CartesianMonoidalCategory.hom_ext
          · apply Over.OverMorphism.ext
            change m ≫ (fst T G).left = (lift f g).left ≫ (fst T G).left
            rw [← Over.comp_left, lift_fst]; exact hm₁
          · apply Over.OverMorphism.ext
            change m ≫ (snd T G).left = (lift f g).left ≫ (snd T G).left
            rw [← Over.comp_left, lift_snd]; exact hm₂
        exact congrArg CommaMorphism.left hmO)⟩⟩

private lemma appLE_eq_of_eq {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g)
    (U : B.Opens) (V : A.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst h; rfl

private lemma comp_appLE_eq_id {A B : Scheme.{u}} {z : A ⟶ B} {π : B ⟶ A} (hz : z ≫ π = 𝟙 A)
    (W : A.Opens) (hW : W ≤ z ⁻¹ᵁ (π ⁻¹ᵁ W)) :
    π.app W ≫ z.appLE (π ⁻¹ᵁ W) W hW = 𝟙 _ := by
  let idA : A ⟶ A := 𝟙 A
  have hw : W ≤ idA ⁻¹ᵁ W := fun x hx ↦ hx
  have heq : (z ≫ π).appLE W W (fun x hx ↦ by
      change (z ≫ π).base x ∈ W; rw [hz]; exact hx) = idA.appLE W W hw :=
    appLE_eq_of_eq hz W W _ hw
  have hid : idA.appLE W W hw = 𝟙 Γ(A, W) := by
    change (Scheme.Hom.app (𝟙 A) W) ≫ A.presheaf.map (homOfLE hw).op = 𝟙 _
    erw [Scheme.Hom.id_app, Category.id_comp]
    exact CategoryTheory.Functor.map_id A.presheaf (op W)
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  exact heq.trans hid

/-- A line bundle on `T ×_L B` trivialized along the zero section and Zariski-locally trivial over `T`
is globally trivial. -/
lemma local_trivial_of_open_cover_rigidified {L : Type u} [Field L] (B : AbelianVariety L)
    (T : Over (Spec (.of L))) (M : InvertibleSheaf (T ⊗ B.toOver).left)
    (zT : T.left ⟶ (T ⊗ B.toOver).left)
    (hzT : zT ≫ (fst T B.toOver).left = 𝟙 T.left)
    (ez : (Scheme.Modules.pullback zT).obj M.obj ≅ 𝟙_ T.left.Modules)
    (hcov : ∀ x : T.left, ∃ U : T.left.Opens, x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback ((fst T B.toOver).left ⁻¹ᵁ U).ι).obj M.obj ≅
        𝟙_ ((fst T B.toOver).left ⁻¹ᵁ U).toScheme.Modules)) :
    Nonempty (M.obj ≅ 𝟙_ (T ⊗ B.toOver).left.Modules) := by
  classical
  let X := (T ⊗ B.toOver).left
  let π : X ⟶ T.left := (fst T B.toOver).left
  have _ : IsIntegral B.toScheme := B.isIntegral
  have _ : IsProper (B.toScheme ↘ Spec (.of L)) := B.isProper
  have _ : UniversallyClosed (B.toScheme ↘ Spec (.of L)) := inferInstance
  have _ : QuasiSeparated (B.toScheme ↘ Spec (.of L)) := inferInstance
  have hpb := isPullback_fst_tensor_over T B.toOver
  have hπ_iso : ∀ U : T.left.Opens, IsIso (π.app U) := fun U ↦ by
    have hfst := isIso_app_pullback_fst_of_section (B.toScheme ↘ Spec (.of L))
      B.zeroSection_comp_toOver_hom T.hom U
    let isoX : X ≅ pullback T.hom B.toOver.hom := hpb.isoPullback
    have hπ_eq : isoX.hom ≫ pullback.fst T.hom B.toOver.hom = π :=
      IsPullback.isoPullback_hom_fst hpb
    have hiso_comp : IsIso ((isoX.hom ≫ pullback.fst T.hom B.toOver.hom).app U) := by
      rw [Scheme.Hom.comp_app]
      have h2 : IsIso (isoX.hom.app (pullback.fst T.hom B.toOver.hom ⁻¹ᵁ U)) :=
        Scheme.Hom.isIso_app isoX.hom _ (fun x _ ↦ ⟨isoX.inv.base x, by simp⟩)
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hfst h2
    exact hπ_eq ▸ hiso_comp
  have hpre : ∀ U : T.left.Opens, U ≤ zT ⁻¹ᵁ (π ⁻¹ᵁ U) := fun U x hx ↦ by
    change (zT ≫ π).base x ∈ U
    rw [hzT]; exact hx
  let ev (U : T.left.Opens) (s : Γ(M.obj, π ⁻¹ᵁ U)) : Γ(T.left, U) :=
    (ez.hom.app U).hom (zT.pullbackSectionsLE M.obj (π ⁻¹ᵁ U) U (hpre U) s)
  have ev_smul (U : T.left.Opens) (r : Γ(X, π ⁻¹ᵁ U)) (s : Γ(M.obj, π ⁻¹ᵁ U)) :
      ev U (r • s) = (zT.appLE (π ⁻¹ᵁ U) U (hpre U)).hom r * ev U s := by
    dsimp [ev]
    rw [map_smulₛₗ, ez.hom.app_smul]
    rfl
  have ev_map {W U : T.left.Opens} (hWU : W ≤ U) (s : Γ(M.obj, π ⁻¹ᵁ U)) :
      ev W (M.obj.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π hWU)).op s) =
        T.left.presheaf.map (homOfLE hWU).op (ev U s) := by
    dsimp [ev]
    have hnat1 : zT.pullbackSectionsLE M.obj (π ⁻¹ᵁ W) W (hpre W)
        (M.obj.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π hWU)).op s) =
        ((Scheme.Modules.pullback zT).obj M.obj).presheaf.map (homOfLE hWU).op
          (zT.pullbackSectionsLE M.obj (π ⁻¹ᵁ U) U (hpre U) s) := by
      rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply,
        ← Scheme.Hom.pullbackSections_restrict zT M.obj
          (V := π ⁻¹ᵁ W) (U := π ⁻¹ᵁ U) (homOfLE (Scheme.Hom.preimage_mono π hWU)) s,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    rw [hnat1]
    erw [(PresheafOfModules.naturality_apply ez.hom.val (homOfLE hWU).op
      (zT.pullbackSectionsLE M.obj (π ⁻¹ᵁ U) U (hpre U) s)).symm]
    rfl
  have z_pi_cancel (U : T.left.Opens) (g : Γ(T.left, U)) :
      (zT.appLE (π ⁻¹ᵁ U) U (hpre U)).hom ((π.app U).hom g) = g :=
    ConcreteCategory.congr_hom (comp_appLE_eq_id hzT U (hpre U)) g
  have exists_rigid_sec (x : T.left) : ∃ (U : T.left.Opens) (s : Γ(M.obj, π ⁻¹ᵁ U)),
      x ∈ U ∧ π ⁻¹ᵁ U ≤ M.obj.nonvanishingLocus s ∧ ev U s = 1 := by
    obtain ⟨U, hxU, ⟨φ⟩⟩ := hcov x
    let V := π ⁻¹ᵁ U
    let eR := (Scheme.Modules.restrictFunctorIsoPullback V.ι).app M.obj
    let oneV' : Γ(V.toScheme, ⊤) := 1
    let oneV : Γ(𝟙_ V.toScheme.Modules, ⊤) := oneV'
    let s_inner : Γ(M.obj.restrict V.ι, ⊤) :=
      (eR.inv.app ⊤).hom ((φ.symm.hom.app ⊤).hom oneV)
    let s_raw : Γ(M.obj, V.ι ''ᵁ ⊤) := (M.obj.restrictAppIso V.ι ⊤).hom s_inner
    have him : V.ι ''ᵁ ⊤ = V := V.ι.image_top_eq_opensRange.trans V.opensRange_ι
    let s0 : Γ(M.obj, V) := M.obj.presheaf.map (homOfLE him.ge).op s_raw
    have hV_nv_raw : V.ι ⁻¹ᵁ M.obj.nonvanishingLocus s_raw = ⊤ := by
      have heq := Scheme.Hom.nonvanishingLocus_restrictAppIso_inv (M := M.obj) V.ι (U := ⊤) s_raw
      have hinv : ((M.obj.restrictAppIso V.ι ⊤).inv) s_raw = s_inner := by
        dsimp [s_raw]
        rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
      rw [hinv] at heq
      have h1 : (M.obj.restrict V.ι).nonvanishingLocus s_inner =
          ((Scheme.Modules.pullback V.ι).obj M.obj).nonvanishingLocus ((φ.symm.hom.app ⊤).hom oneV) := by
        have hhom := Scheme.Modules.nonvanishingLocus_hom_app eR s_inner
        have hc : (eR.hom.app ⊤).hom s_inner = (φ.symm.hom.app ⊤).hom oneV := by
          dsimp [s_inner]
          change ((eR.inv ≫ eR.hom).app ⊤).hom _ = _
          rw [eR.inv_hom_id]; rfl
        rw [hc] at hhom; exact hhom.symm
      rw [← heq, h1, Scheme.Modules.nonvanishingLocus_hom_app φ.symm]
      exact (Scheme.Modules.nonvanishingLocus_unit oneV').trans V.toScheme.basicOpen_one
    have hV_s0 : V ≤ M.obj.nonvanishingLocus s0 := by
      rw [Scheme.Modules.nonvanishingLocus_map]
      refine le_inf le_rfl fun y hyV ↦ ?_
      have hy_top : (⟨y, hyV⟩ : V.toScheme) ∈ V.ι ⁻¹ᵁ M.obj.nonvanishingLocus s_raw := by
        rw [hV_nv_raw]; trivial
      exact hy_top
    have hU_ev : U ≤ (𝟙_ T.left.Modules).nonvanishingLocus (ev U s0) := by
      dsimp [ev]
      rw [Scheme.Modules.nonvanishingLocus_hom_app ez,
        Scheme.Hom.nonvanishingLocus_pullbackSectionsLE]
      refine le_inf le_rfl fun z hzU ↦ ?_
      change zT.base z ∈ M.obj.nonvanishingLocus s0
      exact hV_s0 (hpre U hzU)
    obtain ⟨g, hg⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hU_ev (1 : Γ(T.left, U))
    have hg_mul : g * ev U s0 = 1 := hg
    let s : Γ(M.obj, V) := ((π.app U).hom g) • s0
    have hV_s : V ≤ M.obj.nonvanishingLocus s := by
      rw [Scheme.Modules.nonvanishingLocus_smul]
      refine le_inf (fun y hyV ↦ ?_) hV_s0
      rw [X.mem_basicOpen _ y hyV]
      have hgu : IsUnit g := IsUnit.of_mul_eq_one (ev U s0) hg_mul
      exact RingHom.isUnit_map _ (RingHom.isUnit_map _ hgu)
    refine ⟨U, s, hxU, hV_s, ?_⟩
    rw [ev_smul, z_pi_cancel, hg_mul]
  choose U s hxU hs_nv hs_ev using exists_rigid_sec
  let V : T.left → X.Opens := fun x ↦ π ⁻¹ᵁ U x
  have hcompat : ∀ x₁ x₂ : T.left,
      M.obj.presheaf.map (homOfLE (inf_le_left : V x₁ ⊓ V x₂ ≤ V x₁)).op (s x₁) =
        M.obj.presheaf.map (homOfLE (inf_le_right : V x₁ ⊓ V x₂ ≤ V x₂)).op (s x₂) := by
    intro x₁ x₂
    let W := U x₁ ⊓ U x₂
    let s₁W : Γ(M.obj, π ⁻¹ᵁ W) :=
      M.obj.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π inf_le_left)).op (s x₁)
    let s₂W : Γ(M.obj, π ⁻¹ᵁ W) :=
      M.obj.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π inf_le_right)).op (s x₂)
    have hs₁W_nv : π ⁻¹ᵁ W ≤ M.obj.nonvanishingLocus s₁W := by
      dsimp [s₁W]; rw [Scheme.Modules.nonvanishingLocus_map]
      exact le_inf le_rfl ((Scheme.Hom.preimage_mono π inf_le_left).trans (hs_nv x₁))
    obtain ⟨f, hf⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hs₁W_nv s₂W
    change f • s₁W = s₂W at hf
    have hev1 : ev W s₁W = 1 := by
      dsimp [s₁W]; rw [ev_map inf_le_left (s x₁), hs_ev x₁, map_one]
    have hev2 : ev W s₂W = 1 := by
      dsimp [s₂W]; rw [ev_map inf_le_right (s x₂), hs_ev x₂, map_one]
    have hf_ev : (zT.appLE (π ⁻¹ᵁ W) W (hpre W)).hom f = 1 := by
      have h1 := congrArg (ev W) hf
      rw [ev_smul, hev1, hev2, _root_.mul_one] at h1
      exact h1
    have _ : IsIso (π.app W) := hπ_iso W
    have hz_eq : zT.appLE (π ⁻¹ᵁ W) W (hpre W) = inv (π.app W) :=
      IsIso.eq_inv_of_hom_inv_id (comp_appLE_eq_id hzT W (hpre W))
    have _ : IsIso (zT.appLE (π ⁻¹ᵁ W) W (hpre W)) := by rw [hz_eq]; infer_instance
    have hf1 : f = 1 :=
      (asIso (zT.appLE (π ⁻¹ᵁ W) W (hpre W))).commRingCatIsoToRingEquiv.injective
        (by change (zT.appLE _ _ _).hom f = (zT.appLE _ _ _).hom 1; rw [hf_ev, map_one])
    rw [hf1, one_smul] at hf
    exact hf
  have hcov_V : ⨆ x : T.left, V x = ⊤ := by
    rw [eq_top_iff]
    intro y _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨π.base y, hxU (π.base y)⟩
  obtain ⟨S, hS, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    ⟨M.obj.presheaf, M.obj.isSheaf⟩ V ⊤ (fun _ ↦ homOfLE le_top) hcov_V.ge s
    fun x₁ x₂ ↦ hcompat x₁ x₂
  let S' : Γ(M.obj, ⊤) := S
  refine trivialObj_of_nonvanishingLocus_eq_top M S' (eq_top_iff.mpr fun y _ ↦ ?_)
  obtain ⟨x, hyV⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov_V.ge (trivial : y ∈ (⊤ : X.Opens)))
  have hy_nv : y ∈ M.obj.nonvanishingLocus (s x) := hs_nv x hyV
  have hSx : M.obj.presheaf.map (homOfLE le_top).op S' = s x := hS x
  rw [← hSx, Scheme.Modules.nonvanishingLocus_map] at hy_nv
  exact hy_nv.2

/-- `mumfordKernelProp` is Zariski-local on the source scheme. -/
lemma mumfordKernelProp_local {L : Type u} [Field L] (B : AbelianVariety L)
    (ℒ : InvertibleSheaf B.toScheme) ⦃T : Scheme.{u}⦄ (a : T ⟶ B.toScheme)
    (h : ∀ x : T, ∃ U : T.Opens, x ∈ U ∧ mumfordKernelProp B ℒ (U.ι ≫ a)) :
    mumfordKernelProp B ℒ a := by
  let TO := Over.mk (a ≫ B.toOver.hom)
  let aO : TO ⟶ B.toOver := Over.homMk a rfl
  change (mumfordPicardMap ℒ).app (op TO) ⟨aO⟩ = 1
  apply RigidifiedLineBundleClass.toLineBundleClass_injective_of_comp_eq_id
    (baseChangeSection_fst B.toOver.hom η[B.toOver].left (η[B.toOver].w.trans Over.tensorUnit_hom) TO)
  change RigidifiedLineBundleClass.toLineBundleClass ((mumfordPicardMap ℒ).app (op TO) ⟨aO⟩) =
    RigidifiedLineBundleClass.toLineBundleClass
      (1 : RigidifiedLineBundleClass (baseChangeSection B.toOver.hom η[B.toOver].left
        (η[B.toOver].w.trans Over.tensorUnit_hom) TO))
  rw [RigidifiedLineBundleClass.toLineBundleClass_one, toLineBundleClass_mumfordPicardMap_app_eq_pullback,
    ← mk_mumfordLineBundle B.toOver ℒ, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff]
  let zT : TO.left ⟶ (TO ⊗ B.toOver).left :=
    (lift (𝟙 TO) (toUnit TO ≫ η[B.toOver])).left
  have hzT : zT ≫ (fst TO B.toOver).left = 𝟙 TO.left := by
    rw [← Over.comp_left, lift_fst, Over.id_left]
  let M : InvertibleSheaf (TO ⊗ B.toOver).left :=
    (InvertibleSheaf.pullback (aO ▷ B.toOver).left).obj (mumfordLineBundle B.toOver ℒ)
  let zB : B.toScheme ⟶ (B.toOver ⊗ B.toOver).left :=
    (lift (𝟙 B.toOver) (toUnit B.toOver ≫ η[B.toOver])).left
  have hzcomp : zT ≫ (aO ▷ B.toOver).left = aO.left ≫ zB := by
    change (lift (𝟙 TO) (toUnit TO ≫ η[B.toOver]) ≫ (aO ▷ B.toOver)).left =
      (aO ≫ lift (𝟙 B.toOver) (toUnit B.toOver ≫ η[B.toOver])).left
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  let ez : (Scheme.Modules.pullback zT).obj M.obj ≅ 𝟙_ TO.left.Modules :=
    (Scheme.Modules.pullbackComp zT (aO ▷ B.toOver).left).app (mumfordLineBundle B.toOver ℒ).obj ≪≫
      (Scheme.Modules.pullbackCongr hzcomp).app (mumfordLineBundle B.toOver ℒ).obj ≪≫
      (Scheme.Modules.pullbackComp aO.left zB).symm.app (mumfordLineBundle B.toOver ℒ).obj ≪≫
      (Scheme.Modules.pullback aO.left).mapIso
        (mumfordLineBundleFstRigidification B.toOver ℒ) ≪≫
      pullbackObjUnitIso aO.left
  refine local_trivial_of_open_cover_rigidified B TO M zT hzT ez fun x ↦ ?_
  obtain ⟨U, hxU, hU⟩ := h x
  refine ⟨U, hxU, ?_⟩
  let UO := Over.mk ((U.ι ≫ a) ≫ B.toOver.hom)
  let uO : UO ⟶ TO := Over.homMk U.ι (by simp [TO, UO, Category.assoc])
  have huO : uO ≫ aO = Over.homMk (U.ι ≫ a) rfl := by ext1; rfl
  have htriv_UO : Nonempty (((InvertibleSheaf.pullback (uO ▷ B.toOver).left).obj M).obj ≅
      𝟙_ (UO ⊗ B.toOver).left.Modules) := by
    change (mumfordPicardMap ℒ).app (op UO) ⟨Over.homMk (U.ι ≫ a) rfl⟩ = 1 at hU
    have h1 : RigidifiedLineBundleClass.toLineBundleClass ((mumfordPicardMap ℒ).app (op UO)
        ⟨Over.homMk (U.ι ≫ a) rfl⟩) =
        RigidifiedLineBundleClass.toLineBundleClass
          (1 : RigidifiedLineBundleClass (baseChangeSection B.toOver.hom η[B.toOver].left
            (η[B.toOver].w.trans Over.tensorUnit_hom) UO)) :=
      congrArg RigidifiedLineBundleClass.toLineBundleClass hU
    rw [RigidifiedLineBundleClass.toLineBundleClass_one, toLineBundleClass_mumfordPicardMap_app_eq_pullback,
      ← huO] at h1
    have h2 : LineBundleClass.mk
        ((InvertibleSheaf.pullback (uO ▷ B.toOver).left).obj M) = 1 := by
      simpa only [← LineBundleClass.pullback_mk, M, ← mk_mumfordLineBundle B.toOver ℒ,
        LineBundleClass.pullback_comp, ← Over.comp_left, comp_whiskerRight] using h1
    exact LineBundleClass.mk_eq_one_iff.mp h2
  obtain ⟨φU⟩ := htriv_UO
  have hpb_UO : IsPullback (fst UO B.toOver).left (uO ▷ B.toOver).left U.ι (fst TO B.toOver).left := by
    have hcomm_fst : (uO ▷ B.toOver).left ≫ (fst TO B.toOver).left = (fst UO B.toOver).left ≫ U.ι := by
      change ((uO ▷ B.toOver) ≫ fst TO B.toOver).left = (fst UO B.toOver ≫ uO).left
      rw [whiskerRight_fst]
    have hcomm_snd : (uO ▷ B.toOver).left ≫ (snd TO B.toOver).left = (snd UO B.toOver).left := by
      change ((uO ▷ B.toOver) ≫ snd TO B.toOver).left = (snd UO B.toOver).left
      rw [whiskerRight_snd]
    have hsq_big : IsPullback ((uO ▷ B.toOver).left ≫ (snd TO B.toOver).left)
        (fst UO B.toOver).left B.toOver.hom (U.ι ≫ TO.hom) := by
      have hw : U.ι ≫ TO.hom = UO.hom := uO.w
      rw [hcomm_snd, hw]; exact (isPullback_fst_tensor_over UO B.toOver).flip
    exact (IsPullback.of_right hsq_big hcomm_fst (isPullback_fst_tensor_over TO B.toOver).flip).flip
  have hpb_res := AlgebraicGeometry.isPullback_morphismRestrict (fst TO B.toOver).left U
  let eU : ((fst TO B.toOver).left ⁻¹ᵁ U).toScheme ≅ (UO ⊗ B.toOver).left :=
    IsPullback.isoIsPullback _ _ hpb_res hpb_UO
  have heU : eU.hom ≫ (uO ▷ B.toOver).left = ((fst TO B.toOver).left ⁻¹ᵁ U).ι :=
    IsPullback.isoIsPullback_hom_snd _ _ hpb_res hpb_UO
  exact ⟨(Scheme.Modules.pullbackCongr heU).symm.app M.obj ≪≫
    (Scheme.Modules.pullbackComp eU.hom (uO ▷ B.toOver).left).symm.app M.obj ≪≫
    (Scheme.Modules.pullback eU.hom).mapIso φU ≪≫ pullbackObjUnitIso eU.hom⟩

end Lib.HilbertModularForms.Geometry.Crystalline
