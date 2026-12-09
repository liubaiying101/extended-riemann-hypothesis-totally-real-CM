module

public import Lib.AlgebraicGeometry.Neron.Existence.SpreadOutHelpers
public import TauCeti.AlgebraicGeometry.Neron.GroupLaw
import Lib.AlgebraicGeometry.Neron.Existence.LimitDescentSmooth
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Limits.GrpObj

/-!
# Spreading Out the Néron Model and Generic Isomorphism to an Étale Neighbourhood

Provides monoidal/limit helpers and descends the Néron model `M.model` (with `GrpObj`, `Smooth`,
`IsSeparated`, `QuasiCompact`) and its generic isomorphism `M.genericIso` to a pointed étale
neighbourhood `B : TauCeti.StrictHenselization.Neighbourhood V Ω`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry IsLocalRing TauCeti.AlgebraicGeometry.Neron
open scoped MonObj Obj
universe u
namespace Lib.AlgebraicGeometry.Neron.Existence
section Helpers
lemma isMonHom_comp' {C : Type*} [Category C] [MonoidalCategory C]
    {X Y Z : C} {mX : MonObj X} {mY : MonObj Y} {mZ : MonObj Z}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : @IsMonHom C _ _ X Y mX mY f) (hg : @IsMonHom C _ _ Y Z mY mZ g) :
    @IsMonHom C _ _ X Z mX mZ (f ≫ g) :=
  @instIsMonHomComp C _ _ X Y Z mX mY mZ f g hf hg

lemma isMonHom_overPullback_map {S₁ S₂ : Scheme.{u}} (s : S₁ ⟶ S₂) {X Y : Over S₂}
    {mX : MonObj X} {mY : MonObj Y} {f : X ⟶ Y} (hf : @IsMonHom _ _ _ X Y mX mY f) :
    let : MonObj X := mX; let : MonObj Y := mY
    IsMonHom ((Over.pullback s).map f) := by
  let : MonObj X := mX; let : MonObj Y := mY; let : IsMonHom f := hf; infer_instance

lemma isMonHom_inv_of_isIso {C : Type*} [Category C] [MonoidalCategory C]
    {X Y : C} [MonObj X] [MonObj Y] (f : X ⟶ Y) [IsIso f] [hf : IsMonHom f] : IsMonHom (inv f) where
  one_hom := by rw [← cancel_mono f, Category.assoc, IsIso.inv_hom_id, Category.comp_id, hf.one_hom]
  mul_hom := by
    have hmul : (inv f ⊗ₘ inv f) ≫ (f ⊗ₘ f) = 𝟙 _ := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, IsIso.inv_hom_id, MonoidalCategory.id_tensorHom_id]
    rw [← cancel_mono f, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc, hf.mul_hom,
      ← Category.assoc _ _ μ[Y], hmul, Category.id_comp]

lemma isMonHom_pullbackCompIsoOfEq_inv {S₁ S₂ S₃ : Scheme.{u}} {a : S₁ ⟶ S₂} {b : S₂ ⟶ S₃}
    {d : S₁ ⟶ S₃} (h : a ≫ b = d) (X : Over S₃) [MonObj X] :
    @IsMonHom (Over S₁) _ _ ((Over.pullback d).obj X) ((Over.pullback a).obj ((Over.pullback b).obj X))
      (Functor.monObjObj (F := Over.pullback d) X) (Functor.monObjObj (F := Over.pullback a) ((Over.pullback b).obj X))
      ((Over.pullbackCompIsoOfEq h).inv.app X) := by
  rw [IsIso.eq_inv_of_hom_inv_id ((Over.pullbackCompIsoOfEq h).hom_inv_id_app X)]
  exact @isMonHom_inv_of_isIso _ _ _ ((Over.pullback a).obj ((Over.pullback b).obj X)) ((Over.pullback d).obj X)
    (Functor.monObjObj (F := Over.pullback a) ((Over.pullback b).obj X)) (Functor.monObjObj (F := Over.pullback d) X)
    _ _ (isMonHom_pullbackCompIsoOfEq_hom h X)

lemma overPullback_map_injective_of_isIso {S₁ S₂ : Scheme.{u}} (s : S₁ ⟶ S₂) [IsIso s]
    {X Y : Over S₂} {u v : X ⟶ Y} (huv : (Over.pullback s).map u = (Over.pullback s).map v) : u = v := by
  let δ (W : Over S₂) := (Over.pullbackCompIsoOfEq (IsIso.inv_hom_id s)).app W ≪≫ Over.pullbackId.app W
  rw [← cancel_epi (δ X).hom]; dsimp only [δ]
  rw [← pullbackComp_id_naturality (inv s) s (IsIso.inv_hom_id s) u, ← pullbackComp_id_naturality (inv s) s (IsIso.inv_hom_id s) v, huv]

def sqIso {S₁ S₂ S₃ S₄ : Scheme.{u}} {a₁ : S₁ ⟶ S₂} {b₁ : S₂ ⟶ S₄} {a₂ : S₁ ⟶ S₃}
    {b₂ : S₃ ⟶ S₄} (h : a₁ ≫ b₁ = a₂ ≫ b₂) (W : Over S₄) :
    (Over.pullback a₁).obj ((Over.pullback b₁).obj W) ≅ (Over.pullback a₂).obj ((Over.pullback b₂).obj W) :=
  (Over.pullbackCompIsoOfEq h).app W ≪≫ ((Over.pullbackCompIsoOfEq (rfl : a₂ ≫ b₂ = a₂ ≫ b₂)).app W).symm

lemma isMonHom_sqIso {S₁ S₂ S₃ S₄ : Scheme.{u}} {a₁ : S₁ ⟶ S₂} {b₁ : S₂ ⟶ S₄} {a₂ : S₁ ⟶ S₃}
    {b₂ : S₃ ⟶ S₄} (h : a₁ ≫ b₁ = a₂ ≫ b₂) (W : Over S₄) [MonObj W] : IsMonHom (sqIso h W).hom := by
  let : MonObj ((Over.pullback (a₂ ≫ b₂)).obj W) := Functor.monObjObj (F := Over.pullback (a₂ ≫ b₂)) W
  have := isMonHom_pullbackCompIsoOfEq_hom h W; have := isMonHom_pullbackCompIsoOfEq_inv (rfl : a₂ ≫ b₂ = a₂ ≫ b₂) W
  dsimp [sqIso]; infer_instance

@[reassoc (attr := simp)]
lemma sqIso_hom_left_fst_fst {S₁ S₂ S₃ S₄ : Scheme.{u}} {a₁ : S₁ ⟶ S₂} {b₁ : S₂ ⟶ S₄}
    {a₂ : S₁ ⟶ S₃} {b₂ : S₃ ⟶ S₄} (h : a₁ ≫ b₁ = a₂ ≫ b₂) (W : Over S₄) :
    (sqIso h W).hom.left ≫ pullback.fst (pullback.snd W.hom b₂) a₂ ≫ pullback.fst W.hom b₂ =
      pullback.fst (pullback.snd W.hom b₁) a₁ ≫ pullback.fst W.hom b₁ := by
  dsimp [sqIso]
  have heq : ((Over.pullbackCompIsoOfEq (rfl : a₂ ≫ b₂ = a₂ ≫ b₂)).inv.app W).left ≫
      pullback.fst (pullback.snd W.hom b₂) a₂ ≫ pullback.fst W.hom b₂ = pullback.fst W.hom (a₂ ≫ b₂) := by
    rw [← Over.pullbackCompIsoOfEq_hom_app_left_fst (rfl : a₂ ≫ b₂ = a₂ ≫ b₂) W, ← Category.assoc, ← Over.comp_left, Iso.inv_hom_id_app]; simp
  rw [Category.assoc, heq, Over.pullbackCompIsoOfEq_hom_app_left_fst]

@[reassoc (attr := simp)]
lemma sqIso_hom_left_snd {S₁ S₂ S₃ S₄ : Scheme.{u}} {a₁ : S₁ ⟶ S₂} {b₁ : S₂ ⟶ S₄}
    {a₂ : S₁ ⟶ S₃} {b₂ : S₃ ⟶ S₄} (h : a₁ ≫ b₁ = a₂ ≫ b₂) (W : Over S₄) :
    (sqIso h W).hom.left ≫ pullback.snd (pullback.snd W.hom b₂) a₂ = pullback.snd (pullback.snd W.hom b₁) a₁ := by
  dsimp [sqIso]
  have heq : ((Over.pullbackCompIsoOfEq (rfl : a₂ ≫ b₂ = a₂ ≫ b₂)).inv.app W).left ≫
      pullback.snd (pullback.snd W.hom b₂) a₂ = pullback.snd W.hom (a₂ ≫ b₂) := by
    rw [← Over.pullbackCompIsoOfEq_hom_app_left_snd (rfl : a₂ ≫ b₂ = a₂ ≫ b₂) W, ← Category.assoc, ← Over.comp_left, Iso.inv_hom_id_app]; simp
  rw [Category.assoc, heq, Over.pullbackCompIsoOfEq_hom_app_left_snd]

lemma sqIso_comp_pullback {T₁ T₀ T_sh B₁ B₀ B_sh : Scheme.{u}}
    {p₁ : T₁ ⟶ T₀} {p₂ : T_sh ⟶ T₁} {p₀ : T_sh ⟶ T₀} (hp : p₂ ≫ p₁ = p₀)
    {l₁ : T₁ ⟶ B₁} {l₀ : T₀ ⟶ B₀} {l_sh : T_sh ⟶ B_sh} {m : B₁ ⟶ B₀} {s₁ : B_sh ⟶ B₁} {s₀ : B_sh ⟶ B₀}
    (hm : l₁ ≫ m = p₁ ≫ l₀) (hs₁ : p₂ ≫ l₁ = l_sh ≫ s₁) (hs₀ : p₀ ≫ l₀ = l_sh ≫ s₀) (hB : s₁ ≫ m = s₀) (Y : Over B₀) :
    (Over.pullback p₂).map (sqIso hm Y).hom ≫ (Over.pullbackCompIsoOfEq hp).hom.app ((Over.pullback l₀).obj Y) ≫ (sqIso hs₀ Y).hom =
      (sqIso hs₁ ((Over.pullback m).obj Y)).hom ≫ (Over.pullback l_sh).map ((Over.pullbackCompIsoOfEq hB).hom.app Y) := by
  have hp0s := Over.pullbackCompIsoOfEq_hom_app_left_snd hp ((Over.pullback l₀).obj Y)
  have hs1s := sqIso_hom_left_snd hs₁ ((Over.pullback m).obj Y)
  simp only [Over.pullback_obj_hom] at hp0s hs1s
  ext1; apply pullback.hom_ext
  · apply pullback.hom_ext
    · have hp0 := Over.pullbackCompIsoOfEq_hom_app_left_fst hp ((Over.pullback l₀).obj Y)
      have hs1 := sqIso_hom_left_fst_fst hs₁ ((Over.pullback m).obj Y)
      have hB0 := Over.pullbackCompIsoOfEq_hom_app_left_fst hB Y
      simp only [Over.pullback_obj_hom] at hp0 hs1
      simp only [Over.comp_left, Over.pullback_map_left, Category.assoc, Over.pullback_obj_hom]
      rw [sqIso_hom_left_fst_fst, reassoc_of% hp0, pullback.lift_fst_assoc, Category.assoc,
        sqIso_hom_left_fst_fst, pullback.lift_fst_assoc, Category.assoc, hB0, reassoc_of% hs1]
    · simp only [Over.comp_left, Over.pullback_map_left, Category.assoc, Over.pullback_obj_hom, pullback.condition]
      rw [sqIso_hom_left_snd_assoc, reassoc_of% hp0s, pullback.lift_snd_assoc, pullback.lift_snd_assoc, reassoc_of% hs1s]
  · simp only [Over.comp_left, Over.pullback_map_left, Category.assoc, Over.pullback_obj_hom]
    rw [sqIso_hom_left_snd, hp0s, pullback.lift_snd, pullback.lift_snd, hs1s]

private lemma exists_isMonHom_iso_overPullback {I : Type u} [Category.{u} I] [IsCofiltered I]
    {D : I ⥤ Scheme.{u}} [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)]
    [∀ i, QuasiSeparatedSpace (D.obj i)] {c : Cone D} (hc : IsLimit c) {i : I} {X Y : Over (D.obj i)}
    [MonObj X] [MonObj Y] [QuasiCompact X.hom] [QuasiSeparated X.hom] [LocallyOfFinitePresentation X.hom]
    [QuasiCompact Y.hom] [QuasiSeparated Y.hom] [LocallyOfFinitePresentation Y.hom]
    (α : (Over.pullback (c.π.app i)).obj X ≅ (Over.pullback (c.π.app i)).obj Y) (hα : IsMonHom α.hom) :
    ∃ (j : I) (g : j ⟶ i) (e : (Over.pullback (D.map g)).obj X ≅ (Over.pullback (D.map g)).obj Y),
      IsMonHom e.hom ∧ (Over.pullback (c.π.app j)).map e.hom ≫ (Over.pullbackCompIsoOfEq (c.w g)).hom.app Y =
        (Over.pullbackCompIsoOfEq (c.w g)).hom.app X ≫ α.hom := by
  let a := pullbackSymmetry (c.π.app i) X.hom ≪≫ (Over.forget _).mapIso α ≪≫ (pullbackSymmetry (c.π.app i) Y.hom).symm
  have ha : a.hom ≫ pullback.fst _ _ = pullback.fst _ _ := by
    dsimp [a]; simp only [Category.assoc, pullbackSymmetry_inv_comp_fst]
    rw [← pullbackSymmetry_hom_comp_snd]; exact congrArg ((pullbackSymmetry (c.π.app i) X.hom).hom ≫ ·) (Over.w α.hom)
  obtain ⟨j, t, e, he₁, he₂⟩ := hc.exists_iso_pullback_of_iso a ha
  let ej : (Over.pullback (D.map t)).obj X ≅ (Over.pullback (D.map t)).obj Y :=
    Over.isoMk (pullbackSymmetry X.hom (D.map t) ≪≫ e ≪≫ (pullbackSymmetry Y.hom (D.map t)).symm) (by simp [he₁])
  have hej_lim : (Over.pullback (c.π.app j)).map ej.hom ≫ (Over.pullbackCompIsoOfEq (c.w t)).hom.app Y =
      (Over.pullbackCompIsoOfEq (c.w t)).hom.app X ≫ α.hom := by
    ext1; apply pullback.hom_ext
    · have key : pullback.fst (pullback.snd X.hom (D.map t)) (c.π.app j) ≫ (pullbackSymmetry X.hom (D.map t)).hom =
          ((Over.pullbackCompIsoOfEq (c.w t)).hom.app X).left ≫ (pullbackSymmetry (c.π.app i) X.hom).inv ≫
            pullback.map (c.π.app i) X.hom (D.map t) X.hom (c.π.app j) (𝟙 _) (𝟙 _) (c.w t).symm (by simp) := by
        apply pullback.hom_ext <;> simp [pullback.condition]
      simp only [Over.pullback_map_left, Over.comp_left, Over.isoMk_hom_left, Iso.trans_hom, Iso.symm_hom,
        Category.assoc, Over.pullback_obj_hom, ej]
      rw [Over.pullbackCompIsoOfEq_hom_app_left_fst, ← Category.assoc (pullback.lift _ _ _), pullback.lift_fst,
        Category.assoc, Category.assoc, Category.assoc, reassoc_of% key, reassoc_of% he₂]; simp [a]
    · have hαw : α.hom.left ≫ pullback.snd Y.hom (c.π.app i) = pullback.snd X.hom (c.π.app i) := Over.w α.hom
      simp only [Over.pullback_map_left, Over.comp_left, Category.assoc, Over.pullback_obj_hom, ej]
      rw [Over.pullbackCompIsoOfEq_hom_app_left_snd, pullback.lift_snd, hαw, Over.pullbackCompIsoOfEq_hom_app_left_snd]
  have : QuasiCompact ((Over.pullback (D.map t)).obj X).hom := by
    simpa only [Over.pullback_obj_hom] using inferInstanceAs (QuasiCompact (pullback.snd X.hom (D.map t)))
  have : LocallyOfFiniteType ((Over.pullback (D.map t)).obj Y).hom := by
    simpa only [Over.pullback_obj_hom] using inferInstanceAs (LocallyOfFiniteType (pullback.snd Y.hom (D.map t)))
  have : IsMonHom ((Over.pullback (c.π.app j)).map ej.hom) := by
    have := isMonHom_pullbackCompIsoOfEq_hom (c.w t) X; have := isMonHom_pullbackCompIsoOfEq_inv (c.w t) Y
    have h_eq : (Over.pullback (c.π.app j)).map ej.hom =
        (Over.pullbackCompIsoOfEq (c.w t)).hom.app X ≫ α.hom ≫ (Over.pullbackCompIsoOfEq (c.w t)).inv.app Y := by
      rw [← Category.assoc ((Over.pullbackCompIsoOfEq (c.w t)).hom.app X), ← hej_lim, Category.assoc,
        Iso.hom_inv_id_app]; simp
    rw [h_eq]; infer_instance
  obtain ⟨k, h, hk⟩ := hc.exists_isMonHom_overPullback_map ej.hom
  let ek := ((Over.pullbackCompIsoOfEq (D.map_comp h t).symm).app X).symm ≪≫
    (Over.pullback (D.map h)).mapIso ej ≪≫ (Over.pullbackCompIsoOfEq (D.map_comp h t).symm).app Y
  have hek_mon : IsMonHom ek.hom := by
    have := isMonHom_pullbackCompIsoOfEq_hom (D.map_comp h t).symm Y
    have := isMonHom_pullbackCompIsoOfEq_inv (D.map_comp h t).symm X; dsimp [ek]; infer_instance
  refine ⟨k, h ≫ t, ek, hek_mon, ?_⟩
  have hcX := Over.pullbackCompIsoOfEq_hom_app_eq (c.w h) (D.map_comp h t).symm (c.w t) (c.w (h ≫ t)) X
  have hcY := Over.pullbackCompIsoOfEq_hom_app_eq (c.w h) (D.map_comp h t).symm (c.w t) (c.w (h ≫ t)) Y
  have hnat := (Over.pullbackCompIsoOfEq (c.w h)).hom.naturality ej.hom
  dsimp only [Functor.comp_map] at hnat; rw [hcX, hcY]; simp [ek, reassoc_of% hnat, hej_lim]

end Helpers
section DiagramMaps
variable {V Ω : Type u} [CommRing V] [CommRing Ω] [Algebra V Ω]

/-- The étale neighbourhood corresponding to index `i : ShIndex V Ω`. -/
abbrev shNeighbourhood (i : ShIndex V Ω) : TauCeti.StrictHenselization.Neighbourhood V Ω :=
  (equivSmallModel (TauCeti.StrictHenselization.Neighbourhood V Ω)).inverse.obj i.unop

/-- Transition map `Spec B_j ⟶ Spec B_i` with explicit `Spec (.of _)` endpoints. -/
def shMap {i j : ShIndex V Ω} (g : j ⟶ i) :
    Spec (.of (shNeighbourhood j).obj.left) ⟶ Spec (.of (shNeighbourhood i).obj.left) :=
  (specStrictHenselizationDiagram V Ω).map g

/-- Localization morphism `Da.obj i ⟶ Spec B_i`. -/
def shLoc (π : V) (i : ShIndex V Ω) :
    (specStrictHenselizationAwayDiagram V Ω π).obj i ⟶ Spec (.of (shNeighbourhood i).obj.left) :=
  Spec.algebraMap (shNeighbourhood i).obj.left (Localization.Away (algebraMap V (shNeighbourhood i).obj.left π))

/-- Localization morphism `Spec (V^sh[1/π]) ⟶ Spec V^sh`. -/
def shLocSh (V Ω : Type u) [CommRing V] [CommRing Ω] [Algebra V Ω] (π : V) :
    Spec (CommRingCat.of (Localization.Away (algebraMap V (TauCeti.StrictHenselization.algebra V Ω) π))) ⟶
      Spec (.of (TauCeti.StrictHenselization.algebra V Ω)) :=
  Spec.algebraMap _ _

/-- Generic-fibre map `Da.obj i ⟶ Spec K`. -/
def shToK (K : Type u) [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
    {π : V} (hπ : Irreducible π) (i : ShIndex V Ω) :
    (specStrictHenselizationAwayDiagram V Ω π).obj i ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (kToAway (K := K) (shNeighbourhood i).obj.left hπ))

/-- Generic-fibre map `Spec (V^sh[1/π]) ⟶ Spec K`. -/
def shToKSh (V K Ω : Type u) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K]
    [IsFractionRing V K] [CommRing Ω] [Algebra V Ω] {π : V} (hπ : Irreducible π) :
    Spec (CommRingCat.of (Localization.Away (algebraMap V (TauCeti.StrictHenselization.algebra V Ω) π))) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (kToAway (K := K) (TauCeti.StrictHenselization.algebra V Ω) hπ))

lemma sh_ca_loc (π : V) (i : ShIndex V Ω) :
    (specStrictHenselizationAwayCone V Ω π).π.app i ≫ shLoc (Ω := Ω) π i =
      shLocSh V Ω π ≫ Spec.map (CommRingCat.ofHom (TauCeti.StrictHenselization.stage V Ω (shNeighbourhood i)).toRingHom) := by
  dsimp [shLoc, shLocSh, shNeighbourhood, specStrictHenselizationAwayCone, specStrictHenselizationAwayDiagram]
  rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp, ← Spec.map_comp]; congr 1
  apply CommRingCat.hom_ext; ext x; simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]; exact IsLocalization.map_eq _ x

lemma sh_ca_toK {K : Type u} [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
    {π : V} (hπ : Irreducible π) (i : ShIndex V Ω) :
    (specStrictHenselizationAwayCone V Ω π).π.app i ≫ shToK (Ω := Ω) K hπ i = shToKSh V K Ω hπ := by
  dsimp [shToK, shToKSh, shNeighbourhood, specStrictHenselizationAwayCone, specStrictHenselizationAwayDiagram]
  rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; exact kToAway_natural _ hπ

lemma sh_da_loc (π : V) {i j : ShIndex V Ω} (g : j ⟶ i) :
    (specStrictHenselizationAwayDiagram V Ω π).map g ≫ shLoc (Ω := Ω) π i = shLoc (Ω := Ω) π j ≫ shMap g := by
  dsimp [shLoc, shMap, shNeighbourhood, specStrictHenselizationAwayDiagram, specStrictHenselizationDiagram]
  rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp, ← Spec.map_comp]; congr 1
  apply CommRingCat.hom_ext; ext x; simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]; exact IsLocalization.map_eq _ x

lemma sh_da_toK {K : Type u} [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
    {π : V} (hπ : Irreducible π) {i j : ShIndex V Ω} (g : j ⟶ i) :
    (specStrictHenselizationAwayDiagram V Ω π).map g ≫ shToK (Ω := Ω) K hπ i = shToK (Ω := Ω) K hπ j := by
  dsimp [shToK, shNeighbourhood, specStrictHenselizationAwayDiagram]
  rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; exact kToAway_natural _ hπ

end DiagramMaps
/-- Descend `M.model`, `GrpObj`, `Smooth`, `IsSeparated`, `QuasiCompact` to some étale stage `j₀`. -/
theorem exists_spreadOut_model (V K Ω K_sh : Type u) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
    [Field Ω] [Algebra V Ω] [IsLocalHom (algebraMap V Ω)]
    [Field K_sh] [Algebra V K_sh] [Algebra K K_sh] [IsScalarTower V K K_sh]
    [Algebra (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    [IsScalarTower V (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    [IsFractionRing (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    (A_K : Over (Spec (.of K))) [GrpObj A_K]
    (M : NeronModel (Spec.algebraMap (TauCeti.StrictHenselization.algebra V Ω) K_sh)
      ((Over.pullback (Spec.algebraMap K K_sh)).obj A_K)) :
    ∃ (j₀ : ShIndex V Ω) (Y₀ : Over (Spec (.of (shNeighbourhood j₀).obj.left))) (_ : GrpObj Y₀)
      (e₀ : (Over.pullback (Spec.map (CommRingCat.ofHom
        (TauCeti.StrictHenselization.stage V Ω (shNeighbourhood j₀)).toRingHom))).obj Y₀ ≅ M.model),
      Smooth Y₀.hom ∧ IsSeparated Y₀.hom ∧ QuasiCompact Y₀.hom ∧ IsMonHom e₀.hom := by
  let D := specStrictHenselizationDiagram V Ω; let c := specStrictHenselizationCone V Ω
  have hc : IsLimit c := (isLimit_specStrictHenselizationCone V Ω).some
  have (i : ShIndex V Ω) : IsAffine (D.obj i) := inferInstanceAs (IsAffine (Spec _))
  have : MorphismProperty.RespectsIso @Smooth := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.RespectsIso @IsSeparated := MorphismProperty.IsStableUnderBaseChange.respectsIso
  obtain ⟨i₀, Yi₀, _, ei₀, _, _, _, hei₀⟩ := @IsLimit.exists_grpObj_pullback_iso _ _ D c _ _ hc _ _
    (M.model : Over c.pt) (NeronModel.grpObj M) (inferInstance : LocallyOfFinitePresentation M.model.hom)
    M.quasiCompact (inferInstance : QuasiSeparated M.model.hom)
  have hIso : IsIso ei₀.hom.left := ((Over.forget _).mapIso ei₀).isIso_hom
  have : Smooth (pullback.snd Yi₀.hom (c.π.app i₀)) := by
    change Smooth ((Over.pullback (c.π.app i₀)).obj Yi₀).hom; rw [← Over.w ei₀.hom]
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @Smooth) ei₀.hom.left M.model.hom).mpr M.smooth
  have : IsSeparated (pullback.snd Yi₀.hom (c.π.app i₀)) := by
    change IsSeparated ((Over.pullback (c.π.app i₀)).obj Yi₀).hom; rw [← Over.w ei₀.hom]
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsSeparated) ei₀.hom.left M.model.hom).mpr M.isSeparated
  obtain ⟨i₁, u₁, hsm₁⟩ := exists_smooth_pullback_of_isLimit hc Yi₀.hom
  obtain ⟨i₂, u₂, hsep₂⟩ := exists_isSeparated_pullback_of_isLimit hc Yi₀.hom
  let j₀ := IsCofiltered.eq (IsCofiltered.minToLeft i₁ i₂ ≫ u₁) (IsCofiltered.minToRight i₁ i₂ ≫ u₂)
  let q := IsCofiltered.eqHom (IsCofiltered.minToLeft i₁ i₂ ≫ u₁) (IsCofiltered.minToRight i₁ i₂ ≫ u₂)
  have hq : q ≫ IsCofiltered.minToLeft i₁ i₂ ≫ u₁ = q ≫ IsCofiltered.minToRight i₁ i₂ ≫ u₂ := IsCofiltered.eq_condition _ _
  let u₀ : j₀ ⟶ i₀ := (q ≫ IsCofiltered.minToLeft i₁ i₂) ≫ u₁; let Y₀ := (Over.pullback (D.map u₀)).obj Yi₀
  have hsm₀ : Smooth Y₀.hom := by
    let iso₁ := (Over.pullbackCompIsoOfEq (D.map_comp (q ≫ IsCofiltered.minToLeft i₁ i₂) u₁).symm).app Yi₀
    have : IsIso iso₁.inv.left := ((Over.forget _).mapIso iso₁).isIso_inv
    have : Smooth ((Over.pullback (D.map u₁)).obj Yi₀).hom := by simpa only [Over.pullback_obj_hom] using hsm₁
    dsimp only [Y₀]; rw [← Over.w iso₁.inv]
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @Smooth) iso₁.inv.left _).mpr
      (by change Smooth (pullback.snd ((Over.pullback (D.map u₁)).obj Yi₀).hom _); infer_instance)
  have hsep₀ : IsSeparated Y₀.hom := by
    have hu₀ : (q ≫ IsCofiltered.minToRight i₁ i₂) ≫ u₂ = u₀ := by simp only [u₀, Category.assoc]; exact hq.symm
    let iso₂ := (Over.pullbackCompIsoOfEq (by rw [← D.map_comp, hu₀] : D.map (q ≫ IsCofiltered.minToRight i₁ i₂) ≫ D.map u₂ = D.map u₀)).app Yi₀
    have : IsIso iso₂.inv.left := ((Over.forget _).mapIso iso₂).isIso_inv
    have : IsSeparated ((Over.pullback (D.map u₂)).obj Yi₀).hom := by simpa only [Over.pullback_obj_hom] using hsep₂
    dsimp only [Y₀]; rw [← Over.w iso₂.inv]
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsSeparated) iso₂.inv.left _).mpr
      (by change IsSeparated (pullback.snd ((Over.pullback (D.map u₂)).obj Yi₀).hom _); infer_instance)
  have hqc₀ : QuasiCompact Y₀.hom := by simpa only [Over.pullback_obj_hom] using inferInstanceAs (QuasiCompact (pullback.snd Yi₀.hom (D.map u₀)))
  let instY₀ : GrpObj ((Over.pullback (D.map u₀)).obj Yi₀) := inferInstance
  let : @GrpObj (Over c.pt) _ _ M.model := NeronModel.grpObj M; let : @MonObj (Over c.pt) _ _ M.model := (NeronModel.grpObj M).toMonObj
  let e₀ : (Over.pullback (c.π.app j₀)).obj Y₀ ≅ M.model := (Over.pullbackCompIsoOfEq (c.w u₀)).app Yi₀ ≪≫ ei₀
  have he₀ : @IsMonHom (Over c.pt) _ _ _ _ _ _ e₀.hom := @instIsMonHomComp (Over c.pt) _ _ ((Over.pullback (c.π.app j₀)).obj Y₀)
    ((Over.pullback (c.π.app i₀)).obj Yi₀) M.model _ _ _ ((Over.pullbackCompIsoOfEq (c.w u₀)).hom.app Yi₀) ei₀.hom
    (isMonHom_pullbackCompIsoOfEq_hom (c.w u₀) Yi₀) hei₀
  exact ⟨j₀, Y₀, instY₀, e₀, hsm₀, hsep₀, hqc₀, he₀⟩

/-- Descend the generic isomorphism `M.genericIso` to a finer étale stage `j₁ ⟶ j₀`. -/
theorem exists_spreadOut_genericIso (V K Ω K_sh : Type u) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
    [Field Ω] [Algebra V Ω] [IsLocalHom (algebraMap V Ω)]
    [Field K_sh] [Algebra V K_sh] [Algebra K K_sh] [IsScalarTower V K K_sh]
    [Algebra (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    [IsScalarTower V (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    [IsFractionRing (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    (A_K : Over (Spec (.of K))) [GrpObj A_K] [Smooth A_K.hom] [IsSeparated A_K.hom] [QuasiCompact A_K.hom]
    (M : NeronModel (Spec.algebraMap (TauCeti.StrictHenselization.algebra V Ω) K_sh)
      ((Over.pullback (Spec.algebraMap K K_sh)).obj A_K))
    {π : V} (hπ : Irreducible π) {j₀ : ShIndex V Ω}
    (Y₀ : Over (Spec (.of (shNeighbourhood j₀).obj.left))) [GrpObj Y₀]
    [Smooth Y₀.hom] [IsSeparated Y₀.hom] [QuasiCompact Y₀.hom]
    (e₀ : (Over.pullback (Spec.map (CommRingCat.ofHom
      (TauCeti.StrictHenselization.stage V Ω (shNeighbourhood j₀)).toRingHom))).obj Y₀ ≅ M.model)
    (he₀ : IsMonHom e₀.hom) :
    let c := specStrictHenselizationCone V Ω
    let ca := specStrictHenselizationAwayCone V Ω π
    let sKsh := specKshIsoSpecAway V Ω K_sh hπ
    let hsK_loc := specKshIsoSpecAway_hom_comp_specAlgebraMap V Ω K_sh hπ
    let hsK_toK := specKshIsoSpecAway_hom_comp_kToAway V Ω K_sh K hπ
    ∃ (j₁ : ShIndex V Ω) (g₁ : j₁ ⟶ j₀)
      (gen₁ : (Over.pullback (shLoc (Ω := Ω) π j₁)).obj ((Over.pullback (shMap g₁)).obj Y₀) ≅
        (Over.pullback (shToK (Ω := Ω) K hπ j₁)).obj A_K),
      IsMonHom gen₁.hom ∧
      (Over.pullback sKsh.hom).map ((Over.pullback (ca.π.app j₁)).map gen₁.hom ≫
        (Over.pullbackCompIsoOfEq (sh_ca_toK (Ω := Ω) hπ j₁)).hom.app A_K) ≫
          (Over.pullbackCompIsoOfEq hsK_toK).hom.app A_K =
        (Over.pullback sKsh.hom).map ((sqIso (sh_ca_loc (Ω := Ω) π j₁) ((Over.pullback (shMap g₁)).obj Y₀)).hom ≫
          (Over.pullback (shLocSh V Ω π)).map ((Over.pullbackCompIsoOfEq (c.w g₁)).hom.app Y₀ ≫ e₀.hom)) ≫
            (Over.pullbackCompIsoOfEq hsK_loc).hom.app M.model ≫ M.genericIso.hom := by
  intro c ca sKsh hsK_loc hsK_toK
  let Da := specStrictHenselizationAwayDiagram V Ω π
  have hca : IsLimit ca := (isLimit_specStrictHenselizationAwayCone V Ω π).some
  have (i : ShIndex V Ω) : CompactSpace (Da.obj i) := inferInstanceAs (CompactSpace (Spec _)); have (i : ShIndex V Ω) : QuasiSeparatedSpace (Da.obj i) := inferInstanceAs (QuasiSeparatedSpace (Spec _))
  have {i j : ShIndex V Ω} (f : i ⟶ j) : IsAffineHom (Da.map f) := by dsimp [Da, specStrictHenselizationAwayDiagram]; infer_instance
  let loc_sh := shLocSh V Ω π; let toK_sh := shToKSh V K Ω hπ
  let : GrpObj M.model := NeronModel.grpObj M; let : MonObj M.model := (NeronModel.grpObj M).toMonObj
  let iso_Y₀ := sqIso (sh_ca_loc (Ω := Ω) π j₀) Y₀ ≪≫ (Over.pullback loc_sh).mapIso e₀
  let iso_A₀ : (Over.pullback (ca.π.app j₀)).obj ((Over.pullback (shToK (Ω := Ω) K hπ j₀)).obj A_K) ≅ (Over.pullback toK_sh).obj A_K :=
    (Over.pullbackCompIsoOfEq (sh_ca_toK (Ω := Ω) hπ j₀)).app A_K
  let pY : (Over.pullback sKsh.hom).obj ((Over.pullback loc_sh).obj M.model) ≅ (Over.pullback (Spec.algebraMap (TauCeti.StrictHenselization.algebra V Ω) K_sh)).obj M.model :=
    (Over.pullbackCompIsoOfEq hsK_loc).app M.model
  let pA : (Over.pullback sKsh.hom).obj ((Over.pullback toK_sh).obj A_K) ≅ (Over.pullback (Spec.algebraMap K K_sh)).obj A_K :=
    (Over.pullbackCompIsoOfEq hsK_toK).app A_K
  let α_Ksh := pY ≪≫ M.genericIso ≪≫ pA.symm
  have hα_Ksh : IsMonHom α_Ksh.hom :=
    isMonHom_comp' (isMonHom_pullbackCompIsoOfEq_hom hsK_loc M.model)
      (isMonHom_comp' (NeronModel.isMonHom_genericIso_hom M) (isMonHom_pullbackCompIsoOfEq_inv hsK_toK A_K))
  obtain ⟨γ_lim, hγ_lim, hγ_Ksh⟩ := isoOfOverPullbackIsIso sKsh.hom α_Ksh hα_Ksh
  let α_lim := iso_Y₀ ≪≫ γ_lim ≪≫ iso_A₀.symm
  have hα_lim : IsMonHom α_lim.hom :=
    isMonHom_comp' (isMonHom_comp' (isMonHom_sqIso (sh_ca_loc (Ω := Ω) π j₀) Y₀) (isMonHom_overPullback_map loc_sh he₀))
      (isMonHom_comp' hγ_lim (isMonHom_pullbackCompIsoOfEq_inv (sh_ca_toK (Ω := Ω) hπ j₀) A_K))
  let Yη₀ := (Over.pullback (shLoc (Ω := Ω) π j₀)).obj Y₀; let Aη₀ := (Over.pullback (shToK (Ω := Ω) K hπ j₀)).obj A_K
  have : QuasiCompact Yη₀.hom := by simpa only [Over.pullback_obj_hom] using inferInstanceAs (QuasiCompact (pullback.snd Y₀.hom _))
  have : IsSeparated Yη₀.hom := by simpa only [Over.pullback_obj_hom] using inferInstanceAs (IsSeparated (pullback.snd Y₀.hom _))
  have : Smooth Yη₀.hom := by simpa only [Over.pullback_obj_hom] using inferInstanceAs (Smooth (pullback.snd Y₀.hom _))
  have : QuasiCompact Aη₀.hom := by simpa only [Over.pullback_obj_hom] using inferInstanceAs (QuasiCompact (pullback.snd A_K.hom _))
  have : IsSeparated Aη₀.hom := by simpa only [Over.pullback_obj_hom] using inferInstanceAs (IsSeparated (pullback.snd A_K.hom _))
  have : Smooth Aη₀.hom := by simpa only [Over.pullback_obj_hom] using inferInstanceAs (Smooth (pullback.snd A_K.hom _))
  obtain ⟨j₁, g₁, eη₁, heη₁, hcompat₁⟩ := exists_isMonHom_iso_overPullback hca α_lim hα_lim
  let Y₁ := (Over.pullback (shMap g₁)).obj Y₀
  let e₁ : (Over.pullback (c.π.app j₁)).obj Y₁ ≅ M.model := (Over.pullbackCompIsoOfEq (c.w g₁)).app Y₀ ≪≫ e₀
  let gen₁ : (Over.pullback (shLoc (Ω := Ω) π j₁)).obj Y₁ ≅ (Over.pullback (shToK (Ω := Ω) K hπ j₁)).obj A_K :=
    sqIso (sh_da_loc (Ω := Ω) π g₁).symm Y₀ ≪≫ eη₁ ≪≫ (Over.pullbackCompIsoOfEq (sh_da_toK (Ω := Ω) hπ g₁)).app A_K
  have hgen₁ : IsMonHom gen₁.hom :=
    isMonHom_comp' (isMonHom_sqIso (sh_da_loc (Ω := Ω) π g₁).symm Y₀)
      (isMonHom_comp' heη₁ (isMonHom_pullbackCompIsoOfEq_hom (sh_da_toK (Ω := Ω) hπ g₁) A_K))
  refine ⟨j₁, g₁, gen₁, hgen₁, ?_⟩
  have huA : (Over.pullback (ca.π.app j₁)).map ((Over.pullbackCompIsoOfEq (sh_da_toK (Ω := Ω) hπ g₁)).hom.app A_K) ≫
      (Over.pullbackCompIsoOfEq (sh_ca_toK (Ω := Ω) hπ j₁)).hom.app A_K =
      (Over.pullbackCompIsoOfEq (ca.w g₁)).hom.app Aη₀ ≫ (Over.pullbackCompIsoOfEq (sh_ca_toK (Ω := Ω) hπ j₀)).hom.app A_K := by
    rw [Over.pullbackCompIsoOfEq_hom_app_eq (ca.w g₁) (sh_da_toK (Ω := Ω) hπ g₁) (sh_ca_toK (Ω := Ω) hπ j₀) (sh_ca_toK (Ω := Ω) hπ j₁) A_K,
      ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  have huY := sqIso_comp_pullback (ca.w g₁) (sh_da_loc (Ω := Ω) π g₁).symm (sh_ca_loc (Ω := Ω) π j₁) (sh_ca_loc (Ω := Ω) π j₀) (c.w g₁) Y₀
  have h_αlim : α_lim.hom ≫ (Over.pullbackCompIsoOfEq (sh_ca_toK (Ω := Ω) hπ j₀)).hom.app A_K =
      ((sqIso (sh_ca_loc (Ω := Ω) π j₀) Y₀).hom ≫ (Over.pullback loc_sh).map e₀.hom) ≫ γ_lim.hom :=
    (Category.assoc _ _ _).trans (congrArg (iso_Y₀.hom ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (γ_lim.hom ≫ ·) iso_A₀.inv_hom_id).trans (Category.comp_id _))))
  have hlim : (Over.pullback (ca.π.app j₁)).map gen₁.hom ≫ (Over.pullbackCompIsoOfEq (sh_ca_toK (Ω := Ω) hπ j₁)).hom.app A_K =
      ((sqIso (sh_ca_loc (Ω := Ω) π j₁) Y₁).hom ≫ (Over.pullback loc_sh).map e₁.hom) ≫ γ_lim.hom := by
    change (Over.pullback (ca.π.app j₁)).map ((sqIso (sh_da_loc (Ω := Ω) π g₁).symm Y₀).hom ≫ eη₁.hom ≫
      (Over.pullbackCompIsoOfEq (sh_da_toK (Ω := Ω) hπ g₁)).hom.app A_K) ≫ (Over.pullbackCompIsoOfEq (sh_ca_toK (Ω := Ω) hπ j₁)).hom.app A_K = _
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, huA,
      ← Category.assoc _ ((Over.pullbackCompIsoOfEq (ca.w g₁)).hom.app Aη₀), hcompat₁]
    let L₁ := (Over.pullback (ca.π.app j₁)).map (sqIso (sh_da_loc (Ω := Ω) π g₁).symm Y₀).hom; let L₂ := (Over.pullbackCompIsoOfEq (ca.w g₁)).hom.app Yη₀
    let S₁ := (sqIso (sh_ca_loc (Ω := Ω) π j₁) Y₁).hom; let P₀ := (Over.pullbackCompIsoOfEq (c.w g₁)).hom.app Y₀
    have h1 := (Category.assoc _ _ _).trans (congrArg (L₁ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (L₂ ≫ ·) h_αlim)))
    have h2 := (congrArg (L₁ ≫ ·) (congrArg (L₂ ≫ ·) (Category.assoc _ _ _))).trans
      ((reassoc_of% huY) ((Over.pullback loc_sh).map e₀.hom ≫ γ_lim.hom))
    have h3 : (S₁ ≫ (Over.pullback loc_sh).map P₀) ≫ ((Over.pullback loc_sh).map e₀.hom ≫ γ_lim.hom) =
        (S₁ ≫ (Over.pullback loc_sh).map (P₀ ≫ e₀.hom)) ≫ γ_lim.hom :=
      (Category.assoc _ _ _).trans ((congrArg (S₁ ≫ ·) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ γ_lim.hom) ((Over.pullback loc_sh).map_comp P₀ e₀.hom).symm))).trans (Category.assoc _ _ _).symm)
    exact h1.trans (h2.trans h3)
  have hfin : (Over.pullback sKsh.hom).map ((Over.pullback (ca.π.app j₁)).map gen₁.hom ≫ (Over.pullbackCompIsoOfEq (sh_ca_toK (Ω := Ω) hπ j₁)).hom.app A_K) =
      (Over.pullback sKsh.hom).map ((sqIso (sh_ca_loc (Ω := Ω) π j₁) Y₁).hom ≫ (Over.pullback loc_sh).map e₁.hom) ≫ (Over.pullback sKsh.hom).map γ_lim.hom :=
    (congrArg (Over.pullback sKsh.hom).map hlim).trans ((Over.pullback sKsh.hom).map_comp _ _)
  have h_α : α_Ksh.hom ≫ (Over.pullbackCompIsoOfEq hsK_toK).hom.app A_K = (Over.pullbackCompIsoOfEq hsK_loc).hom.app M.model ≫ M.genericIso.hom :=
    (Category.assoc _ _ _).trans (congrArg (pY.hom ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (M.genericIso.hom ≫ ·) pA.inv_hom_id).trans (Category.comp_id _))))
  have hrhs := (congrArg (· ≫ (Over.pullbackCompIsoOfEq hsK_toK).hom.app A_K) hγ_Ksh).trans h_α
  exact (congrArg (· ≫ (Over.pullbackCompIsoOfEq hsK_toK).hom.app A_K) hfin).trans ((Category.assoc _ _ _).trans
    (congrArg ((Over.pullback sKsh.hom).map ((sqIso (sh_ca_loc (Ω := Ω) π j₁) Y₁).hom ≫ (Over.pullback loc_sh).map e₁.hom) ≫ ·) hrhs))
end Lib.AlgebraicGeometry.Neron.Existence
