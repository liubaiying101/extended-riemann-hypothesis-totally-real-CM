module

public import Lib.AlgebraicGeometry.Neron.Existence.SpreadOutHelpers
public import TauCeti.AlgebraicGeometry.Neron.GroupLaw
import Lib.AlgebraicGeometry.Neron.Existence.SpreadOutModel
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Limits.GrpObj

/-!
# Spreading Out Néron Models to an Étale Neighbourhood

Spreads out a Néron model over `V^sh` (together with a finite family of `K`-group endomorphisms)
to a pointed étale neighbourhood `B : TauCeti.StrictHenselization.Neighbourhood V Ω`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry IsLocalRing TauCeti.AlgebraicGeometry.Neron
open scoped MonObj Obj

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

/-- Data of a Néron model over `V^sh` spread out to an étale neighbourhood `B` of `(V, Ω)`. -/
structure SpreadOutNeighbourhoodData (V K Ω K_sh : Type u) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
    [Field Ω] [Algebra V Ω] [IsLocalHom (algebraMap V Ω)] [Field K_sh] [Algebra V K_sh] [Algebra K K_sh]
    [IsScalarTower V K K_sh] [Algebra (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    [IsScalarTower V (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    [IsFractionRing (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    (A_K : Over (Spec (.of K))) [GrpObj A_K]
    (M : NeronModel (Spec.algebraMap (TauCeti.StrictHenselization.algebra V Ω) K_sh)
      ((Over.pullback (Spec.algebraMap K K_sh)).obj A_K)) {Idx : Type*} (φ : Idx → (A_K ⟶ A_K)) where
  B : TauCeti.StrictHenselization.Neighbourhood V Ω
  model : Over (Spec (.of B.obj.left))
  grp : GrpObj model
  smooth : Smooth model.hom
  isSeparated : IsSeparated model.hom
  quasiCompact : QuasiCompact model.hom
  shIso : (Over.pullback (Spec.map (CommRingCat.ofHom (TauCeti.StrictHenselization.stage V Ω B).toRingHom))).obj model ≅ M.model
  isMonHom_shIso : letI := grp; IsMonHom shIso.hom
  π : V
  irreducible_π : Irreducible π
  genericIso : (Over.pullback (Spec.algebraMap B.obj.left (Localization.Away (algebraMap V B.obj.left π)))).obj model ≅
    (Over.pullback (Spec.map (CommRingCat.ofHom (kToAway (K := K) B.obj.left irreducible_π)))).obj A_K
  isMonHom_genericIso : letI := grp; IsMonHom genericIso.hom
  map : Idx → (model ⟶ model)
  isMonHom_map : letI := grp; ∀ r, IsMonHom (map r)
  generic_map : ∀ r, (Over.pullback (Spec.algebraMap B.obj.left (Localization.Away (algebraMap V B.obj.left π)))).map (map r) ≫ genericIso.hom =
    genericIso.hom ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (kToAway (K := K) B.obj.left irreducible_π)))).map (φ r)

attribute [instance] SpreadOutNeighbourhoodData.grp SpreadOutNeighbourhoodData.smooth
  SpreadOutNeighbourhoodData.isSeparated SpreadOutNeighbourhoodData.quasiCompact

private def shStage {V Ω : Type u} [CommRing V] [CommRing Ω] [Algebra V Ω] (i : ShIndex V Ω) :
    Spec (.of (TauCeti.StrictHenselization.algebra V Ω)) ⟶ Spec (.of (shNeighbourhood i).obj.left) :=
  Spec.map (CommRingCat.ofHom (TauCeti.StrictHenselization.stage V Ω (shNeighbourhood i)).toRingHom)

private lemma shStage_w {V Ω : Type u} [CommRing V] [CommRing Ω] [Algebra V Ω]
    {i j : ShIndex V Ω} (g : j ⟶ i) : shStage j ≫ shMap g = shStage i :=
  (specStrictHenselizationCone V Ω).w g

private def shAwayStage {V Ω : Type u} [CommRing V] [CommRing Ω] [Algebra V Ω] (π : V) (i : ShIndex V Ω) :
    Spec (.of (Localization.Away (algebraMap V (TauCeti.StrictHenselization.algebra V Ω) π))) ⟶
      (specStrictHenselizationAwayDiagram V Ω π).obj i :=
  (specStrictHenselizationAwayCone V Ω π).π.app i

private lemma shAwayStage_w {V Ω : Type u} [CommRing V] [CommRing Ω] [Algebra V Ω]
    (π : V) {i j : ShIndex V Ω} (g : j ⟶ i) :
    shAwayStage π j ≫ (specStrictHenselizationAwayDiagram V Ω π).map g = shAwayStage π i :=
  (specStrictHenselizationAwayCone V Ω π).w g

private lemma shAwayStage_loc {V Ω : Type u} [CommRing V] [CommRing Ω] [Algebra V Ω]
    (π : V) (i : ShIndex V Ω) :
    shAwayStage π i ≫ shLoc (Ω := Ω) π i = shLocSh V Ω π ≫ shStage i :=
  sh_ca_loc π i

private lemma shAwayStage_toK {V K Ω : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K] [CommRing Ω] [Algebra V Ω]
    {π : V} (hπ : Irreducible π) (i : ShIndex V Ω) :
    shAwayStage π i ≫ shToK (Ω := Ω) K hπ i = shToKSh V K Ω hπ :=
  sh_ca_toK hπ i

private lemma sqIso_naturality {S₁ S₂ S₃ S₄ : Scheme.{u}} {a₁ : S₁ ⟶ S₂} {b₁ : S₂ ⟶ S₄}
    {a₂ : S₁ ⟶ S₃} {b₂ : S₃ ⟶ S₄} (h : a₁ ≫ b₁ = a₂ ≫ b₂) {W₁ W₂ : Over S₄} (f : W₁ ⟶ W₂) :
    (Over.pullback a₁).map ((Over.pullback b₁).map f) ≫ (sqIso h W₂).hom =
      (sqIso h W₁).hom ≫ (Over.pullback a₂).map ((Over.pullback b₂).map f) := by
  dsimp [sqIso]
  change (Over.pullback b₁ ⋙ Over.pullback a₁).map f ≫
      (Over.pullbackCompIsoOfEq h).hom.app W₂ ≫ (Over.pullbackCompIsoOfEq (rfl : a₂ ≫ b₂ = a₂ ≫ b₂)).inv.app W₂ =
    ((Over.pullbackCompIsoOfEq h).hom.app W₁ ≫ (Over.pullbackCompIsoOfEq (rfl : a₂ ≫ b₂ = a₂ ≫ b₂)).inv.app W₁) ≫
      (Over.pullback b₂ ⋙ Over.pullback a₂).map f
  rw [(Over.pullbackCompIsoOfEq h).hom.naturality_assoc,
    (Over.pullbackCompIsoOfEq (rfl : a₂ ≫ b₂ = a₂ ≫ b₂)).inv.naturality, Category.assoc]

private theorem exists_spreadOut_neighbourhood_of_lifts (V K Ω K_sh : Type u) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
    [Field Ω] [Algebra V Ω] [IsLocalHom (algebraMap V Ω)]
    [Field K_sh] [Algebra V K_sh] [Algebra K K_sh] [IsScalarTower V K K_sh]
    [Algebra (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    [IsScalarTower V (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    [IsFractionRing (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    (A_K : Over (Spec (.of K))) [GrpObj A_K] [Smooth A_K.hom] [IsSeparated A_K.hom] [QuasiCompact A_K.hom]
    (M : NeronModel (Spec.algebraMap (TauCeti.StrictHenselization.algebra V Ω) K_sh)
      ((Over.pullback (Spec.algebraMap K K_sh)).obj A_K))
    {Idx : Type*} [Finite Idx] (φ : Idx → (A_K ⟶ A_K)) {π : V} (hπ : Irreducible π)
    {j₂ : ShIndex V Ω} (Y₂ : Over (Spec (.of (shNeighbourhood j₂).obj.left))) [GrpObj Y₂]
    [Smooth Y₂.hom] [IsSeparated Y₂.hom] [QuasiCompact Y₂.hom]
    (e₂ : (Over.pullback (shStage (Ω := Ω) j₂)).obj Y₂ ≅ M.model) (he₂ : IsMonHom e₂.hom)
    (gen₂ : (Over.pullback (shLoc (Ω := Ω) π j₂)).obj Y₂ ≅ (Over.pullback (shToK (Ω := Ω) K hπ j₂)).obj A_K)
    (hgen₂ : IsMonHom gen₂.hom) (f₂ : Idx → (Y₂ ⟶ Y₂))
    (hf₂_mon_lim : ∀ r, IsMonHom ((Over.pullback (shStage (Ω := Ω) j₂)).map (f₂ r)))
    (hlr_lim : ∀ r,
      (Over.pullback (shAwayStage (Ω := Ω) π j₂)).map
        ((Over.pullback (shLoc (Ω := Ω) π j₂)).map (f₂ r) ≫ gen₂.hom) =
      (Over.pullback (shAwayStage (Ω := Ω) π j₂)).map
        (gen₂.hom ≫ (Over.pullback (shToK (Ω := Ω) K hπ j₂)).map (φ r))) :
    Nonempty (SpreadOutNeighbourhoodData V K Ω K_sh A_K M φ) := by
  let D := specStrictHenselizationDiagram V Ω; let c := specStrictHenselizationCone V Ω
  have hc : IsLimit c := (isLimit_specStrictHenselizationCone V Ω).some
  let Da := specStrictHenselizationAwayDiagram V Ω π; let ca := specStrictHenselizationAwayCone V Ω π
  have hca : IsLimit ca := (isLimit_specStrictHenselizationAwayCone V Ω π).some
  have (i : ShIndex V Ω) : CompactSpace (Da.obj i) := inferInstanceAs (CompactSpace (Spec _))
  have (i : ShIndex V Ω) : QuasiSeparatedSpace (Da.obj i) := inferInstanceAs (QuasiSeparatedSpace (Spec _))
  have {i j : ShIndex V Ω} (f : i ⟶ j) : IsAffineHom (Da.map f) := by
    dsimp [Da, specStrictHenselizationAwayDiagram]; infer_instance
  let Yη₂ := (Over.pullback (shLoc (Ω := Ω) π j₂)).obj Y₂
  let Aη₂ := (Over.pullback (shToK (Ω := Ω) K hπ j₂)).obj A_K
  have : QuasiCompact Yη₂.hom := by
    simpa only [Over.pullback_obj_hom] using inferInstanceAs (QuasiCompact (pullback.snd Y₂.hom (shLoc (Ω := Ω) π j₂)))
  have : Smooth Aη₂.hom := by
    simpa only [Over.pullback_obj_hom] using inferInstanceAs (Smooth (pullback.snd A_K.hom (shToK (Ω := Ω) K hπ j₂)))
  let lhs (r : Idx) : Yη₂ ⟶ Aη₂ := (Over.pullback (shLoc (Ω := Ω) π j₂)).map (f₂ r) ≫ gen₂.hom
  let rhs (r : Idx) : Yη₂ ⟶ Aη₂ := gen₂.hom ≫ (Over.pullback (shToK (Ω := Ω) K hπ j₂)).map (φ r)
  let R : Idx ⊕ Idx → ∀ {k}, (k ⟶ j₂) → Prop := Sum.elim
    (fun r {_} g ↦ IsMonHom ((Over.pullback (shMap g)).map (f₂ r)))
    (fun r {_} g ↦ (Over.pullback (Da.map g)).map (lhs r) = (Over.pullback (Da.map g)).map (rhs r))
  obtain ⟨j₃, g₃, hj₃⟩ := IsCofiltered.exists_forall_of_stable (R := R)
    (fun t {_ _ g} h hx ↦ by
      rcases t with r | r
      · have hcomp : shMap h ≫ shMap g = shMap (h ≫ g) := (D.map_comp h g).symm
        let C := (Over.pullbackCompIsoOfEq hcomp).app Y₂
        have heq : (Over.pullback (shMap (h ≫ g))).map (f₂ r) =
            C.inv ≫ (Over.pullback (shMap h)).map ((Over.pullback (shMap g)).map (f₂ r)) ≫ C.hom := by
          rw [← cancel_epi C.hom, Iso.hom_inv_id_assoc]
          exact ((Over.pullbackCompIsoOfEq hcomp).hom.naturality (f₂ r)).symm
        change IsMonHom ((Over.pullback (shMap (h ≫ g))).map (f₂ r)); rw [heq]
        exact isMonHom_comp' (isMonHom_pullbackCompIsoOfEq_inv hcomp Y₂)
          (isMonHom_comp' (isMonHom_overPullback_map (shMap h) hx)
            (isMonHom_pullbackCompIsoOfEq_hom hcomp Y₂))
      · exact Over.pullback_map_eq_map_of_comp_eq (Da.map_comp h g).symm hx)
    (fun t ↦ by
      rcases t with r | r
      · let Y₂' : Over (D.obj j₂) := Y₂
        let : MonObj Y₂' := ‹GrpObj Y₂›.toMonObj
        have : QuasiCompact Y₂'.hom := ‹QuasiCompact Y₂.hom›
        have : Smooth Y₂'.hom := ‹Smooth Y₂.hom›
        let f₂' : Y₂' ⟶ Y₂' := f₂ r
        have : IsMonHom ((Over.pullback (c.π.app j₂)).map f₂') := hf₂_mon_lim r
        exact hc.exists_isMonHom_overPullback_map f₂'
      · exact hca.exists_overPullback_map_eq_map (lhs r) (rhs r) (hlr_lim r))
  let Y₃ : Over (Spec (.of (shNeighbourhood j₃).obj.left)) := (Over.pullback (shMap g₃)).obj Y₂
  let f₃ (r : Idx) : Y₃ ⟶ Y₃ := (Over.pullback (shMap g₃)).map (f₂ r)
  have hsm₃ : Smooth Y₃.hom := by
    simpa only [Over.pullback_obj_hom] using inferInstanceAs (Smooth (pullback.snd Y₂.hom (shMap g₃)))
  have hsep₃ : IsSeparated Y₃.hom := by
    simpa only [Over.pullback_obj_hom] using inferInstanceAs (IsSeparated (pullback.snd Y₂.hom (shMap g₃)))
  have hqc₃ : QuasiCompact Y₃.hom := by
    simpa only [Over.pullback_obj_hom] using inferInstanceAs (QuasiCompact (pullback.snd Y₂.hom (shMap g₃)))
  let e₃ : (Over.pullback (shStage (Ω := Ω) j₃)).obj Y₃ ≅ M.model :=
    (Over.pullbackCompIsoOfEq (shStage_w g₃)).app Y₂ ≪≫ e₂
  have he₃ : IsMonHom e₃.hom := isMonHom_comp' (isMonHom_pullbackCompIsoOfEq_hom (shStage_w g₃) Y₂) he₂
  let gen₃ : (Over.pullback (shLoc (Ω := Ω) π j₃)).obj Y₃ ≅ (Over.pullback (shToK (Ω := Ω) K hπ j₃)).obj A_K :=
    sqIso (sh_da_loc (Ω := Ω) π g₃).symm Y₂ ≪≫ (Over.pullback (Da.map g₃)).mapIso gen₂ ≪≫
      (Over.pullbackCompIsoOfEq (sh_da_toK (Ω := Ω) hπ g₃)).app A_K
  have hgen₃ : IsMonHom gen₃.hom :=
    isMonHom_comp' (isMonHom_sqIso (sh_da_loc (Ω := Ω) π g₃).symm Y₂)
      (isMonHom_comp' (isMonHom_overPullback_map (Da.map g₃) hgen₂)
        (isMonHom_pullbackCompIsoOfEq_hom (sh_da_toK (Ω := Ω) hπ g₃) A_K))
  refine ⟨⟨shNeighbourhood j₃, Y₃, inferInstance, hsm₃, hsep₃, hqc₃, e₃, he₃, π, hπ, gen₃, hgen₃, f₃,
    fun r ↦ hj₃ (Sum.inl r), fun r ↦ ?_⟩⟩
  have hnat_f := sqIso_naturality (sh_da_loc (Ω := Ω) π g₃).symm (f₂ r)
  have hnat_φ : (Over.pullback (Da.map g₃)).map ((Over.pullback (shToK (Ω := Ω) K hπ j₂)).map (φ r)) ≫
      (Over.pullbackCompIsoOfEq (sh_da_toK (Ω := Ω) hπ g₃)).hom.app A_K =
      (Over.pullbackCompIsoOfEq (sh_da_toK (Ω := Ω) hπ g₃)).hom.app A_K ≫
        (Over.pullback (shToK (Ω := Ω) K hπ j₃)).map (φ r) :=
    (Over.pullbackCompIsoOfEq (sh_da_toK (Ω := Ω) hπ g₃)).hom.naturality (φ r)
  change (Over.pullback (shLoc (Ω := Ω) π j₃)).map (f₃ r) ≫
      (sqIso (sh_da_loc (Ω := Ω) π g₃).symm Y₂).hom ≫ (Over.pullback (Da.map g₃)).map gen₂.hom ≫
        (Over.pullbackCompIsoOfEq (sh_da_toK (Ω := Ω) hπ g₃)).hom.app A_K = _
  rw [← Category.assoc, hnat_f, Category.assoc, ← Category.assoc ((Over.pullback (Da.map g₃)).map _),
    ← Functor.map_comp, show (Over.pullback (shLoc (Ω := Ω) π j₂)).map (f₂ r) ≫ gen₂.hom = lhs r from rfl,
    hj₃ (Sum.inr r), Functor.map_comp, Category.assoc, hnat_φ]
  rfl

private theorem exists_spreadOut_neighbourhood_of_genericIso (V K Ω K_sh : Type u) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
    [Field Ω] [Algebra V Ω] [IsLocalHom (algebraMap V Ω)]
    [Field K_sh] [Algebra V K_sh] [Algebra K K_sh] [IsScalarTower V K K_sh]
    [Algebra (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    [IsScalarTower V (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    [IsFractionRing (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    (A_K : Over (Spec (.of K))) [GrpObj A_K] [Smooth A_K.hom] [IsSeparated A_K.hom] [QuasiCompact A_K.hom]
    (M : NeronModel (Spec.algebraMap (TauCeti.StrictHenselization.algebra V Ω) K_sh)
      ((Over.pullback (Spec.algebraMap K K_sh)).obj A_K))
    {Idx : Type*} [Finite Idx] (φ : Idx → (A_K ⟶ A_K)) (hφ : ∀ r, IsMonHom (φ r))
    {π : V} (hπ : Irreducible π) {j₁ : ShIndex V Ω}
    (Y₁ : Over (Spec (.of (shNeighbourhood j₁).obj.left))) [GrpObj Y₁]
    [Smooth Y₁.hom] [IsSeparated Y₁.hom] [QuasiCompact Y₁.hom]
    (e₁ : (Over.pullback (shStage (Ω := Ω) j₁)).obj Y₁ ≅ M.model) (he₁ : IsMonHom e₁.hom)
    (gen₁ : (Over.pullback (shLoc (Ω := Ω) π j₁)).obj Y₁ ≅ (Over.pullback (shToK (Ω := Ω) K hπ j₁)).obj A_K)
    (hgen₁ : IsMonHom gen₁.hom)
    (hsK_loc : (specKshIsoSpecAway V Ω K_sh hπ).hom ≫ shLocSh V Ω π =
      Spec.algebraMap (TauCeti.StrictHenselization.algebra V Ω) K_sh)
    (hsK_toK : (specKshIsoSpecAway V Ω K_sh hπ).hom ≫ shToKSh V K Ω hπ = Spec.algebraMap K K_sh)
    (hgen₁_Ksh :
      (Over.pullback (specKshIsoSpecAway V Ω K_sh hπ).hom).map
        ((Over.pullback (shAwayStage (Ω := Ω) π j₁)).map gen₁.hom ≫
          (Over.pullbackCompIsoOfEq (shAwayStage_toK (Ω := Ω) hπ j₁)).hom.app A_K) ≫
        (Over.pullbackCompIsoOfEq hsK_toK).hom.app A_K =
      (Over.pullback (specKshIsoSpecAway V Ω K_sh hπ).hom).map
        ((sqIso (shAwayStage_loc (Ω := Ω) π j₁) Y₁).hom ≫ (Over.pullback (shLocSh V Ω π)).map e₁.hom) ≫
        (Over.pullbackCompIsoOfEq hsK_loc).hom.app M.model ≫ M.genericIso.hom) :
    Nonempty (SpreadOutNeighbourhoodData V K Ω K_sh A_K M φ) := by
  let D := specStrictHenselizationDiagram V Ω; let c := specStrictHenselizationCone V Ω
  have hc : IsLimit c := (isLimit_specStrictHenselizationCone V Ω).some
  let Da := specStrictHenselizationAwayDiagram V Ω π
  let sKsh := specKshIsoSpecAway V Ω K_sh hπ
  let pY : (Over.pullback sKsh.hom).obj ((Over.pullback (shLocSh V Ω π)).obj M.model) ≅
      (Over.pullback (Spec.algebraMap (TauCeti.StrictHenselization.algebra V Ω) K_sh)).obj M.model :=
    (Over.pullbackCompIsoOfEq hsK_loc).app M.model
  let pA : (Over.pullback sKsh.hom).obj ((Over.pullback (shToKSh V K Ω hπ)).obj A_K) ≅
      (Over.pullback (Spec.algebraMap K K_sh)).obj A_K :=
    (Over.pullbackCompIsoOfEq hsK_toK).app A_K
  let : GrpObj M.model := NeronModel.grpObj M; let : MonObj M.model := (NeronModel.grpObj M).toMonObj
  let m_ext (r : Idx) := NeronModel.extendHom M M ((Over.pullback (Spec.algebraMap K K_sh)).map (φ r))
  let m_lim (r : Idx) := e₁.hom ≫ m_ext r ≫ e₁.inv
  let Y₁' : Over (D.obj j₁) := Y₁
  have : Smooth Y₁'.hom := ‹Smooth Y₁.hom›
  have : IsSeparated Y₁'.hom := ‹IsSeparated Y₁.hom›
  have : QuasiCompact Y₁'.hom := ‹QuasiCompact Y₁.hom›
  let m_lim' (r : Idx) : (Over.pullback (c.π.app j₁)).obj Y₁' ⟶ (Over.pullback (c.π.app j₁)).obj Y₁' := m_lim r
  obtain ⟨j₂, g₂, hf₂⟩ := IsCofiltered.exists_forall_of_stable
    (R := fun r {k} (g : k ⟶ j₁) ↦ c.LiftsAlong (m_lim' r) g)
    (fun _ _ _ _ h hx ↦ Cone.LiftsAlong.precomp h hx)
    (fun r ↦ hc.exists_overPullback_map_comp_eq (m_lim' r))
  let Y₂ : Over (Spec (.of (shNeighbourhood j₂).obj.left)) := (Over.pullback (shMap g₂)).obj Y₁
  let f₂ (r : Idx) : Y₂ ⟶ Y₂ := ((Cone.liftsAlong_iff _ _).mp (hf₂ r)).choose
  have hf₂_eq (r : Idx) : (Over.pullback (shStage (Ω := Ω) j₂)).map (f₂ r) ≫
      (Over.pullbackCompIsoOfEq (shStage_w g₂)).hom.app Y₁ =
      (Over.pullbackCompIsoOfEq (shStage_w g₂)).hom.app Y₁ ≫ m_lim r :=
    ((Cone.liftsAlong_iff _ _).mp (hf₂ r)).choose_spec
  have hsm₂ : Smooth Y₂.hom := by
    simpa only [Over.pullback_obj_hom] using inferInstanceAs (Smooth (pullback.snd Y₁.hom (shMap g₂)))
  have hsep₂ : IsSeparated Y₂.hom := by
    simpa only [Over.pullback_obj_hom] using inferInstanceAs (IsSeparated (pullback.snd Y₁.hom (shMap g₂)))
  have hqc₂ : QuasiCompact Y₂.hom := by
    simpa only [Over.pullback_obj_hom] using inferInstanceAs (QuasiCompact (pullback.snd Y₁.hom (shMap g₂)))
  have hf₂_mon_lim (r : Idx) : IsMonHom ((Over.pullback (shStage (Ω := Ω) j₂)).map (f₂ r)) := by
    have h_inv_e₁ : IsMonHom e₁.inv := by
      rw [IsIso.eq_inv_of_hom_inv_id e₁.hom_inv_id]; exact isMonHom_inv_of_isIso e₁.hom
    have hφr : IsMonHom (φ r) := hφ r
    have hm_ext : IsMonHom (m_ext r) :=
      NeronModel.isMonHom_extendHom M M ((Over.pullback (Spec.algebraMap K K_sh)).map (φ r))
    have hm_lim : IsMonHom (m_lim r) := isMonHom_comp' he₁ (isMonHom_comp' hm_ext h_inv_e₁)
    have heq : (Over.pullback (shStage (Ω := Ω) j₂)).map (f₂ r) =
        (Over.pullbackCompIsoOfEq (shStage_w g₂)).hom.app Y₁ ≫ m_lim r ≫
          (Over.pullbackCompIsoOfEq (shStage_w g₂)).inv.app Y₁ := by
      rw [← cancel_mono ((Over.pullbackCompIsoOfEq (shStage_w g₂)).hom.app Y₁), hf₂_eq,
        Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rw [heq]
    exact isMonHom_comp' (isMonHom_pullbackCompIsoOfEq_hom (shStage_w g₂) Y₁)
      (isMonHom_comp' hm_lim (isMonHom_pullbackCompIsoOfEq_inv (shStage_w g₂) Y₁))
  let e₂ : (Over.pullback (shStage (Ω := Ω) j₂)).obj Y₂ ≅ M.model :=
    (Over.pullbackCompIsoOfEq (shStage_w g₂)).app Y₁ ≪≫ e₁
  have he₂ : IsMonHom e₂.hom := isMonHom_comp' (isMonHom_pullbackCompIsoOfEq_hom (shStage_w g₂) Y₁) he₁
  let gen₂ : (Over.pullback (shLoc (Ω := Ω) π j₂)).obj Y₂ ≅ (Over.pullback (shToK (Ω := Ω) K hπ j₂)).obj A_K :=
    sqIso (sh_da_loc (Ω := Ω) π g₂).symm Y₁ ≪≫ (Over.pullback (Da.map g₂)).mapIso gen₁ ≪≫
      (Over.pullbackCompIsoOfEq (sh_da_toK (Ω := Ω) hπ g₂)).app A_K
  have hgen₂ : IsMonHom gen₂.hom :=
    isMonHom_comp' (isMonHom_sqIso (sh_da_loc (Ω := Ω) π g₂).symm Y₁)
      (isMonHom_comp' (isMonHom_overPullback_map (Da.map g₂) hgen₁)
        (isMonHom_pullbackCompIsoOfEq_hom (sh_da_toK (Ω := Ω) hπ g₂) A_K))
  have hgen₂_Ksh : (Over.pullback sKsh.hom).map ((Over.pullback (shAwayStage (Ω := Ω) π j₂)).map gen₂.hom ≫
      (Over.pullbackCompIsoOfEq (shAwayStage_toK (Ω := Ω) hπ j₂)).hom.app A_K) ≫ pA.hom =
      (Over.pullback sKsh.hom).map ((sqIso (shAwayStage_loc (Ω := Ω) π j₂) Y₂).hom ≫
        (Over.pullback (shLocSh V Ω π)).map e₂.hom) ≫ pY.hom ≫ M.genericIso.hom := by
    have hA : (Over.pullback (shAwayStage (Ω := Ω) π j₂)).map
        ((Over.pullbackCompIsoOfEq (sh_da_toK (Ω := Ω) hπ g₂)).hom.app A_K) ≫
        (Over.pullbackCompIsoOfEq (shAwayStage_toK (Ω := Ω) hπ j₂)).hom.app A_K =
        (Over.pullbackCompIsoOfEq (shAwayStage_w π g₂)).hom.app _ ≫
          (Over.pullbackCompIsoOfEq (shAwayStage_toK (Ω := Ω) hπ j₁)).hom.app A_K := by
      rw [Over.pullbackCompIsoOfEq_hom_app_eq (shAwayStage_w π g₂) (sh_da_toK (Ω := Ω) hπ g₂)
        (shAwayStage_toK (Ω := Ω) hπ j₁) (shAwayStage_toK (Ω := Ω) hπ j₂) A_K,
        ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
    have hY := sqIso_comp_pullback (shAwayStage_w π g₂) (sh_da_loc (Ω := Ω) π g₂).symm
      (shAwayStage_loc (Ω := Ω) π j₂) (shAwayStage_loc (Ω := Ω) π j₁) (shStage_w g₂) Y₁
    have hnat := (Over.pullbackCompIsoOfEq (shAwayStage_w π g₂)).hom.naturality gen₁.hom
    dsimp only [Functor.comp_map] at hnat
    have hlim : (Over.pullback (shAwayStage (Ω := Ω) π j₂)).map gen₂.hom ≫
        (Over.pullbackCompIsoOfEq (shAwayStage_toK (Ω := Ω) hπ j₂)).hom.app A_K =
        (Over.pullback (shAwayStage (Ω := Ω) π j₂)).map (sqIso (sh_da_loc (Ω := Ω) π g₂).symm Y₁).hom ≫
          (Over.pullbackCompIsoOfEq (shAwayStage_w π g₂)).hom.app _ ≫
          (Over.pullback (shAwayStage (Ω := Ω) π j₁)).map gen₁.hom ≫
            (Over.pullbackCompIsoOfEq (shAwayStage_toK (Ω := Ω) hπ j₁)).hom.app A_K := by
      change (Over.pullback (shAwayStage (Ω := Ω) π j₂)).map
        ((sqIso (sh_da_loc (Ω := Ω) π g₂).symm Y₁).hom ≫
          (Over.pullback (Da.map g₂)).map gen₁.hom ≫
            (Over.pullbackCompIsoOfEq (sh_da_toK (Ω := Ω) hπ g₂)).hom.app A_K) ≫ _ = _
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hA,
        ← Category.assoc _ ((Over.pullbackCompIsoOfEq (shAwayStage_w π g₂)).hom.app _), hnat, Category.assoc]
    rw [hlim, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
    dsimp only [sKsh, pA, pY, Iso.app_hom]
    rw [hgen₁_Ksh, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc,
      reassoc_of% hY, ← Functor.map_comp]; rfl
  have hlr_lim (r : Idx) :
      (Over.pullback (shAwayStage (Ω := Ω) π j₂)).map ((Over.pullback (shLoc (Ω := Ω) π j₂)).map (f₂ r) ≫ gen₂.hom) =
      (Over.pullback (shAwayStage (Ω := Ω) π j₂)).map (gen₂.hom ≫ (Over.pullback (shToK (Ω := Ω) K hπ j₂)).map (φ r)) := by
    apply overPullback_map_injective_of_isIso sKsh.hom
    let qA : (Over.pullback (shAwayStage (Ω := Ω) π j₂)).obj ((Over.pullback (shToK (Ω := Ω) K hπ j₂)).obj A_K) ≅
        (Over.pullback (shToKSh V K Ω hπ)).obj A_K := (Over.pullbackCompIsoOfEq (shAwayStage_toK (Ω := Ω) hπ j₂)).app A_K
    rw [← cancel_mono ((Over.pullback sKsh.hom).map qA.hom ≫ pA.hom)]
    have hf₂_e₂ : (Over.pullback (shStage (Ω := Ω) j₂)).map (f₂ r) ≫ e₂.hom = e₂.hom ≫ m_ext r := by
      change (Over.pullback (shStage (Ω := Ω) j₂)).map (f₂ r) ≫
        (Over.pullbackCompIsoOfEq (shStage_w g₂)).hom.app Y₁ ≫ e₁.hom = _
      rw [← Category.assoc, hf₂_eq, Category.assoc, show m_lim r = e₁.hom ≫ m_ext r ≫ e₁.inv from rfl,
        Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl
    have hnat_f := sqIso_naturality (shAwayStage_loc (Ω := Ω) π j₂) (f₂ r)
    have hnat_φ₁ : (Over.pullback (shAwayStage (Ω := Ω) π j₂)).map
        ((Over.pullback (shToK (Ω := Ω) K hπ j₂)).map (φ r)) ≫ qA.hom =
        qA.hom ≫ (Over.pullback (shToKSh V K Ω hπ)).map (φ r) :=
      (Over.pullbackCompIsoOfEq (shAwayStage_toK (Ω := Ω) hπ j₂)).hom.naturality (φ r)
    have hnat_φ₂ : (Over.pullback sKsh.hom).map ((Over.pullback (shToKSh V K Ω hπ)).map (φ r)) ≫ pA.hom =
        pA.hom ≫ (Over.pullback (Spec.algebraMap K K_sh)).map (φ r) :=
      (Over.pullbackCompIsoOfEq hsK_toK).hom.naturality (φ r)
    have hnat_m : (Over.pullback sKsh.hom).map ((Over.pullback (shLocSh V Ω π)).map (m_ext r)) ≫ pY.hom =
        pY.hom ≫ (Over.pullback (Spec.algebraMap (TauCeti.StrictHenselization.algebra V Ω) K_sh)).map (m_ext r) :=
      (Over.pullbackCompIsoOfEq hsK_loc).hom.naturality (m_ext r)
    have hR : (Over.pullback sKsh.hom).map ((Over.pullback (shAwayStage (Ω := Ω) π j₂)).map
        (gen₂.hom ≫ (Over.pullback (shToK (Ω := Ω) K hπ j₂)).map (φ r))) ≫
        (Over.pullback sKsh.hom).map qA.hom ≫ pA.hom =
        (Over.pullback sKsh.hom).map ((sqIso (shAwayStage_loc (Ω := Ω) π j₂) Y₂).hom ≫
          (Over.pullback (shLocSh V Ω π)).map e₂.hom) ≫ pY.hom ≫ M.genericIso.hom ≫
          (Over.pullback (Spec.algebraMap K K_sh)).map (φ r) := by
      rw [← Functor.map_comp_assoc, (Over.pullback (shAwayStage (Ω := Ω) π j₂)).map_comp, Category.assoc, hnat_φ₁,
        ← Category.assoc, Functor.map_comp, Category.assoc, hnat_φ₂, ← Category.assoc _ pA.hom]
      dsimp only [qA, Iso.app_hom]; rw [hgen₂_Ksh, Category.assoc, Category.assoc]
    have hL : (Over.pullback sKsh.hom).map ((Over.pullback (shAwayStage (Ω := Ω) π j₂)).map
        ((Over.pullback (shLoc (Ω := Ω) π j₂)).map (f₂ r) ≫ gen₂.hom)) ≫
        (Over.pullback sKsh.hom).map qA.hom ≫ pA.hom =
        (Over.pullback sKsh.hom).map ((sqIso (shAwayStage_loc (Ω := Ω) π j₂) Y₂).hom ≫
          (Over.pullback (shLocSh V Ω π)).map e₂.hom) ≫ pY.hom ≫
          (Over.pullback (Spec.algebraMap (TauCeti.StrictHenselization.algebra V Ω) K_sh)).map (m_ext r) ≫
          M.genericIso.hom := by
      rw [← Functor.map_comp_assoc, (Over.pullback (shAwayStage (Ω := Ω) π j₂)).map_comp, Category.assoc,
        Functor.map_comp, Category.assoc]
      dsimp only [qA, Iso.app_hom]
      rw [hgen₂_Ksh, ← Functor.map_comp_assoc (Over.pullback sKsh.hom), reassoc_of% hnat_f,
        ← Functor.map_comp (Over.pullback (shLocSh V Ω π)), hf₂_e₂,
        (Over.pullback (shLocSh V Ω π)).map_comp,
        ← Category.assoc (sqIso (shAwayStage_loc (Ω := Ω) π j₂) Y₂).hom, Functor.map_comp_assoc,
        reassoc_of% hnat_m]
    rw [hL, hR, NeronModel.map_extendHom]
  exact exists_spreadOut_neighbourhood_of_lifts V K Ω K_sh A_K M φ hπ Y₂ e₂ he₂ gen₂ hgen₂ f₂ hf₂_mon_lim hlr_lim

/-- Spread out a Néron model over `V^sh` together with a finite family of `K`-homomorphisms of `A_K`
to an étale neighbourhood `B : TauCeti.StrictHenselization.Neighbourhood V Ω`. -/
theorem exists_spreadOut_neighbourhood (V K Ω K_sh : Type u) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
    [Field Ω] [Algebra V Ω] [IsLocalHom (algebraMap V Ω)]
    [Field K_sh] [Algebra V K_sh] [Algebra K K_sh] [IsScalarTower V K K_sh]
    [Algebra (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    [IsScalarTower V (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    [IsFractionRing (TauCeti.StrictHenselization.algebra V Ω) K_sh]
    (A_K : Over (Spec (.of K))) [GrpObj A_K] [Smooth A_K.hom] [IsSeparated A_K.hom] [QuasiCompact A_K.hom]
    (M : NeronModel (Spec.algebraMap (TauCeti.StrictHenselization.algebra V Ω) K_sh)
      ((Over.pullback (Spec.algebraMap K K_sh)).obj A_K))
    {Idx : Type*} [Finite Idx] (φ : Idx → (A_K ⟶ A_K)) (hφ : ∀ r, IsMonHom (φ r)) :
    Nonempty (SpreadOutNeighbourhoodData V K Ω K_sh A_K M φ) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  obtain ⟨j₀, Y₀, _, e₀, hsm₀, hsep₀, hqc₀, he₀⟩ := exists_spreadOut_model V K Ω K_sh A_K M
  obtain ⟨j₁, g₁, gen₁, hgen₁, hgen₁_Ksh⟩ := exists_spreadOut_genericIso V K Ω K_sh A_K M hπ Y₀ e₀ he₀
  let Y₁ : Over (Spec (.of (shNeighbourhood j₁).obj.left)) := (Over.pullback (shMap g₁)).obj Y₀
  have hsm₁ : Smooth Y₁.hom := by simpa only [Over.pullback_obj_hom] using inferInstanceAs (Smooth (pullback.snd Y₀.hom (shMap g₁)))
  have hsep₁ : IsSeparated Y₁.hom := by simpa only [Over.pullback_obj_hom] using inferInstanceAs (IsSeparated (pullback.snd Y₀.hom (shMap g₁)))
  have hqc₁ : QuasiCompact Y₁.hom := by simpa only [Over.pullback_obj_hom] using inferInstanceAs (QuasiCompact (pullback.snd Y₀.hom (shMap g₁)))
  let e₁ : (Over.pullback (shStage (Ω := Ω) j₁)).obj Y₁ ≅ M.model :=
    (Over.pullbackCompIsoOfEq (shStage_w g₁)).app Y₀ ≪≫ e₀
  have he₁ : IsMonHom e₁.hom :=
    isMonHom_comp' (isMonHom_pullbackCompIsoOfEq_hom (shStage_w g₁) Y₀) he₀
  exact exists_spreadOut_neighbourhood_of_genericIso V K Ω K_sh A_K M φ hφ hπ Y₁ e₁ he₁ gen₁ hgen₁
    (specKshIsoSpecAway_hom_comp_specAlgebraMap V Ω K_sh hπ)
    (specKshIsoSpecAway_hom_comp_kToAway V Ω K_sh K hπ) hgen₁_Ksh

end Lib.AlgebraicGeometry.Neron.Existence
