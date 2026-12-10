module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.StrictHenselization.Algebra
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Unramified.LocalRing
import TauCeti.RingTheory.DiscreteValuationRing.Etale
import TauCeti.RingTheory.Henselian.Etale
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.RingTheory.StrictHenselization.Etale
import TauCeti.RingTheory.StrictHenselization.Map

/-!
# Cofiltered Limit Cones and Henselian Finite-Étale Stages for Strict Henselization

Supplies the limit-cone and ring-theoretic foundations for spreading out Néron models from the
strict henselization `V^sh` of a DVR `V`:

1. `specStrictHenselizationDiagram`, `specStrictHenselizationCone`, and
   `isLimit_specStrictHenselizationCone`: identifies `Spec (V^sh)` as the cofiltered limit of
   `Spec B` over `(SmallModel (Neighbourhood V Ω))ᵒᵖ` (with affine transition maps and compact
   quasi-separated objects).
2. `specStrictHenselizationAwayDiagram`, `specStrictHenselizationAwayCone`, and
   `isLimit_specStrictHenselizationAwayCone`: identifies `Spec (V^sh[1/π])` (the generic fibre
   `Spec (Frac V^sh)`) as the cofiltered limit of `Spec (B[1/π])` over the same cofiltered index
   category.
3. `exists_finiteEtale_local_dvr_of_neighbourhood`: over a Henselian DVR `V` (e.g. a complete DVR),
   every pointed étale neighbourhood `B : Neighbourhood V Ω` admits a `V`-algebra homomorphism into
   a **finite étale local DVR** `V'` over `V` (preserving finiteness of the residue field) whose
   pointed strict henselization is `V'`-isomorphic to `V^sh`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

/-! ### 1. Cofiltered limit cone `Spec V^sh = lim Spec B` -/

section LimitCones

variable (V Ω : Type u) [CommRing V] [CommRing Ω] [Algebra V Ω]

/-- Index category for the cofiltered affine diagram of pointed étale neighbourhoods. -/
abbrev ShIndex : Type u :=
  (SmallModel (TauCeti.StrictHenselization.Neighbourhood V Ω))ᵒᵖ

/-- The cofiltered diagram `i ↦ Spec B_i` of pointed étale neighbourhoods of `(V, Ω)`. -/
def specStrictHenselizationDiagram : ShIndex V Ω ⥤ Scheme.{u} :=
  ((TauCeti.StrictHenselization.diagram V Ω ⋙ forget₂ (CommAlgCat.{u} V) CommRingCat.{u}).op) ⋙
    Scheme.Spec

/-- The canonical limit cone with apex `Spec (StrictHenselization.algebra V Ω)`. -/
def specStrictHenselizationCone : Cone (specStrictHenselizationDiagram V Ω) where
  pt := Spec (CommRingCat.of (TauCeti.StrictHenselization.algebra V Ω))
  π :=
    { app i := Spec.map (CommRingCat.ofHom
        (TauCeti.StrictHenselization.stage V Ω ((equivSmallModel _).inverse.obj i.unop)).toRingHom)
      naturality i j f := by
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
          specStrictHenselizationDiagram, Functor.comp_map, Functor.op_map]
        change Spec.map _ = Spec.map _ ≫ Spec.map _
        rw [← Spec.map_comp]
        congr 1
        ext x
        exact (TauCeti.StrictHenselization.stage_hom_apply V Ω
          ((equivSmallModel _).inverse.map f.unop) x).symm }

instance isCofiltered_shIndex : IsCofiltered (ShIndex V Ω) := by
  have : IsFiltered (SmallModel (TauCeti.StrictHenselization.Neighbourhood V Ω)) :=
    IsFiltered.of_equivalence (equivSmallModel _)
  exact inferInstance

instance isAffineHom_specStrictHenselizationDiagram_map {i j : ShIndex V Ω} (f : i ⟶ j) :
    IsAffineHom ((specStrictHenselizationDiagram V Ω).map f) := by
  dsimp [specStrictHenselizationDiagram]; infer_instance

instance compactSpace_specStrictHenselizationDiagram_obj (i : ShIndex V Ω) :
    CompactSpace ((specStrictHenselizationDiagram V Ω).obj i) :=
  inferInstanceAs (CompactSpace (Spec _))

instance quasiSeparatedSpace_specStrictHenselizationDiagram_obj (i : ShIndex V Ω) :
    QuasiSeparatedSpace ((specStrictHenselizationDiagram V Ω).obj i) :=
  inferInstanceAs (QuasiSeparatedSpace (Spec _))

open TauCeti.StrictHenselization in
private noncomputable abbrev algebraForgetCocone :
    Cocone (diagram V Ω ⋙ forget₂ (CommAlgCat.{u} V) CommRingCat.{u}) where
  pt := CommRingCat.of (algebra V Ω)
  ι := { app i := CommRingCat.ofHom (stage V Ω ((equivSmallModel _).inverse.obj i)).toRingHom
         naturality {i _} f := by
           dsimp; rw [Category.comp_id]
           exact CommRingCat.hom_ext <| RingHom.ext fun x ↦
             stage_hom_apply V Ω ((equivSmallModel _).inverse.map f) x }

open TauCeti.StrictHenselization in
private noncomputable def isColimit_algebraForgetCocone : IsColimit (algebraForgetCocone V Ω) := by
  have : IsFiltered (SmallModel (Neighbourhood V Ω)) := IsFiltered.of_equivalence (equivSmallModel _)
  let e := algebraIsoColimitDiagram V Ω
  exact IsColimit.ofIsoColimit
    (isColimitOfPreserves (forget₂ (CommAlgCat.{u} V) CommRingCat.{u}) (colimit.isColimit (diagram V Ω)))
    (Cocone.ext
      { hom := CommRingCat.ofHom e.inv.hom.toRingHom, inv := CommRingCat.ofHom e.hom.hom.toRingHom
        hom_inv_id := CommRingCat.hom_ext <| RingHom.ext fun _ ↦ DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom e.inv_hom_id) _
        inv_hom_id := CommRingCat.hom_ext <| RingHom.ext fun _ ↦ DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom e.hom_inv_id) _ } fun i ↦
      CommRingCat.hom_ext <| RingHom.ext fun _ ↦ DFunLike.congr_fun (algebraIsoColimitDiagram_inv_comp_ι V Ω i) _)

/-- `Spec (StrictHenselization.algebra V Ω)` is the cofiltered limit of `Spec B` over pointed
étale neighbourhoods. -/
theorem isLimit_specStrictHenselizationCone :
    Nonempty (IsLimit (specStrictHenselizationCone V Ω)) :=
  ⟨IsLimit.ofIsoLimit (isLimitOfPreserves Scheme.Spec (isColimit_algebraForgetCocone V Ω).op)
    (Cone.ext (Iso.refl _) fun i ↦ by dsimp [specStrictHenselizationCone, algebraForgetCocone]; simp)⟩

/-! ### 2. Localized limit cone `Spec (V^sh[1/π]) = lim Spec (B[1/π])` -/

/-- Ring homomorphism `A[1/π] →+* B[1/π]` induced by an `R`-algebra map `A →ₐ[R] B`. -/
def awayMapOfAlgHom {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (π : R) :
    Localization.Away (algebraMap R A π) →+* Localization.Away (algebraMap R B π) :=
  IsLocalization.map (M := Submonoid.powers (algebraMap R A π))
    (T := Submonoid.powers (algebraMap R B π)) (Localization.Away (algebraMap R B π)) f.toRingHom
    (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp [map_pow, f.commutes]⟩)

/-- The localized cofiltered diagram `i ↦ Spec (Localization.Away (π : B_i))`. -/
def specStrictHenselizationAwayDiagram (π : V) : ShIndex V Ω ⥤ Scheme.{u} where
  obj i := Spec (CommRingCat.of (Localization.Away
    (algebraMap V ((equivSmallModel _).inverse.obj i.unop).obj.left π)))
  map {i j} f := Spec.map (CommRingCat.ofHom
    (awayMapOfAlgHom ((equivSmallModel _).inverse.map f.unop).hom.left.hom π))
  map_id i := by
    rw [← Spec.map_id]; congr 1
    exact CommRingCat.hom_ext <| IsLocalization.ringHom_ext
      (.powers (algebraMap V ((equivSmallModel _).inverse.obj i.unop).obj.left π)) <|
      RingHom.ext fun _ ↦ by simp [awayMapOfAlgHom]
  map_comp {i j k} f g := by
    rw [← Spec.map_comp]; congr 1
    exact CommRingCat.hom_ext <| IsLocalization.ringHom_ext
      (.powers (algebraMap V ((equivSmallModel _).inverse.obj k.unop).obj.left π)) <|
      RingHom.ext fun _ ↦ by simp [awayMapOfAlgHom]

/-- The canonical limit cone with apex `Spec (Localization.Away (π : V^sh))`. -/
def specStrictHenselizationAwayCone (π : V) :
    Cone (specStrictHenselizationAwayDiagram V Ω π) where
  pt := Spec (CommRingCat.of (Localization.Away
    (algebraMap V (TauCeti.StrictHenselization.algebra V Ω) π)))
  π :=
    { app i := Spec.map (CommRingCat.ofHom
        (awayMapOfAlgHom
          (TauCeti.StrictHenselization.stage V Ω ((equivSmallModel _).inverse.obj i.unop)) π))
      naturality i j f := by
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map,
          specStrictHenselizationAwayDiagram]
        rw [Category.id_comp, ← Spec.map_comp]; congr 1
        apply CommRingCat.hom_ext
        apply IsLocalization.ringHom_ext
          (.powers (algebraMap V ((equivSmallModel _).inverse.obj j.unop).obj.left π))
        ext x
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
          awayMapOfAlgHom, IsLocalization.map_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact congrArg (algebraMap (TauCeti.StrictHenselization.algebra V Ω)
          (Localization.Away (algebraMap V (TauCeti.StrictHenselization.algebra V Ω) π)))
          (TauCeti.StrictHenselization.stage_hom_apply V Ω
            ((equivSmallModel _).inverse.map f.unop) x).symm }

private theorem awayMapOfAlgHom_apply {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (π : R) (a : A) :
    awayMapOfAlgHom f π (algebraMap A _ a) = algebraMap B _ (f a) := IsLocalization.map_eq _ a

open TauCeti.StrictHenselization in
private noncomputable abbrev awayRingDiagram (π : V) :
    SmallModel (Neighbourhood V Ω) ⥤ CommRingCat.{u} where
  obj i := CommRingCat.of (Localization.Away (algebraMap V ((equivSmallModel _).inverse.obj i).obj.left π))
  map f := CommRingCat.ofHom (awayMapOfAlgHom ((equivSmallModel _).inverse.map f).hom.left.hom π)
  map_id i := CommRingCat.hom_ext <| IsLocalization.ringHom_ext
    (.powers (algebraMap V ((equivSmallModel _).inverse.obj i).obj.left π)) <| RingHom.ext fun _ ↦ by simp [awayMapOfAlgHom_apply]
  map_comp {i _ _} _ _ := CommRingCat.hom_ext <| IsLocalization.ringHom_ext
    (.powers (algebraMap V ((equivSmallModel _).inverse.obj i).obj.left π)) <| RingHom.ext fun _ ↦ by simp [awayMapOfAlgHom_apply]

open TauCeti.StrictHenselization in
private noncomputable abbrev awayRingCocone (π : V) : Cocone (awayRingDiagram V Ω π) where
  pt := CommRingCat.of (Localization.Away (algebraMap V (algebra V Ω) π))
  ι := { app i := CommRingCat.ofHom (awayMapOfAlgHom (stage V Ω ((equivSmallModel _).inverse.obj i)) π)
         naturality {i _} _ := by
           dsimp; rw [Category.comp_id]
           exact CommRingCat.hom_ext <| IsLocalization.ringHom_ext
             (.powers (algebraMap V ((equivSmallModel _).inverse.obj i).obj.left π)) <| RingHom.ext fun _ ↦ by simp [awayMapOfAlgHom_apply] }

open TauCeti.StrictHenselization in
private noncomputable def isColimit_awayRingCocone (π : V) : IsColimit (awayRingCocone V Ω π) := by
  let hc := isColimit_algebraForgetCocone V Ω
  let toLoc (i : SmallModel (Neighbourhood V Ω)) := algebraMap ((equivSmallModel _).inverse.obj i).obj.left
    (Localization.Away (algebraMap V ((equivSmallModel _).inverse.obj i).obj.left π))
  let baseCocone (s : Cocone (awayRingDiagram V Ω π)) :
      Cocone (diagram V Ω ⋙ forget₂ (CommAlgCat.{u} V) CommRingCat.{u}) :=
    { pt := s.pt
      ι := { app i := CommRingCat.ofHom ((s.ι.app i).hom.comp (toLoc i))
             naturality {i _} f := by
               dsimp; rw [Category.comp_id]; exact CommRingCat.hom_ext <| RingHom.ext fun x ↦ by
                 simpa [awayRingDiagram, toLoc, awayMapOfAlgHom_apply] using ConcreteCategory.congr_hom (s.ι.naturality f) (toLoc i x) } }
  refine
    { desc s :=
        let i₀ := (IsFiltered.of_equivalence (equivSmallModel (Neighbourhood V Ω))).nonempty.some
        let π₀ := algebraMap V ((equivSmallModel _).inverse.obj i₀).obj.left π
        have hgπ : IsUnit ((hc.desc (baseCocone s)).hom (algebraMap V (algebra V Ω) π)) := by
          have h0 : (hc.desc (baseCocone s)).hom (stage V Ω ((equivSmallModel _).inverse.obj i₀) π₀) =
              (s.ι.app i₀).hom (toLoc i₀ π₀) := ConcreteCategory.congr_hom (hc.fac (baseCocone s) i₀) π₀
          rw [AlgHom.commutes] at h0; rw [h0]
          exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away π₀) π₀).map (s.ι.app i₀).hom
        CommRingCat.ofHom (IsLocalization.Away.lift (algebraMap V (algebra V Ω) π) hgπ)
      fac s i := CommRingCat.hom_ext <| IsLocalization.ringHom_ext
        (.powers (algebraMap V ((equivSmallModel _).inverse.obj i).obj.left π)) <| RingHom.ext fun x ↦ by
          have h0 : (hc.desc (baseCocone s)).hom (stage V Ω ((equivSmallModel _).inverse.obj i) x) =
              (s.ι.app i).hom (toLoc i x) := ConcreteCategory.congr_hom (hc.fac (baseCocone s) i) x
          dsimp [awayRingCocone]; rw [awayMapOfAlgHom_apply, IsLocalization.Away.lift_eq, ← h0]
      uniq s m hm := CommRingCat.hom_ext <| IsLocalization.ringHom_ext
        (.powers (algebraMap V (algebra V Ω) π)) <| RingHom.ext fun x ↦ by
        let toSh := algebraMap (algebra V Ω) (Localization.Away (algebraMap V (algebra V Ω) π))
        let g₁ : CommRingCat.of (algebra V Ω) ⟶ s.pt := CommRingCat.ofHom (m.hom.comp toSh)
        have hg₁ : ∀ i, (algebraForgetCocone V Ω).ι.app i ≫ g₁ = (baseCocone s).ι.app i := fun i ↦ by
          dsimp [algebraForgetCocone, baseCocone, g₁, toSh]
          refine CommRingCat.hom_ext <| RingHom.ext fun y ↦ ?_
          simpa [awayRingCocone, awayMapOfAlgHom_apply, toLoc] using
            ConcreteCategory.congr_hom (hm i) (toLoc i y)
        simpa [g₁, toSh, IsLocalization.Away.lift_eq] using ConcreteCategory.congr_hom (hc.uniq (baseCocone s) g₁ hg₁) x }

/-- `Spec (V^sh[1/π])` is the cofiltered limit of `Spec (B[1/π])`. -/
theorem isLimit_specStrictHenselizationAwayCone (π : V) :
    Nonempty (IsLimit (specStrictHenselizationAwayCone V Ω π)) := by
  let α : (awayRingDiagram V Ω π).op ⋙ Scheme.Spec ≅ specStrictHenselizationAwayDiagram V Ω π :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by dsimp [awayRingDiagram, specStrictHenselizationAwayDiagram]; simp
  exact ⟨(IsLimit.equivOfNatIsoOfIso α _ _ (Cone.ext (Iso.refl _) fun _ ↦ by
    dsimp [α, specStrictHenselizationAwayCone, awayRingCocone]; simp)) (isLimitOfPreserves Scheme.Spec (isColimit_awayRingCocone V Ω π).op)⟩

end LimitCones

/-! ### 3. Henselian finite-étale local DVR refinement of an étale neighbourhood -/

section HenselianFiniteEtale

variable (V Ω : Type u) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [HenselianLocalRing V] [Field Ω] [IsAlgClosed Ω] [Algebra V Ω] [IsLocalHom (algebraMap V Ω)]

open TauCeti.StrictHenselization in
private theorem strictHenselization_algEquiv_of_local {V V' Ω : Type u} [CommRing V] [CommRing V']
    [CommRing Ω] [Algebra V Ω] [Algebra V V'] [Algebra.Etale V V'] (ψ : V' →ₐ[V] algebra V Ω) :
    letI : Algebra V' Ω := (toTarget V Ω).toRingHom.comp ψ.toRingHom |>.toAlgebra
    letI : Algebra V' (algebra V Ω) := ψ.toRingHom.toAlgebra
    Nonempty (algebra V' Ω ≃ₐ[V'] algebra V Ω) := by
  let : Algebra V' Ω := (toTarget V Ω).toRingHom.comp ψ.toRingHom |>.toAlgebra
  let : Algebra V' (algebra V Ω) := ψ.toRingHom.toAlgebra
  have : IsScalarTower V V' Ω := .of_algebraMap_eq fun r ↦ by change algebraMap V Ω r = toTarget V Ω (ψ (algebraMap V V' r)); rw [ψ.commutes, AlgHom.commutes]
  have : IsScalarTower V V' (algebra V Ω) := .of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  let : Algebra V (algebra V' Ω) := ((algebraMap V' (algebra V' Ω)).comp (algebraMap V V')).toAlgebra
  have : IsScalarTower V V' (algebra V' Ω) := .of_algebraMap_eq' rfl
  let m₁₀ := map (algebraMap V V') (RingHom.id Ω) (by ext r; simp [IsScalarTower.algebraMap_apply V V' Ω])
  let f₁ : V' →ₐ[V] algebra V' Ω :=
    { toRingHom := m₁₀.comp ψ.toRingHom
      commutes' := fun r ↦ by change m₁₀ (ψ (algebraMap V V' r)) = _; dsimp [m₁₀]; rw [ψ.commutes, map_algebraMap]; rfl }
  have hm₁ : f₁ = IsScalarTower.toAlgHom V V' (algebra V' Ω) :=
    TauCeti.Algebra.FormallyUnramified.ext_of_quotient_eq V V' _ (ker_toTarget_le_jacobson V' Ω) <| by
      ext x; apply Ideal.Quotient.eq.mpr; apply RingHom.mem_ker.mpr; rw [map_sub, sub_eq_zero]; simp [f₁, m₁₀, RingHom.algebraMap_toAlgebra]
  let m₁ : algebra V Ω →ₐ[V'] algebra V' Ω := { m₁₀ with commutes' := DFunLike.congr_fun hm₁ }
  let algV (C : Neighbourhood V' Ω) : Algebra V C.obj.left := ((algebraMap V' C.obj.left).comp (algebraMap V V')).toAlgebra
  let toV (C : Neighbourhood V' Ω) : Neighbourhood V Ω :=
    let := algV C; have : IsScalarTower V V' C.obj.left := .of_algebraMap_eq' rfl
    have : Algebra.Etale V C.obj.left := Algebra.Etale.comp V V' C.obj.left; Neighbourhood.mk' C.obj.left (C.point.restrictScalars V)
  let stageMap (C : Neighbourhood V' Ω) : C.obj.left →ₐ[V'] algebra V Ω :=
    let := algV C; have : IsScalarTower V V' C.obj.left := .of_algebraMap_eq' rfl; let g := stage V Ω (toV C)
    have hcomp : g.comp (IsScalarTower.toAlgHom V V' C.obj.left) = ψ := toTarget_comp_injective V Ω V' (by
      ext y; have hy := toTarget_stage_apply V Ω (toV C) (algebraMap V' C.obj.left y)
      change toTarget V Ω (g (algebraMap V' C.obj.left y)) = toTarget V Ω (ψ y)
      rw [show g = stage V Ω (toV C) from rfl, hy]; dsimp [toV]; rw [Neighbourhood.point_mk']; exact C.point.commutes y)
    { toRingHom := g.toRingHom, commutes' := DFunLike.congr_fun hcomp }
  let m₂ := descOfCompatible V' Ω stageMap fun {C D} f ↦ by
    let := algV C; let := algV D; have : IsScalarTower V V' C.obj.left := .of_algebraMap_eq' rfl
    have : IsScalarTower V V' D.obj.left := .of_algebraMap_eq' rfl
    let f_V : toV C ⟶ toV D := Neighbourhood.homMk' { toRingHom := f.hom.left.hom.toRingHom, commutes' := fun _ ↦ f.hom.left.hom.commutes _ }
      (by ext c; dsimp [toV]; rw [Neighbourhood.point_mk', Neighbourhood.point_mk']; exact Neighbourhood.point_hom_apply f c)
    ext c; have h := stage_hom_apply V Ω f_V c; rwa [Neighbourhood.homMk'_hom_left_hom] at h
  have hm₂_pt : ∀ y, toTarget V Ω (m₂ y) = toTarget V' Ω y := fun y ↦ by
    obtain ⟨C, c, rfl⟩ := exists_stage_eq V' Ω y; change toTarget V Ω (descOfCompatible V' Ω stageMap _ (stage V' Ω C c)) = _
    rw [descOfCompatible_stage_apply]; have h1 := toTarget_stage_apply V Ω (toV C) c
    dsimp [toV] at h1; rw [Neighbourhood.point_mk'] at h1; exact h1.trans (toTarget_stage_apply V' Ω C c).symm
  refine ⟨AlgEquiv.ofAlgHom m₂ m₁ (AlgHom.ext fun x ↦ ?_) (AlgHom.ext fun y ↦ ?_)⟩
  · have h := map_unique (RingHom.id V) (RingHom.id Ω) (by simp) (m₂.comp m₁).toRingHom
      (by ext r; simp [m₁, m₁₀, IsScalarTower.algebraMap_apply V V' (algebra V Ω)])
      (by ext z; change toTarget V Ω (m₂ (m₁₀ z)) = toTarget V Ω z; rw [hm₂_pt]; exact toTarget_map _ _ _ z)
    rw [map_id] at h; exact DFunLike.congr_fun h x
  · have h := map_unique (RingHom.id V') (RingHom.id Ω) (by simp) (m₁.comp m₂).toRingHom (by ext; simp)
      (by ext z; change toTarget V' Ω (m₁₀ (m₂ z)) = toTarget V' Ω z; rw [toTarget_map, hm₂_pt]; rfl)
    rw [map_id] at h; exact DFunLike.congr_fun h y

/-- Over a Henselian DVR `V`, any pointed étale neighbourhood `B : Neighbourhood V Ω` admits a
`V`-algebra homomorphism into a **finite étale local DVR** `V'` over `V` that factors
`StrictHenselization.stage V Ω B` through a local `V'`-algebra map `V' →ₐ[V] V^sh`, preserves
finiteness of the residue field, and induces an isomorphism `StrictHenselization.algebra V' Ω ≃ₐ[V'] V^sh`. -/
theorem exists_finiteEtale_local_dvr_of_neighbourhood
    (B : TauCeti.StrictHenselization.Neighbourhood V Ω) :
    ∃ (V' : Type u) (_ : CommRing V') (_ : IsDomain V') (_ : IsDiscreteValuationRing V')
      (_ : Algebra V V') (_ : Module.Finite V V') (_ : Algebra.Etale V V')
      (_ : IsLocalHom (algebraMap V V'))
      (φ : B.obj.left →ₐ[V] V')
      (ψ : V' →ₐ[V] TauCeti.StrictHenselization.algebra V Ω),
      IsLocalHom ψ.toRingHom ∧
      ψ.comp φ = TauCeti.StrictHenselization.stage V Ω B ∧
      (Finite (ResidueField V) → Finite (ResidueField V')) ∧
      (letI : Algebra V' Ω :=
        (TauCeti.StrictHenselization.toTarget V Ω).toRingHom.comp ψ.toRingHom |>.toAlgebra
       letI : Algebra V' (TauCeti.StrictHenselization.algebra V Ω) := ψ.toRingHom.toAlgebra
       Nonempty (TauCeti.StrictHenselization.algebra V' Ω ≃ₐ[V']
         TauCeti.StrictHenselization.algebra V Ω)) := by
  let _ := ‹IsAlgClosed Ω›
  let 𝔭 : Ideal B.obj.left := RingHom.ker B.point.toRingHom
  have h𝔭_prime : 𝔭.IsPrime := RingHom.ker_isPrime _
  have h𝔭_lies : 𝔭.LiesOver (maximalIdeal V) := ⟨by
    ext r; simp only [𝔭, Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.commutes, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact ⟨fun h ↦ by_contra fun hne ↦ h (IsLocalHom.map_nonunit (f := algebraMap V Ω) r
      (isUnit_iff_ne_zero.mpr hne)), fun h hu ↦ (hu.map (algebraMap V Ω)).ne_zero h⟩⟩
  let : Algebra (Localization.AtPrime (maximalIdeal V)) (Localization.AtPrime 𝔭) :=
    Localization.AtPrime.algebraOfLiesOver (maximalIdeal V) 𝔭
  have : Algebra.IsUnramifiedAt V 𝔭 := Algebra.FormallyUnramified.comp V B.obj.left _
  let e_res := (TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv V).symm
  let : Algebra (ResidueField V) (maximalIdeal V).ResidueField := e_res.toRingHom.toAlgebra
  let : Algebra (ResidueField V) 𝔭.ResidueField :=
    ((algebraMap (maximalIdeal V).ResidueField 𝔭.ResidueField).comp e_res.toRingHom).toAlgebra
  have : IsScalarTower (ResidueField V) (maximalIdeal V).ResidueField 𝔭.ResidueField := .of_algebraMap_eq' rfl
  have : IsScalarTower V (ResidueField V) 𝔭.ResidueField := .of_algebraMap_eq fun r ↦ by
    simp [RingHom.algebraMap_toAlgebra, e_res, ← IsScalarTower.algebraMap_apply V (maximalIdeal V).ResidueField 𝔭.ResidueField]
  have : Module.Finite (ResidueField V) (maximalIdeal V).ResidueField :=
    .of_surjective (IsScalarTower.toAlgHom _ (ResidueField V) _).toLinearMap e_res.surjective
  have : FiniteDimensional (ResidueField V) 𝔭.ResidueField := Module.Finite.trans (maximalIdeal V).ResidueField 𝔭.ResidueField
  have : Algebra.IsSeparable (ResidueField V) 𝔭.ResidueField := ⟨fun x ↦ by
    let q := (minpoly (maximalIdeal V).ResidueField x).map e_res.symm.toRingHom
    have hq : q.Separable := Polynomial.Separable.map (Algebra.IsSeparable.isSeparable (maximalIdeal V).ResidueField x)
    refine hq.of_dvd (minpoly.dvd (ResidueField V) x ?_)
    have hmap : q.map e_res.toRingHom = minpoly (maximalIdeal V).ResidueField x := by ext n; simp [q]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    change Polynomial.eval x (q.map ((algebraMap _ 𝔭.ResidueField).comp e_res.toRingHom)) = 0
    rw [← Polynomial.map_map, hmap, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩
  obtain ⟨V', _, _, _, _, _, _, _, _, ⟨e⟩⟩ := TauCeti.IsDiscreteValuationRing.exists_etale_residueField_algEquiv V 𝔭.ResidueField
  have : HenselianLocalRing V' := TauCeti.HenselianLocalRing.of_isIntegral V V'
  let toResV' : B.obj.left →ₐ[V] ResidueField V' :=
    { toFun := fun b ↦ e.symm (algebraMap B.obj.left 𝔭.ResidueField b)
      map_one' := by simp, map_mul' := by simp, map_zero' := by simp, map_add' := by simp
      commutes' := fun r ↦ by rw [← IsScalarTower.algebraMap_apply V B.obj.left 𝔭.ResidueField,
        IsScalarTower.algebraMap_apply V (ResidueField V) 𝔭.ResidueField, AlgEquiv.commutes,
        ← IsScalarTower.algebraMap_apply V (ResidueField V) (ResidueField V')] }
  obtain ⟨φ, hφ⟩ := (TauCeti.HenselianLocalRing.comp_bijective_of_algebra (R := V) (S := V') (A := B.obj.left)).2 toResV'
  let ι : 𝔭.ResidueField →ₐ[V] Ω := Ideal.ResidueField.liftₐ 𝔭 B.point le_rfl fun _ hx ↦
    isUnit_iff_ne_zero.mpr fun h ↦ hx (RingHom.mem_ker.mpr h)
  let pt' : V' →ₐ[V] Ω :=
    { ι.toRingHom.comp (e.toRingHom.comp (residue V')) with
      commutes' := fun r ↦ by
        change ι (e (residue V' (algebraMap V V' r))) = algebraMap V Ω r
        rw [← ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply V V' (ResidueField V'),
          IsScalarTower.algebraMap_apply V (ResidueField V) (ResidueField V'), AlgEquiv.commutes,
          ← IsScalarTower.algebraMap_apply V (ResidueField V) 𝔭.ResidueField, AlgHom.commutes] }
  let B' := TauCeti.StrictHenselization.Neighbourhood.mk' V' pt'
  let f_hom : B ⟶ B' := TauCeti.StrictHenselization.Neighbourhood.homMk' φ (by
    ext b; dsimp [B']; rw [TauCeti.StrictHenselization.Neighbourhood.point_mk']
    have hφb : e (residue V' (φ b)) = algebraMap B.obj.left 𝔭.ResidueField b := by simpa [toResV'] using congrArg e (AlgHom.congr_fun hφ b)
    change ι (e (residue V' (φ b))) = B.point b; rw [hφb]; exact Ideal.ResidueField.liftₐ_algebraMap 𝔭 B.point _ _ b)
  let ψ : V' →ₐ[V] TauCeti.StrictHenselization.algebra V Ω := TauCeti.StrictHenselization.stage V Ω B'
  have hpt_comp : (TauCeti.StrictHenselization.toTarget V Ω).toRingHom.comp ψ.toRingHom = pt'.toRingHom := RingHom.ext fun x ↦
    (TauCeti.StrictHenselization.toTarget_stage_apply V Ω B' x).trans (by dsimp [B']; rw [TauCeti.StrictHenselization.Neighbourhood.point_mk']; rfl)
  have hpt_loc : IsLocalHom pt'.toRingHom := by change IsLocalHom (ι.toRingHom.comp (e.toRingHom.comp (residue V'))); infer_instance
  have : IsLocalHom ((TauCeti.StrictHenselization.toTarget V Ω).toRingHom.comp ψ.toRingHom) := hpt_comp ▸ hpt_loc
  exact ⟨V', ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, φ, ψ, isLocalHom_of_comp ψ.toRingHom (TauCeti.StrictHenselization.toTarget V Ω).toRingHom,
    by ext b; exact (congrArg (TauCeti.StrictHenselization.stage V Ω B') (DFunLike.congr_fun
        (TauCeti.StrictHenselization.Neighbourhood.homMk'_hom_left_hom φ _) b).symm).trans (TauCeti.StrictHenselization.stage_hom_apply V Ω f_hom b),
    fun _ ↦ let : Fintype (ResidueField V) := Fintype.ofFinite _; let ⟨_, f, hf⟩ := Module.Finite.exists_fin (R := ResidueField V) (M := 𝔭.ResidueField)
      have : Finite 𝔭.ResidueField := Finite.of_surjective (fun c : Fin _ → ResidueField V ↦ ∑ i, c i • f i) fun _ ↦ (Submodule.mem_span_range_iff_exists_fun _).mp (hf ▸ trivial)
      Finite.of_equiv _ e.symm.toEquiv, strictHenselization_algEquiv_of_local ψ⟩

end HenselianFiniteEtale

end Lib.AlgebraicGeometry.Neron.Existence
