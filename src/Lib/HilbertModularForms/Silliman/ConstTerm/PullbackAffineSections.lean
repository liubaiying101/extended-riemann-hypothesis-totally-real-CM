module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Affine Sections of Base Change Along `Spec R' ⟶ Spec O`

For `s : Y ⟶ Spec (.of O)` and an `O`-algebra `R'`, let `bcScheme s R' := Y ×_{Spec O} Spec R'`
with projections `bcFst s R'` and `bcSnd s R'`.

1. `pullbackTensorHom s R' U : Γ(Y, U) ⊗[O] R' →ₐ[O] Γ(Y', p ⁻¹ᵁ U)` for every open `U : Y.Opens`,
   with naturality under restriction (`pullbackTensorHom_res`).
2. `bijective_pullbackTensorHom_of_isAffineOpen`: bijectivity on every affine open `U` of `Y`
   (`pullbackTensorEquivOfIsAffineOpen : Γ(Y, U) ⊗[O] R' ≃ₐ[O] Γ(Y', p ⁻¹ᵁ U)`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open scoped TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section PullbackSetup

variable {O : Type} [CommRing O] {Y : Scheme.{0}} (s : Y ⟶ Spec (.of O))

/-- Base-change scheme `Y ×_{Spec O} Spec R'`. -/
abbrev bcScheme (R' : Type) [CommRing R'] [Algebra O R'] : Scheme.{0} :=
  pullback s (Spec.map (CommRingCat.ofHom (algebraMap O R')))

/-- Projection `Y ×_{Spec O} Spec R' ⟶ Y`. -/
abbrev bcFst (R' : Type) [CommRing R'] [Algebra O R'] : bcScheme s R' ⟶ Y :=
  pullback.fst s (Spec.map (CommRingCat.ofHom (algebraMap O R')))

/-- Structure morphism `Y ×_{Spec O} Spec R' ⟶ Spec R'`. -/
abbrev bcSnd (R' : Type) [CommRing R'] [Algebra O R'] : bcScheme s R' ⟶ Spec (.of R') :=
  pullback.snd s (Spec.map (CommRingCat.ofHom (algebraMap O R')))

/-- Canonical ring map `O →+* Γ(Y, ⊤)` induced by `s`. -/
def toGlobalO : O →+* Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of O)).inv ≫ s.appTop).hom

/-- Canonical ring map `O →+* Γ(Y, U)` for `U : Y.Opens`. -/
def toOpenO (U : Y.Opens) : O →+* Γ(Y, U) :=
  (Y.presheaf.map (homOfLE le_top).op).hom.comp (toGlobalO s)

/-- Canonical ring map `O →+* 𝒪_{Y, y}` at `y : Y`. -/
def toStalkO (y : Y) : O →+* Y.presheaf.stalk y :=
  (Y.presheaf.germ ⊤ y (Opens.mem_top y)).hom.comp (toGlobalO s)

/-- Canonical `O`-algebra structure on `Γ(Y, U)`. -/
@[instance_reducible]
def openAlgebraO (U : Y.Opens) : Algebra O Γ(Y, U) := (toOpenO s U).toAlgebra

/-- Canonical `O`-algebra structure on `𝒪_{Y, y}`. -/
@[instance_reducible]
def stalkAlgebraO (y : Y) : Algebra O (Y.presheaf.stalk y) := (toStalkO s y).toAlgebra

/-- Canonical ring map `R' →+* Γ(Y', ⊤)` induced by `bcSnd`. -/
def toGlobalR' (R' : Type) [CommRing R'] [Algebra O R'] : R' →+* Γ(bcScheme s R', ⊤) :=
  ((Scheme.ΓSpecIso (.of R')).inv ≫ (bcSnd s R').appTop).hom

/-- Canonical ring map `R' →+* Γ(Y', V)` for `V : (bcScheme s R').Opens`. -/
def toOpenR' (R' : Type) [CommRing R'] [Algebra O R'] (V : (bcScheme s R').Opens) :
    R' →+* Γ(bcScheme s R', V) :=
  ((bcScheme s R').presheaf.map (homOfLE le_top).op).hom.comp (toGlobalR' s R')

/-- Canonical ring map `R' →+* 𝒪_{Y', y'}` at `y' : Y'`. -/
def toStalkR' (R' : Type) [CommRing R'] [Algebra O R'] (y' : ↥(bcScheme s R')) :
    R' →+* (bcScheme s R').presheaf.stalk y' :=
  ((bcScheme s R').presheaf.germ ⊤ y' (Opens.mem_top y')).hom.comp (toGlobalR' s R')

/-- Canonical `O`-algebra structure on `Γ(Y', V)` through `O → R' → Γ(Y', V)`. -/
@[instance_reducible]
def bcOpenAlgebraO (R' : Type) [CommRing R'] [Algebra O R'] (V : (bcScheme s R').Opens) :
    Algebra O Γ(bcScheme s R', V) :=
  ((toOpenR' s R' V).comp (algebraMap O R')).toAlgebra

/-- Canonical `O`-algebra structure on `𝒪_{Y', y'}` through `O → R' → 𝒪_{Y', y'}`. -/
@[instance_reducible]
def bcStalkAlgebraO (R' : Type) [CommRing R'] [Algebra O R'] (y' : ↥(bcScheme s R')) :
    Algebra O ((bcScheme s R').presheaf.stalk y') :=
  ((toStalkR' s R' y').comp (algebraMap O R')).toAlgebra

theorem bcFst_appTop_comp_toGlobalO (R' : Type) [CommRing R'] [Algebra O R'] (c : O) :
    (bcFst s R').appTop (toGlobalO s c) = toGlobalR' s R' (algebraMap O R' c) := by
  have hcond : (bcFst s R') ≫ s =
      (bcSnd s R') ≫ Spec.map (CommRingCat.ofHom (algebraMap O R')) := pullback.condition
  have happ : ((Scheme.ΓSpecIso (.of O)).inv ≫ s.appTop) ≫ (bcFst s R').appTop =
      CommRingCat.ofHom (algebraMap O R') ≫ ((Scheme.ΓSpecIso (.of R')).inv ≫
        (bcSnd s R').appTop) := by
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, hcond, Scheme.Hom.comp_appTop,
      ← Category.assoc, ← Category.assoc]
    congr 1
    exact (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap O R'))).symm
  exact congrArg (fun f : CommRingCat.of O ⟶ _ ↦ f.hom c) happ

theorem bcFst_app_comp_toOpenO (R' : Type) [CommRing R'] [Algebra O R'] (U : Y.Opens) (c : O) :
    (bcFst s R').app U (toOpenO s U c) =
      toOpenR' s R' (bcFst s R' ⁻¹ᵁ U) (algebraMap O R' c) := by
  have hnat : Y.presheaf.map (homOfLE le_top).op ≫ (bcFst s R').app U =
      (bcFst s R').appTop ≫ (bcScheme s R').presheaf.map (homOfLE le_top).op := by
    simp [Scheme.Hom.appTop]
  have h := congrArg (fun f : Γ(Y, ⊤) ⟶ _ ↦ f.hom (toGlobalO s c)) hnat
  refine h.trans ?_
  change (bcScheme s R').presheaf.map (homOfLE le_top).op ((bcFst s R').appTop (toGlobalO s c)) = _
  rw [bcFst_appTop_comp_toGlobalO]; rfl

/-- Canonical `O`-algebra morphism `Γ(Y, U) ⊗[O] R' →ₐ[O] Γ(Y', p ⁻¹ᵁ U)`. -/
def pullbackTensorHom (R' : Type) [CommRing R'] [Algebra O R'] (U : Y.Opens) :
    letI := openAlgebraO s U
    letI := bcOpenAlgebraO s R' (bcFst s R' ⁻¹ᵁ U)
    Γ(Y, U) ⊗[O] R' →ₐ[O] Γ(bcScheme s R', bcFst s R' ⁻¹ᵁ U) :=
  letI := openAlgebraO s U
  letI := bcOpenAlgebraO s R' (bcFst s R' ⁻¹ᵁ U)
  Algebra.TensorProduct.lift
    { toRingHom := ((bcFst s R').app U).hom
      commutes' := fun c ↦ bcFst_app_comp_toOpenO s R' U c }
    { toRingHom := toOpenR' s R' (bcFst s R' ⁻¹ᵁ U), commutes' := fun _ ↦ rfl }
    (fun _ _ ↦ Commute.all _ _)

@[simp]
theorem pullbackTensorHom_tmul (R' : Type) [CommRing R'] [Algebra O R'] (U : Y.Opens)
    (a : Γ(Y, U)) (r : R') :
    letI := openAlgebraO s U
    letI := bcOpenAlgebraO s R' (bcFst s R' ⁻¹ᵁ U)
    pullbackTensorHom s R' U (a ⊗ₜ[O] r) =
      (bcFst s R').app U a * toOpenR' s R' (bcFst s R' ⁻¹ᵁ U) r := by
  let _ := openAlgebraO s U; let _ := bcOpenAlgebraO s R' (bcFst s R' ⁻¹ᵁ U)
  exact Algebra.TensorProduct.lift_tmul _ _ _ a r

/-- Restriction `Γ(Y, W) →ₐ[O] Γ(Y, U)` for `U ≤ W`. -/
def openResAlgHom {U W : Y.Opens} (hUW : U ≤ W) :
    letI := openAlgebraO s W; letI := openAlgebraO s U; Γ(Y, W) →ₐ[O] Γ(Y, U) :=
  letI := openAlgebraO s W; letI := openAlgebraO s U
  { toRingHom := (Y.presheaf.map (homOfLE hUW).op).hom
    commutes' := fun c ↦ by
      change (Y.presheaf.map (homOfLE le_top).op ≫ Y.presheaf.map (homOfLE hUW).op)
          (toGlobalO s c) = Y.presheaf.map (homOfLE le_top).op (toGlobalO s c)
      rw [← Functor.map_comp]; rfl }

/-- Naturality of `pullbackTensorHom` with respect to restriction `U ≤ W`. -/
theorem pullbackTensorHom_res (R' : Type) [CommRing R'] [Algebra O R'] {U W : Y.Opens}
    (hUW : U ≤ W) (x : letI := openAlgebraO s W; Γ(Y, W) ⊗[O] R') :
    letI := openAlgebraO s W; letI := openAlgebraO s U
    letI := bcOpenAlgebraO s R' (bcFst s R' ⁻¹ᵁ W); letI := bcOpenAlgebraO s R' (bcFst s R' ⁻¹ᵁ U)
    (bcScheme s R').presheaf.map (homOfLE (Set.preimage_mono hUW :
        bcFst s R' ⁻¹ᵁ U ≤ bcFst s R' ⁻¹ᵁ W)).op (pullbackTensorHom s R' W x) =
      pullbackTensorHom s R' U
        (Algebra.TensorProduct.map (openResAlgHom s hUW) (AlgHom.id O R') x) := by
  let _ := openAlgebraO s W; let _ := openAlgebraO s U
  let _ := bcOpenAlgebraO s R' (bcFst s R' ⁻¹ᵁ W); let _ := bcOpenAlgebraO s R' (bcFst s R' ⁻¹ᵁ U)
  have hpre : bcFst s R' ⁻¹ᵁ U ≤ bcFst s R' ⁻¹ᵁ W := Set.preimage_mono hUW
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul a r =>
    simp only [pullbackTensorHom_tmul, map_mul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    congr 1
    · exact congrArg (fun f : Γ(Y, W) ⟶ _ ↦ f.hom a)
        ((bcFst s R').naturality (homOfLE hUW).op).symm
    · change ((bcScheme s R').presheaf.map (homOfLE le_top).op ≫
        (bcScheme s R').presheaf.map (homOfLE hpre).op) (toGlobalR' s R' r) =
        (bcScheme s R').presheaf.map (homOfLE le_top).op (toGlobalR' s R' r)
      rw [← Functor.map_comp]; rfl

end PullbackSetup

section AffinePullback

variable {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R']
  {Y : Scheme.{0}} (s : Y ⟶ Spec (.of O))

/-- `bcFst s R'` is an affine morphism (base change of `Spec R' ⟶ Spec O`). -/
instance isAffineHom_bcFst : IsAffineHom (bcFst s R') :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback s (Spec.map (CommRingCat.ofHom (algebraMap O R')))).flip
    inferInstance

/-- On an affine open `U`, `pullbackTensorHom s R' U` is bijective. -/
theorem bijective_pullbackTensorHom_of_isAffineOpen {U : Y.Opens} (hU : IsAffineOpen U) :
    letI := openAlgebraO s U; letI := bcOpenAlgebraO s R' (bcFst s R' ⁻¹ᵁ U)
    Function.Bijective (pullbackTensorHom s R' U) := by
  let _ := openAlgebraO s U; let _ := bcOpenAlgebraO s R' (bcFst s R' ⁻¹ᵁ U)
  let p := bcFst s R'; let q := bcSnd s R'; let V := p ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage p
  let Φ : Γ(Y, U) ⊗[O] R' →ₐ[O] Γ(bcScheme s R', V) := pullbackTensorHom s R' U
  have hU_s : hU.isoSpec.inv ≫ U.ι ≫ s = Spec.map (CommRingCat.ofHom (toOpenO s U)) := by
    apply AlgebraicGeometry.ext_to_Spec
    change (Scheme.ΓSpecIso (.of O)).inv ≫ (hU.isoSpec.inv ≫ U.ι ≫ s).appTop =
      (Scheme.ΓSpecIso (.of O)).inv ≫ (Spec.map (CommRingCat.ofHom (toOpenO s U))).appTop
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, hU.isoSpec_inv_appTop,
      ← Scheme.ΓSpecIso_inv_naturality, ← Category.assoc, ← Category.assoc]
    congr 1; ext c
    change (Y.presheaf.map (homOfLE (x := U.ι ''ᵁ ⊤) le_top).op ≫
        Y.presheaf.map (eqToHom U.ι_image_top.symm).op) (toGlobalO s c) =
      Y.presheaf.map (homOfLE le_top).op (toGlobalO s c)
    rw [← Functor.map_comp]; rfl
  have hpbV : IsPullback (p ∣_ U) (V.ι ≫ q) (U.ι ≫ s)
      (Spec.map (CommRingCat.ofHom (algebraMap O R'))) :=
    (isPullback_morphismRestrict p U).paste_vert (IsPullback.of_hasPullback _ _)
  have hpbSpec : IsPullback (p ∣_ U ≫ hU.isoSpec.hom) (V.ι ≫ q)
      (Spec.map (CommRingCat.ofHom (toOpenO s U)))
      (Spec.map (CommRingCat.ofHom (algebraMap O R'))) := by
    refine hpbV.of_iso (Iso.refl _) hU.isoSpec (Iso.refl _) (Iso.refl _) (by simp) (by simp) ?_
      (by simp)
    rw [Iso.refl_hom, Category.comp_id, ← Iso.inv_comp_eq]; exact hU_s
  have hpbTens : IsPullback
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
        (R := O) (A := Γ(Y, U)) (B := R'))))
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
        (R := O) (A := Γ(Y, U)) (B := R')).toRingHom))
      (Spec.map (CommRingCat.ofHom (toOpenO s U)))
      (Spec.map (CommRingCat.ofHom (algebraMap O R'))) :=
    (IsPullback.of_hasPullback _ _).of_iso (pullbackSpecIso O Γ(Y, U) R')
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  let ψ : V.toScheme ⟶ Spec (.of (Γ(Y, U) ⊗[O] R')) :=
    hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom Φ.toRingHom)
  have hψ_fst : ψ ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
      (R := O) (A := Γ(Y, U)) (B := R'))) = p ∣_ U ≫ hU.isoSpec.hom := by
    apply AlgebraicGeometry.ext_to_Spec
    change (Scheme.ΓSpecIso _).inv ≫
        (ψ ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)).appTop =
      (Scheme.ΓSpecIso _).inv ≫ (p ∣_ U ≫ hU.isoSpec.hom).appTop
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
      ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
      ← Category.assoc (Scheme.ΓSpecIso _).inv, ← Scheme.ΓSpecIso_inv_naturality,
      hV.isoSpec_hom_appTop, hU.isoSpec_hom_appTop]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [morphismRestrict_appTop, Scheme.Opens.topIso_inv, Scheme.Opens.topIso_inv]
    ext a
    have hΦ1 : Φ (a ⊗ₜ[O] (1 : R')) = p.app U a := by
      dsimp [Φ]; rw [pullbackTensorHom_tmul, map_one, mul_one]
    have hnat : Y.presheaf.map (eqToHom U.ι_image_top).op ≫ p.app (U.ι ''ᵁ ⊤) =
        p.app U ≫ (bcScheme s R').presheaf.map
          ((Opens.map p.base).map (eqToHom U.ι_image_top)).op :=
      p.naturality (eqToHom U.ι_image_top).op
    have hmor : (bcScheme s R').presheaf.map (eqToHom V.ι_image_top).op (p.app U a) =
        (Y.presheaf.map (eqToHom U.ι_image_top).op ≫ p.app (U.ι ''ᵁ ⊤) ≫
          (bcScheme s R').presheaf.map (eqToHom (image_morphismRestrict_preimage p U ⊤)).op) a := by
      rw [← Category.assoc, hnat, Category.assoc, ← Functor.map_comp]; rfl
    change (bcScheme s R').presheaf.map (eqToHom V.ι_image_top).op (Φ (a ⊗ₜ[O] (1 : R'))) = _
    rw [hΦ1]
    exact hmor
  have hψ_snd : ψ ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
      (R := O) (A := Γ(Y, U)) (B := R')).toRingHom) = V.ι ≫ q := by
    apply AlgebraicGeometry.ext_to_Spec
    change (Scheme.ΓSpecIso _).inv ≫
        (ψ ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)).appTop =
      (Scheme.ΓSpecIso _).inv ≫ (V.ι ≫ q).appTop
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
      ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
      ← Category.assoc (Scheme.ΓSpecIso _).inv, ← Scheme.ΓSpecIso_inv_naturality,
      hV.isoSpec_hom_appTop, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv]
    ext r
    have hcancel : ((Scheme.ΓSpecIso Γ(bcScheme s R', V)).inv ≫
        (Scheme.ΓSpecIso Γ(bcScheme s R', V)).hom) (Φ ((1 : Γ(Y, U)) ⊗ₜ[O] r)) =
        Φ ((1 : Γ(Y, U)) ⊗ₜ[O] r) := by rw [Iso.inv_hom_id]; rfl
    change (bcScheme s R').presheaf.map (eqToHom V.ι_image_top).op
        (((Scheme.ΓSpecIso Γ(bcScheme s R', V)).inv ≫
          (Scheme.ΓSpecIso Γ(bcScheme s R', V)).hom) (Φ ((1 : Γ(Y, U)) ⊗ₜ[O] r))) =
      (bcScheme s R').presheaf.map (homOfLE (x := V.ι ''ᵁ ⊤) le_top).op (toGlobalR' s R' r)
    rw [hcancel, show Φ ((1 : Γ(Y, U)) ⊗ₜ[O] r) = toOpenR' s R' V r by
      dsimp [Φ]; rw [pullbackTensorHom_tmul, map_one, one_mul]]
    change ((bcScheme s R').presheaf.map (homOfLE le_top).op ≫
      (bcScheme s R').presheaf.map (eqToHom V.ι_image_top).op) (toGlobalR' s R' r) = _
    rw [← Functor.map_comp]; rfl
  have hψ_eq : hV.isoSpec.hom ≫ Scheme.Spec.map (CommRingCat.ofHom Φ.toRingHom).op =
      (hpbSpec.isoIsPullback _ _ hpbTens).hom := by
    apply hpbTens.hom_ext
    · exact hψ_fst.trans (IsPullback.isoIsPullback_hom_fst _ _ hpbSpec hpbTens).symm
    · exact hψ_snd.trans (IsPullback.isoIsPullback_hom_snd _ _ hpbSpec hpbTens).symm
  have : IsIso (hV.isoSpec.hom ≫ Scheme.Spec.map (CommRingCat.ofHom Φ.toRingHom).op) :=
    hψ_eq ▸ inferInstance
  have : IsIso (Scheme.Spec.map (CommRingCat.ofHom Φ.toRingHom).op) :=
    IsIso.of_isIso_comp_left hV.isoSpec.hom _
  have : IsIso (CommRingCat.ofHom Φ.toRingHom).op := isIso_of_fully_faithful Scheme.Spec _
  have hΦ_iso : IsIso (CommRingCat.ofHom Φ.toRingHom) := isIso_of_op _
  exact (ConcreteCategory.isIso_iff_bijective _).mp hΦ_iso

/-- On an affine open `U`, `Γ(Y, U) ⊗[O] R' ≃ₐ[O] Γ(Y', p ⁻¹ᵁ U)`. -/
def pullbackTensorEquivOfIsAffineOpen {U : Y.Opens} (hU : IsAffineOpen U) :
    letI := openAlgebraO s U; letI := bcOpenAlgebraO s R' (bcFst s R' ⁻¹ᵁ U)
    Γ(Y, U) ⊗[O] R' ≃ₐ[O] Γ(bcScheme s R', bcFst s R' ⁻¹ᵁ U) :=
  letI := openAlgebraO s U; letI := bcOpenAlgebraO s R' (bcFst s R' ⁻¹ᵁ U)
  AlgEquiv.ofBijective (pullbackTensorHom s R' U)
    (bijective_pullbackTensorHom_of_isAffineOpen s hU)

end AffinePullback

end Lib.HilbertModularForms.Silliman.ConstTerm
