module

public import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleSheaf
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.RingTheory.PiTensorProduct

/-!
# Monoidal Homomorphism `New.Pic X → LineBundleClass X`

Proves that `lineBundleToClass` respects isomorphism (`New.LineBundle.IsIsomorphic`), the trivial
bundle (`one`), and tensor products (`mul`), descending to a concrete group homomorphism
`newPicToLineBundleClass : Multiplicative (New.Pic X) →* LineBundleClass X`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
open New New.LineBundle TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Engine

private theorem hc_presheaf {X : Scheme.{0}} {A B C : X.Opens} (f : C ≤ B) (g : B ≤ A) (x : Γ(X, A)) :
    X.presheaf.map (homOfLE f).op (X.presheaf.map (homOfLE g).op x) = X.presheaf.map (homOfLE (f.trans g)).op x := by
  rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]; rfl

private theorem exists_glueIsoSection {X : Scheme.{0}} {ι κ : Type} {L : LineBundle X ι} {M : LineBundle X κ}
    {u : ι × κ → PointFn X} (hu : (L.mul M.inv).IsSection u) {U : X.Opens} (s : lineBundleSectionsSubmodule M U) (i : ι) :
    ∃ r : Γ(X, U ⊓ L.opens i), ∀ (j : κ) (A : CommRingCat.{0}) (t : Spec A ⟶ X),
      New.LandsIn t (U ⊓ L.opens i) → New.LandsIn t (M.opens j) →
      New.PointFn.ofSection r A t = u (i, j) A t * New.PointFn.ofSection (s.1 j) A t := by
  simpa using New.PointFn.exists_ofSection_glue (U := U ⊓ L.opens i) (𝟙 X) M.isOpenCover
    (fun j ↦ u (i, j) * New.PointFn.ofSection (s.1 j))
    (fun j ↦ ((hu.1 (i, j)).mul (New.PointFn.isRegularOn_ofSection (s.1 j))).mono
      (by rintro x ⟨h1, hxj⟩; exact ⟨⟨h1.2, hxj⟩, h1.1, hxj⟩))
    (fun a b A t t' himg ht ha hb ↦ by
      have htt' : t = t' := by simpa using himg
      subst htt'
      obtain ⟨htU, hti⟩ := New.landsIn_inf.1 (by simpa using ht : New.LandsIn t (U ⊓ L.opens i))
      have htrans := hu.2 (i, a) (i, b) A t (New.landsIn_inf.2 ⟨hti, ha⟩) (New.landsIn_inf.2 ⟨hti, hb⟩)
      simp only [LineBundle.mul_transition, LineBundle.inv_transition, Pi.mul_apply, L.transition_self i A t hti, one_mul] at htrans
      have hs := congrArg (fun x ↦ New.PointFn.ofSection x A t) (s.2 a b)
      have htUab := New.landsIn_inf.2 ⟨htU, New.landsIn_inf.2 ⟨ha, hb⟩⟩
      simp only [map_mul, Pi.mul_apply] at hs
      rw [New.PointFn.ofSection_map (X := X) _ _ htUab, New.PointFn.ofSection_map (X := X) _ _ htUab,
        New.PointFn.ofSection_map (X := X) _ _ htUab, ofSection_lineBundleTransSection M a b A t (New.landsIn_inf.2 ⟨ha, hb⟩)] at hs
      change u (i, a) A t * New.PointFn.ofSection (s.1 a) A t = u (i, b) A t * New.PointFn.ofSection (s.1 b) A t
      rw [htrans, hs]; linear_combination (u (i, b) A t * New.PointFn.ofSection (s.1 b) A t) * M.transition_mul_transition hb ha)

private noncomputable def glueIsoSection {X : Scheme.{0}} {ι κ : Type} {L : LineBundle X ι} {M : LineBundle X κ}
    {u : ι × κ → PointFn X} (hu : (L.mul M.inv).IsSection u) {U : X.Opens} (s : lineBundleSectionsSubmodule M U) (i : ι) :
    Γ(X, U ⊓ L.opens i) := Classical.choose (exists_glueIsoSection hu s i)

private theorem ofSection_glueIsoSection {X : Scheme.{0}} {ι κ : Type} {L : LineBundle X ι} {M : LineBundle X κ}
    {u : ι × κ → PointFn X} (hu : (L.mul M.inv).IsSection u) {U : X.Opens} (s : lineBundleSectionsSubmodule M U)
    (i : ι) (j : κ) (A : CommRingCat.{0}) (t : Spec A ⟶ X) (hi : New.LandsIn t (U ⊓ L.opens i)) (hj : New.LandsIn t (M.opens j)) :
    New.PointFn.ofSection (glueIsoSection hu s i) A t = u (i, j) A t * New.PointFn.ofSection (s.1 j) A t :=
  Classical.choose_spec (exists_glueIsoSection hu s i) j A t hi hj

private theorem ext_of_cover_ofSection {X : Scheme.{0}} {κ : Type} {M : LineBundle X κ} {W : X.Opens} {s₁ s₂ : Γ(X, W)}
    (h : ∀ (j : κ) (A : CommRingCat.{0}) (t : Spec A ⟶ X), New.LandsIn t W → New.LandsIn t (M.opens j) →
      New.PointFn.ofSection s₁ A t = New.PointFn.ofSection s₂ A t) : s₁ = s₂ :=
  ofSection_injective_on fun A t ht ↦ (New.PointFn.isRegularOn_ofSection s₁).ext_of_dominant_of_isOpenCover
    (𝟙 X) (New.PointFn.isRegularOn_ofSection s₂) M.isOpenCover (fun j B x hx hj ↦ h j B x (by simpa using hx) hj) A t ht

private noncomputable def moduleHomOfSectionMap {X : Scheme.{0}} {ι κ : Type} {L : LineBundle X ι} {M : LineBundle X κ}
    {u : ι × κ → PointFn X} (hu : (L.mul M.inv).IsSection u) (U : X.Opens) :
    lineBundleSectionsSubmodule M U →ₗ[Γ(X, U)] lineBundleSectionsSubmodule L U where
  toFun s := ⟨fun i ↦ glueIsoSection hu s i, fun i i' ↦ by
    refine ext_of_cover_ofSection (M := M) fun j A t ht hj ↦ ?_
    obtain ⟨htU, hti, hti'⟩ : New.LandsIn t U ∧ New.LandsIn t (L.opens i) ∧ New.LandsIn t (L.opens i') := by simpa [New.landsIn_inf] using ht
    simp only [map_mul, Pi.mul_apply]
    rw [New.PointFn.ofSection_map (X := X) _ _ ht, New.PointFn.ofSection_map (X := X) _ _ ht,
      New.PointFn.ofSection_map (X := X) _ _ ht, ofSection_lineBundleTransSection L i i' A t (New.landsIn_inf.2 ⟨hti, hti'⟩),
      ofSection_glueIsoSection hu s i j A t (New.landsIn_inf.2 ⟨htU, hti⟩) hj,
      ofSection_glueIsoSection hu s i' j A t (New.landsIn_inf.2 ⟨htU, hti'⟩) hj]
    have htrans := hu.2 (i, j) (i', j) A t (New.landsIn_inf.2 ⟨hti, hj⟩) (New.landsIn_inf.2 ⟨hti', hj⟩)
    simp only [LineBundle.mul_transition, LineBundle.inv_transition, Pi.mul_apply, M.transition_self j A t hj, mul_one] at htrans
    rw [htrans, mul_assoc]⟩
  map_add' s₁ s₂ := Subtype.ext <| funext fun i ↦ ext_of_cover_ofSection (M := M) fun j A t ht hj ↦ by
    simp only [AddSubgroup.coe_add, Pi.add_apply, map_add]
    rw [ofSection_glueIsoSection hu (s₁ + s₂) i j A t ht hj, ofSection_glueIsoSection hu s₁ i j A t ht hj,
      ofSection_glueIsoSection hu s₂ i j A t ht hj]
    simp only [AddSubgroup.coe_add, Pi.add_apply, map_add, mul_add]
  map_smul' r s := Subtype.ext <| funext fun i ↦ ext_of_cover_ofSection (M := M) fun j A t ht hj ↦ by
    obtain ⟨htU, _⟩ := New.landsIn_inf.1 ht; simp only [RingHom.id_apply]
    change New.PointFn.ofSection (glueIsoSection hu (r • s) i) A t =
      New.PointFn.ofSection (X.presheaf.map (homOfLE inf_le_left).op r * glueIsoSection hu s i) A t
    simp only [map_mul, Pi.mul_apply]
    rw [New.PointFn.ofSection_map (X := X) _ _ ht, ofSection_glueIsoSection hu (r • s) i j A t ht hj, ofSection_glueIsoSection hu s i j A t ht hj]
    change u (i, j) A t * New.PointFn.ofSection (X.presheaf.map (homOfLE inf_le_left).op r * s.1 j) A t = _
    simp only [map_mul, Pi.mul_apply]; rw [New.PointFn.ofSection_map (X := X) _ _ (New.landsIn_inf.2 ⟨htU, hj⟩)]; ring

private noncomputable def moduleHomOfSection {X : Scheme.{0}} {ι κ : Type} {L : LineBundle X ι} {M : LineBundle X κ}
    {u : ι × κ → PointFn X} (hu : (L.mul M.inv).IsSection u) : lineBundleToModule M ⟶ lineBundleToModule L where
  val :=
    letI (U : X.Opensᵒᵖ) : Module (X.ringCatSheaf.obj.obj U) ((lineBundlePresheafInAb M).obj U) :=
      inferInstanceAs (Module Γ(X, U.unop) (lineBundleSectionsSubmodule M U.unop))
    letI (U : X.Opensᵒᵖ) : Module (X.ringCatSheaf.obj.obj U) ((lineBundlePresheafInAb L).obj U) :=
      inferInstanceAs (Module Γ(X, U.unop) (lineBundleSectionsSubmodule L U.unop))
    { app := fun U ↦ ModuleCat.ofHom (moduleHomOfSectionMap hu U.unop)
      naturality := fun {U V} h ↦ by
        ext s; refine Subtype.ext <| funext fun i ↦ ext_of_cover_ofSection (M := M) fun j A t ht hj ↦ ?_
        obtain ⟨htV, _⟩ := New.landsIn_inf.1 ht
        let s' : lineBundleSectionsSubmodule M V.unop := (lineBundlePresheafInAb M).map h s
        change New.PointFn.ofSection (glueIsoSection hu s' i) A t = New.PointFn.ofSection (X.presheaf.map _ (glueIsoSection hu s i)) A t
        rw [New.PointFn.ofSection_map (X := X) _ _ ht, ofSection_glueIsoSection hu s' i j A t ht hj,
          ofSection_glueIsoSection hu s i j A t (ht.mono (inf_le_inf_right _ h.unop.le)) hj]
        change u (i, j) A t * New.PointFn.ofSection (X.presheaf.map _ (s.1 j)) A t = u (i, j) A t * New.PointFn.ofSection (s.1 j) A t
        rw [New.PointFn.ofSection_map (X := X) _ _ (New.landsIn_inf.2 ⟨htV, hj⟩)] }

private theorem moduleHomOfSection_comp_eq_id {X : Scheme.{0}} {ι κ : Type} {L : LineBundle X ι} {M : LineBundle X κ}
    {u : ι × κ → PointFn X} {v : κ × ι → PointFn X} (hu : (L.mul M.inv).IsSection u) (hv : (M.mul L.inv).IsSection v)
    (huv : ∀ i j A t, New.LandsIn t (L.opens i) → New.LandsIn t (M.opens j) → u (i, j) A t * v (j, i) A t = 1) :
    moduleHomOfSection hv ≫ moduleHomOfSection hu = 𝟙 _ := by
  ext U s; refine Subtype.ext <| funext fun i ↦ ext_of_cover_ofSection (M := M) fun j A t ht hj ↦ ?_
  obtain ⟨htU, hti⟩ := New.landsIn_inf.1 ht
  change New.PointFn.ofSection (((moduleHomOfSection hu).val.app (op U) ((moduleHomOfSection hv).val.app (op U) s)).1 i) A t = _
  erw [ofSection_glueIsoSection hu _ i j A t ht hj, ofSection_glueIsoSection hv s j i A t (New.landsIn_inf.2 ⟨htU, hj⟩) hti]
  rw [← mul_assoc, huv i j A t hti hj, one_mul]; rfl

/-- Isomorphic `New.LineBundle`s induce equal `TauCeti.AlgebraicGeometry.LineBundleClass`es. -/
theorem lineBundleToClass_eq_of_isIsomorphic {X : Scheme.{0}} {ι κ : Type} {L : LineBundle X ι} {M : LineBundle X κ} (h : L.IsIsomorphic M) :
    lineBundleToClass L = lineBundleToClass M := by
  rw [lineBundleToClass, lineBundleToClass, LineBundleClass.mk_eq_mk_iff]; change Nonempty (lineBundleToModule L ≅ lineBundleToModule M)
  obtain ⟨u, hu⟩ := h
  let v : κ × ι → PointFn X := fun p A t ↦ Ring.inverse (u (p.2, p.1) A t)
  have hv : (M.mul L.inv).IsFrame v :=
    hu.inv.comp_of_le Prod.swap (fun p ↦ le_of_eq (inf_comm (M.opens p.1) (L.opens p.2))) fun _ _ _ _ _ _ ↦ by simp [mul_comm]
  exact ⟨⟨moduleHomOfSection hv.1, moduleHomOfSection hu.1,
    moduleHomOfSection_comp_eq_id hu.1 hv.1 fun i j A t hti hj ↦ Ring.mul_inverse_cancel _ (hu.2 (i, j) A t (New.landsIn_inf.2 ⟨hti, hj⟩)),
    moduleHomOfSection_comp_eq_id hv.1 hu.1 fun j i A t htj hi ↦ Ring.inverse_mul_cancel _ (hu.2 (i, j) A t (New.landsIn_inf.2 ⟨hi, htj⟩))⟩⟩

private noncomputable def isoOverOfBasis {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) (s : Γ(M, U))
    (hs : ∀ (W : X.Opens) (i : W ⟶ U), Function.Bijective fun r : Γ(X, W) ↦ r • M.presheaf.map i.op s) :
    _root_.SheafOfModules.unit (X.ringCatSheaf.over U) ≅ _root_.SheafOfModules.over (M : _root_.SheafOfModules X.ringCatSheaf) U :=
  let M' : _root_.SheafOfModules X.ringCatSheaf := M
  let sec : (M'.over U).sections := PresheafOfModules.sectionsMk (fun V ↦ M.presheaf.map V.unop.hom.op s) fun {V₁ V₂} f ↦ by
    change (M.presheaf.map V₁.unop.hom.op ≫ M.presheaf.map f.unop.left.op) s = M.presheaf.map V₂.unop.hom.op s
    rw [← M.presheaf.map_comp, ← op_comp, Over.w f.unop]
  haveI : IsIso ((M'.over U).unitHomEquiv.symm sec) :=
    TauCeti.SheafOfModules.isIso_unitHomEquiv_symm sec fun V ↦ hs V.unop.left V.unop.hom
  asIso ((M'.over U).unitHomEquiv.symm sec)

private theorem isoOverOfBasis_gen {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) (s : Γ(M, U))
    (hs : ∀ (W : X.Opens) (i : W ⟶ U), Function.Bijective fun r : Γ(X, W) ↦ r • M.presheaf.map i.op s) :
    (isoOverOfBasis M U s hs).hom.val.app (op (Over.mk (𝟙 U))) (1 : Γ(X, U)) = s := by
  change (1 : Γ(X, U)) • M.presheaf.map (𝟙 U).op s = s; rw [one_smul, op_id, M.presheaf.map_id]; rfl

/-- The trivial `New.LineBundle.one` maps to `1 : LineBundleClass X`. -/
theorem lineBundleToClass_one (X : Scheme.{0}) : lineBundleToClass (LineBundle.one (X := X)) = 1 := by
  rw [lineBundleToClass, LineBundleClass.mk_eq_one_iff]
  let U := (LineBundle.one (X := X)).opens
  let e (k : Unit) : _root_.SheafOfModules.unit (X.ringCatSheaf.over (U k)) ≅
      _root_.SheafOfModules.over ((𝟙_ X.Modules : X.Modules) : _root_.SheafOfModules X.ringCatSheaf) (U k) :=
    isoOverOfBasis (𝟙_ X.Modules) (U k) (1 : Γ(X, U k)) fun W i ↦ by
      have h : (fun r : Γ(X, W) ↦ r • (𝟙_ X.Modules).presheaf.map i.op (1 : Γ(X, _))) = id := by
        funext r; change r * X.presheaf.map i.op 1 = r; rw [map_one, mul_one]
      rw [h]; exact Function.bijective_id
  obtain ⟨φ⟩ := nonempty_iso_lineBundleToModule_of_trivializations (LineBundle.one (X := X)) (𝟙_ X.Modules) e fun i j ↦ by
    have hgen (k : Unit) : ((e k).hom.val.app (op (Over.mk (𝟙 (U k))))) (1 : Γ(X, U k)) = (1 : Γ(X, U k)) := by
      dsimp only [e]; exact isoOverOfBasis_gen (𝟙_ X.Modules) (U k) _ _
    have hj := congrArg ((𝟙_ X.Modules).presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op) (hgen j)
    have hi := congrArg ((𝟙_ X.Modules).presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op) (hgen i)
    refine hj.trans (Eq.trans ?_ (congrArg (lineBundleTransSection LineBundle.one i j • ·) hi.symm))
    rw [lineBundleTransSection_one, one_smul]
  exact ⟨φ.symm⟩

private noncomputable def lineBundleGen {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι) (i : ι) :
    Γ(lineBundleToModule L, L.opens i) :=
  ⟨fun k ↦ X.presheaf.map (homOfLE (by rw [inf_comm])).op (lineBundleTransSection L k i), fun k l ↦ by
    simp only [hc_presheaf]; exact (lineBundleTransSection_trans L k l i
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right) inf_le_left).symm⟩

private theorem lineBundleGen_cocycle_res {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι)
    (i j : ι) {W : X.Opens} (hi : W ≤ L.opens i) (hj : W ≤ L.opens j) :
    (lineBundleToModule L).presheaf.map (homOfLE hj).op (lineBundleGen L j) =
      X.presheaf.map (homOfLE (le_inf hi hj)).op (lineBundleTransSection L i j) •
        (lineBundleToModule L).presheaf.map (homOfLE hi).op (lineBundleGen L i) := by
  refine Subtype.ext <| funext fun k ↦ ?_
  change X.presheaf.map _ (X.presheaf.map _ (lineBundleTransSection L k j)) =
    X.presheaf.map _ (X.presheaf.map _ (lineBundleTransSection L i j)) *
      X.presheaf.map _ (X.presheaf.map _ (lineBundleTransSection L k i))
  simp only [hc_presheaf]; rw [mul_comm]
  exact (lineBundleTransSection_trans L k i j inf_le_right (inf_le_left.trans hi) (inf_le_left.trans hj)).symm

private theorem lineBundleGen_bijective {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι) (i : ι)
    (W : X.Opens) (f : W ⟶ L.opens i) :
    Function.Bijective fun r : Γ(X, W) ↦ r • (lineBundleToModule L).presheaf.map f.op (lineBundleGen L i) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun s ↦ X.presheaf.map (homOfLE (le_inf le_rfl f.le)).op (s.1 i), fun r ↦ ?_, fun s ↦ ?_⟩
  · change X.presheaf.map _ (X.presheaf.map _ r * X.presheaf.map _ (X.presheaf.map _ (lineBundleTransSection L i i))) = r
    rw [lineBundleTransSection_self, map_one, map_one, mul_one, hc_presheaf]; change X.presheaf.map (𝟙 (op W)) r = r; simp
  · refine Subtype.ext <| funext fun k ↦ ?_
    change X.presheaf.map _ (X.presheaf.map _ (s.1 i)) * X.presheaf.map _ (X.presheaf.map _ (lineBundleTransSection L k i)) = s.1 k
    simp only [hc_presheaf]
    have hres := congrArg (X.presheaf.map (homOfLE (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans f.le)))).op) (s.2 k i)
    simp only [map_mul, hc_presheaf] at hres; rw [mul_comm, ← hres]
    change X.presheaf.map (homOfLE (by simp)).op (s.1 k) = s.1 k; change X.presheaf.map (𝟙 _) (s.1 k) = s.1 k; simp

private noncomputable def tmul {X : Scheme.{0}} (FL FM : X.Modules) (U : X.Opens) (b : Γ(FM, U)) (a : Γ(FL, U)) : Γ(FL ⊗ FM, U) :=
  ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) FL FM).hom ∘ₗ (TensorProduct.mk Γ(X, U) Γ(FL, U) Γ(FM, U)).flip b) a

private theorem tmul_smul_left {X : Scheme.{0}} (FL FM : X.Modules) {U : X.Opens} (r : Γ(X, U)) (b : Γ(FM, U)) (a : Γ(FL, U)) :
    tmul FL FM U b (r • a) = r • tmul FL FM U b a :=
  ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) FL FM).hom ∘ₗ (TensorProduct.mk Γ(X, U) Γ(FL, U) Γ(FM, U)).flip b).map_smul r a

private theorem tmul_smul_right {X : Scheme.{0}} (FL FM : X.Modules) {U : X.Opens} (r : Γ(X, U)) (b : Γ(FM, U)) (a : Γ(FL, U)) :
    tmul FL FM U (r • b) a = r • tmul FL FM U b a :=
  ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) FL FM).hom ∘ₗ (TensorProduct.mk Γ(X, U) Γ(FL, U) Γ(FM, U)) a).map_smul r b

private theorem map_tmul {X : Scheme.{0}} (FL FM : X.Modules) {U V : X.Opens} (i : V ⟶ U) (b : Γ(FM, U)) (a : Γ(FL, U)) :
    (FL ⊗ FM).presheaf.map i.op (tmul FL FM U b a) = tmul FL FM V (FM.presheaf.map i.op b) (FL.presheaf.map i.op a) := by
  let G : X.Modules ⥤ PresheafOfModulesOfCommRing.{0} X.presheaf := _root_.SheafOfModules.forget _
  let _ : G.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf
  exact (PresheafOfModulesOfCommRing.naturality_apply (Functor.LaxMonoidal.μ G FL FM) i.op (a ⊗ₜ[Γ(X, U)] b)).symm

private noncomputable instance instMonoidalOver (X : Scheme.{0}) (W : X.Opens) :
    MonoidalCategory (_root_.SheafOfModules.{0} ((TauCeti.SheafOfModules.ringCatSheaf X.sheaf).over W)) :=
  TauCeti.SheafOfModules.monoidalCategory (X.sheaf.over W)

private noncomputable instance instMonoidalPresheaf (X : Scheme.{0}) :
    MonoidalCategory (PresheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj) :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := X.sheaf.obj)

private noncomputable instance instMonoidalPresheafOver (X : Scheme.{0}) (W : X.Opens) :
    MonoidalCategory (PresheafOfModules.{0} ((TauCeti.SheafOfModules.ringCatSheaf X.sheaf).over W).obj) :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := (X.sheaf.over W).obj)

private noncomputable def forgetOver (X : Scheme.{0}) (W : X.Opens) :
    _root_.SheafOfModules.{0} ((TauCeti.SheafOfModules.ringCatSheaf X.sheaf).over W) ⥤
      PresheafOfModulesOfCommRing.{0} (X.sheaf.over W).obj := _root_.SheafOfModules.forget _

private noncomputable instance instForgetOverLaxMonoidal (X : Scheme.{0}) (W : X.Opens) : (forgetOver X W).LaxMonoidal :=
  TauCeti.SheafOfModules.forgetLaxMonoidal (X.sheaf.over W)

private noncomputable def isoOverTensor {X : Scheme.{0}} (FL FM : X.Modules) (W : X.Opens) (a : Γ(FL, W)) (b : Γ(FM, W))
    (ha : ∀ (V : X.Opens) (i : V ⟶ W), Function.Bijective fun r : Γ(X, V) ↦ r • FL.presheaf.map i.op a)
    (hb : ∀ (V : X.Opens) (i : V ⟶ W), Function.Bijective fun r : Γ(X, V) ↦ r • FM.presheaf.map i.op b) :
    _root_.SheafOfModules.unit (X.ringCatSheaf.over W) ≅
      _root_.SheafOfModules.over ((FL ⊗ FM : X.Modules) : _root_.SheafOfModules X.ringCatSheaf) W :=
  let S_W := (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).over W
  let FL' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := FL
  let FM' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := FM
  let eL : 𝟙_ (_root_.SheafOfModules.{0} S_W) ≅ FL'.over W := isoOverOfBasis FL W a ha
  let eM : 𝟙_ (_root_.SheafOfModules.{0} S_W) ≅ FM'.over W := isoOverOfBasis FM W b hb
  (λ_ (𝟙_ (_root_.SheafOfModules.{0} S_W))).symm ≪≫ (eL ⊗ᵢ eM) ≪≫ (_root_.SheafOfModules.overTensorIso (R := X.sheaf) FL' FM' W).symm

private noncomputable def evOver (X : Scheme.{0}) (W : X.Opens) :
    _root_.SheafOfModules.{0} ((TauCeti.SheafOfModules.ringCatSheaf X.sheaf).over W) ⥤ ModuleCat Γ(X, W) :=
  forgetOver X W ⋙ TauCeti.PresheafOfModulesOfCommRing.evaluation (R := (X.sheaf.over W).obj) (op (Over.mk (𝟙 W)))

private noncomputable instance instEvOverLaxMonoidal (X : Scheme.{0}) (W : X.Opens) : (evOver X W).LaxMonoidal :=
  Functor.LaxMonoidal.comp (forgetOver X W)
    (TauCeti.PresheafOfModulesOfCommRing.evaluation (R := (X.sheaf.over W).obj) (op (Over.mk (𝟙 W))))

private noncomputable instance instPushforwardOverMonoidal (X : Scheme.{0}) (W : X.Opens) :
    (PresheafOfModules.pushforward (F := Over.forget W) (TauCeti.SheafOfModules.pushforwardRingIso
      (J := (Opens.grothendieckTopology ↥X).over W) (K := Opens.grothendieckTopology ↥X) (Over.forget W)
      (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)).inv).Monoidal := by
  change (PresheafOfModules.pushforward₀OfCommRingCat (Over.forget W) X.sheaf.obj).Monoidal; infer_instance

private theorem isoOverTensor_gen {X : Scheme.{0}} (FL FM : X.Modules) (W : X.Opens) (a : Γ(FL, W)) (b : Γ(FM, W))
    (ha : ∀ (V : X.Opens) (i : V ⟶ W), Function.Bijective fun r : Γ(X, V) ↦ r • FL.presheaf.map i.op a)
    (hb : ∀ (V : X.Opens) (i : V ⟶ W), Function.Bijective fun r : Γ(X, V) ↦ r • FM.presheaf.map i.op b) :
    ((isoOverTensor FL FM W a b ha hb).hom.val.app (op (Over.mk (𝟙 W)))) (1 : Γ(X, W)) = tmul FL FM W b a := by
  let R_W := X.sheaf.over W; let S_W := (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).over W
  let E_W := TauCeti.PresheafOfModulesOfCommRing.evaluation (R := R_W.obj) (op (Over.mk (𝟙 W)))
  let FL' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := FL
  let FM' : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := FM
  let eL : 𝟙_ (_root_.SheafOfModules.{0} S_W) ≅ FL'.over W := isoOverOfBasis FL W a ha
  let eM : 𝟙_ (_root_.SheafOfModules.{0} S_W) ≅ FM'.over W := isoOverOfBasis FM W b hb
  let unit1 : (evOver X W).obj (𝟙_ (_root_.SheafOfModules.{0} S_W)) := (1 : Γ(X, W))
  have h1 : ((evOver X W).map (λ_ (𝟙_ (_root_.SheafOfModules.{0} S_W))).inv) unit1 =
      Functor.LaxMonoidal.μ (evOver X W) (𝟙_ _) (𝟙_ _) (unit1 ⊗ₜ[Γ(X, W)] unit1) := by
    have hl := congrArg (fun f ↦ f.hom (unit1 ⊗ₜ[Γ(X, W)] unit1))
      (Functor.LaxMonoidal.left_unitality (evOver X W) (𝟙_ (_root_.SheafOfModules.{0} S_W)))
    have hε : (Functor.LaxMonoidal.ε (evOver X W)).hom (1 : Γ(X, W)) = unit1 := congrArg (fun f ↦ f.hom (1 : Γ(X, W)))
      (show Functor.LaxMonoidal.ε (forgetOver X W ⋙ E_W) = 𝟙 (ModuleCat.of (R_W.obj.obj (op (Over.mk (𝟙 W))))
        (R_W.obj.obj (op (Over.mk (𝟙 W))))) by rw [Functor.LaxMonoidal.comp_ε]; erw [TauCeti.SheafOfModules.forget_ε R_W]; rfl)
    have hl1 : ((λ_ ((evOver X W).obj (𝟙_ (_root_.SheafOfModules.{0} S_W)))).hom.hom) (unit1 ⊗ₜ[Γ(X, W)] unit1) = unit1 := by
      change (1 : Γ(X, W)) • (1 : Γ(X, W)) = 1; exact one_mul 1
    have hl2 : (((Functor.LaxMonoidal.ε (evOver X W) ▷ (evOver X W).obj (𝟙_ (_root_.SheafOfModules.{0} S_W)))).hom)
        (unit1 ⊗ₜ[Γ(X, W)] unit1) = unit1 ⊗ₜ[Γ(X, W)] unit1 := by
      change ((Functor.LaxMonoidal.ε (evOver X W)).hom unit1) ⊗ₜ[Γ(X, W)] unit1 = _; rw [hε]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hl1, hl2] at hl
    calc ((evOver X W).map (λ_ (𝟙_ _)).inv) unit1
        = ((evOver X W).map (λ_ (𝟙_ _)).inv) (((evOver X W).map (λ_ (𝟙_ _)).hom)
            (Functor.LaxMonoidal.μ (evOver X W) (𝟙_ _) (𝟙_ _) (unit1 ⊗ₜ[Γ(X, W)] unit1))) := by conv_lhs => rw [hl]
      _ = _ := by rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]; rfl
  have h2 : ((evOver X W).map (eL.hom ⊗ₘ eM.hom)) (Functor.LaxMonoidal.μ (evOver X W) (𝟙_ _) (𝟙_ _) (unit1 ⊗ₜ[Γ(X, W)] unit1)) =
      Functor.LaxMonoidal.μ (evOver X W) (FL'.over W) (FM'.over W)
        ((a : (evOver X W).obj (FL'.over W)) ⊗ₜ[Γ(X, W)] (b : (evOver X W).obj (FM'.over W))) := by
    have hnat := congrArg (fun f ↦ f.hom (unit1 ⊗ₜ[Γ(X, W)] unit1)) (Functor.LaxMonoidal.μ_natural (evOver X W) eL.hom eM.hom)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    change ((evOver X W).map (eL.hom ⊗ₘ eM.hom)).hom _ = _; rw [← hnat]; congr 1
    change ((evOver X W).map eL.hom).hom (1 : Γ(X, W)) ⊗ₜ[Γ(X, W)] ((evOver X W).map eM.hom).hom (1 : Γ(X, W)) = _
    rw [show ((evOver X W).map eL.hom).hom (1 : Γ(X, W)) = a from isoOverOfBasis_gen FL W a ha,
      show ((evOver X W).map eM.hom).hom (1 : Γ(X, W)) = b from isoOverOfBasis_gen FM W b hb]
  have h3 : (((_root_.SheafOfModules.overTensorIso (R := X.sheaf) FL' FM' W).inv.val.app (op (Over.mk (𝟙 W)))))
      (Functor.LaxMonoidal.μ (evOver X W) (FL'.over W) (FM'.over W)
        ((a : (evOver X W).obj (FL'.over W)) ⊗ₜ[Γ(X, W)] (b : (evOver X W).obj (FM'.over W)))) = tmul FL FM W b a := by
    let ab := (a : (evOver X W).obj (FL'.over W)) ⊗ₜ[Γ(X, W)] (b : (evOver X W).obj (FM'.over W))
    have hμ := congrArg (fun η ↦ (η.app (op (Over.mk (𝟙 W)))).hom ab) (_root_.SheafOfModules.overFunctor_comp_forget_μ (R := X.sheaf) W FL' FM')
    have hL := congrArg (fun η ↦ (η.app (op (Over.mk (𝟙 W)))).hom ab) (_root_.SheafOfModules.sheafificationAdjunction_μ_eq_forget_μ (R := R_W) (FL'.over W) (FM'.over W))
    have hR := congrArg (fun η ↦ (η.app (op W)).hom ((a : (Scheme.Modules.sectionsFunctor W).obj FL) ⊗ₜ[Γ(X, W)] (b : (Scheme.Modules.sectionsFunctor W).obj FM)))
      (_root_.SheafOfModules.sheafificationAdjunction_μ_eq_forget_μ (R := X.sheaf) FL' FM')
    have hμL : Functor.LaxMonoidal.μ (evOver X W) (FL'.over W) (FM'.over W) ab =
        ((Functor.LaxMonoidal.μ (forgetOver X W) (FL'.over W) (FM'.over W)).app (op (Over.mk (𝟙 W)))).hom ab := by
      change (Functor.LaxMonoidal.μ (forgetOver X W ⋙ E_W) (FL'.over W) (FM'.over W)).hom ab = _; rw [Functor.LaxMonoidal.comp_μ]; rfl
    change (((_root_.SheafOfModules.overTensorIso (R := X.sheaf) FL' FM' W).inv.val.app (op (Over.mk (𝟙 W)))))
      (Functor.LaxMonoidal.μ (evOver X W) (FL'.over W) (FM'.over W) ab) = _
    rw [hμL]; erw [← hL]; rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ] at hμ
    rw [_root_.SheafOfModules.overTensorIso_inv]; exact Eq.trans (by rfl) (hμ.trans (by erw [hR]; rfl))
  dsimp only [isoOverTensor, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, _root_.SheafOfModules.comp_val, PresheafOfModules.comp_app]
  change ((_root_.SheafOfModules.overTensorIso (R := X.sheaf) FL' FM' W).inv.val.app (op (Over.mk (𝟙 W))))
    (((evOver X W).map (eL.hom ⊗ₘ eM.hom)) (((evOver X W).map (λ_ (𝟙_ (_root_.SheafOfModules.{0} S_W))).inv) unit1)) = _
  rw [h1, h2, h3]

private theorem lineBundleGen_res_cocycle {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι) (i j : ι) {U₁ U₂ W : X.Opens}
    (hi : U₁ ≤ L.opens i) (hj : U₂ ≤ L.opens j) (h1 : W ≤ U₁) (h2 : W ≤ U₂) :
    (lineBundleToModule L).presheaf.map (homOfLE h2).op ((lineBundleToModule L).presheaf.map (homOfLE hj).op (lineBundleGen L j)) =
      X.presheaf.map (homOfLE (le_inf (h1.trans hi) (h2.trans hj))).op (lineBundleTransSection L i j) •
        (lineBundleToModule L).presheaf.map (homOfLE h1).op ((lineBundleToModule L).presheaf.map (homOfLE hi).op (lineBundleGen L i)) := by
  have h := lineBundleGen_cocycle_res L i j (h1.trans hi) (h2.trans hj)
  rw [← ConcreteCategory.comp_apply, ← (lineBundleToModule L).presheaf.map_comp,
    ← ConcreteCategory.comp_apply, ← (lineBundleToModule L).presheaf.map_comp, ← op_comp, ← op_comp]; exact h

/-- The tensor product `L.mul M` maps to `lineBundleToClass L * lineBundleToClass M`. -/
theorem lineBundleToClass_mul {X : Scheme.{0}} {ι κ : Type} (L : LineBundle X ι) (M : LineBundle X κ) :
    lineBundleToClass (L.mul M) = lineBundleToClass L * lineBundleToClass M := by
  rw [lineBundleToClass, lineBundleToClass, lineBundleToClass, ← LineBundleClass.mk_tensorProduct, LineBundleClass.mk_eq_mk_iff]
  let FL := lineBundleToModule L; let FM := lineBundleToModule M; let U := (L.mul M).opens
  let gL (p : ι × κ) : Γ(FL, U p) := FL.presheaf.map (homOfLE (inf_le_left : U p ≤ L.opens p.1)).op (lineBundleGen L p.1)
  let gM (p : ι × κ) : Γ(FM, U p) := FM.presheaf.map (homOfLE (inf_le_right : U p ≤ M.opens p.2)).op (lineBundleGen M p.2)
  have hbij {μ : Type} (N : LineBundle X μ) (i : μ) (W : X.Opens) (hW : W ≤ N.opens i) (V : X.Opens) (f : V ⟶ W) :
      Function.Bijective fun r : Γ(X, V) ↦ r • (lineBundleToModule N).presheaf.map f.op
        ((lineBundleToModule N).presheaf.map (homOfLE hW).op (lineBundleGen N i)) := by
    change Function.Bijective fun r : Γ(X, V) ↦ r • (((lineBundleToModule N).presheaf.map (homOfLE hW).op ≫
      (lineBundleToModule N).presheaf.map f.op) (lineBundleGen N i))
    rw [← (lineBundleToModule N).presheaf.map_comp, ← op_comp]; exact lineBundleGen_bijective N i V _
  let e (p : ι × κ) : _root_.SheafOfModules.unit (X.ringCatSheaf.over (U p)) ≅
      _root_.SheafOfModules.over ((FL ⊗ FM : X.Modules) : _root_.SheafOfModules X.ringCatSheaf) (U p) :=
    isoOverTensor FL FM (U p) (gL p) (gM p) (hbij L p.1 (U p) inf_le_left) (hbij M p.2 (U p) inf_le_right)
  obtain ⟨φ⟩ := nonempty_iso_lineBundleToModule_of_trivializations (L.mul M) (FL ⊗ FM) e fun p q ↦ by
    have hgen (r : ι × κ) : ((e r).hom.val.app (op (Over.mk (𝟙 (U r))))) (1 : Γ(X, U r)) = tmul FL FM (U r) (gM r) (gL r) := by
      dsimp only [e]; exact isoOverTensor_gen FL FM (U r) (gL r) (gM r) _ _
    have hq := congrArg ((FL ⊗ FM).presheaf.map (homOfLE (inf_le_right : U p ⊓ U q ≤ U q)).op) (hgen q)
    have hp := congrArg ((FL ⊗ FM).presheaf.map (homOfLE (inf_le_left : U p ⊓ U q ≤ U p)).op) (hgen p)
    refine hq.trans (Eq.trans ?_ (congrArg (lineBundleTransSection (L.mul M) p q • ·) hp.symm))
    rw [map_tmul, map_tmul]
    have hL : FL.presheaf.map (homOfLE (inf_le_right : U p ⊓ U q ≤ U q)).op (gL q) =
        X.presheaf.map (homOfLE (inf_le_inf inf_le_left inf_le_left : U p ⊓ U q ≤ L.opens p.1 ⊓ L.opens q.1)).op (lineBundleTransSection L p.1 q.1) •
          FL.presheaf.map (homOfLE (inf_le_left : U p ⊓ U q ≤ U p)).op (gL p) :=
      lineBundleGen_res_cocycle L p.1 q.1 (inf_le_left : U p ≤ L.opens p.1) (inf_le_left : U q ≤ L.opens q.1) inf_le_left inf_le_right
    have hM : FM.presheaf.map (homOfLE (inf_le_right : U p ⊓ U q ≤ U q)).op (gM q) =
        X.presheaf.map (homOfLE (inf_le_inf inf_le_right inf_le_right : U p ⊓ U q ≤ M.opens p.2 ⊓ M.opens q.2)).op (lineBundleTransSection M p.2 q.2) •
          FM.presheaf.map (homOfLE (inf_le_left : U p ⊓ U q ≤ U p)).op (gM p) :=
      lineBundleGen_res_cocycle M p.2 q.2 (inf_le_right : U p ≤ M.opens p.2) (inf_le_right : U q ≤ M.opens q.2) inf_le_left inf_le_right
    rw [hL, hM, tmul_smul_left, tmul_smul_right, smul_smul]; erw [← lineBundleTransSection_mul]
  exact ⟨φ.symm ≪≫ (InvertibleSheaf.tensorProductObjIso (lineBundleToInvertibleSheaf L) (lineBundleToInvertibleSheaf M)).symm⟩

/-- Canonical group homomorphism `Multiplicative (New.Pic X) →* LineBundleClass X` sending
`ofAdd L.picClass` to `lineBundleToClass L`. -/
def newPicToLineBundleClass (X : Scheme.{0}) :
    Multiplicative (New.Pic X) →* LineBundleClass X where
  toFun c := Quotient.liftOn (Multiplicative.toAdd c)
    (fun L ↦ lineBundleToClass L.2)
    (fun _ _ h ↦ lineBundleToClass_eq_of_isIsomorphic h)
  map_one' := lineBundleToClass_one X
  map_mul' a b := by
    induction a using Multiplicative.rec with
    | ofAdd a =>
      induction b using Multiplicative.rec with
      | ofAdd b =>
        induction a using Quotient.inductionOn with
        | _ L =>
          induction b using Quotient.inductionOn with
          | _ M => exact lineBundleToClass_mul L.2 M.2

@[simp]
theorem newPicToLineBundleClass_picClass {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι) :
    newPicToLineBundleClass X (Multiplicative.ofAdd L.picClass) = lineBundleToClass L :=
  rfl

theorem newPicToLineBundleClass_nsmul {X : Scheme.{0}} (n : ℕ) (c : New.Pic X) :
    newPicToLineBundleClass X (Multiplicative.ofAdd (n • c)) =
      (newPicToLineBundleClass X (Multiplicative.ofAdd c)) ^ n := by
  rw [ofAdd_nsmul, map_pow]

end Lib.HilbertModularForms.Geometry.Engine
