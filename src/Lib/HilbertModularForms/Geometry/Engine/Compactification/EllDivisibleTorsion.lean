module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.EllDivisible
public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.MaximalTorusRM
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Regularity
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Torsion Descent Helpers Over Algebraically Closed Fields

Provides point-lifting lemmas from `Kbar` to `AlgebraicClosure k` for finite schemes and
torus `ℓ^n`-torsion, plus Chevalley exactness over `Kbar` and torus dimension comparison.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  MonObj Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct TauCeti.AlgebraicGeometry.AbelianVariety.Hom
open Lib.AlgebraicGeometry.AlgebraicGroup.Commutative
open Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Geometry.Engine.Compactification

attribute [local instance] CategoryTheory.Functor.grpObjObj

def algClosureLiftOver (k Kbar : Type) [Field k] [Field Kbar] [IsAlgClosed Kbar]
    [Algebra k Kbar] :
    Over.mk (Spec.algebraMap k Kbar) ⟶ Over.mk (Spec.algebraMap k (AlgebraicClosure k)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (IsAlgClosed.lift : AlgebraicClosure k →ₐ[k] Kbar).toRingHom)) (by
    change Spec.map (CommRingCat.ofHom
      (IsAlgClosed.lift : AlgebraicClosure k →ₐ[k] Kbar).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) =
      Spec.map (CommRingCat.ofHom (algebraMap k Kbar))
    rw [← Spec.map_comp]
    congr 1; ext1; exact (IsAlgClosed.lift : AlgebraicClosure k →ₐ[k] Kbar).comp_algebraMap)

lemma epi_algClosureLiftOver (k Kbar : Type) [Field k] [Field Kbar] [IsAlgClosed Kbar]
    [Algebra k Kbar] : Epi (algClosureLiftOver k Kbar) := by
  let : Algebra (AlgebraicClosure k) Kbar :=
    (IsAlgClosed.lift : AlgebraicClosure k →ₐ[k] Kbar).toRingHom.toAlgebra
  have : Flat ((Over.forget (Spec (.of k))).map (algClosureLiftOver k Kbar)) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  exact (Over.forget _).epi_of_epi_map (Flat.epi_of_flat_of_surjective _)

lemma finite_scheme_points_algClosure {k : Type} [Field k]
    (P : Over (Spec (.of k))) [IsFinite P.hom]
    (Kbar : Type) [Field Kbar] [IsAlgClosed Kbar] [Algebra k Kbar]
    (x : Over.mk (Spec.algebraMap k Kbar) ⟶ P) :
    ∃ x₀ : Over.mk (Spec.algebraMap k (AlgebraicClosure k)) ⟶ P,
      x = algClosureLiftOver k Kbar ≫ x₀ := by
  let K := AlgebraicClosure k
  let φK : K →ₐ[k] Kbar := IsAlgClosed.lift
  let sK := Spec.algebraMap k K
  let sφ := Spec.map (CommRingCat.ofHom φK.toRingHom)
  let PK := (Over.pullback sK).obj P
  have : IsFinite PK.hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback P.hom sK) inferInstance
  obtain ⟨A, φ, e, he, hφ_fin, -⟩ := Scheme.Hom.exists_iso_Spec_of_isFinite PK.hom
  have hs_eq : sφ ≫ sK = Spec.algebraMap k Kbar := by
    change Spec.map (CommRingCat.ofHom φK.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k K)) =
      Spec.map (CommRingCat.ofHom (algebraMap k Kbar))
    rw [← Spec.map_comp]; congr 1; ext1; exact φK.comp_algebraMap
  let xK : Spec (.of Kbar) ⟶ Spec A :=
    pullback.lift x.left sφ (by rw [Over.w x]; exact hs_eq.symm) ≫ e.hom
  let ψ : A ⟶ CommRingCat.of Kbar := (Scheme.Spec.preimage xK).unop
  have hxK : xK = Spec.map ψ := (Scheme.Spec.map_preimage xK).symm
  have hcomm_φ : φ ≫ ψ = CommRingCat.ofHom φK.toRingHom := by
    apply Quiver.Hom.op_inj; apply Scheme.Spec.map_injective
    change Spec.map (φ ≫ ψ) = Spec.map (CommRingCat.ofHom φK.toRingHom)
    rw [Spec.map_comp, ← hxK, Category.assoc, he]
    exact pullback.lift_snd _ _ _
  have hrange : ∀ a : A, ∃ c : K, φK c = ψ.hom a := fun a ↦ by
    let : Algebra K Kbar := φK.toRingHom.toAlgebra
    let : Algebra K A := φ.hom.toAlgebra
    have : Module.Finite K A := RingHom.finite_algebraMap.mp hφ_fin
    let ψAlg : @AlgHom K A Kbar _ _ _ φ.hom.toAlgebra φK.toRingHom.toAlgebra :=
      { toRingHom := ψ.hom,
        commutes' := fun c ↦ RingHom.congr_fun (congrArg CommRingCat.Hom.hom hcomm_φ) c }
    have hint : @IsIntegral K A _ _ φ.hom.toAlgebra a →
        @IsIntegral K Kbar _ _ φK.toRingHom.toAlgebra (ψ.hom a) := fun ha ↦ ha.map ψAlg
    have ha_int := hint (@Algebra.IsIntegral.isIntegral K A _ _ φ.hom.toAlgebra _ a)
    let L := IntermediateField.adjoin K ({ψ.hom a} : Set Kbar)
    have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional ha_int
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := L)).2
      ⟨ψ.hom a, IntermediateField.mem_adjoin_simple_self K _⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  let ψ₀ : A ⟶ CommRingCat.of K := CommRingCat.ofHom
    { toFun := fun a ↦ (hrange a).choose
      map_one' := φK.injective (by
        have h1 := (hrange 1).choose_spec
        change φK (hrange 1).choose = φK 1
        rw [h1, map_one, map_one])
      map_mul' := fun a b ↦ φK.injective (by
        have h1 := (hrange (a * b)).choose_spec
        have h2 := (hrange a).choose_spec
        have h3 := (hrange b).choose_spec
        change φK (hrange (a * b)).choose = φK ((hrange a).choose * (hrange b).choose)
        rw [h1, map_mul, map_mul, h2, h3])
      map_zero' := φK.injective (by
        have h1 := (hrange 0).choose_spec
        change φK (hrange 0).choose = φK 0
        rw [h1, map_zero, map_zero])
      map_add' := fun a b ↦ φK.injective (by
        have h1 := (hrange (a + b)).choose_spec
        have h2 := (hrange a).choose_spec
        have h3 := (hrange b).choose_spec
        change φK (hrange (a + b)).choose = φK ((hrange a).choose + (hrange b).choose)
        rw [h1, map_add, map_add, h2, h3]) }
  have hψ_fac : ψ₀ ≫ CommRingCat.ofHom φK.toRingHom = ψ := by
    ext a; exact (hrange a).choose_spec
  have hψ₀_comp : φ ≫ ψ₀ = 𝟙 (CommRingCat.of K) := by
    ext c; exact φK.injective (by
      change φK (ψ₀.hom (φ.hom c)) = φK c
      have hc := (hrange (φ.hom c)).choose_spec
      change φK (hrange (φ.hom c)).choose = ψ.hom (φ.hom c) at hc
      change φK (hrange (φ.hom c)).choose = φK c
      rw [hc]
      exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hcomm_φ) c)
  let x₀ : Over.mk sK ⟶ P :=
    Over.homMk (Spec.map ψ₀ ≫ e.inv ≫ pullback.fst P.hom sK) (by
      have hsnd : e.inv ≫ pullback.snd P.hom sK = Spec.map φ := by
        change e.inv ≫ PK.hom = Spec.map φ
        rw [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hsnd,
        ← Category.assoc, ← Spec.map_comp, hψ₀_comp, Spec.map_id]; simp)
  refine ⟨x₀, Over.OverMorphism.ext ?_⟩
  change x.left = sφ ≫ Spec.map ψ₀ ≫ e.inv ≫ pullback.fst P.hom sK
  rw [← Category.assoc sφ, ← Spec.map_comp, hψ_fac, ← hxK]
  simp [xK]

lemma torusDim_eq_of_algClosure_iso {k : Type} [Field k]
    (T : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hT : torusAffineGroupSchemeProperty k T) {t : ℕ}
    (e : (Over.pullback (Spec.algebraMap k (AlgebraicClosure k))).mapGrp.obj T.obj.obj ≅
      SplitTorus.groupScheme (AlgebraicClosure k) (Fin t)) :
    torusDim k T = t := by
  let K := AlgebraicClosure k
  let sK := Spec.algebraMap k K
  let HT := torusCoordinateHopfAlg k T
  let A := DiagonalizableGroup.coordinateRing K (SplitTorus.characterGroup (Fin t))
  have hAsmooth : Algebra.Smooth K A := (smoothCommHopfAlgProperty_iff _).mp
    ((SplitTorus.splitTorus_coordinateRing K (Fin t)).torus K A |>.smooth K A)
  have hAlie := (HopfAlgebra.smooth_iff_finrank_lie_eq_ringKrullDim (k := K) (H := A)).mp hAsmooth
  have hAfin : Module.finrank K (Derivation K A (Bialgebra.CounitAlgebra K A K)) = t := by
    rw [(SplitTorus.tangentLinearEquiv (R := K) (B := K) (I := Fin t)).finrank_eq,
      Module.finrank_pi, Fintype.card_fin]
  have hdim_A : ringKrullDim A = (t : WithBot ℕ∞) := by rw [← hAlie, hAfin]
  have hscheme_T : T.obj.obj.X.left ≅ Spec (CommRingCat.of HT.obj) :=
    ((Over.forget _).mapIso ((Grp.forget _).mapIso (hopfSpecCoordinateIso' T))).symm ≪≫
      eqToIso (hopfSpec_obj_X_left k HT.obj)
  have hscheme_S : (SplitTorus.groupScheme K (Fin t)).X.left ≅ Spec (CommRingCat.of A) :=
    eqToIso (congrArg (fun G : Grp _ ↦ G.X.left)
      (DiagonalizableGroup.groupScheme_def K (SplitTorus.characterGroup (Fin t)))) ≪≫
      eqToIso (hopfSpec_obj_X_left K A.obj)
  have hTK_iso : ((Over.pullback sK).obj T.obj.obj.X).left ≅
      Spec (CommRingCat.of (K ⊗[k] HT.obj)) :=
    (Over.forget _).mapIso ((Grp.forget _).mapIso
      ((Over.pullback sK).mapGrp.mapIso (hopfSpecCoordinateIso' T).symm ≪≫
        AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso HT.obj)) ≪≫
      eqToIso (hopfSpec_obj_X_left K (CommHopfAlgCat.baseChange (K := K) HT.obj))
  have he_left : ((Over.pullback sK).obj T.obj.obj.X).left ≅
      (SplitTorus.groupScheme K (Fin t)).X.left :=
    (Over.forget _).mapIso ((Grp.forget _).mapIso e)
  have hdim_TK : topologicalKrullDim ((Over.pullback sK).obj T.obj.obj.X).left =
      (t : WithBot ℕ∞) := by
    rw [(he_left ≪≫ hscheme_S).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq,
      topologicalKrullDim_Spec, hdim_A]
  have hdim_bc : topologicalKrullDim ((Over.pullback sK).obj T.obj.obj.X).left =
      (torusDim k T : WithBot ℕ∞) := by
    rw [hTK_iso.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq, topologicalKrullDim_Spec,
      ringKrullDim_tensorProduct_field_of_finiteType K HT.obj,
      ← topologicalKrullDim_Spec (CommRingCat.of HT.obj),
      ← hscheme_T.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq,
      ← torusDim_eq_topologicalKrullDim T hT]
  exact Nat.cast_injective (WithBot.coe_inj.mp (hdim_bc.symm.trans hdim_TK))

def overPointMap {k Kbar : Type} [Field k] [Field Kbar] [Algebra k Kbar]
    {G H : Over (Spec (.of k))} [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H]
    (f : G ⟶ H) [IsMonHom f] :
    Additive (Over.mk (Spec.algebraMap k Kbar) ⟶ G) →+
      Additive (Over.mk (Spec.algebraMap k Kbar) ⟶ H) where
  toFun x := Additive.ofMul (Additive.toMul x ≫ f)
  map_zero' := by simp [Hom.one_def, IsMonHom.one_hom]
  map_add' x y := Additive.toMul.injective (by simp [Hom.mul_def, IsMonHom.mul_hom])

lemma chevalley_kbar_exact {k : Type} [Field k]
    {G : Over (Spec (.of k))} [GrpObj G] [IsCommMonObj G] [LocallyOfFiniteType G.hom]
    {B : AbelianVariety k} (q : Grp.mk G ⟶ Grp.mk B.toOver) (hq_surj : Surjective q.hom.hom.left)
    {T U : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)}
    (e : Limits.kernel q ≅ Grp.mk (T.obj.obj.X ⊗ U.obj.obj.X))
    (Kbar : Type) [Field Kbar] [IsAlgClosed Kbar] [Algebra k Kbar] :
    let _ : IsCommMonObj (T.obj.obj.X ⊗ U.obj.obj.X) := isCommMonObj_of_grpIso e
    let inc : T.obj.obj.X ⊗ U.obj.obj.X ⟶ G := e.inv.hom.hom ≫ (Limits.kernel.ι q).hom.hom
    Function.Exact (overPointMap (Kbar := Kbar) inc) (overPointMap (Kbar := Kbar) q.hom.hom) ∧
      Function.Surjective (overPointMap (Kbar := Kbar) q.hom.hom) := by
  let _ : IsCommMonObj (T.obj.obj.X ⊗ U.obj.obj.X) := isCommMonObj_of_grpIso e
  let inc : T.obj.obj.X ⊗ U.obj.obj.X ⟶ G := e.inv.hom.hom ≫ (Limits.kernel.ι q).hom.hom
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · simp only [Set.mem_range]; constructor
    · intro hx
      obtain ⟨w, hw⟩ := (GroupScheme.exists_comp_kernel_ι_hom_iff (f := q) (Additive.toMul x)).mpr
        (congrArg Additive.toMul hx)
      exact ⟨Additive.ofMul (w ≫ e.hom.hom.hom), Additive.toMul.injective (by
        change (w ≫ e.hom.hom.hom) ≫ e.inv.hom.hom ≫ (Limits.kernel.ι q).hom.hom = Additive.toMul x
        rw [Category.assoc, ← Category.assoc e.hom.hom.hom, ← Grp.comp_hom_hom, Iso.hom_inv_id,
          Grp.id_hom_hom, Category.id_comp, hw])⟩
    · rintro ⟨w, hw⟩; rw [← hw]; apply Additive.toMul.injective
      change (Additive.toMul w ≫ e.inv.hom.hom ≫ (Limits.kernel.ι q).hom.hom) ≫ q.hom.hom = 1
      rw [Category.assoc, Category.assoc, TauCeti.GroupScheme.kernel_ι_comp_hom]
      simp [Hom.one_def]
  · have : LocallyOfFiniteType (q.hom.hom.left ≫ B.toOver.hom) := by
      rw [Over.w q.hom.hom]; exact ‹LocallyOfFiniteType G.hom›
    have hq_lft : LocallyOfFiniteType q.hom.hom.left := locallyOfFiniteType_of_comp q.hom.hom.left B.toOver.hom
    obtain ⟨xl, hxl⟩ := (Scheme.Hom.exists_comp_eq_iff_mem_range q.hom.hom.left (Additive.toMul y).left).mpr
      (hq_surj.surj _)
    exact ⟨Additive.ofMul (Over.homMk xl (by rw [← Over.w q.hom.hom, reassoc_of% hxl, Over.w (Additive.toMul y)])),
      Additive.toMul.injective (Over.OverMorphism.ext hxl)⟩

lemma abelianVariety_mulBy_nsmul {k : Type} [Field k] (B : AbelianVariety k)
    (L : Type) [Field L] [Algebra k L] (m : ℕ) (x : Additive (Over.mk (Spec.algebraMap k L) ⟶ B.toOver)) :
    Additive.ofMul (Additive.toMul x ≫ AbelianVariety.Hom.toOverHom (B.mulBy (m : ℤ))) = m • x := by
  have hpow (r : ℕ) : AbelianVariety.Hom.toOverHom ((𝟙 B : B ⟶ B) ^ r) =
      (𝟙 B.toOver : B.toOver ⟶ B.toOver) ^ r := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, AbelianVariety.Hom.toOverHom_mul, ih, AbelianVariety.Hom.toOverHom_id]; rfl
  have h_eq : AbelianVariety.Hom.toOverHom (B.mulBy (m : ℤ)) = (𝟙 B.toOver : B.toOver ⟶ B.toOver) ^ m := by
    rw [AbelianVariety.mulBy_eq_zpow, zpow_natCast]; exact hpow m
  let ψ : (B.toOver ⟶ B.toOver) →* (Over.mk (Spec.algebraMap k L) ⟶ B.toOver) :=
    { toFun := (Additive.toMul x ≫ ·), map_one' := comp_one _, map_mul' := fun y z ↦ comp_mul _ y z }
  have hx1 : ψ (𝟙 B.toOver) = Additive.toMul x := Category.comp_id (Additive.toMul x)
  have hxm : Additive.toMul x ≫ 𝟙 B.toOver ^ m = Additive.toMul x ^ m := by
    rw [← hx1, ← ψ.map_pow]; rfl
  rw [h_eq, hxm]; simp

private def postcompIsoMulEquiv {S : Scheme.{0}} (T : Over S) {G H : Grp (Over S)} (e : G ≅ H) :
    (T ⟶ G.X) ≃* (T ⟶ H.X) where
  toFun p := p ≫ e.hom.hom.hom
  invFun q := q ≫ e.inv.hom.hom
  left_inv p := by simp [Category.assoc, ← Grp.comp_hom_hom]
  right_inv q := by simp [Category.assoc, ← Grp.comp_hom_hom]
  map_mul' _ _ := by simp

private def torusOverIso {k K L : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] :
    (Over.map (Spec.algebraMap k K)).obj ((Spec (.of L)).asOver (Spec (.of K))) ≅
      Over.mk (Spec.algebraMap k L) :=
  Over.isoMk (Iso.refl _) (by
    erw [Category.id_comp]
    change Spec.algebraMap k L = Spec.algebraMap K L ≫ Spec.algebraMap k K
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun c ↦ IsScalarTower.algebraMap_apply k K L c)))

private def torusPointsSplit {k : Type} [Field k]
    (T : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)) {t : ℕ}
    (e : (Over.pullback (Spec.algebraMap k (AlgebraicClosure k))).mapGrp.obj T.obj.obj ≅
      SplitTorus.groupScheme (AlgebraicClosure k) (Fin t))
    (L : Type) [Field L] [Algebra k L] [Algebra (AlgebraicClosure k) L]
    [IsScalarTower k (AlgebraicClosure k) L] :
    (Over.mk (Spec.algebraMap k L) ⟶ T.obj.obj.X) ≃* (Fin t → Lˣ) :=
  let K := AlgebraicClosure k
  let sK := Spec.algebraMap k K
  let TL := (Spec (.of L)).asOver (Spec (.of K))
  let e0 : (Over.mk (Spec.algebraMap k L) ⟶ T.obj.obj.X) ≃* ((Over.map sK).obj TL ⟶ T.obj.obj.X) :=
    { toFun := fun p ↦ (torusOverIso (k := k) (K := K) (L := L)).hom ≫ p,
      invFun := fun q ↦ (torusOverIso (k := k) (K := K) (L := L)).inv ≫ q,
      left_inv := fun p ↦ by simp [← Category.assoc], right_inv := fun q ↦ by simp [← Category.assoc],
      map_mul' := fun _ _ ↦ by simp [MonObj.comp_mul] }
  (e0.trans (GroupScheme.baseChangePointMulEquiv sK T.obj.obj TL).symm).trans
    ((postcompIsoMulEquiv TL e).trans SplitTorus.schemePointsMulEquiv)

private lemma torusPointsSplit_comp {k : Type} [Field k]
    (T : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)) {t : ℕ}
    (e : (Over.pullback (Spec.algebraMap k (AlgebraicClosure k))).mapGrp.obj T.obj.obj ≅
      SplitTorus.groupScheme (AlgebraicClosure k) (Fin t))
    (Kbar : Type) [Field Kbar] [IsAlgClosed Kbar] [Algebra k Kbar]
    (x₀ : Over.mk (Spec.algebraMap k (AlgebraicClosure k)) ⟶ T.obj.obj.X) :
    let φK : AlgebraicClosure k →ₐ[k] Kbar := IsAlgClosed.lift
    let _ : Algebra (AlgebraicClosure k) Kbar := φK.toRingHom.toAlgebra
    let _ : IsScalarTower k (AlgebraicClosure k) Kbar :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (φK.commutes c).symm
    torusPointsSplit T e Kbar (algClosureLiftOver k Kbar ≫ x₀) =
      fun i ↦ Units.map φK.toMonoidHom (torusPointsSplit T e (AlgebraicClosure k) x₀ i) := by
  intro φK instAlg instTow
  let K := AlgebraicClosure k
  let sK := Spec.algebraMap k K
  let φKK : K →ₐ[K] Kbar := { toRingHom := φK.toRingHom, commutes' := fun _ ↦ rfl }
  let TK := (Spec (.of K)).asOver (Spec (.of K))
  let TKb := (Spec (.of Kbar)).asOver (Spec (.of K))
  let sφOver : TKb ⟶ TK := (Spec.map (CommRingCat.ofHom φKK.toRingHom)).asOver (Spec (.of K))
  let pK : TK ⟶ (SplitTorus.groupScheme K (Fin t)).X :=
    ((Over.mapPullbackAdj sK).homEquiv TK T.obj.obj.X)
      ((torusOverIso (k := k) (K := K) (L := K)).hom ≫ x₀) ≫ e.hom.hom.hom
  have hcompat :
      ((Over.mapPullbackAdj sK).homEquiv TKb T.obj.obj.X)
        ((torusOverIso (k := k) (K := K) (L := Kbar)).hom ≫ algClosureLiftOver k Kbar ≫ x₀) ≫ e.hom.hom.hom =
      sφOver ≫ pK := by
    dsimp only [pK]
    erw [← Category.assoc sφOver]
    congr 1
    rw [← Adjunction.homEquiv_naturality_left]
    congr 1
  dsimp only [torusPointsSplit, MulEquiv.trans_apply, postcompIsoMulEquiv, MulEquiv.coe_mk,
    Equiv.coe_fn_mk]
  erw [GroupScheme.baseChangePointMulEquiv_symm_apply, GroupScheme.baseChangePointMulEquiv_symm_apply, hcompat]
  exact SplitTorus.schemePointsMulEquiv_mapValue (R := K) φKK pK

lemma torus_kbar_torsion_lifts {k : Type} [Field k]
    (T : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hT : torusAffineGroupSchemeProperty k T) [IsCommMonObj T.obj.obj.X]
    (Kbar : Type) [Field Kbar] [IsAlgClosed Kbar] [Algebra k Kbar]
    {ℓ : ℕ} [Fact ℓ.Prime] (n : ℕ) (x : Additive (Over.mk (Spec.algebraMap k Kbar) ⟶ T.obj.obj.X))
    (hx : ℓ ^ n • x = 0) :
    ∃ x₀ : GeomPoints k T.obj.obj.X,
      Additive.ofMul (algClosureLiftOver k Kbar ≫ Additive.toMul x₀) = x := by
  obtain ⟨t, ⟨e⟩⟩ := exists_torus_split_algClosure k T hT
  let K := AlgebraicClosure k
  let φK : K →ₐ[k] Kbar := IsAlgClosed.lift
  let : Algebra K Kbar := φK.toRingHom.toAlgebra
  have : IsScalarTower k K Kbar := .of_algebraMap_eq fun c ↦ (φK.commutes c).symm
  have hxpow : (Additive.toMul x) ^ (ℓ ^ n) = 1 :=
    Additive.ofMul.injective (by simpa [nsmul_eq_smul] using hx)
  let u := torusPointsSplit T e Kbar (Additive.toMul x)
  have hu_pow (i : Fin t) : (u i) ^ (ℓ ^ n) = 1 := by
    have := congrArg (fun f : Fin t → Kbarˣ ↦ f i) (map_pow (torusPointsSplit T e Kbar) (Additive.toMul x) (ℓ ^ n))
    rw [hxpow, map_one] at this; exact this.symm
  have hln : ℓ ^ n ≠ 0 := pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero
  have hu_lift (i : Fin t) : ∃ c : K, φK c = (u i : Kbar) := by
    have hint : IsIntegral K (u i : Kbar) :=
      ⟨Polynomial.X ^ (ℓ ^ n) - 1, Polynomial.monic_X_pow_sub_C _ hln, by
        simp [← Units.val_pow_eq_pow_val, hu_pow i]⟩
    let L := IntermediateField.adjoin K {(u i : Kbar)}
    have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hint
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := L)).2
      ⟨(u i : Kbar), IntermediateField.mem_adjoin_simple_self K _⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose c hc using hu_lift
  let u₀ : Fin t → Kˣ := fun i ↦ Units.mk0 (c i) fun h0 ↦ one_ne_zero (by
    have h1 : φK ((c i) ^ (ℓ ^ n)) = φK 1 := by simp [map_pow, hc i, ← Units.val_pow_eq_pow_val, hu_pow i]
    have h2 : (c i) ^ (ℓ ^ n) = 1 := φK.injective h1
    have h0p : (0 : K) ^ (ℓ ^ n) = 0 := zero_pow hln
    rw [h0, h0p] at h2; exact h2.symm)
  let x₀ : GeomPoints k T.obj.obj.X := Additive.ofMul ((torusPointsSplit T e K).symm u₀)
  refine ⟨x₀, Additive.toMul.injective ((torusPointsSplit T e Kbar).injective ?_)⟩
  erw [torusPointsSplit_comp T e Kbar (Additive.toMul x₀)]
  funext i; apply Units.ext
  change φK (torusPointsSplit T e K (Additive.toMul x₀) i : K) = (u i : Kbar)
  rw [show Additive.toMul x₀ = (torusPointsSplit T e K).symm u₀ from rfl, MulEquiv.apply_symm_apply]
  exact hc i

end Lib.HilbertModularForms.Geometry.Engine.Compactification
