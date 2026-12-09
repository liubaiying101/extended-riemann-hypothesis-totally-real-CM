module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.ChevalleyDescentQuotientAux
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Descent.Proper
import TauCeti.AlgebraicGeometry.Geometrically.Descent
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel

/-!
# Quotient Descent and Abelian Variety Quotients (`ChevalleyDescentQuotient`)

Re-exports `exists_quotient_descentDatum` from `ChevalleyDescentQuotientAux` and proves
`exists_abelianVariety_quotient_of_effective_descent`: given an effective descent `B₀` of `DB`,
descends the abelian variety structure, the quotient homomorphism `q : G ⟶ B₀`, and the kernel
identification `kernel q ≅ L` to the ground field `k`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj TauCeti TauCeti.AlgebraicGeometry

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

attribute [local instance] Functor.grpObjObj

theorem exists_abelianVariety_quotient_of_effective_descent
    (k : Type) [Field k]
    (G L : Over (Spec (CommRingCat.of k))) [GrpObj G] [IsCommMonObj G] [GrpObj L]
    (j : L ⟶ G) [IsMonHom j]
    (B_K : TauCeti.AlgebraicGeometry.AbelianVariety (AlgebraicClosure k))
    (q_K : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).obj G ⟶
      B_K.toOver)
    [IsMonHom q_K] [Flat q_K.left] [Surjective q_K.left] [QuasiCompact q_K.left]
    (e_ker : Limits.kernel (Grp.ofHom q_K) ≅
      Grp.mk ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).obj L))
    (he_ker : e_ker.inv.hom.hom ≫ (Limits.kernel.ι (Grp.ofHom q_K)).hom.hom =
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).map j)
    (DB : TauCeti.DescentDatum
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))) B_K.toOver)
    (qHom : TauCeti.DescentDatum.Hom
      (TauCeti.DescentDatum.baseChange
        (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))) G) DB)
    (hqHom : qHom.hom = q_K)
    (B₀ : Over (Spec (CommRingCat.of k)))
    (gB : TauCeti.DescentDatum.Hom
      (TauCeti.DescentDatum.baseChange
        (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))) B₀) DB)
    [IsIso gB.hom] :
    ∃ (B : TauCeti.AlgebraicGeometry.AbelianVariety k) (q : Grp.mk G ⟶ Grp.mk B.toOver),
      Flat q.hom.hom.left ∧ Surjective q.hom.hom.left ∧ Nonempty (Limits.kernel q ≅ Grp.mk L) := by
  let K := AlgebraicClosure k; let S := Spec (CommRingCat.of k); let S' := Spec (CommRingCat.of K)
  let p : S' ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have : Algebra.IsAlgebraic k K := AlgebraicClosure.isAlgebraic k
  have hp_flat : Flat (Spec.map (CommRingCat.ofHom (algebraMap k K))) := inferInstance
  have : Flat p := hp_flat
  have : QuasiCompact p := inferInstance
  have : Surjective p := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  let q0 : G ⟶ B₀ := (gB.inv.comp qHom).descend
  let qK' : (Over.pullback p).obj G ⟶ (Over.pullback p).obj B₀ := (Over.pullback p).map q0
  have hqK' : qK' = q_K ≫ gB.inv.hom := by
    have h := congrArg TauCeti.DescentDatum.Hom.hom
      (TauCeti.DescentDatum.baseChangeHom_descend (gB.inv.comp qHom))
    rw [TauCeti.DescentDatum.baseChangeHom_hom, TauCeti.DescentDatum.Hom.comp_hom, hqHom] at h
    exact h
  have : IsIso gB.inv.hom.left := (Over.forget S').map_isIso gB.inv.hom
  have : Flat qK'.left := by rw [hqK', Over.comp_left]; infer_instance
  have : Surjective qK'.left := by rw [hqK', Over.comp_left]; infer_instance
  have : QuasiCompact qK'.left := by rw [hqK', Over.comp_left]; infer_instance
  have hq0_flat : Flat q0.left := by
    have : Flat (pullback.fst G.hom p ≫ q0.left) := by
      rw [show pullback.fst G.hom p ≫ q0.left = qK'.left ≫ pullback.fst B₀.hom p from
        (pullback.lift_fst _ _ _).symm]
      infer_instance
    exact Flat.of_comp_surjective (pullback.fst G.hom p) q0.left
  have hq0_surj : Surjective q0.left := ⟨fun b ↦ by
    obtain ⟨b', hb'⟩ := (pullback.fst B₀.hom p).surjective b
    obtain ⟨x, hx⟩ := qK'.left.surjective b'
    refine ⟨pullback.fst G.hom p x, ?_⟩
    rw [← Scheme.Hom.comp_apply, show pullback.fst G.hom p ≫ q0.left =
        qK'.left ≫ pullback.fst B₀.hom p from (pullback.lift_fst _ _ _).symm,
      Scheme.Hom.comp_apply, hx, hb']⟩
  let eB : B_K.toOver ≅ (Over.pullback p).obj B₀ := (asIso gB.hom).symm
  let grpB_K : GrpObj ((Over.pullback p).obj B₀) := GrpObj.ofIso eB
  have heB_mon : @IsMonHom _ _ _ B_K.toOver ((Over.pullback p).obj B₀) _ grpB_K.toMonObj
      gB.inv.hom := by
    rw [TauCeti.DescentDatum.Hom.inv_hom]
    exact isMonHom_ofIso eB
  have hqK'_mon : @IsMonHom _ _ _ ((Over.pullback p).obj G) ((Over.pullback p).obj B₀)
      (Functor.grpObjObj (F := Over.pullback p)).toMonObj grpB_K.toMonObj qK' := by
    let _ := grpB_K; have := heB_mon; rw [hqK']; infer_instance
  let eBB : (Over.pullback p).obj B₀ ⊗ (Over.pullback p).obj B₀ ≅ (Over.pullback p).obj (B₀ ⊗ B₀) :=
    Functor.Monoidal.μIso (Over.pullback p) B₀ B₀
  let eGG : (Over.pullback p).obj G ⊗ (Over.pullback p).obj G ≅ (Over.pullback p).obj (G ⊗ G) :=
    Functor.Monoidal.μIso (Over.pullback p) G G
  have hμ_q0 : (Over.pullback p).map (q0 ⊗ₘ q0) = eGG.inv ≫ (qK' ⊗ₘ qK') ≫ eBB.hom := by
    rw [Iso.eq_inv_comp]; exact (Functor.LaxMonoidal.μ_natural (Over.pullback p) q0 q0).symm
  have hμ_q0' : (Over.pullback p).map (q0 ⊗ₘ q0) ≫ eBB.inv = eGG.inv ≫ (qK' ⊗ₘ qK') := by
    rw [hμ_q0, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have : MorphismProperty.IsStableUnderComposition @Flat :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @Surjective :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @QuasiCompact :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : Flat ((Over.pullback p).map (q0 ⊗ₘ q0)).left := by
    rw [hμ_q0, Over.comp_left, Over.comp_left]
    have : Flat (qK' ⊗ₘ qK').left := by
      rw [Over.tensorHom_left]
      exact MorphismProperty.pullbackMap (P := @Flat) ‹_› ‹_› (Over.w qK').symm (Over.w qK').symm
    infer_instance
  have : Surjective ((Over.pullback p).map (q0 ⊗ₘ q0)).left := by
    rw [hμ_q0, Over.comp_left, Over.comp_left]
    have : Surjective (qK' ⊗ₘ qK').left := by
      rw [Over.tensorHom_left]
      exact MorphismProperty.pullbackMap (P := @Surjective) ‹_› ‹_› (Over.w qK').symm (Over.w qK').symm
    infer_instance
  have : QuasiCompact ((Over.pullback p).map (q0 ⊗ₘ q0)).left := by
    rw [hμ_q0, Over.comp_left, Over.comp_left]
    have : QuasiCompact (qK' ⊗ₘ qK').left := by
      rw [Over.tensorHom_left]
      exact MorphismProperty.pullbackMap (P := @QuasiCompact) ‹_› ‹_› (Over.w qK').symm (Over.w qK').symm
    infer_instance
  have hinv_qK' : ι[(Over.pullback p).obj G] ≫ qK' = qK' ≫ grpB_K.inv := by
    let _ := grpB_K
    simpa [Hom.inv_def] using GrpObj.inv_comp (𝟙 _) qK'
  obtain ⟨μB₀, hμB₀⟩ := exists_descend_of_comp_epi p (q0 ⊗ₘ q0) (eBB.inv ≫ grpB_K.mul) (μ[G] ≫ q0) (by
    let _ := grpB_K
    rw [← Category.assoc, hμ_q0', Category.assoc, ← hqK'_mon.mul_hom, ← Category.assoc,
      show eGG.inv ≫ μ[(Over.pullback p).obj G] = (Over.pullback p).map μ[G] from
        Iso.inv_hom_id_assoc eGG _,
      Functor.map_comp])
  obtain ⟨ιB₀, hιB₀⟩ := exists_descend_of_comp_epi p q0 grpB_K.inv (ι[G] ≫ q0) (by
    change qK' ≫ grpB_K.inv = (Over.pullback p).map (ι[G] ≫ q0)
    rw [← hinv_qK', Functor.map_comp]; rfl)
  have hμB₀_eq : (q0 ⊗ₘ q0) ≫ μB₀ = μ[G] ≫ q0 := (Over.pullback p).map_injective (by
    let _ := grpB_K
    rw [Functor.map_comp, hμB₀, ← Category.assoc, hμ_q0', Category.assoc, ← hqK'_mon.mul_hom,
      ← Category.assoc,
      show eGG.inv ≫ μ[(Over.pullback p).obj G] = (Over.pullback p).map μ[G] from
        Iso.inv_hom_id_assoc eGG _,
      Functor.map_comp])
  have hιB₀_eq : q0 ≫ ιB₀ = ι[G] ≫ q0 := (Over.pullback p).map_injective (by
    rw [Functor.map_comp, hιB₀, Functor.map_comp]; exact hinv_qK'.symm)
  have : Epi q0.left := Flat.epi_of_flat_of_surjective q0.left
  have : Epi q0 := Over.epi_of_epi_left q0
  have : Flat (q0 ⊗ₘ q0).left := by
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @Flat) hq0_flat hq0_flat (Over.w q0).symm (Over.w q0).symm
  have : Surjective (q0 ⊗ₘ q0).left := by
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @Surjective) hq0_surj hq0_surj (Over.w q0).symm (Over.w q0).symm
  have : Epi (q0 ⊗ₘ q0).left := Flat.epi_of_flat_of_surjective _
  have : Epi (q0 ⊗ₘ q0) := Over.epi_of_epi_left _
  have : Epi (𝟙_ (Over S) ◁ q0) := by
    have h := leftUnitor_naturality q0; rw [← Iso.eq_comp_inv] at h; rw [h]; infer_instance
  have : Epi (q0 ▷ 𝟙_ (Over S)) := by
    have h := rightUnitor_naturality q0; rw [← Iso.eq_comp_inv] at h; rw [h]; infer_instance
  have : Flat ((q0 ⊗ₘ q0) ⊗ₘ q0).left := by
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @Flat) ‹_› hq0_flat (Over.w (q0 ⊗ₘ q0)).symm (Over.w q0).symm
  have : Surjective ((q0 ⊗ₘ q0) ⊗ₘ q0).left := by
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @Surjective) ‹_› hq0_surj (Over.w (q0 ⊗ₘ q0)).symm (Over.w q0).symm
  have : Epi ((q0 ⊗ₘ q0) ⊗ₘ q0).left := Flat.epi_of_flat_of_surjective _
  have : Epi ((q0 ⊗ₘ q0) ⊗ₘ q0) := Over.epi_of_epi_left _
  let grpB₀ : GrpObj B₀ :=
    { one := η[G] ≫ q0
      mul := μB₀
      inv := ιB₀
      one_mul := (cancel_epi (𝟙_ _ ◁ q0)).1 (by
        rw [← Category.assoc,
          show (𝟙_ _ ◁ q0) ≫ (η[G] ≫ q0) ▷ B₀ = η[G] ▷ G ≫ (q0 ⊗ₘ q0) by
            rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
              Category.comp_id, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp],
          Category.assoc, hμB₀_eq, ← Category.assoc, MonObj.one_mul, leftUnitor_naturality])
      mul_one := (cancel_epi (q0 ▷ 𝟙_ _)).1 (by
        rw [← Category.assoc,
          show (q0 ▷ 𝟙_ _) ≫ B₀ ◁ (η[G] ≫ q0) = G ◁ η[G] ≫ (q0 ⊗ₘ q0) by
            rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
              Category.comp_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp],
          Category.assoc, hμB₀_eq, ← Category.assoc, MonObj.mul_one, rightUnitor_naturality])
      mul_assoc := (cancel_epi ((q0 ⊗ₘ q0) ⊗ₘ q0)).1 (by
        have h1 : ((q0 ⊗ₘ q0) ⊗ₘ q0) ≫ (μB₀ ▷ B₀) ≫ μB₀ = ((μ[G] ▷ G) ≫ μ[G]) ≫ q0 := by
          rw [← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, hμB₀_eq,
            show (μ[G] ≫ q0) ⊗ₘ q0 = (μ[G] ▷ G) ≫ (q0 ⊗ₘ q0) by
              rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp],
            Category.assoc, hμB₀_eq]; simp only [Category.assoc]
        have h2 : ((q0 ⊗ₘ q0) ⊗ₘ q0) ≫ (α_ B₀ B₀ B₀).hom ≫ (B₀ ◁ μB₀) ≫ μB₀ =
            ((α_ G G G).hom ≫ (G ◁ μ[G]) ≫ μ[G]) ≫ q0 := by
          rw [associator_naturality_assoc, ← Category.assoc (q0 ⊗ₘ q0 ⊗ₘ q0), ← id_tensorHom,
            tensorHom_comp_tensorHom, Category.comp_id, hμB₀_eq,
            show q0 ⊗ₘ (μ[G] ≫ q0) = (G ◁ μ[G]) ≫ (q0 ⊗ₘ q0) by
              rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp],
            Category.assoc, hμB₀_eq]; simp only [Category.assoc]
        rw [h1, h2, MonObj.mul_assoc])
      left_inv := (cancel_epi q0).1 (by
        rw [← Category.assoc, comp_lift, hιB₀_eq, Category.comp_id,
          show lift (ι[G] ≫ q0) q0 = lift ι[G] (𝟙 G) ≫ (q0 ⊗ₘ q0) by
            apply CartesianMonoidalCategory.hom_ext <;> simp,
          Category.assoc, hμB₀_eq, GrpObj.left_inv_assoc,
          ← toUnit_unique (q0 ≫ toUnit B₀) (toUnit G), Category.assoc])
      right_inv := (cancel_epi q0).1 (by
        rw [← Category.assoc, comp_lift, hιB₀_eq, Category.comp_id,
          show lift q0 (ι[G] ≫ q0) = lift (𝟙 G) ι[G] ≫ (q0 ⊗ₘ q0) by
            apply CartesianMonoidalCategory.hom_ext <;> simp,
          Category.assoc, hμB₀_eq, GrpObj.right_inv_assoc,
          ← toUnit_unique (q0 ≫ toUnit B₀) (toUnit G), Category.assoc]) }
  let _ := grpB₀
  have hB₀_prop : IsProper B₀.hom := gB.mem_of_descendsAlong (P := @IsProper) B_K.isProper
  have hB₀_gi : GeometricallyIntegral B₀.hom := by
    have hpb_B₀ : IsPullback B_K.toOver.hom (inv gB.hom.left ≫ pullback.fst B₀.hom p) p B₀.hom :=
      (IsPullback.of_hasPullback B₀.hom p).flip.of_iso (asIso gB.hom.left) (Iso.refl _)
        (Iso.refl _) (Iso.refl _) (by simp [Over.w gB.hom, p]) (by simp) (by simp) (by simp)
    exact MorphismProperty.of_isPullback_of_descendsAlong (Q := @Surjective) hpb_B₀ inferInstance
      B_K.geometricallyIntegral
  let B : TauCeti.AlgebraicGeometry.AbelianVariety k :=
    { toOver := B₀, grpObj := grpB₀, isProper := hB₀_prop, geometricallyIntegral := hB₀_gi }
  have hq0_mon : @IsMonHom _ _ _ G B.toOver _ B.grpObj.toMonObj q0 := ⟨rfl, hμB₀_eq.symm⟩
  let q : Grp.mk G ⟶ Grp.mk B.toOver := Grp.homMk q0
  let jGrp : Grp.mk L ⟶ Grp.mk G := Grp.homMk j
  have hkill : jGrp ≫ q = 0 := by
    have hsub : (Over.pullback p).map (j ≫ q0) =
        (Over.pullback p).map (toUnit L ≫ grpB₀.one) := by
      rw [Functor.map_comp, show (Over.pullback p).map q0 = qK' from rfl, hqK']
      have hjk : ((Over.pullback p).map j) ≫ q_K = toUnit _ ≫ η[B_K.toOver] := by
        rw [← he_ker, Category.assoc]
        have hk := TauCeti.GroupScheme.kernel_ι_comp_hom (Grp.ofHom q_K)
        change _ ≫ (Limits.kernel.ι (Grp.ofHom q_K)).hom.hom ≫ (Grp.ofHom q_K).hom.hom = _
        rw [hk]; simp [Hom.one_def, ← Category.assoc]
      rw [← Category.assoc, hjk, Category.assoc,
        show η[B_K.toOver] ≫ gB.inv.hom = grpB_K.one from heB_mon.one_hom]
      have hq_one : (Over.pullback p).map (η[G] ≫ q0) =
          (Functor.Monoidal.εIso (Over.pullback p)).inv ≫ grpB_K.one := by
        rw [Functor.map_comp, Iso.eq_inv_comp, ← Category.assoc,
          show (Functor.Monoidal.εIso (Over.pullback p)).hom ≫ (Over.pullback p).map η[G] =
            η[(Over.pullback p).obj G] from rfl,
          show (Over.pullback p).map q0 = qK' from rfl]
        exact hqK'_mon.one_hom
      rw [Functor.map_comp, show grpB₀.one = η[G] ≫ q0 from rfl, hq_one, ← Category.assoc]
      congr 1; exact toUnit_unique _ _
    apply (Grp.forget (Over S)).map_injective
    apply (Over.pullback p).map_injective
    exact hsub
  let φ : Grp.mk L ⟶ Limits.kernel q := Limits.kernel.lift q jGrp hkill
  have hφ_ι : φ ≫ Limits.kernel.ι q = jGrp := Limits.kernel.lift_ι _ _ _
  have hη_K : (Over.pullback p).map grpB₀.one =
      (Functor.Monoidal.εIso (Over.pullback p)).inv ≫ η[B_K.toOver] ≫ gB.inv.hom := by
    rw [show grpB₀.one = η[G] ≫ q0 from rfl, Functor.map_comp, Iso.eq_inv_comp,
      ← Category.assoc,
      show (Functor.Monoidal.εIso (Over.pullback p)).hom ≫ (Over.pullback p).map η[G] =
        η[(Over.pullback p).obj G] from rfl,
      show (Over.pullback p).map q0 = qK' from rfl, hqK'_mon.one_hom, ← heB_mon.one_hom]
  have hpb_ker : IsPullback ((Over.pullback p).map (Limits.kernel.ι q).hom.hom).left
      ((Over.pullback p).obj (Limits.kernel q).X).hom qK'.left
      (η[B_K.toOver] ≫ gB.inv.hom).left := by
    have hpb₁ := ((TauCeti.GroupScheme.isPullback_kernel_hom q).map (Over.pullback p)).map
      (Over.forget S')
    refine hpb₁.of_iso (Iso.refl _) (Iso.refl _)
      ((Over.forget S').mapIso (Functor.Monoidal.εIso (Over.pullback p)).symm) (Iso.refl _)
      (by simp) ?_ (by simp; rfl) (by simp [hη_K])
    simp only [Iso.refl_hom, Category.id_comp]
    rw [← Over.w (toUnit ((Over.pullback p).obj (Limits.kernel q).X)), Over.tensorUnit_hom]
    simp only [S', K]
    change ((Over.pullback p).map (toUnit _) ≫ (Functor.Monoidal.εIso (Over.pullback p)).inv).left =
      (toUnit ((Over.pullback p).obj (Limits.kernel q).X)).left
    exact congrArg CommaMorphism.left (toUnit_unique _ _)
  have hpb_kerK : IsPullback (Limits.kernel.ι (Grp.ofHom q_K)).hom.hom.left
      (Limits.kernel (Grp.ofHom q_K)).X.hom qK'.left (η[B_K.toOver] ≫ gB.inv.hom).left := by
    have h0 := TauCeti.GroupScheme.isPullback_kernel_left (Grp.ofHom q_K)
    refine h0.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso gB.inv.hom.left)
      (by simp) (by simp)
      (by simp only [Iso.refl_hom, Category.id_comp, asIso_hom]; rw [hqK', Over.comp_left]; rfl)
      (by simp)
  have hiso_φ_left : IsIso ((Over.pullback p).map φ.hom.hom).left := by
    let ψ_inv : (Limits.kernel (Grp.ofHom q_K)).X.left ⟶ ((Over.pullback p).obj (Limits.kernel q).X).left :=
      hpb_ker.lift (Limits.kernel.ι (Grp.ofHom q_K)).hom.hom.left
        (Limits.kernel (Grp.ofHom q_K)).X.hom (hpb_kerK.w)
    let ψ_hom : ((Over.pullback p).obj (Limits.kernel q).X).left ⟶ (Limits.kernel (Grp.ofHom q_K)).X.left :=
      hpb_kerK.lift ((Over.pullback p).map (Limits.kernel.ι q).hom.hom).left
        ((Over.pullback p).obj (Limits.kernel q).X).hom (hpb_ker.w)
    have hcomp1 : ((Over.pullback p).map φ.hom.hom).left ≫ ψ_hom = e_ker.inv.hom.hom.left := by
      apply hpb_kerK.hom_ext
      · rw [Category.assoc, hpb_kerK.lift_fst, ← Over.comp_left, ← Functor.map_comp,
          show φ.hom.hom ≫ (Limits.kernel.ι q).hom.hom = j from congrArg (fun x ↦ x.hom.hom) hφ_ι,
          ← he_ker, Over.comp_left]
      · rw [Category.assoc, hpb_kerK.lift_snd]; simp [Over.w, p]
    have : IsIso e_ker.inv.hom.hom := (Grp.forget (Over S')).map_isIso e_ker.inv
    have : IsIso e_ker.inv.hom.hom.left := (Over.forget S').map_isIso e_ker.inv.hom.hom
    have hφ_iso : IsIso (((Over.pullback p).map φ.hom.hom).left ≫ ψ_hom) := by
      rw [hcomp1]; infer_instance
    have hψ_iso : IsIso ψ_hom :=
      ⟨⟨ψ_inv, hpb_ker.hom_ext (by simp [ψ_hom, ψ_inv]) (by simp [ψ_hom, ψ_inv]),
              hpb_kerK.hom_ext (by simp [ψ_hom, ψ_inv]) (by simp [ψ_hom, ψ_inv])⟩⟩
    exact IsIso.of_isIso_comp_right _ ψ_hom
  have : IsIso ((Over.pullback p).map φ.hom.hom) :=
    ⟨⟨Over.homMk (inv ((Over.pullback p).map φ.hom.hom).left) (by
        rw [IsIso.inv_comp_eq]; exact (Over.w ((Over.pullback p).map φ.hom.hom)).symm),
      by ext1; simp, by ext1; simp⟩⟩
  have : IsIso φ.hom.hom := isIso_of_reflects_iso φ.hom.hom (Over.pullback p)
  have : IsMonHom (inv φ.hom.hom) :=
    { one_hom := by rw [IsIso.comp_inv_eq]; exact (IsMonHom.one_hom (f := φ.hom.hom)).symm
      mul_hom := by
        rw [IsIso.comp_inv_eq, Category.assoc, IsMonHom.mul_hom (f := φ.hom.hom),
          ← Category.assoc, tensorHom_comp_tensorHom]
        simp }
  let e : Limits.kernel q ≅ Grp.mk L :=
    { hom := Grp.homMk (inv φ.hom.hom)
      inv := φ
      hom_inv_id := by apply (Grp.forget (Over S)).map_injective; simp; rfl
      inv_hom_id := by apply (Grp.forget (Over S)).map_injective; simp; rfl }
  exact ⟨B, q, hq0_flat, hq0_surj, ⟨e⟩⟩

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
