module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMulChartsPb
public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupTransHelpers
import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMulChartsLeftMul
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

namespace StrictBirationalGroupLaw

variable {S : Scheme.{u}} {X : Over S}

lemma exists_z_of_leftTrans_target [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X) (hDense : HasFiberwiseDenseSections X)
    {T₀ : Scheme.{u}} (t₀ : T₀) (t : T₀ ⟶ S)
    (x₁ : Spec (T₀.residueField t₀) ⟶ (pbScheme X (T₀.fromSpecResidueField t₀ ≫ t)).left)
    (hx₁ : x₁ ≫ (pbScheme X (T₀.fromSpecResidueField t₀ ≫ t)).hom = 𝟙 _)
    (b : OverSection X)
    (hb_tgt : (x₁ ≫ pbπX X (T₀.fromSpecResidueField t₀ ≫ t)) default ∈ (L.leftTrans b).target) :
    ∃ z : OverSection X,
      (x₁ ≫ pbπX X (T₀.fromSpecResidueField t₀ ≫ t)) default ∈
        (transShift L none (some b) z).source := by
  let s := T₀.fromSpecResidueField t₀ ≫ t
  let X_K := pbScheme X s; let πX := pbπX X s; let πXX := pbπXX X s
  let x₁_X := x₁ ≫ πX
  have hx₁_X : x₁_X ≫ X.hom = s := by
    dsimp only [x₁_X]; rw [Category.assoc, pullback.condition,
      show pullback.snd X.hom s = X_K.hom from rfl, ← Category.assoc, hx₁, Category.id_comp]
  let x₁_lt : Spec (T₀.residueField t₀) ⟶ (L.leftTrans b).target.toScheme :=
    IsOpenImmersion.lift (L.leftTrans b).target.ι x₁_X
      (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim u default]; exact hb_tgt)
  have hx₁_lt : x₁_lt ≫ (L.leftTrans b).target.ι = x₁_X := IsOpenImmersion.lift_fac _ _ _
  let u₀_src : Spec (T₀.residueField t₀) ⟶ (L.leftTrans b).source.toScheme :=
    x₁_lt ≫ (L.leftTrans b).iso.inv
  let u₀_X : Spec (T₀.residueField t₀) ⟶ X.left := u₀_src ≫ (L.leftTrans b).source.ι
  have hu₀_X : u₀_X ≫ X.hom = s := by
    dsimp only [u₀_X, u₀_src]
    rw [Category.assoc, Category.assoc,
      show (L.leftTrans b).iso.inv ≫ (L.leftTrans b).source.ι ≫ X.hom =
        (L.leftTrans b).target.ι ≫ X.hom from (L.leftTrans b).symm.over,
      ← Category.assoc, hx₁_lt, hx₁_X]
  let u₀ := pbSec X u₀_X hu₀_X
  have hu₀ : u₀ ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _
  let b_K := pbSec X (s ≫ b.1) (by rw [Category.assoc, b.2, Category.comp_id])
  have hb_K : b_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _
  let lu := leftMulIso L s u₀ hu₀
  let Uy0 := leftMulSrc L s u₀ hu₀; let Vy := leftMulTgt L s u₀ hu₀
  let W₁ := leftGraph (X := X_K) ⟨x₁, hx₁⟩ ⁻¹ᵁ (πXX ⁻¹ᵁ L.rightShear.source)
  let W₂ := leftGraph (X := X_K) ⟨u₀, hu₀⟩ ⁻¹ᵁ (πXX ⁻¹ᵁ (L.leftShear.source ⊓ L.rightShear.source))
  let W₃_tgt := leftGraph (X := X_K) ⟨b_K, hb_K⟩ ⁻¹ᵁ (πXX ⁻¹ᵁ L.leftShear.source)
  let W₃ := Uy0.ι ''ᵁ ((lu.hom ≫ Vy.ι) ⁻¹ᵁ W₃_tgt)
  have hW₁_dense : Dense W₁.carrier := dense_leftGraph_pb s x₁ hx₁ L.leftXDense_rightShear_source
  have hW₂_dense : Dense W₂.carrier :=
    dense_leftGraph_pb s u₀ hu₀ (L.leftXDense_leftShear_source.inf L.leftXDense_rightShear_source)
  have hW₃_tgt_dense : Dense W₃_tgt.carrier := dense_leftGraph_pb s b_K hb_K L.leftXDense_leftShear_source
  have hUy0_dense : Dense Uy0.carrier := dense_leftGraph_pb s u₀ hu₀ L.leftXDense_leftShear_source
  have : IsIso lu.hom := Iso.isIso_hom lu
  have : IsOpenImmersion (lu.hom ≫ Vy.ι) := inferInstance
  have hW₃_dense : Dense W₃.carrier :=
    dense_image_opens hUy0_dense (hW₃_tgt_dense.preimage (lu.hom ≫ Vy.ι).isOpenEmbedding.isOpenMap)
  have hWz_dense := dense_opens_inter_three hW₁_dense hW₂_dense hW₃_dense
  have hWz_ne : Nonempty (W₁ ⊓ W₂ ⊓ W₃ : X_K.left.Opens) :=
    let ⟨z₀, hz₀⟩ := hWz_dense.inter_open_nonempty _ isOpen_univ ⟨x₁ default, trivial⟩
    ⟨⟨z₀, hz₀.2⟩⟩
  obtain ⟨z, hz⟩ := exists_section_of_nonempty_fiberBaseChange X hDense t t₀ (W₁ ⊓ W₂ ⊓ W₃) hWz_ne
  let z_K := pbSec X (s ≫ z.1) (by rw [Category.assoc, z.2, Category.comp_id])
  have hz_K : z_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _
  let z_X := s ≫ z.1
  have hz_X : z_X ≫ X.hom = s := by dsimp only [z_X]; rw [Category.assoc, z.2, Category.comp_id]
  let b_X := s ≫ b.1
  have hb_X : b_X ≫ X.hom = s := by dsimp only [b_X]; rw [Category.assoc, b.2, Category.comp_id]
  have hpt1 : z_K default ∈ W₁ := hz.1.1
  have hpt2 : z_K default ∈ W₂ := hz.1.2
  have hpt3 : z_K default ∈ W₃ := hz.2
  have hz_Uy0 : z_K default ∈ Uy0 := hpt2.1
  let z_Uy0 : Spec (T₀.residueField t₀) ⟶ Uy0.toScheme :=
    IsOpenImmersion.lift Uy0.ι z_K (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim u default]; exact hz_Uy0)
  have hz_Uy0_ι : z_Uy0 ≫ Uy0.ι = z_K := IsOpenImmersion.lift_fac _ _ _
  let w_K : Spec (T₀.residueField t₀) ⟶ X_K.left := z_Uy0 ≫ lu.hom ≫ Vy.ι
  let w_X : Spec (T₀.residueField t₀) ⟶ X.left := w_K ≫ πX
  have hw_K : w_K ≫ X_K.hom = 𝟙 _ := by
    dsimp only [w_K, lu, Vy]; rw [Category.assoc, Category.assoc, leftMulIso_over, ← Category.assoc, hz_Uy0_ι, hz_K]
  have hw_X : w_X ≫ X.hom = s := by
    dsimp only [w_X]; rw [Category.assoc, pullback.condition,
      show pullback.snd X.hom s = X_K.hom from rfl, ← Category.assoc, hw_K, Category.id_comp]
  have hlg_rg : ∀ (a c : Spec (T₀.residueField t₀) ⟶ X_K.left) (ha : a ≫ X_K.hom = 𝟙 _) (hc : c ≫ X_K.hom = 𝟙 _)
      (ov : OverSection X) (hov : c ≫ πX = s ≫ ov.1),
      c ≫ leftGraph (X := X_K) ⟨a, ha⟩ ≫ πXX = (a ≫ πX) ≫ rightGraph ov := fun a c ha hc ov hov ↦ by
    apply pullback.hom_ext
    · dsimp only [πXX]
      rw [Category.assoc, Category.assoc, show pullback.fst X.hom X.hom = prodFst X from rfl, pbπXX_fst,
        reassoc_of% (show leftGraph (X := X_K) ⟨a, ha⟩ ≫ prodFst X_K = X_K.hom ≫ a from pullback.lift_fst _ _ _),
        Category.assoc, reassoc_of% hc, Category.assoc,
        show rightGraph ov ≫ prodFst X = 𝟙 _ from pullback.lift_fst _ _ _, Category.comp_id]
    · dsimp only [πXX]
      rw [Category.assoc, Category.assoc, show pullback.snd X.hom X.hom = prodSnd X from rfl, pbπXX_snd,
        reassoc_of% (show leftGraph (X := X_K) ⟨a, ha⟩ ≫ prodSnd X_K = 𝟙 _ from pullback.lift_snd _ _ _),
        hov, Category.assoc, Category.assoc (a ≫ πX),
        show rightGraph ov ≫ prodSnd X = X.hom ≫ ov.1 from pullback.lift_snd _ _ _,
        ← Category.assoc (a ≫ πX),
        show (a ≫ πX) ≫ X.hom = s from by
          rw [Category.assoc, pullback.condition, show pullback.snd X.hom s = X_K.hom from rfl, ← Category.assoc, ha, Category.id_comp]]
      rfl
  have hx₁_rg_eq : x₁_X ≫ rightGraph z = pullback.lift x₁_X z_X (hx₁_X.trans hz_X.symm) := by
    apply pullback.hom_ext
    · rw [Category.assoc, show rightGraph z ≫ pullback.fst X.hom X.hom = 𝟙 _ from pullback.lift_fst _ _ _, Category.comp_id, pullback.lift_fst]
    · rw [Category.assoc, show rightGraph z ≫ pullback.snd X.hom X.hom = X.hom ≫ z.1 from pullback.lift_snd _ _ _, reassoc_of% hx₁_X, pullback.lift_snd]
  have hu₀_rg_eq : u₀_X ≫ rightGraph z = pullback.lift u₀_X z_X (hu₀_X.trans hz_X.symm) := by
    apply pullback.hom_ext
    · rw [Category.assoc, show rightGraph z ≫ pullback.fst X.hom X.hom = 𝟙 _ from pullback.lift_fst _ _ _, Category.comp_id, pullback.lift_fst]
    · rw [Category.assoc, show rightGraph z ≫ pullback.snd X.hom X.hom = X.hom ≫ z.1 from pullback.lift_snd _ _ _, reassoc_of% hu₀_X, pullback.lift_snd]
  have hw_lg_eq : w_X ≫ leftGraph b = pullback.lift b_X w_X (hb_X.trans hw_X.symm) := by
    apply pullback.hom_ext
    · rw [Category.assoc, show leftGraph b ≫ pullback.fst X.hom X.hom = X.hom ≫ b.1 from pullback.lift_fst _ _ _, reassoc_of% hw_X, pullback.lift_fst]
    · rw [Category.assoc, show leftGraph b ≫ pullback.snd X.hom X.hom = 𝟙 _ from pullback.lift_snd _ _ _, Category.comp_id, pullback.lift_snd]
  have hu₀_lg_eq : u₀_X ≫ leftGraph b = pullback.lift b_X u₀_X (hb_X.trans hu₀_X.symm) := by
    apply pullback.hom_ext
    · rw [Category.assoc, show leftGraph b ≫ pullback.fst X.hom X.hom = X.hom ≫ b.1 from pullback.lift_fst _ _ _, reassoc_of% hu₀_X, pullback.lift_fst]
    · rw [Category.assoc, show leftGraph b ≫ pullback.snd X.hom X.hom = 𝟙 _ from pullback.lift_snd _ _ _, Category.comp_id, pullback.lift_snd]
  have hx₁_rt : x₁_X default ∈ (L.rightTrans z).source := by
    rw [L.rightTrans_source]
    change (x₁_X ≫ rightGraph z) default ∈ L.rightShear.source
    rw [← hlg_rg x₁ z_K hx₁ hz_K z (pbSec_πX _ _ _), Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact hpt1
  have hu₀_rt : u₀_X default ∈ (L.rightTrans z).source := by
    rw [L.rightTrans_source]
    change (u₀_X ≫ rightGraph z) default ∈ L.rightShear.source
    have hu₀_eq_X : u₀ ≫ πX = u₀_X := pbSec_πX _ _ _
    rw [← hu₀_eq_X, ← hlg_rg u₀ z_K hu₀ hz_K z (pbSec_πX _ _ _), Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact hpt2.2
  have hw_lt : w_X default ∈ (L.leftTrans b).source := by
    obtain ⟨q, hq3, hqw⟩ := hpt3
    have hq_eq : q = z_Uy0 default := Uy0.ι.isOpenEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply, hz_Uy0_ι]; exact hqw)
    have hw_mem : w_K default ∈ W₃_tgt := by
      change (z_Uy0 ≫ lu.hom ≫ Vy.ι) default ∈ W₃_tgt
      rw [Scheme.Hom.comp_apply, ← hq_eq]; exact hq3
    rw [L.leftTrans_source]
    change (w_X ≫ leftGraph b) default ∈ L.leftShear.source
    have hw_b : w_K ≫ leftGraph (X := X_K) ⟨b_K, hb_K⟩ ≫ πXX = w_X ≫ leftGraph b := by
      apply pullback.hom_ext
      · dsimp only [πXX]
        rw [Category.assoc, Category.assoc, Category.assoc (leftGraph (X := X_K) ⟨b_K, hb_K⟩),
          show pullback.fst X.hom X.hom = prodFst X from rfl, pbπXX_fst,
          reassoc_of% (show leftGraph (X := X_K) ⟨b_K, hb_K⟩ ≫ prodFst X_K = X_K.hom ≫ b_K from pullback.lift_fst _ _ _),
          Category.assoc,
          reassoc_of% (show z_Uy0 ≫ lu.hom ≫ Vy.ι ≫ X_K.hom = 𝟙 _ by
            change w_K ≫ X_K.hom = 𝟙 _ at hw_K
            simpa only [w_K, Category.assoc] using hw_K), pbSec_πX, Category.assoc w_X,
          show leftGraph b ≫ prodFst X = X.hom ≫ b.1 from pullback.lift_fst _ _ _, reassoc_of% hw_X]
      · dsimp only [πXX]
        rw [Category.assoc, Category.assoc, Category.assoc (leftGraph (X := X_K) ⟨b_K, hb_K⟩),
          show pullback.snd X.hom X.hom = prodSnd X from rfl, pbπXX_snd,
          reassoc_of% (show leftGraph (X := X_K) ⟨b_K, hb_K⟩ ≫ prodSnd X_K = 𝟙 _ from pullback.lift_snd _ _ _),
          Category.assoc w_X,
          show leftGraph b ≫ prodSnd X = 𝟙 _ from pullback.lift_snd _ _ _, Category.comp_id]; rfl
    rw [← hw_b, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact hw_mem
  obtain ⟨hrL, hmulL⟩ := L.leftTrans_eq_mul b
  obtain ⟨hrR, hmulR⟩ := L.rightTrans_eq_mul z
  let u₀_lt : Spec (T₀.residueField t₀) ⟶ (L.leftTrans b).source.toScheme :=
    IsOpenImmersion.lift (L.leftTrans b).source.ι u₀_X
      (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim u default]; exact (u₀_src default).2)
  have hu₀_lt_ι : u₀_lt ≫ (L.leftTrans b).source.ι = u₀_X := IsOpenImmersion.lift_fac _ _ _
  have hu₀_lt_eq : u₀_lt = u₀_src := by
    rw [← cancel_mono (L.leftTrans b).source.ι, hu₀_lt_ι]
  let x₁_rt_hom : Spec (T₀.residueField t₀) ⟶ (L.rightTrans z).source.toScheme :=
    IsOpenImmersion.lift (L.rightTrans z).source.ι x₁_X
      (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim u default]; exact hx₁_rt)
  have hx₁_rt_ι : x₁_rt_hom ≫ (L.rightTrans z).source.ι = x₁_X := IsOpenImmersion.lift_fac _ _ _
  let u₀_rt_hom : Spec (T₀.residueField t₀) ⟶ (L.rightTrans z).source.toScheme :=
    IsOpenImmersion.lift (L.rightTrans z).source.ι u₀_X
      (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim u default]; exact hu₀_rt)
  have hu₀_rt_ι : u₀_rt_hom ≫ (L.rightTrans z).source.ι = u₀_X := IsOpenImmersion.lift_fac _ _ _
  let w_lt_hom : Spec (T₀.residueField t₀) ⟶ (L.leftTrans b).source.toScheme :=
    IsOpenImmersion.lift (L.leftTrans b).source.ι w_X
      (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim u default]; exact hw_lt)
  have hw_lt_ι : w_lt_hom ≫ (L.leftTrans b).source.ι = w_X := IsOpenImmersion.lift_fac _ _ _
  let m₁ := u₀_lt ≫ IsOpenImmersion.lift L.mulDom.ι ((L.leftTrans b).source.ι ≫ leftGraph b) hrL
  let mL := x₁_rt_hom ≫ IsOpenImmersion.lift L.mulDom.ι ((L.rightTrans z).source.ι ≫ rightGraph z) hrR
  let m₂ := u₀_rt_hom ≫ IsOpenImmersion.lift L.mulDom.ι ((L.rightTrans z).source.ι ≫ rightGraph z) hrR
  let mR := w_lt_hom ≫ IsOpenImmersion.lift L.mulDom.ι ((L.leftTrans b).source.ι ≫ leftGraph b) hrL
  have hm₁ : m₁ ≫ L.mulDom.ι = pullback.lift b_X u₀_X (hb_X.trans hu₀_X.symm) := by
    dsimp only [m₁]; rw [Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc,
      hu₀_lt_ι, hu₀_lg_eq]
  have hm₂ : m₂ ≫ L.mulDom.ι = pullback.lift u₀_X z_X (hu₀_X.trans hz_X.symm) := by
    dsimp only [m₂]; rw [Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc, hu₀_rt_ι, hu₀_rg_eq]
  have hm₁_mul : m₁ ≫ L.mulHom = x₁_X := by
    dsimp only [m₁]; rw [Category.assoc, ← hmulL, ← Category.assoc, hu₀_lt_eq]
    dsimp only [u₀_src]; rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hx₁_lt]
  have hm₂_mul : m₂ ≫ L.mulHom = w_X := by
    have hu₀_eq_X : u₀ ≫ πX = u₀_X := pbSec_πX _ _ _
    have h_uz_eq : (z_Uy0 ≫ (leftMulSrc L s u₀ hu₀).ι ≫ leftGraph (X := X_K) ⟨u₀, hu₀⟩) ≫ πXX =
        pullback.lift u₀_X z_X (hu₀_X.trans hz_X.symm) := by
      dsimp only [Uy0] at hz_Uy0_ι
      simp only [Category.assoc]
      rw [← Category.assoc z_Uy0, hz_Uy0_ι, hlg_rg u₀ z_K hu₀ hz_K z (pbSec_πX _ _ _), hu₀_eq_X, hu₀_rg_eq]
    have hr_uz : Set.range ((z_Uy0 ≫ (leftMulSrc L s u₀ hu₀).ι ≫ leftGraph (X := X_K) ⟨u₀, hu₀⟩) ≫ πXX) ⊆
        Set.range L.mulDom.ι := by
      rw [h_uz_eq, ← hm₂]; rintro _ ⟨u, rfl⟩; exact ⟨_, rfl⟩
    have hm₂_eq : m₂ = IsOpenImmersion.lift L.mulDom.ι
        ((z_Uy0 ≫ (leftMulSrc L s u₀ hu₀).ι ≫ leftGraph (X := X_K) ⟨u₀, hu₀⟩) ≫ πXX) hr_uz := by
      rw [← cancel_mono L.mulDom.ι, hm₂, IsOpenImmersion.lift_fac, h_uz_eq]
    simp only [w_X, w_K, lu, Vy, Category.assoc]
    rw [hm₂_eq, ← leftMulIso_mul L s u₀ hu₀ z_Uy0 hr_uz]
  have hmL : mL ≫ L.mulDom.ι = pullback.lift (m₁ ≫ L.mulHom) z_X (by
      rw [hm₁_mul]; exact hx₁_X.trans hz_X.symm) := by
    dsimp only [mL]; rw [Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc, hx₁_rt_ι, hx₁_rg_eq]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, pullback.lift_fst, hm₁_mul]
    · rw [pullback.lift_snd, pullback.lift_snd]
  have hmR : mR ≫ L.mulDom.ι = pullback.lift b_X (m₂ ≫ L.mulHom) (by
      rw [hm₂_mul]; exact hb_X.trans hw_X.symm) := by
    dsimp only [mR]; rw [Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc, hw_lt_ι, hw_lg_eq]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, pullback.lift_fst]
    · rw [pullback.lift_snd, pullback.lift_snd, hm₂_mul]
  have hassoc := assoc_open_mul_eq L b_X u₀_X z_X hb_X hu₀_X hz_X m₁ mL m₂ mR hm₁ hmL hm₂ hmR
  have hmL_mul : mL ≫ L.mulHom = x₁_rt_hom ≫ (L.rightTrans z).iso.hom ≫ (L.rightTrans z).target.ι := by
    dsimp only [mL]; rw [Category.assoc, ← hmulR]
  have hmR_mul : mR ≫ L.mulHom = w_lt_hom ≫ (L.leftTrans b).iso.hom ≫ (L.leftTrans b).target.ι := by
    dsimp only [mR]; rw [Category.assoc, ← hmulL]
  have hx₁_none : x₁_X default ∈ (L.shiftTrans none z).source := by
    rw [shiftTrans, compSBirationalIso_source]; exact ⟨⟨_, hx₁_rt⟩, trivial, rfl⟩
  have hsh_none : ((L.shiftTrans none z).iso.hom ≫ (L.shiftTrans none z).target.ι) ⟨x₁_X default, hx₁_none⟩ =
      (w_lt_hom ≫ (L.leftTrans b).iso.hom ≫ (L.leftTrans b).target.ι) default := by
    obtain ⟨h₁, h₂, heq⟩ := compSBirationalIso_spec (L.rightTrans z) (idSBirationalIso X)
    have heq' : (compSBirationalIso (L.rightTrans z) (idSBirationalIso X)).iso.hom ≫
        (compSBirationalIso (L.rightTrans z) (idSBirationalIso X)).target.ι =
        X.left.homOfLE h₁ ≫ (L.rightTrans z).iso.hom ≫ (L.rightTrans z).target.ι := by
      change _ ≫ X.left.homOfLE h₂ ≫ 𝟙 _ ≫ (idSBirationalIso X).target.ι = _ at heq
      rw [Category.id_comp, Scheme.homOfLE_ι] at heq; exact heq
    have hx₁_rt_pt : x₁_rt_hom default = ⟨x₁_X default, hx₁_rt⟩ :=
      (L.rightTrans z).source.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hx₁_rt_ι]; rfl)
    have heval := congrArg (fun f ↦ f ⟨x₁_X default, hx₁_none⟩) heq'
    have hpt : X.left.homOfLE h₁ ⟨x₁_X default, hx₁_none⟩ = ⟨x₁_X default, hx₁_rt⟩ :=
      (L.rightTrans z).source.ι.isOpenEmbedding.injective (by
        change (X.left.homOfLE h₁ ≫ (L.rightTrans z).source.ι) ⟨x₁_X default, hx₁_none⟩ = _
        rw [Scheme.homOfLE_ι]; rfl)
    have heval' : ((L.shiftTrans none z).iso.hom ≫ (L.shiftTrans none z).target.ι) ⟨x₁_X default, hx₁_none⟩ =
        ((L.rightTrans z).iso.hom ≫ (L.rightTrans z).target.ι) ⟨x₁_X default, hx₁_rt⟩ := by
      calc ((L.shiftTrans none z).iso.hom ≫ (L.shiftTrans none z).target.ι) ⟨x₁_X default, hx₁_none⟩
          = (X.left.homOfLE h₁ ≫ (L.rightTrans z).iso.hom ≫ (L.rightTrans z).target.ι) ⟨x₁_X default, hx₁_none⟩ := heval
        _ = ((L.rightTrans z).iso.hom ≫ (L.rightTrans z).target.ι) (X.left.homOfLE h₁ ⟨x₁_X default, hx₁_none⟩) :=
            Scheme.Hom.comp_apply (X.left.homOfLE h₁) ((L.rightTrans z).iso.hom ≫ (L.rightTrans z).target.ι) _
        _ = _ := by rw [hpt]
    rw [heval', ← hx₁_rt_pt, ← Scheme.Hom.comp_apply, ← hmL_mul, hassoc, hmR_mul]
  refine ⟨z, ?_⟩
  rw [transShift_source]
  refine ⟨⟨x₁_X default, hx₁_none⟩, ?_, rfl⟩
  change ((L.shiftTrans none z).iso.hom ≫ (L.shiftTrans none z).target.ι) ⟨x₁_X default, hx₁_none⟩ ∈
    (L.shiftTrans (some b) z).target
  rw [hsh_none, shiftTrans, compSBirationalIso_target]
  refine ⟨(L.leftTrans b).iso.hom (w_lt_hom default), ?_, rfl⟩
  change ((L.leftTrans b).iso.hom ≫ (L.leftTrans b).iso.inv ≫ (L.leftTrans b).source.ι) (w_lt_hom default) ∈
    (L.rightTrans z).target
  rw [Iso.hom_inv_id_assoc, ← Scheme.Hom.comp_apply, hw_lt_ι, ← hm₂_mul]
  dsimp only [m₂]; rw [Category.assoc, ← hmulR]
  exact ((L.rightTrans z).iso.hom (u₀_rt_hom default)).2


end StrictBirationalGroupLaw

end Lib.AlgebraicGeometry.Neron.Existence
