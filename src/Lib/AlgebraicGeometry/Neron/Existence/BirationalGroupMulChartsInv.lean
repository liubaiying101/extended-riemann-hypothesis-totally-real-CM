module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMulChartsDim
import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMulChartsFiber
import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMulChartsLeftMul
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Fibers.Dimension
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

@[expose] public section
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace
universe u
namespace Lib.AlgebraicGeometry.Neron.Existence.StrictBirationalGroupLaw
open TauCeti TauCeti.AlgebraicGeometry
variable {S : Scheme.{u}} {X : Over S}

lemma exists_inv_mul_mem_dense_nonempty [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    {K : Type u} [Field K] (s : Spec (.of K) ⟶ S) (s₀ : S)
    (φ_s : S.residueField s₀ ⟶ CommRingCat.of K)
    (hs_fac : Spec.map φ_s ≫ S.fromSpecResidueField s₀ = s)
    (x₁ : Spec (.of K) ⟶ (pbScheme X s).left)
    (hx₁ : x₁ ≫ (pbScheme X s).hom = 𝟙 _)
    (U₁ : (pbScheme X s).left.Opens) (hU₁ : Dense U₁.carrier) :
    Nonempty (leftInvChartMap L s x₁ hx₁ ⁻¹ᵁ U₁) := by
  let X_K := pbScheme X s; let πX := pbπX X s; let πXX := pbπXX X s
  let ls := pbOpensIso X s L.leftShear.iso L.leftShear.over; let rs := pbOpensIso X s L.rightShear.iso L.rightShear.over
  let V₁ := leftInvChartSrc L s x₁ hx₁; let resV₁ := leftInvChartRes L s x₁ hx₁; let ψ := leftInvChartMap L s x₁ hx₁
  have : Smooth X_K.hom := inferInstanceAs (Smooth (pullback.snd X.hom s)); have : LocallyOfFiniteType X_K.hom := inferInstance
  have hls_over := pbOpensIso_hom_over X s L.leftShear.iso L.leftShear.over
  have hls_fst := pbOpensIso_hom_fst X s L.leftShear.iso L.leftShear.over L.leftShear_fst
  have hrs_over := pbOpensIso_hom_over X s L.rightShear.iso L.rightShear.over
  have hls_inv_over : ls.inv ≫ (πXX ⁻¹ᵁ L.leftShear.source).ι ≫ (X_K ⊗ X_K).hom = (πXX ⁻¹ᵁ L.leftShear.target).ι ≫ (X_K ⊗ X_K).hom := by rw [← hls_over, Iso.inv_hom_id_assoc]
  have hls_inv_fst : ls.inv ≫ (πXX ⁻¹ᵁ L.leftShear.source).ι ≫ prodFst X_K = (πXX ⁻¹ᵁ L.leftShear.target).ι ≫ prodFst X_K := by rw [← hls_fst, Iso.inv_hom_id_assoc]
  have hV₁_dense : Dense V₁.carrier := dense_rightGraph_pb s x₁ hx₁ L.rightXDense_leftShear_target
  have hresV₁_ι : resV₁ ≫ (πXX ⁻¹ᵁ L.leftShear.target).ι = V₁.ι ≫ rightGraph (X := X_K) ⟨x₁, hx₁⟩ := IsOpenImmersion.lift_fac _ _ _
  have hψ_over : ψ ≫ X_K.hom = V₁.ι ≫ X_K.hom := by
    dsimp only [ψ, leftInvChartMap]; simp only [Category.assoc]
    rw [Over.w (snd X_K X_K), hls_inv_over, ← Category.assoc, hresV₁_ι, Category.assoc, ← Over.w (fst X_K X_K),
      reassoc_of% (show rightGraph (X := X_K) ⟨x₁, hx₁⟩ ≫ prodFst X_K = 𝟙 _ from pullback.lift_fst _ _ _)]
  obtain ⟨d, hPure_hom, hPure_X⟩ := pbScheme_isPureDimensional L s s₀ φ_s hs_fac (x₁ default)
  let : X_K.left.Over (Spec (.of K)) := ⟨X_K.hom⟩; have : LocallyOfFiniteType (X_K.left ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType X_K.hom)
  let Z := irreducibleComponent (x₁ default); have hZ : Z ∈ irreducibleComponents X_K.left := irreducibleComponent_mem_irreducibleComponents (x₁ default)
  let η := hZ.1.genericPoint; have hη_cl : closure {η} = Z := hZ.1.isGenericPoint_genericPoint_closure.trans (isClosed_of_mem_irreducibleComponents Z hZ).closure_eq
  have hη_V₁ : η ∈ V₁ := by
    obtain ⟨_, hvZ, hv1⟩ := hV₁_dense.inter_open_nonempty Z (isOpen_irreducibleComponent_of_smooth_field X_K.hom hZ) ⟨x₁ default, mem_irreducibleComponent⟩
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp (hη_cl ▸ hvZ) V₁ V₁.isOpen hv1; exact hw2 ▸ hw1
  have hη_ht : Order.height η = d := height_eq_of_genericPoint_isPureDimensional K hPure_X hZ
  let y : X_K.left := ψ ⟨η, hη_V₁⟩; let κ_ty : Type u := X_K.left.residueField η
  let p_κK : Spec (.of κ_ty) ⟶ Spec (.of K) := X_K.left.fromSpecResidueField η ≫ X_K.hom
  let s_η : Spec (.of κ_ty) ⟶ S := p_κK ≫ s
  let X_κ := pbScheme X s_η; let πX_κ := pbπX X s_η; let πXX_κ := pbπXX X s_η
  have : Smooth X_κ.hom := inferInstanceAs (Smooth (pullback.snd X.hom s_η)); have : LocallyOfFiniteType X_κ.hom := inferInstance
  let p_κX : X_κ.left ⟶ X_K.left := pullback.lift πX_κ (X_κ.hom ≫ p_κK) (by rw [pullback.condition]; rfl)
  have hp_κX_πX : p_κX ≫ πX = πX_κ := pullback.lift_fst _ _ _; have hp_κX_hom : p_κX ≫ X_K.hom = X_κ.hom ≫ p_κK := pullback.lift_snd _ _ _
  have : PureRelativeDimension d X_K.hom := hPure_hom; obtain ⟨hPure_κ_hom, hPure_κ⟩ := pb_residueField_isPureDimensional X s d η
  let : X_κ.left.Over (Spec (.of κ_ty)) := ⟨X_κ.hom⟩; have : LocallyOfFiniteType (X_κ.left ↘ Spec (.of κ_ty)) := inferInstanceAs (LocallyOfFiniteType X_κ.hom)
  let η_K : Spec (.of κ_ty) ⟶ X_K.left := X_K.left.fromSpecResidueField η
  let V₁_η := IsOpenImmersion.lift V₁.ι η_K (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim u default, Scheme.fromSpecResidueField_apply]; exact hη_V₁)
  have hV₁_η : V₁_η ≫ V₁.ι = η_K := IsOpenImmersion.lift_fac _ _ _
  let y_hom : Spec (.of κ_ty) ⟶ X_K.left := V₁_η ≫ ψ
  have hy_hom_pt : y_hom default = y := by
    have h1 : V₁_η default = ⟨η, hη_V₁⟩ := V₁.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hV₁_η, Scheme.fromSpecResidueField_apply]; rfl)
    dsimp only [y_hom]; rw [Scheme.Hom.comp_apply, h1]
  have hy_hom_over : y_hom ≫ X_K.hom = p_κK := by dsimp only [y_hom, p_κK]; rw [Category.assoc, hψ_over, ← Category.assoc, hV₁_η]
  let η_κ := pbSec (s := s_η) X (η_K ≫ πX) (by rw [Category.assoc, pullback.condition, show pullback.snd X.hom s = X_K.hom from rfl]; rfl)
  let x₁_κ := pbSec (s := s_η) X (p_κK ≫ x₁ ≫ πX) (by rw [Category.assoc p_κK, Category.assoc x₁, pullback.condition, show pullback.snd X.hom s = X_K.hom from rfl, reassoc_of% hx₁])
  let y_κ := pbSec (s := s_η) X (y_hom ≫ πX) (by rw [Category.assoc, pullback.condition, show pullback.snd X.hom s = X_K.hom from rfl, reassoc_of% hy_hom_over])
  have hη_κ : η_κ ≫ X_κ.hom = 𝟙 _ := pullback.lift_snd _ _ _; have hx₁_κ : x₁_κ ≫ X_κ.hom = 𝟙 _ := pullback.lift_snd _ _ _; have hy_κ : y_κ ≫ X_κ.hom = 𝟙 _ := pullback.lift_snd _ _ _
  have hη_κ_p : η_κ ≫ p_κX = η_K := pullback.hom_ext (by rw [Category.assoc, show pullback.fst X.hom s = πX from rfl, hp_κX_πX, pbSec_πX])
    (by rw [Category.assoc, show p_κX ≫ pullback.snd X.hom s = X_κ.hom ≫ p_κK from hp_κX_hom, reassoc_of% hη_κ]; rfl)
  have hx₁_κ_p : x₁_κ ≫ p_κX = p_κK ≫ x₁ := pullback.hom_ext (by rw [Category.assoc, show pullback.fst X.hom s = πX from rfl, hp_κX_πX, pbSec_πX, Category.assoc]; rfl)
    (by rw [Category.assoc, show p_κX ≫ pullback.snd X.hom s = X_κ.hom ≫ p_κK from hp_κX_hom, reassoc_of% hx₁_κ, Category.assoc, show pullback.snd X.hom s = X_K.hom from rfl, hx₁, Category.comp_id])
  have hy_κ_p : y_κ ≫ p_κX = y_hom := pullback.hom_ext (by rw [Category.assoc, show pullback.fst X.hom s = πX from rfl, hp_κX_πX, pbSec_πX])
    (by rw [Category.assoc, show p_κX ≫ pullback.snd X.hom s = X_κ.hom ≫ p_κK from hp_κX_hom, reassoc_of% hy_κ, show pullback.snd X.hom s = X_K.hom from rfl, hy_hom_over])
  let ly := leftMulIso L s_η y_κ hy_κ; let lx₁ := leftMulIso L s_η x₁_κ hx₁_κ
  let Uy_src := leftMulSrc L s_η y_κ hy_κ; let Uy_tgt := leftMulTgt L s_η y_κ hy_κ; let A₁ := leftMulSrc L s_η x₁_κ hx₁_κ
  let A₂ := leftGraph (X := X_κ) ⟨y_κ, hy_κ⟩ ⁻¹ᵁ (πXX_κ ⁻¹ᵁ (L.leftShear.source ⊓ L.rightShear.source))
  let A₃_tgt := leftGraph (X := X_κ) ⟨η_κ, hη_κ⟩ ⁻¹ᵁ (πXX_κ ⁻¹ᵁ (L.leftShear.source ⊓ L.rightShear.source))
  let A₃ := Uy_src.ι ''ᵁ ((ly.hom ≫ Uy_tgt.ι) ⁻¹ᵁ A₃_tgt)
  have : IsIso ly.hom := Iso.isIso_hom ly; have : IsOpenImmersion (ly.hom ≫ Uy_tgt.ι) := inferInstance
  have hA₃_dense : Dense A₃.carrier := dense_image_opens (dense_leftGraph_pb s_η y_κ hy_κ L.leftXDense_leftShear_source)
    ((dense_leftGraph_pb s_η η_κ hη_κ (L.leftXDense_leftShear_source.inf L.leftXDense_rightShear_source)).preimage (ly.hom ≫ Uy_tgt.ι).isOpenEmbedding.isOpenMap)
  have hAz_dense := dense_opens_inter_three (dense_leftGraph_pb s_η x₁_κ hx₁_κ L.leftXDense_leftShear_source)
    (dense_leftGraph_pb s_η y_κ hy_κ (L.leftXDense_leftShear_source.inf L.leftXDense_rightShear_source)) hA₃_dense
  let Z_κ := irreducibleComponent (η_κ default); have hZ_κ : Z_κ ∈ irreducibleComponents X_κ.left := irreducibleComponent_mem_irreducibleComponents (η_κ default)
  let z_pt := hZ_κ.1.genericPoint; have hz_cl : closure {z_pt} = Z_κ := hZ_κ.1.isGenericPoint_genericPoint_closure.trans (isClosed_of_mem_irreducibleComponents Z_κ hZ_κ).closure_eq
  have hz_ht : Order.height z_pt = d := height_eq_of_genericPoint_isPureDimensional κ_ty hPure_κ hZ_κ
  have hz_Wz : z_pt ∈ A₁ ⊓ A₂ ⊓ A₃ := by
    obtain ⟨_, huZ, huW⟩ := hAz_dense.inter_open_nonempty Z_κ (isOpen_irreducibleComponent_of_smooth_field X_κ.hom hZ_κ) ⟨η_κ default, mem_irreducibleComponent⟩
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp (hz_cl ▸ huZ) (A₁ ⊓ A₂ ⊓ A₃) (A₁ ⊓ A₂ ⊓ A₃).isOpen huW; exact hw2 ▸ hw1
  let L_ty : Type u := X_κ.left.residueField z_pt; let z_sec := X_κ.left.fromSpecResidueField z_pt; let p_Lκ := z_sec ≫ X_κ.hom
  let z_Uy := IsOpenImmersion.lift Uy_src.ι z_sec (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim u default, Scheme.fromSpecResidueField_apply]; exact hz_Wz.1.2.1)
  have hz_Uy : z_Uy ≫ Uy_src.ι = z_sec := IsOpenImmersion.lift_fac _ _ _
  let z_A₁ := IsOpenImmersion.lift A₁.ι z_sec (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim u default, Scheme.fromSpecResidueField_apply]; exact hz_Wz.1.1)
  have hz_A₁ : z_A₁ ≫ A₁.ι = z_sec := IsOpenImmersion.lift_fac _ _ _
  let w_sec := z_Uy ≫ ly.hom ≫ Uy_tgt.ι; let mxz_sec := z_A₁ ≫ lx₁.hom ≫ (leftMulTgt L s_η x₁_κ hx₁_κ).ι
  have hw_sec_over : w_sec ≫ X_κ.hom = p_Lκ := by dsimp only [w_sec, p_Lκ]; rw [Category.assoc, Category.assoc, leftMulIso_over, ← Category.assoc, hz_Uy]
  have hmxz_sec_over : mxz_sec ≫ X_κ.hom = p_Lκ := by dsimp only [mxz_sec, p_Lκ]; rw [Category.assoc, Category.assoc, leftMulIso_over, ← Category.assoc, hz_A₁]
  have h_tgt_ht : ∀ (a : Spec (.of κ_ty) ⟶ X_κ.left) (ha : a ≫ X_κ.hom = 𝟙 _) {zA : Spec (.of L_ty) ⟶ (leftMulSrc L s_η a ha).toScheme}
      (_ : zA ≫ (leftMulSrc L s_η a ha).ι = z_sec), Order.height ((zA ≫ (leftMulIso L s_η a ha).hom ≫ (leftMulTgt L s_η a ha).ι) default) = d := by
    intro a ha zA hzA; let t := leftMulTgt L s_η a ha; let : t.toScheme.Over (Spec (.of κ_ty)) := ⟨t.ι ≫ X_κ.hom⟩
    have : LocallyOfFiniteType (t.toScheme ↘ Spec (.of κ_ty)) := inferInstanceAs (LocallyOfFiniteType (t.ι ≫ X_κ.hom))
    have hpt : (leftMulSrc L s_η a ha).ι (zA default) = z_pt := by rw [← Scheme.Hom.comp_apply, hzA, Scheme.fromSpecResidueField_apply]
    change Order.height (t.ι ((leftMulIso L s_η a ha).hom (zA default))) = d
    rw [height_apply_of_isOpenImmersion κ_ty t.ι, height_apply_of_isOpenImmersion κ_ty (leftMulIso L s_η a ha).hom,
      ← height_apply_of_isOpenImmersion κ_ty (leftMulSrc L s_η a ha).ι, hpt, hz_ht]
  have hw_pt_ht : Order.height (w_sec default) = d := h_tgt_ht y_κ hy_κ hz_Uy; have hmxz_pt_ht : Order.height (mxz_sec default) = d := h_tgt_ht x₁_κ hx₁_κ hz_A₁
  let s_L : Spec (.of L_ty) ⟶ S := p_Lκ ≫ s_η
  let η_X := p_Lκ ≫ η_κ ≫ πX_κ; let x₁_X_L := p_Lκ ≫ x₁_κ ≫ πX_κ; let y_X_L := p_Lκ ≫ y_κ ≫ πX_κ
  let z_X_L := z_sec ≫ πX_κ; let w_X_L := w_sec ≫ πX_κ; let mxz_X_L := mxz_sec ≫ πX_κ
  have h_over_eq : ∀ (g : Spec (.of L_ty) ⟶ X_κ.left), g ≫ X_κ.hom = p_Lκ → (g ≫ πX_κ) ≫ X.hom = s_L := fun g hg ↦ by
    rw [Category.assoc, pullback.condition, show pullback.snd X.hom s_η = X_κ.hom from rfl, reassoc_of% hg]
  have hη_X := h_over_eq (p_Lκ ≫ η_κ) (by rw [Category.assoc, hη_κ, Category.comp_id]); have hx₁_X_L := h_over_eq (p_Lκ ≫ x₁_κ) (by rw [Category.assoc, hx₁_κ, Category.comp_id])
  have hy_X_L := h_over_eq (p_Lκ ≫ y_κ) (by rw [Category.assoc, hy_κ, Category.comp_id]); have hz_X_L := h_over_eq z_sec rfl
  have hw_X_L := h_over_eq w_sec hw_sec_over; have hmxz_X_L := h_over_eq mxz_sec hmxz_sec_over
  have hlg_κ : ∀ (a : Spec (.of κ_ty) ⟶ X_κ.left) (ha : a ≫ X_κ.hom = 𝟙 _) (g : Spec (.of L_ty) ⟶ X_κ.left) (hg : g ≫ X_κ.hom = p_Lκ),
      (g ≫ leftGraph (X := X_κ) ⟨a, ha⟩) ≫ πXX_κ =
        pullback.lift (p_Lκ ≫ a ≫ πX_κ) (g ≫ πX_κ) (by rw [← Category.assoc p_Lκ, h_over_eq _ (by rw [Category.assoc, ha, Category.comp_id]), h_over_eq g hg]) := by
    intro a ha g hg; apply pullback.hom_ext
    · dsimp only [πXX_κ, X_κ]; rw [Category.assoc, show pullback.fst X.hom X.hom = prodFst X from rfl, pbπXX_fst, Category.assoc g,
        reassoc_of% (show leftGraph (X := pbScheme X s_η) ⟨a, ha⟩ ≫ prodFst (pbScheme X s_η) = (pbScheme X s_η).hom ≫ a from pullback.lift_fst _ _ _),
        ← Category.assoc g, hg]; dsimp only [prodFst]; rw [Over.fst_left, pullback.lift_fst]
    · dsimp only [πXX_κ, X_κ]; rw [Category.assoc, show pullback.snd X.hom X.hom = prodSnd X from rfl, pbπXX_snd, Category.assoc g,
        reassoc_of% (show leftGraph (X := pbScheme X s_η) ⟨a, ha⟩ ≫ prodSnd (pbScheme X s_η) = 𝟙 _ from pullback.lift_snd _ _ _)]
      dsimp only [prodSnd]; rw [Over.snd_left, pullback.lift_snd]
  have hpeq_ηy : p_Lκ ≫ V₁_η ≫ resV₁ ≫ ls.inv ≫ (πXX ⁻¹ᵁ L.leftShear.source).ι ≫ πXX = pullback.lift η_X y_X_L (hη_X.trans hy_X_L.symm) := by
    apply pullback.hom_ext
    · refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm; simp only [Category.assoc]
      rw [show pullback.fst X.hom X.hom = prodFst X from rfl, pbπXX_fst, show prodFst (pbScheme X s) = prodFst X_K from rfl,
        reassoc_of% hls_inv_fst, ← Category.assoc resV₁, hresV₁_ι, Category.assoc V₁.ι,
        reassoc_of% (show rightGraph (X := X_K) ⟨x₁, hx₁⟩ ≫ prodFst X_K = 𝟙 _ from pullback.lift_fst _ _ _), reassoc_of% hV₁_η]
      dsimp only [η_X]; rw [← hη_κ_p, Category.assoc η_κ, hp_κX_πX]
    · refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm; simp only [Category.assoc]
      rw [show pullback.snd X.hom X.hom = prodSnd X from rfl, pbπXX_snd, show prodSnd (pbScheme X s) = prodSnd X_K from rfl,
        reassoc_of% (show resV₁ ≫ ls.inv ≫ (πXX ⁻¹ᵁ L.leftShear.source).ι ≫ prodSnd X_K = ψ from rfl),
        ← Category.assoc V₁_η ψ, show V₁_η ≫ ψ = y_hom from rfl]
      dsimp only [y_X_L]; rw [← hy_κ_p, Category.assoc y_κ, hp_κX_πX]
  let liftLS_K := IsOpenImmersion.lift L.leftShear.source.ι ((πXX ⁻¹ᵁ L.leftShear.source).ι ≫ πXX) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2); have hliftLS_K : liftLS_K ≫ L.leftShear.source.ι = (πXX ⁻¹ᵁ L.leftShear.source).ι ≫ πXX := IsOpenImmersion.lift_fac _ _ _
  have hLS_comm : liftLS_K ≫ L.leftShear.iso.hom ≫ L.leftShear.target.ι = ls.hom ≫ (πXX ⁻¹ᵁ L.leftShear.target).ι ≫ πXX := by
    dsimp only [liftLS_K]; exact (pbOpensIso_hom_πXX X s L.leftShear.iso L.leftShear.over).symm
  let m₁ := (p_Lκ ≫ V₁_η ≫ resV₁ ≫ ls.inv) ≫ liftLS_K ≫ (X ⊗ X).left.homOfLE L.leftShear_le
  have hm₁ : m₁ ≫ L.mulDom.ι = pullback.lift η_X y_X_L (hη_X.trans hy_X_L.symm) := by
    dsimp only [m₁]; simp only [Category.assoc]; rw [Scheme.homOfLE_ι, hliftLS_K, hpeq_ηy]
  have hm₁_mul : m₁ ≫ L.mulHom = x₁_X_L := by
    dsimp only [m₁]; simp only [Category.assoc]; rw [← L.leftShear_snd, reassoc_of% hLS_comm, Iso.inv_hom_id_assoc, ← Category.assoc resV₁, hresV₁_ι, pbπXX_snd,
      show prodSnd (pbScheme X s) = prodSnd X_K from rfl, Category.assoc V₁.ι,
      reassoc_of% (show rightGraph (X := X_K) ⟨x₁, hx₁⟩ ≫ prodSnd X_K = X_K.hom ≫ x₁ from pullback.lift_snd _ _ _), reassoc_of% hV₁_η]
    dsimp only [x₁_X_L]; rw [← Category.assoc η_K X_K.hom, show η_K ≫ X_K.hom = p_κK from rfl, ← Category.assoc p_κK, ← hx₁_κ_p, Category.assoc x₁_κ, hp_κX_πX]
  let liftLS_κ := IsOpenImmersion.lift L.leftShear.source.ι ((πXX_κ ⁻¹ᵁ L.leftShear.source).ι ≫ πXX_κ) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2); have hliftLS_κ : liftLS_κ ≫ L.leftShear.source.ι = (πXX_κ ⁻¹ᵁ L.leftShear.source).ι ≫ πXX_κ := IsOpenImmersion.lift_fac _ _ _
  let m₂ := z_Uy ≫ leftMulResSrc L s_η y_κ hy_κ ≫ liftLS_κ ≫ (X ⊗ X).left.homOfLE L.leftShear_le
  have hm₂ : m₂ ≫ L.mulDom.ι = pullback.lift y_X_L z_X_L (hy_X_L.trans hz_X_L.symm) := by
    dsimp only [m₂]; simp only [Category.assoc]; rw [Scheme.homOfLE_ι, hliftLS_κ, reassoc_of% (leftMulResSrc_ι L s_η y_κ hy_κ)]
    dsimp only [Uy_src] at hz_Uy; rw [reassoc_of% hz_Uy, ← Category.assoc z_sec, hlg_κ y_κ hy_κ z_sec rfl]
  have hm₂_mul : m₂ ≫ L.mulHom = w_X_L := by
    have h_eq₂ : (z_Uy ≫ Uy_src.ι ≫ leftGraph (X := X_κ) ⟨y_κ, hy_κ⟩) ≫ πXX_κ = m₂ ≫ L.mulDom.ι := by
      rw [← Category.assoc z_Uy Uy_src.ι, hz_Uy, hlg_κ y_κ hy_κ z_sec rfl, hm₂]
    have hm₂' : m₂ = IsOpenImmersion.lift L.mulDom.ι ((z_Uy ≫ Uy_src.ι ≫ leftGraph (X := X_κ) ⟨y_κ, hy_κ⟩) ≫ πXX_κ)
        (by rw [h_eq₂]; rintro _ ⟨u, rfl⟩; exact ⟨_, rfl⟩) := by rw [← cancel_mono L.mulDom.ι, IsOpenImmersion.lift_fac, h_eq₂]
    dsimp only [w_X_L, w_sec]; rw [hm₂', ← leftMulIso_mul L s_η y_κ hy_κ z_Uy _]; simp only [Category.assoc]; rfl
  let mL := z_A₁ ≫ leftMulResSrc L s_η x₁_κ hx₁_κ ≫ liftLS_κ ≫ (X ⊗ X).left.homOfLE L.leftShear_le
  have hmL : mL ≫ L.mulDom.ι = pullback.lift (m₁ ≫ L.mulHom) z_X_L (by rw [hm₁_mul]; exact hx₁_X_L.trans hz_X_L.symm) := by
    dsimp only [mL]; simp only [Category.assoc]; rw [Scheme.homOfLE_ι, hliftLS_κ, reassoc_of% (leftMulResSrc_ι L s_η x₁_κ hx₁_κ)]
    dsimp only [A₁] at hz_A₁; rw [reassoc_of% hz_A₁, ← Category.assoc z_sec, hlg_κ x₁_κ hx₁_κ z_sec rfl]
    apply pullback.hom_ext <;> [exact (pullback.lift_fst _ _ _).trans (hm₁_mul.symm.trans (pullback.lift_fst _ _ _).symm); exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm]
  have hmL_mul : mL ≫ L.mulHom = mxz_X_L := by
    have h_eqL : (z_A₁ ≫ A₁.ι ≫ leftGraph (X := X_κ) ⟨x₁_κ, hx₁_κ⟩) ≫ πXX_κ = mL ≫ L.mulDom.ι := by
      rw [← Category.assoc z_A₁ A₁.ι, hz_A₁, hlg_κ x₁_κ hx₁_κ z_sec rfl, hmL]
      apply pullback.hom_ext <;> [exact (pullback.lift_fst _ _ _).trans (hm₁_mul.symm.trans (pullback.lift_fst _ _ _).symm); exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm]
    have hmL' : mL = IsOpenImmersion.lift L.mulDom.ι ((z_A₁ ≫ A₁.ι ≫ leftGraph (X := X_κ) ⟨x₁_κ, hx₁_κ⟩) ≫ πXX_κ)
        (by rw [h_eqL]; rintro _ ⟨u, rfl⟩; exact ⟨_, rfl⟩) := by rw [← cancel_mono L.mulDom.ι, IsOpenImmersion.lift_fac, h_eqL]
    dsimp only [mxz_X_L, mxz_sec]; rw [hmL', ← leftMulIso_mul L s_η x₁_κ hx₁_κ z_A₁ _]; simp only [Category.assoc]; rfl
  have hw_A₃_tgt : w_sec default ∈ A₃_tgt := by
    obtain ⟨q, hq3, hqz⟩ := hz_Wz.2
    have hq_eq : q = z_Uy default := Uy_src.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hz_Uy, Scheme.fromSpecResidueField_apply]; exact hqz)
    change (z_Uy ≫ ly.hom ≫ Uy_tgt.ι) default ∈ A₃_tgt; rw [Scheme.Hom.comp_apply, ← hq_eq]; exact hq3
  let w_A₃ := IsOpenImmersion.lift (πXX_κ ⁻¹ᵁ L.rightShear.source).ι (w_sec ≫ leftGraph (X := X_κ) ⟨η_κ, hη_κ⟩)
    (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim u default]; exact hw_A₃_tgt.2)
  have hw_A₃_ι : w_A₃ ≫ (πXX_κ ⁻¹ᵁ L.rightShear.source).ι = w_sec ≫ leftGraph (X := X_κ) ⟨η_κ, hη_κ⟩ := IsOpenImmersion.lift_fac _ _ _
  let liftRS_κ := IsOpenImmersion.lift L.rightShear.source.ι ((πXX_κ ⁻¹ᵁ L.rightShear.source).ι ≫ πXX_κ) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2)
  have hliftRS_κ : liftRS_κ ≫ L.rightShear.source.ι = (πXX_κ ⁻¹ᵁ L.rightShear.source).ι ≫ πXX_κ := IsOpenImmersion.lift_fac _ _ _
  let mR := w_A₃ ≫ liftRS_κ ≫ (X ⊗ X).left.homOfLE L.rightShear_le
  have hmR : mR ≫ L.mulDom.ι = pullback.lift η_X (m₂ ≫ L.mulHom) (by rw [hm₂_mul]; exact hη_X.trans hw_X_L.symm) := by
    dsimp only [mR]; simp only [Category.assoc]; rw [Scheme.homOfLE_ι, hliftRS_κ, ← Category.assoc w_A₃, hw_A₃_ι, hlg_κ η_κ hη_κ w_sec hw_sec_over]
    apply pullback.hom_ext <;> [exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm; exact (pullback.lift_snd _ _ _).trans (hm₂_mul.symm.trans (pullback.lift_snd _ _ _).symm)]
  let p_LK := p_Lκ ≫ p_κK; let η_K_L := p_Lκ ≫ η_K; let y_K_L := p_Lκ ≫ y_hom; let z_K_L := z_sec ≫ p_κX; let w_K_L := w_sec ≫ p_κX; let mxz_K_L := mxz_sec ≫ p_κX
  have hη_K_L_hom : η_K_L ≫ X_K.hom = p_LK := rfl; have hy_K_L_hom : y_K_L ≫ X_K.hom = p_LK := by dsimp only [y_K_L, p_LK]; rw [Category.assoc, hy_hom_over]
  have hz_K_L_hom : z_K_L ≫ X_K.hom = p_LK := by dsimp only [z_K_L, p_LK]; rw [Category.assoc, hp_κX_hom]; rfl
  have hw_K_L_π : w_K_L ≫ πX = w_X_L := by dsimp only [w_K_L, w_X_L]; rw [Category.assoc, hp_κX_πX]
  have hw_K_L_hom : w_K_L ≫ X_K.hom = p_LK := by dsimp only [w_K_L, p_LK]; rw [Category.assoc, hp_κX_hom, reassoc_of% hw_sec_over]
  have hη_K_L_π : η_K_L ≫ πX = η_X := by dsimp only [η_K_L, η_X]; rw [Category.assoc p_Lκ, ← hη_κ_p, Category.assoc η_κ, hp_κX_πX]
  have hy_K_L_π : y_K_L ≫ πX = y_X_L := by dsimp only [y_K_L, y_X_L]; rw [Category.assoc p_Lκ, ← hy_κ_p, Category.assoc y_κ, hp_κX_πX]
  have hz_K_L_π : z_K_L ≫ πX = z_X_L := by dsimp only [z_K_L, z_X_L]; rw [Category.assoc, hp_κX_πX]
  have hmxz_K_L_π : mxz_K_L ≫ πX = mxz_X_L := by dsimp only [mxz_K_L, mxz_X_L]; rw [Category.assoc, hp_κX_πX]
  have hmxz_K_L_hom : mxz_K_L ≫ X_K.hom = p_LK := by dsimp only [mxz_K_L, p_LK]; rw [Category.assoc, hp_κX_hom, reassoc_of% hmxz_sec_over]
  let mR_K : Spec (.of L_ty) ⟶ X_K.left := pullback.lift (mR ≫ L.mulHom) p_LK
    (by rw [Category.assoc, L.mulOver, reassoc_of% hmR, ← Over.w (fst X X), ← Category.assoc, Over.fst_left, pullback.lift_fst]; dsimp only [η_X]; rw [← Category.assoc p_Lκ, hη_X]; dsimp only [s_L, p_LK, s_η, p_Lκ]; simp only [Category.assoc])
  have hmR_K_π : mR_K ≫ πX = mR ≫ L.mulHom := pullback.lift_fst _ _ _; have hmR_K_hom : mR_K ≫ X_K.hom = p_LK := pullback.lift_snd _ _ _
  let A_L : Spec (.of L_ty) ⟶ (X_K ⊗ X_K).left := pullback.lift η_K_L w_K_L (hη_K_L_hom.trans hw_K_L_hom.symm)
  let B_L' : Spec (.of L_ty) ⟶ (X_K ⊗ X_K).left := pullback.lift mR_K w_K_L (hmR_K_hom.trans hw_K_L_hom.symm)
  have hA_L_π : A_L ≫ πXX = pullback.lift η_X w_X_L (hη_X.trans hw_X_L.symm) := pullback.hom_ext
    (by dsimp only [A_L, πXX, X_K]; rw [Category.assoc, show pullback.fst X.hom X.hom = prodFst X from rfl, pbπXX_fst, show prodFst (pbScheme X s) = pullback.fst (pbScheme X s).hom (pbScheme X s).hom from rfl, pullback.lift_fst_assoc, hη_K_L_π]; exact (pullback.lift_fst _ _ _).symm)
    (by dsimp only [A_L, πXX, X_K]; rw [Category.assoc, show pullback.snd X.hom X.hom = prodSnd X from rfl, pbπXX_snd, show prodSnd (pbScheme X s) = pullback.snd (pbScheme X s).hom (pbScheme X s).hom from rfl, pullback.lift_snd_assoc, hw_K_L_π]; exact (pullback.lift_snd _ _ _).symm)
  have hA_L_mem : Set.range A_L ⊆ Set.range (πXX ⁻¹ᵁ L.rightShear.source).ι := by
    rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; change (A_L ≫ πXX) u ∈ L.rightShear.source
    rw [hA_L_π, show pullback.lift η_X w_X_L (hη_X.trans hw_X_L.symm) = mR ≫ L.mulDom.ι from by
      rw [hmR]; exact pullback.hom_ext ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm) ((pullback.lift_snd _ _ _).trans (hm₂_mul.symm.trans (pullback.lift_snd _ _ _).symm))]
    change ((w_A₃ ≫ liftRS_κ ≫ (X ⊗ X).left.homOfLE L.rightShear_le) ≫ L.mulDom.ι) u ∈ L.rightShear.source
    simp only [Category.assoc, Scheme.homOfLE_ι]; exact ((w_A₃ ≫ liftRS_κ) u).2
  let A_L_rs := IsOpenImmersion.lift (πXX ⁻¹ᵁ L.rightShear.source).ι A_L hA_L_mem; have hA_L_rs_ι : A_L_rs ≫ (πXX ⁻¹ᵁ L.rightShear.source).ι = A_L := IsOpenImmersion.lift_fac _ _ _
  have hrs_AB' : A_L_rs ≫ rs.hom ≫ (πXX ⁻¹ᵁ L.rightShear.target).ι = B_L' := by
    apply pullback.hom_ext <;> apply pullback.hom_ext <;> simp only [Category.assoc]
    · rw [show pullback.fst X.hom s = πX from rfl, show pullback.fst X_K.hom X_K.hom = prodFst X_K from rfl, ← pbπXX_fst,
        reassoc_of% (pbOpensIso_hom_πXX X s L.rightShear.iso L.rightShear.over), L.rightShear_fst]
      let liftRS_K := IsOpenImmersion.lift L.rightShear.source.ι ((πXX ⁻¹ᵁ L.rightShear.source).ι ≫ πXX) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2)
      have hlR_eq : A_L_rs ≫ liftRS_K ≫ (X ⊗ X).left.homOfLE L.rightShear_le = mR := by
        rw [← cancel_mono L.mulDom.ι]; simp only [Category.assoc, Scheme.homOfLE_ι]
        rw [show liftRS_K ≫ L.rightShear.source.ι = (πXX ⁻¹ᵁ L.rightShear.source).ι ≫ πXX from IsOpenImmersion.lift_fac _ _ _, ← Category.assoc A_L_rs, hA_L_rs_ι, hA_L_π, hmR]
        exact pullback.hom_ext ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm) ((pullback.lift_snd _ _ _).trans (hm₂_mul.symm.trans (pullback.lift_snd _ _ _).symm))
      rw [← Category.assoc _ ((X ⊗ X).left.homOfLE L.rightShear_le), ← Category.assoc A_L_rs, hlR_eq, pbπXX_fst,
        show prodFst (pbScheme X s) = pullback.fst X_K.hom X_K.hom from rfl, ← Category.assoc B_L']; dsimp only [B_L']; rw [pullback.lift_fst, hmR_K_π]
    · rw [show pullback.fst X_K.hom X_K.hom = (fst X_K X_K).left from rfl, show pullback.snd X.hom s = X_K.hom from rfl, Over.w (fst X_K X_K), hrs_over,
        ← Category.assoc A_L_rs, hA_L_rs_ι]; dsimp only [A_L, B_L']
      rw [← Over.w (fst X_K X_K), ← Category.assoc, ← Category.assoc, Over.fst_left, pullback.lift_fst, pullback.lift_fst, hη_K_L_hom, hmR_K_hom]
    · rw [show pullback.fst X.hom s = πX from rfl, show pullback.snd X_K.hom X_K.hom = prodSnd X_K from rfl, ← pbπXX_snd,
        reassoc_of% (pbOpensIso_hom_πXX X s L.rightShear.iso L.rightShear.over), L.rightShear_snd, IsOpenImmersion.lift_fac_assoc,
        Category.assoc ((pbπXX X s ⁻¹ᵁ L.rightShear.source).ι), pbπXX_snd, ← Category.assoc A_L_rs, show A_L_rs ≫ (pbπXX X s ⁻¹ᵁ L.rightShear.source).ι = A_L from hA_L_rs_ι,
        show prodSnd (pbScheme X s) = prodSnd X_K from rfl, ← Category.assoc A_L, ← Category.assoc B_L',
        show A_L ≫ prodSnd X_K = w_K_L from pullback.lift_snd _ _ _, show B_L' ≫ prodSnd X_K = w_K_L from pullback.lift_snd _ _ _]
    · rw [show pullback.snd X_K.hom X_K.hom = (snd X_K X_K).left from rfl, show pullback.snd X.hom s = X_K.hom from rfl, Over.w (snd X_K X_K), hrs_over,
        ← Category.assoc A_L_rs, hA_L_rs_ι]; dsimp only [A_L, B_L']
      rw [← Over.w (snd X_K X_K), ← Category.assoc, ← Category.assoc, Over.snd_left, pullback.lift_snd, pullback.lift_snd]
  let p_A := A_L default; let p_B' := B_L' default
  have : IsIso rs.hom := Iso.isIso_hom rs; have : LocallyOfFiniteType (pullback.fst X_K.hom X_K.hom) := inferInstance; have : LocallyOfFiniteType (prodFst X_K) := inferInstanceAs (LocallyOfFiniteType (pullback.fst X_K.hom X_K.hom))
  have : LocallyOfFiniteType (X_K ⊗ X_K).hom := by rw [← Over.w (fst X_K X_K)]; exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  let : (X_K ⊗ X_K).left.Over (Spec (.of K)) := ⟨(X_K ⊗ X_K).hom⟩; have : LocallyOfFiniteType ((X_K ⊗ X_K).left ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType (X_K ⊗ X_K).hom)
  let : (πXX ⁻¹ᵁ L.rightShear.target).toScheme.Over (Spec (.of K)) := ⟨(πXX ⁻¹ᵁ L.rightShear.target).ι ≫ (X_K ⊗ X_K).hom⟩; have : LocallyOfFiniteType ((πXX ⁻¹ᵁ L.rightShear.target).toScheme ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType ((πXX ⁻¹ᵁ L.rightShear.target).ι ≫ (X_K ⊗ X_K).hom))
  have hp_AB_ht : Order.height p_B' = Order.height p_A := by
    have hpB_eq : p_B' = (πXX ⁻¹ᵁ L.rightShear.target).ι (rs.hom (A_L_rs default)) := by dsimp only [p_B']; rw [← hrs_AB']; rfl
    have hpA_eq : p_A = (πXX ⁻¹ᵁ L.rightShear.source).ι (A_L_rs default) := by dsimp only [p_A]; rw [← hA_L_rs_ι]; rfl
    rw [hpB_eq, hpA_eq, height_apply_of_isOpenImmersion K (πXX ⁻¹ᵁ L.rightShear.target).ι, height_apply_of_isOpenImmersion K rs.hom, height_apply_of_isOpenImmersion K (πXX ⁻¹ᵁ L.rightShear.source).ι]
  let eF := pbFiberIso X s η
  have hw_A_eq : w_sec ≫ eF.hom ≫ (prodFst X_K).fiberι η = A_L := by
    dsimp only [eF, A_L, X_K]; apply pullback.hom_ext
    · refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
      rw [Category.assoc, pbFiberIso_hom_ι X s η]; trans w_sec ≫ (pbScheme X _).hom ≫ (pbScheme X s).left.fromSpecResidueField η
      · congr 1; exact pullback.lift_fst _ _ _
      · rw [← Category.assoc w_sec, hw_sec_over]
    · refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
      rw [Category.assoc, pbFiberIso_hom_ι X s η]; trans w_sec ≫ pullback.lift (pbπX X _) ((pbScheme X _).hom ≫ (pbScheme X s).left.fromSpecResidueField η ≫ (pbScheme X s).hom) (by rw [pullback.condition]; rfl)
      · congr 1; exact pullback.lift_snd _ _ _
      · exact pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst]) (by rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hw_sec_over])
  have hp_Lκ_pt : ∀ u, p_Lκ u = (default : Spec (.of κ_ty)) := fun _ ↦ Subsingleton.elim _ _
  have hpA_fst : prodFst X_K p_A = η := by
    dsimp only [p_A, A_L, prodFst]; rw [← Scheme.Hom.comp_apply, Over.fst_left, pullback.lift_fst]
    dsimp only [η_K_L]; rw [Scheme.Hom.comp_apply, hp_Lκ_pt, Scheme.fromSpecResidueField_apply]
  have hfib_pA : hpA_fst ▸ (prodFst X_K).asFiber p_A = eF.hom (w_sec default) := by
    apply ((prodFst X_K).fiberHomeo η).injective; ext; change (prodFst X_K).fiberι η (hpA_fst ▸ (prodFst X_K).asFiber p_A) = (prodFst X_K).fiberι η (eF.hom (w_sec default))
    have h_tr : ∀ (η' : X_K.left) (h : η' = η) (z : (prodFst X_K).fiber η'), (prodFst X_K).fiberι η (h ▸ z) = (prodFst X_K).fiberι η' z := by rintro _ rfl _; rfl
    rw [h_tr _ hpA_fst, (prodFst X_K).fiberι_asFiber p_A]; dsimp only [p_A]; rw [← hw_A_eq]; rfl
  let : ((prodFst X_K).fiber η).Over (Spec (.of κ_ty)) := ⟨(prodFst X_K).fiberToSpecResidueField η⟩; have : IsIso eF.hom := Iso.isIso_hom eF; have : LocallyOfFiniteType ((prodFst X_K).fiberToSpecResidueField η) := MorphismProperty.of_isPullback (IsPullback.of_hasPullback (prodFst X_K) _) inferInstance
  have : LocallyOfFiniteType (((prodFst X_K).fiber η) ↘ Spec (.of κ_ty)) := inferInstanceAs (LocallyOfFiniteType ((prodFst X_K).fiberToSpecResidueField η))
  have hpA_ht : Order.height p_A = d + d := by
    have h1 := height_eq_height_add_height_asFiber K (prodFst X_K) p_A; have h_ht : ∀ (η' : X_K.left) (h : η' = η) (z : (prodFst X_K).fiber η'), Order.height (h ▸ z) = Order.height z := by rintro _ rfl _; rfl
    have hfib_ht : Order.height ((prodFst X_K).asFiber p_A) = d := by rw [← h_ht _ hpA_fst ((prodFst X_K).asFiber p_A), hfib_pA, height_apply_of_isOpenImmersion κ_ty eF.hom, hw_pt_ht]
    rw [hfib_ht] at h1; rw [hpA_fst, hη_ht] at h1; exact h1
  have hpB'_ht : Order.height p_B' = d + d := hp_AB_ht.trans hpA_ht
  have h_fib_le : ∀ q : (X_K ⊗ X_K).left, Order.height q ≤ Order.height (prodFst X_K q) + d := fun q ↦ by
    let v := prodFst X_K q; have : PureRelativeDimension d (prodFst X_K) := PureRelativeDimension.pullback_fst _ _
    have hPR : PureRelativeDimension d ((prodFst X_K).fiberToSpecResidueField v) := PureRelativeDimension.pullback_snd _ _
    have : LocallyOfFiniteType ((prodFst X_K).fiberToSpecResidueField v) := MorphismProperty.of_isPullback (IsPullback.of_hasPullback (prodFst X_K) _) inferInstance
    let : ((prodFst X_K).fiber v).Over (Spec (.of (X_K.left.residueField v))) := ⟨(prodFst X_K).fiberToSpecResidueField v⟩
    have : LocallyOfFiniteType (((prodFst X_K).fiber v) ↘ Spec (.of (X_K.left.residueField v))) := inferInstanceAs (LocallyOfFiniteType ((prodFst X_K).fiberToSpecResidueField v))
    have hFibPure : IsPureDimensional d ((prodFst X_K).fiber v) :=
      ((pureRelativeDimension_iff_of_field (K := X_K.left.residueField v) ((prodFst X_K).fiberToSpecResidueField v)).mp hPR).2
    have hle := height_le_of_isPureDimensional (K := X_K.left.residueField v) hFibPure ((prodFst X_K).asFiber q)
    exact (height_eq_height_add_height_asFiber K (prodFst X_K) q).trans_le (add_le_add le_rfl hle)
  have hmL_gen : (d : ℕ∞) ≤ Order.height (mxz_K_L default) := by
    have hgen_K := genericPoint_of_flat_baseChange X s η (eq_genericPoint_of_height_ge (K := κ_ty) hPure_κ hmxz_pt_ht.ge)
    change (d : ℕ∞) ≤ Order.height (p_κX (mxz_sec default))
    rw [hgen_K, height_eq_of_genericPoint_isPureDimensional K hPure_X (irreducibleComponent_mem_irreducibleComponents _)]
  have hmR_gen : (d : ℕ∞) ≤ Order.height (mR_K default) := by
    have hB'_fst : prodFst X_K p_B' = mR_K default := by dsimp only [p_B', B_L', prodFst]; rw [← Scheme.Hom.comp_apply, Over.fst_left, pullback.lift_fst]
    exact ENat.add_le_add_iff_right (ENat.natCast_ne_top d) |>.mp (hpB'_ht.symm.trans_le (hB'_fst ▸ h_fib_le p_B'))
  have hm₁_K : m₁ ≫ L.mulDom.ι = pullback.lift (η_K_L ≫ πX) (y_K_L ≫ πX) (by rw [hη_K_L_π, hy_K_L_π]; exact hη_X.trans hy_X_L.symm) := by
    rw [hm₁]; apply pullback.hom_ext <;> [exact (pullback.lift_fst _ _ _).trans (hη_K_L_π.symm.trans (pullback.lift_fst _ _ _).symm); exact (pullback.lift_snd _ _ _).trans (hy_K_L_π.symm.trans (pullback.lift_snd _ _ _).symm)]
  have hmL_K : mL ≫ L.mulDom.ι = pullback.lift (m₁ ≫ L.mulHom) (z_K_L ≫ πX) (by rw [hm₁_mul, hz_K_L_π]; exact hx₁_X_L.trans hz_X_L.symm) := by
    rw [hmL]; apply pullback.hom_ext <;> [exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm; exact (pullback.lift_snd _ _ _).trans (hz_K_L_π.symm.trans (pullback.lift_snd _ _ _).symm)]
  have hm₂_K : m₂ ≫ L.mulDom.ι = pullback.lift (y_K_L ≫ πX) (z_K_L ≫ πX) (by rw [hy_K_L_π, hz_K_L_π]; exact hy_X_L.trans hz_X_L.symm) := by
    rw [hm₂]; apply pullback.hom_ext <;> [exact (pullback.lift_fst _ _ _).trans (hy_K_L_π.symm.trans (pullback.lift_fst _ _ _).symm); exact (pullback.lift_snd _ _ _).trans (hz_K_L_π.symm.trans (pullback.lift_snd _ _ _).symm)]
  have hmR_K : mR ≫ L.mulDom.ι = pullback.lift (η_K_L ≫ πX) (m₂ ≫ L.mulHom) (by rw [hη_K_L_π, hm₂_mul]; exact hη_X.trans hw_X_L.symm) := by
    rw [hmR]; apply pullback.hom_ext <;> [exact (pullback.lift_fst _ _ _).trans (hη_K_L_π.symm.trans (pullback.lift_fst _ _ _).symm); exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm]
  have hassoc := assoc_open_mul_eq_on_pb L s s₀ φ_s hs_fac hPure_X η_K_L y_K_L z_K_L hη_K_L_hom hy_K_L_hom hz_K_L_hom
    m₁ mL m₂ mR hm₁_K hmL_K hm₂_K hmR_K mxz_K_L mR_K (hmxz_K_L_π.trans hmL_mul.symm) hmxz_K_L_hom hmR_K_π hmR_K_hom hmL_gen hmR_gen
  have hmR_mul : mR ≫ L.mulHom = mxz_X_L := hassoc.symm.trans hmL_mul
  have hB'_eq : B_L' = pullback.lift mxz_K_L w_K_L (hmxz_K_L_hom.trans hw_K_L_hom.symm) := by
    dsimp only [B_L']; apply pullback.hom_ext
    · rw [pullback.lift_fst, pullback.lift_fst]; exact pullback.hom_ext (by rw [hmR_K_π, hmR_mul, ← hmxz_K_L_π]) (hmR_K_hom.trans hmxz_K_L_hom.symm)
    · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  let lx₁_K := leftMulIso L s x₁ hx₁; let Ux₁_src := leftMulSrc L s x₁ hx₁; let Ux₁_tgt := leftMulTgt L s x₁ hx₁; let U_Φ := (prodSnd X_K ⁻¹ᵁ Ux₁_src) ⊓ (πXX ⁻¹ᵁ L.leftShear.source)
  let toSrc₁ := IsOpenImmersion.lift Ux₁_src.ι (U_Φ.ι ≫ prodSnd X_K) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2.1); let toLS_Φ := IsOpenImmersion.lift (πXX ⁻¹ᵁ L.leftShear.source).ι U_Φ.ι (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2.2)
  have htoSrc₁ : toSrc₁ ≫ Ux₁_src.ι = U_Φ.ι ≫ prodSnd X_K := IsOpenImmersion.lift_fac _ _ _; have htoLS_Φ : toLS_Φ ≫ (πXX ⁻¹ᵁ L.leftShear.source).ι = U_Φ.ι := IsOpenImmersion.lift_fac _ _ _
  let Φ : U_Φ.toScheme ⟶ (X_K ⊗ X_K).left := pullback.lift (toSrc₁ ≫ lx₁_K.hom ≫ Ux₁_tgt.ι) (toLS_Φ ≫ ls.hom ≫ (πXX ⁻¹ᵁ L.leftShear.target).ι ≫ prodSnd X_K)
    (by rw [Category.assoc, Category.assoc, leftMulIso_over, ← Category.assoc, htoSrc₁, Category.assoc, Over.w (snd X_K X_K),
      Category.assoc, Category.assoc, Category.assoc ((πXX ⁻¹ᵁ L.leftShear.target).ι), Over.w (snd X_K X_K),
      show ls.hom ≫ (πXX ⁻¹ᵁ L.leftShear.target).ι ≫ (X_K ⊗ X_K).hom = (πXX ⁻¹ᵁ L.leftShear.source).ι ≫ (X_K ⊗ X_K).hom from hls_over, ← Category.assoc, htoLS_Φ])
  have hΦ_over : Φ ≫ (X_K ⊗ X_K).hom = U_Φ.ι ≫ (X_K ⊗ X_K).hom := calc Φ ≫ (X_K ⊗ X_K).hom = Φ ≫ (fst X_K X_K).left ≫ X_K.hom := by rw [Over.w (fst X_K X_K)]
      _ = (toSrc₁ ≫ lx₁_K.hom ≫ Ux₁_tgt.ι) ≫ X_K.hom := by rw [← Category.assoc]; congr 1; exact pullback.lift_fst _ _ _
      _ = U_Φ.ι ≫ (X_K ⊗ X_K).hom := by simp only [Category.assoc]; rw [leftMulIso_over, ← Category.assoc, htoSrc₁, Category.assoc, Over.w (snd X_K X_K)]
  have hz_in_Ux₁ : z_K_L default ∈ Ux₁_src := by
    have hz_eq : z_K_L ≫ leftGraph (X := X_K) ⟨x₁, hx₁⟩ ≫ πXX = (z_A₁ ≫ leftMulResSrc L s_η x₁_κ hx₁_κ ≫ (πXX_κ ⁻¹ᵁ L.leftShear.source).ι) ≫ πXX_κ := by
      rw [Category.assoc z_A₁, leftMulResSrc_ι, Category.assoc (leftMulSrc L s_η x₁_κ hx₁_κ).ι, ← Category.assoc z_A₁, show z_A₁ ≫ (leftMulSrc L s_η x₁_κ hx₁_κ).ι = z_sec from hz_A₁, ← Category.assoc z_sec, hlg_κ x₁_κ hx₁_κ z_sec rfl]
      dsimp only [πXX, X_K]; apply pullback.hom_ext
      · refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm; rw [Category.assoc, Category.assoc (leftGraph (X := pbScheme X s) ⟨x₁, hx₁⟩), show pullback.fst X.hom X.hom = prodFst X from rfl, pbπXX_fst,
          reassoc_of% (show leftGraph (X := pbScheme X s) ⟨x₁, hx₁⟩ ≫ prodFst (pbScheme X s) = (pbScheme X s).hom ≫ x₁ from pullback.lift_fst _ _ _),
          ← Category.assoc z_K_L, show z_K_L ≫ (pbScheme X s).hom = p_LK from hz_K_L_hom]
        dsimp only [p_LK]; rw [Category.assoc p_Lκ p_κK, ← Category.assoc p_κK x₁, ← hx₁_κ_p, Category.assoc x₁_κ, hp_κX_πX]
      · rw [Category.assoc, Category.assoc (leftGraph (X := pbScheme X s) ⟨x₁, hx₁⟩), show pullback.snd X.hom X.hom = prodSnd X from rfl, pbπXX_snd,
          reassoc_of% (show leftGraph (X := pbScheme X s) ⟨x₁, hx₁⟩ ≫ prodSnd (pbScheme X s) = 𝟙 _ from pullback.lift_snd _ _ _)]
        exact hz_K_L_π.trans (pullback.lift_snd _ _ _).symm
    change (z_K_L ≫ leftGraph (X := X_K) ⟨x₁, hx₁⟩ ≫ πXX) default ∈ L.leftShear.source; rw [hz_eq, Scheme.Hom.comp_apply]; exact ((z_A₁ ≫ leftMulResSrc L s_η x₁_κ hx₁_κ) default).2
  let z_A₂ := IsOpenImmersion.lift (πXX_κ ⁻¹ᵁ L.leftShear.source).ι (z_sec ≫ leftGraph (X := X_κ) ⟨y_κ, hy_κ⟩) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim u default, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]; exact hz_Wz.1.2.1)
  have hz_A₂_ι : z_A₂ ≫ (πXX_κ ⁻¹ᵁ L.leftShear.source).ι = z_sec ≫ leftGraph (X := X_κ) ⟨y_κ, hy_κ⟩ := IsOpenImmersion.lift_fac _ _ _; let q_L' : Spec (.of L_ty) ⟶ (X_K ⊗ X_K).left := pullback.lift y_K_L z_K_L (hy_K_L_hom.trans hz_K_L_hom.symm)
  have hq_L'_π : q_L' ≫ πXX = (z_A₂ ≫ (πXX_κ ⁻¹ᵁ L.leftShear.source).ι) ≫ πXX_κ := by
    rw [hz_A₂_ι, hlg_κ y_κ hy_κ z_sec rfl]; dsimp only [πXX, X_K, q_L']; apply pullback.hom_ext
    · rw [Category.assoc, show pullback.fst X.hom X.hom = prodFst X from rfl, pbπXX_fst, show prodFst (pbScheme X s) = pullback.fst (pbScheme X s).hom (pbScheme X s).hom from rfl, pullback.lift_fst_assoc]
      exact hy_K_L_π.trans (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, show pullback.snd X.hom X.hom = prodSnd X from rfl, pbπXX_snd, show prodSnd (pbScheme X s) = pullback.snd (pbScheme X s).hom (pbScheme X s).hom from rfl, pullback.lift_snd_assoc]
      exact hz_K_L_π.trans (pullback.lift_snd _ _ _).symm
  let q_L := IsOpenImmersion.lift U_Φ.ι q_L' (by
    rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim u default]
    exact ⟨by change prodSnd X_K (q_L' default) ∈ Ux₁_src; rw [← Scheme.Hom.comp_apply, show q_L' ≫ prodSnd X_K = z_K_L from pullback.lift_snd _ _ _]; exact hz_in_Ux₁,
      by change (q_L' ≫ πXX) default ∈ L.leftShear.source; rw [hq_L'_π, Scheme.Hom.comp_apply]; exact (z_A₂ default).2⟩)
  have hq_L_ι : q_L ≫ U_Φ.ι = q_L' := IsOpenImmersion.lift_fac _ _ _
  have hΦ_q_eq : q_L ≫ Φ = B_L' := by
    have hΦ_fst : Φ ≫ prodFst X_K = toSrc₁ ≫ lx₁_K.hom ≫ Ux₁_tgt.ι := pullback.lift_fst _ _ _; have hΦ_snd : Φ ≫ prodSnd X_K = toLS_Φ ≫ ls.hom ≫ (πXX ⁻¹ᵁ L.leftShear.target).ι ≫ prodSnd X_K := pullback.lift_snd _ _ _
    have hB'_snd : B_L' ≫ prodSnd X_K = w_K_L := pullback.lift_snd _ _ _; have hB'_fst : B_L' ≫ prodFst X_K = mxz_K_L := by rw [hB'_eq]; exact pullback.lift_fst _ _ _
    apply pullback.hom_ext <;> apply pullback.hom_ext
    · rw [show pullback.fst X.hom s = πX from rfl, show pullback.fst X_K.hom X_K.hom = prodFst X_K from rfl,
        Category.assoc q_L Φ, hΦ_fst, hB'_fst, hmxz_K_L_π]; simp only [Category.assoc]
      have hr1 : Set.range (((q_L ≫ toSrc₁) ≫ Ux₁_src.ι ≫ leftGraph (X := X_K) ⟨x₁, hx₁⟩) ≫ πXX) ⊆ Set.range L.mulDom.ι := by
        rw [Category.assoc (q_L ≫ toSrc₁), Category.assoc Ux₁_src.ι, ← Category.assoc (q_L ≫ toSrc₁) Ux₁_src.ι, Category.assoc q_L toSrc₁, htoSrc₁, ← Category.assoc q_L, hq_L_ι, show q_L' ≫ prodSnd X_K = z_K_L from pullback.lift_snd _ _ _]
        rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact L.leftShear_le (by rw [Subsingleton.elim u default]; exact hz_in_Ux₁)
      rw [← Category.assoc q_L toSrc₁, leftMulIso_mul L s x₁ hx₁ (q_L ≫ toSrc₁) hr1, ← hmL_mul]
      congr 1; rw [← cancel_mono L.mulDom.ι, IsOpenImmersion.lift_fac, hmL]; dsimp only [πXX, X_K]; apply pullback.hom_ext
      · refine Eq.trans ?_ (hm₁_mul.symm.trans (pullback.lift_fst _ _ _).symm)
        rw [Category.assoc (q_L ≫ toSrc₁), Category.assoc Ux₁_src.ι, ← Category.assoc (q_L ≫ toSrc₁) Ux₁_src.ι, Category.assoc q_L toSrc₁, htoSrc₁,
          ← Category.assoc q_L, hq_L_ι, show q_L' ≫ prodSnd X_K = z_K_L from pullback.lift_snd _ _ _,
          Category.assoc, Category.assoc (leftGraph (X := pbScheme X s) ⟨x₁, hx₁⟩), show pullback.fst X.hom X.hom = prodFst X from rfl, pbπXX_fst,
          reassoc_of% (show leftGraph (X := pbScheme X s) ⟨x₁, hx₁⟩ ≫ prodFst (pbScheme X s) = (pbScheme X s).hom ≫ x₁ from pullback.lift_fst _ _ _),
          ← Category.assoc z_K_L, show z_K_L ≫ (pbScheme X s).hom = p_LK from hz_K_L_hom]
        dsimp only [p_LK, x₁_X_L]; rw [Category.assoc p_Lκ p_κK, ← Category.assoc p_κK x₁, ← hx₁_κ_p, Category.assoc x₁_κ, hp_κX_πX]
      · refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
        rw [Category.assoc (q_L ≫ toSrc₁), Category.assoc Ux₁_src.ι, ← Category.assoc (q_L ≫ toSrc₁) Ux₁_src.ι, Category.assoc q_L toSrc₁, htoSrc₁,
          ← Category.assoc q_L, hq_L_ι, show q_L' ≫ prodSnd X_K = z_K_L from pullback.lift_snd _ _ _,
          Category.assoc, Category.assoc (leftGraph (X := pbScheme X s) ⟨x₁, hx₁⟩), show pullback.snd X.hom X.hom = prodSnd X from rfl, pbπXX_snd,
          reassoc_of% (show leftGraph (X := pbScheme X s) ⟨x₁, hx₁⟩ ≫ prodSnd (pbScheme X s) = 𝟙 _ from pullback.lift_snd _ _ _)]
        exact hz_K_L_π
    · rw [show pullback.snd X.hom s = X_K.hom from rfl, show pullback.fst X_K.hom X_K.hom = prodFst X_K from rfl,
        Category.assoc q_L Φ, hΦ_fst, hB'_fst]; simp only [Category.assoc]
      rw [leftMulIso_over, ← Category.assoc toSrc₁, show toSrc₁ ≫ Ux₁_src.ι = U_Φ.ι ≫ prodSnd X_K from htoSrc₁, Category.assoc, Over.w (snd X_K X_K), ← Category.assoc q_L, hq_L_ι,
        ← Over.w (snd X_K X_K), ← Category.assoc q_L', show q_L' ≫ prodSnd X_K = z_K_L from pullback.lift_snd _ _ _, hmxz_K_L_hom, hz_K_L_hom]
    · rw [show pullback.fst X.hom s = πX from rfl, show pullback.snd X_K.hom X_K.hom = prodSnd X_K from rfl,
        Category.assoc q_L Φ, hΦ_snd, hB'_snd, hw_K_L_π]; simp only [Category.assoc]; dsimp only [πXX, X_K]
      rw [← pbπXX_snd, reassoc_of% (pbOpensIso_hom_πXX X s L.leftShear.iso L.leftShear.over), L.leftShear_snd, ← hm₂_mul]
      simp only [← Category.assoc]; congr 1; rw [← cancel_mono L.mulDom.ι]; simp only [Category.assoc, Scheme.homOfLE_ι]
      rw [IsOpenImmersion.lift_fac L.leftShear.source.ι ((pbπXX X s ⁻¹ᵁ L.leftShear.source).ι ≫ pbπXX X s),
        ← Category.assoc toLS_Φ, htoLS_Φ, ← Category.assoc q_L, hq_L_ι, hq_L'_π, hz_A₂_ι, hlg_κ y_κ hy_κ z_sec rfl, hm₂]
    · rw [show pullback.snd X.hom s = X_K.hom from rfl, show pullback.snd X_K.hom X_K.hom = prodSnd X_K from rfl,
        Category.assoc q_L Φ, hΦ_snd, hB'_snd]; simp only [Category.assoc]
      rw [Over.w (snd X_K X_K), hls_over, ← Category.assoc toLS_Φ, show toLS_Φ ≫ (πXX ⁻¹ᵁ L.leftShear.source).ι = U_Φ.ι from htoLS_Φ, ← Category.assoc q_L, hq_L_ι,
        show (pbScheme X s ⊗ pbScheme X s).hom = (X_K ⊗ X_K).hom from rfl, ← Over.w (snd X_K X_K), ← Category.assoc q_L', show q_L' ≫ prodSnd X_K = z_K_L from pullback.lift_snd _ _ _, hw_K_L_hom, hz_K_L_hom]
  let q_pt := U_Φ.ι (q_L default); let : U_Φ.toScheme.Over (Spec (.of K)) := ⟨U_Φ.ι ≫ (X_K ⊗ X_K).hom⟩
  have : Φ.IsOver (Spec (.of K)) := ⟨hΦ_over⟩; have : LocallyOfFiniteType (U_Φ.toScheme ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType (U_Φ.ι ≫ (X_K ⊗ X_K).hom))
  have hΦ_ht : Order.height p_B' ≤ Order.height q_pt := by
    have hpB_q : p_B' = Φ (q_L default) := by dsimp only [p_B']; rw [← hΦ_q_eq]; rfl
    dsimp only [q_pt]; rw [hpB_q, height_apply_of_isOpenImmersion K U_Φ.ι (q_L default)]
    let : Algebra ((X_K ⊗ X_K).left.residueField (Φ (q_L default))) (U_Φ.toScheme.residueField (q_L default)) := (Φ.residueFieldMap (q_L default)).hom.toAlgebra
    have : IsScalarTower K ((X_K ⊗ X_K).left.residueField (Φ (q_L default))) (U_Φ.toScheme.residueField (q_L default)) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ by change (algebraMap K _) c = (Φ.residueFieldMap (q_L default)).hom ((algebraMap K _) c); exact (Φ.residueFieldMap_algebraMap K (q_L default) c).symm
    have hle_tr : Algebra.trdeg K ((X_K ⊗ X_K).left.residueField (Φ (q_L default))) ≤ Algebra.trdeg K (U_Φ.toScheme.residueField (q_L default)) :=
      (le_self_add (a := Algebra.trdeg K ((X_K ⊗ X_K).left.residueField (Φ (q_L default)))) (b := Algebra.trdeg ((X_K ⊗ X_K).left.residueField (Φ (q_L default))) (U_Φ.toScheme.residueField (q_L default)))).trans_eq (trdeg_add_eq K _)
    rw [height_eq_toNat_trdeg_residueField K (Φ (q_L default)), height_eq_toNat_trdeg_residueField K (q_L default)]; exact Nat.cast_le.mpr (Cardinal.toNat_le_toNat hle_tr (trdeg_residueField_lt_aleph0 K (q_L default)))
  have hq_fst : prodFst X_K q_pt = y := by
    dsimp only [q_pt]; rw [← Scheme.Hom.comp_apply _ (prodFst X_K), ← Scheme.Hom.comp_apply q_L, ← Category.assoc, hq_L_ι, show q_L' ≫ prodFst X_K = y_K_L from pullback.lift_fst _ _ _]; dsimp only [y_K_L]; rw [Scheme.Hom.comp_apply, hp_Lκ_pt, hy_hom_pt]
  have hy_ht : (d : ℕ∞) ≤ Order.height y := ENat.add_le_add_iff_right (ENat.natCast_ne_top d) |>.mp <| hpB'_ht.symm.trans_le (hΦ_ht.trans (hq_fst ▸ h_fib_le q_pt))
  have hy_gen := eq_genericPoint_of_height_ge (K := K) hPure_X hy_ht
  let Z_y := irreducibleComponent y; have hZy : Z_y ∈ irreducibleComponents X_K.left := irreducibleComponent_mem_irreducibleComponents y
  have hy_cl : closure {y} = Z_y := by conv_rhs => rw [← (hZy.1.isGenericPoint_genericPoint_closure.trans (isClosed_of_mem_irreducibleComponents Z_y hZy).closure_eq)]; rw [← hy_gen]
  obtain ⟨_, huZy, huU₁⟩ := hU₁.inter_open_nonempty Z_y (isOpen_irreducibleComponent_of_smooth_field X_K.hom hZy) ⟨y, mem_irreducibleComponent⟩
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp (hy_cl ▸ huZy) U₁ U₁.isOpen huU₁
  have hy_U₁ : y ∈ U₁ := (Set.mem_singleton_iff.mp hw2) ▸ hw1; exact ⟨⟨η, hη_V₁⟩, hy_U₁⟩
end StrictBirationalGroupLaw
end Lib.AlgebraicGeometry.Neron.Existence
