module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMulChartsPb
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMulChartsDim
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence.StrictBirationalGroupLaw

open TauCeti TauCeti.AlgebraicGeometry

variable {S : Scheme.{u}} {X : Over S}

private def pbResidueFieldIso (X : Over S) {K : Type u} [Field K] (s : Spec (.of K) ⟶ S) (η : (pbScheme X s).left) :
    let X_K := pbScheme X s; let p_κK := X_K.left.fromSpecResidueField η ≫ X_K.hom
    (pbScheme X (p_κK ≫ s)).left ≅ pullback X_K.hom p_κK :=
  let X_K := pbScheme X s; let πX := pbπX X s; let p_κK := X_K.left.fromSpecResidueField η ≫ X_K.hom
  let s_η := p_κK ≫ s; let X_κ := pbScheme X s_η; let πX_κ := pbπX X s_η
  let p_κX : X_κ.left ⟶ X_K.left := pullback.lift πX_κ (X_κ.hom ≫ p_κK) (by rw [pullback.condition]; rfl)
  have hp_κX_πX : p_κX ≫ πX = πX_κ := pullback.lift_fst _ _ _
  have hp_κX_hom : p_κX ≫ X_K.hom = X_κ.hom ≫ p_κK := pullback.lift_snd _ _ _
  let e_hom : X_κ.left ⟶ pullback X_K.hom p_κK := pullback.lift p_κX X_κ.hom hp_κX_hom
  let e_inv : pullback X_K.hom p_κK ⟶ X_κ.left := pullback.lift (pullback.fst _ _ ≫ πX) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition, show pullback.snd X.hom s = X_K.hom from rfl, pullback.condition_assoc])
  have he_hom_fst : e_hom ≫ pullback.fst _ _ = p_κX := pullback.lift_fst _ _ _
  have he_hom_snd : e_hom ≫ pullback.snd _ _ = X_κ.hom := pullback.lift_snd _ _ _
  have he_inv_fst : e_inv ≫ πX_κ = pullback.fst X_K.hom p_κK ≫ πX := pullback.lift_fst _ _ _
  have he_inv_snd : e_inv ≫ X_κ.hom = pullback.snd X_K.hom p_κK := pullback.lift_snd _ _ _
  ⟨e_hom, e_inv,
    pullback.hom_ext
      (by change (e_hom ≫ e_inv) ≫ πX_κ = 𝟙 X_κ.left ≫ πX_κ; rw [Category.assoc, he_inv_fst, ← Category.assoc, he_hom_fst, hp_κX_πX, Category.id_comp])
      (by change (e_hom ≫ e_inv) ≫ X_κ.hom = 𝟙 X_κ.left ≫ X_κ.hom; rw [Category.assoc, he_inv_snd, he_hom_snd, Category.id_comp]),
    pullback.hom_ext
      (by apply pullback.hom_ext
          · change (e_inv ≫ e_hom) ≫ pullback.fst _ _ ≫ πX = (𝟙 _ ≫ pullback.fst _ _) ≫ πX
            rw [Category.assoc, reassoc_of% he_hom_fst, hp_κX_πX, he_inv_fst, Category.id_comp]
          · change (e_inv ≫ e_hom) ≫ pullback.fst _ _ ≫ X_K.hom = (𝟙 _ ≫ pullback.fst _ _) ≫ X_K.hom
            rw [Category.assoc, reassoc_of% he_hom_fst, hp_κX_hom, ← Category.assoc, he_inv_snd, Category.id_comp, pullback.condition])
      (by rw [Category.assoc, he_hom_snd, he_inv_snd, Category.id_comp])⟩

lemma pb_residueField_isPureDimensional (X : Over S) [Smooth X.hom] {K : Type u} [Field K] (s : Spec (.of K) ⟶ S) (d : ℕ)
    [PureRelativeDimension d (pbScheme X s).hom] (η : (pbScheme X s).left) :
    let X_K := pbScheme X s; let p_κK := X_K.left.fromSpecResidueField η ≫ X_K.hom; let X_κ := pbScheme X (p_κK ≫ s)
    PureRelativeDimension d X_κ.hom ∧ IsPureDimensional d X_κ.left := by
  intro X_K p_κK X_κ; let κ_ty := X_K.left.residueField η; let s_η := p_κK ≫ s
  have : Smooth X_K.hom := inferInstanceAs (Smooth (pullback.snd X.hom s)); have : LocallyOfFiniteType X_K.hom := inferInstance
  have : Smooth X_κ.hom := inferInstanceAs (Smooth (pullback.snd X.hom s_η)); have : LocallyOfFiniteType X_κ.hom := inferInstance
  have : LocallyOfFiniteType (pullback.snd X_K.hom p_κK) := MorphismProperty.of_isPullback (IsPullback.of_hasPullback X_K.hom p_κK) inferInstance
  let e_κ := pbResidueFieldIso X s η
  have hpb_κ : IsPullback e_κ.hom X_κ.hom (pullback.snd X_K.hom p_κK) (𝟙 (Spec κ_ty)) :=
    ⟨⟨by rw [Category.comp_id]; exact pullback.lift_snd _ _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ c.fst ≫ e_κ.inv)
      (fun c ↦ by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
      (fun c ↦ by dsimp only [e_κ, pbResidueFieldIso]; rw [Category.assoc, show X_κ.hom = pullback.snd X.hom s_η from rfl, pullback.lift_snd, c.condition, Category.comp_id])
      (fun c m hm _ ↦ by calc m = m ≫ e_κ.hom ≫ e_κ.inv := by rw [e_κ.hom_inv_id, Category.comp_id]
          _ = (m ≫ e_κ.hom) ≫ e_κ.inv := (Category.assoc _ _ _).symm
          _ = c.fst ≫ e_κ.inv := by rw [hm])⟩⟩
  have : PureRelativeDimension d (pullback.snd X_K.hom p_κK) := PureRelativeDimension.pullback_snd _ _
  have hPure_κ_hom : PureRelativeDimension d X_κ.hom := PureRelativeDimension.of_isPullback hpb_κ
  let : X_κ.left.Over (Spec κ_ty) := ⟨X_κ.hom⟩
  have : LocallyOfFiniteType (X_κ.left ↘ Spec κ_ty) := inferInstanceAs (LocallyOfFiniteType X_κ.hom)
  exact ⟨hPure_κ_hom, (pureRelativeDimension_iff_of_field X_κ.hom).mp hPure_κ_hom |>.2⟩

lemma genericPoint_of_flat_baseChange (X : Over S) {K : Type u} [Field K] (s : Spec (.of K) ⟶ S) (η : (pbScheme X s).left)
    {w₀ : (pbScheme X ((pbScheme X s).left.fromSpecResidueField η ≫ (pbScheme X s).hom ≫ s)).left}
    (hw₀ : w₀ = (irreducibleComponent_mem_irreducibleComponents w₀).1.genericPoint) :
    let X_K := pbScheme X s; let p_κK := X_K.left.fromSpecResidueField η ≫ X_K.hom; let X_κ := pbScheme X (p_κK ≫ s)
    let p_κX : X_κ.left ⟶ X_K.left := pullback.lift (pbπX X (p_κK ≫ s)) (X_κ.hom ≫ p_κK) (by rw [pullback.condition]; rfl)
    p_κX w₀ = (irreducibleComponent_mem_irreducibleComponents (p_κX w₀)).1.genericPoint := by
  intro X_K p_κK X_κ p_κX; let e_κ := pbResidueFieldIso X s η
  have he_fst : e_κ.hom ≫ pullback.fst X_K.hom p_κK = p_κX := pullback.lift_fst _ _ _
  have : Flat p_κK := inferInstance; have : Flat (pullback.fst X_K.hom p_κK) := inferInstance
  have : Flat p_κX := he_fst ▸ MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have hC := irreducibleComponent_mem_irreducibleComponents (p_κX w₀)
  have hclC : closure {hC.1.genericPoint} = irreducibleComponent (p_κX w₀) :=
    hC.1.isGenericPoint_genericPoint_closure.trans (isClosed_of_mem_irreducibleComponents _ hC).closure_eq
  obtain ⟨w', hw'_spec, hw'_eq⟩ := Flat.generalizingMap p_κX
    (specializes_iff_mem_closure.2 (by rw [hclC]; exact mem_irreducibleComponent) : hC.1.genericPoint ⤳ p_κX w₀)
  have hw₀C := irreducibleComponent_mem_irreducibleComponents w₀
  have hcl₀ : closure {w₀} = irreducibleComponent w₀ := by
    conv_lhs => rw [hw₀]
    exact hw₀C.1.isGenericPoint_genericPoint_closure.trans (isClosed_of_mem_irreducibleComponents _ hw₀C).closure_eq
  have heqC : irreducibleComponent w₀ = closure {w'} := hw₀C.eq_of_le isIrreducible_singleton.closure
    (by rw [← hcl₀]; exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 hw'_spec)) isClosed_closure)
  have hw₀_spec : w₀ ⤳ w' := specializes_iff_mem_closure.2 (by rw [hcl₀, heqC]; exact subset_closure (Set.mem_singleton w'))
  calc p_κX w₀ = p_κX w' := congrArg p_κX (hw₀_spec.antisymm hw'_spec).eq
    _ = hC.1.genericPoint := hw'_eq

def pbFiberIso (X : Over S) {K : Type u} [Field K] (s : Spec (.of K) ⟶ S) (η : (pbScheme X s).left) :
    let X_K := pbScheme X s; let p_κK := X_K.left.fromSpecResidueField η ≫ X_K.hom
    (pbScheme X (p_κK ≫ s)).left ≅ (prodFst X_K).fiber η :=
  let X_K := pbScheme X s; let πX := pbπX X s; let p_κK := X_K.left.fromSpecResidueField η ≫ X_K.hom
  let s_η := p_κK ≫ s; let X_κ := pbScheme X s_η; let πX_κ := pbπX X s_η; let η_K := X_K.left.fromSpecResidueField η
  let p_κX : X_κ.left ⟶ X_K.left := pullback.lift πX_κ (X_κ.hom ≫ p_κK) (by rw [pullback.condition]; rfl)
  have hp_κX_πX : p_κX ≫ πX = πX_κ := pullback.lift_fst _ _ _
  let eF_hom : X_κ.left ⟶ (prodFst X_K).fiber η :=
    pullback.lift (pullback.lift (X_κ.hom ≫ η_K) p_κX (by rw [Category.assoc]; exact (pullback.lift_snd _ _ _).symm))
      X_κ.hom (by dsimp only [prodFst]; exact pullback.lift_fst _ _ _)
  let eF_inv : (prodFst X_K).fiber η ⟶ X_κ.left :=
    pullback.lift ((prodFst X_K).fiberι η ≫ prodSnd X_K ≫ πX) ((prodFst X_K).fiberToSpecResidueField η)
      (by rw [Category.assoc, Category.assoc, pullback.condition, show pullback.snd X.hom s = X_K.hom from rfl,
        reassoc_of% (Over.w (snd X_K X_K)), ← Over.w (fst X_K X_K), ← Category.assoc, ← Category.assoc, (prodFst X_K).fiber_fac, Category.assoc]; rfl)
  have heF_hom_ι : eF_hom ≫ (prodFst X_K).fiberι η =
      pullback.lift (X_κ.hom ≫ η_K) p_κX (by rw [Category.assoc]; exact (pullback.lift_snd _ _ _).symm) := pullback.lift_fst _ _ _
  have heF_hom_snd : eF_hom ≫ (prodFst X_K).fiberToSpecResidueField η = X_κ.hom := pullback.lift_snd _ _ _
  have heF_inv_fst : eF_inv ≫ πX_κ = (prodFst X_K).fiberι η ≫ prodSnd X_K ≫ πX := pullback.lift_fst _ _ _
  have heF_inv_snd : eF_inv ≫ X_κ.hom = (prodFst X_K).fiberToSpecResidueField η := pullback.lift_snd _ _ _
  have hl_fst : pullback.lift (X_κ.hom ≫ η_K) p_κX (by rw [Category.assoc]; exact (pullback.lift_snd _ _ _).symm) ≫
      prodFst X_K = X_κ.hom ≫ η_K := pullback.lift_fst _ _ _
  have hl_snd : pullback.lift (X_κ.hom ≫ η_K) p_κX (by rw [Category.assoc]; exact (pullback.lift_snd _ _ _).symm) ≫
      prodSnd X_K = p_κX := pullback.lift_snd _ _ _
  ⟨eF_hom, eF_inv,
    pullback.hom_ext
      (by change (eF_hom ≫ eF_inv) ≫ πX_κ = 𝟙 X_κ.left ≫ πX_κ
          rw [Category.assoc, heF_inv_fst, ← Category.assoc, heF_hom_ι,
            show prodSnd X_K = pullback.snd X_K.hom X_K.hom from rfl, pullback.lift_snd_assoc, hp_κX_πX, Category.id_comp])
      (by change (eF_hom ≫ eF_inv) ≫ X_κ.hom = 𝟙 X_κ.left ≫ X_κ.hom; rw [Category.assoc, heF_inv_snd, heF_hom_snd, Category.id_comp]),
    pullback.hom_ext
      (by change (eF_inv ≫ eF_hom) ≫ (prodFst X_K).fiberι η = 𝟙 _ ≫ (prodFst X_K).fiberι η
          rw [Category.assoc, heF_hom_ι, Category.id_comp]; apply pullback.hom_ext
          · change (eF_inv ≫ _) ≫ prodFst X_K = (prodFst X_K).fiberι η ≫ prodFst X_K
            rw [Category.assoc, hl_fst, ← Category.assoc, heF_inv_snd, ← (prodFst X_K).fiber_fac]
          · change (eF_inv ≫ _) ≫ prodSnd X_K = (prodFst X_K).fiberι η ≫ prodSnd X_K
            rw [Category.assoc, hl_snd]; apply pullback.hom_ext
            · change (eF_inv ≫ p_κX) ≫ πX = ((prodFst X_K).fiberι η ≫ prodSnd X_K) ≫ πX
              rw [Category.assoc, hp_κX_πX, heF_inv_fst, Category.assoc]
            · change (eF_inv ≫ p_κX) ≫ X_K.hom = ((prodFst X_K).fiberι η ≫ prodSnd X_K) ≫ X_K.hom
              rw [Category.assoc, show p_κX ≫ X_K.hom = X_κ.hom ≫ p_κK from pullback.lift_snd _ _ _,
                ← Category.assoc, heF_inv_snd, Category.assoc, Over.w (snd X_K X_K), ← Over.w (fst X_K X_K), ← Category.assoc, (prodFst X_K).fiber_fac_assoc]; rfl)
      (by change (eF_inv ≫ eF_hom) ≫ (prodFst X_K).fiberToSpecResidueField η = 𝟙 _ ≫ (prodFst X_K).fiberToSpecResidueField η
          rw [Category.assoc, heF_hom_snd, heF_inv_snd, Category.id_comp])⟩

lemma pbFiberIso_hom_ι (X : Over S) {K : Type u} [Field K] (s : Spec (.of K) ⟶ S) (η : (pbScheme X s).left) :
    (pbFiberIso X s η).hom ≫ (prodFst (pbScheme X s)).fiberι η =
      pullback.lift ((pbScheme X ((pbScheme X s).left.fromSpecResidueField η ≫ (pbScheme X s).hom ≫ s)).hom ≫
          (pbScheme X s).left.fromSpecResidueField η)
        (pullback.lift (pbπX X ((pbScheme X s).left.fromSpecResidueField η ≫ (pbScheme X s).hom ≫ s))
          ((pbScheme X ((pbScheme X s).left.fromSpecResidueField η ≫ (pbScheme X s).hom ≫ s)).hom ≫
            (pbScheme X s).left.fromSpecResidueField η ≫ (pbScheme X s).hom) (by rw [pullback.condition]; rfl))
        (by rw [Category.assoc]; exact (pullback.lift_snd _ _ _).symm) := pullback.lift_fst _ _ _

abbrev pbπXXX (X : Over S) {K : CommRingCat.{u}} (s : Spec K ⟶ S) :
    ((pbScheme X s ⊗ pbScheme X s) ⊗ pbScheme X s).left ⟶ ((X ⊗ X) ⊗ X).left :=
  pullback.lift
    ((fst (pbScheme X s ⊗ pbScheme X s) (pbScheme X s)).left ≫ pbπXX X s)
    ((snd (pbScheme X s ⊗ pbScheme X s) (pbScheme X s)).left ≫ pbπX X s)
    (by rw [Category.assoc, Category.assoc, pbπXX_over, pullback.condition,
      show pullback.snd X.hom s = (pbScheme X s).hom from rfl, Over.w_assoc, Over.w_assoc])

lemma pbπXXX_over (X : Over S) {K : CommRingCat.{u}} (s : Spec K ⟶ S) :
    pbπXXX X s ≫ ((X ⊗ X) ⊗ X).hom = ((pbScheme X s ⊗ pbScheme X s) ⊗ pbScheme X s).hom ≫ s := by
  rw [← Over.w (fst (X ⊗ X) X), ← Category.assoc,
    show pbπXXX X s ≫ (fst (X ⊗ X) X).left = (fst (pbScheme X s ⊗ pbScheme X s) (pbScheme X s)).left ≫ pbπXX X s from pullback.lift_fst _ _ _,
    Category.assoc, pbπXX_over, Over.w_assoc]

lemma dense_pbXXX_preimage [Smooth X.hom] {K : Type u} [Field K] (s : Spec (.of K) ⟶ S) (s₀ : S)
    (φ : S.residueField s₀ ⟶ .of K) (hs : Spec.map φ ≫ S.fromSpecResidueField s₀ = s)
    {Ω : ((X ⊗ X) ⊗ X).left.Opens} (hΩ : IsSDense ((X ⊗ X) ⊗ X).hom Ω) :
    Dense (pbπXXX X s ⁻¹ᵁ Ω : ((pbScheme X s ⊗ pbScheme X s) ⊗ pbScheme X s).left.Opens).carrier := by
  let T := (X ⊗ X) ⊗ X
  let pF := (fst (pbScheme X s ⊗ pbScheme X s) (pbScheme X s)).left; let pS := (snd (pbScheme X s ⊗ pbScheme X s) (pbScheme X s)).left
  let liftC (c : PullbackCone T.hom s) : c.pt ⟶ ((pbScheme X s ⊗ pbScheme X s) ⊗ pbScheme X s).left :=
    let g1 := pbπXXConeLift X s (c.fst ≫ (fst (X ⊗ X) X).left) c.snd (by rw [Category.assoc, Over.w (fst (X ⊗ X) X)]; exact c.condition)
    let g2 : c.pt ⟶ (pbScheme X s).left := pullback.lift (c.fst ≫ (snd (X ⊗ X) X).left) c.snd (by rw [Category.assoc, Over.w (snd (X ⊗ X) X)]; exact c.condition)
    pullback.lift g1 g2 (by dsimp only [g1, g2]; rw [pbπXXConeLift_snd, show pullback.lift _ c.snd _ ≫ (pbScheme X s).hom = c.snd from pullback.lift_snd _ _ _])
  have hliftC_fst (c : PullbackCone T.hom s) : liftC c ≫ pF = pbπXXConeLift X s (c.fst ≫ (fst (X ⊗ X) X).left) c.snd
      (by rw [Category.assoc, Over.w (fst (X ⊗ X) X)]; exact c.condition) := pullback.lift_fst _ _ _
  have hliftC_snd (c : PullbackCone T.hom s) : liftC c ≫ pS = pullback.lift (c.fst ≫ (snd (X ⊗ X) X).left) c.snd
      (by rw [Category.assoc, Over.w (snd (X ⊗ X) X)]; exact c.condition) := pullback.lift_snd _ _ _
  have hpb_s : IsPullback (pbπXXX X s) ((pbScheme X s ⊗ pbScheme X s) ⊗ pbScheme X s).hom T.hom s :=
    ⟨⟨pbπXXX_over X s⟩, ⟨PullbackCone.IsLimit.mk _ liftC
      (fun c ↦ pullback.hom_ext
        (by rw [Category.assoc, show pbπXXX X s ≫ pullback.fst _ _ = pF ≫ pbπXX X s from pullback.lift_fst _ _ _, ← Category.assoc, hliftC_fst, pbπXXConeLift_πXX]; rfl)
        (by rw [Category.assoc, show pbπXXX X s ≫ pullback.snd _ _ = pS ≫ pbπX X s from pullback.lift_snd _ _ _, ← Category.assoc, hliftC_snd, pullback.lift_fst]; rfl))
      (fun c ↦ by rw [← Over.w (snd (pbScheme X s ⊗ pbScheme X s) (pbScheme X s)), ← Category.assoc,
        show (snd (pbScheme X s ⊗ pbScheme X s) (pbScheme X s)).left = pS from rfl, hliftC_snd,
        show pullback.lift _ c.snd _ ≫ (pbScheme X s).hom = c.snd from pullback.lift_snd _ _ _])
      (fun c m hm₁ hm₂ ↦ pullback.hom_ext
        ((isPullback_pbπXX X s).hom_ext
          (by show (m ≫ pF) ≫ pbπXX X s = (liftC c ≫ pF) ≫ pbπXX X s
              rw [Category.assoc, ← show pbπXXX X s ≫ (fst (X ⊗ X) X).left = pF ≫ pbπXX X s from pullback.lift_fst _ _ _, ← Category.assoc m, hm₁, hliftC_fst, pbπXXConeLift_πXX])
          (by show (m ≫ pF) ≫ (pbScheme X s ⊗ pbScheme X s).hom = (liftC c ≫ pF) ≫ (pbScheme X s ⊗ pbScheme X s).hom
              rw [Category.assoc m, Over.w (fst (pbScheme X s ⊗ pbScheme X s) (pbScheme X s)), hm₂, hliftC_fst, pbπXXConeLift_snd]))
        (pullback.hom_ext
          (by show (m ≫ pS) ≫ pbπX X s = (liftC c ≫ pS) ≫ pbπX X s
              rw [Category.assoc, ← show pbπXXX X s ≫ (snd (X ⊗ X) X).left = pS ≫ pbπX X s from pullback.lift_snd _ _ _, ← Category.assoc m, hm₁, hliftC_snd, pullback.lift_fst])
          (by show (m ≫ pS) ≫ (pbScheme X s).hom = (liftC c ≫ pS) ≫ (pbScheme X s).hom
              rw [Category.assoc m, Over.w (snd (pbScheme X s ⊗ pbScheme X s) (pbScheme X s)), hm₂, hliftC_snd,
                show pullback.lift _ c.snd _ ≫ (pbScheme X s).hom = c.snd from pullback.lift_snd _ _ _])))⟩⟩
  let p : ((pbScheme X s ⊗ pbScheme X s) ⊗ pbScheme X s).left ⟶ T.hom.fiber s₀ :=
    pullback.lift (pbπXXX X s) (((pbScheme X s ⊗ pbScheme X s) ⊗ pbScheme X s).hom ≫ Spec.map φ) (by rw [Category.assoc, hs, pbπXXX_over])
  have hp_fst : p ≫ T.hom.fiberι s₀ = pbπXXX X s := pullback.lift_fst _ _ _
  have hpb : IsPullback p ((pbScheme X s ⊗ pbScheme X s) ⊗ pbScheme X s).hom (T.hom.fiberToSpecResidueField s₀) (Spec.map φ) :=
    .of_right (h₁₂ := T.hom.fiberι s₀) (by rw [hp_fst]; exact hs ▸ hpb_s) (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback T.hom (S.fromSpecResidueField s₀))
  have : UniversallyOpen p := MorphismProperty.of_isPullback hpb.flip inferInstance
  have heq : (pbπXXX X s ⁻¹ᵁ Ω : ((pbScheme X s ⊗ pbScheme X s) ⊗ pbScheme X s).left.Opens).carrier = p ⁻¹' (T.hom.fiberι s₀ ⁻¹' (Ω : Set T.left)) := by
    ext z; change pbπXXX X s z ∈ Ω ↔ T.hom.fiberι s₀ (p z) ∈ Ω; rw [← Scheme.Hom.comp_apply, hp_fst]
  rw [heq]; exact (hΩ s₀).preimage p.isOpenMap

lemma assoc_open_mul_eq_on_pb [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    {K : Type u} [Field K] (s : Spec (.of K) ⟶ S) (s₀ : S) (φ_s : S.residueField s₀ ⟶ .of K)
    (hs_fac : Spec.map φ_s ≫ S.fromSpecResidueField s₀ = s) {d : ℕ} (hPure_X : IsPureDimensional d (pbScheme X s).left)
    {L_ty : Type u} [Field L_ty] {p_LK : Spec (.of L_ty) ⟶ Spec (.of K)}
    (η_K_L y_K_L z_K_L : Spec (.of L_ty) ⟶ (pbScheme X s).left)
    (hη_K : η_K_L ≫ (pbScheme X s).hom = p_LK) (hy_K : y_K_L ≫ (pbScheme X s).hom = p_LK) (hz_K : z_K_L ≫ (pbScheme X s).hom = p_LK)
    (m₁ mL m₂ mR : Spec (.of L_ty) ⟶ L.mulDom.toScheme)
    (hm₁ : m₁ ≫ L.mulDom.ι = pullback.lift (η_K_L ≫ pbπX X s) (y_K_L ≫ pbπX X s) (by
      rw [Category.assoc, pullback.condition, show pullback.snd X.hom s = (pbScheme X s).hom from rfl, reassoc_of% hη_K,
        Category.assoc, pullback.condition, show pullback.snd X.hom s = (pbScheme X s).hom from rfl, reassoc_of% hy_K]))
    (hmL : mL ≫ L.mulDom.ι = pullback.lift (m₁ ≫ L.mulHom) (z_K_L ≫ pbπX X s) (by
      rw [Category.assoc, L.mulOver, reassoc_of% hm₁, ← Over.w (fst X X), ← Category.assoc, Over.fst_left, pullback.lift_fst,
        Category.assoc, pullback.condition, Category.assoc, pullback.condition, show pullback.snd X.hom s = (pbScheme X s).hom from rfl, reassoc_of% hη_K, reassoc_of% hz_K]))
    (hm₂ : m₂ ≫ L.mulDom.ι = pullback.lift (y_K_L ≫ pbπX X s) (z_K_L ≫ pbπX X s) (by
      rw [Category.assoc, pullback.condition, show pullback.snd X.hom s = (pbScheme X s).hom from rfl, reassoc_of% hy_K,
        Category.assoc, pullback.condition, show pullback.snd X.hom s = (pbScheme X s).hom from rfl, reassoc_of% hz_K]))
    (hmR : mR ≫ L.mulDom.ι = pullback.lift (η_K_L ≫ pbπX X s) (m₂ ≫ L.mulHom) (by
      rw [Category.assoc m₂, L.mulOver, reassoc_of% hm₂, ← Over.w (fst X X), ← Category.assoc, Over.fst_left, pullback.lift_fst,
        Category.assoc, pullback.condition, Category.assoc, pullback.condition, show pullback.snd X.hom s = (pbScheme X s).hom from rfl, reassoc_of% hη_K, reassoc_of% hy_K]))
    (mL_K mR_K : Spec (.of L_ty) ⟶ (pbScheme X s).left)
    (hmL_K_π : mL_K ≫ pbπX X s = mL ≫ L.mulHom) (hmL_K_hom : mL_K ≫ (pbScheme X s).hom = p_LK)
    (hmR_K_π : mR_K ≫ pbπX X s = mR ≫ L.mulHom) (hmR_K_hom : mR_K ≫ (pbScheme X s).hom = p_LK)
    (hmL_gen : (d : ℕ∞) ≤ Order.height (mL_K default)) (hmR_gen : (d : ℕ∞) ≤ Order.height (mR_K default)) :
    mL ≫ L.mulHom = mR ≫ L.mulHom := by
  let X_K := pbScheme X s; let πX := pbπX X s; let T := (X ⊗ X) ⊗ X; let T_K := (X_K ⊗ X_K) ⊗ X_K
  let p12 := (fst (X ⊗ X) X).left; let p3 := (snd (X ⊗ X) X).left
  let p1 := (α_ X X X).hom.left ≫ (fst X (X ⊗ X)).left; let p23 := (α_ X X X).hom.left ≫ (snd X (X ⊗ X)).left
  let V₁ := p12 ⁻¹ᵁ L.mulDom; let V₂ := p23 ⁻¹ᵁ L.mulDom
  let g₁ : V₁.toScheme ⟶ (X ⊗ X).left := pullback.lift ((p12 ∣_ L.mulDom) ≫ L.mulHom) (V₁.ι ≫ p3)
    (by rw [Category.assoc, L.mulOver, morphismRestrict_ι_assoc, Over.w, Category.assoc, Over.w])
  let g₂ : V₂.toScheme ⟶ (X ⊗ X).left := pullback.lift (V₂.ι ≫ p1) ((p23 ∣_ L.mulDom) ≫ L.mulHom)
    (by symm; rw [Category.assoc, L.mulOver, morphismRestrict_ι_assoc, Category.assoc, Over.w, Over.w]; dsimp only [p1]; rw [Category.assoc, Category.assoc, Over.w, Over.w])
  let Ω₁ := V₁.ι ''ᵁ (g₁ ⁻¹ᵁ L.mulDom); let Ω₂ := V₂.ι ''ᵁ (g₂ ⁻¹ᵁ L.mulDom); let Ω := Ω₁ ⊓ Ω₂
  let lhs : Ω₁.toScheme ⟶ X.left := (V₁.ι.isoImage _).inv ≫ (g₁ ∣_ L.mulDom) ≫ L.mulHom
  let rhs : Ω₂.toScheme ⟶ X.left := (V₂.ι.isoImage _).inv ≫ (g₂ ∣_ L.mulDom) ≫ L.mulHom
  have hEval : ∀ {p : T.left ⟶ (X ⊗ X).left} {g : (p ⁻¹ᵁ L.mulDom).toScheme ⟶ (X ⊗ X).left} {W : Scheme.{u}} (φ : W ⟶ T.left) (m : W ⟶ L.mulDom.toScheme)
      (hV : Set.range φ ⊆ Set.range (p ⁻¹ᵁ L.mulDom).ι), IsOpenImmersion.lift (p ⁻¹ᵁ L.mulDom).ι φ hV ≫ g = m ≫ L.mulDom.ι →
      ∃ hΩ : Set.range φ ⊆ Set.range ((p ⁻¹ᵁ L.mulDom).ι ''ᵁ (g ⁻¹ᵁ L.mulDom)).ι,
        IsOpenImmersion.lift _ φ hΩ ≫ ((p ⁻¹ᵁ L.mulDom).ι.isoImage _).inv ≫ (g ∣_ L.mulDom) ≫ L.mulHom = m ≫ L.mulHom := fun {p g W} φ m hV hfg ↦ by
    have hΩ : Set.range φ ⊆ Set.range ((p ⁻¹ᵁ L.mulDom).ι ''ᵁ (g ⁻¹ᵁ L.mulDom)).ι := by
      rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]
      exact ⟨IsOpenImmersion.lift (p ⁻¹ᵁ L.mulDom).ι φ hV w, show (IsOpenImmersion.lift (p ⁻¹ᵁ L.mulDom).ι φ hV ≫ g) w ∈ L.mulDom by rw [hfg, Scheme.Hom.comp_apply]; exact (m w).2,
        congrArg (fun ψ : W ⟶ T.left ↦ ψ w) (IsOpenImmersion.lift_fac (p ⁻¹ᵁ L.mulDom).ι φ hV)⟩
    refine ⟨hΩ, ?_⟩; rw [← Category.assoc, ← Category.assoc]; congr 1
    have hlift : IsOpenImmersion.lift _ φ hΩ ≫ ((p ⁻¹ᵁ L.mulDom).ι.isoImage _).inv ≫ (g ⁻¹ᵁ L.mulDom).ι = IsOpenImmersion.lift (p ⁻¹ᵁ L.mulDom).ι φ hV := by
      rw [← cancel_mono (p ⁻¹ᵁ L.mulDom).ι, Category.assoc, Category.assoc, Scheme.Hom.isoImage_inv_ι, IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac]
    rw [← cancel_mono L.mulDom.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, Category.assoc (IsOpenImmersion.lift _ _ _), hlift, hfg]
  have hV_of : ∀ {p : T.left ⟶ (X ⊗ X).left} {W : Scheme.{u}} {φ : W ⟶ T.left}, Set.range (φ ≫ p) ⊆ Set.range L.mulDom.ι → Set.range φ ⊆ Set.range (p ⁻¹ᵁ L.mulDom).ι :=
    fun {p W φ} h _ ⟨w, hw⟩ ↦ by subst hw; rw [Scheme.Opens.range_ι]; change (φ ≫ p) w ∈ (L.mulDom : Set _); rw [← Scheme.Opens.range_ι]; exact h ⟨w, rfl⟩
  obtain ⟨hA₁, heA₁⟩ := hEval (p := p12) (g := g₁) L.assocDom.ι (IsOpenImmersion.lift L.mulDom.ι _ L.assocOuterLeftIn) (hV_of L.assocLeftIn)
    (pullback.hom_ext
      (by rw [Category.assoc, pullback.lift_fst, Category.assoc, IsOpenImmersion.lift_fac_assoc, pullback.lift_fst, ← Category.assoc]
          congr 1; rw [← cancel_mono L.mulDom.ι, Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac])
      (by rw [Category.assoc, pullback.lift_snd, IsOpenImmersion.lift_fac_assoc, Category.assoc, IsOpenImmersion.lift_fac_assoc, pullback.lift_snd]))
  obtain ⟨hA₂, heA₂⟩ := hEval (p := p23) (g := g₂) L.assocDom.ι (IsOpenImmersion.lift L.mulDom.ι _ L.assocOuterRightIn) (hV_of L.assocRightIn)
    (pullback.hom_ext
      (by rw [Category.assoc, pullback.lift_fst, IsOpenImmersion.lift_fac_assoc, Category.assoc, IsOpenImmersion.lift_fac_assoc, pullback.lift_fst])
      (by rw [Category.assoc, pullback.lift_snd, Category.assoc, IsOpenImmersion.lift_fac_assoc, pullback.lift_snd, ← Category.assoc]
          congr 1; rw [← cancel_mono L.mulDom.ι, Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac]))
  have hA : L.assocDom ≤ Ω := le_inf (fun x hx ↦ by change x ∈ (Ω₁ : Set _); rw [← Scheme.Opens.range_ι]; exact hA₁ ⟨⟨x, hx⟩, rfl⟩)
    (fun x hx ↦ by change x ∈ (Ω₂ : Set _); rw [← Scheme.Opens.range_ι]; exact hA₂ ⟨⟨x, hx⟩, rfl⟩)
  have hA_eq : T.left.homOfLE (hA.trans inf_le_left) ≫ lhs = T.left.homOfLE (hA.trans inf_le_right) ≫ rhs := by
    rw [show T.left.homOfLE (hA.trans inf_le_left) = IsOpenImmersion.lift Ω₁.ι L.assocDom.ι hA₁ by rw [← cancel_mono Ω₁.ι, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac],
        show T.left.homOfLE (hA.trans inf_le_right) = IsOpenImmersion.lift Ω₂.ι L.assocDom.ι hA₂ by rw [← cancel_mono Ω₂.ι, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac],
        heA₁, heA₂]; exact L.assoc_eq
  let πXXX := pbπXXX X s; let Ω_K := πXXX ⁻¹ᵁ Ω
  let lift_Ω₁ := IsOpenImmersion.lift Ω₁.ι (Ω_K.ι ≫ πXXX) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2.1)
  let lift_Ω₂ := IsOpenImmersion.lift Ω₂.ι (Ω_K.ι ≫ πXXX) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2.2)
  have hlift_Ω₁ : lift_Ω₁ ≫ Ω₁.ι = Ω_K.ι ≫ πXXX := IsOpenImmersion.lift_fac _ _ _; have hlift_Ω₂ : lift_Ω₂ ≫ Ω₂.ι = Ω_K.ι ≫ πXXX := IsOpenImmersion.lift_fac _ _ _
  let lhs_K : Ω_K.toScheme ⟶ X_K.left := pullback.lift (lift_Ω₁ ≫ lhs) (Ω_K.ι ≫ T_K.hom) (by
    rw [Category.assoc, show lhs ≫ X.hom = Ω₁.ι ≫ T.hom from by dsimp only [lhs]; rw [Category.assoc, Category.assoc, L.mulOver, morphismRestrict_ι_assoc,
      ← Over.w (snd X X), reassoc_of% (show g₁ ≫ prodSnd X = V₁.ι ≫ p3 from pullback.lift_snd _ _ _), Over.w, Scheme.Hom.isoImage_inv_ι_assoc], ← Category.assoc, hlift_Ω₁, Category.assoc, pbπXXX_over, Category.assoc])
  let rhs_K : Ω_K.toScheme ⟶ X_K.left := pullback.lift (lift_Ω₂ ≫ rhs) (Ω_K.ι ≫ T_K.hom) (by
    rw [Category.assoc, show rhs ≫ X.hom = Ω₂.ι ≫ T.hom from by dsimp only [rhs]; rw [Category.assoc, Category.assoc, L.mulOver, morphismRestrict_ι_assoc,
      ← Over.w (fst X X), reassoc_of% (show g₂ ≫ prodFst X = V₂.ι ≫ p1 from pullback.lift_fst _ _ _), Category.assoc, Over.w, Over.w, Scheme.Hom.isoImage_inv_ι_assoc], ← Category.assoc, hlift_Ω₂, Category.assoc, pbπXXX_over, Category.assoc])
  have hlhs_K_π : lhs_K ≫ πX = lift_Ω₁ ≫ lhs := pullback.lift_fst _ _ _; have hlhs_K_hom : lhs_K ≫ X_K.hom = Ω_K.ι ≫ T_K.hom := pullback.lift_snd _ _ _
  have hrhs_K_π : rhs_K ≫ πX = lift_Ω₂ ≫ rhs := pullback.lift_fst _ _ _; have hrhs_K_hom : rhs_K ≫ X_K.hom = Ω_K.ι ≫ T_K.hom := pullback.lift_snd _ _ _
  let σ_K : Spec (.of L_ty) ⟶ T_K.left := pullback.lift (pullback.lift η_K_L y_K_L (hη_K.trans hy_K.symm)) z_K_L
    (by rw [← Over.w (fst X_K X_K), ← Category.assoc, Over.fst_left, pullback.lift_fst]; exact hη_K.trans hz_K.symm)
  let σ : Spec (.of L_ty) ⟶ T.left := σ_K ≫ πXXX
  have hσ_cond : ∀ {a b : Spec (.of L_ty) ⟶ X_K.left}, a ≫ X_K.hom = p_LK → b ≫ X_K.hom = p_LK → (a ≫ πX) ≫ X.hom = (b ≫ πX) ≫ X.hom := fun ha hb ↦ by
    rw [Category.assoc, pullback.condition, show pullback.snd X.hom s = X_K.hom from rfl, reassoc_of% ha, Category.assoc, pullback.condition, show pullback.snd X.hom s = X_K.hom from rfl, reassoc_of% hb]
  have hσ12 : σ ≫ p12 = pullback.lift (η_K_L ≫ πX) (y_K_L ≫ πX) (hσ_cond hη_K hy_K) := by
    have h1 : σ_K ≫ (fst (X_K ⊗ X_K) X_K).left = pullback.lift η_K_L y_K_L (hη_K.trans hy_K.symm) := pullback.lift_fst _ _ _
    have h2 : πXXX ≫ p12 = (fst (X_K ⊗ X_K) X_K).left ≫ pbπXX X s := pullback.lift_fst _ _ _
    apply pullback.hom_ext
    · rw [Category.assoc, show pullback.fst X.hom X.hom = prodFst X from rfl, show σ ≫ p12 ≫ prodFst X = σ_K ≫ (πXXX ≫ p12) ≫ prodFst X from by dsimp only [σ]; simp only [Category.assoc], h2, Category.assoc, pbπXX_fst, ← Category.assoc σ_K, h1, ← Category.assoc _ (prodFst X_K)]; dsimp only [prodFst]; rw [Over.fst_left, pullback.lift_fst, Over.fst_left, pullback.lift_fst]
    · rw [Category.assoc, show pullback.snd X.hom X.hom = prodSnd X from rfl, show σ ≫ p12 ≫ prodSnd X = σ_K ≫ (πXXX ≫ p12) ≫ prodSnd X from by dsimp only [σ]; simp only [Category.assoc], h2, Category.assoc, pbπXX_snd, ← Category.assoc σ_K, h1, ← Category.assoc _ (prodSnd X_K)]; dsimp only [prodSnd]; rw [Over.snd_left, pullback.lift_snd, Over.snd_left, pullback.lift_snd]
  have hσ3 : σ ≫ p3 = z_K_L ≫ πX := by
    dsimp only [σ]; rw [Category.assoc, show πXXX ≫ p3 = (snd (X_K ⊗ X_K) X_K).left ≫ πX from pullback.lift_snd _ _ _,
      ← Category.assoc, show σ_K ≫ (snd (X_K ⊗ X_K) X_K).left = z_K_L from pullback.lift_snd _ _ _]
  have hσ1 : σ ≫ p1 = η_K_L ≫ πX := by
    rw [show p1 = p12 ≫ prodFst X from by simpa only [p1, p12, prodFst, ← Over.comp_left] using congrArg Over.Hom.left (associator_hom_fst X X X),
      ← Category.assoc, hσ12]; dsimp only [prodFst]; rw [Over.fst_left, pullback.lift_fst]
  have hσ23 : σ ≫ p23 = pullback.lift (y_K_L ≫ πX) (z_K_L ≫ πX) (hσ_cond hy_K hz_K) := pullback.hom_ext
    (by rw [Category.assoc, show pullback.fst X.hom X.hom = prodFst X from rfl,
          show p23 ≫ prodFst X = p12 ≫ prodSnd X from by simpa only [p23, p12, prodFst, prodSnd, ← Over.comp_left, Category.assoc] using congrArg Over.Hom.left (associator_hom_snd_fst X X X),
          ← Category.assoc, hσ12]; dsimp only [prodSnd, prodFst]; rw [Over.snd_left, Over.fst_left, pullback.lift_snd, pullback.lift_fst])
    (by rw [Category.assoc, show pullback.snd X.hom X.hom = prodSnd X from rfl,
          show p23 ≫ prodSnd X = p3 from by simpa only [p23, p3, prodSnd, ← Over.comp_left, Category.assoc] using congrArg Over.Hom.left (associator_hom_snd_snd X X X),
          hσ3]; dsimp only [prodSnd]; rw [Over.snd_left, pullback.lift_snd])
  have hσV₁ : Set.range σ ⊆ Set.range V₁.ι := hV_of (by rw [hσ12, ← hm₁]; rintro _ ⟨w, rfl⟩; exact ⟨_, rfl⟩)
  have hσV₂ : Set.range σ ⊆ Set.range V₂.ι := hV_of (by rw [hσ23, ← hm₂]; rintro _ ⟨w, rfl⟩; exact ⟨_, rfl⟩)
  obtain ⟨hZ₁, heZ₁⟩ := hEval (p := p12) (g := g₁) σ mL hσV₁ (pullback.hom_ext
    (by rw [Category.assoc, pullback.lift_fst, Category.assoc, reassoc_of% hmL, pullback.lift_fst, ← Category.assoc _ _ L.mulHom]
        congr 1; rw [← cancel_mono L.mulDom.ι, Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc, hσ12, hm₁])
    (by rw [Category.assoc, pullback.lift_snd, IsOpenImmersion.lift_fac_assoc, hσ3, hmL, pullback.lift_snd]))
  obtain ⟨hZ₂, heZ₂⟩ := hEval (p := p23) (g := g₂) σ mR hσV₂ (pullback.hom_ext
    (by rw [Category.assoc, pullback.lift_fst, IsOpenImmersion.lift_fac_assoc, hσ1, hmR, pullback.lift_fst])
    (by rw [Category.assoc, pullback.lift_snd, Category.assoc, reassoc_of% hmR, pullback.lift_snd, ← Category.assoc _ _ L.mulHom]
        congr 1; rw [← cancel_mono L.mulDom.ι, Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc, hσ23, hm₂]))
  let σ_Ω := IsOpenImmersion.lift Ω_K.ι σ_K (by
    rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]
    exact ⟨by rw [← Scheme.Opens.range_ι]; exact hZ₁ ⟨u, rfl⟩, by rw [← Scheme.Opens.range_ι]; exact hZ₂ ⟨u, rfl⟩⟩)
  have hσ_Ω_ι : σ_Ω ≫ Ω_K.ι = σ_K := IsOpenImmersion.lift_fac _ _ _
  have hσ_hom : σ_K ≫ T_K.hom = p_LK := by
    have hfst : σ_K ≫ (fst (X_K ⊗ X_K) X_K).left = pullback.lift η_K_L y_K_L (hη_K.trans hy_K.symm) := pullback.lift_fst _ _ _
    have hfst2 : pullback.lift η_K_L y_K_L (hη_K.trans hy_K.symm) ≫ (fst X_K X_K).left = η_K_L := pullback.lift_fst _ _ _
    rw [← Over.w (fst (X_K ⊗ X_K) X_K), ← Category.assoc, hfst, ← Over.w (fst X_K X_K), ← Category.assoc, hfst2, hη_K]
  have hσ_lhs : σ_Ω ≫ lhs_K = mL_K := pullback.hom_ext
    (by rw [Category.assoc, show pullback.fst X.hom s = πX from rfl, hlhs_K_π, hmL_K_π, ← heZ₁, ← Category.assoc,
          show σ_Ω ≫ lift_Ω₁ = IsOpenImmersion.lift Ω₁.ι σ hZ₁ by rw [← cancel_mono Ω₁.ι, Category.assoc, hlift_Ω₁, ← Category.assoc, hσ_Ω_ι, IsOpenImmersion.lift_fac]])
    (by rw [Category.assoc, show pullback.snd X.hom s = X_K.hom from rfl, hlhs_K_hom, ← Category.assoc, hσ_Ω_ι, hσ_hom, hmL_K_hom])
  have hσ_rhs : σ_Ω ≫ rhs_K = mR_K := pullback.hom_ext
    (by rw [Category.assoc, show pullback.fst X.hom s = πX from rfl, hrhs_K_π, hmR_K_π, ← heZ₂, ← Category.assoc,
          show σ_Ω ≫ lift_Ω₂ = IsOpenImmersion.lift Ω₂.ι σ hZ₂ by rw [← cancel_mono Ω₂.ι, Category.assoc, hlift_Ω₂, ← Category.assoc, hσ_Ω_ι, IsOpenImmersion.lift_fac]])
    (by rw [Category.assoc, show pullback.snd X.hom s = X_K.hom from rfl, hrhs_K_hom, ← Category.assoc, hσ_Ω_ι, hσ_hom, hmR_K_hom])
  let A_K : Ω_K.toScheme.Opens := Ω_K.ι ⁻¹ᵁ (πXXX ⁻¹ᵁ L.assocDom)
  have hAK_eq : A_K.ι ≫ lhs_K = A_K.ι ≫ rhs_K := pullback.hom_ext
    (by let toA := IsOpenImmersion.lift L.assocDom.ι (A_K.ι ≫ Ω_K.ι ≫ πXXX) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2)
        have htoA : toA ≫ L.assocDom.ι = A_K.ι ≫ Ω_K.ι ≫ πXXX := IsOpenImmersion.lift_fac _ _ _
        rw [Category.assoc, show pullback.fst X.hom s = πX from rfl, hlhs_K_π, Category.assoc, hrhs_K_π, ← Category.assoc A_K.ι lift_Ω₁, ← Category.assoc A_K.ι lift_Ω₂,
            show A_K.ι ≫ lift_Ω₁ = toA ≫ T.left.homOfLE (hA.trans inf_le_left) by rw [← cancel_mono Ω₁.ι, Category.assoc, hlift_Ω₁, Category.assoc, Scheme.homOfLE_ι, htoA],
            show A_K.ι ≫ lift_Ω₂ = toA ≫ T.left.homOfLE (hA.trans inf_le_right) by rw [← cancel_mono Ω₂.ι, Category.assoc, hlift_Ω₂, Category.assoc, Scheme.homOfLE_ι, htoA],
            Category.assoc, Category.assoc, hA_eq])
    (by rw [Category.assoc, show pullback.snd X.hom s = X_K.hom from rfl, hlhs_K_hom, Category.assoc, hrhs_K_hom])
  have : Smooth X_K.hom := inferInstanceAs (Smooth (pullback.snd X.hom s)); have : LocallyOfFiniteType X_K.hom := inferInstance
  let : X_K.left.Over (Spec (.of K)) := ⟨X_K.hom⟩; have : LocallyOfFiniteType (X_K.left ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType X_K.hom)
  have hpt_eq : lhs_K (σ_Ω default) = rhs_K (σ_Ω default) := by
    have hgenL : lhs_K (σ_Ω default) = (irreducibleComponent_mem_irreducibleComponents (lhs_K (σ_Ω default))).1.genericPoint := by
      rw [show lhs_K (σ_Ω default) = mL_K default by rw [← Scheme.Hom.comp_apply, hσ_lhs]]; exact eq_genericPoint_of_height_ge (K := K) hPure_X hmL_gen
    have hgenR : rhs_K (σ_Ω default) = (irreducibleComponent_mem_irreducibleComponents (rhs_K (σ_Ω default))).1.genericPoint := by
      rw [show rhs_K (σ_Ω default) = mR_K default by rw [← Scheme.Hom.comp_apply, hσ_rhs]]; exact eq_genericPoint_of_height_ge (K := K) hPure_X hmR_gen
    let C := irreducibleComponent (lhs_K (σ_Ω default)); have hC_mem := irreducibleComponent_mem_irreducibleComponents (lhs_K (σ_Ω default))
    have hAK_dense : Dense A_K.carrier := (dense_pbXXX_preimage s s₀ φ_s hs_fac L.sDense_assocDom).preimage Ω_K.ι.isOpenEmbedding.isOpenMap
    have hsub : (lhs_K ⁻¹' C) ∩ A_K.carrier ⊆ rhs_K ⁻¹' C := fun x ⟨hxC, hxA⟩ ↦ by
      have hx_eq : lhs_K x = rhs_K x := by change (A_K.ι ≫ lhs_K) ⟨x, hxA⟩ = (A_K.ι ≫ rhs_K) ⟨x, hxA⟩; rw [hAK_eq]
      change rhs_K x ∈ C; rw [← hx_eq]; exact hxC
    have hC_rhs : rhs_K (σ_Ω default) ∈ C := (closure_minimal hsub ((isClosed_of_mem_irreducibleComponents C hC_mem).preimage rhs_K.continuous))
      (hAK_dense.open_subset_closure_inter ((isOpen_irreducibleComponent_of_smooth_field X_K.hom hC_mem).preimage lhs_K.continuous) (by change lhs_K (σ_Ω default) ∈ C; exact mem_irreducibleComponent))
    have hCR := irreducibleComponent_mem_irreducibleComponents (rhs_K (σ_Ω default))
    have hclR : closure {rhs_K (σ_Ω default)} = irreducibleComponent (rhs_K (σ_Ω default)) := by
      conv_rhs => rw [← hCR.1.isGenericPoint_genericPoint_closure.trans (isClosed_of_mem_irreducibleComponents _ hCR).closure_eq, ← hgenR]
    have heq_CR : irreducibleComponent (rhs_K (σ_Ω default)) = C :=
      hCR.eq_of_le hC_mem.1 (by rw [← hclR]; exact closure_minimal (Set.singleton_subset_iff.2 hC_rhs) (isClosed_of_mem_irreducibleComponents C hC_mem))
    have hgen_eq : ∀ (A B : Set X_K.left) (hA : A ∈ irreducibleComponents X_K.left) (hB : B ∈ irreducibleComponents X_K.left),
        A = B → hA.1.genericPoint = hB.1.genericPoint := by intro A B hA hB h; subst h; rfl
    rw [hgenL, hgenR]; exact hgen_eq _ _ hC_mem hCR heq_CR.symm
  obtain ⟨_, ⟨U_aff : X_K.left.Opens, hU_aff, rfl⟩, hξU, -⟩ := X_K.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (lhs_K (σ_Ω default))) isOpen_univ
  have : IsAffine U_aff.toScheme := hU_aff; let W_aff : Ω_K.toScheme.Opens := (lhs_K ⁻¹ᵁ U_aff) ⊓ (rhs_K ⁻¹ᵁ U_aff)
  let σ_W := IsOpenImmersion.lift W_aff.ι σ_Ω (by
    rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim u default]
    exact ⟨hξU, show rhs_K (σ_Ω default) ∈ U_aff by rw [← hpt_eq]; exact hξU⟩)
  let f₁ := IsOpenImmersion.lift U_aff.ι (W_aff.ι ≫ lhs_K) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2.1)
  let f₂ := IsOpenImmersion.lift U_aff.ι (W_aff.ι ≫ rhs_K) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2.2)
  have hf₁ : f₁ ≫ U_aff.ι = W_aff.ι ≫ lhs_K := IsOpenImmersion.lift_fac _ _ _; have hf₂ : f₂ ≫ U_aff.ι = W_aff.ι ≫ rhs_K := IsOpenImmersion.lift_fac _ _ _
  have : IsReduced X_K.left := X_K.hom.isReduced_of_smooth; have : IsReduced (X_K ⊗ X_K).left := (pullback.fst X_K.hom X_K.hom).isReduced_of_smooth
  have : IsReduced T_K.left := (pullback.fst (X_K ⊗ X_K).hom X_K.hom).isReduced_of_smooth
  have : IsReduced Ω_K.toScheme := isReduced_of_isOpenImmersion Ω_K.ι; have : IsReduced W_aff.toScheme := isReduced_of_isOpenImmersion W_aff.ι
  let A_W : W_aff.toScheme.Opens := W_aff.ι ⁻¹ᵁ A_K
  have hAW_dense : Dense A_W.carrier := (dense_pbXXX_preimage s s₀ φ_s hs_fac L.sDense_assocDom).preimage (W_aff.ι ≫ Ω_K.ι).isOpenEmbedding.isOpenMap
  have : IsIso (⊤ : W_aff.toScheme.Opens).ι := isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by simp)
  have : IsSchemeTheoreticallyDominant (W_aff.toScheme.homOfLE (le_top : A_W ≤ ⊤)) := Opens.isSchemeTheoreticallyDominant_homOfLE (fun x _ ↦ hAW_dense x) le_top
  have hf_eq : f₁ = f₂ := (cancel_epi (⊤ : W_aff.toScheme.Opens).ι).mp <|
    TauCeti.ext_of_isSchemeTheoreticallyDominant (W_aff.toScheme.homOfLE (le_top : A_W ≤ ⊤)) (terminal.from U_aff.toScheme) (terminal.hom_ext _ _) (by
      rw [← cancel_mono U_aff.ι, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc, hf₁, hf₂, ← Category.assoc A_W.ι, ← Category.assoc A_W.ι,
        show A_W.ι ≫ W_aff.ι = IsOpenImmersion.lift A_K.ι (A_W.ι ≫ W_aff.ι) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2) ≫ A_K.ι from
          (IsOpenImmersion.lift_fac _ _ _).symm, Category.assoc, Category.assoc, hAK_eq])
  rw [← hmL_K_π, ← hmR_K_π, show mL_K = mR_K by rw [← hσ_lhs, ← hσ_rhs, ← show σ_W ≫ W_aff.ι = σ_Ω from IsOpenImmersion.lift_fac _ _ _,
    Category.assoc, Category.assoc, ← hf₁, ← hf₂, ← Category.assoc σ_W, ← Category.assoc σ_W, hf_eq]]

end Lib.AlgebraicGeometry.Neron.Existence.StrictBirationalGroupLaw
