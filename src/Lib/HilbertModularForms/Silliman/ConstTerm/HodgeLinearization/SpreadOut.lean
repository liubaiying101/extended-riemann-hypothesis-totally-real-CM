module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GenericExt
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.StalkNeron
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation

/-!
# Spreading `W`-Maps out from `Spec 𝒪_{W,x}`

`exists_spread`: for `A B : Over W` with `A ⟶ W` quasi-compact quasi-separated and `B ⟶ W`
locally of finite presentation, every `W`-map `ψ : A ×_W Spec 𝒪_{W,x} ⟶ B` is the restriction
(`pbMap` along the cone leg) of a `W`-map `A ×_W D ⟶ B` over some principal affine
neighbourhood `stalkStage x k : D ⟶ W` of `x`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

universe u

variable {W : Scheme.{u}}

section Comparison

variable {A : Over W}

@[reassoc]
lemma pullbackCompIsoOfEq_inv_app_left_fst_fst {T₁ T₂ : Scheme.{u}} {a : T₁ ⟶ T₂}
    {b : T₂ ⟶ W} {d : T₁ ⟶ W} (h : a ≫ b = d) (A : Over W) :
    ((Over.pullbackCompIsoOfEq h).inv.app A).left ≫ pullback.fst (pullback.snd A.hom b) a ≫
      pullback.fst A.hom b = pullback.fst A.hom d := by
  rw [← Over.pullbackCompIsoOfEq_hom_app_left_fst h A, ← Category.assoc, ← Over.comp_left,
    Iso.inv_hom_id_app]
  rfl

@[reassoc]
lemma pullbackCompIsoOfEq_inv_app_left_snd {T₁ T₂ : Scheme.{u}} {a : T₁ ⟶ T₂}
    {b : T₂ ⟶ W} {d : T₁ ⟶ W} (h : a ≫ b = d) (A : Over W) :
    ((Over.pullbackCompIsoOfEq h).inv.app A).left ≫ pullback.snd (pullback.snd A.hom b) a =
      pullback.snd A.hom d :=
  Over.w ((Over.pullbackCompIsoOfEq h).inv.app A)

/-- Comparison square between `pbMap` and `Over.pullbackCompIsoOfEq`. -/
lemma pbMap_pullbackCompIsoOfEq {T₁ T₂ T₃ : Scheme.{u}} (a : T₁ ⟶ T₂) (f' : T₂ ⟶ T₃)
    (c' : T₁ ⟶ T₃) (hac : a ≫ f' = c') (g₀ : T₃ ⟶ W) {gk : T₂ ⟶ W} {φ : T₁ ⟶ W}
    (h₁ : f' ≫ g₀ = gk) (h₂ : c' ≫ g₀ = φ) (hk : a ≫ gk = φ) :
    pbMap A a hk ≫ ((Over.pullbackCompIsoOfEq h₁).inv.app A).left =
      ((Over.pullbackCompIsoOfEq h₂).inv.app A).left ≫
        pbMap ((Over.pullback g₀).obj A) a hac := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, pbMap_fst]
      simp only [Over.pullback_obj_hom, Over.pullback_obj_left,
        pullbackCompIsoOfEq_inv_app_left_fst_fst, pbMap_fst]
    · have hc : pullback.fst ((Over.pullback g₀).obj A).hom f' ≫ pullback.snd A.hom g₀ =
          pullback.snd ((Over.pullback g₀).obj A).hom f' ≫ f' := pullback.condition
      simp only [Category.assoc]
      rw [hc]
      simp only [pbMap_snd_assoc]
      simp only [Over.pullback_obj_hom, Over.pullback_obj_left,
        pullbackCompIsoOfEq_inv_app_left_snd_assoc, pbMap_snd_assoc, hac]
  · simp only [Category.assoc, pbMap_snd]
    simp only [Over.pullback_obj_hom, Over.pullback_obj_left,
      pullbackCompIsoOfEq_inv_app_left_snd, pbMap_snd, pullbackCompIsoOfEq_inv_app_left_snd_assoc]

@[reassoc]
lemma ovOf_comp_inv_left_fst_fst {B : Over W} {T₁ T₂ : Scheme.{u}} {a : T₁ ⟶ T₂}
    {b : T₂ ⟶ W} {d : T₁ ⟶ W} (h : a ≫ b = d) (ψ : pullback A.hom d ⟶ B.left)
    (hψ : IsOverMap A B d ψ) :
    (ovOf d ψ hψ ≫ (Over.pullbackCompIsoOfEq h).inv.app B).left ≫
      pullback.fst (pullback.snd B.hom b) a ≫ pullback.fst B.hom b = ψ := by
  rw [Over.comp_left, Category.assoc, pullbackCompIsoOfEq_inv_app_left_fst_fst, ovOf_left_fst]

lemma inv_hom_app_left {T₁ T₂ : Scheme.{u}} {F G : Over T₁ ⥤ Over T₂} (e : F ≅ G)
    (X : Over T₁) : (e.inv.app X).left ≫ (e.hom.app X).left = 𝟙 _ := by
  rw [← Over.comp_left, Iso.inv_hom_id_app]; rfl

end Comparison

/-- **Spreading out `W`-maps from the local scheme `Spec 𝒪_{W,x}`.** -/
theorem exists_spread (x : W) (A B : Over W) [QuasiCompact A.hom] [QuasiSeparated A.hom]
    [LocallyOfFinitePresentation B.hom] (ψ : pullback A.hom (W.fromSpecStalk x) ⟶ B.left)
    (hψ : IsOverMap A B (W.fromSpecStalk x) ψ) :
    ∃ (k : (Finset (stalkSubmonoid x))ᵒᵖ) (ψk : pullback A.hom (stalkStage x k) ⟶ B.left)
      (_ : IsOverMap A B (stalkStage x k) ψk),
      pbMap A ((stalkCone x).π.app k) (stalkCone_π_stalkStage x k) ≫ ψk = ψ := by
  let s₀ : (Finset (stalkSubmonoid x))ᵒᵖ := Opposite.op ∅
  let g₀ := stalkStage x s₀
  let A' := (Over.pullback g₀).obj A
  let B' := (Over.pullback g₀).obj B
  have : QuasiCompact A'.hom := inferInstanceAs (QuasiCompact (pullback.snd _ _))
  have : QuasiSeparated A'.hom := inferInstanceAs (QuasiSeparated (pullback.snd _ _))
  have : LocallyOfFinitePresentation B'.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd _ _))
  let e := Over.pullbackCompIsoOfEq (stalkCone_π_stalkStage x s₀)
  let w : (Over.pullback ((stalkCone x).π.app s₀)).obj A' ⟶
      (Over.pullback ((stalkCone x).π.app s₀)).obj B' :=
    e.hom.app A ≫ ovOf (W.fromSpecStalk x) ψ hψ ≫ e.inv.app B
  obtain ⟨k, f, hl⟩ := (stalkConeIsLimit x).exists_overPullback_map_comp_eq w
  obtain ⟨v, hv⟩ := (Cone.liftsAlong_iff w f).mp hl
  let e' := Over.pullbackCompIsoOfEq (stalkDiagram_map_stalkStage x f)
  let v' := e'.inv.app A ≫ v ≫ e'.hom.app B
  refine ⟨k, v'.left ≫ pullback.fst B.hom (stalkStage x k), isOverMap_of_ov v', ?_⟩
  -- Compute `w` on `B`-coordinates.
  let E := Over.pullbackCompIsoOfEq ((stalkCone x).w f)
  have hw : E.inv.app A' ≫ (Over.pullback ((stalkCone x).π.app k)).map v ≫ E.hom.app B' = w := by
    rw [← cancel_epi (E.hom.app A'), Iso.hom_inv_id_app_assoc, hv]
  have hw' := ovConj_left_fst ((stalkCone x).π.app k) ((stalkCone x).w f) v
  rw [hw] at hw'
  -- `w` followed by the projections to `B` is `ψ` after the comparison `e`.
  have hwψ : w.left ≫ pullback.fst B'.hom ((stalkCone x).π.app s₀) ≫ pullback.fst B.hom g₀ =
      (e.hom.app A).left ≫ ψ := by
    rw [Over.comp_left, Category.assoc]
    congr 1
    exact ovOf_comp_inv_left_fst_fst _ ψ hψ
  -- The comparison squares of canonical maps between iterated pullbacks.
  have hsq : pbMap A ((stalkCone x).π.app k) (stalkCone_π_stalkStage x k) ≫ (e'.inv.app A).left =
      (e.inv.app A).left ≫ pbMap A' ((stalkCone x).π.app k) ((stalkCone x).w f) :=
    pbMap_pullbackCompIsoOfEq _ _ _ ((stalkCone x).w f) g₀ (stalkDiagram_map_stalkStage x f)
      (stalkCone_π_stalkStage x s₀) (stalkCone_π_stalkStage x k)
  have hv'B : v'.left ≫ pullback.fst B.hom (stalkStage x k) = (e'.inv.app A).left ≫ v.left ≫
      pullback.fst B'.hom ((stalkDiagram x).map f) ≫ pullback.fst B.hom g₀ := by
    simp only [v', Over.comp_left, Category.assoc]
    congr 2
    exact Over.pullbackCompIsoOfEq_hom_app_left_fst _ B
  rw [hv'B, ← Category.assoc, hsq, Category.assoc, ← Category.assoc v.left,
    ← Category.assoc (pbMap A' _ _), ← hw', Category.assoc, hwψ]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ) (inv_hom_app_left e A)).trans
    (Category.id_comp ψ))

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
