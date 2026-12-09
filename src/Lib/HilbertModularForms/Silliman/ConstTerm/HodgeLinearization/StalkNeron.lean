module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.CategoryTheory.Comma.Over.Pullback
import Lib.AlgebraicGeometry.Neron.Existence.NeronAbelianCriterion
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma

/-!
# `W`-Maps out of Base Changes and Néron Extension over a DVR

For `A B : Over W` and `t : T ⟶ W`, a `W`-map `A ×_W T ⟶ B` is a morphism
`ψ : pullback A.hom t ⟶ B.left` with `IsOverMap A B t ψ : ψ ≫ B.hom = pullback.snd _ _ ≫ t`.
1. `pbMap A a h : A ×_W T' ⟶ A ×_W T` for `a : T' ⟶ T` with `a ≫ t = t'` (functorial);
   `ovOf` turns a `W`-map into an `Over T`-morphism; `ovConj_left_fst` computes base change of
   `Over`-morphisms under `Over.pullbackCompIsoOfEq` as precomposition with `pbMap`.
2. `ovComp`: composition of `W`-maps (`A ×_W T ⟶ B`, `B ×_W T ⟶ C`); `ovComp_pbMap`.
3. `existsUnique_neronExt`: over `t : Spec R ⟶ W` with `R` a DVR with fraction field `K`, every
   `W`-map `A ×_W Spec K ⟶ B` extends uniquely to `A ×_W Spec R ⟶ B` when `A_R` is smooth and
   `B_R` is a smooth proper group scheme (Bosch–Lütkebohmert–Raynaud, §1.2 Proposition 8 via
   `neronMappingProperty_of_proper_grpObj`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

universe u

section PbMap

variable {W : Scheme.{u}} (A : Over W)

/-- `A ×_W T' ⟶ A ×_W T` induced by `a : T' ⟶ T` with `a ≫ t = t'`. -/
def pbMap {T T' : Scheme.{u}} {t : T ⟶ W} {t' : T' ⟶ W} (a : T' ⟶ T) (h : a ≫ t = t') :
    pullback A.hom t' ⟶ pullback A.hom t :=
  pullback.map A.hom t' A.hom t (𝟙 _) a (𝟙 _) (by simp) (by simp [h])

variable {A}

@[reassoc (attr := simp)]
lemma pbMap_fst {T T' : Scheme.{u}} {t : T ⟶ W} {t' : T' ⟶ W} (a : T' ⟶ T) (h : a ≫ t = t') :
    pbMap A a h ≫ pullback.fst A.hom t = pullback.fst A.hom t' := by
  simp [pbMap]

@[reassoc (attr := simp)]
lemma pbMap_snd {T T' : Scheme.{u}} {t : T ⟶ W} {t' : T' ⟶ W} (a : T' ⟶ T) (h : a ≫ t = t') :
    pbMap A a h ≫ pullback.snd A.hom t = pullback.snd A.hom t' ≫ a := by
  simp [pbMap]

@[reassoc]
lemma pbMap_comp {T T' T'' : Scheme.{u}} {t : T ⟶ W} {t' : T' ⟶ W} {t'' : T'' ⟶ W}
    (a : T' ⟶ T) (h : a ≫ t = t') (a' : T'' ⟶ T') (h' : a' ≫ t' = t'') :
    pbMap A a' h' ≫ pbMap A a h = pbMap A (a' ≫ a) (by rw [Category.assoc, h, h']) := by
  apply pullback.hom_ext <;> simp

lemma pbMap_id {T : Scheme.{u}} {t : T ⟶ W} : pbMap A (𝟙 T) (Category.id_comp t) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp

/-- `ψ : A ×_W T ⟶ B` lies over `W`. -/
abbrev IsOverMap (A B : Over W) {T : Scheme.{u}} (t : T ⟶ W) (ψ : pullback A.hom t ⟶ B.left) :
    Prop :=
  ψ ≫ B.hom = pullback.snd A.hom t ≫ t

lemma IsOverMap.pbMap {B : Over W} {T T' : Scheme.{u}} {t : T ⟶ W} {t' : T' ⟶ W}
    {ψ : pullback A.hom t ⟶ B.left} (hψ : IsOverMap A B t ψ) (a : T' ⟶ T) (h : a ≫ t = t') :
    IsOverMap A B t' (HodgeLinearization.pbMap A a h ≫ ψ) := by
  unfold IsOverMap at hψ ⊢
  rw [Category.assoc, hψ, pbMap_snd_assoc, h]

lemma isOverMap_fst {T : Scheme.{u}} (t : T ⟶ W) : IsOverMap A A t (pullback.fst A.hom t) :=
  pullback.condition

/-- The `Over T`-morphism attached to a `W`-map `A ×_W T ⟶ B`. -/
def ovOf {B : Over W} {T : Scheme.{u}} (t : T ⟶ W) (ψ : pullback A.hom t ⟶ B.left)
    (hψ : IsOverMap A B t ψ) : (Over.pullback t).obj A ⟶ (Over.pullback t).obj B :=
  Over.homMk (pullback.lift ψ (pullback.snd _ _) hψ) (pullback.lift_snd ..)

@[reassoc (attr := simp)]
lemma ovOf_left_fst {B : Over W} {T : Scheme.{u}} (t : T ⟶ W) (ψ : pullback A.hom t ⟶ B.left)
    (hψ : IsOverMap A B t ψ) : (ovOf t ψ hψ).left ≫ pullback.fst B.hom t = ψ :=
  pullback.lift_fst ..

lemma isOverMap_of_ov {B : Over W} {T : Scheme.{u}} {t : T ⟶ W}
    (v : (Over.pullback t).obj A ⟶ (Over.pullback t).obj B) :
    IsOverMap A B t (v.left ≫ pullback.fst B.hom t) := by
  unfold IsOverMap
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ t) (Over.w v)

lemma eq_ovOf_iff {B : Over W} {T : Scheme.{u}} {t : T ⟶ W}
    (v : (Over.pullback t).obj A ⟶ (Over.pullback t).obj B) (ψ : pullback A.hom t ⟶ B.left)
    (hψ : IsOverMap A B t ψ) : v = ovOf t ψ hψ ↔ v.left ≫ pullback.fst B.hom t = ψ := by
  refine ⟨fun h ↦ h ▸ ovOf_left_fst t ψ hψ, fun h ↦ ?_⟩
  ext1
  apply pullback.hom_ext
  · rw [h, ovOf_left_fst]
  · exact (Over.w v).trans (Over.w (ovOf t ψ hψ)).symm

lemma ovOf_left_fst_eq {B : Over W} {T : Scheme.{u}} {t : T ⟶ W}
    (v : (Over.pullback t).obj A ⟶ (Over.pullback t).obj B) :
    v = ovOf t (v.left ≫ pullback.fst B.hom t) (isOverMap_of_ov v) :=
  (eq_ovOf_iff v _ _).mpr rfl

/-- Base change of an `Over T`-morphism along `a`, conjugated by `Over.pullbackCompIsoOfEq`, is
precomposition with `pbMap`. -/
lemma ovConj_left_fst {B : Over W} {T T' : Scheme.{u}} {t : T ⟶ W} {t' : T' ⟶ W}
    (a : T' ⟶ T) (h : a ≫ t = t') (v : (Over.pullback t).obj A ⟶ (Over.pullback t).obj B) :
    ((Over.pullbackCompIsoOfEq h).inv.app A ≫ (Over.pullback a).map v ≫
        (Over.pullbackCompIsoOfEq h).hom.app B).left ≫ pullback.fst B.hom t' =
      pbMap A a h ≫ v.left ≫ pullback.fst B.hom t := by
  have hA : ((Over.pullbackCompIsoOfEq h).inv.app A).left ≫
      pullback.fst (pullback.snd A.hom t) a = pbMap A a h := by
    apply pullback.hom_ext
    · have h₁ := Over.pullbackCompIsoOfEq_hom_app_left_fst h A
      rw [Category.assoc, ← h₁, ← Category.assoc, ← Over.comp_left, Iso.inv_hom_id_app,
        pbMap_fst]
      rfl
    · rw [Category.assoc, pullback.condition, pbMap_snd, ← Category.assoc]
      congr 1
      exact Over.w ((Over.pullbackCompIsoOfEq h).inv.app A)
  simp only [Over.comp_left, Category.assoc, Over.pullbackCompIsoOfEq_hom_app_left_fst]
  rw [← Category.assoc ((Over.pullback a).map v).left, show ((Over.pullback a).map v).left ≫
    pullback.fst (pullback.snd B.hom t) a = pullback.fst (pullback.snd A.hom t) a ≫ v.left from
    pullback.lift_fst .., ← Category.assoc, ← Category.assoc, hA, Category.assoc]

/-- Composition of `W`-maps `A ×_W T ⟶ B` and `B ×_W T ⟶ C`. -/
def ovComp {B C : Over W} {T : Scheme.{u}} (t : T ⟶ W) (ψ₁ : pullback A.hom t ⟶ B.left)
    (h₁ : IsOverMap A B t ψ₁) (ψ₂ : pullback B.hom t ⟶ C.left) :
    pullback A.hom t ⟶ C.left :=
  pullback.lift ψ₁ (pullback.snd _ _) h₁ ≫ ψ₂

lemma IsOverMap.ovComp {B C : Over W} {T : Scheme.{u}} {t : T ⟶ W}
    {ψ₁ : pullback A.hom t ⟶ B.left} (h₁ : IsOverMap A B t ψ₁) {ψ₂ : pullback B.hom t ⟶ C.left}
    (h₂ : IsOverMap B C t ψ₂) : IsOverMap A C t (HodgeLinearization.ovComp t ψ₁ h₁ ψ₂) := by
  unfold IsOverMap HodgeLinearization.ovComp at *
  rw [Category.assoc, h₂, pullback.lift_snd_assoc]

lemma ovComp_pbMap {B C : Over W} {T T' : Scheme.{u}} {t : T ⟶ W} {t' : T' ⟶ W}
    (a : T' ⟶ T) (h : a ≫ t = t') {ψ₁ : pullback A.hom t ⟶ B.left} (h₁ : IsOverMap A B t ψ₁)
    (ψ₂ : pullback B.hom t ⟶ C.left) :
    pbMap A a h ≫ ovComp t ψ₁ h₁ ψ₂ =
      ovComp t' (pbMap A a h ≫ ψ₁) (h₁.pbMap a h) (pbMap B a h ≫ ψ₂) := by
  unfold ovComp
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, pbMap_fst]
  · simp only [Category.assoc, pullback.lift_snd, pbMap_snd, pullback.lift_snd_assoc]

lemma ovComp_fst {B : Over W} {T : Scheme.{u}} {t : T ⟶ W} {ψ : pullback A.hom t ⟶ B.left}
    (h : IsOverMap A B t ψ) : ovComp t ψ h (pullback.fst B.hom t) = ψ :=
  pullback.lift_fst ..

lemma fst_ovComp {B : Over W} {T : Scheme.{u}} {t : T ⟶ W} (ψ : pullback A.hom t ⟶ B.left) :
    ovComp t (pullback.fst A.hom t) (isOverMap_fst t) ψ = ψ := by
  unfold ovComp
  convert Category.id_comp ψ
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.id_comp]
  · rw [pullback.lift_snd, Category.id_comp]

end PbMap

section Neron

variable {W : Scheme.{u}}

/-- **Néron extension over a DVR.** -/
theorem existsUnique_neronExt {R : CommRingCat.{u}} {K : Type u} [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (t : Spec R ⟶ W) (A B : Over W) [Smooth ((Over.pullback t).obj A).hom]
    [GrpObj ((Over.pullback t).obj B)] [Smooth ((Over.pullback t).obj B).hom]
    [IsProper ((Over.pullback t).obj B).hom] {tK : Spec (.of K) ⟶ W}
    (htK : Spec.algebraMap R K ≫ t = tK) (Ψ : pullback A.hom tK ⟶ B.left)
    (hΨ : IsOverMap A B tK Ψ) :
    ∃! ψ : pullback A.hom t ⟶ B.left,
      IsOverMap A B t ψ ∧ pbMap A (Spec.algebraMap R K) htK ≫ ψ = Ψ := by
  have N := Lib.AlgebraicGeometry.Neron.Existence.neronMappingProperty_of_proper_grpObj
    (K := K) ((Over.pullback t).obj B)
  let e := Over.pullbackCompIsoOfEq htK
  let w := e.hom.app A ≫ ovOf tK Ψ hΨ ≫ e.inv.app B
  obtain ⟨v, hv, huniq⟩ := N.existsUnique ((Over.pullback t).obj A) inferInstance w
  have hconj (v' : (Over.pullback t).obj A ⟶ (Over.pullback t).obj B) :
      (Over.pullback (Spec.algebraMap R K)).map v' = w ↔
        pbMap A (Spec.algebraMap R K) htK ≫ v'.left ≫ pullback.fst B.hom t = Ψ := by
    rw [← ovConj_left_fst, ← eq_ovOf_iff _ Ψ hΨ]
    constructor
    · intro h; rw [h]; simp [w, e]
    · intro h
      rw [← cancel_epi (e.inv.app A), ← cancel_mono (e.hom.app B)]
      simpa [w, e] using h
  refine ⟨v.left ≫ pullback.fst B.hom t, ⟨isOverMap_of_ov v, (hconj v).mp hv⟩, ?_⟩
  rintro ψ ⟨hψ, hψΨ⟩
  have := huniq (ovOf t ψ hψ) ((hconj _).mpr (by rw [ovOf_left_fst]; exact hψΨ))
  rw [← this, ovOf_left_fst]

end Neron

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
