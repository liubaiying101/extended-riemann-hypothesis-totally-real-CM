module

public import Lib.AlgebraicGeometry.Degeneration.BLExtend1DCoboundaryBase
public import Lib.AlgebraicGeometry.Degeneration.BLExtend1DOuterChart
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange

/-!
# Base change and tower transport of polyannulus points

* Ring-level compatibility of `polyannulusMap` with `Polyannulus.restrict`, `mulPullback`, `inl`,
  `inr`, `coordSlice`, `algebraMap`, `Polyannulus.eval`, and transitivity along `K → K' → K₁`.
* `baseChangePolyPt`: base change of a point `Spec (Polyannulus K d r) ⟶ A` along `K → K'`.
* `towerPolyPt`: transport of a `K'`-point of `A_{K'}` to a `K₁`-point of `A_{K₁}` for `K ⊆ K' ⊆ K₁`.
* Both are compatible with `specOver`, multiplicative, and preserve `IsPolyannulusGroupHom`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti
open scoped CategoryTheory.MonObj CategoryTheory.Obj Topology MonoidalCategory

namespace Lib.AlgebraicGeometry.Degeneration

section RingLevel

variable {K K' K₁ : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField K'] [IsUltrametricDist K'] [CompleteSpace K'] [NormedAlgebra K K']
  [NormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] [NormedAlgebra K K₁]
  [NormedAlgebra K' K₁] [IsScalarTower K K' K₁]

theorem polyannulusMap_restrict {d : ℕ} {r₁ r₂ : PolyannulusRadii d} (h : r₁ ≤ r₂) :
    (Polyannulus.restrict (K := K') h).toRingHom.comp (polyannulusMap (K := K) r₂) =
      (polyannulusMap r₁).comp (Polyannulus.restrict (K := K) h).toRingHom :=
  RingHom.ext fun _ ↦ Polyannulus.ext fun _ ↦ rfl

theorem polyannulusMap_mulPullback {d : ℕ} (r : PolyannulusRadii d) :
    (Polyannulus.mulPullback (K := K') r).toRingHom.comp (polyannulusMap (K := K) (r.mul r)) =
      (polyannulusMap (r.append r)).comp (Polyannulus.mulPullback (K := K) r).toRingHom :=
  RingHom.ext fun f ↦ Polyannulus.ext fun k ↦ by
    obtain ⟨m, n, rfl⟩ := eq_append k
    change (Polyannulus.mulPullback r (polyannulusMap (L := K') (r.mul r) f)).coeff (Fin.append m n) =
      algebraMap K K' ((Polyannulus.mulPullback r f).coeff (Fin.append m n))
    rw [Polyannulus.mulPullback_coeff, Polyannulus.mulPullback_coeff]; split_ifs <;> simp

theorem polyannulusMap_inl {d₁ d₂ : ℕ} (r₁ : PolyannulusRadii d₁) (r₂ : PolyannulusRadii d₂) :
    (Polyannulus.inl (K := K') r₁ r₂).toRingHom.comp (polyannulusMap (K := K) r₁) =
      (polyannulusMap (r₁.append r₂)).comp (Polyannulus.inl (K := K) r₁ r₂).toRingHom :=
  RingHom.ext fun f ↦ Polyannulus.ext fun k ↦ by
    obtain ⟨m, n, rfl⟩ := eq_append k
    change (Polyannulus.inl r₁ r₂ (polyannulusMap (L := K') r₁ f)).coeff (Fin.append m n) =
      algebraMap K K' ((Polyannulus.inl r₁ r₂ f).coeff (Fin.append m n))
    rw [Polyannulus.inl_coeff, Polyannulus.inl_coeff]; split_ifs <;> simp

theorem polyannulusMap_inr {d₁ d₂ : ℕ} (r₁ : PolyannulusRadii d₁) (r₂ : PolyannulusRadii d₂) :
    (Polyannulus.inr (K := K') r₁ r₂).toRingHom.comp (polyannulusMap (K := K) r₂) =
      (polyannulusMap (r₁.append r₂)).comp (Polyannulus.inr (K := K) r₁ r₂).toRingHom :=
  RingHom.ext fun f ↦ Polyannulus.ext fun k ↦ by
    obtain ⟨m, n, rfl⟩ := eq_append k
    change (Polyannulus.inr r₁ r₂ (polyannulusMap (L := K') r₂ f)).coeff (Fin.append m n) =
      algebraMap K K' ((Polyannulus.inr r₁ r₂ f).coeff (Fin.append m n))
    rw [Polyannulus.inr_coeff, Polyannulus.inr_coeff]; split_ifs <;> simp

theorem polyannulusMap_coordSlice {d : ℕ} (i : Fin d) :
    (Polyannulus.coordSlice (K := K') i).toRingHom.comp (polyannulusMap (K := K) (PolyannulusRadii.unit d)) =
      (polyannulusMap (PolyannulusRadii.unit 1)).comp (Polyannulus.coordSlice (K := K) i).toRingHom :=
  RingHom.ext fun f ↦ Polyannulus.ext fun m ↦ by
    have hs : Summable fun n : Fin d → ℤ ↦ if n i = m 0 then f.coeff n else 0 :=
      NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| squeeze_zero_norm (a := fun n ↦ ‖f.coeff n‖)
        (fun n ↦ by by_cases hn : n i = m 0 <;> simp [hn])
        (by simpa [PolyannulusRadii.unit, polyannulusWeight_one] using f.tendsto_zero)
    change (∑' n, if n i = m 0 then algebraMap K K' (f.coeff n) else 0) =
      algebraMap K K' (∑' n, if n i = m 0 then f.coeff n else 0)
    exact (tsum_congr fun n ↦ by by_cases hn : n i = m 0 <;> simp [hn]).trans
      (hs.hasSum.map (algebraMap K K').toAddMonoidHom (continuous_algebraMap K K')).tsum_eq

theorem polyannulusMap_polyannulusMap {d : ℕ} (r : PolyannulusRadii d) :
    (polyannulusMap (K := K') (L := K₁) r).comp (polyannulusMap (K := K) (L := K') r) =
      polyannulusMap (K := K) (L := K₁) r :=
  RingHom.ext fun f ↦ Polyannulus.ext fun m ↦ (IsScalarTower.algebraMap_apply K K' K₁ (f.coeff m)).symm

theorem polyannulusMap_algebraMap {d : ℕ} (r : PolyannulusRadii d) (c : K) :
    polyannulusMap (L := K') r (algebraMap K (Polyannulus K d r) c) =
      algebraMap K' (Polyannulus K' d r) (algebraMap K K' c) := by
  rw [Polyannulus.algebraMap_eq_monomial, polyannulusMap_monomial, Polyannulus.algebraMap_eq_monomial]

theorem eval_polyannulusMap {F : Type*} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [NormedAlgebra K F] [NormedAlgebra K' F] [IsScalarTower K K' F] {d : ℕ} (r : PolyannulusRadii d)
    (x : Fin d → Fˣ) (hx : ∀ i, r.ρ i ≤ ‖(x i).val‖ ∧ ‖(x i).val‖ ≤ r.R i) (f : Polyannulus K d r) :
    Polyannulus.eval (K := K') r x hx (polyannulusMap r f) = Polyannulus.eval (K := K) r x hx f := by
  rw [Polyannulus.eval_apply, Polyannulus.eval_apply]
  exact tsum_congr fun m ↦ by rw [polyannulusMap_coeff, ← IsScalarTower.algebraMap_apply]

/-- Pasting of two `polyannulusMap`-commuting squares. -/
theorem polyannulusMap_square_comp {d₁ d₂ d₃ : ℕ} {r₁ : PolyannulusRadii d₁} {r₂ : PolyannulusRadii d₂}
    {r₃ : PolyannulusRadii d₃} {φ : Polyannulus K d₁ r₁ →ₐ[K] Polyannulus K d₂ r₂}
    {φ' : Polyannulus K' d₁ r₁ →ₐ[K'] Polyannulus K' d₂ r₂} {ψ : Polyannulus K d₂ r₂ →ₐ[K] Polyannulus K d₃ r₃}
    {ψ' : Polyannulus K' d₂ r₂ →ₐ[K'] Polyannulus K' d₃ r₃}
    (hφ : φ'.toRingHom.comp (polyannulusMap r₁) = (polyannulusMap r₂).comp φ.toRingHom)
    (hψ : ψ'.toRingHom.comp (polyannulusMap r₂) = (polyannulusMap r₃).comp ψ.toRingHom) :
    (ψ'.comp φ').toRingHom.comp (polyannulusMap r₁) = (polyannulusMap r₃).comp (ψ.comp φ).toRingHom :=
  RingHom.ext fun f ↦ (congrArg ψ' (RingHom.congr_fun hφ f)).trans (RingHom.congr_fun hψ (φ f))

end RingLevel

section PullbackPts

private lemma pullbackPt_ext {X Y : Scheme.{0}} (s : Y ⟶ X) (B : Over X) {T : Over Y}
    (p q : T ⟶ (Over.pullback s).obj B)
    (h : p.left ≫ Limits.pullback.fst B.hom s = q.left ≫ Limits.pullback.fst B.hom s) : p = q :=
  Over.OverMorphism.ext (Limits.pullback.hom_ext h ((Over.w p).trans (Over.w q).symm))

private lemma pullbackPt_fst_hom {X Y : Scheme.{0}} (s : Y ⟶ X) (B : Over X) {T : Over Y}
    (p : T ⟶ (Over.pullback s).obj B) : p.left ≫ Limits.pullback.fst B.hom s ≫ B.hom = T.hom ≫ s := by
  rw [Limits.pullback.condition, ← Category.assoc]; exact congrArg (· ≫ s) (Over.w p)

end PullbackPts

section SchemeLevel

variable (K K' K₁ : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField K'] [IsUltrametricDist K'] [CompleteSpace K'] [NormedAlgebra K K']
  [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] [NormedAlgebra K K₁]
  [NormedAlgebra K' K₁] [IsScalarTower K K' K₁] (A : Over (Spec (CommRingCat.of K)))

private lemma spec_polyannulusMap_comp {d : ℕ} (r : PolyannulusRadii d) :
    Spec.map (CommRingCat.ofHom (polyannulusMap (L := K') r)) ≫ Spec.algebraMap K (Polyannulus K d r) =
      Spec.algebraMap K' (Polyannulus K' d r) ≫ Spec.algebraMap K K' := by
  unfold Spec.algebraMap
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2; exact RingHom.ext fun c ↦ polyannulusMap_algebraMap r c

/-- Base change of a polyannulus point `u : Spec (Polyannulus K d r) ⟶ A` along `K → K'`. -/
def baseChangePolyPt {d : ℕ} {r : PolyannulusRadii d}
    (u : Over.mk (Spec.algebraMap K (Polyannulus K d r)) ⟶ A) :
    Over.mk (Spec.algebraMap K' (Polyannulus K' d r)) ⟶ (Over.pullback (Spec.algebraMap K K')).obj A :=
  Over.homMk (Limits.pullback.lift
      (Spec.map (CommRingCat.ofHom (polyannulusMap (L := K') r)) ≫ u.left)
      (Spec.algebraMap K' (Polyannulus K' d r)) (by
        rw [Category.assoc, u.w]; exact spec_polyannulusMap_comp K K' r)) (Limits.pullback.lift_snd _ _ _)

variable {K K' K₁ A}

theorem baseChangePolyPt_left_fst {d : ℕ} {r : PolyannulusRadii d}
    (u : Over.mk (Spec.algebraMap K (Polyannulus K d r)) ⟶ A) :
    (baseChangePolyPt K K' A u).left ≫ Limits.pullback.fst A.hom (Spec.algebraMap K K') =
      Spec.map (CommRingCat.ofHom (polyannulusMap (L := K') r)) ≫ u.left :=
  Limits.pullback.lift_fst _ _ _

theorem baseChangeUnitTorusPt_eq_baseChangePolyPt
    (u : Over.mk (Spec.algebraMap K (Polyannulus K 1 (PolyannulusRadii.unit 1))) ⟶ A) :
    baseChangeUnitTorusPt K K' A u = baseChangePolyPt K K' A u := rfl

/-- General commuting-square compatibility of `baseChangePolyPt` with `specOver`. -/
theorem specOver_comp_baseChangePolyPt {d₁ d₂ : ℕ} {r₁ : PolyannulusRadii d₁} {r₂ : PolyannulusRadii d₂}
    (φ : Polyannulus K d₁ r₁ →ₐ[K] Polyannulus K d₂ r₂) (φ' : Polyannulus K' d₁ r₁ →ₐ[K'] Polyannulus K' d₂ r₂)
    (hφ : φ'.toRingHom.comp (polyannulusMap r₁) = (polyannulusMap r₂).comp φ.toRingHom)
    (u : Over.mk (Spec.algebraMap K (Polyannulus K d₁ r₁)) ⟶ A) :
    specOver φ' ≫ baseChangePolyPt K K' A u = baseChangePolyPt K K' A (specOver φ ≫ u) := by
  refine pullbackPt_ext _ _ _ _ ?_
  rw [Over.comp_left, Category.assoc, baseChangePolyPt_left_fst, baseChangePolyPt_left_fst, Over.comp_left]
  change Spec.map _ ≫ Spec.map _ ≫ u.left = Spec.map _ ≫ Spec.map _ ≫ u.left
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hφ]

theorem specOver_restrict_comp_baseChangePolyPt {d : ℕ} {r₁ r₂ : PolyannulusRadii d} (h : r₁ ≤ r₂)
    (u : Over.mk (Spec.algebraMap K (Polyannulus K d r₂)) ⟶ A) :
    specOver (Polyannulus.restrict (K := K') h) ≫ baseChangePolyPt K K' A u =
      baseChangePolyPt K K' A (specOver (Polyannulus.restrict h) ≫ u) :=
  specOver_comp_baseChangePolyPt _ _ (polyannulusMap_restrict h) u

theorem specOver_coordSlice_comp_baseChangePolyPt {d : ℕ} (i : Fin d)
    (u : Over.mk (Spec.algebraMap K (Polyannulus K d (PolyannulusRadii.unit d))) ⟶ A) :
    specOver (Polyannulus.coordSlice (K := K') i) ≫ baseChangePolyPt K K' A u =
      baseChangePolyPt K K' A (specOver (Polyannulus.coordSlice i) ≫ u) :=
  specOver_comp_baseChangePolyPt _ _ (polyannulusMap_coordSlice i) u

/-- The `K`-scheme map `Spec (Polyannulus K' d r) ⟶ Spec (Polyannulus K d r)` as an `Over`-morphism. -/
private def polyOverMap {d : ℕ} (r : PolyannulusRadii d) :
    (Over.map (Spec.algebraMap K K')).obj (Over.mk (Spec.algebraMap K' (Polyannulus K' d r))) ⟶
      Over.mk (Spec.algebraMap K (Polyannulus K d r)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (polyannulusMap (L := K') r))) (spec_polyannulusMap_comp K K' r)

private lemma push_baseChangePolyPt [GrpObj A] {d : ℕ} {r : PolyannulusRadii d}
    (u : Over.mk (Spec.algebraMap K (Polyannulus K d r)) ⟶ A) :
    GroupScheme.baseChangePointMulEquiv (Spec.algebraMap K K') (Grp.mk A) _ (baseChangePolyPt K K' A u) =
      polyOverMap r ≫ u :=
  Over.OverMorphism.ext ((GroupScheme.baseChangePointMulEquiv_apply_left _ _ _ _).trans
    (baseChangePolyPt_left_fst u))

theorem baseChangePolyPt_mul [GrpObj A] {d : ℕ} {r : PolyannulusRadii d}
    (u v : Over.mk (Spec.algebraMap K (Polyannulus K d r)) ⟶ A) :
    baseChangePolyPt K K' A (u * v) = baseChangePolyPt K K' A u * baseChangePolyPt K K' A v := by
  apply (GroupScheme.baseChangePointMulEquiv (Spec.algebraMap K K') (Grp.mk A) _).injective
  erw [map_mul]
  rw [push_baseChangePolyPt, push_baseChangePolyPt, push_baseChangePolyPt, MonObj.comp_mul]

variable (K') in
theorem IsPolyannulusGroupHom.baseChange [GrpObj A] {d : ℕ} {r r_h : PolyannulusRadii d}
    {hmul : r_h.mul r_h ≤ r} {hle : r_h ≤ r} {u : Over.mk (Spec.algebraMap K (Polyannulus K d r)) ⟶ A}
    (hu : IsPolyannulusGroupHom hmul hle u) : IsPolyannulusGroupHom hmul hle (baseChangePolyPt K K' A u) := by
  unfold IsPolyannulusGroupHom at hu ⊢
  rw [specOver_comp_baseChangePolyPt (K' := K') _ _
      (polyannulusMap_square_comp (polyannulusMap_restrict hmul) (polyannulusMap_mulPullback r_h)) u,
    hu, baseChangePolyPt_mul,
    specOver_comp_baseChangePolyPt (K' := K') _ _
      (polyannulusMap_square_comp (polyannulusMap_restrict hle) (polyannulusMap_inl r_h r_h)) u,
    specOver_comp_baseChangePolyPt (K' := K') _ _
      (polyannulusMap_square_comp (polyannulusMap_restrict hle) (polyannulusMap_inr r_h r_h)) u]

theorem specOver_eval_baseChangePolyPt_left_fst {F : Type} [NormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [NormedAlgebra K F] [NormedAlgebra K' F] [IsScalarTower K K' F] {d : ℕ}
    {r : PolyannulusRadii d} (u : Over.mk (Spec.algebraMap K (Polyannulus K d r)) ⟶ A) (x : Fin d → Fˣ)
    (hx : ∀ i, r.ρ i ≤ ‖(x i).val‖ ∧ ‖(x i).val‖ ≤ r.R i) :
    @Eq (Spec (CommRingCat.of F) ⟶ A.left)
      ((specOver (Polyannulus.eval (K := K') r x hx) ≫ baseChangePolyPt K K' A u).left ≫
        Limits.pullback.fst A.hom (Spec.algebraMap K K'))
      (specOver (Polyannulus.eval (K := K) r x hx) ≫ u).left := by
  rw [Over.comp_left, Category.assoc, baseChangePolyPt_left_fst, Over.comp_left]
  change Spec.map _ ≫ Spec.map _ ≫ u.left = Spec.map _ ≫ u.left
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  congr 3; exact RingHom.ext fun f ↦ eval_polyannulusMap r x hx f

section Tower

omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma spec_tower_comp {d : ℕ} (r : PolyannulusRadii d) :
    Spec.map (CommRingCat.ofHom (polyannulusMap (K := K') (L := K₁) r)) ≫
        Spec.algebraMap K' (Polyannulus K' d r) ≫ Spec.algebraMap K K' =
      Spec.algebraMap K₁ (Polyannulus K₁ d r) ≫ Spec.algebraMap K K₁ := by
  unfold Spec.algebraMap
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2; exact RingHom.ext fun c ↦ by
    simp [← IsScalarTower.algebraMap_apply]

variable (K K' K₁ A) in
/-- Transport of a `K'`-point of `A_{K'}` to a `K₁`-point of `A_{K₁}` along `K ⊆ K' ⊆ K₁`. -/
def towerPolyPt {d : ℕ} {r : PolyannulusRadii d}
    (u' : Over.mk (Spec.algebraMap K' (Polyannulus K' d r)) ⟶ (Over.pullback (Spec.algebraMap K K')).obj A) :
    Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ d r)) ⟶ (Over.pullback (Spec.algebraMap K K₁)).obj A :=
  Over.homMk (Limits.pullback.lift
      (Spec.map (CommRingCat.ofHom (polyannulusMap (K := K') (L := K₁) r)) ≫ u'.left ≫
        Limits.pullback.fst A.hom (Spec.algebraMap K K'))
      (Spec.algebraMap K₁ (Polyannulus K₁ d r)) (by
        rw [Category.assoc, Category.assoc, pullbackPt_fst_hom]; exact spec_tower_comp r))
    (Limits.pullback.lift_snd _ _ _)

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem towerPolyPt_left_fst {d : ℕ} {r : PolyannulusRadii d}
    (u' : Over.mk (Spec.algebraMap K' (Polyannulus K' d r)) ⟶ (Over.pullback (Spec.algebraMap K K')).obj A) :
    (towerPolyPt K K' K₁ A u').left ≫ Limits.pullback.fst A.hom (Spec.algebraMap K K₁) =
      Spec.map (CommRingCat.ofHom (polyannulusMap (K := K') (L := K₁) r)) ≫ u'.left ≫
        Limits.pullback.fst A.hom (Spec.algebraMap K K') :=
  Limits.pullback.lift_fst _ _ _

theorem towerPolyPt_baseChangePolyPt {d : ℕ} {r : PolyannulusRadii d}
    (u : Over.mk (Spec.algebraMap K (Polyannulus K d r)) ⟶ A) :
    towerPolyPt K K' K₁ A (baseChangePolyPt K K' A u) = baseChangePolyPt K K₁ A u := by
  refine pullbackPt_ext _ _ _ _ ?_
  rw [towerPolyPt_left_fst, baseChangePolyPt_left_fst, baseChangePolyPt_left_fst, ← Spec.map_comp_assoc,
    ← CommRingCat.ofHom_comp, polyannulusMap_polyannulusMap]

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- General commuting-square compatibility of `towerPolyPt` with `specOver`. -/
theorem specOver_comp_towerPolyPt {d₁ d₂ : ℕ} {r₁ : PolyannulusRadii d₁} {r₂ : PolyannulusRadii d₂}
    (φ' : Polyannulus K' d₁ r₁ →ₐ[K'] Polyannulus K' d₂ r₂) (φ₁ : Polyannulus K₁ d₁ r₁ →ₐ[K₁] Polyannulus K₁ d₂ r₂)
    (hφ : φ₁.toRingHom.comp (polyannulusMap r₁) = (polyannulusMap r₂).comp φ'.toRingHom)
    (u' : Over.mk (Spec.algebraMap K' (Polyannulus K' d₁ r₁)) ⟶ (Over.pullback (Spec.algebraMap K K')).obj A) :
    specOver φ₁ ≫ towerPolyPt K K' K₁ A u' = towerPolyPt K K' K₁ A (specOver φ' ≫ u') := by
  refine pullbackPt_ext _ _ _ _ ?_
  rw [Over.comp_left, Category.assoc, towerPolyPt_left_fst, towerPolyPt_left_fst, Over.comp_left]
  change Spec.map _ ≫ Spec.map _ ≫ u'.left ≫ _ = Spec.map _ ≫ (Spec.map _ ≫ u'.left) ≫ _
  rw [Category.assoc, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, hφ]

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem specOver_restrict_comp_towerPolyPt {d : ℕ} {r₁ r₂ : PolyannulusRadii d} (h : r₁ ≤ r₂)
    (u' : Over.mk (Spec.algebraMap K' (Polyannulus K' d r₂)) ⟶ (Over.pullback (Spec.algebraMap K K')).obj A) :
    specOver (Polyannulus.restrict (K := K₁) h) ≫ towerPolyPt K K' K₁ A u' =
      towerPolyPt K K' K₁ A (specOver (Polyannulus.restrict h) ≫ u') :=
  specOver_comp_towerPolyPt _ _ (polyannulusMap_restrict h) u'

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem specOver_coordSlice_comp_towerPolyPt {d : ℕ} (i : Fin d)
    (u' : Over.mk (Spec.algebraMap K' (Polyannulus K' d (PolyannulusRadii.unit d))) ⟶
      (Over.pullback (Spec.algebraMap K K')).obj A) :
    specOver (Polyannulus.coordSlice (K := K₁) i) ≫ towerPolyPt K K' K₁ A u' =
      towerPolyPt K K' K₁ A (specOver (Polyannulus.coordSlice i) ≫ u') :=
  specOver_comp_towerPolyPt _ _ (polyannulusMap_coordSlice i) u'

private def towerOverMap {d : ℕ} (r : PolyannulusRadii d) :
    (Over.map (Spec.algebraMap K K₁)).obj (Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ d r))) ⟶
      (Over.map (Spec.algebraMap K K')).obj (Over.mk (Spec.algebraMap K' (Polyannulus K' d r))) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (polyannulusMap (K := K') (L := K₁) r))) (spec_tower_comp r)

omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma push_towerPolyPt [GrpObj A] {d : ℕ} {r : PolyannulusRadii d}
    (u' : Over.mk (Spec.algebraMap K' (Polyannulus K' d r)) ⟶ (Over.pullback (Spec.algebraMap K K')).obj A) :
    GroupScheme.baseChangePointMulEquiv (Spec.algebraMap K K₁) (Grp.mk A) _ (towerPolyPt K K' K₁ A u') =
      towerOverMap r ≫ GroupScheme.baseChangePointMulEquiv (Spec.algebraMap K K') (Grp.mk A) _ u' :=
  Over.OverMorphism.ext <| (GroupScheme.baseChangePointMulEquiv_apply_left _ _ _ _).trans <|
    (towerPolyPt_left_fst u').trans <|
      congrArg (fun t ↦ Spec.map (CommRingCat.ofHom (polyannulusMap (K := K') (L := K₁) r)) ≫ t)
        (GroupScheme.baseChangePointMulEquiv_apply_left (Spec.algebraMap K K') (Grp.mk A) _ u').symm

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem towerPolyPt_mul [GrpObj A] {d : ℕ} {r : PolyannulusRadii d}
    (u' v' : Over.mk (Spec.algebraMap K' (Polyannulus K' d r)) ⟶ (Over.pullback (Spec.algebraMap K K')).obj A) :
    towerPolyPt K K' K₁ A (u' * v') = towerPolyPt K K' K₁ A u' * towerPolyPt K K' K₁ A v' := by
  apply (GroupScheme.baseChangePointMulEquiv (Spec.algebraMap K K₁) (Grp.mk A) _).injective
  erw [map_mul]
  rw [push_towerPolyPt, push_towerPolyPt, push_towerPolyPt]
  erw [map_mul]
  rw [MonObj.comp_mul]

omit [IsUltrametricDist K] [CompleteSpace K] in
variable (K₁) in
theorem IsPolyannulusGroupHom.tower [GrpObj A] {d : ℕ} {r r_h : PolyannulusRadii d}
    {hmul : r_h.mul r_h ≤ r} {hle : r_h ≤ r}
    {u' : Over.mk (Spec.algebraMap K' (Polyannulus K' d r)) ⟶ (Over.pullback (Spec.algebraMap K K')).obj A}
    (hu : IsPolyannulusGroupHom hmul hle u') : IsPolyannulusGroupHom hmul hle (towerPolyPt K K' K₁ A u') := by
  unfold IsPolyannulusGroupHom at hu ⊢
  rw [specOver_comp_towerPolyPt (K₁ := K₁) _ _
      (polyannulusMap_square_comp (polyannulusMap_restrict hmul) (polyannulusMap_mulPullback r_h)) u',
    hu, towerPolyPt_mul,
    specOver_comp_towerPolyPt (K₁ := K₁) _ _
      (polyannulusMap_square_comp (polyannulusMap_restrict hle) (polyannulusMap_inl r_h r_h)) u',
    specOver_comp_towerPolyPt (K₁ := K₁) _ _
      (polyannulusMap_square_comp (polyannulusMap_restrict hle) (polyannulusMap_inr r_h r_h)) u']

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem specOver_eval_towerPolyPt_left_fst {F : Type} [NormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [NormedAlgebra K' F] [NormedAlgebra K₁ F] [IsScalarTower K' K₁ F] {d : ℕ}
    {r : PolyannulusRadii d}
    (u' : Over.mk (Spec.algebraMap K' (Polyannulus K' d r)) ⟶ (Over.pullback (Spec.algebraMap K K')).obj A)
    (x : Fin d → Fˣ) (hx : ∀ i, r.ρ i ≤ ‖(x i).val‖ ∧ ‖(x i).val‖ ≤ r.R i) :
    @Eq (Spec (CommRingCat.of F) ⟶ A.left)
      ((specOver (Polyannulus.eval (K := K₁) r x hx) ≫ towerPolyPt K K' K₁ A u').left ≫
        Limits.pullback.fst A.hom (Spec.algebraMap K K₁))
      ((specOver (Polyannulus.eval (K := K') r x hx) ≫ u').left ≫
        Limits.pullback.fst A.hom (Spec.algebraMap K K')) := by
  rw [Over.comp_left, Category.assoc, towerPolyPt_left_fst, Over.comp_left]
  change Spec.map _ ≫ Spec.map _ ≫ u'.left ≫ _ = Spec.map _ ≫ u'.left ≫ _
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  congr 3; exact RingHom.ext fun f ↦ eval_polyannulusMap r x hx f

end Tower

end SchemeLevel

end Lib.AlgebraicGeometry.Degeneration
