module

public import Lib.AlgebraicGeometry.Degeneration.BLExtend1DCoboundaryBase
public import Lib.AlgebraicGeometry.Degeneration.DVRCompleteExt
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic

/-!
# Unit-Torus Group Homomorphisms, Slices, and Spectral-Norm Plumbing

* `Polyannulus.eval_inl`, `Polyannulus.eval_inr`: evaluation of two-variable embeddings.
* `isPolyannulusGroupHom_unit_of_pointwise`: pointwise multiplicativity on `unitTorusSubgroup`
  (in fact on the `unitSeq` grid) implies `IsPolyannulusGroupHom` on `unit d`.
* `IsPolyannulusGroupHom.eval_mul`: thick group homs are pointwise multiplicative on `F`-points.
* `eval_unitTorus_prod_update`: decomposition into coordinate updates from pointwise
  multiplicativity.
* `isPolyannulusGroupHom_coordSlice`, `coordSlice_eval_one`: 1D slice properties.
* `spectralNorm_algHom_eq`, `algHomAlgebra`, `isScalarTower_of_algHom`, `normedAlgebra_of_algHom`:
  spectral-norm plumbing for `K`-algebra homomorphisms `K' →ₐ[K] K₁` of finite extensions.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Lib.AlgebraicGeometry.Degeneration

section EvalTwoVar

namespace Polyannulus

theorem eval_inl {K L : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    {g₁ g₂ : ℕ} (r₁ : PolyannulusRadii g₁) (r₂ : PolyannulusRadii g₂) (x : Fin g₁ → Lˣ) (y : Fin g₂ → Lˣ)
    (hx : ∀ i, r₁.ρ i ≤ ‖(x i).val‖ ∧ ‖(x i).val‖ ≤ r₁.R i)
    (hxy : ∀ k, (r₁.append r₂).ρ k ≤ ‖(Fin.append x y k).val‖ ∧ ‖(Fin.append x y k).val‖ ≤ (r₁.append r₂).R k)
    (f : Polyannulus K g₁ r₁) :
    eval (r₁.append r₂) (Fin.append x y) hxy (inl r₁ r₂ f) = eval r₁ x hx f := by
  refine eq_of_bounded_linear_monomial'
    ((eval (r₁.append r₂) (Fin.append x y) hxy).comp (inl r₁ r₂)).toLinearMap (eval r₁ x hx).toLinearMap
    (fun h ↦ (norm_eval_le _ _ hxy _).trans (norm_inl_le r₁ r₂ h)) (fun h ↦ norm_eval_le _ _ hx h) (fun m c ↦ ?_) f
  simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, inl_monomial, eval_monomial]; congr 1
  simp only [evalChar, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one]

theorem eval_inr {K L : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    {g₁ g₂ : ℕ} (r₁ : PolyannulusRadii g₁) (r₂ : PolyannulusRadii g₂) (x : Fin g₁ → Lˣ) (y : Fin g₂ → Lˣ)
    (hy : ∀ j, r₂.ρ j ≤ ‖(y j).val‖ ∧ ‖(y j).val‖ ≤ r₂.R j)
    (hxy : ∀ k, (r₁.append r₂).ρ k ≤ ‖(Fin.append x y k).val‖ ∧ ‖(Fin.append x y k).val‖ ≤ (r₁.append r₂).R k)
    (f : Polyannulus K g₂ r₂) :
    eval (r₁.append r₂) (Fin.append x y) hxy (inr r₁ r₂ f) = eval r₂ y hy f := by
  refine eq_of_bounded_linear_monomial'
    ((eval (r₁.append r₂) (Fin.append x y) hxy).comp (inr r₁ r₂)).toLinearMap (eval r₂ y hy).toLinearMap
    (fun h ↦ (norm_eval_le _ _ hxy _).trans (norm_inr_le r₁ r₂ h)) (fun h ↦ norm_eval_le _ _ hy h) (fun m c ↦ ?_) f
  simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, inr_monomial, eval_monomial]; congr 1
  simp only [evalChar, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply, zpow_zero, Finset.prod_const_one, one_mul]

end Polyannulus

private lemma append_mem_radii {L : Type*} [NormedField L] {g₁ g₂ : ℕ}
    {r₁ : PolyannulusRadii g₁} {r₂ : PolyannulusRadii g₂} {x : Fin g₁ → Lˣ} {y : Fin g₂ → Lˣ}
    (hx : ∀ i, r₁.ρ i ≤ ‖(x i).val‖ ∧ ‖(x i).val‖ ≤ r₁.R i)
    (hy : ∀ j, r₂.ρ j ≤ ‖(y j).val‖ ∧ ‖(y j).val‖ ≤ r₂.R j) :
    ∀ k, (r₁.append r₂).ρ k ≤ ‖(Fin.append x y k).val‖ ∧ ‖(Fin.append x y k).val‖ ≤ (r₁.append r₂).R k :=
  Fin.addCases
    (fun i ↦ by simp only [PolyannulusRadii.append_ρ_castAdd, PolyannulusRadii.append_R_castAdd, Fin.append_left]; exact hx i)
    (fun j ↦ by simp only [PolyannulusRadii.append_ρ_natAdd, PolyannulusRadii.append_R_natAdd, Fin.append_right]; exact hy j)

lemma PolyannulusRadii.mul_mem_of_le {L : Type*} [NormedField L] {d : ℕ} {r r_h : PolyannulusRadii d}
    (hmul : r_h.mul r_h ≤ r) {x y : Fin d → Lˣ}
    (hx : ∀ i, r_h.ρ i ≤ ‖(x i).val‖ ∧ ‖(x i).val‖ ≤ r_h.R i)
    (hy : ∀ i, r_h.ρ i ≤ ‖(y i).val‖ ∧ ‖(y i).val‖ ≤ r_h.R i) :
    ∀ i, r.ρ i ≤ ‖((x * y) i).val‖ ∧ ‖((x * y) i).val‖ ≤ r.R i := fun i ↦ by
  refine ⟨(hmul i).1.trans ?_, ?_⟩
  · simpa [PolyannulusRadii.mul, Units.val_mul, norm_mul] using _root_.mul_le_mul (hx i).1 (hy i).1 (r_h.pos i).le (norm_nonneg _)
  · refine (?_ : _ ≤ (r_h.mul r_h).R i).trans (hmul i).2
    simpa [PolyannulusRadii.mul, Units.val_mul, norm_mul] using _root_.mul_le_mul (hx i).2 (hy i).2 (norm_nonneg _) ((r_h.pos i).le.trans (r_h.le i))

lemma PolyannulusRadii.mem_of_le {L : Type*} [NormedField L] {d : ℕ} {r r_h : PolyannulusRadii d}
    (hle : r_h ≤ r) {x : Fin d → Lˣ} (hx : ∀ i, r_h.ρ i ≤ ‖(x i).val‖ ∧ ‖(x i).val‖ ≤ r_h.R i) :
    ∀ i, r.ρ i ≤ ‖(x i).val‖ ∧ ‖(x i).val‖ ≤ r.R i := fun i ↦ ⟨(hle i).1.trans (hx i).1, (hx i).2.trans (hle i).2⟩

end EvalTwoVar

section UnitGroupHom

private lemma specOver_restrict_refl {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {d : ℕ} {r : PolyannulusRadii d} (h : r ≤ r) :
    specOver (Polyannulus.restrict (K := K) h) = 𝟙 (Over.mk (Spec.algebraMap K (Polyannulus K d r))) := by
  ext1; change Spec.map (CommRingCat.ofHom (Polyannulus.restrict (K := K) h).toRingHom) = 𝟙 _
  rw [show (Polyannulus.restrict (K := K) h).toRingHom = RingHom.id (Polyannulus K d r) from rfl, CommRingCat.ofHom_id, Spec.map_id]

private lemma unit_append_le_unit (d : ℕ) :
    (PolyannulusRadii.unit d).append (PolyannulusRadii.unit d) ≤ PolyannulusRadii.unit (d + d) := by
  intro k; obtain hk | hk := lt_or_ge (k : ℕ) d
  · rw [show k = Fin.castAdd d ⟨k, hk⟩ from Fin.ext rfl]
    simp only [PolyannulusRadii.append_ρ_castAdd, PolyannulusRadii.append_R_castAdd, PolyannulusRadii.unit, le_rfl, and_self]
  · rw [show k = Fin.natAdd d ⟨k - d, by omega⟩ from Fin.ext (by simp; omega)]
    simp only [PolyannulusRadii.append_ρ_natAdd, PolyannulusRadii.append_R_natAdd, PolyannulusRadii.unit, le_rfl, and_self]

private lemma unit_le_unit_append (d : ℕ) :
    PolyannulusRadii.unit (d + d) ≤ (PolyannulusRadii.unit d).append (PolyannulusRadii.unit d) := by
  intro k; obtain hk | hk := lt_or_ge (k : ℕ) d
  · rw [show k = Fin.castAdd d ⟨k, hk⟩ from Fin.ext rfl]
    simp only [PolyannulusRadii.append_ρ_castAdd, PolyannulusRadii.append_R_castAdd, PolyannulusRadii.unit, le_rfl, and_self]
  · rw [show k = Fin.natAdd d ⟨k - d, by omega⟩ from Fin.ext (by simp; omega)]
    simp only [PolyannulusRadii.append_ρ_natAdd, PolyannulusRadii.append_R_natAdd, PolyannulusRadii.unit, le_rfl, and_self]

/-- Pointwise multiplicativity on the `unitSeq` grid implies `IsPolyannulusGroupHom` on `unit d`. -/
theorem isPolyannulusGroupHom_unit_of_grid {K κ : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [Fintype κ] (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1)
    {A : Over (Spec (CommRingCat.of K))} [GrpObj A] (L : New.LineBundle A.left κ) (hL : L.IsProjEmbedding A.hom) {d : ℕ}
    (u : Over.mk (Spec.algebraMap K (Polyannulus K d (PolyannulusRadii.unit d))) ⟶ A)
    (heval_mul : ∀ n₁ n₂ : Fin d → ℕ,
      let x₁ : Fin d → Kˣ := fun i ↦ unitSeq ϖ hϖ0 hϖ1 (n₁ i)
      let x₂ : Fin d → Kˣ := fun i ↦ unitSeq ϖ hϖ0 hϖ1 (n₂ i)
      specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit d) (x₁ * x₂)
        (fun i ↦ by dsimp only [x₁, x₂]; simp [Units.val_mul, norm_mul, norm_unitSeq, PolyannulusRadii.unit])) ≫ u =
        (specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit d) x₁
          (fun i ↦ ⟨(norm_unitSeq ϖ hϖ0 hϖ1 (n₁ i)).ge, (norm_unitSeq ϖ hϖ0 hϖ1 (n₁ i)).le⟩)) ≫ u) *
        (specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit d) x₂
          (fun i ↦ ⟨(norm_unitSeq ϖ hϖ0 hϖ1 (n₂ i)).ge, (norm_unitSeq ϖ hϖ0 hϖ1 (n₂ i)).le⟩)) ≫ u)) :
    IsPolyannulusGroupHom (r := PolyannulusRadii.unit d) (r_h := PolyannulusRadii.unit d)
      (fun _ ↦ by simp [PolyannulusRadii.unit, PolyannulusRadii.mul]) le_rfl u := by
  let hmul : (PolyannulusRadii.unit d).mul (PolyannulusRadii.unit d) ≤ PolyannulusRadii.unit d :=
    fun _ ↦ by simp [PolyannulusRadii.unit, PolyannulusRadii.mul]
  let lhs := specOver ((Polyannulus.mulPullback (PolyannulusRadii.unit d)).comp (Polyannulus.restrict hmul)) ≫ u
  let rhs := (specOver ((Polyannulus.inl (PolyannulusRadii.unit d) (PolyannulusRadii.unit d)).comp (Polyannulus.restrict le_rfl)) ≫ u) *
    (specOver ((Polyannulus.inr (PolyannulusRadii.unit d) (PolyannulusRadii.unit d)).comp (Polyannulus.restrict le_rfl)) ≫ u)
  let res₁ := Polyannulus.restrict (K := K) (unit_le_unit_append d)
  let res₂ := Polyannulus.restrict (K := K) (unit_append_le_unit d)
  have heq_unit : specOver res₁ ≫ lhs = specOver res₁ ≫ rhs := by
    refine overPt_eq_of_eval_unit_seq_eq ϖ hϖ0 hϖ1 L hL (specOver res₁ ≫ lhs) (specOver res₁ ≫ rhs) fun n ↦ ?_
    let n₁ : Fin d → ℕ := fun i ↦ n (Fin.castAdd d i); let n₂ : Fin d → ℕ := fun j ↦ n (Fin.natAdd d j)
    let x₁ : Fin d → Kˣ := fun i ↦ unitSeq ϖ hϖ0 hϖ1 (n₁ i); let x₂ : Fin d → Kˣ := fun j ↦ unitSeq ϖ hϖ0 hϖ1 (n₂ j)
    have hxn_eq : Fin.append x₁ x₂ = fun k ↦ unitSeq ϖ hϖ0 hϖ1 (n k) :=
      Fin.append_castAdd_natAdd (f := fun k ↦ unitSeq ϖ hϖ0 hϖ1 (n k))
    have hxn : ∀ k, (PolyannulusRadii.unit (d + d)).ρ k ≤ ‖(unitSeq ϖ hϖ0 hϖ1 (n k) : K)‖ ∧
        ‖(unitSeq ϖ hϖ0 hϖ1 (n k) : K)‖ ≤ (PolyannulusRadii.unit (d + d)).R k :=
      fun k ↦ ⟨(norm_unitSeq ϖ hϖ0 hϖ1 (n k)).ge, (norm_unitSeq ϖ hϖ0 hϖ1 (n k)).le⟩
    have hx₁ : ∀ i, (PolyannulusRadii.unit d).ρ i ≤ ‖(x₁ i).val‖ ∧ ‖(x₁ i).val‖ ≤ (PolyannulusRadii.unit d).R i :=
      fun i ↦ ⟨(norm_unitSeq ϖ hϖ0 hϖ1 (n₁ i)).ge, (norm_unitSeq ϖ hϖ0 hϖ1 (n₁ i)).le⟩
    have hx₂ : ∀ j, (PolyannulusRadii.unit d).ρ j ≤ ‖(x₂ j).val‖ ∧ ‖(x₂ j).val‖ ≤ (PolyannulusRadii.unit d).R j :=
      fun j ↦ ⟨(norm_unitSeq ϖ hϖ0 hϖ1 (n₂ j)).ge, (norm_unitSeq ϖ hϖ0 hϖ1 (n₂ j)).le⟩
    have hx₁₂ := append_mem_radii hx₁ hx₂
    have hev_congr {f : Polyannulus K (d + d) ((PolyannulusRadii.unit d).append (PolyannulusRadii.unit d))} :
        Polyannulus.eval (PolyannulusRadii.unit (d + d)) (fun k ↦ unitSeq ϖ hϖ0 hϖ1 (n k)) hxn (res₁ f) =
          Polyannulus.eval ((PolyannulusRadii.unit d).append (PolyannulusRadii.unit d)) (Fin.append x₁ x₂) hx₁₂ f := by
      rw [Polyannulus.eval_restrict, Polyannulus.eval_apply, Polyannulus.eval_apply, hxn_eq]
    have hx₁₂_mul : ∀ i, (PolyannulusRadii.unit d).ρ i ≤ ‖((x₁ * x₂) i).val‖ ∧
        ‖((x₁ * x₂) i).val‖ ≤ (PolyannulusRadii.unit d).R i := fun i ↦ by
      dsimp only [x₁, x₂]; simp [Units.val_mul, norm_mul, norm_unitSeq, PolyannulusRadii.unit]
    have hL_alg : ((Polyannulus.eval (PolyannulusRadii.unit (d + d)) (fun k ↦ unitSeq ϖ hϖ0 hϖ1 (n k)) hxn).comp res₁).comp
        ((Polyannulus.mulPullback (PolyannulusRadii.unit d)).comp (Polyannulus.restrict hmul)) =
        Polyannulus.eval (PolyannulusRadii.unit d) (x₁ * x₂) hx₁₂_mul := AlgHom.ext fun f ↦ by
      simp only [AlgHom.comp_apply]
      rw [hev_congr, Polyannulus.eval_mulPullback (K := K) (L := K) _ x₁ x₂ hx₁ hx₂, Polyannulus.eval_restrict]
    have hR1_alg : ((Polyannulus.eval (PolyannulusRadii.unit (d + d)) (fun k ↦ unitSeq ϖ hϖ0 hϖ1 (n k)) hxn).comp res₁).comp
        ((Polyannulus.inl (PolyannulusRadii.unit d) (PolyannulusRadii.unit d)).comp (Polyannulus.restrict le_rfl)) =
        Polyannulus.eval (PolyannulusRadii.unit d) x₁ hx₁ := AlgHom.ext fun f ↦ by
      simp only [AlgHom.comp_apply]
      rw [hev_congr, Polyannulus.eval_inl (K := K) (L := K) _ _ x₁ x₂ hx₁ hx₁₂, Polyannulus.eval_restrict]
    have hR2_alg : ((Polyannulus.eval (PolyannulusRadii.unit (d + d)) (fun k ↦ unitSeq ϖ hϖ0 hϖ1 (n k)) hxn).comp res₁).comp
        ((Polyannulus.inr (PolyannulusRadii.unit d) (PolyannulusRadii.unit d)).comp (Polyannulus.restrict le_rfl)) =
        Polyannulus.eval (PolyannulusRadii.unit d) x₂ hx₂ := AlgHom.ext fun f ↦ by
      simp only [AlgHom.comp_apply]
      rw [hev_congr, Polyannulus.eval_inr (K := K) (L := K) _ _ x₁ x₂ hx₂ hx₁₂, Polyannulus.eval_restrict]
    have hev_res : specOver (Polyannulus.eval (PolyannulusRadii.unit (d + d)) (fun k ↦ unitSeq ϖ hϖ0 hϖ1 (n k)) hxn) ≫ specOver res₁ =
        specOver ((Polyannulus.eval (PolyannulusRadii.unit (d + d)) (fun k ↦ unitSeq ϖ hϖ0 hϖ1 (n k)) hxn).comp res₁) := specOver_comp _ _
    calc specOver (Polyannulus.eval (PolyannulusRadii.unit (d + d)) (fun k ↦ unitSeq ϖ hϖ0 hϖ1 (n k)) _) ≫ specOver res₁ ≫ lhs
        = (specOver (Polyannulus.eval (PolyannulusRadii.unit (d + d)) (fun k ↦ unitSeq ϖ hϖ0 hϖ1 (n k)) hxn) ≫ specOver res₁) ≫ lhs := (Category.assoc _ _ _).symm
      _ = specOver ((Polyannulus.eval (PolyannulusRadii.unit (d + d)) (fun k ↦ unitSeq ϖ hϖ0 hϖ1 (n k)) hxn).comp res₁) ≫ lhs := by rw [hev_res]
      _ = specOver (Polyannulus.eval (PolyannulusRadii.unit d) (x₁ * x₂) hx₁₂_mul) ≫ u := by dsimp only [lhs]; rw [← Category.assoc, specOver_comp, hL_alg]
      _ = (specOver (Polyannulus.eval (PolyannulusRadii.unit d) x₁ hx₁) ≫ u) * (specOver (Polyannulus.eval (PolyannulusRadii.unit d) x₂ hx₂) ≫ u) := heval_mul n₁ n₂
      _ = specOver ((Polyannulus.eval (PolyannulusRadii.unit (d + d)) (fun k ↦ unitSeq ϖ hϖ0 hϖ1 (n k)) hxn).comp res₁) ≫ rhs := by
        dsimp only [rhs]; rw [specOver_comp_mul, ← Category.assoc, ← Category.assoc, specOver_comp, specOver_comp, hR1_alg, hR2_alg]
      _ = (specOver (Polyannulus.eval (PolyannulusRadii.unit (d + d)) (fun k ↦ unitSeq ϖ hϖ0 hϖ1 (n k)) hxn) ≫ specOver res₁) ≫ rhs := by rw [← hev_res]
      _ = specOver (Polyannulus.eval (PolyannulusRadii.unit (d + d)) (fun k ↦ unitSeq ϖ hϖ0 hϖ1 (n k)) _) ≫ specOver res₁ ≫ rhs := Category.assoc _ _ _
  have hcomp_id : specOver res₂ ≫ specOver res₁ = 𝟙 _ := by
    rw [specOver_comp]; change specOver ((Polyannulus.restrict (K := K) (unit_append_le_unit d)).comp (Polyannulus.restrict (K := K) (unit_le_unit_append d))) = 𝟙 _
    rw [Polyannulus.restrict_comp, specOver_restrict_refl]
  calc lhs = 𝟙 _ ≫ lhs := (Category.id_comp _).symm
    _ = (specOver res₂ ≫ specOver res₁) ≫ lhs := by rw [hcomp_id]
    _ = specOver res₂ ≫ specOver res₁ ≫ lhs := Category.assoc _ _ _
    _ = specOver res₂ ≫ specOver res₁ ≫ rhs := by rw [heq_unit]
    _ = (specOver res₂ ≫ specOver res₁) ≫ rhs := (Category.assoc _ _ _).symm
    _ = rhs := by rw [hcomp_id, Category.id_comp]

/-- Pointwise multiplicativity on `unitTorusSubgroup K d` implies `IsPolyannulusGroupHom` on `unit d`. -/
theorem isPolyannulusGroupHom_unit_of_pointwise {K κ : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [Fintype κ] (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1)
    {A : Over (Spec (CommRingCat.of K))} [GrpObj A] (L : New.LineBundle A.left κ) (hL : L.IsProjEmbedding A.hom) {d : ℕ}
    (u : Over.mk (Spec.algebraMap K (Polyannulus K d (PolyannulusRadii.unit d))) ⟶ A)
    (hu_mul : ∀ x y : unitTorusSubgroup K d,
      specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit d) (x * y).1 (fun i ↦ ⟨((x * y).2 i).ge, ((x * y).2 i).le⟩)) ≫ u =
        (specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit d) x.1 (fun i ↦ ⟨(x.2 i).ge, (x.2 i).le⟩)) ≫ u) *
        (specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit d) y.1 (fun i ↦ ⟨(y.2 i).ge, (y.2 i).le⟩)) ≫ u)) :
    IsPolyannulusGroupHom (r := PolyannulusRadii.unit d) (r_h := PolyannulusRadii.unit d)
      (fun _ ↦ by simp [PolyannulusRadii.unit, PolyannulusRadii.mul]) le_rfl u :=
  isPolyannulusGroupHom_unit_of_grid ϖ hϖ0 hϖ1 L hL u fun n₁ n₂ ↦
    hu_mul ⟨fun i ↦ unitSeq ϖ hϖ0 hϖ1 (n₁ i), fun i ↦ norm_unitSeq ϖ hϖ0 hϖ1 (n₁ i)⟩
      ⟨fun i ↦ unitSeq ϖ hϖ0 hϖ1 (n₂ i), fun i ↦ norm_unitSeq ϖ hϖ0 hϖ1 (n₂ i)⟩

/-- A thick polyannulus group homomorphism is pointwise multiplicative on `F`-points of `r_h`. -/
theorem IsPolyannulusGroupHom.eval_mul {K : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {A : Over (Spec (CommRingCat.of K))} [GrpObj A]
    {d : ℕ} {r r_h : PolyannulusRadii d} {hmul : r_h.mul r_h ≤ r} {hle : r_h ≤ r}
    {u : Over.mk (Spec.algebraMap K (Polyannulus K d r)) ⟶ A} (hu : IsPolyannulusGroupHom hmul hle u)
    (F : Type) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra K F] (x y : Fin d → Fˣ)
    (hx : ∀ i, r_h.ρ i ≤ ‖(x i).val‖ ∧ ‖(x i).val‖ ≤ r_h.R i)
    (hy : ∀ i, r_h.ρ i ≤ ‖(y i).val‖ ∧ ‖(y i).val‖ ≤ r_h.R i) :
    specOver (Polyannulus.eval (L := F) r (x * y) (PolyannulusRadii.mul_mem_of_le hmul hx hy)) ≫ u =
      (specOver (Polyannulus.eval (L := F) r x (PolyannulusRadii.mem_of_le hle hx)) ≫ u) *
      (specOver (Polyannulus.eval (L := F) r y (PolyannulusRadii.mem_of_le hle hy)) ≫ u) := by
  let hxy_app := append_mem_radii hx hy
  have hL : (Polyannulus.eval (L := F) (r_h.append r_h) (Fin.append x y) hxy_app).comp
      ((Polyannulus.mulPullback r_h).comp (Polyannulus.restrict hmul)) =
      Polyannulus.eval (L := F) r (x * y) (PolyannulusRadii.mul_mem_of_le hmul hx hy) := AlgHom.ext fun f ↦ by
    simp only [AlgHom.comp_apply]; rw [Polyannulus.eval_mulPullback (K := K) (L := F) r_h x y hx hy, Polyannulus.eval_restrict]
  have hR1 : (Polyannulus.eval (L := F) (r_h.append r_h) (Fin.append x y) hxy_app).comp
      ((Polyannulus.inl r_h r_h).comp (Polyannulus.restrict hle)) =
      Polyannulus.eval (L := F) r x (PolyannulusRadii.mem_of_le hle hx) := AlgHom.ext fun f ↦ by
    simp only [AlgHom.comp_apply]; rw [Polyannulus.eval_inl (K := K) (L := F) r_h r_h x y hx hxy_app, Polyannulus.eval_restrict]
  have hR2 : (Polyannulus.eval (L := F) (r_h.append r_h) (Fin.append x y) hxy_app).comp
      ((Polyannulus.inr r_h r_h).comp (Polyannulus.restrict hle)) =
      Polyannulus.eval (L := F) r y (PolyannulusRadii.mem_of_le hle hy) := AlgHom.ext fun f ↦ by
    simp only [AlgHom.comp_apply]; rw [Polyannulus.eval_inr (K := K) (L := F) r_h r_h x y hy hxy_app, Polyannulus.eval_restrict]
  have h := congrArg (specOver (Polyannulus.eval (L := F) (r_h.append r_h) (Fin.append x y) hxy_app) ≫ ·) hu
  simp only [← Category.assoc, specOver_comp_mul, specOver_comp, hL, hR1, hR2] at h; exact h

/-- A pointwise multiplicative map on `unitTorusSubgroup F g` factors as the product of its
evaluations on single-coordinate updates. -/
theorem eval_unitTorus_prod_update {K F : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra K F]
    {g : ℕ} {A : Over (Spec (CommRingCat.of K))} [GrpObj A] [IsCommMonObj A]
    (u : Over.mk (Spec.algebraMap K (Polyannulus K g (PolyannulusRadii.unit g))) ⟶ A)
    (hmul : ∀ x y : unitTorusSubgroup F g,
      specOver (Polyannulus.eval (L := F) (PolyannulusRadii.unit g) (x * y).1 (fun i ↦ ⟨((x * y).2 i).ge, ((x * y).2 i).le⟩)) ≫ u =
        (specOver (Polyannulus.eval (L := F) (PolyannulusRadii.unit g) x.1 (fun i ↦ ⟨(x.2 i).ge, (x.2 i).le⟩)) ≫ u) *
        (specOver (Polyannulus.eval (L := F) (PolyannulusRadii.unit g) y.1 (fun i ↦ ⟨(y.2 i).ge, (y.2 i).le⟩)) ≫ u))
    (x : unitTorusSubgroup F g) :
    specOver (Polyannulus.eval (L := F) (PolyannulusRadii.unit g) x.1 (fun i ↦ ⟨(x.2 i).ge, (x.2 i).le⟩)) ≫ u =
      ∏ i : Fin g, (specOver (Polyannulus.eval (L := F) (PolyannulusRadii.unit g)
        (Function.update (1 : Fin g → Fˣ) i (x.1 i))
        (fun j ↦ by by_cases hj : j = i <;> simp [PolyannulusRadii.unit, hj, x.2 i])) ≫ u) := by
  classical
  let e : Fin g → unitTorusSubgroup F g := fun i ↦
    ⟨Function.update (1 : Fin g → Fˣ) i (x.1 i), fun j ↦ by by_cases hj : j = i <;> simp [hj, x.2 i]⟩
  have hone : specOver (Polyannulus.eval (L := F) (PolyannulusRadii.unit g) (1 : unitTorusSubgroup F g).1
      (fun i ↦ ⟨((1 : unitTorusSubgroup F g).2 i).ge, ((1 : unitTorusSubgroup F g).2 i).le⟩)) ≫ u = 1 := by
    have h11 := hmul 1 1; rw [show (1 : unitTorusSubgroup F g) * 1 = 1 from mul_one 1] at h11
    exact (mul_left_cancel (a := specOver (Polyannulus.eval (L := F) (PolyannulusRadii.unit g)
      (1 : unitTorusSubgroup F g).1 (fun i ↦ ⟨((1 : unitTorusSubgroup F g).2 i).ge, ((1 : unitTorusSubgroup F g).2 i).le⟩)) ≫ u)
      (by simpa [mul_one] using h11)).symm
  have hprod : ∀ s : Finset (Fin g),
      specOver (Polyannulus.eval (L := F) (PolyannulusRadii.unit g) (∏ i ∈ s, e i).1
        (fun j ↦ ⟨((∏ i ∈ s, e i).2 j).ge, ((∏ i ∈ s, e i).2 j).le⟩)) ≫ u =
        ∏ i ∈ s, (specOver (Polyannulus.eval (L := F) (PolyannulusRadii.unit g) (e i).1
          (fun j ↦ ⟨((e i).2 j).ge, ((e i).2 j).le⟩)) ≫ u) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa [Finset.prod_empty] using hone
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, hmul (e a) (∏ i ∈ s, e i), ih]
  have huniv : (∏ i : Fin g, e i) = x := Subtype.ext <| by
    have hcoe : ∀ s : Finset (Fin g), (∏ i ∈ s, e i).1 = ∏ i ∈ s, (e i).1 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Subgroup.coe_mul, ih]
    have hms : (fun i : Fin g ↦ (e i).1) = fun i ↦ Pi.mulSingle i (x.1 i) :=
      funext fun i ↦ funext fun j ↦ by by_cases hj : j = i <;> simp [e, hj]
    rw [hcoe, hms, Finset.univ_prod_mulSingle]
  simpa only [huniv] using hprod Finset.univ

end UnitGroupHom

section Slices

/-- Each 1D coordinate slice of a pointwise-multiplicative unit-torus morphism is an
`IsPolyannulusGroupHom` on `unit 1`. -/
theorem isPolyannulusGroupHom_coordSlice {K κ : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [Fintype κ] (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1)
    {g : ℕ} {A : Over (Spec (CommRingCat.of K))} [GrpObj A] (L : New.LineBundle A.left κ) (hL : L.IsProjEmbedding A.hom)
    (u_unit : Over.mk (Spec.algebraMap K (Polyannulus K g (PolyannulusRadii.unit g))) ⟶ A)
    (hu_mul : ∀ x y : unitTorusSubgroup K g,
      specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit g) (x * y).1 (fun i ↦ ⟨((x * y).2 i).ge, ((x * y).2 i).le⟩)) ≫ u_unit =
        (specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit g) x.1 (fun i ↦ ⟨(x.2 i).ge, (x.2 i).le⟩)) ≫ u_unit) *
        (specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit g) y.1 (fun i ↦ ⟨(y.2 i).ge, (y.2 i).le⟩)) ≫ u_unit))
    (i : Fin g) :
    IsPolyannulusGroupHom (r := PolyannulusRadii.unit 1) (r_h := PolyannulusRadii.unit 1)
      (fun _ ↦ by simp [PolyannulusRadii.unit, PolyannulusRadii.mul]) le_rfl (specOver (Polyannulus.coordSlice i) ≫ u_unit) := by
  refine isPolyannulusGroupHom_unit_of_pointwise ϖ hϖ0 hϖ1 L hL _ fun x y ↦ ?_
  have hev_slice (t : unitTorusSubgroup K 1) :
      specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit 1) t.1 (fun j ↦ ⟨(t.2 j).ge, (t.2 j).le⟩)) ≫
          specOver (Polyannulus.coordSlice i) ≫ u_unit =
      specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit g) (Function.update (1 : Fin g → Kˣ) i (t.1 0))
        (fun j ↦ by by_cases hj : j = i <;> simp [PolyannulusRadii.unit, hj, t.2 0])) ≫ u_unit := by
    rw [← Category.assoc, specOver_comp]; congr 1; apply congrArg specOver; refine AlgHom.ext fun f ↦ ?_
    have ht1 : t.1 = fun _ ↦ t.1 0 := funext fun j ↦ by fin_cases j; rfl
    have h1 : Polyannulus.eval (L := K) (PolyannulusRadii.unit 1) t.1 (fun j ↦ ⟨(t.2 j).ge, (t.2 j).le⟩) (Polyannulus.coordSlice i f) =
        Polyannulus.eval (L := K) (PolyannulusRadii.unit 1) (fun _ ↦ t.1 0) (fun _ ↦ ⟨(t.2 0).ge, (t.2 0).le⟩)
          (Polyannulus.coordSlice i f) := by
      rw [Polyannulus.eval_apply, Polyannulus.eval_apply]; exact tsum_congr fun m ↦ by rw [ht1]
    exact h1.trans (Polyannulus.eval_coordSlice i (t.1 0) (t.2 0) f)
  rw [hev_slice (x * y), hev_slice x, hev_slice y]
  let ux : unitTorusSubgroup K g := ⟨Function.update 1 i (x.1 0), fun j ↦ by by_cases hj : j = i <;> simp [hj, x.2 0]⟩
  let uy : unitTorusSubgroup K g := ⟨Function.update 1 i (y.1 0), fun j ↦ by by_cases hj : j = i <;> simp [hj, y.2 0]⟩
  have hupd : Function.update (1 : Fin g → Kˣ) i ((x * y).1 0) = (ux * uy).1 := by ext1 j; by_cases hj : j = i <;> simp [ux, uy, hj]
  simpa only [← hupd] using hu_mul ux uy

/-- Evaluating a 1D coordinate slice of a pointwise-multiplicative unit-torus morphism at `1`
gives `MonObj.one`. -/
theorem coordSlice_eval_one {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {g : ℕ} {A : Over (Spec (CommRingCat.of K))} [GrpObj A]
    (u_unit : Over.mk (Spec.algebraMap K (Polyannulus K g (PolyannulusRadii.unit g))) ⟶ A)
    (hu_mul : ∀ x y : unitTorusSubgroup K g,
      specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit g) (x * y).1 (fun i ↦ ⟨((x * y).2 i).ge, ((x * y).2 i).le⟩)) ≫ u_unit =
        (specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit g) x.1 (fun i ↦ ⟨(x.2 i).ge, (x.2 i).le⟩)) ≫ u_unit) *
        (specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit g) y.1 (fun i ↦ ⟨(y.2 i).ge, (y.2 i).le⟩)) ≫ u_unit))
    (i : Fin g) :
    Spec.map (CommRingCat.ofHom (Polyannulus.eval (PolyannulusRadii.unit 1) 1 (fun _ ↦ by simp [PolyannulusRadii.unit])).toRingHom) ≫
        (specOver (Polyannulus.coordSlice i) ≫ u_unit).left = (MonObj.one (X := A)).left := by
  have hone_g : specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit g) (1 : unitTorusSubgroup K g).1
      (fun j ↦ ⟨((1 : unitTorusSubgroup K g).2 j).ge, ((1 : unitTorusSubgroup K g).2 j).le⟩)) ≫ u_unit = 1 := by
    have h11 := hu_mul 1 1; rw [show (1 : unitTorusSubgroup K g) * 1 = 1 from mul_one 1] at h11
    exact (mul_left_cancel (a := specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit g)
      (1 : unitTorusSubgroup K g).1 (fun j ↦ ⟨((1 : unitTorusSubgroup K g).2 j).ge, ((1 : unitTorusSubgroup K g).2 j).le⟩)) ≫ u_unit)
      (by simpa [mul_one] using h11)).symm
  have hev : (Polyannulus.eval (L := K) (PolyannulusRadii.unit 1) (1 : Fin 1 → Kˣ)
      (fun _ ↦ by simp [PolyannulusRadii.unit])).comp (Polyannulus.coordSlice i) =
      Polyannulus.eval (L := K) (PolyannulusRadii.unit g) (1 : Fin g → Kˣ) (fun _ ↦ by simp [PolyannulusRadii.unit]) :=
    AlgHom.ext fun f ↦ by
      have h1 : Polyannulus.eval (K := K) (L := K) (PolyannulusRadii.unit 1) (1 : Fin 1 → Kˣ)
          (fun _ ↦ by simp [PolyannulusRadii.unit]) (Polyannulus.coordSlice i f) =
          Polyannulus.eval (K := K) (L := K) (PolyannulusRadii.unit 1) (fun _ ↦ (1 : Kˣ))
            (fun _ ↦ by simp [PolyannulusRadii.unit]) (Polyannulus.coordSlice i f) := rfl
      rw [AlgHom.comp_apply, h1, Polyannulus.eval_coordSlice i (1 : Kˣ) (by simp) f]; simp
  have h1 : specOver (Polyannulus.eval (L := K) (PolyannulusRadii.unit 1) 1 (fun _ ↦ by simp [PolyannulusRadii.unit])) ≫
      specOver (Polyannulus.coordSlice i) ≫ u_unit = 1 := by rw [← Category.assoc, specOver_comp, hev]; exact hone_g
  have h1_left := congrArg Over.Hom.left h1; rw [Over.comp_left] at h1_left
  refine h1_left.trans ?_; change (CartesianMonoidalCategory.toUnit (Over.mk (Spec.algebraMap K K)) ≫ η[A]).left = _
  rw [Over.comp_left]
  have hto : (CartesianMonoidalCategory.toUnit (Over.mk (Spec.algebraMap K K))).left = 𝟙 (Spec (CommRingCat.of K)) := by
    have hw := Over.w (CartesianMonoidalCategory.toUnit (Over.mk (Spec.algebraMap K K)))
    change _ ≫ 𝟙 _ = Spec.algebraMap K K at hw; rw [Category.comp_id] at hw; rw [hw]
    change Spec.map (CommRingCat.ofHom (RingHom.id K)) = _; rw [CommRingCat.ofHom_id, Spec.map_id]
  rw [hto]; exact Category.id_comp _

end Slices

section SpectralNormPlumbing

/-- A `K`-algebra homomorphism `e : K' →ₐ[K] K₁` between algebraic extensions of `K` is an
isometry with respect to the `K`-spectral norms. -/
theorem spectralNorm_algHom_eq {K K' K₁ : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Field K'] [Algebra K K'] [Algebra.IsAlgebraic K K']
    [Field K₁] [Algebra K K₁] [Algebra.IsAlgebraic K K₁] (e : K' →ₐ[K] K₁) (x : K') :
    @norm K₁ (spectralNorm.nontriviallyNormedField K K₁).toNorm (e x) =
      @norm K' (spectralNorm.nontriviallyNormedField K K').toNorm x := e.spectralNorm_map x

/-- Algebra structure on `K₁` over `K'` induced by a `K`-algebra homomorphism `e : K' →ₐ[K] K₁`. -/
abbrev algHomAlgebra {K K' K₁ : Type*} [CommRing K] [CommRing K'] [Algebra K K']
    [CommRing K₁] [Algebra K K₁] (e : K' →ₐ[K] K₁) : Algebra K' K₁ where
  smul r s := e r * s; algebraMap := e.toRingHom; commutes' _ _ := mul_comm _ _; smul_def' _ _ := rfl

/-- Scalar tower `K ⊆ K' ⊆ K₁` induced by a `K`-algebra homomorphism `e : K' →ₐ[K] K₁`. -/
theorem isScalarTower_of_algHom {K K' K₁ : Type*} [CommRing K] [CommRing K'] [Algebra K K']
    [CommRing K₁] [Algebra K K₁] (e : K' →ₐ[K] K₁) :
    letI : Algebra K' K₁ := algHomAlgebra e; IsScalarTower K K' K₁ :=
  letI : Algebra K' K₁ := algHomAlgebra e; IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm

/-- `NormedAlgebra K' K₁` induced by `e : K' →ₐ[K] K₁` when `K', K₁` carry `K`-spectral norms. -/
@[instance_reducible]
def normedAlgebra_of_algHom {K K' K₁ : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Field K'] [Algebra K K'] [Algebra.IsAlgebraic K K']
    [Field K₁] [Algebra K K₁] [Algebra.IsAlgebraic K K₁] (e : K' →ₐ[K] K₁) :
    letI : NontriviallyNormedField K' := spectralNorm.nontriviallyNormedField K K'
    letI : NontriviallyNormedField K₁ := spectralNorm.nontriviallyNormedField K K₁
    letI : Algebra K' K₁ := algHomAlgebra e; NormedAlgebra K' K₁ :=
  letI : Algebra K' K₁ := algHomAlgebra e
  letI : NontriviallyNormedField K' := spectralNorm.nontriviallyNormedField K K'
  letI : NontriviallyNormedField K₁ := spectralNorm.nontriviallyNormedField K K₁
  { norm_smul_le := fun a b ↦ by
      rw [Algebra.smul_def, norm_mul]
      change @norm K₁ (spectralNorm.nontriviallyNormedField K K₁).toNorm (e a) * ‖b‖ ≤
        @norm K' (spectralNorm.nontriviallyNormedField K K').toNorm a * ‖b‖
      rw [spectralNorm_algHom_eq e a] }

end SpectralNormPlumbing

end Lib.AlgebraicGeometry.Degeneration
