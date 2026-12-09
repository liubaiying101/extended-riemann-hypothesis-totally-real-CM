module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
import Lib.AlgebraicGeometry.AbelianVariety.HilbertDegree
import Lib.AlgebraicGeometry.AbelianVariety.MulByEtale
import Lib.AlgebraicGeometry.AbelianVariety.Projective
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.AbelianVariety.Product
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-! # Degree and Étaleness of Multiplication by `m`

Proves `Lib.AlgebraicGeometry.AbelianVariety.mulByDegree`: for any abelian variety `B` over a
field `k` and any `m : ℕ` with `(m : k) ≠ 0`, multiplication by `m` is finite and étale of degree
`m ^ (2 * g)` where `g = dim B`. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Topology
open scoped CategoryTheory.MonObj TauCeti.AlgebraicGeometry.AbelianVariety.Hom
open TauCeti.AlgebraicGeometry

namespace Lib.AlgebraicGeometry.AbelianVariety

open New (IsSqZeroExt IsInfinitesimal)

private lemma formallyUnramified_mulBy {k : Type} [Field k]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety k) (m : ℕ) (hm : (m : k) ≠ 0) :
    FormallyUnramified (B.mulBy (m : ℤ)).hom.hom.hom.hom.left := by
  let f : Grp.mk B.toOver ⟶ Grp.mk B.toOver := (B.mulBy (m : ℤ)).hom.hom
  refine FormallyUnramified.of_hom_ext f.hom.hom.left fun R S φ hφ_surj hφ_ker g₁ g₂ hcomp hg ↦ ?_
  let : AddGrpObj B.toOver :=
    { zero := MonObj.one (X := B.toOver)
      add := MonObj.mul (X := B.toOver)
      neg := GrpObj.inv (X := B.toOver)
      zero_add := MonObj.one_mul (X := B.toOver)
      add_zero := MonObj.mul_one (X := B.toOver)
      add_assoc := MonObj.mul_assoc (X := B.toOver)
      left_neg := GrpObj.left_inv (X := B.toOver)
      right_neg := GrpObj.right_inv (X := B.toOver) }
  let : IsCommAddMonObj B.toOver := { add_comm := IsCommMonObj.mul_comm (X := B.toOver) }
  have hsq : IsSqZeroExt φ :=
    { coe_surjective := hφ_surj
      mul_eq_zero := fun {a b} ha hb ↦ by
        have hab : a * b ∈ RingHom.ker φ.hom ^ 2 := by
          rw [sq]
          exact Ideal.mul_mem_mul ha hb
        rwa [hφ_ker, Ideal.mem_bot] at hab }
  let t : Spec R ⟶ Spec (.of k) := g₁ ≫ B.toOver.hom
  have hg₂ : g₂ ≫ B.toOver.hom = t := by
    calc g₂ ≫ B.toOver.hom = g₂ ≫ (f.hom.hom.left ≫ B.toOver.hom) := by rw [Over.w f.hom.hom]
      _ = (g₁ ≫ f.hom.hom.left) ≫ B.toOver.hom := by rw [← Category.assoc, ← hg, Category.assoc]
      _ = g₁ ≫ B.toOver.hom := by rw [Category.assoc, Over.w f.hom.hom]
  let x₁ : Over.mk t ⟶ B.toOver := Over.homMk g₁ rfl
  let x₂ : Over.mk t ⟶ B.toOver := Over.homMk g₂ hg₂
  let y : Over.mk t ⟶ B.toOver := x₁ * x₂⁻¹
  let j : Over.mk (Spec.map φ ≫ t) ⟶ Over.mk t := Over.homMk (Spec.map φ) rfl
  have hjx : j ≫ x₁ = j ≫ x₂ := Over.OverMorphism.ext hcomp
  have h_inf : IsInfinitesimal φ y := by
    change j ≫ y = 1
    simp only [y, MonObj.comp_mul, GrpObj.comp_inv, hjx, mul_inv_cancel]
  have hf_pow : f.hom.hom = (𝟙 B.toOver : B.toOver ⟶ B.toOver) ^ m := by
    have hpow : ∀ n : ℕ, AbelianVariety.Hom.toOverHom ((𝟙 B : B ⟶ B) ^ n) =
        (𝟙 B.toOver : B.toOver ⟶ B.toOver) ^ n := fun n ↦ by
      induction n with
      | zero => exact AbelianVariety.Hom.toOverHom_one
      | succ n ih =>
        rw [pow_succ, AbelianVariety.Hom.toOverHom_mul, ih,
          AbelianVariety.Hom.toOverHom_id, pow_succ]
    change AbelianVariety.Hom.toOverHom (B.mulBy (m : ℤ)) = _
    rw [AbelianVariety.mulBy_eq_zpow, zpow_natCast]
    exact hpow m
  have h_nsmul : m • y = (0 : Over.mk t ⟶ B.toOver) := by
    have h_eq : ∀ n : ℕ, n • y = y ^ n := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [succ_nsmul, pow_succ]; exact congrArg (· * y) ih
    have hy_pow : y ^ m = y ≫ f.hom.hom := by
      let ψ : (B.toOver ⟶ B.toOver) →* (Over.mk t ⟶ B.toOver) :=
        { toFun := (y ≫ ·)
          map_one' := MonObj.comp_one y
          map_mul' := fun u v ↦ MonObj.comp_mul y u v }
      have hy1 : ψ (𝟙 B.toOver) = y := Category.comp_id y
      rw [hf_pow, ← hy1, ← ψ.map_pow]
      rfl
    have hfx : x₁ ≫ f.hom.hom = x₂ ≫ f.hom.hom := Over.OverMorphism.ext hg
    rw [h_eq m, hy_pow]
    change (x₁ * x₂⁻¹) ≫ f.hom.hom = 1
    rw [MonObj.mul_comp, GrpObj.inv_comp, hfx, mul_inv_cancel]
  have hm_unit : IsUnit (m : R) := by
    let α : CommRingCat.of k ⟶ R := Spec.homEquiv t
    have : (m : R) = α (m : k) := by simp
    rw [this]
    exact (Ne.isUnit hm).map α.hom
  have hd : SmoothOfRelativeDimension (Module.finrank k B.TangentSpace) B.toOver.hom :=
    AbelianVariety.smoothOfRelativeDimension_finrank_tangentSpace B
  let s : Spec (.of k) ⟶ Spec (.of k) := 𝟙 _
  let a : Over.mk t ⟶ Over.mk s := Over.homMk t (Category.comp_id t)
  have hy_zero : y = (0 : Over.mk t ⟶ B.toOver) :=
    (h_inf.eq_zero_of_isUnit_and_nsmul_eq_zero_of_cast_eq_zero (h := hsq) hd a m).1
      hm_unit h_nsmul
  have hx_eq : x₁ = x₂ := eq_of_mul_inv_eq_one hy_zero
  exact congrArg Over.Hom.left hx_eq

private lemma isFinite_mulBy {k : Type} [Field k]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety k) (m : ℕ) (hm : (m : k) ≠ 0) :
    IsFinite (B.mulBy (m : ℤ)).hom.hom.hom.hom.left := by
  let f : Grp.mk B.toOver ⟶ Grp.mk B.toOver := (B.mulBy (m : ℤ)).hom.hom
  have : FormallyUnramified f.hom.hom.left := formallyUnramified_mulBy B m hm
  have : IsProper (f.hom.hom.left ≫ B.toOver.hom) := by
    rw [Over.w f.hom.hom]
    exact B.isProper
  have : IsSeparated B.toOver.hom := inferInstance
  have : IsProper f.hom.hom.left := IsProper.of_comp _ B.toOver.hom
  have : LocallyOfFiniteType f.hom.hom.left := inferInstance
  have : LocallyQuasiFinite f.hom.hom.left := LocallyQuasiFinite.of_formallyUnramified f.hom.hom.left
  exact IsFinite.of_isProper_of_locallyQuasiFinite f.hom.hom.left

private lemma surjective_mulBy {k : Type} [Field k]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety k) (m : ℕ) (hm : (m : k) ≠ 0) :
    Surjective (B.mulBy (m : ℤ)).hom.hom.hom.hom.left := by
  let j := (B.mulBy (m : ℤ)).hom.hom.hom.hom.left
  have : IsFinite j := isFinite_mulBy B m hm
  have : LocallyQuasiFinite j := inferInstance
  have hj_closed : IsClosed (Set.range j) := j.isClosedMap.isClosed_range
  rw [surjective_iff, ← Set.range_eq_univ]
  by_contra hne
  have hlt : topologicalKrullDim (Set.range j) + 1 ≤ topologicalKrullDim B.toScheme :=
    hj_closed.topologicalKrullDim_add_one_le hne
  let _ := specializationPreorder B.toScheme
  let _ := specializationPreorder (Set.range j)
  have hj_mono : StrictMono (Set.rangeFactorization j) := by
    intro x y hxy
    have hlt' := j.strictMono hxy
    refine lt_of_le_not_ge ?_ fun hge ↦ hlt'.not_ge ?_
    · exact IsInducing.subtypeVal.specializes_iff.mp hlt'.le
    · exact IsInducing.subtypeVal.specializes_iff.mpr hge
  have hdim_le : topologicalKrullDim B.toScheme ≤ topologicalKrullDim (Set.range j) := by
    have h1 : Order.krullDim B.toScheme ≤ Order.krullDim (Set.range j) :=
      Order.krullDim_le_of_strictMono (Set.rangeFactorization j) hj_mono
    have h2 : topologicalKrullDim B.toScheme = Order.krullDim B.toScheme := by
      rw [TauCeti.topologicalKrullDim_eq_iSup_coheight, Order.krullDim_eq_iSup_coheight]
    rw [h2]
    exact h1.trans (TauCeti.krullDim_le_topologicalKrullDim (Set.range j))
  have hdim_eq : topologicalKrullDim B.toScheme = (Module.finrank k B.TangentSpace : WithBot ℕ∞) :=
    B.finrank_tangentSpace_eq_dim.symm
  have hsum := (add_le_add hdim_le (le_refl (1 : WithBot ℕ∞))).trans hlt
  rw [hdim_eq] at hsum
  exact lt_irrefl _ (ENat.WithBot.add_one_le_iff.mp (by exact_mod_cast hsum))

private lemma mulByDegree_of_isAlgClosed {K : Type} [Field K] [IsAlgClosed K]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    Lib.HilbertModularForms.Geometry.Engine.MulByDegree K B := by
  intro m hm
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h ↦ hm (by simp [h])
  have : IsFinite (B.mulBy (m : ℤ)).hom.hom.hom.hom.left := isFinite_mulBy B m hm
  have : Surjective (B.mulBy (m : ℤ)).hom.hom.hom.hom.left := surjective_mulBy B m hm
  have : Etale (B.mulBy (m : ℤ)).hom.hom.hom.hom.left :=
    etale_mulBy_of_isFinite_of_surjective B m hm
  obtain ⟨N, i, hi, hiOver, _, hquad⟩ := exists_closedImmersion_proj_symm_of_abelianVariety B
  exact ⟨‹_›, ‹_›, degree_mulBy_of_closedImmersion_proj B N i m hm_pos (hquad m)⟩

/-- For any abelian variety `B` over any field `k` and any `m : ℕ` with `(m : k) ≠ 0`,
multiplication by `m` is finite and étale of degree `m ^ (2 * dim B)`. -/
theorem mulByDegree (k : Type) [Field k] (B : TauCeti.AlgebraicGeometry.AbelianVariety k) :
    Lib.HilbertModularForms.Geometry.Engine.MulByDegree k B :=
  mulByDegree_of_baseChange_algClosure B
    (mulByDegree_of_isAlgClosed (B.baseChange (AlgebraicClosure k)))

end Lib.AlgebraicGeometry.AbelianVariety
