module

public import Lib.Cohomology.Etale.Basic
public import Lib.HilbertGalois.Carayol.CarayolAdelicLatticeBase
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit

/-!
# Fixed-point tangent polynomials `New.Variety.IsTangentPoly` on Carayol Kuga–Sato `A^ν`

Provides the holomorphic fixed-point local-term interface for `Lib.Cohomology.WoodsHole`
(cf. `Lib.Shimura.IntegralModel.TowerExistence`):
* `carayol_uhp_mobius_deriv`: complex derivative of a Möbius map `z ↦ (a z + b) / (c z + d)` on `ℍ`
  equals `(a d - b c) / (c z + d)²`,
* `carayol_tangent_det_prod`: block-diagonal tangent determinant factorization
  `det (1 - t • (λ ⊕ ∏ L_i)) = (1 - t * λ) * ∏ i, det (1 - t • L_i)` on `ℂ × (Fin ν → V)`,
* `carayol_kugaSato_isTangentPoly`: from a holomorphic jet of a `(ν * 4g + 1)`-dimensional
  uniformizing Carayol Kuga–Sato family immersing along `c` with linear coincidence differential `K`,
  produces `New.Variety.IsTangentPoly (ν * carayolAbelianDim F + 1)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Polynomial
open scoped Real Matrix NumberField

namespace Lib.HilbertGalois.Carayol

section CarayolTangentPoly

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Complex derivative of a real `GL₂⁺(ℝ)` Möbius fractional linear transformation
`z ↦ (M 0 0 * z + M 0 1) / (M 1 0 * z + M 1 1)` at any point `z₀ : UpperHalfPlane`. -/
theorem carayol_uhp_mobius_deriv (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : 0 < M.det)
    (z₀ : UpperHalfPlane) :
    HasDerivAt
      (fun z : ℂ ↦ ((M 0 0 : ℂ) * z + (M 0 1 : ℂ)) / ((M 1 0 : ℂ) * z + (M 1 1 : ℂ)))
      ((M.det : ℂ) / ((M 1 0 : ℂ) * (z₀ : ℂ) + (M 1 1 : ℂ)) ^ 2)
      (z₀ : ℂ) := by
  have hden : (M 1 0 : ℂ) * (z₀ : ℂ) + (M 1 1 : ℂ) ≠ 0 := by
    intro h0
    by_cases h10 : M 1 0 = 0
    · simp only [h10, ofReal_zero, zero_mul, zero_add, ofReal_eq_zero] at h0
      rw [Matrix.det_fin_two, h10, h0] at hdet
      norm_num at hdet
    · have him : ((M 1 0 : ℂ) * (z₀ : ℂ) + (M 1 1 : ℂ)).im = 0 := by rw [h0]; rfl
      simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] at him
      exact mul_ne_zero h10 z₀.im_pos.ne' him
  have hnum : HasDerivAt (fun z : ℂ ↦ (M 0 0 : ℂ) * z + (M 0 1 : ℂ)) (M 0 0 : ℂ) (z₀ : ℂ) := by
    simpa using ((hasDerivAt_id (z₀ : ℂ)).const_mul (M 0 0 : ℂ)).add_const (M 0 1 : ℂ)
  have hden' : HasDerivAt (fun z : ℂ ↦ (M 1 0 : ℂ) * z + (M 1 1 : ℂ)) (M 1 0 : ℂ) (z₀ : ℂ) := by
    simpa using ((hasDerivAt_id (z₀ : ℂ)).const_mul (M 1 0 : ℂ)).add_const (M 1 1 : ℂ)
  convert hnum.div hden' hden using 1
  rw [Matrix.det_fin_two]
  push_cast
  ring

/-- Block-diagonal determinant factorization on the Kuga–Sato tangent space `ℂ × (Fin ν → V)`:
for a scalar `lam : ℂ` on the curve tangent line `ℂ` and linear endomorphisms `L i : End ℂ V` on
the `ν` abelian-variety fibre factors,
`(1 - t • Prod.map (lam • 1) (LinearMap.pi ...)).det = (1 - t * lam) * ∏ i, (1 - t • L i).det`. -/
theorem carayol_tangent_det_prod {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {ν : ℕ} (lam : ℂ) (L : Fin ν → Module.End ℂ V) (t : ℂ) :
    LinearMap.det
        ((1 : Module.End ℂ (ℂ × (Fin ν → V))) -
          t • LinearMap.prodMap (lam • (1 : Module.End ℂ ℂ))
            (LinearMap.pi fun i : Fin ν ↦ (L i).comp (LinearMap.proj i))) =
      (1 - t * lam) * ∏ i : Fin ν, LinearMap.det ((1 : Module.End ℂ V) - t • L i) := by
  have heq :
      (1 : Module.End ℂ (ℂ × (Fin ν → V))) -
          t • LinearMap.prodMap (lam • (1 : Module.End ℂ ℂ))
            (LinearMap.pi fun i : Fin ν ↦ (L i).comp (LinearMap.proj i)) =
        LinearMap.prodMap ((1 - t * lam) • (1 : Module.End ℂ ℂ))
          (LinearMap.pi fun i : Fin ν ↦ ((1 : Module.End ℂ V) - t • L i).comp (LinearMap.proj i)) := by
    refine LinearMap.ext fun ⟨a, v⟩ ↦ Prod.ext ?_ (funext fun i ↦ ?_)
    · simp only [LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply,
        LinearMap.prodMap_apply, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      ring
    · simp only [LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply,
        LinearMap.prodMap_apply, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        Prod.smul_snd, Prod.snd_sub, Pi.sub_apply, Pi.smul_apply]
  rw [heq, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_smul, map_one]
  simp

/-- **Carayol Kuga–Sato fixed-point `New.Variety.IsTangentPoly`** (PEL-free analogue of
`TowerExistence.lean:198–260`): given a holomorphic family `φ : U → (Spec ℂ ⟶ W)` over `R`
parametrized by the `(ν * 4g + 1)`-dimensional complex tangent space `ℂ × (Fin ν → V)` (`0 ↦ pt`)
whose composition with `c : W ⟶ Y` is a holomorphic immersion at `0` and whose composition with
`v : W ⟶ Y` agrees near `0` with `q ↦ φ (K q) ≫ c` for a linear map `K`, the polynomial `P` with
`P(t) = P(0) * det(1 - t • K)` satisfies `New.Variety.IsTangentPoly (ν * carayolAbelianDim F + 1)`. -/
theorem carayol_kugaSato_isTangentPoly {R : Type} [CommRing R] [Algebra R ℂ]
    {W Y : Over (Spec (CommRingCat.of R))} {ν : ℕ}
    (c v : W ⟶ Y) (pt : New.specOver R ℂ ⟶ W)
    (φ : ℂ × (Fin ν → carayolTangentSpace F) → (New.specOver R ℂ ⟶ W))
    (hφ0 : φ 0 = pt)
    (hhol : New.HolomorphicAt (fun q ↦ (φ q).left) 0)
    (himm : New.IsHolomorphicImmersionAt (fun q ↦ (φ q ≫ c).left) 0)
    (K : Module.End ℂ (ℂ × (Fin ν → carayolTangentSpace F)))
    (hK : ∀ᶠ q in nhds (0 : ℂ × (Fin ν → carayolTangentSpace F)),
      φ q ≫ v = φ (K q) ≫ c)
    (P : Polynomial ℂ) (hP : ∀ t : ℂ, P.eval t = P.eval 0 * LinearMap.det (1 - t • K)) :
    New.Variety.IsTangentPoly (ν * carayolAbelianDim F + 1)
      ((New.Variety.algPoints ℂ (CommRingCat.of R)).map c)
      ((New.Variety.algPoints ℂ (CommRingCat.of R)).map v)
      ⟨pt⟩ P := by
  let E := ℂ × (Fin ν → carayolTangentSpace F)
  obtain ⟨σ, hσ⟩ := hhol.exists_isJet .id
  let τ (x : E) : Spec (CommRingCat.of (TrivSqZeroExt ℂ ℂ)) ⟶ W.left :=
    New.specMap (TrivSqZeroExt.map (LinearMap.applyₗ x)).toRingHom ≫ σ
  have jet (x : E) : New.IsJet (fun q : E ↦ (φ q).left) 0 (LinearMap.applyₗ x) (τ x) :=
    fun U s hU ↦ by
      obtain ⟨hland, hval⟩ := hσ U s hU
      refine ⟨hland.comp _, ?_⟩
      dsimp only [τ]
      rw [New.PointFn.isRegularOn_ofSection s _ _ hland, hval]
      change (TrivSqZeroExt.map (LinearMap.applyₗ x)) (_ + _) = _
      simp only [map_add, TrivSqZeroExt.map_inl, TrivSqZeroExt.map_inr, LinearMap.id_apply,
        LinearMap.applyₗ_apply_apply]
      rfl
  have jet_c (x : E) : New.IsJet (fun q : E ↦ (φ q ≫ c).left) 0 (LinearMap.applyₗ x)
      (τ x ≫ c.left) :=
    (jet x).comp_hom c.left
  have jet_v (x : E) : New.IsJet (fun q : E ↦ (φ (K q) ≫ c).left) 0 (LinearMap.applyₗ x)
      (τ x ≫ v.left) :=
    ((jet x).comp_hom v.left).congr (hK.mono fun q hq ↦ congrArg Over.Hom.left hq)
  have hfin : Module.finrank ℂ E = ν * carayolAbelianDim F + 1 := by
    have hcard_inf : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
      rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank]
    have htan : Module.finrank ℂ (carayolTangentSpace F) = carayolAbelianDim F := by
      simp only [carayolTangentSpace, carayolAbelianDim, Module.finrank_pi_fintype,
        Finset.sum_const, Finset.card_univ, smul_eq_mul, Module.finrank_self, Fintype.card_fin,
        hcard_inf]
      ring
    simp only [E, Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, htan]
    omega
  refine ⟨FGModuleCat.of ℂ E,
    ⟨Over.homMk σ ((hσ.comp_base_eq fun q ↦ (φ q).w).trans (Spec.map_comp ..).symm)⟩,
    K, hfin, ?_, fun x y hxy ↦ ?_, fun x ↦ ULift.up_inj.mpr (Over.OverMorphism.ext ?_), hP⟩
  · refine congrArg ULift.up (Over.OverMorphism.ext (hσ.fst_comp.trans ?_))
    rw [hφ0]
  · have same : τ x ≫ c.left = τ y ≫ c.left := congrArg (fun p ↦ p.down.left) hxy
    refine sub_eq_zero.mp (himm.2 _ (New.isFirstOrderConst_iff.mpr fun U s hU ↦ ?_))
    have value_x := (jet_c x U s hU).2
    rw [same, (jet_c y U s hU).2] at value_x
    have hsnd := congrArg TrivSqZeroExt.snd value_x.symm
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      LinearMap.applyₗ_apply_apply] at hsnd
    rw [map_sub, sub_eq_zero]
    exact hsnd
  · let K' : E →L[ℂ] E := LinearMap.toContinuousLinearMap K
    have h0 : K' 0 = 0 := map_zero K'
    have chain : New.IsJet (fun q : E ↦ (φ (K' q) ≫ c).left) 0 (LinearMap.applyₗ x)
        (τ (K' x) ≫ c.left) :=
      (New.isJet_comp_iff (φ := fun q : E ↦ (φ q ≫ c).left) (g := K') (g' := K')
        (v₀ := 0) (v := x) K'.hasFDerivAt (by rw [h0]; exact himm.1)).mpr
        (by rw [h0]; exact jet_c (K' x))
    exact (jet_v x).unique chain

end CarayolTangentPoly

end Lib.HilbertGalois.Carayol
