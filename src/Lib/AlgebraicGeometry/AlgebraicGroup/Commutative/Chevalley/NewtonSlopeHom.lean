module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NewtonSlopeAdd
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NewtonSlopeAlg
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NewtonSlopeCase1
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NewtonSlopeCase1B
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NewtonSlopeFormal
public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NewtonSlopeSetup
import Mathlib.Tactic.Lemma

/-!
# Brion's Lemma 4.3.1 (`NewtonSlopeHom`)

Assembles `NewtonSlopeSetup`, `NewtonSlopeAlg`, `NewtonSlopeAdd`, `NewtonSlopeCase1`,
`NewtonSlopeCase1B`, and `NewtonSlopeFormal` to prove that every non-proper smooth geometrically
connected separated locally-of-finite-type quasi-compact commutative algebraic group over an
algebraically closed field contains a positive-dimensional smooth geometrically connected affine
closed subgroup.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory TauCeti
open scoped Classical TensorProduct CategoryTheory.MonObj

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

private lemma tensorLiftAlgHom_eq_tensorPairLift {K A B : Type} [Field K] [CommRing A]
    [CommRing B] [Algebra K A] [Algebra K B] (α₁ α₂ : A →ₐ[K] B) :
    tensorLiftAlgHom α₁ α₂ (fun _ _ ↦ Commute.all _ _) = tensorPairLift α₁ α₂ :=
  Algebra.TensorProduct.ext' fun a b ↦ by
    rw [tensorLiftAlgHom_tmul, tensorPairLift_tmul]

private lemma exists_finset_evLam_eq_zero {K : Type} [Field K] {H : A_Gm K} (hH : H ≠ 0) :
    ∃ S_bad : Finset Kˣ, ∀ lam : Kˣ, lam ∉ S_bad → evLam lam H ≠ 0 := by
  obtain ⟨⟨P, n, k, hk⟩, hPn⟩ :=
    IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial K)) H
  dsimp only at hPn
  have hP_ne : P ≠ 0 := fun h0 ↦ hH <| by
    have hmul : H * algebraMap (Polynomial K) (A_Gm K) n = 0 := by simpa [h0] using hPn
    have hnx : algebraMap (Polynomial K) (A_Gm K) n = (uX K : A_Gm K) ^ k := by
      rw [← hk, map_pow, uX_val]
    rw [hnx] at hmul
    have := congrArg (· * (((uX K ^ k)⁻¹ : (A_Gm K)ˣ) : A_Gm K)) hmul
    rw [mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      mul_one, zero_mul] at this
    exact this
  refine ⟨P.roots.toFinset.preimage (Units.val : Kˣ → K) (fun _ _ _ _ h ↦ Units.val_inj.mp h),
    fun lam hlam h0 ↦ ?_⟩
  have hev_comp :
      (evLam lam).comp (IsScalarTower.toAlgHom K (Polynomial K) (A_Gm K)) =
        Polynomial.aeval (lam : K) :=
    Polynomial.algHom_ext <| by
      rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, Polynomial.aeval_X, ← uX_val,
        evUnit_uX]
  have hap := congrArg (evLam lam) hPn
  rw [map_mul, h0, zero_mul] at hap
  have hP_ev : Polynomial.eval (lam : K) P = 0 := by
    change Polynomial.aeval (lam : K) P = 0
    rw [← hev_comp, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]
    exact hap.symm
  exact hlam (Finset.mem_preimage.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hP_ev)))

/-- **Brion's Lemma 4.3.1:** Every non-proper smooth geometrically connected separated
locally-of-finite-type quasi-compact commutative algebraic group over an algebraically closed field
contains a positive-dimensional smooth geometrically connected affine closed subgroup. -/
theorem exists_pos_dim_affine_closedSubgroup_of_not_isProper
    {K : Type} [Field K] [IsAlgClosed K]
    (G : Over (Spec (CommRingCat.of K))) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    [GeometricallyConnected G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    (hnp : ¬ IsProper G.hom) :
    ∃ (H : Over (Spec (CommRingCat.of K))) (_ : GrpObj H) (_ : IsCommMonObj H)
      (_ : IsAffine H.left) (_ : Smooth H.hom) (_ : GeometricallyConnected H.hom)
      (_ : LocallyOfFiniteType H.hom) (i : H ⟶ G),
      IsMonHom i ∧ IsClosedImmersion i.left ∧ 0 < topologicalKrullDim H.left := by
  obtain ⟨setup⟩ := exists_newtonSlope_setup G hnp
  let := setup.commRing_U
  let := setup.algebra_U
  have := setup.smooth_U
  have := setup.isOpenImmersion_U
  let := setup.commRing_V
  let := setup.algebra_V
  have := setup.isOpenImmersion_V
  have : Mono setup.ι_U := Over.mono_of_mono_left setup.ι_U
  rcases exists_newton_slope_dichotomy setup.h setup.hh0 setup.q setup.hq0 setup.e with
    ⟨_, hmin⟩ | ⟨r, s, hr, hs, j₀, hle, heq, hqj₀, hstrict⟩
  · let c₀ := tensorPairLift setup.γ_V setup.γ_V setup.f_diff
    have hc₀_eq : c₀ = tensorLiftAlgHom setup.γ_V setup.γ_V (fun _ _ ↦ Commute.all _ _) setup.f_diff :=
      (congrArg (· setup.f_diff) (tensorLiftAlgHom_eq_tensorPairLift setup.γ_V setup.γ_V)).symm
    have hq_eq : ∀ j : Fin setup.M, setup.q j =
        laurentCBounded K (c₀⁻¹ ^ setup.e j) * bivPair setup.γ_V (setup.num_diff j) := fun j ↦ by
      rw [setup.hq_def j, map_pow]
      rfl
    have hΦ_mul_diff : ∀ {E : Type} [Field E] [Algebra K E] (α₁ α₂ : setup.R_V →ₐ[K] LaurentSeries E)
        (hf : tensorLiftAlgHom α₁ α₂ (fun _ _ ↦ Commute.all _ _) setup.f_diff ≠ 0),
        let S_diff := IsLocalization.Away.liftAlgHom (S := Localization.Away setup.f_diff)
          setup.f_diff (IsUnit.mk0 _ hf)
        (Spec.map (CommRingCat.ofHom (S_diff.comp setup.Φ_diff).toRingHom)).asOver
            (Spec (CommRingCat.of K)) ≫ setup.ι_U =
          ((Spec.map (CommRingCat.ofHom α₁.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ setup.ι_V) *
          ((Spec.map (CommRingCat.ofHom α₂.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ setup.ι_V)⁻¹ :=
      fun α₁ α₂ hf ↦ setup.hΦ_diff α₁ α₂ _ fun z ↦ by
        rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
        exact congrArg (· z) (tensorLiftAlgHom_eq_tensorPairLift α₁ α₂)
    rcases exists_affine_closedSubgroup_or_case1b setup.ι_U setup.ε_U setup.hι_one setup.y setup.hy_gen
        setup.ι_V setup.γ_V setup.f_diff setup.num_diff setup.e setup.Φ_diff setup.hΦ_diff_y
        hΦ_mul_diff c₀ hc₀_eq setup.hf_diff setup.h setup.hh0 setup.hh_def setup.q hq_eq hmin with
      hsub1a | ⟨H_lead_X, hH_ne, hlift⟩
    · exact hsub1a
    · obtain ⟨S_bad, hS_bad⟩ := exists_finset_evLam_eq_zero hH_ne
      obtain ⟨g, F, evalPt, heval_bij, _, heval_mul, heval_rescale⟩ :=
        formalPowerSeriesGroupOfSmooth setup.ε_U setup.ι_U setup.hι_one setup.d_mul setup.hd_mul
          setup.μ_loc setup.hμ_mul
      have hcofin : ∀ lam : Kˣ, lam ∉ S_bad →
          ∃ ψ : setup.R_U →ₐ[K] PowerSeries K,
            PowerSeries.constantCoeff.comp ψ.toRingHom = setup.ε_U.toRingHom ∧
            (Spec.map (CommRingCat.ofHom ((HahnSeries.ofPowerSeries ℤ K).comp ψ.toRingHom))).asOver
                (Spec (CommRingCat.of K)) ≫ setup.ι_U =
              ((Spec.map (CommRingCat.ofHom (scaleLaurentSeries lam).toRingHom)).asOver
                (Spec (CommRingCat.of K)) ≫ setup.γ) * setup.γ⁻¹ := by
        intro lam hlam
        obtain ⟨ψ_lam, hψ_c, hψ_eq⟩ := hlift lam (hS_bad lam hlam)
        refine ⟨ψ_lam, hψ_c, ?_⟩
        rw [setup.hγ_V] at hψ_eq
        exact hψ_eq
      obtain ⟨g_ext, hg_ext⟩ := exists_powerSeries_extension_of_cofinite_cocycle setup.ε_U setup.ι_U
        setup.γ g F evalPt heval_bij heval_mul heval_rescale S_bad hcofin
      exact absurd ⟨g_ext, by rw [← hg_ext]; congr 1⟩ setup.hγ_nonext
  · obtain ⟨φbar, hmon, hnt⟩ := exists_ga_hom_of_newtonSlopeCase2 setup.ι_U setup.y setup.hy_gen
      setup.γ setup.h setup.hh0 setup.q setup.hq0 setup.e setup.Φ_loc setup.hΦ_y setup.hΦ_mul
      hr hs hle heq hqj₀ hstrict
    exact exists_affine_closedSubgroup_of_ga_hom φbar hnt

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
