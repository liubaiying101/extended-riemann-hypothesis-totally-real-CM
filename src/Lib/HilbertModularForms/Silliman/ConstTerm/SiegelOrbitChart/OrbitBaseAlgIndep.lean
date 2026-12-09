module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpCore
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.OrbitBaseAlgIndepAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.OrbitBaseChartGen
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.QSeriesAlgIndep
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.UncondDimBoundAux
public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupAlgDep
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.SplitCuspShift
import Lib.HilbertModularForms.Silliman.Rationality.RatioStabilizer
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Tactic.Choose
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Orbit Base Algebraic-Independence Bound (`OrbitBaseAlgIndep`)

Proves `card_le_of_algIndep_orbitBaseChart`: any `M.KGlob`-algebraically independent subset of
the generators `chZ.s` on `orbitBaseScheme M 𝔫 c₀` has cardinality `≤ [F : ℚ]`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain Limits MvPolynomial
  NumberField NumberField.InfinitePlace TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  New New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section OrbitBaseAlgIndep

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Any `M.KGlob`-algebraically independent subset of the affine generators `chZ.s` on
`orbitBaseScheme M 𝔫 c₀` has cardinality `≤ [F : ℚ]`. -/
theorem card_le_of_algIndep_orbitBaseChart (hg : 2 ≤ Module.finrank ℚ F)
    (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (j₀ : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    (cp : OrbitCuspParams M 𝔫 c₀ (orbitElem M 𝔫 c₀ j₀.1 j₀.2)⁻¹)
    (core : OrbitK1QExpCoreData M 𝔫 c₀ cp) (chZ : OrbitBaseChartGenData M 𝔫 c₀ core.ch.τ₀)
    (s : Finset (Σ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, OrbitBaseFactorType M 𝔫 c₀ j.2)) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI : Nonempty chZ.W_Z :=
      ⟨⟨((orbitBaseClosure M 𝔫 c₀).point core.ch.τ₀).left specCPt, chZ.hW_Z_pt trivial⟩⟩
    letI : Algebra M.KGlob (orbitBaseScheme M 𝔫 c₀).functionField :=
      (orbitBaseConstHom M 𝔫 c₀).toAlgebra
    AlgebraicIndependent M.KGlob (fun t : s ↦
      ((orbitBaseScheme M 𝔫 c₀).germToFunctionField chZ.W_Z).hom (chZ.s t.1)) →
      s.card ≤ Module.finrank ℚ F := by
  let _ : IsDomain M.OGlob := M.isDomain_OGlob
  let _ : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let _ : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let _ : Algebra M.KGlob (orbitBaseScheme M 𝔫 c₀).functionField :=
    (orbitBaseConstHom M 𝔫 c₀).toAlgebra
  have _ : IsDominant (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left :=
    isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
  let g_std := (orbitElem M 𝔫 c₀ j₀.1 j₀.2)⁻¹
  have hg_std : g_std ∈ GL2Plus F := inv_mem (orbitElem_mem_GL2Plus M 𝔫 c₀ j₀.1 j₀.2)
  let τ₀ := core.ch.τ₀
  let τ₁ : HilbertHalfSpace F := g_std⁻¹ • τ₀
  have hgτ₁ : g_std • τ₁ = τ₀ := by dsimp only [τ₁]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
  intro hind_s
  let _ : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let K_D := CyclotomicField cp.D ℚ
  let _ : IsDomain (FormalQSeries F cp.M_big K_D) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let e_s : s ≃ Fin s.card := Finset.equivFin s
  let _ : Algebra M.KGlob K_D := (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
  let _ : Algebra M.KGlob (FormalQSeries F cp.M_big K_D) :=
    (FormalQSeries.constHom.comp (kGlobToBigCyc M 𝔫 cp.D cp.hD_div)).toAlgebra
  have _ : IsScalarTower M.KGlob K_D (FormalQSeries F cp.M_big K_D) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower M.KGlob K_D (FractionRing (FormalQSeries F cp.M_big K_D)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let Φ₁ : (orbitBaseScheme M 𝔫 c₀).functionField →ₐ[M.KGlob]
      FractionRing (FormalQSeries F cp.M_big K_D) :=
    { toRingHom := core.qExp.comp (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left).hom
      commutes' := fun k ↦ by
        change core.qExp ((dominantFunctionFieldMap _).hom (orbitBaseConstHom M 𝔫 c₀ k)) = _
        rw [← RingHom.comp_apply (dominantFunctionFieldMap _).hom,
          orbitK1ToBase_comp_constHom, core.hqExp_const]
        rfl }
  let _ : Nonempty chZ.W_Z :=
    ⟨⟨((orbitBaseClosure M 𝔫 c₀).point τ₀).left specCPt, chZ.hW_Z_pt trivial⟩⟩
  let _ : Nonempty core.ch.W_K1 :=
    ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ₀).left specCPt, core.ch.hW_K1_pt trivial⟩⟩
  let A_K1 := Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), core.ch.W_K1)
  let K_K1 := (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField
  let _ : Algebra A_K1 K_K1 :=
    ((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField core.ch.W_K1).hom.toAlgebra
  have _ : IsFractionRing A_K1 K_K1 :=
    functionField_isFractionRing_of_isAffineOpen _ core.ch.W_K1 core.ch.hW_K1_aff
  have hfrac (t : Fin s.card) : ∃ num den : A_K1, den ≠ 0 ∧
      ((dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left).hom
        (((orbitBaseScheme M 𝔫 c₀).germToFunctionField chZ.W_Z).hom (chZ.s (e_s.symm t).1))) =
        ((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField core.ch.W_K1).hom num /
          ((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField core.ch.W_K1).hom den := by
    obtain ⟨num, den, hden, heq⟩ := IsFractionRing.div_surjective (A := A_K1)
      ((dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left).hom
        (((orbitBaseScheme M 𝔫 c₀).germToFunctionField chZ.W_Z).hom (chZ.s (e_s.symm t).1)))
    exact ⟨num, den, nonZeroDivisors.ne_zero hden, heq.symm⟩
  choose num_k1 den_k1 hden_k1_ne hfrac_eq using hfrac
  choose N_a D_a hDa_ne _ _ hqa fNa fDa hNa_c hDa_c ha_ev using fun t : Fin s.card ↦ core.hqExp_eval_W (num_k1 t)
  choose N_b D_b hDb_ne _ _ hqb fNb fDb hNb_c hDb_c hb_ev using fun t : Fin s.card ↦ core.hqExp_eval_W (den_k1 t)
  let N_q (t : Fin s.card) := N_a t * D_b t
  let D_q (t : Fin s.card) := D_a t * N_b t
  have hNb_ne (t : Fin s.card) : N_b t ≠ 0 := fun h0 ↦ by
    have hqb0 : core.qExp (((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField core.ch.W_K1).hom
        (den_k1 t)) = 0 := by rw [hqb t, h0, map_zero, zero_div]
    exact hden_k1_ne t ((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField_injective core.ch.W_K1
      ((core.qExp.injective (hqb0.trans (map_zero core.qExp).symm)).trans (map_zero _).symm))
  have hDq_ne (t : Fin s.card) : D_q t ≠ 0 := mul_ne_zero (hDa_ne t) (hNb_ne t)
  have hΦ₁_eq (t : Fin s.card) : Φ₁ (((orbitBaseScheme M 𝔫 c₀).germToFunctionField chZ.W_Z).hom
      (chZ.s (e_s.symm t).1)) = algebraMap _ _ (N_q t) / algebraMap _ _ (D_q t) := by
    change core.qExp _ = _; rw [hfrac_eq t, map_div₀]
    change core.qExp (((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField core.ch.W_K1).hom (num_k1 t)) /
      core.qExp (((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField core.ch.W_K1).hom (den_k1 t)) = _
    rw [hqa t, hqb t, div_div_div_eq, map_mul, map_mul]
  let ιℂ : K_D →+* ℂ := bigCycToComplex M 𝔫 cp.D cp.hD_div
  have _ : CharZero M.OGlob := M.charZero_OGlob
  have _ : CharZero M.KGlob := IsFractionRing.charZero M.OGlob
  have _ : Algebra.IsAlgebraic M.KGlob K_D := ⟨fun x ↦ by
    obtain ⟨P, hP0, hPa⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (A := K_D) x
    refine ⟨P.map (Rat.castHom M.KGlob), Polynomial.map_ne_zero hP0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    rw [show (algebraMap M.KGlob K_D).comp (Rat.castHom M.KGlob) = algebraMap ℚ K_D from
      RingHom.ext fun q ↦ by simp]
    exact hPa⟩
  have hind_M : AlgebraicIndependent M.KGlob (fun t : Fin s.card ↦
      algebraMap (FormalQSeries F cp.M_big K_D) (FractionRing (FormalQSeries F cp.M_big K_D)) (N_q t) /
        algebraMap (FormalQSeries F cp.M_big K_D) (FractionRing (FormalQSeries F cp.M_big K_D)) (D_q t)) := by
    have heq_f : (fun t : Fin s.card ↦
          algebraMap (FormalQSeries F cp.M_big K_D) (FractionRing (FormalQSeries F cp.M_big K_D)) (N_q t) /
            algebraMap (FormalQSeries F cp.M_big K_D) (FractionRing (FormalQSeries F cp.M_big K_D)) (D_q t)) =
        fun t ↦ Φ₁ (((orbitBaseScheme M 𝔫 c₀).germToFunctionField chZ.W_Z).hom
          (chZ.s (e_s.symm t).1)) := funext fun t ↦ (hΦ₁_eq t).symm
    rw [heq_f, algebraicIndependent_iff_injective_aeval]
    intro Q₁ Q₂ hQ
    apply (algebraicIndependent_iff_injective_aeval.mp (hind_s.comp e_s.symm e_s.symm.injective))
    apply Φ₁.toRingHom.injective
    have hcomp (R : MvPolynomial (Fin s.card) M.KGlob) :
        Φ₁ (MvPolynomial.aeval (fun x ↦ ((orbitBaseScheme M 𝔫 c₀).germToFunctionField chZ.W_Z).hom
            (chZ.s (e_s.symm x).1)) R) =
          MvPolynomial.aeval (fun t ↦ Φ₁ (((orbitBaseScheme M 𝔫 c₀).germToFunctionField chZ.W_Z).hom
            (chZ.s (e_s.symm t).1))) R := by
      induction R using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp => simp [map_mul, hp]
    change MvPolynomial.aeval _ Q₁ = MvPolynomial.aeval _ Q₂ at hQ
    rwa [← hcomp Q₁, ← hcomp Q₂] at hQ
  have hind_ℂ := algIndep_mapFormalQSeries_of_algIndep ιℂ N_q D_q hDq_ne
    (hind_M.extendScalars (S := K_D))
  let N_ℂ (t : Fin s.card) := TateCuspData.mapFormalQSeries ιℂ (N_q t)
  let D_ℂ (t : Fin s.card) := TateCuspData.mapFormalQSeries ιℂ (D_q t)
  have hD_ℂ (t : Fin s.card) : D_ℂ t ≠ 0 := fun h0 ↦ hDq_ne t <|
    FormalQSeries.ext (funext fun ν ↦ ιℂ.injective
      ((congrArg (fun q : FormalQSeries F cp.M_big ℂ ↦ q.coeff ν) h0).trans (map_zero ιℂ).symm))
  have hW_ev : ∀ᶠ z in 𝓝 (fun w ↦ (τ₁ w : ℂ)),
      let τ := fun w ↦ UpperHalfPlane.ofComplex (z w)
      LandsIn ((orbitBaseClosure M 𝔫 c₀).point (g_std • τ)).left chZ.W_Z ∧
      LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g_std • τ)).left core.ch.W_K1 ∧
      ∀ t : Fin s.card, ofSection (den_k1 t) (.of ℂ)
        ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g_std • τ)).left ≠ 0 := by
    have hZ_l : LandsIn ((orbitBaseClosure M 𝔫 c₀).point (g_std • τ₁)).left chZ.W_Z := by
      rw [hgτ₁]; exact chZ.hW_Z_pt
    have hK_l : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g_std • τ₁)).left core.ch.W_K1 := by
      rw [hgτ₁]; exact core.ch.hW_K1_pt
    have h_ev_den (t : Fin s.card) := holomorphic_den_ne_nhd M 𝔫 c₀ hg_std cp core hgτ₁ (hden_k1_ne t)
    rw [← Filter.eventually_all] at h_ev_den
    exact (landsIn_orbitBaseChart_nhd M 𝔫 c₀ hg_std chZ hZ_l).and ((core.hW_nhd_g τ₁ hK_l).and h_ev_den)
  let Γ_θ := Subgroup.comap (MulAut.conj g_std).toMonoidHom (yOrbThetaGamma M 𝔫 c₀)
  obtain ⟨M_cong, hcong⟩ := exists_principalLevel_le_conj_yOrbThetaGamma M 𝔫 c₀ hg_std
  have hgrowth : HasSubpolyGrowth Γ_θ :=
    hasSubpolyGrowth_of_principalLevel P (fun _ hγ ↦ gl2Plus_conj_iff.mp
      ((yOrbThetaGamma_le_GL2Plus M 𝔫 c₀) hγ)) M_cong hcong
  let _ : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  let D_form := orbitProdAugDenForm M 𝔫 c₀ hg_std chZ.t₀
  let N_form (t : Fin s.card) :=
    orbitProdAugNumForm M 𝔫 c₀ hg_std chZ.t₀ (e_s.symm t).1.1 (e_s.symm t).1.2
  have hD_form_ne : D_form ≠ 0 := fun h0 ↦ by
    have hz := congrArg (fun f : HolomorphicHalfSpaceRing F ↦ f.1 τ₁) h0
    change ((holomorphicHalfSpaceSubalgebra F).val
      (∏ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, orbitFactorAugForm M 𝔫 c₀ hg_std j (chZ.t₀ j))) τ₁ = 0 at hz
    rw [map_prod, Finset.prod_apply, Finset.prod_eq_zero_iff] at hz
    obtain ⟨j, _, hj0⟩ := hz
    change (orbitFactorAugForm M 𝔫 c₀ hg_std j (chZ.t₀ j)).1 τ₁ = 0 at hj0
    rw [orbitFactorAugForm_apply, gl2_mul_smul, hgτ₁] at hj0
    exact (chZ.hs_eval τ₀ chZ.hW_Z_pt j (chZ.t₀ j)).1
      ((mul_eq_zero.mp hj0).resolve_left (automorphyFactor_ne_zero_of_gl _ _ _))
  have hind_H : AlgebraicIndependent ℂ (fun t : Fin s.card ↦
      algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) (N_form t) /
      algebraMap (HolomorphicHalfSpaceRing F) _ D_form) := by
    rw [algebraicIndependent_iff_injective_aeval]
    refine (RingHom.injective_iff_ker_eq_bot _).mpr <| (RingHom.ker_eq_bot_iff_eq_zero _).mpr fun Q hQ ↦ ?_
    have hQ0 : (MvPolynomial.aeval (R := ℂ) (fun t : Fin s.card ↦
        algebraMap _ (FractionRing (FormalQSeries F cp.M_big ℂ)) (N_ℂ t) /
        algebraMap _ _ (D_ℂ t)) Q) = 0 := by
      have hsec_eq (t : Fin s.card) := orbitBase_sec_eq_of_frac M 𝔫 c₀ cp core chZ
        (e_s.symm t).1 (num_k1 t) (den_k1 t) (hden_k1_ne t) (hfrac_eq t)
      let S_eval := homogEval (FormalQSeries.constHom.comp (RingHom.id ℂ)) Q.totalDegree
        (∏ t : Fin s.card, D_ℂ t) (fun t ↦ N_ℂ t * ∏ u ∈ Finset.univ.erase t, D_ℂ u) Q
      have hDc (t : Fin s.card) : IsConvergentQSeries (D_ℂ t) (fun τ ↦ fDa t τ * fNb t τ) := by
        change IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ (D_a t * N_b t)) _
        rw [map_mul]; exact hasSum_formalQSeries_mul (hDa_c t) (hNb_c t)
      have hNc (t : Fin s.card) : IsConvergentQSeries (N_ℂ t) (fun τ ↦ fNa t τ * fDb t τ) := by
        change IsConvergentQSeries (TateCuspData.mapFormalQSeries ιℂ (N_a t * D_b t)) _
        rw [map_mul]; exact hasSum_formalQSeries_mul (hNa_c t) (hDb_c t)
      have hD_prod_c : IsConvergentQSeries (∏ t : Fin s.card, D_ℂ t)
          (fun τ ↦ ∏ t : Fin s.card, fDa t τ * fNb t τ) :=
        isConvergentQSeries_finset_prod Finset.univ fun t _ ↦ hDc t
      have hN_prod_c (t : Fin s.card) :
          IsConvergentQSeries (N_ℂ t * ∏ u ∈ Finset.univ.erase t, D_ℂ u)
            (fun τ ↦ (fNa t τ * fDb t τ) * ∏ u ∈ Finset.univ.erase t, (fDa u τ * fNb u τ)) :=
        hasSum_formalQSeries_mul (hNc t) (isConvergentQSeries_finset_prod (Finset.univ.erase t) fun u _ ↦ hDc u)
      have hconv_S := isConvergentQSeries_homogEval (RingHom.id ℂ) Q.totalDegree hD_prod_c hN_prod_c Q
      let H_eval : HolomorphicHalfSpaceRing F :=
        homogEval (algebraMap ℂ (HolomorphicHalfSpaceRing F)) Q.totalDegree D_form N_form Q
      have hH_zero : H_eval = 0 := by
        apply IsFractionRing.injective (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
        rw [map_zero, map_homogEval]
        have hDf_ne : algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) D_form ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD_form_ne
        rw [homogEval_eq_pow_mul_eval₂ _ hDf_ne _ le_rfl]
        have hcomp_C : (algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))).comp
            (algebraMap ℂ (HolomorphicHalfSpaceRing F)) = algebraMap ℂ _ := rfl
        rw [hcomp_C]
        change (algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))) D_form ^
            Q.totalDegree * MvPolynomial.aeval (fun t ↦ algebraMap (HolomorphicHalfSpaceRing F) _ (N_form t) /
            algebraMap (HolomorphicHalfSpaceRing F) _ D_form) Q = 0
        rw [hQ, mul_zero]
      have hev_0 : ∀ᶠ z in 𝓝 (fun w ↦ (τ₁ w : ℂ)),
          homogEval (RingHom.id ℂ) Q.totalDegree
            (∏ t : Fin s.card, fDa t (fun w ↦ UpperHalfPlane.ofComplex (z w)) *
              fNb t (fun w ↦ UpperHalfPlane.ofComplex (z w)))
            (fun t ↦ (fNa t (fun w ↦ UpperHalfPlane.ofComplex (z w)) *
                fDb t (fun w ↦ UpperHalfPlane.ofComplex (z w))) *
              ∏ u ∈ Finset.univ.erase t, (fDa u (fun w ↦ UpperHalfPlane.ofComplex (z w)) *
                fNb u (fun w ↦ UpperHalfPlane.ofComplex (z w)))) Q = 0 := by
        filter_upwards [hW_ev] with z ⟨hzZ, hzK, hzd⟩
        let τ := fun w ↦ UpperHalfPlane.ofComplex (z w)
        have hzD : D_form.1 τ ≠ 0 := by
          change ((holomorphicHalfSpaceSubalgebra F).val
            (∏ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, orbitFactorAugForm M 𝔫 c₀ hg_std j (chZ.t₀ j))) τ ≠ 0
          rw [map_prod, Finset.prod_apply]
          refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
          change (orbitFactorAugForm M 𝔫 c₀ hg_std j (chZ.t₀ j)).1 τ ≠ 0
          rw [orbitFactorAugForm_apply, gl2_mul_smul]
          exact mul_ne_zero (automorphyFactor_ne_zero_of_gl _ _ _)
            (chZ.hs_eval (g_std • τ) hzZ j (chZ.t₀ j)).1
        have hda (t) : fDa t τ ≠ 0 := (ha_ev t τ hzK).1
        have hdb (t) : fDb t τ ≠ 0 := (hb_ev t τ hzK).1
        have hnb (t) : fNb t τ ≠ 0 := by rw [(hb_ev t τ hzK).2]; exact mul_ne_zero (hdb t) (hzd t)
        have hprod_ne : (∏ t : Fin s.card, fDa t τ * fNb t τ) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun t _ ↦ mul_ne_zero (hda t) (hnb t)
        rw [homogEval_eq_pow_mul_eval₂ (RingHom.id ℂ) hprod_ne _ le_rfl]
        have hratio (t : Fin s.card) :
            ((fNa t τ * fDb t τ) * ∏ u ∈ Finset.univ.erase t, (fDa u τ * fNb u τ)) /
              (∏ u : Fin s.card, fDa u τ * fNb u τ) = (N_form t).1 τ / D_form.1 τ := by
          have hfac : (∏ u : Fin s.card, fDa u τ * fNb u τ) =
              (fDa t τ * fNb t τ) * ∏ u ∈ Finset.univ.erase t, (fDa u τ * fNb u τ) :=
            (Finset.mul_prod_erase Finset.univ (fun u ↦ fDa u τ * fNb u τ) (Finset.mem_univ t)).symm
          have her_ne : (∏ u ∈ Finset.univ.erase t, (fDa u τ * fNb u τ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun u _ ↦ mul_ne_zero (hda u) (hnb u)
          have hev_sec := orbitBase_eval_eq_of_sec_eq M 𝔫 c₀ cp core chZ (e_s.symm t).1
            (num_k1 t) (den_k1 t) (hsec_eq t) τ hzK hzZ
          set d_k1 := ofSection (den_k1 t) (.of ℂ)
            ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g_std • τ)).left
          set s_z := ofSection (chZ.s (e_s.symm t).1) (.of ℂ)
            ((orbitBaseClosure M 𝔫 c₀).point (g_std • τ)).left
          rw [orbitProdAugNumForm_div_denForm M 𝔫 c₀ hg_std chZ.t₀ (e_s.symm t).1.1 (e_s.symm t).1.2 hzD,
            gl2_mul_smul, ← (chZ.hs_eval (g_std • τ) hzZ _ _).2, hfac, (ha_ev t τ hzK).2, (hb_ev t τ hzK).2, hev_sec]
          rw [show (fDa t τ * (d_k1 * s_z)) * fDb t τ *
                ∏ u ∈ Finset.univ.erase t, fDa u τ * fNb u τ =
              (fDa t τ * (fDb t τ * d_k1) * ∏ u ∈ Finset.univ.erase t, fDa u τ * fNb u τ) * s_z by ring]
          exact mul_div_cancel_left₀ _ (mul_ne_zero (mul_ne_zero (hda t) (mul_ne_zero (hdb t) (hzd t))) her_ne)
        have hev_rat : MvPolynomial.eval₂ (RingHom.id ℂ) (fun t ↦ (N_form t).1 τ / D_form.1 τ) Q = 0 := by
          let evτ : HolomorphicHalfSpaceRing F →+* ℂ :=
            { toFun := fun f ↦ f.1 τ, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
              map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
          have hevC : evτ.comp (algebraMap ℂ (HolomorphicHalfSpaceRing F)) = RingHom.id ℂ := rfl
          have hτ0 : evτ H_eval = 0 := by rw [hH_zero, map_zero]
          dsimp only [H_eval] at hτ0
          rw [map_homogEval, hevC] at hτ0
          change homogEval (RingHom.id ℂ) Q.totalDegree (D_form.1 τ) (fun g ↦ (N_form g).1 τ) Q = 0 at hτ0
          rw [homogEval_eq_pow_mul_eval₂ (RingHom.id ℂ) hzD _ le_rfl] at hτ0
          exact (mul_eq_zero.mp hτ0).resolve_left (pow_ne_zero _ hzD)
        rw [show (fun t ↦ ((fNa t τ * fDb t τ) * ∏ u ∈ Finset.univ.erase t, (fDa u τ * fNb u τ)) /
            (∏ u : Fin s.card, fDa u τ * fNb u τ)) = fun t ↦ (N_form t).1 τ / D_form.1 τ from funext hratio,
          hev_rat, mul_zero]
      have hmap_S : TateCuspData.mapFormalQSeries (RingHom.id ℂ) S_eval = S_eval :=
        FormalQSeries.ext (funext fun _ ↦ rfl)
      have hconv_S' : IsConvergentQSeries (TateCuspData.mapFormalQSeries (RingHom.id ℂ) S_eval)
          (fun τ ↦ homogEval (RingHom.id ℂ) Q.totalDegree (∏ t : Fin s.card, fDa t τ * fNb t τ)
            (fun t ↦ (fNa t τ * fDb t τ) * ∏ u ∈ Finset.univ.erase t, (fDa u τ * fNb u τ)) Q) := by
        rw [hmap_S]; exact hconv_S
      have hS0 : S_eval = 0 := formalQSeries_eq_zero_of_isConvergentQSeries_nhd (RingHom.id ℂ).injective
        hconv_S' hev_0
      let K_Q := FractionRing (FormalQSeries F cp.M_big ℂ)
      let ιQ : FormalQSeries F cp.M_big ℂ →+* K_Q := algebraMap (FormalQSeries F cp.M_big ℂ) K_Q
      have hS_alg := congrArg ιQ hS0
      rw [map_homogEval, map_zero] at hS_alg
      have hD_prod_ne : ιQ (∏ t : Fin s.card, D_ℂ t) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
          (Finset.prod_ne_zero_iff.mpr fun t _ ↦ hD_ℂ t)
      rw [homogEval_eq_pow_mul_eval₂ _ hD_prod_ne _ le_rfl] at hS_alg
      have hrat_S (t : Fin s.card) :
          ιQ (N_ℂ t * ∏ u ∈ Finset.univ.erase t, D_ℂ u) / ιQ (∏ u : Fin s.card, D_ℂ u) =
          ιQ (N_ℂ t) / ιQ (D_ℂ t) := by
        have hfac := (Finset.mul_prod_erase Finset.univ (fun u ↦ D_ℂ u) (Finset.mem_univ t)).symm
        have her : ιQ (∏ u ∈ Finset.univ.erase t, D_ℂ u) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
            (Finset.prod_ne_zero_iff.mpr fun u _ ↦ hD_ℂ u)
        rw [hfac, map_mul, map_mul, mul_div_mul_right _ _ her]
      have hS_eq : ιQ.comp (FormalQSeries.constHom.comp (RingHom.id ℂ)) = algebraMap ℂ K_Q :=
        RingHom.ext fun _ ↦ rfl
      have hrat_fun : (fun t : Fin s.card ↦
            ιQ (N_ℂ t * ∏ u ∈ Finset.univ.erase t, D_ℂ u) / ιQ (∏ u : Fin s.card, D_ℂ u)) =
          fun t : Fin s.card ↦ ιQ (N_ℂ t) / ιQ (D_ℂ t) := funext hrat_S
      rw [hrat_fun, hS_eq] at hS_alg
      exact (mul_eq_zero.mp hS_alg).resolve_left (pow_ne_zero _ hD_prod_ne)
    exact ((algebraicIndependent_iff_injective_aeval.mp hind_ℂ) (hQ0.trans (map_zero _).symm))
  have hmem := orbitProdAugForm_mem hg M 𝔫 c₀ hg_std (Γ := Γ_θ) le_rfl chZ.t₀
  have hc := card_le_of_algIndep_classicalSubgroup hgrowth (orbitProdAugWeight_pos M 𝔫 c₀)
    D_form (hmem (1, 1) (chZ.t₀ (1, 1))).1 hD_form_ne
    N_form (fun t ↦ (hmem (e_s.symm t).1.1 (e_s.symm t).1.2).2)
    (algebraicIndependent_iff_injective_aeval.mp hind_H)
  simpa only [card_infinitePlace_eq_finrank] using hc

end OrbitBaseAlgIndep

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
