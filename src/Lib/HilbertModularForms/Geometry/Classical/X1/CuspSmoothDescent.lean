module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic
public import TauCeti.RingTheory.StrictHenselization.Algebra
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.StrictHenselization
import TauCeti.RingTheory.Smooth.IntegralClosure
import TauCeti.RingTheory.StrictHenselization.IndEtale

/-!
# Integral Closure Base Change and Smoothness Descent Around Cusps

Proves that `IsIntegralClosure B R Sf` commutes with base change along `StrictHenselization.algebra R Ω`,
and descends smoothness over `O` around a maximal ideal `𝔭` from a finite product of smooth
standard tame covers over `StrictHenselization.algebra R Ω`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits Polynomial TauCeti
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Classical.X1

/-- Base change of an integral closure `B` of `R` in `Sf` to `StrictHenselization.algebra R Ω`
is the integral closure of `StrictHenselization.algebra R Ω` in `StrictHenselization.algebra R Ω ⊗[R] Sf`. -/
lemma isIntegralClosure_strictHenselization_tensor {R Ω Sf B : Type}
    [CommRing R] [Field Ω] [Algebra R Ω] [CommRing Sf] [Algebra R Sf]
    [CommRing B] [Algebra R B] [Algebra B Sf] [IsScalarTower R B Sf]
    [IsIntegralClosure B R Sf]
    [Algebra (StrictHenselization.algebra R Ω ⊗[R] B) (StrictHenselization.algebra R Ω ⊗[R] Sf)]
    [IsScalarTower (StrictHenselization.algebra R Ω)
      (StrictHenselization.algebra R Ω ⊗[R] B) (StrictHenselization.algebra R Ω ⊗[R] Sf)]
    (hcompat : ∀ (d : StrictHenselization.algebra R Ω) (b : B),
      algebraMap (StrictHenselization.algebra R Ω ⊗[R] B)
        (StrictHenselization.algebra R Ω ⊗[R] Sf) (d ⊗ₜ[R] b) =
        d ⊗ₜ[R] algebraMap B Sf b) :
    IsIntegralClosure (StrictHenselization.algebra R Ω ⊗[R] B)
      (StrictHenselization.algebra R Ω) (StrictHenselization.algebra R Ω ⊗[R] Sf) := by
  let D : Type := StrictHenselization.algebra R Ω
  let ι_map : D ⊗[R] B →ₐ[D] D ⊗[R] Sf :=
    Algebra.TensorProduct.lTensor D (IsScalarTower.toAlgHom R B Sf)
  have hι_eq : algebraMap (D ⊗[R] B) (D ⊗[R] Sf) = ι_map.toRingHom := by
    apply RingHom.ext; intro x; induction x with
    | tmul d b => rw [hcompat d b]; rfl
    | add _ _ hx hy => simp only [map_add]; rw [hx, hy]
  have hlin_eq (x : D ⊗[R] B) : LinearMap.lTensor D (IsScalarTower.toAlgHom R B Sf).toLinearMap x = ι_map x := rfl
  have hinj : Function.Injective (algebraMap (D ⊗[R] B) (D ⊗[R] Sf)) := by
    rw [hι_eq]
    have hBS : Function.Injective (IsScalarTower.toAlgHom R B Sf) :=
      IsIntegralClosure.algebraMap_injective B R Sf
    have hinj_lin := Module.Flat.lTensor_preserves_injective_linearMap (M := D)
      (IsScalarTower.toAlgHom R B Sf).toLinearMap hBS
    intro x y hxy; apply hinj_lin; rw [hlin_eq, hlin_eq]; exact hxy
  have _ : Algebra.IsIntegral R B := ⟨IsIntegralClosure.isIntegral R Sf⟩
  have _ : IsIntegrallyClosedIn B Sf := (isIntegrallyClosedIn_iff).mpr
    ⟨IsIntegralClosure.algebraMap_injective B R Sf, fun {x} hx ↦
      (IsIntegralClosure.isIntegral_iff (A := B) (R := R)).mp (isIntegral_trans (R := R) x hx)⟩
  refine ⟨hinj, fun {z} ↦ ⟨fun hz ↦ ?_, ?_⟩⟩
  · have : IsFiltered (SmallModel.{0} (StrictHenselization.Neighbourhood R Ω)) :=
      IsFiltered.of_equivalence (equivSmallModel.{0} (StrictHenselization.Neighbourhood R Ω))
    let G := StrictHenselization.diagram R Ω
    let F := CommAlgCat.extendScalars R Sf
    let c₀ := (colimit.cocone G).extend (StrictHenselization.algebraIsoColimitDiagram R Ω).inv
    have hc₀ : IsColimit c₀ := (colimit.isColimit G).extendIso _
    let c := F.mapCocone c₀
    have hc : IsColimit c := isColimitOfPreserves F hc₀
    let σ_D : D ⊗[R] Sf ≃ₐ[R] Sf ⊗[R] D := Algebra.TensorProduct.comm R D Sf
    obtain ⟨j₀, z₀, hz₀⟩ := Concrete.isColimit_exists_rep (G ⋙ F) hc (σ_D z)
    obtain ⟨p, hp_monic, hp_eval⟩ := hz
    obtain ⟨j₁, c₀_elt, hc₀_elt⟩ := Concrete.isColimit_exists_rep_fin G hc₀ (fun i : Fin p.natDegree ↦ p.coeff i)
    let m := IsFiltered.max j₀ j₁
    let f₀ : j₀ ⟶ m := IsFiltered.leftToMax j₀ j₁
    let f₁ : j₁ ⟶ m := IsFiltered.rightToMax j₀ j₁
    by_cases hd0 : p.natDegree = 0
    · have hp1 : p = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, ← hd0, hp_monic.coeff_natDegree, map_one]
      have h1 : (1 : D ⊗[R] Sf) = 0 := by simpa [hp1] using hp_eval
      exact ⟨0, by rw [map_zero, ← mul_one z, h1, mul_zero]⟩
    · have hd_pos : 0 < p.natDegree := Nat.pos_of_ne_zero hd0
      let Em := G.obj m
      let zm : Sf ⊗[R] Em := ((G ⋙ F).map f₀).hom z₀
      let cm (i : Fin p.natDegree) : Em := (G.map f₁).hom (c₀_elt i)
      let pm : Em[X] := Polynomial.X ^ p.natDegree +
        ∑ i : Fin p.natDegree, Polynomial.C (cm i) * Polynomial.X ^ (i : ℕ)
      have hpm_deg : (∑ i : Fin p.natDegree, Polynomial.C (cm i) * Polynomial.X ^ (i : ℕ)).degree <
          (p.natDegree : WithBot ℕ) := by
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        refine Finset.sup_lt_iff (WithBot.bot_lt_coe p.natDegree) |>.mpr fun i _ ↦ ?_
        exact (Polynomial.degree_C_mul_X_pow_le (i : ℕ) (cm i)).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)
      have hpm_monic : pm.Monic := Polynomial.monic_X_pow_add hpm_deg
      have hpm_map : pm.map (c₀.ι.app m).hom.toRingHom = p := by
        ext n
        simp only [pm, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.coeff_add, Polynomial.coeff_X_pow]
        rw [← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        by_cases hn : n < p.natDegree
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hn.ne h)), zero_add, Finset.sum_eq_single ⟨n, hn⟩]
          · have hcomp := congrArg (fun φ : G.obj j₁ →ₐ[R] D ↦ φ (c₀_elt ⟨n, hn⟩))
              (congrArg CommAlgCat.Hom.hom (c₀.w f₁))
            simpa [cm] using hcomp.trans (hc₀_elt ⟨n, hn⟩)
          · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hj (Fin.ext h.symm))
          · intro h; exact absurd (Finset.mem_univ (⟨n, hn⟩ : Fin p.natDegree)) h
        · have hge : p.natDegree ≤ n := le_of_not_gt hn
          have hsum0 : (∑ x : Fin p.natDegree, if n = (x : ℕ) then (c₀.ι.app m).hom.toRingHom (cm x) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦
              False.elim ((Nat.ne_of_gt (lt_of_lt_of_le j.isLt hge)) h)
          rw [hsum0, add_zero]
          by_cases hnd : n = p.natDegree
          · subst hnd; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact hp_monic.coeff_natDegree.symm
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnd h)),
              (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hge (Ne.symm hnd))).symm]
      let eval_m : Sf ⊗[R] Em :=
        Polynomial.aeval zm (pm.map (Algebra.TensorProduct.includeRight (R := R) (A := Sf) (B := Em)).toRingHom)
      have hzm : (c.ι.app m).hom zm = σ_D z := by
        have hw0 := congrArg (fun φ : F.obj (G.obj j₀) →ₐ[Sf] (Sf ⊗[R] D) ↦ φ z₀)
          (congrArg CommAlgCat.Hom.hom (c.w f₀))
        simpa [zm] using hw0.trans hz₀
      have heval_0 : (c.ι.app m).hom eval_m = (c.ι.app m).hom 0 := by
        rw [map_zero]
        have heq_ring : ((c.ι.app m).hom.toRingHom.comp
              (Algebra.TensorProduct.includeRight (R := R) (A := Sf) (B := Em)).toRingHom) =
            (Algebra.TensorProduct.includeRight (R := R) (A := Sf) (B := D)).toRingHom.comp
              (c₀.ι.app m).hom.toRingHom := by
          ext x; rfl
        have hpm_eval : (c.ι.app m).hom eval_m = Polynomial.aeval (σ_D z)
            (p.map (Algebra.TensorProduct.includeRight (R := R) (A := Sf) (B := D)).toRingHom) := by
          dsimp only [eval_m]
          rw [Polynomial.aeval_def]
          change (c.ι.app m).hom.toRingHom (Polynomial.eval₂ (algebraMap (Sf ⊗[R] Em) (Sf ⊗[R] Em)) zm
            (pm.map (Algebra.TensorProduct.includeRight (R := R) (A := Sf) (B := Em)).toRingHom)) = _
          rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, Algebra.algebraMap_self, RingHom.comp_id,
            heq_ring, ← Polynomial.eval₂_map, hpm_map, Polynomial.aeval_def, Polynomial.eval₂_map,
            Algebra.algebraMap_self (R := Sf ⊗[R] D), RingHom.id_comp]
          exact congrArg (fun x ↦ Polynomial.eval₂
            (Algebra.TensorProduct.includeRight (R := R) (A := Sf) (B := D)).toRingHom x p) hzm
        rw [hpm_eval, Polynomial.aeval_def, Polynomial.eval₂_map]
        have hz_eq : (σ_D.toRingEquiv.toRingHom.comp (algebraMap D (D ⊗[R] Sf))) =
            (Algebra.TensorProduct.includeRight (R := R) (A := Sf) (B := D)).toRingHom := by
          ext d; simp [σ_D]
        have hσ := congrArg σ_D.toRingEquiv.toRingHom hp_eval
        rw [map_zero, Polynomial.hom_eval₂, hz_eq] at hσ
        exact hσ
      rcases Concrete.isColimit_exists_of_rep_eq (G ⋙ F) hc eval_m 0 heval_0 with ⟨k, gk, _, hgk⟩
      rw [map_zero] at hgk
      let Ek := G.obj k
      let _ : Algebra.Etale R Ek := StrictHenselization.Neighbourhood.etale R Ω _
      let _ : Algebra.Smooth R Ek := inferInstance
      let _ : Algebra.Smooth B (B ⊗[R] Ek) := inferInstance
      let zm_k : Sf ⊗[R] Ek := ((G ⋙ F).map gk).hom zm
      let cancel_eq : ((B ⊗[R] Ek) ⊗[B] Sf) ≃ₐ[B] Sf ⊗[R] Ek :=
        (Algebra.TensorProduct.comm B (B ⊗[R] Ek) Sf).trans
          (Algebra.TensorProduct.cancelBaseChange R B B Sf Ek)
      have hzk_int : _root_.IsIntegral (B ⊗[R] ↑Ek) (cancel_eq.symm zm_k) := by
        let _ : Algebra ↑Ek (Sf ⊗[R] ↑Ek) :=
          (Algebra.TensorProduct.includeRight (R := R) (A := Sf) (B := ↑Ek)).toRingHom.toAlgebra
        have hzk_Ek : _root_.IsIntegral ↑Ek zm_k := by
          refine ⟨pm.map (G.map gk).hom.toRingHom, hpm_monic.map _, ?_⟩
          have heq_k : (((G ⋙ F).map gk).hom.toRingHom.comp
                (Algebra.TensorProduct.includeRight (R := R) (A := Sf) (B := Em)).toRingHom) =
              (Algebra.TensorProduct.includeRight (R := R) (A := Sf) (B := Ek)).toRingHom.comp
                (G.map gk).hom.toRingHom := by
            ext x; rfl
          dsimp only [eval_m] at hgk
          rw [Polynomial.aeval_def] at hgk
          change ((G ⋙ F).map gk).hom.toRingHom (Polynomial.eval₂ (algebraMap (Sf ⊗[R] Em) (Sf ⊗[R] Em)) zm
            (pm.map (Algebra.TensorProduct.includeRight (R := R) (A := Sf) (B := Em)).toRingHom)) = 0 at hgk
          rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, Algebra.algebraMap_self, RingHom.comp_id,
            heq_k, ← Polynomial.eval₂_map] at hgk
          exact hgk
        let _ : Algebra ↑Ek (B ⊗[R] ↑Ek) :=
          (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := ↑Ek)).toRingHom.toAlgebra
        have hinc_comm (e : Ek) : cancel_eq.symm (1 ⊗ₜ[R] e) = algebraMap Ek (B ⊗[R] Ek) e ⊗ₜ[B] 1 := by
          apply cancel_eq.injective
          simp only [cancel_eq, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
            Algebra.TensorProduct.comm_tmul]
          change 1 ⊗ₜ[R] e = (Algebra.TensorProduct.cancelBaseChange R B B Sf ↑Ek) ((1 : Sf) ⊗ₜ[B] (1 ⊗ₜ[R] e))
          rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
        obtain ⟨qk, hqk_monic, hqk_eval⟩ := hzk_Ek
        refine ⟨qk.map (algebraMap Ek (B ⊗[R] Ek)), hqk_monic.map _, ?_⟩
        have hmap_eq : (algebraMap (B ⊗[R] Ek) ((B ⊗[R] Ek) ⊗[B] Sf)).comp (algebraMap Ek (B ⊗[R] Ek)) =
            cancel_eq.symm.toRingHom.comp (Algebra.TensorProduct.includeRight (R := R) (A := Sf) (B := ↑Ek)).toRingHom := by
          ext e; simpa [Algebra.TensorProduct.algebraMap_apply] using (hinc_comm e).symm
        rw [Polynomial.eval₂_map, hmap_eq]
        have hσ := congrArg cancel_eq.symm.toRingHom hqk_eval
        rw [map_zero, Polynomial.hom_eval₂] at hσ
        exact hσ
      obtain ⟨wk, hwk⟩ := (isIntegrallyClosedIn_iff.mp
        (inferInstance : IsIntegrallyClosedIn (B ⊗[R] Ek) ((B ⊗[R] Ek) ⊗[B] Sf))).2 hzk_int
      let comm_k : B ⊗[R] Ek ≃ₐ[R] Ek ⊗[R] B := Algebra.TensorProduct.comm R B Ek
      refine ⟨Algebra.TensorProduct.map (c₀.ι.app k).hom (AlgHom.id R B) (comm_k wk), ?_⟩
      have hmap_zk : σ_D.symm ((c.ι.app k).hom zm_k) = z := by
        have hw1 := congrArg (fun φ : F.obj (G.obj m) →ₐ[Sf] (Sf ⊗[R] D) ↦ φ zm) (congrArg CommAlgCat.Hom.hom (c.w gk))
        change (c.ι.app k).hom (((G ⋙ F).map gk).hom zm) = (c.ι.app m).hom zm at hw1
        change σ_D.symm ((c.ι.app k).hom (((G ⋙ F).map gk).hom zm)) = z
        rw [hw1, hzm, σ_D.symm_apply_apply]
      rw [← hmap_zk]
      have hwk' : cancel_eq (algebraMap (B ⊗[R] Ek) ((B ⊗[R] Ek) ⊗[B] Sf) wk) = zm_k := by
        rw [hwk, cancel_eq.apply_symm_apply]
      rw [← hwk']; clear hwk hwk' hmap_zk hzk_int hgk heval_0 hzm eval_m
      induction wk with
      | tmul b e =>
        change algebraMap (D ⊗[R] B) (D ⊗[R] Sf) ((c₀.ι.app k).hom e ⊗ₜ[R] b) =
          σ_D.symm ((c.ι.app k).hom (cancel_eq ((b ⊗ₜ[R] e) ⊗ₜ[B] 1)))
        rw [hcompat]
        simp only [cancel_eq, AlgEquiv.trans_apply, Algebra.TensorProduct.comm_tmul,
          Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
        change (c₀.ι.app k).hom e ⊗ₜ[R] algebraMap B Sf b =
          σ_D.symm ((c.ι.app k).hom ((algebraMap B Sf b) ⊗ₜ[R] e))
        have hc_k : (c.ι.app k).hom ((algebraMap B Sf b) ⊗ₜ[R] e) =
            (algebraMap B Sf b) ⊗ₜ[R] (c₀.ι.app k).hom e := rfl
        rw [hc_k]; rfl
      | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
  · rintro ⟨w, rfl⟩
    rw [hι_eq]
    change IsIntegral D (ι_map w)
    induction w with
    | tmul d b =>
      change IsIntegral D (d ⊗ₜ[R] algebraMap B Sf b)
      rw [show d ⊗ₜ[R] algebraMap B Sf b = (d ⊗ₜ[R] 1) * (1 ⊗ₜ[R] algebraMap B Sf b) from by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
      refine isIntegral_algebraMap.mul ?_
      have hb : IsIntegral R (algebraMap B Sf b) :=
        (Algebra.IsIntegral.isIntegral (R := R) b).map (IsScalarTower.toAlgHom R B Sf)
      have h1b : IsIntegral R
          ((Algebra.TensorProduct.includeRight (R := R) (A := D) (B := Sf)).comp
            (IsScalarTower.toAlgHom R B Sf) b) :=
        hb.map (Algebra.TensorProduct.includeRight (R := R) (A := D) (B := Sf))
      exact h1b.tower_top
    | add _ _ hx hy => rw [map_add]; exact hx.add hy

/-- Zariski-local smoothness descent around a maximal ideal `𝔭`: if `StrictHenselization.algebra R Ω ⊗[R] B`
is a finite product of standard tame covers along `f` and each tame cover over any étale neighborhood
of `R` is smooth over `O`, then `Spec B ⟶ Spec O` is smooth on an open neighborhood of all primes
lying over `𝔭`. -/
theorem exists_smooth_cusp_open_neighborhood {O R Ω B : Type}
    [CommRing O] [CommRing R] [IsNoetherianRing R] [Field Ω] [Algebra R Ω] [CommRing B]
    [Algebra O R] [Algebra O B] [Algebra R B] [IsScalarTower O R B] [Module.Finite R B]
    [LocallyOfFinitePresentation (Spec.algebraMap O B)]
    (𝔭 : Ideal R) [𝔭.IsMaximal] [Algebra (R ⧸ 𝔭) Ω] [IsScalarTower R (R ⧸ 𝔭) Ω]
    {f : R}
    (h_sh : IsFiniteProductOfStandardTameCovers
      (StrictHenselization.algebra R Ω) (StrictHenselization.algebra R Ω ⊗[R] B)
      (algebraMap R _ f))
    (h_tame_smooth : ∀ (E₀ : Type) [CommRing E₀] [Algebra O E₀] [Algebra R E₀]
      [IsScalarTower O R E₀] [Algebra.Etale R E₀] (e : ℕ), 1 ≤ e → IsUnit (e : E₀) →
      Smooth (Spec.algebraMap O (standardTameCover E₀ (algebraMap R E₀ f) e))) :
    ∃ U : (Spec (.of B)).Opens,
      (∀ q : PrimeSpectrum B, Ideal.under R q.asIdeal = 𝔭 → q ∈ U) ∧
        Smooth (U.ι ≫ Spec.algebraMap O B) := by
  have _ : Algebra.FinitePresentation R B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨E, hE_prod⟩ :=
    StrictHenselization.exists_neighbourhood_isFiniteProductOfStandardTameCovers h_sh
  obtain ⟨ι, hfin, e, he1, heu, ⟨σ⟩⟩ := (isFiniteProductOfStandardTameCovers_iff _).mp hE_prod
  let E₀ := E.obj.left
  let _ : Algebra O E₀ := ((algebraMap R E₀).comp (algebraMap O R)).toAlgebra
  have _ : IsScalarTower O R E₀ := .of_algebraMap_eq fun _ ↦ rfl
  let C (i : ι) := standardTameCover E₀ (algebraMap R E₀ f) (e i)
  have hPi_sm : Smooth (Spec.algebraMap O (∀ i : ι, C i)) := by
    classical
    have _ := Fintype.ofFinite ι
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    refine RingHom.Smooth.propertyIsLocal.ofLocalizationSpanTarget (algebraMap O (∀ i : ι, C i))
      (Set.range fun i : ι ↦ Pi.single i (1 : C i)) ?_ ?_
    · rw [Ideal.eq_top_iff_one, ← show (∑ i : ι, Pi.single i (1 : C i)) = 1 from by ext j; simp]
      exact Ideal.sum_mem _ fun i _ ↦ Ideal.subset_span ⟨i, rfl⟩
    · rintro ⟨_, i, rfl⟩
      let _ : Algebra (∀ j : ι, C j) (C i) := (Pi.evalRingHom C i).toAlgebra
      have his : IsLocalization.Away (Pi.single i (1 : C i)) (C i) := by
        refine ⟨⟨?_, ?_, ?_⟩⟩
        · rintro ⟨_, n, rfl⟩; simp [RingHom.algebraMap_toAlgebra]
        · intro c; refine ⟨⟨Pi.single i c, 1⟩, ?_⟩; simp [RingHom.algebraMap_toAlgebra]
        · intro x y hxy; refine ⟨⟨Pi.single i 1, 1, pow_one _⟩, ?_⟩
          ext j; by_cases hj : j = i
          · subst hj; simpa [RingHom.algebraMap_toAlgebra] using hxy
          · simp [hj]
      let e_loc := (IsLocalization.algEquiv (.powers (Pi.single i (1 : C i)))
        (Localization.Away (Pi.single i (1 : C i))) (C i)).toRingEquiv
      have hcomm : e_loc.toRingHom.comp (algebraMap O (Localization.Away (Pi.single i (1 : C i)))) =
          algebraMap O (C i) := by
        ext r; rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply O (∀ j, C j) (Localization.Away _)]
        exact (IsLocalization.algEquiv (.powers (Pi.single i (1 : C i)))
          (Localization.Away (Pi.single i (1 : C i))) (C i)).commutes (algebraMap O (∀ j, C j) r)
      have hCi : RingHom.Smooth (algebraMap O (C i)) :=
        (HasRingHomProperty.Spec_iff (P := @Smooth)).mp (h_tame_smooth E₀ (e i) (he1 i) (heu i))
      have hloc : RingHom.Smooth (e_loc.toCommRingCatIso.hom.hom.comp
          (algebraMap O (Localization.Away (Pi.single i (1 : C i))))) := by
        change RingHom.Smooth (e_loc.toRingHom.comp (algebraMap O (Localization.Away (Pi.single i (1 : C i)))))
        rw [hcomm]; exact hCi
      exact (RingHom.Smooth.propertyIsLocal.respectsIso.cancel_right_isIso
        (CommRingCat.ofHom (algebraMap O (Localization.Away (Pi.single i (1 : C i)))))
        e_loc.toCommRingCatIso.hom).mp hloc
  let σ₀ : (E₀ ⊗[R] B) ≃ₐ[O] (∀ i : ι, C i) := σ.restrictScalars O
  have hEB_sm : Smooth (Spec.algebraMap O (E₀ ⊗[R] B)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at hPi_sm ⊢
    have hcomp : σ₀.toRingHom.comp (algebraMap O (E₀ ⊗[R] B)) = algebraMap O (∀ i : ι, C i) := by
      apply RingHom.ext; intro r; exact σ₀.commutes r
    have hcomp_sm : RingHom.Smooth (σ₀.toRingEquiv.toCommRingCatIso.hom.hom.comp (algebraMap O (E₀ ⊗[R] B))) := by
      change RingHom.Smooth (σ₀.toRingHom.comp (algebraMap O (E₀ ⊗[R] B)))
      rw [hcomp]; exact hPi_sm
    exact (RingHom.Smooth.propertyIsLocal.respectsIso.cancel_right_isIso
      (CommRingCat.ofHom (algebraMap O (E₀ ⊗[R] B)))
      σ₀.toRingEquiv.toCommRingCatIso.hom).mp hcomp_sm
  let _ : Algebra B (E₀ ⊗[R] B) := Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
  have _ : IsScalarTower O B (E₀ ⊗[R] B) := .of_algebraMap_eq fun o ↦ by
    rw [IsScalarTower.algebraMap_apply O R B]; simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.algebraMap_apply]
  have _ : IsScalarTower R B (E₀ ⊗[R] B) := .of_algebraMap_eq fun r ↦ by
    simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.algebraMap_apply]
  let e_commB : (B ⊗[R] E₀) ≃ₐ[B] (E₀ ⊗[R] B) :=
    { toRingEquiv := (Algebra.TensorProduct.comm R B E₀).toRingEquiv
      commutes' := fun b ↦ by simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.algebraMap_apply] }
  have _ : Algebra.Etale B (E₀ ⊗[R] B) := Algebra.Etale.of_equiv e_commB
  let u : Spec (.of (E₀ ⊗[R] B)) ⟶ Spec (.of B) := Spec.algebraMap B (E₀ ⊗[R] B)
  have hu_open : IsOpenMap u.base := by
    have : Etale u := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance); exact u.isOpenMap
  let U : (Spec (.of B)).Opens := ⟨Set.range u.base, hu_open.isOpen_range⟩
  refine ⟨U, fun q hq ↦ ?_, ?_⟩
  · let _ : Field (R ⧸ 𝔭) := Ideal.Quotient.field 𝔭
    let κ := FractionRing (B ⧸ q.asIdeal)
    let _ : Algebra (R ⧸ 𝔭) κ := ((algebraMap (B ⧸ q.asIdeal) κ).comp
      (Ideal.quotientMap q.asIdeal (algebraMap R B) (le_of_eq hq.symm))).toAlgebra
    obtain ⟨𝔪, _⟩ := Ideal.exists_maximal (Ω ⊗[R ⧸ 𝔭] κ)
    let F_q := (Ω ⊗[R ⧸ 𝔭] κ) ⧸ 𝔪
    let _ : Field F_q := Ideal.Quotient.field 𝔪
    let incL : Ω →ₐ[R] (Ω ⊗[R ⧸ 𝔭] κ) :=
      Algebra.TensorProduct.includeLeft (R := R ⧸ 𝔭) (S := R) (A := Ω) (B := κ)
    let ψ_E : E₀ →ₐ[R] F_q := ((Ideal.Quotient.mkₐ R 𝔪).comp incL).comp E.point
    let incR : κ →ₐ[R ⧸ 𝔭] (Ω ⊗[R ⧸ 𝔭] κ) :=
      Algebra.TensorProduct.includeRight (R := R ⧸ 𝔭) (A := Ω) (B := κ)
    let ψ_B : B →ₐ[R] F_q :=
      { toRingHom := (Ideal.Quotient.mk 𝔪).comp
          (incR.toRingHom.comp ((algebraMap (B ⧸ q.asIdeal) κ).comp (Ideal.Quotient.mk q.asIdeal)))
        commutes' := fun r ↦ by
          change (Ideal.Quotient.mk 𝔪) (incR (algebraMap (R ⧸ 𝔭) κ (algebraMap R (R ⧸ 𝔭) r))) = _
          rw [incR.commutes (algebraMap R (R ⧸ 𝔭) r),
            ← IsScalarTower.algebraMap_apply R (R ⧸ 𝔭) (Ω ⊗[R ⧸ 𝔭] κ) r]
          rfl }
    let ψ : (E₀ ⊗[R] B) →ₐ[R] F_q := Algebra.TensorProduct.lift ψ_E ψ_B fun _ _ ↦ Commute.all _ _
    refine ⟨⟨RingHom.ker ψ.toRingHom, RingHom.ker_isPrime _⟩, PrimeSpectrum.ext (Ideal.ext fun b ↦ ?_)⟩
    change ψ (1 ⊗ₜ[R] b) = 0 ↔ b ∈ q.asIdeal
    dsimp only [ψ]
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    have hinj_κ : Function.Injective ((Ideal.Quotient.mk 𝔪).comp
        (Algebra.TensorProduct.includeRight (R := R ⧸ 𝔭) (A := Ω) (B := κ)).toRingHom) := RingHom.injective _
    rw [show ψ_B b = ((Ideal.Quotient.mk 𝔪).comp
        (Algebra.TensorProduct.includeRight (R := R ⧸ 𝔭) (A := Ω) (B := κ)).toRingHom)
        (algebraMap (B ⧸ q.asIdeal) κ (Ideal.Quotient.mk q.asIdeal b)) from rfl,
      map_eq_zero_iff _ hinj_κ, map_eq_zero_iff _ (IsFractionRing.injective (B ⧸ q.asIdeal) κ),
      Ideal.Quotient.eq_zero_iff_mem]
  · let uU : Spec (.of (E₀ ⊗[R] B)) ⟶ U := IsOpenImmersion.lift U.ι u (by simp [U])
    have huU_comp : uU ≫ U.ι = u := IsOpenImmersion.lift_fac U.ι u (by simp [U])
    have hU_open : IsOpenImmersion U.ι := inferInstance
    have _ : Surjective uU := ⟨fun y ↦ by
      obtain ⟨x, hx⟩ := y.2
      refine ⟨x, hU_open.base_open.injective ?_⟩
      change (uU ≫ U.ι) x = U.ι y
      rw [huU_comp]; exact hx⟩
    have _ : Etale u := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
    have _ : Etale (uU ≫ U.ι) := huU_comp ▸ inferInstance
    have _ : Etale uU := Etale.of_comp uU U.ι
    have _ : Flat uU := inferInstance
    have h_eq : u ≫ Spec.algebraMap O B = Spec.algebraMap O (E₀ ⊗[R] B) := by
      change Spec.map (CommRingCat.ofHom (algebraMap B (E₀ ⊗[R] B))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap O B)) =
        Spec.map (CommRingCat.ofHom (algebraMap O (E₀ ⊗[R] B)))
      rw [← Spec.map_comp]
      congr 2; apply CommRingCat.hom_ext; apply RingHom.ext; intro x
      exact (IsScalarTower.algebraMap_apply O B (E₀ ⊗[R] B) x).symm
    have _ : Smooth (uU ≫ (U.ι ≫ Spec.algebraMap O B)) := by
      rw [← Category.assoc, huU_comp, h_eq]; exact hEB_sm
    exact Smooth.of_comp_surjective uU (U.ι ≫ Spec.algebraMap O B)

end Lib.HilbertModularForms.Geometry.Classical.X1
