module

public import Lib.BrumerStark.DyadicRibet.ComplexConstructionHelper2
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma

/-!
# Helper 3 for `ComplexConstruction`

Proves `brFactorD_deg0_range`, `brTensorList_deg0`, and `complexCD_deg0_range`.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexConstructionHelper

section FactorsDeg0

variable (sh : MatrixShape)

lemma brFactorD_deg0_range (v : Fin sh.s) :
    LinearMap.range (((Pi.basisFun (RPoly sh) (Fin 2)).exteriorPowerTopEquiv).toLinearMap.comp
      ((brFactorD sh v).d 1 0).hom) = idealJv sh v := by
  let e2 := (Pi.basisFun (RPoly sh) (Fin 2)).exteriorPowerTopEquiv
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    let z : Lib.General.Algebra.Determinantal.exteriorPowerDistinct
        (RPoly sh) (Fin (sh.m v)) (Fin 2 → RPoly sh) 2 :=
      TensorProduct.lid (RPoly sh) (Lib.General.Algebra.Determinantal.exteriorPowerDistinct
        (RPoly sh) (Fin (sh.m v)) (Fin 2 → RPoly sh) 2) (x Fin.elim0)
    have hx : (e2.toLinearMap.comp ((brFactorD sh v).d 1 0).hom) x =
        e2 (exteriorPower.map 2 (fTildeBR sh v) z.1) := rfl
    rw [hx]
    obtain ⟨y, hy, hyEq⟩ : ∃ y : ⋀[RPoly sh]^2 (Fin (sh.m v) → Fin 2 → RPoly sh),
        y ∈ Lib.General.Algebra.Determinantal.exteriorPowerDistinct
          (RPoly sh) (Fin (sh.m v)) (Fin 2 → RPoly sh) 2 ∧
        e2 (exteriorPower.map 2 (fTildeBR sh v) z.1) =
          e2 (exteriorPower.map 2 (fTildeBR sh v) y) := ⟨z.1, z.2, rfl⟩
    rw [hyEq]
    suffices ∀ u : ⋀[RPoly sh]^2 (Fin (sh.m v) → Fin 2 → RPoly sh),
        u ∈ Lib.General.Algebra.Determinantal.exteriorPowerDistinct
          (RPoly sh) (Fin (sh.m v)) (Fin 2 → RPoly sh) 2 →
        e2 (exteriorPower.map 2 (fTildeBR sh v) u) ∈ idealJv sh v from this y hy
    intro u hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨σ, w, rfl⟩ := h
      rw [show (fun p : Fin 2 ↦ Pi.single (σ p) (w p)) = ![Pi.single (σ 0) (w 0), Pi.single (σ 1) (w 1)]
          from funext fun i ↦ by fin_cases i <;> rfl, e2_fTildeBR_ιMulti]
      have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      refine add_mem (neg_mem (add_mem ?_ ?_)) (add_mem ?_ ?_) <;>
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨σ 0, σ 1, hne, _, _, rfl⟩)
    | zero => rw [LinearMap.map_zero, LinearEquiv.map_zero]; exact zero_mem _
    | add _ _ _ _ hx hy =>
      change e2 (exteriorPower.map 2 (fTildeBR sh v) (_ + _)) ∈ _
      rw [map_add, map_add]; exact add_mem hx hy
    | smul c _ _ hx =>
      change e2 (exteriorPower.map 2 (fTildeBR sh v) (c • _)) ∈ _
      rw [map_smul, map_smul]; exact Ideal.mul_mem_left _ c hx
  · rw [idealJv, Ideal.span_le]
    rintro _ ⟨σ, τ, hστ, a, b, rfl⟩
    let mkMem : (Fin 2 → RPoly sh) → (Fin 2 → RPoly sh) →
        Lib.General.Algebra.Determinantal.exteriorPowerDistinct
          (RPoly sh) (Fin (sh.m v)) (Fin 2 → RPoly sh) 2 := fun w₁ w₂ ↦
      ⟨exteriorPower.ιMulti (RPoly sh) 2 ![Pi.single σ w₁, Pi.single τ w₂],
        Submodule.subset_span ⟨⟨![σ, τ], fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all⟩, ![w₁, w₂],
          congrArg (exteriorPower.ιMulti (RPoly sh) 2) (funext fun i ↦ by fin_cases i <;> rfl)⟩⟩
    have hmem (w₁ w₂ : Fin 2 → RPoly sh) :
        ((Pi.basisFun (RPoly sh) (Fin 2)).exteriorPowerTopEquiv)
            (exteriorPower.map 2 (fTildeBR sh v) (mkMem w₁ w₂).1) ∈
          LinearMap.range (e2.toLinearMap.comp ((brFactorD sh v).d 1 0).hom) :=
      ⟨fun _ ↦ (1 : RPoly sh) ⊗ₜ[RPoly sh] mkMem w₁ w₂, by
        dsimp only [e2]
        change (Pi.basisFun (RPoly sh) (Fin 2)).exteriorPowerTopEquiv
            (exteriorPower.map 2 (fTildeBR sh v)
              ((TensorProduct.lid (RPoly sh) (Lib.General.Algebra.Determinantal.exteriorPowerDistinct
                (RPoly sh) (Fin (sh.m v)) (Fin 2 → RPoly sh) 2)
                ((1 : RPoly sh) ⊗ₜ[RPoly sh] mkMem w₁ w₂)).1)) = _
        simp⟩
    fin_cases a <;> fin_cases b
    · have h := hmem (Pi.single 1 1) (Pi.single 0 1)
      dsimp only [mkMem] at h; rw [e2_fTildeBR_ιMulti] at h; simpa using h
    · have h := hmem (Pi.single 1 1) (Pi.single 1 1)
      dsimp only [mkMem] at h; rw [e2_fTildeBR_ιMulti] at h; simpa using h
    · have h := neg_mem (hmem (Pi.single 0 1) (Pi.single 0 1))
      dsimp only [mkMem] at h; rw [e2_fTildeBR_ιMulti] at h; simpa using h
    · have h := neg_mem (hmem (Pi.single 0 1) (Pi.single 1 1))
      dsimp only [mkMem] at h; rw [e2_fTildeBR_ιMulti] at h; simpa using h

lemma brTensorList_deg0 (l : List (Fin sh.s)) :
    ∃ (eC : (brTensorListC sh l).X 0 ≃ₗ[RPoly sh] RPoly sh)
      (eD : (brTensorListD sh l).X 0 ≃ₗ[RPoly sh] RPoly sh),
      (∀ x, eD (((brTensorListMap sh l).f 0).hom x) = eC x) ∧
      LinearMap.range (eC.toLinearMap.comp ((brTensorListC sh l).d 1 0).hom) =
        (⨆ v ∈ l, idealJ'v sh v) ∧
      LinearMap.range (eD.toLinearMap.comp ((brTensorListD sh l).d 1 0).hom) =
        (⨆ v ∈ l, idealJv sh v) := by
  induction l with
  | nil =>
    refine ⟨LinearEquiv.refl _ _, LinearEquiv.refl _ _, fun _ ↦ rfl, ?_, ?_⟩
    · have hsub : Subsingleton ((brTensorListC sh []).X 1) := by
        change Subsingleton PUnit; infer_instance
      ext y
      simp only [List.not_mem_nil, iSup_false, iSup_bot, Ideal.mem_bot, LinearMap.mem_range]
      exact ⟨fun ⟨x, hx⟩ ↦ by rw [Subsingleton.elim x 0, map_zero] at hx; exact hx.symm,
        fun hy ↦ ⟨0, by rw [map_zero, hy]⟩⟩
    · have hsub : Subsingleton ((brTensorListD sh []).X 1) := by
        change Subsingleton PUnit; infer_instance
      ext y
      simp only [List.not_mem_nil, iSup_false, iSup_bot, Ideal.mem_bot, LinearMap.mem_range]
      exact ⟨fun ⟨x, hx⟩ ↦ by rw [Subsingleton.elim x 0, map_zero] at hx; exact hx.symm,
        fun hy ↦ ⟨0, by rw [map_zero, hy]⟩⟩
  | cons v vs ih =>
    obtain ⟨eC', eD', hnat, hC', hD'⟩ := ih
    let e2C : (brFactorC sh v).X 0 ≃ₗ[RPoly sh] RPoly sh :=
      (Pi.basisFun (RPoly sh) (Fin 2)).exteriorPowerTopEquiv
    let e2D : (brFactorD sh v).X 0 ≃ₗ[RPoly sh] RPoly sh :=
      (Pi.basisFun (RPoly sh) (Fin 2)).exteriorPowerTopEquiv
    refine ⟨tensorDeg0MulEquiv (RPoly sh) e2C eC', tensorDeg0MulEquiv (RPoly sh) e2D eD',
      fun x ↦ tensorDeg0MulEquiv_map (brFactorMap sh v) (brTensorListMap sh vs)
        e2C e2D (fun _ ↦ rfl) eC' eD' hnat x, ?_, ?_⟩
    · erw [tensorDeg0MulEquiv_range e2C eC', brFactorC_deg0_range, hC']
      simp [iSup_or, iSup_sup_eq]
    · erw [tensorDeg0MulEquiv_range e2D eD', brFactorD_deg0_range, hD']
      simp [iSup_or, iSup_sup_eq]

theorem complexCD_deg0_range :
    ∃ (eC : (complexC sh).X 0 ≃ₗ[RPoly sh] RPoly sh)
      (eD : (complexD sh).X 0 ≃ₗ[RPoly sh] RPoly sh),
      (∀ x, eD (((chainMapCD sh).f 0).hom x) = eC x) ∧
      LinearMap.range (eC.toLinearMap.comp ((complexC sh).d 1 0).hom) = idealJ' sh ∧
      LinearMap.range (eD.toLinearMap.comp ((complexD sh).d 1 0).hom) = idealJ sh := by
  let eKC : (koszulFactorC sh).X 0 ≃ₗ[RPoly sh] RPoly sh :=
    exteriorPower.zeroEquiv (RPoly sh) (Fin (sh.k + sh.s) → RPoly sh)
  let eKD : (koszulFactorD sh).X 0 ≃ₗ[RPoly sh] RPoly sh :=
    (LinearEquiv.ofEq _ _ (exteriorPowerDistinct_zero_eq_top (RPoly sh)
      (Fin (sh.k + sh.s)) (Fin 2 × Fin 2 → RPoly sh))).trans
      (Submodule.topEquiv.trans
        (exteriorPower.zeroEquiv (RPoly sh) (Fin (sh.k + sh.s) → (Fin 2 × Fin 2 → RPoly sh))))
  have hk_nat : ∀ x, eKD (((koszulFactorMap sh).f 0).hom x) = eKC x := by
    suffices ∀ x' : ⋀[RPoly sh]^0 (Fin (sh.k + sh.s) → RPoly sh),
        eKD (((koszulFactorMap sh).f 0).hom x') = eKC x' from fun x ↦ this x
    intro x'
    induction exteriorPower.mem_span_ιMulti x' using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v, rfl⟩ := h
      change exteriorPower.zeroEquiv _ _ (exteriorPower.map 0 _ (exteriorPower.ιMulti _ 0 v)) =
        exteriorPower.zeroEquiv _ _ (exteriorPower.ιMulti _ 0 v)
      rw [exteriorPower.map_apply_ιMulti]; simp
    | zero => erw [map_zero, map_zero, map_zero]
    | add _ _ _ _ hx hy => erw [map_add, map_add, map_add, hx, hy]
    | smul c _ _ hx => erw [map_smul, map_smul, map_smul, hx]
  have hk_C : LinearMap.range (eKC.toLinearMap.comp ((koszulFactorC sh).d 1 0).hom) = idealJ'0 sh := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      let x' : ⋀[RPoly sh]^1 (Fin (sh.k + sh.s) → RPoly sh) := x
      rw [LinearMap.comp_apply]
      erw [TauCeti.koszulComplex_d_apply]
      change exteriorPower.zeroEquiv (RPoly sh) _ (TauCeti.koszulDifferential _ 0 x') ∈ idealJ'0 sh
      rw [TauCeti.zeroEquiv_koszulDifferential_zero, Fintype.linearCombination_apply]
      exact Ideal.sum_mem _ fun u _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨u, rfl⟩)
    · rw [idealJ'0, Ideal.span_le]
      rintro _ ⟨u, rfl⟩
      let x1 : (koszulFactorC sh).X 1 := exteriorPower.ιMulti (RPoly sh) 1 ![Pi.single u 1]
      refine ⟨x1, ?_⟩
      rw [LinearMap.comp_apply]
      erw [TauCeti.koszulComplex_d_apply]
      change exteriorPower.zeroEquiv (RPoly sh) _
          (TauCeti.koszulDifferential _ 0 (exteriorPower.ιMulti (RPoly sh) 1 ![Pi.single u 1])) = _
      rw [TauCeti.zeroEquiv_koszulDifferential_zero]
      simp [Fintype.linearCombination_apply, Pi.single_apply]
  have hk_D : LinearMap.range (eKD.toLinearMap.comp ((koszulFactorD sh).d 1 0).hom) = idealJ0 sh := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      change exteriorPower.zeroEquiv (RPoly sh) _
          (TauCeti.koszulDifferential (fTildeKoszul sh) 0 x.1) ∈ idealJ0 sh
      rw [TauCeti.zeroEquiv_koszulDifferential_zero]
      dsimp only [fTildeKoszul, LinearMap.coe_mk, AddHom.coe_mk]
      refine Ideal.sum_mem _ fun u _ ↦ Ideal.sum_mem _ fun a _ ↦ Ideal.sum_mem _ fun b _ ↦
        Ideal.mul_mem_left (idealJ0 sh) _ (Ideal.subset_span ⟨u, a, b, rfl⟩)
    · rw [idealJ0, Ideal.span_le]
      rintro _ ⟨u, a, b, rfl⟩
      let x1 : Lib.General.Algebra.Determinantal.exteriorPowerDistinct
          (RPoly sh) (Fin (sh.k + sh.s)) (Fin 2 × Fin 2 → RPoly sh) 1 :=
        ⟨exteriorPower.ιMulti (RPoly sh) 1 ![Pi.single u (Pi.single (a, b) 1)],
          Submodule.subset_span ⟨⟨fun _ ↦ u, fun i j _ ↦ Subsingleton.elim i j⟩,
            fun _ ↦ Pi.single (a, b) 1, rfl⟩⟩
      refine ⟨(x1 : (koszulFactorD sh).X 1), ?_⟩
      change exteriorPower.zeroEquiv (RPoly sh) _
          (TauCeti.koszulDifferential (fTildeKoszul sh) 0 x1.1) = _
      rw [TauCeti.zeroEquiv_koszulDifferential_zero]
      have hx1 : exteriorPower.oneEquiv (RPoly sh) (Fin (sh.k + sh.s) → Fin 2 × Fin 2 → RPoly sh)
          x1.1 = Pi.single u (Pi.single (a, b) 1) := by
        simp [x1]
      rw [hx1]
      dsimp only [fTildeKoszul, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single u (fun w _ hw ↦ by simp [Pi.single_eq_of_ne hw])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      fin_cases a <;> fin_cases b <;> simp [Pi.single_apply, Fin.sum_univ_two]
  obtain ⟨eBC, eBD, hBnat, hBC, hBD⟩ := brTensorList_deg0 sh (activeBlocks sh)
  have hactC : (⨆ v ∈ activeBlocks sh, idealJ'v sh v) = ⨆ v : Fin sh.s, idealJ'v sh v := by
    refine le_antisymm (iSup₂_le fun v _ ↦ le_iSup _ v) (iSup_le fun v ↦ ?_)
    by_cases hv : v ∈ activeBlocks sh
    · exact le_iSup₂ (f := fun v _ ↦ idealJ'v sh v) v hv
    · have hm1 : sh.m v < 2 := by
        simpa [activeBlocks, List.mem_filter, List.mem_finRange] using hv
      have hsub : Subsingleton (Fin (sh.m v)) := ⟨fun i j ↦ Fin.ext (by omega)⟩
      rw [show idealJ'v sh v = ⊥ by simp [idealJ'v]]
      exact bot_le
  have hactD : (⨆ v ∈ activeBlocks sh, idealJv sh v) = ⨆ v : Fin sh.s, idealJv sh v := by
    refine le_antisymm (iSup₂_le fun v _ ↦ le_iSup _ v) (iSup_le fun v ↦ ?_)
    by_cases hv : v ∈ activeBlocks sh
    · exact le_iSup₂ (f := fun v _ ↦ idealJv sh v) v hv
    · have hm1 : sh.m v < 2 := by
        simpa [activeBlocks, List.mem_filter, List.mem_finRange] using hv
      have hsub : Subsingleton (Fin (sh.m v)) := ⟨fun i j ↦ Fin.ext (by omega)⟩
      rw [show idealJv sh v = ⊥ by simp [idealJv]]
      exact bot_le
  refine ⟨tensorDeg0MulEquiv (RPoly sh) eKC eBC, tensorDeg0MulEquiv (RPoly sh) eKD eBD,
    fun x ↦ tensorDeg0MulEquiv_map (koszulFactorMap sh) (brTensorListMap sh (activeBlocks sh))
      eKC eKD hk_nat eBC eBD hBnat x, ?_, ?_⟩
  · dsimp only [complexC, brTensorComplexC]
    rw [tensorDeg0MulEquiv_range, hk_C, hBC, hactC]; rfl
  · dsimp only [complexD]
    rw [tensorDeg0MulEquiv_range, hk_D, hBD, hactD]; rfl

end FactorsDeg0

end Lib.BrumerStark.DyadicRibet.ComplexConstructionHelper
