module

public import Lib.HilbertModularForms.Hecke.CuspFiniteness
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.AnalyticConstTerm
public import Lib.HilbertModularForms.Silliman.Theta.AdelicIwasawa
public import Lib.HilbertModularForms.Silliman.Theta.ThetaDecomp
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaDecomp
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaSeriesBasic
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.WeilFinite
import Lib.HilbertModularForms.Hecke.CuspConstantTerms
import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaSeriesLimit
import Lib.TateThesis.IdeleMeasure
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Auxiliary Adelic Iwasawa Factor Limit for `thetaForm D P`

Provides `weilFinite_slDiag_upperRight_zero` and the per-coset Iwasawa limit lemma
`iwasawa_thetaFactor` used by `IwasawaAndCusps.lean`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Module
  NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (TestFn UPlusQuot toFUnit cosetRep
  diag_toFUnit_mem_GL2Plus diagEmbSL slDiag slUpperRight slPart componentRep_val_eq
  componentRep_inv_val_eq mem_K1_one_of_integral sl2_iwasawa)

section IwasawaAux

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma weilFinite_slDiag_upperRight_zero {m p : ℕ} (D : ThetaLatticeData m p F)
    (δ : 𝔸ᶠ[𝓞 F, F]ˣ) (β : 𝔸ᶠ[𝓞 F, F])
    {Φ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F (m + m)) :
    weilFinite D (slDiag δ * slUpperRight β) Φ 0 =
      (((distribHaarChar 𝔸ᶠ[𝓞 F, F] δ : ℝ)⁻¹ ^ m : ℝ) : ℂ) * Φ 0 := by
  rw [weilFinite_mul D (slDiag δ) (slUpperRight β) hΦ,
    weilFinite_slUpperRight D β (weilFinite_mem_TestFn D (slDiag δ) hΦ),
    weilFinite_slDiag D δ hΦ]
  have hQ0 : Q_mat D.G (0 : Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) = 0 := by simp [Q_mat]
  simp [hQ0]

/-- Per-coset Iwasawa factorization and `atImInfty` limit for `thetaAdelic D`. -/
lemma iwasawa_thetaFactor {m p : ℕ} (D : ThetaLatticeData m p F) (P : PolarizationData F)
    {cl' : NarrowClassGroup F} {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    {k : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hk : k ∈ K1 1) {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hg : g = diagEmb γ * componentRep P cl' * k) (i : UPlusQuot F) :
    ∃ δ : 𝔸ᶠ[𝓞 F, F]ˣ,
      toFractionalIdeal δ =
        toFractionalIdeal (colIdele g) *
          toPrincipalIdeal (𝓞 F) F (diagGLF (toFUnit (cosetRep i)) 1 * γ⁻¹).det⁻¹ *
          periodIdeal P cl' ∧
      Tendsto (fun z : HilbertHalfSpace F ↦
        thetaAdelic D (weilFinite D (diagEmbSL (slPart (toFUnit (cosetRep i)) γ))
          ((L_adelic D (P.t cl') : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1))
          (diagGLF (diagGLF (toFUnit (cosetRep i)) 1 * γ⁻¹).det 1 • z))
        atImInfty (𝓝 (((distribHaarChar 𝔸ᶠ[𝓞 F, F] δ : ℝ)⁻¹ ^ m : ℝ) : ℂ)) := by
  let u_i := toFUnit (cosetRep i)
  let γ_i := diagGLF u_i 1 * γ⁻¹
  let d_i : Fˣ := γ_i.det
  have hd_pos : diagGLF d_i 1 ∈ BorelPlus F := by
    refine ⟨?_, ?_⟩
    · rw [mem_GL2Plus_iff, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      have hγ_i_pos : γ_i ∈ GL2Plus F := mul_mem (diag_toFUnit_mem_GL2Plus _) (inv_mem hγ)
      simpa [diagGLF, d_i] using mem_GL2Plus_iff.mp hγ_i_pos
    · simp [diagGLF]
  let s_i := slPart u_i γ
  let M : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
    ⟨(componentRep P cl')⁻¹.1 * (diagEmbSL s_i).1 * (componentRep P cl').1, by
      rw [Matrix.det_mul, Matrix.det_mul, (diagEmbSL s_i).2, mul_one,
        mul_comm _ (componentRep P cl').1.det, ← Matrix.det_mul,
        ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.det_one]⟩
  obtain ⟨k_sl, δ, β, hk_int, hk_inv_int, hM_eq⟩ := sl2_iwasawa M
  let g_stab : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
    ⟨(componentRep P cl').1 * k_sl.1 * (componentRep P cl')⁻¹.1, by
      rw [Matrix.det_mul, Matrix.det_mul, k_sl.2, mul_one, ← Matrix.det_mul,
        ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.det_one]⟩
  let β' : 𝔸ᶠ[𝓞 F, F] := (P.ϖ cl' : 𝔸ᶠ[𝓞 F, F]) * β
  have hs_decomp : diagEmbSL s_i = g_stab * (slDiag δ * slUpperRight β') := by
    apply Subtype.ext
    have hconj_M : (diagEmbSL s_i).1 = (componentRep P cl').1 * M.1 * (componentRep P cl')⁻¹.1 := by
      dsimp only [M]
      rw [← Matrix.mul_assoc (componentRep P cl').1, ← Matrix.mul_assoc (componentRep P cl').1,
        ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one,
        Matrix.one_mul, Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.mul_one]
    have hconj_b : (componentRep P cl').1 * (slDiag δ * slUpperRight β).1 * (componentRep P cl')⁻¹.1 =
        (slDiag δ * slUpperRight β').1 := by
      refine Matrix.ext fun r c ↦ ?_
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        componentRep_val_eq, componentRep_inv_val_eq,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
      match r, c with
      | 0, 0 =>
        simp only [slDiag, slUpperRight, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_mul, add_zero, zero_add]
        rw [mul_right_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      | 0, 1 =>
        simp only [slDiag, slUpperRight, β', Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_mul, add_zero, zero_add]
        ring
      | 1, 0 | 1, 1 =>
        simp only [slDiag, slUpperRight, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one, mul_zero, zero_mul,
          add_zero, zero_add]
    calc (diagEmbSL s_i).1
        = (componentRep P cl').1 * M.1 * (componentRep P cl')⁻¹.1 := hconj_M
      _ = (componentRep P cl').1 * (k_sl.1 * (slDiag δ * slUpperRight β).1) *
            (componentRep P cl')⁻¹.1 := by
            rw [hM_eq, mul_assoc k_sl, Matrix.SpecialLinearGroup.coe_mul]
      _ = ((componentRep P cl').1 * k_sl.1 * (componentRep P cl')⁻¹.1) *
            ((componentRep P cl').1 * (slDiag δ * slUpperRight β).1 *
              (componentRep P cl')⁻¹.1) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (componentRep P cl')⁻¹.1,
              ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
              Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul]
      _ = g_stab.1 * (slDiag δ * slUpperRight β').1 := by rw [hconj_b]
      _ = (g_stab * (slDiag δ * slUpperRight β')).1 := (Matrix.SpecialLinearGroup.coe_mul _ _).symm
  have h0_eval : weilFinite D (diagEmbSL s_i)
      ((L_adelic D (P.t cl') : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1) 0 =
      (((distribHaarChar 𝔸ᶠ[𝓞 F, F] δ : ℝ)⁻¹ ^ m : ℝ) : ℂ) := by
    have h0L : (0 : Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) ∈ L_adelic D (P.t cl') :=
      (L_adelic D (P.t cl')).zero_mem
    rw [hs_decomp, weilFinite_mul D _ _ (L_adelic_indicator_mem_TestFn D (P.t cl')),
      stabilizer_conj_L_adelic D P cl' k_sl hk_int,
      weilFinite_slDiag_upperRight_zero D δ β' (L_adelic_indicator_mem_TestFn D (P.t cl')),
      Set.indicator_of_mem h0L, Pi.one_apply, mul_one]
  have htend : Tendsto (fun z : HilbertHalfSpace F ↦
        thetaAdelic D (weilFinite D (diagEmbSL s_i)
          ((L_adelic D (P.t cl') : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1))
          (diagGLF d_i 1 • z))
      atImInfty (𝓝 (((distribHaarChar 𝔸ᶠ[𝓞 F, F] δ : ℝ)⁻¹ ^ m : ℝ) : ℂ)) := by
    rw [← h0_eval]
    exact (tendsto_atImInfty_thetaAdelic D
      (weilFinite_mem_TestFn D _ (L_adelic_indicator_mem_TestFn D (P.t cl')))).comp
      (tendsto_atImInfty_borel hd_pos)
  let k_tot : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := k_sl.toGL⁻¹ * diagEmb (diagGLF u_i 1) * k
  have h_emb_ui : (diagEmb (diagGLF u_i (1 : Fˣ))).1 =
      !![(unitEmbedding (𝓞 F) F u_i : 𝔸ᶠ[𝓞 F, F]), 0; 0, 1] := by
    refine Matrix.ext fun r c ↦ ?_; fin_cases r <;> fin_cases c <;>
      simp [diagEmb, diagGLF, unitEmbedding]
  have hk_tot_mem : k_tot ∈ K1 (1 : (Ideal (𝓞 F))⁰) := by
    have hk1 : k_sl.toGL⁻¹ ∈ K1 (1 : (Ideal (𝓞 F))⁰) :=
      mem_K1_one_of_integral hk_inv_int (by simpa using hk_int)
    have hk2 : diagEmb (diagGLF u_i 1) ∈ K1 (1 : (Ideal (𝓞 F))⁰) := by
      have h_emb_inv : ((diagEmb (diagGLF u_i (1 : Fˣ)))⁻¹).1 =
          !![(unitEmbedding (𝓞 F) F u_i⁻¹ : 𝔸ᶠ[𝓞 F, F]), 0; 0, 1] := by
        have hd : (diagGLF u_i (1 : Fˣ))⁻¹ = diagGLF u_i⁻¹ 1 := by
          apply inv_eq_of_mul_eq_one_right; apply Units.ext
          refine Matrix.ext fun r c ↦ ?_; fin_cases r <;> fin_cases c <;> simp [diagGLF]
        rw [← map_inv, hd]; refine Matrix.ext fun r c ↦ ?_
        fin_cases r <;> fin_cases c <;> simp [diagEmb, diagGLF, unitEmbedding]
      refine mem_K1_one_of_integral ?_ ?_
      · intro r c; rw [h_emb_ui]
        match r, c with
        | 0, 0 =>
          change algebraMap F 𝔸ᶠ[𝓞 F, F] (u_i : F) ∈ integralAdeles (𝓞 F) F
          rw [algebraMap_mem_integralAdeles_iff]; exact ⟨(cosetRep i).1.1, rfl⟩
        | 0, 1 | 1, 0 => exact zero_mem _
        | 1, 1 => exact one_mem _
      · intro r c; rw [h_emb_inv]
        match r, c with
        | 0, 0 =>
          change algebraMap F 𝔸ᶠ[𝓞 F, F] ((u_i⁻¹ : Fˣ) : F) ∈ integralAdeles (𝓞 F) F
          rw [algebraMap_mem_integralAdeles_iff]; exact ⟨((cosetRep i).1⁻¹ : (𝓞 F)ˣ), rfl⟩
        | 0, 1 | 1, 0 => exact zero_mem _
        | 1, 1 => exact one_mem _
    exact mul_mem (mul_mem hk1 hk2) hk
  have hcol_rel : k_tot.1 * g⁻¹.1 * (diagEmb (diagGLF d_i 1)⁻¹ * componentRep P cl').1 =
      (slDiag δ * slUpperRight β).1 := by
    have hinvγ : diagEmb γ⁻¹ = componentRep P cl' * k * g⁻¹ := by
      rw [map_inv]; apply inv_eq_of_mul_eq_one_right
      calc diagEmb γ * (componentRep P cl' * k * g⁻¹)
          = (diagEmb γ * componentRep P cl' * k) * g⁻¹ := by simp only [mul_assoc]
        _ = g * g⁻¹ := by rw [← hg]
        _ = 1 := mul_inv_cancel g
    have hc1 : (componentRep P cl')⁻¹ * diagEmb (diagGLF u_i 1) * componentRep P cl' =
        diagEmb (diagGLF u_i 1) := by
      apply Units.ext; refine Matrix.ext fun r c ↦ ?_
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
        componentRep_inv_val_eq, h_emb_ui, componentRep_val_eq]
      match r, c with
      | 0, 0 =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, zero_mul, add_zero]
        rw [mul_right_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      | 0, 1 | 1, 0 =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, zero_mul, add_zero, mul_one, one_mul]
      | 1, 1 =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, zero_mul, zero_add, mul_one]
    have hs_eq : (diagEmbSL s_i).1 =
        (diagEmb (diagGLF u_i 1) * diagEmb γ⁻¹ * diagEmb (diagGLF d_i 1)⁻¹).1 := by
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul]
      change (s_i.1.map (algebraMap F 𝔸ᶠ[𝓞 F, F])) = _
      have hs1 : s_i.1 = (diagGLF u_i 1).1 * (γ⁻¹).1 * ((diagGLF d_i 1)⁻¹).1 := rfl
      rw [hs1, Matrix.map_mul, Matrix.map_mul]; rfl
    have hM_left : M.1 =
        (diagEmb (diagGLF u_i 1) * k * g⁻¹ * diagEmb (diagGLF d_i 1)⁻¹ * componentRep P cl').1 := by
      dsimp only [M]; rw [hs_eq]; simp only [← Matrix.GeneralLinearGroup.coe_mul, hinvγ]; congr 1
      calc (componentRep P cl')⁻¹ * (diagEmb (diagGLF u_i 1) * (componentRep P cl' * k * g⁻¹) *
          diagEmb (diagGLF d_i 1)⁻¹) * componentRep P cl'
          = ((componentRep P cl')⁻¹ * diagEmb (diagGLF u_i 1) * componentRep P cl') * k * g⁻¹ *
              diagEmb (diagGLF d_i 1)⁻¹ * componentRep P cl' := by simp only [mul_assoc]
        _ = _ := by rw [hc1]
    have hB_left : (slDiag δ * slUpperRight β).1 = k_sl⁻¹.1 * M.1 := by
      have hb : k_sl⁻¹ * M = slDiag δ * slUpperRight β := by
        rw [hM_eq, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
      exact (congrArg (·.1) hb).symm.trans (Matrix.SpecialLinearGroup.coe_mul k_sl⁻¹ M)
    rw [hB_left, hM_left]; simp only [k_tot, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_assoc]; rfl
  have hδ_id : toFractionalIdeal δ =
      toFractionalIdeal (colIdele g) * toPrincipalIdeal (𝓞 F) F d_i⁻¹ * periodIdeal P cl' := by
    let c_unit : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F d_i⁻¹ * P.ϖ cl'
    have hcol_g : ∀ r : Fin 2, ((k_tot.1 * g⁻¹.1) r 0) * (c_unit : 𝔸ᶠ[𝓞 F, F]) =
        if r = 0 then (δ : 𝔸ᶠ[𝓞 F, F]) else 0 := fun r ↦ by
      have h0 := congrFun (congrFun hcol_rel r) 0
      have hcd : (diagEmb (diagGLF d_i (1 : Fˣ))⁻¹ * componentRep P cl').1 =
          !![(c_unit : 𝔸ᶠ[𝓞 F, F]), 0; 0, 1] := by
        have hd : (diagGLF d_i (1 : Fˣ))⁻¹ = diagGLF d_i⁻¹ 1 := by
          apply inv_eq_of_mul_eq_one_right; apply Units.ext
          refine Matrix.ext fun i1 j1 ↦ ?_; fin_cases i1 <;> fin_cases j1 <;> simp [diagGLF]
        rw [Matrix.GeneralLinearGroup.coe_mul, hd, componentRep_val_eq]
        refine Matrix.ext fun i1 j1 ↦ ?_
        fin_cases i1 <;> fin_cases j1 <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, diagEmb, diagGLF, c_unit, unitEmbedding]
      rw [hcd, Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_mul] at h0
      dsimp only [slDiag, slUpperRight] at h0
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      match r with
      | 0 =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_one, mul_zero, add_zero] at h0
        simp only [↓reduceIte]; exact h0
      | 1 =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_one, mul_zero, add_zero] at h0
        simp only [one_ne_zero, ↓reduceIte]; exact h0
    have hinv_col : ∀ v : HeightOneSpectrum (𝓞 F),
        Valued.v (invCol (g * k_tot⁻¹) 1 v) = 0 ∧
        Valued.v (invCol (g * k_tot⁻¹) 0 v) * Valued.v ((c_unit : 𝔸ᶠ[𝓞 F, F]) v) =
          Valued.v ((δ : 𝔸ᶠ[𝓞 F, F]) v) := fun v ↦ by
      have hgk : (g * k_tot⁻¹)⁻¹.1 = k_tot.1 * g⁻¹.1 := by
        rw [mul_inv_rev, inv_inv, Matrix.GeneralLinearGroup.coe_mul]
      have h1 : invCol (g * k_tot⁻¹) 1 v = 0 := by
        have hv := congrArg (fun a : 𝔸ᶠ[𝓞 F, F] ↦ a v) (hcol_g 1)
        change invCol (g * k_tot⁻¹) 1 v * (c_unit : 𝔸ᶠ[𝓞 F, F]) v = 0 at hv
        exact (mul_eq_zero.mp hv).resolve_right (coe_units_apply_ne_zero c_unit v)
      have h0 : invCol (g * k_tot⁻¹) 0 v * (c_unit : 𝔸ᶠ[𝓞 F, F]) v = (δ : 𝔸ᶠ[𝓞 F, F]) v := by
        simpa [invCol, hgk] using congrArg (fun a : 𝔸ᶠ[𝓞 F, F] ↦ a v) (hcol_g 0)
      exact ⟨by rw [h1, map_zero], by rw [← map_mul, h0]⟩
    have hcol_k : toFractionalIdeal (colIdele (g * k_tot⁻¹)) * toFractionalIdeal c_unit =
        toFractionalIdeal δ := by
      rw [← map_mul]
      refine toFractionalIdeal_eq_of_valued_eq fun v ↦ ?_
      rw [Units.val_mul, FiniteAdeleRing.mul_apply, map_mul, valued_colIdele,
        (hinv_col v).1, max_eq_left zero_le, (hinv_col v).2]
    rw [toFractionalIdeal_colIdele_mul_K1 (inv_mem hk_tot_mem) g] at hcol_k
    rw [← hcol_k]
    simp only [c_unit, map_mul, toFractionalIdeal_unitEmbedding, P.toFractionalIdeal_ϖ, mul_assoc]
    rfl
  exact ⟨δ, hδ_id, htend⟩

end IwasawaAux

end Lib.HilbertModularForms.Silliman.ThetaGeneric
