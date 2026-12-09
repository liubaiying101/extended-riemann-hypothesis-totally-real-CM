module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalCompositeOp
public import Lib.HilbertGalois.BaseChange.QuatOrbitalTraceFormula
import Lib.HilbertGalois.BaseChange.LocalTameCosets
import Lib.HilbertGalois.BaseChange.LocalWildDoubleCosetDiag
import Lib.HilbertGalois.BaseChange.LocalWildNormHelpers
import Lib.HilbertGalois.BaseChange.LocalWildTestFn
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux1
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux2
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux3
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Test-function factorization and vanishing of singular / trace-zero classes

* `quatCentralTestFn_doubleCoset_eq_finprod_F`, `_L`: factorization into `∏ᶠ` of local test fns;
* `heckeLocalMat_scalar_and_regular`: scalar stability and vanishing of singular / trace-zero terms.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
  Matrix.GeneralLinearGroup
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section TestFn

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]
  {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
  {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
  {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ}

/-- Factorization of `quatCentralTestFn` for a single `S.K'_F`-double coset into `∏ᶠ u`. -/
theorem quatCentralTestFn_doubleCoset_eq_finprod_F (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (χ : (New.𝔸f F)ˣ →* ℂˣ) (hχ_open : IsOpen (χ.ker : Set (New.𝔸f F)ˣ))
    (hχ_K : ∀ z : (New.𝔸f F)ˣ, Q.D.scalarAdelic z ∈ S.K'_F → χ z = 1)
    (s : Finset (New.FinPlace F)) (g_loc : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    (hsupp : ∀ u, u ∉ s → g_loc u = 1)
    (hscal : ∀ (u : New.FinPlace F) (z : (New.LocField u)ˣ),
      let Ku : Set (GL (Fin 2) (New.LocField u)) := S.K'_F_loc u
      scalar (Fin 2) z * g_loc u ∈ Ku * {g_loc u} * Ku → scalar (Fin 2) z ∈ S.K'_F_loc u)
    (a : MonoidAlgebra ℂ Q.D.QuatAdelic)
    (ha : ∀ q : Q.D.QuatAdelic ⧸ S.K'_F, New.Variety.cosetFn S.K'_F a q =
      open scoped Classical in
      let KF : Set Q.D.QuatAdelic := S.K'_F
      if q.out ∈ KF * {quatFinProd Q.D Q.φ s g_loc} * KF then 1 else 0) (g : Q.D.QuatAdelic) :
    quatCentralTestFn Q.D S.K'_F χ a g =
      ∏ᶠ u : New.FinPlace F, localDoubleCosetTestFn (χ.comp (New.locIdele u)) (S.K'_F_loc u)
        (g_loc u) (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u g)) :=
  testFnAux_quatCentralTestFn_doubleCoset_eq_finprod Q.D S.K'_F Q.φ S.K'_F_loc
    (mem_K'_F_iff_and_isLocalLevelAt S).1 (restricted_prod_K'_F S).1 (restricted_prod_K'_F S).2
    χ hχ_open hχ_K s g_loc hsupp hscal a ha g

/-- Factorization of `quatCentralTestFn` for a single `S.K_L`-double coset into `∏ᶠ w`. -/
theorem quatCentralTestFn_doubleCoset_eq_finprod_L (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (χ : (New.𝔸f L)ˣ →* ℂˣ) (hχ_open : IsOpen (χ.ker : Set (New.𝔸f L)ˣ))
    (hχ_K : ∀ z : (New.𝔸f L)ˣ, (baseChangeQuat Q.D L).scalarAdelic z ∈ S.K_L → χ z = 1)
    (s : Finset (New.FinPlace L)) (g_loc : ∀ w : New.FinPlace L, GL (Fin 2) (New.LocField w))
    (hsupp : ∀ w, w ∉ s → g_loc w = 1)
    (hscal : ∀ (w : New.FinPlace L) (z : (New.LocField w)ˣ),
      let Kw : Set (GL (Fin 2) (New.LocField w)) := S.K_L_loc w
      scalar (Fin 2) z * g_loc w ∈ Kw * {g_loc w} * Kw → scalar (Fin 2) z ∈ S.K_L_loc w)
    (a : MonoidAlgebra ℂ (baseChangeQuat Q.D L).QuatAdelic)
    (ha : ∀ q : (baseChangeQuat Q.D L).QuatAdelic ⧸ S.K_L, New.Variety.cosetFn S.K_L a q =
      open scoped Classical in
      let KL : Set (baseChangeQuat Q.D L).QuatAdelic := S.K_L
      let g0 := quatFinProd (baseChangeQuat Q.D L)
        (fun w ↦ baseChangeFinSplit Q.D rfl (Q.φ (w.below F))) s g_loc
      if q.out ∈ KL * {g0} * KL then 1 else 0)
    (g : (baseChangeQuat Q.D L).QuatAdelic) :
    quatCentralTestFn (baseChangeQuat Q.D L) S.K_L χ a g =
      ∏ᶠ w : New.FinPlace L, localDoubleCosetTestFn (χ.comp (New.locIdele w)) (S.K_L_loc w)
        (g_loc w) (Units.map (baseChangeFinSplit Q.D rfl (Q.φ (w.below F))).toMonoidHom
          ((baseChangeQuat Q.D L).evalAt w g)) :=
  testFnAux_quatCentralTestFn_doubleCoset_eq_finprod (baseChangeQuat Q.D L) S.K_L
    (fun w ↦ baseChangeFinSplit Q.D rfl (Q.φ (w.below F))) S.K_L_loc
    (mem_K_L_iff_and_isLocalLevelAt S).1 (restricted_prod_K_L S).1 (restricted_prod_K_L S).2
    χ hχ_open hχ_K s g_loc hsupp hscal a ha g

/-- Scalar stability of `heckeLocalMatF` and `heckeLocalMatL` at every finite place, plus
vanishing of non-regular (`trd² = 4 nrd`) and trace-zero (`re = 0`) contributions on both sides. -/
theorem heckeLocalMat_scalar_and_regular (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (hσ_ord : orderOf σ = p) (hw_v_q : w_v.q = v.q)
    (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    (hx : Valued.v x.val = WithZero.exp (-1)) (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (q₀ : New.FinPlace F) (w_q₀ : New.FinPlace L) (hq₀_S : q₀ ∉ Q.S)
    (hq₀_SL : ∀ w : New.FinPlace L, w.below F = q₀ → w ∉ S.S_L ∧ w.q = q₀.q)
    (hq₀_split : ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = q₀ ∧ w₂.below F = q₀)
    (hw_q₀ : w_q₀.below F = q₀) (M : ℕ) (hM : S.r₀ ≤ M)
    (M_aux : New.FinPlace F → ℕ) (hM_aux : ∀ u ∈ S.Ram_aux, 1 ≤ M_aux u)
    (T : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L)
    (hT : ∀ u ∈ T, u ∉ Q.S ∧ u ≠ q₀ ∧ (w_pick u).below F = u ∧ (w_pick u).q = u.q ∧
      w_pick u ∉ S.S_L ∧ ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)
    (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u)) :
    let gF := heckeLocalMatF S q₀ M M_aux T g_T
    let gL := heckeLocalMatL S w_q₀ M M_aux T w_pick g_T
    (∀ (u : New.FinPlace F) (z : (New.LocField u)ˣ),
      let Ku : Set (GL (Fin 2) (New.LocField u)) := S.K'_F_loc u
      scalar (Fin 2) z * gF u ∈ Ku * {gF u} * Ku → scalar (Fin 2) z ∈ S.K'_F_loc u) ∧
    (∀ (w : New.FinPlace L) (z : (New.LocField w)ˣ),
      let Kw : Set (GL (Fin 2) (New.LocField w)) := S.K_L_loc w
      scalar (Fin 2) z * gL w ∈ Kw * {gL w} * Kw → scalar (Fin 2) z ∈ S.K_L_loc w) ∧
    (∀ (γ : Q.D.Carrierˣ) (y : Q.D.QuatAdelic),
      (∀ u : New.FinPlace F, ∃ z : (New.LocField u)ˣ,
        let Ku : Set (GL (Fin 2) (New.LocField u)) := S.K'_F_loc u
        (scalar (Fin 2) z)⁻¹ * Units.map (Q.φ u).toMonoidHom
          (Q.D.evalAt u (y⁻¹ * Q.D.diagEmb γ * y)) ∈ Ku * {gF u} * Ku) →
      (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val ∧ γ.val.re ≠ 0) ∧
    (∀ (δ : (baseChangeQuat Q.D L).Carrierˣ) (y : (baseChangeQuat Q.D L).QuatAdelic),
      (∀ w : New.FinPlace L, ∃ z : (New.LocField w)ˣ,
        let Kw : Set (GL (Fin 2) (New.LocField w)) := S.K_L_loc w
        (scalar (Fin 2) z)⁻¹ * Units.map (baseChangeFinSplit Q.D rfl (Q.φ (w.below F))).toMonoidHom
          ((baseChangeQuat Q.D L).evalAt w
            (y⁻¹ * (baseChangeQuat Q.D L).diagEmb δ * galoisAdelic Q.D σ y)) ∈
          Kw * {gL w} * Kw) →
      let N := globalTwistedNorm Q.D σ p δ
      (2 * N.val.re) ^ 2 ≠ 4 * quatNrd N.val ∧ N.val.re ≠ 0) := by
  classical
  have _ := hM_aux
  have hq₀_ram : q₀ ∉ S.Ram_aux := fun h ↦
    (hq₀_SL (S.w_aux q₀) (S.Ram_aux_props q₀ h).2.1).1 (S.Ram_aux_props q₀ h).2.2.2.1
  have hq₀_unram := S.unram_off_SL q₀ hq₀_S hq₀_ram
  have hT_unram : ∀ u ∈ T, u ∉ S.Ram_aux := fun u hu hram ↦
    (hT u hu).2.2.2.2.1 (((S.Ram_aux_props u hram).2.2.2.2.2.1 (w_pick u) (hT u hu).2.2.1) ▸
      (S.Ram_aux_props u hram).2.2.2.1)
  have hxL_val : Valued.v S.x_L.val = WithZero.exp (-1) := by
    rw [← valued_localNormAt_eq hw_v hw_v_q S.x_L, S.hx_L, hx]
  have h_one_dc : ∀ {G : Type} [Group G] (K : Subgroup G) (g : G),
      g ∈ (K : Set G) * {1} * (K : Set G) → g ∈ K := by
    intro G _ K g h; obtain ⟨a, ha, b, hb, rfl⟩ := testFnAux_mem_doubleCoset.mp h; simpa using K.mul_mem ha hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u z Ku hz
    dsimp only [Ku, heckeLocalMatF] at hz
    split_ifs at hz with hq hv hram huT
    · subst hq; rw [hq₀_unram.1] at hz ⊢; exact testFnAux_scalar_mem_locMaxCompact_of_doubleCoset hz
    · subst hv; dsimp only at hz
      obtain ⟨hU₂_u, hU₂_c, _, hKv⟩ := S.K'_F_loc_v; rw [hKv] at hz ⊢
      exact testFnAux_scalar_mem_locWildLevel hU₂_u hU₂_c (Subgroup.map_le_range _ _)
        (locWildLevel_doubleCoset_scalar_mem S.r'_pos hx hU₂_u hU₂_c
          ⟨_, ⟨1, one_mem _, _, rfl, rfl⟩, 1, one_mem _, by simp⟩ hz)
    · obtain ⟨_, _, _, _, hx_aux, _, _, hwu, _, hU₂_u, hU₂_c, hKu⟩ := S.Ram_aux_props u hram
      rw [hKu] at hz ⊢
      exact testFnAux_scalar_mem_locWildLevel hU₂_u hU₂_c (Subgroup.map_le_range _ _)
        (locWildLevel_doubleCoset_scalar_mem one_pos hx_aux hU₂_u hU₂_c
          ⟨_, ⟨1, one_mem _, _, rfl, rfl⟩, 1, one_mem _, by simp⟩ hz)
    · rw [(S.unram_off_SL u (hT u huT).1 (hT_unram u huT)).1] at hz ⊢
      exact testFnAux_scalar_mem_locMaxCompact_of_doubleCoset hz
    · simpa using h_one_dc (S.K'_F_loc u) _ hz
  · intro w z Kw hz
    dsimp only [Kw, heckeLocalMatL] at hz
    split_ifs at hz with hq hwv hram huT
    · subst hq; rw [(hq₀_unram.2.1 w hw_q₀).2] at hz ⊢; exact testFnAux_scalar_mem_locMaxCompact_of_doubleCoset hz
    · subst hwv; dsimp only at hz; rw [S.K_L_loc_wv] at hz ⊢
      exact testFnAux_scalar_mem_locK1 S.r_w_pos (locK1_doubleCoset_scalar_mem S.r_w_pos hxL_val
        ⟨_, ⟨1, one_mem _, _, rfl, rfl⟩, 1, one_mem _, by simp⟩ hz)
    · have hKu := (S.Ram_aux_props (w.below F) hram.1).2.2.2.2.2.2.1
      rw [← hram.2] at hKu; rw [hKu] at hz ⊢
      exact testFnAux_scalar_mem_locK1 one_pos (locK1_doubleCoset_scalar_mem one_pos (New.v_uniformizer _)
        ⟨_, ⟨1, one_mem _, _, rfl, rfl⟩, 1, one_mem _, by simp⟩ hz)
    · rw [((S.unram_off_SL (w.below F) (hT _ huT.1).1 (hT_unram _ huT.1)).2.1 w rfl).2] at hz ⊢
      exact testFnAux_scalar_mem_locMaxCompact_of_doubleCoset hz
    · simpa using h_one_dc (S.K_L_loc w) _ hz
  · intro γ y hy
    have hq₀_ne_v : q₀ ≠ v := fun h ↦ hq₀_S (h ▸ Q.v_mem_S)
    have hdet_nrd : ∀ u, (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))).val.det =
        algebraMap F (New.LocField u) (quatNrd γ.val) ∧
        (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))).val.trace =
          algebraMap F (New.LocField u) (2 * γ.val.re) := fun u ↦ by
      have htd := testFnAux_algEquiv_trace_det_quat (Q.φ u) (Q.D.evalAt u (Q.D.diagEmb γ)).val
      have hev : (Q.D.evalAt u (Q.D.diagEmb γ)).val = quatMap (algebraMap F (New.LocField u)) γ.val :=
        QuaternionAlgebra.ext rfl rfl rfl rfl
      exact ⟨htd.2.trans (by rw [hev]; simp [quatNrd, quatMap]),
        htd.1.trans (by rw [hev]; simp [quatTrd, quatMap, map_ofNat])⟩
    constructor
    · intro hsing
      have hnrd : quatNrd γ.val = γ.val.re ^ 2 :=
        mul_left_cancel₀ (by norm_num) (by linear_combination -hsing : (4 : F) * quatNrd γ.val = 4 * γ.val.re ^ 2)
      obtain ⟨z, hz⟩ := hy q₀
      simp only [heckeLocalMatF, ↓reduceIte, hq₀_unram.1] at hz
      obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := testFnAux_mem_doubleCoset.mp hz
      have hdet := congrArg (fun m : GL (Fin 2) (New.LocField q₀) ↦ Valued.v m.val.det) heq
      have hdet_lhs : ((scalar (Fin 2) z)⁻¹ * Units.map (Q.φ q₀).toMonoidHom
          (Q.D.evalAt q₀ (y⁻¹ * Q.D.diagEmb γ * y))).val.det =
          (z.val⁻¹ * algebraMap F (New.LocField q₀) γ.val.re) ^ 2 := by
        rw [Units.val_mul, Matrix.det_mul, show Units.map (Q.φ q₀).toMonoidHom
            (Q.D.evalAt q₀ (y⁻¹ * Q.D.diagEmb γ * y)) = (Units.map (Q.φ q₀).toMonoidHom
            (Q.D.evalAt q₀ y))⁻¹ * Units.map (Q.φ q₀).toMonoidHom (Q.D.evalAt q₀ (Q.D.diagEmb γ)) *
            Units.map (Q.φ q₀).toMonoidHom (Q.D.evalAt q₀ y) by simp [map_mul, map_inv],
          testFnAux_det_conj_eq, (hdet_nrd q₀).1, hnrd, map_pow,
          show ((scalar (Fin 2) z)⁻¹).val.det = (z.val⁻¹) ^ 2 by rw [← map_inv]; simp [coe_scalar, sq]]
        ring
      rw [hdet_lhs, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, Valuation.map_mul,
        Valuation.map_mul, (entries_of_mem_locMaxCompact hk₁).2, (entries_of_mem_locMaxCompact hk₂).2,
        one_mul, mul_one, TauCeti.diagGL_coe, Matrix.det_diagonal, Fin.prod_univ_two,
        Valuation.map_pow] at hdet
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Units.val_one,
        mul_one, New.v_uniformizer] at hdet
      exact testFnAux_not_sq_eq_exp_neg_one hdet
    · intro hre0
      obtain ⟨z, hz⟩ := hy v
      simp only [heckeLocalMatF, hq₀_ne_v.symm, ↓reduceIte, ↓reduceDIte] at hz
      obtain ⟨hU₂_u, hU₂_c, _, hKv⟩ := S.K'_F_loc_v; rw [hKv] at hz
      have hMv : S.r' ≤ M := le_trans (le_max_left _ _) (le_trans S.r₀_ge hM)
      obtain ⟨h, μ₁, μ₂, _, hμ₂, _, hμ₁_v, hconj⟩ :=
        exists_locWildLevel_conj_diag S.r'_pos hMv hx hU₂_u hU₂_c (Subgroup.map_le_range _ _) hz
      have htr0 : (Units.map (Q.φ v).toMonoidHom (Q.D.evalAt v (y⁻¹ * Q.D.diagEmb γ * y))).val.trace = 0 := by
        simp only [map_mul, map_inv]; rw [testFnAux_trace_conj_eq, (hdet_nrd v).2, hre0, mul_zero, map_zero]
      have htr2 : (h⁻¹ * ((scalar (Fin 2) z)⁻¹ * Units.map (Q.φ v).toMonoidHom
          (Q.D.evalAt v (y⁻¹ * Q.D.diagEmb γ * y))) * h).val.trace = 0 := by
        rw [testFnAux_trace_conj_eq, Units.val_mul, ← map_inv]; exact testFnAux_trace_scalar_mul_eq_zero _ _ htr0
      rw [hconj, TauCeti.trace_diagGL, Fin.sum_univ_two] at htr2; simp at htr2
      have hv_sum : Valued.v (μ₁.val + μ₂.val) = 1 :=
        (Valuation.map_add_eq_of_lt_right Valued.v
          ((testFnAux_val_of_mul_inv_pow_eq_one hx hμ₁_v (le_trans S.r'_pos hMv)).trans_eq (hU₂_u _ hμ₂).symm)).trans
          (hU₂_u _ hμ₂)
      rw [htr2, map_zero] at hv_sum; exact zero_ne_one hv_sum
  · intro δ y hy
    exact testFnAux_heckeLocalMatL_regular hp hdeg hσ_ord hw_v_q hw_v_uniq hx S q₀ w_q₀ hq₀_S
      hq₀_SL hq₀_split hw_q₀ M hM M_aux T w_pick hT g_T δ y hy

end TestFn
end Lib.HilbertGalois.BaseChange
