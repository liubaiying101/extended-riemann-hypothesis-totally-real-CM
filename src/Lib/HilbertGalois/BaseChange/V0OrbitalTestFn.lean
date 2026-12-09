module

public import Lib.HilbertGalois.BaseChange.V0OrbitalCompositeOpDefs
import Lib.HilbertGalois.BaseChange.LocalWildDoubleCosetDiag
import Lib.HilbertGalois.BaseChange.LocalWildNormHelpers
import Lib.HilbertGalois.BaseChange.LocalWildTestFn
import Lib.HilbertGalois.BaseChange.QuatGlobalNormHelpers
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTriv
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux1
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux2
import Lib.HilbertGalois.BaseChange.V0OrbitalTestFnAux
import Lib.HilbertGalois.BaseChange.V0OrderLevelSetupAux
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Orbital test function well-definedness and regularity for `U_{v₀}^{M_{v₀}}`

Proves `v0_testFnAux_regular` for all `M_v0 ≥ 1` (both even and odd!), avoiding `q₀` completely
via division-ring centrality of `D` and `D_L` and `scalar_not_mem_locMaxCompact_diag_doubleCoset`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois Matrix.GeneralLinearGroup
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section V0TestFn

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

theorem v0_testFnAux_scalar_triv {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    {σ : L ≃ₐ[F] L} (hσ_ord : orderOf σ = p)
    {w_v : New.FinPlace L} {hw_v : w_v.below F = v} (hw_v_q : w_v.q = v.q)
    {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F)
    (r_v0 : ℕ) (hr_v0 : 0 < r_v0) (hKF_v0 : S.K'_F_loc v₀ = locK1 v₀ r_v0)
    (w₁₀ : New.FinPlace L) (hw₁₀ : w₁₀.below F = v₀)
    (hw₁₀_split : ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = v₀ ∧ w₂.below F = v₀)
    (hKL_v0 : ∀ w : New.FinPlace L, w.below F = v₀ → S.K_L_loc w = locK1 w r_v0)
    (M_v0 M : ℕ) (M_aux : New.FinPlace F → ℕ)
    (T : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L)
    (hT : ∀ u ∈ T, u ∉ Q.S ∧ (w_pick u).below F = u ∧ w_pick u ∉ S.S_L ∧
      ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)
    (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u)) :
    let gF := heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_T
    let gL := heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T
    (∀ (u : New.FinPlace F) (z : (New.LocField u)ˣ),
      let Ku : Set (GL (Fin 2) (New.LocField u)) := S.K'_F_loc u
      scalar (Fin 2) z * gF u ∈ Ku * {gF u} * Ku → scalar (Fin 2) z ∈ S.K'_F_loc u) ∧
    (∀ (w : New.FinPlace L) (z : (New.LocField w)ˣ),
      let Kw : Set (GL (Fin 2) (New.LocField w)) := S.K_L_loc w
      scalar (Fin 2) z * gL w ∈ Kw * {gL w} * Kw → scalar (Fin 2) z ∈ S.K_L_loc w) := by
  classical
  have hT_unram : ∀ u ∈ T, u ∉ S.Ram_aux := fun u hu hram ↦
    (hT u hu).2.2.1 (((S.Ram_aux_props u hram).2.2.2.2.2.1 (w_pick u) (hT u hu).2.1) ▸
      (S.Ram_aux_props u hram).2.2.2.1)
  have hxL_val : Valued.v S.x_L.val = WithZero.exp (-1) := by
    rw [← valued_localNormAt_eq hw_v hw_v_q S.x_L, S.hx_L, hx]
  have hx_w10 : Valued.v (Units.map (New.locMap (algebraMap F L) hw₁₀).toMonoidHom
      (New.uniformizer v₀)).val = WithZero.exp (-1) := by
    have hbij := (split_place_structure S hp hdeg hσ_ord hw₁₀_split hw₁₀).2.2.2.1 w₁₀ hw₁₀
    exact (testFnAux_v_locMap_of_bijective hw₁₀ hw₁₀ hbij (New.uniformizer v₀).val).trans
      (New.v_uniformizer v₀)
  have h_one_dc : ∀ {G : Type} [Group G] (K : Subgroup G) (g : G),
      g ∈ (K : Set G) * {1} * (K : Set G) → g ∈ K := fun K g h ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := testFnAux_mem_doubleCoset.mp h; simpa using K.mul_mem ha hb
  refine ⟨?_, ?_⟩
  · intro u z Ku hz
    dsimp only [Ku, heckeLocalMatF_v0] at hz
    split_ifs at hz with hv0 hv hram huT
    · subst hv0; rw [hKF_v0] at hz ⊢
      exact testFnAux_scalar_mem_locK1 hr_v0 (locK1_doubleCoset_scalar_mem hr_v0
        (New.v_uniformizer u) ⟨_, ⟨1, one_mem _, _, rfl, rfl⟩, 1, one_mem _, by simp⟩ hz)
    · subst hv; obtain ⟨hU₂_u, hU₂_c, _, hKv⟩ := S.K'_F_loc_v; rw [hKv] at hz ⊢
      exact testFnAux_scalar_mem_locWildLevel hU₂_u hU₂_c (Subgroup.map_le_range _ _)
        (locWildLevel_doubleCoset_scalar_mem S.r'_pos hx hU₂_u hU₂_c
          ⟨_, ⟨1, one_mem _, _, rfl, rfl⟩, 1, one_mem _, by simp⟩ hz)
    · obtain ⟨_, _, _, _, hx_aux, _, _, _, _, hU₂_u, hU₂_c, hKu⟩ := S.Ram_aux_props u hram
      rw [hKu] at hz ⊢
      exact testFnAux_scalar_mem_locWildLevel hU₂_u hU₂_c (Subgroup.map_le_range _ _)
        (locWildLevel_doubleCoset_scalar_mem one_pos hx_aux hU₂_u hU₂_c
          ⟨_, ⟨1, one_mem _, _, rfl, rfl⟩, 1, one_mem _, by simp⟩ hz)
    · rw [(S.unram_off_SL u (hT u huT).1 (hT_unram u huT)).1] at hz ⊢
      exact testFnAux_scalar_mem_locMaxCompact_of_doubleCoset hz
    · simpa using h_one_dc (S.K'_F_loc u) _ hz
  · intro w z Kw hz
    dsimp only [Kw, heckeLocalMatL_v0] at hz
    split_ifs at hz with hw10 hwv hram huT
    · subst hw10; rw [hKL_v0 w hw₁₀] at hz ⊢
      exact testFnAux_scalar_mem_locK1 hr_v0 (locK1_doubleCoset_scalar_mem hr_v0 hx_w10
        ⟨_, ⟨1, one_mem _, _, rfl, rfl⟩, 1, one_mem _, by simp⟩ hz)
    · subst hwv; rw [S.K_L_loc_wv] at hz ⊢
      exact testFnAux_scalar_mem_locK1 S.r_w_pos (locK1_doubleCoset_scalar_mem S.r_w_pos hxL_val
        ⟨_, ⟨1, one_mem _, _, rfl, rfl⟩, 1, one_mem _, by simp⟩ hz)
    · have hKu := (S.Ram_aux_props (w.below F) hram.1).2.2.2.2.2.2.1
      rw [← hram.2] at hKu; rw [hKu] at hz ⊢
      have h_tr : ∀ {w' : New.FinPlace L} (hw' : w = w') (x' : (New.LocField w')ˣ),
          Valued.v x'.val = WithZero.exp (-1) →
          Valued.v (hw' ▸ x' : (New.LocField w)ˣ).val = WithZero.exp (-1) := by
        intro w' hw' x' hx'; subst hw'; exact hx'
      have h_dg : ∀ {w' : New.FinPlace L} (hw' : w = w') (x' : (New.LocField w')ˣ) (n : ℕ),
          hw' ▸ TauCeti.diagGL ![x' ^ n, 1] = TauCeti.diagGL ![(hw' ▸ x') ^ n, 1] := by
        intro w' hw' x' n; subst hw'; rfl
      rw [h_dg hram.2] at hz
      exact testFnAux_scalar_mem_locK1 one_pos (locK1_doubleCoset_scalar_mem one_pos
        (h_tr hram.2 _ (New.v_uniformizer _)) ⟨_, ⟨1, one_mem _, _, rfl, rfl⟩, 1, one_mem _, by simp⟩ hz)
    · rw [((S.unram_off_SL (w.below F) (hT _ huT.1).1 (hT_unram _ huT.1)).2.1 w rfl).2] at hz ⊢
      exact testFnAux_scalar_mem_locMaxCompact_of_doubleCoset hz
    · simpa using h_one_dc (S.K_L_loc w) _ hz

theorem v0_testFnAux_F_regular {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v}
    {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (hv₀_ne : v₀ ≠ v)
    (r_v0 : ℕ) (hKF_v0 : S.K'_F_loc v₀ = locK1 v₀ r_v0)
    (M_v0 : ℕ) (hM_v0 : 1 ≤ M_v0) (M : ℕ) (hM : S.r₀ ≤ M)
    (M_aux : New.FinPlace F → ℕ) (T : List (New.FinPlace F))
    (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    (γ : Q.D.Carrierˣ) (y : Q.D.QuatAdelic)
    (hy : ∀ u : New.FinPlace F, ∃ z : (New.LocField u)ˣ,
      let Ku : Set (GL (Fin 2) (New.LocField u)) := S.K'_F_loc u
      let gF := heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_T
      (scalar (Fin 2) z)⁻¹ * Units.map (Q.φ u).toMonoidHom
        (Q.D.evalAt u (y⁻¹ * Q.D.diagEmb γ * y)) ∈ Ku * {gF u} * Ku) :
    (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val ∧ γ.val.re ≠ 0 := by
  have hMv : S.r' ≤ M := le_trans (le_max_left _ _) (le_trans S.r₀_ge hM)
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
    have hsq0 : quatImSq γ.val = 0 := by
      have hnrd := quatNrd_eq_re_sq_sub_quatImSq γ.val
      have h4 : (4 : F) * quatImSq γ.val = 0 := by linear_combination 4 * hnrd + hsing
      exact mul_left_cancel₀ (by norm_num : (4 : F) ≠ 0) (h4.trans (mul_zero 4).symm)
    obtain ⟨hI, hJ, hK⟩ := im_eq_zero_of_quatImSq_eq_zero Q.D Q.D_def γ.val hsq0
    have hre_ne : γ.val.re ≠ 0 := fun hre ↦ γ.ne_zero (QuaternionAlgebra.ext hre hI hJ hK)
    let c : Fˣ := Units.mk0 γ.val.re hre_ne
    have hγc : γ = Units.map (algebraMap F Q.D.Carrier).toMonoidHom c :=
      Units.ext (QuaternionAlgebra.ext rfl hI hJ hK)
    have hcent : y⁻¹ * Q.D.diagEmb γ * y = Q.D.scalarAdelic (New.principalIdele c) := by
      have h1 : Q.D.diagEmb γ = Q.D.scalarAdelic (New.principalIdele c) := by
        rw [hγc]; exact Units.ext (QuaternionAlgebra.ext rfl rfl rfl rfl)
      rw [h1]
      have hcomm : Q.D.scalarAdelic (New.principalIdele c) * y =
          y * Q.D.scalarAdelic (New.principalIdele c) :=
        Units.ext (Algebra.commutes (New.principalIdele c).val y.val)
      rw [mul_assoc, hcomm, ← mul_assoc, inv_mul_cancel, one_mul]
    obtain ⟨z, hz⟩ := hy v₀
    simp only [heckeLocalMatF_v0, hKF_v0, hcent,
      testFnAux_proj_scalarAdelic, ← map_inv, ← map_mul] at hz
    obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := testFnAux_mem_doubleCoset.mp hz
    exact scalar_not_mem_locMaxCompact_diag_doubleCoset hM_v0 (New.v_uniformizer v₀) _
      (testFnAux_mem_doubleCoset.mpr ⟨k₁, locK1_le_locMaxCompact_v0 v₀ r_v0 hk₁,
        k₂, locK1_le_locMaxCompact_v0 v₀ r_v0 hk₂, heq⟩)
  · intro hre0
    obtain ⟨z, hz⟩ := hy v
    simp only [heckeLocalMatF_v0, hv₀_ne.symm] at hz
    obtain ⟨hU₂_u, hU₂_c, _, hKv⟩ := S.K'_F_loc_v; rw [hKv] at hz
    obtain ⟨h, μ₁, μ₂, _, hμ₂, _, hμ₁_v, hconj⟩ :=
      exists_locWildLevel_conj_diag S.r'_pos hMv hx hU₂_u hU₂_c (Subgroup.map_le_range _ _) hz
    have htr0 : (Units.map (Q.φ v).toMonoidHom (Q.D.evalAt v (y⁻¹ * Q.D.diagEmb γ * y))).val.trace = 0 := by
      simp only [map_mul, map_inv]
      rw [testFnAux_trace_conj_eq, (hdet_nrd v).2, hre0, mul_zero, map_zero]
    have htr2 : (h⁻¹ * ((scalar (Fin 2) z)⁻¹ * Units.map (Q.φ v).toMonoidHom
        (Q.D.evalAt v (y⁻¹ * Q.D.diagEmb γ * y))) * h).val.trace = 0 := by
      rw [testFnAux_trace_conj_eq, Units.val_mul, ← map_inv]
      exact testFnAux_trace_scalar_mul_eq_zero _ _ htr0
    rw [hconj, TauCeti.trace_diagGL, Fin.sum_univ_two] at htr2; simp at htr2
    have hv_sum : Valued.v (μ₁.val + μ₂.val) = 1 :=
      (Valuation.map_add_eq_of_lt_right Valued.v
        ((testFnAux_val_of_mul_inv_pow_eq_one hx hμ₁_v (le_trans S.r'_pos hMv)).trans_eq
          (hU₂_u _ hμ₂).symm)).trans (hU₂_u _ hμ₂)
    rw [htr2, map_zero] at hv_sum; exact zero_ne_one hv_sum

end V0TestFn
end Lib.HilbertGalois.BaseChange