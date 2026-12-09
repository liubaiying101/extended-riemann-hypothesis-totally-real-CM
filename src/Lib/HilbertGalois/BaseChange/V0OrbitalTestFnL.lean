module

public import Lib.HilbertGalois.BaseChange.V0OrbitalCompositeOpDefs
import Lib.HilbertGalois.BaseChange.LocalWildNormHelpers
import Lib.HilbertGalois.BaseChange.QuatBaseChangeOrder
import Lib.HilbertGalois.BaseChange.QuatGlobalNormHelpers
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTriv
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTrivAux
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux1
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux2
import Lib.HilbertGalois.BaseChange.V0OrbitalTestFnAux
import Lib.HilbertGalois.BaseChange.V0OrderLevelSetupAux
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Regularity of twisted orbital test functions on `L` for `U_{v₀}^{M_{v₀}}`
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois Matrix.GeneralLinearGroup
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section V0TestFnL

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

theorem v0_testFnAux_L_regular {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    {σ : L ≃ₐ[F] L} (hσ_ord : orderOf σ = p)
    {w_v : New.FinPlace L} {hw_v : w_v.below F = v} (hw_v_q : w_v.q = v.q)
    (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (hv₀_S : v₀ ∈ Q.S) (hv₀_ne : v₀ ≠ v) (r_v0 : ℕ)
    (w₁₀ : New.FinPlace L) (hw₁₀ : w₁₀.below F = v₀)
    (hw₁₀_split : ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = v₀ ∧ w₂.below F = v₀)
    (hKL_v0 : ∀ w : New.FinPlace L, w.below F = v₀ → S.K_L_loc w = locK1 w r_v0)
    (M_v0 : ℕ) (hM_v0 : 1 ≤ M_v0) (M : ℕ) (hM : S.r₀ ≤ M)
    (M_aux : New.FinPlace F → ℕ) (T : List (New.FinPlace F))
    (w_pick : New.FinPlace F → New.FinPlace L)
    (hT : ∀ u ∈ T, u ∉ Q.S ∧ (w_pick u).below F = u ∧ w_pick u ∉ S.S_L ∧
      ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)
    (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    (δ : (baseChangeQuat Q.D L).Carrierˣ) (y : (baseChangeQuat Q.D L).QuatAdelic)
    (hy : ∀ w : New.FinPlace L, ∃ z : (New.LocField w)ˣ,
      let Kw : Set (GL (Fin 2) (New.LocField w)) := S.K_L_loc w
      let gL := heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T
      (scalar (Fin 2) z)⁻¹ * Units.map (baseChangeFinSplit Q.D rfl (Q.φ (w.below F))).toMonoidHom
        ((baseChangeQuat Q.D L).evalAt w
          (y⁻¹ * (baseChangeQuat Q.D L).diagEmb δ * galoisAdelic Q.D σ y)) ∈
        Kw * {gL w} * Kw) :
    let N := globalTwistedNorm Q.D σ p δ
    (2 * N.val.re) ^ 2 ≠ 4 * quatNrd N.val ∧ N.val.re ≠ 0 := by
  classical
  dsimp only
  let D_L := baseChangeQuat Q.D L
  let φ_L : ∀ w : New.FinPlace L, D_L.atFinPlace w ≃ₐ[New.LocField w]
      Matrix (Fin 2) (Fin 2) (New.LocField w) :=
    fun w ↦ baseChangeFinSplit Q.D rfl (Q.φ (w.below F))
  let N := globalTwistedNorm Q.D σ p δ
  have hxL_val : Valued.v S.x_L.val = WithZero.exp (-1) := by
    rw [← valued_localNormAt_eq hw_v hw_v_q S.x_L, S.hx_L, hx]
  have hMw : S.r_w ≤ M := le_trans (le_max_right _ _) (le_trans S.r₀_ge hM)
  constructor
  · intro hsing
    have hsq0 : quatImSq N.val = 0 := by
      have hnrd := quatNrd_eq_re_sq_sub_quatImSq N.val
      have h4 : (4 : L) * quatImSq N.val = 0 := by linear_combination 4 * hnrd + hsing
      exact mul_left_cancel₀ (by norm_num : (4 : L) ≠ 0) (h4.trans (mul_zero 4).symm)
    obtain ⟨hI, hJ, hK⟩ := im_eq_zero_of_quatImSq_eq_zero D_L
      (baseChangeQuat_isDefiniteQuat Q.D Q.D_def) N.val hsq0
    have hre_ne : N.val.re ≠ 0 := fun hre ↦ N.ne_zero (QuaternionAlgebra.ext hre hI hJ hK)
    let c : Lˣ := Units.mk0 N.val.re hre_ne
    have hNc : N = Units.map (algebraMap L D_L.Carrier).toMonoidHom c :=
      Units.ext (QuaternionAlgebra.ext rfl hI hJ hK)
    obtain ⟨hstr_1, hstr_inj, _, hstr_bij, _⟩ :=
      split_place_structure S hp hdeg hσ_ord hw₁₀_split hw₁₀
    let w_i (i : Fin p) : New.FinPlace L := (New.FinPlace.comap σ.toRingHom)^[i.1] w₁₀
    have hw_i (i : Fin p) : (w_i i).below F = v₀ := hstr_1 i
    let e (i : Fin p) : New.LocField v₀ ≃+* New.LocField (w_i i) :=
      RingEquiv.ofBijective (New.locMap (algebraMap F L) (hw_i i)) (hstr_bij _ (hw_i i))
    have he_eq (i : Fin p) (t : New.LocField v₀) : e i t = New.locMap (algebraMap F L) (hw_i i) t := rfl
    have hcom_pow (n : ℕ) : New.FinPlace.comap (σ ^ n : L ≃ₐ[F] L).toRingHom w₁₀ =
        (New.FinPlace.comap σ.toRingHom)^[n] w₁₀ := by
      induction n with
      | zero => ext z; rfl
      | succ m ih => rw [Function.iterate_succ_apply', ← ih, pow_succ]; ext z; rfl
    have hcom_step (i : Fin p) : New.FinPlace.comap σ.toRingHom (w_i i) =
        w_i ⟨(i.1 + 1) % p, Nat.mod_lt _ hp.pos⟩ := by
      dsimp only [w_i]; rw [← Function.iterate_succ_apply' (New.FinPlace.comap σ.toRingHom) i.1 w₁₀]
      by_cases hlt : i.1 + 1 < p
      · rw [Nat.mod_eq_of_lt hlt]
      · have heqp : i.1 + 1 = p := by omega
        rw [Nat.succ_eq_add_one, heqp, Nat.mod_self, Function.iterate_zero, id_eq, ← hcom_pow p,
          ← hσ_ord, pow_orderOf_eq_one σ]; ext z; rfl
    have hloc_incl {w₀ w : New.FinPlace L} (hw₀ : w₀.below F = v₀) (hw : w.below F = v₀)
        {τ : L ≃ₐ[F] L} (hcom : New.FinPlace.comap τ.toRingHom w₀ = w) :
        (New.locMap τ.toRingHom hcom).comp (New.locMap (algebraMap F L) hw) =
          New.locMap (algebraMap F L) hw₀ :=
      RingHom.ext fun z ↦ (HeightOneSpectrum.denseRange_algebraMap F v₀).eq
        (fun a ↦ by simp [τ.commutes])
        ((New.continuous_locMap _ hcom).comp (New.continuous_locMap _ hw))
        (New.continuous_locMap _ hw₀) z
    let Y (i : Fin p) := Matrix.GeneralLinearGroup.map (e i).symm.toRingHom
      (Units.map (φ_L (w_i i)).toMonoidHom (D_L.evalAt (w_i i) y))
    let B (i : Fin p) := Matrix.GeneralLinearGroup.map (e i).symm.toRingHom
      (Units.map (φ_L (w_i i)).toMonoidHom (D_L.evalAt (w_i i) (D_L.diagEmb δ)))
    let A (i : Fin p) := Matrix.GeneralLinearGroup.map (e i).symm.toRingHom
      (Units.map (φ_L (w_i i)).toMonoidHom
        (D_L.evalAt (w_i i) (y⁻¹ * D_L.diagEmb δ * galoisAdelic Q.D σ y)))
    have hmap_comp_symm (i₀ i : Fin p) {τ : L ≃ₐ[F] L}
        (hcom : New.FinPlace.comap τ.toRingHom (w_i i₀) = w_i i)
        (g : GL (Fin 2) (New.LocField (w_i i))) :
        Matrix.GeneralLinearGroup.map (e i₀).symm.toRingHom
            (Matrix.GeneralLinearGroup.map (New.locMap τ.toRingHom hcom) g) =
          Matrix.GeneralLinearGroup.map (e i).symm.toRingHom g := by
      apply Units.ext; apply Matrix.ext; intro r s
      change (e i₀).symm (New.locMap τ.toRingHom hcom (g.val r s)) = (e i).symm (g.val r s)
      apply (e i₀).injective; rw [(e i₀).apply_symm_apply, he_eq i₀]
      have hc := RingHom.congr_fun (hloc_incl (hw_i i₀) (hw_i i) hcom) ((e i).symm (g.val r s))
      rw [RingHom.comp_apply, ← he_eq i, (e i).apply_symm_apply] at hc; exact hc
    have hgal_com (w₀ w₁ : New.FinPlace L) (τ : L ≃ₐ[F] L)
        (hcom : New.FinPlace.comap τ.toRingHom w₀ = w₁) (g : D_L.QuatAdelic) :
        Units.map (φ_L w₀).toMonoidHom (D_L.evalAt w₀ (galoisAdelic Q.D τ g)) =
          Matrix.GeneralLinearGroup.map (New.locMap τ.toRingHom hcom)
            (Units.map (φ_L w₁).toMonoidHom (D_L.evalAt w₁ g)) := by
      have h0 := baseChangeFinSplit_evalAt_galoisAdelic Q.D Q.φ τ w₀ g; cases hcom; exact h0
    have hA_eq (i : Fin p) : A i = (Y i)⁻¹ * B i * Y ⟨(i.1 + 1) % p, Nat.mod_lt _ hp.pos⟩ := by
      let j : Fin p := ⟨(i.1 + 1) % p, Nat.mod_lt _ hp.pos⟩
      have hgal_eval : Matrix.GeneralLinearGroup.map (e i).symm.toRingHom
          (Units.map (φ_L (w_i i)).toMonoidHom (D_L.evalAt (w_i i) (galoisAdelic Q.D σ y))) = Y j := by
        have hcom := hcom_step i
        rw [hgal_com (w_i i) (w_i j) σ hcom y]; exact hmap_comp_symm i j hcom _
      dsimp only [A, Y, B]; simp only [map_mul, map_inv] at hgal_eval ⊢; rw [hgal_eval]
    have hA_prod : (List.ofFn A).prod = (Y ⟨0, hp.pos⟩)⁻¹ * (List.ofFn B).prod * Y ⟨0, hp.pos⟩ := by
      have hAe : A = fun i ↦ (Y i)⁻¹ * B i * Y ⟨(i.1 + 1) % p, Nat.mod_lt _ hp.pos⟩ := funext hA_eq
      rw [hAe]; simpa [p.mod_self] using list_prod_telescope hp.pos Y B p le_rfl
    let i0 : Fin p := ⟨0, hp.pos⟩
    have hB_prod : (List.ofFn B).prod = Matrix.GeneralLinearGroup.map (e i0).symm.toRingHom
        (Units.map (φ_L w₁₀).toMonoidHom (D_L.evalAt w₁₀ (D_L.diagEmb N))) := by
      let eval0 : D_L.Carrierˣ →* GL (Fin 2) (New.LocField v₀) :=
        (Matrix.GeneralLinearGroup.map (e i0).symm.toRingHom).comp
          ((Units.map (φ_L w₁₀).toMonoidHom).comp ((D_L.evalAt w₁₀).comp D_L.diagEmb))
      have hB_coord (i : Fin p) : B i = eval0 (galoisCarrier Q.D (σ ^ i.1) δ) := by
        have hcom := hcom_pow i.1
        have hdiag : galoisAdelic Q.D (σ ^ i.1) (D_L.diagEmb δ) =
            D_L.diagEmb (galoisCarrier Q.D (σ ^ i.1) δ) :=
          Units.ext <| QuaternionAlgebra.ext (New.adeleMap_algebraMap _ _) (New.adeleMap_algebraMap _ _)
            (New.adeleMap_algebraMap _ _) (New.adeleMap_algebraMap _ _)
        have h1 := hgal_com w₁₀ (w_i i) (σ ^ i.1) hcom (D_L.diagEmb δ)
        rw [hdiag] at h1
        exact (hmap_comp_symm i0 i hcom _).symm.trans
          (congrArg (Matrix.GeneralLinearGroup.map (e i0).symm.toRingHom) h1.symm)
      have hgn (n : ℕ) : globalTwistedNorm Q.D σ n δ =
          (List.ofFn fun i : Fin n ↦ galoisCarrier Q.D (σ ^ i.1) δ).prod := by
        induction n with
        | zero => simp [globalTwistedNorm]
        | succ m ih =>
          have hpow (k : ℕ) : galoisCarrier Q.D σ (galoisCarrier Q.D (σ ^ k) δ) =
              galoisCarrier Q.D (σ ^ (k + 1)) δ := by ext <;> simp [galoisCarrier, pow_succ']
          rw [globalTwistedNorm, ih, List.ofFn_succ, List.prod_cons, map_list_prod, List.map_ofFn]
          simp only [Function.comp_def, hpow]; rfl
      rw [show List.ofFn B = (List.ofFn fun i : Fin p ↦ galoisCarrier Q.D (σ ^ i.1) δ).map eval0 by
        rw [List.map_ofFn]; exact congrArg List.ofFn (funext hB_coord), ← MonoidHom.map_list_prod, ← hgn]; rfl
    let rhs_c : (New.LocField v₀)ˣ :=
      Units.map (e i0).symm.toMonoidHom (show (New.LocField (w_i i0))ˣ from New.ideleAt w₁₀ (New.principalIdele c))
    have hdiag_N : (List.ofFn A).prod = scalar (Fin 2) rhs_c := by
      have h1 : D_L.diagEmb N = D_L.scalarAdelic (New.principalIdele c) := by
        rw [hNc]; exact Units.ext (QuaternionAlgebra.ext rfl rfl rfl rfl)
      rw [hA_prod, hB_prod, h1, testFnAux_proj_scalarAdelic]
      have hsc_e : Matrix.GeneralLinearGroup.map (e i0).symm.toRingHom
            (scalar (Fin 2) (New.ideleAt w₁₀ (New.principalIdele c))) = scalar (Fin 2) rhs_c :=
        Units.ext <| Matrix.ext fun r s ↦ by fin_cases r <;> fin_cases s <;> simp [coe_scalar, rhs_c] <;> rfl
      erw [hsc_e]; rw [mul_assoc, scalar_commute, ← mul_assoc, inv_mul_cancel, one_mul]
    choose z hz using fun i : Fin p ↦ hy (w_i i)
    have hA0_mem : ∃ k₁ k₂, k₁ ∈ locMaxCompact v₀ ∧ k₂ ∈ locMaxCompact v₀ ∧
        A i0 = scalar (Fin 2) (Units.map (e i0).symm.toMonoidHom (z i0)) *
          (k₁ * TauCeti.diagGL ![New.uniformizer v₀ ^ M_v0, 1] * k₂) := by
      have h0 := hz i0
      change (scalar (Fin 2) (z i0))⁻¹ * _ ∈ _ at h0
      have heq_w0 : heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T (w_i i0) =
          TauCeti.diagGL ![Units.map (New.locMap (algebraMap F L) hw₁₀).toMonoidHom
            (New.uniformizer v₀) ^ M_v0, 1] :=
        heckeLocalMatL_v0_at_w10 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T
      rw [heq_w0] at h0
      obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := testFnAux_mem_doubleCoset.mp h0
      let d0 : GL (Fin 2) (New.LocField (w_i i0)) :=
        TauCeti.diagGL ![Units.map (New.locMap (algebraMap F L) hw₁₀).toMonoidHom
          (New.uniformizer v₀) ^ M_v0, 1]
      have hdg : Matrix.GeneralLinearGroup.map (e i0).symm.toRingHom d0 =
          TauCeti.diagGL ![New.uniformizer v₀ ^ M_v0, 1] := by
        apply Units.ext; apply Matrix.ext; intro r s
        fin_cases r <;> fin_cases s <;> simp [d0, TauCeti.diagGL_apply]
        change (e i0).symm (e i0 (New.uniformizer v₀).val ^ M_v0) = (New.uniformizer v₀).val ^ M_v0
        rw [← map_pow, (e i0).symm_apply_apply]
      let k₁' : GL (Fin 2) (New.LocField (w_i i0)) := k₁
      let k₂' : GL (Fin 2) (New.LocField (w_i i0)) := k₂
      refine ⟨Matrix.GeneralLinearGroup.map (e i0).symm.toRingHom k₁',
        Matrix.GeneralLinearGroup.map (e i0).symm.toRingHom k₂',
        map_symm_locMaxCompact_of_bijective (hw_i i0) (e i0) (he_eq i0)
          (locK1_le_locMaxCompact_v0 (w_i i0) r_v0 (hKL_v0 (w_i i0) (hw_i i0) ▸ hk₁)),
        map_symm_locMaxCompact_of_bijective (hw_i i0) (e i0) (he_eq i0)
          (locK1_le_locMaxCompact_v0 (w_i i0) r_v0 (hKL_v0 (w_i i0) (hw_i i0) ▸ hk₂)), ?_⟩
      have hA0 : Units.map (φ_L (w_i i0)).toMonoidHom
            (D_L.evalAt (w_i i0) (y⁻¹ * D_L.diagEmb δ * galoisAdelic Q.D σ y)) =
          scalar (Fin 2) (z i0) * (k₁' * d0 * k₂') := by
        have heq' : (scalar (Fin 2) (z i0))⁻¹ * Units.map (φ_L (w_i i0)).toMonoidHom
            (D_L.evalAt (w_i i0) (y⁻¹ * D_L.diagEmb δ * galoisAdelic Q.D σ y)) = k₁' * d0 * k₂' := heq
        rw [← heq', ← mul_assoc, mul_inv_cancel, one_mul]
      have hA0' := congrArg (Matrix.GeneralLinearGroup.map (e i0).symm.toRingHom) hA0
      rw [map_mul (Matrix.GeneralLinearGroup.map (e i0).symm.toRingHom),
        map_mul (Matrix.GeneralLinearGroup.map (e i0).symm.toRingHom),
        map_mul (Matrix.GeneralLinearGroup.map (e i0).symm.toRingHom), hdg] at hA0'
      rw [show Matrix.GeneralLinearGroup.map (e i0).symm.toRingHom (scalar (Fin 2) (z i0)) =
          scalar (Fin 2) (Units.map (e i0).symm.toMonoidHom (z i0)) from
        Units.ext (Matrix.ext fun r s ↦ by fin_cases r <;> fin_cases s <;> simp [coe_scalar])] at hA0'
      exact hA0'
    have hAtail_mem : ∀ i : Fin p, i.1 ≠ 0 → ∃ m ∈ locMaxCompact v₀,
        A i = scalar (Fin 2) (Units.map (e i).symm.toMonoidHom (z i)) * m := fun i hi ↦ by
      have hi_mem := hz i
      have hne_w10 : w_i i ≠ w₁₀ := show w_i i ≠ w_i i0 from hstr_inj.ne (fun h ↦ hi (congrArg Fin.val h))
      have hne_wv : w_i i ≠ w_v := fun h ↦
        hv₀_ne ((hw_i i).symm.trans ((congrArg (New.FinPlace.below F) h).trans hw_v))
      have hnotR : (w_i i).below F ∉ S.Ram_aux := fun h ↦
        (S.Ram_aux_props _ h).1 ((hw_i i).symm ▸ hv₀_S)
      have hnotT : (w_i i).below F ∉ T := fun h ↦
        (hT _ h).1 ((hw_i i).symm ▸ hv₀_S)
      have h1_w : heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T (w_i i) = 1 :=
        heckeLocalMatL_v0_eq_one_off S (w := w_i i) (by
          simp only [heckeSupportL_v0, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, List.mem_toFinset, List.mem_map, not_or]
          refine ⟨⟨⟨hne_w10, hne_wv⟩,
            fun ⟨u', hu', h2⟩ ↦ hnotR (show (w_i i).below F ∈ S.Ram_aux from
              (h2 ▸ (S.Ram_aux_props u' hu').2.1 : (w_i i).below F = u') ▸ hu')⟩,
            fun ⟨u', hu', h2⟩ ↦ hnotT (show (w_i i).below F ∈ T from
              (h2 ▸ (hT u' hu').2.1 : (w_i i).below F = u') ▸ hu')⟩)
      dsimp only at hi_mem; rw [h1_w] at hi_mem
      obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := testFnAux_mem_doubleCoset.mp hi_mem
      rw [mul_one] at heq
      have hAi : Units.map (φ_L (w_i i)).toMonoidHom
            (D_L.evalAt (w_i i) (y⁻¹ * D_L.diagEmb δ * galoisAdelic Q.D σ y)) =
          scalar (Fin 2) (z i) * (k₁ * k₂) := by
        rw [← heq, ← mul_assoc, mul_inv_cancel, one_mul]
      have hAi' := congrArg (Matrix.GeneralLinearGroup.map (e i).symm.toRingHom) hAi
      simp only [map_mul] at hAi'
      rw [show Matrix.GeneralLinearGroup.map (e i).symm.toRingHom (scalar (Fin 2) (z i)) =
          scalar (Fin 2) (Units.map (e i).symm.toMonoidHom (z i)) from
        Units.ext (Matrix.ext fun r s ↦ by fin_cases r <;> fin_cases s <;> simp [coe_scalar])] at hAi'
      refine ⟨Matrix.GeneralLinearGroup.map (e i).symm.toRingHom (k₁ * k₂),
        map_symm_locMaxCompact_of_bijective (hw_i i) (e i) (he_eq i)
          (locK1_le_locMaxCompact_v0 (w_i i) r_v0 (hKL_v0 (w_i i) (hw_i i) ▸ mul_mem hk₁ hk₂)), ?_⟩
      simpa [A, map_mul] using hAi'
    have hp_pos := hp.pos
    choose k₁ k₂ hk₁ hk₂ hA0_eq using hA0_mem
    choose m_tail hm_tail hAtail_eq using fun j : Fin (p - 1) ↦
      hAtail_mem ⟨j.1 + 1, by omega⟩ (Nat.succ_ne_zero _)
    have htail_prod : ∀ l : List (Fin (p - 1)), ∃ u_l : (New.LocField v₀)ˣ, ∃ m_l ∈ locMaxCompact v₀,
        (l.map fun j ↦ A ⟨j.1 + 1, by omega⟩).prod = scalar (Fin 2) u_l * m_l := fun l ↦ by
      induction l with
      | nil => exact ⟨1, 1, one_mem _, by simp⟩
      | cons j l' ih =>
        obtain ⟨u', m', hm', hprod'⟩ := ih
        refine ⟨Units.map (e ⟨j.1 + 1, by omega⟩).symm.toMonoidHom (z ⟨j.1 + 1, by omega⟩) * u',
          m_tail j * m', mul_mem (hm_tail j) hm', ?_⟩
        rw [List.map_cons, List.prod_cons, hAtail_eq j, hprod', map_mul, mul_assoc]
        conv_lhs => rhs; rw [← mul_assoc (m_tail j), ← scalar_commute]
        simp only [mul_assoc]
    obtain ⟨u_t, m_t, hm_t, htail_eq⟩ := htail_prod (List.finRange (p - 1))
    have hofFn_split : List.ofFn A = A i0 :: (List.finRange (p - 1)).map fun j ↦ A ⟨j.1 + 1, by omega⟩ := by
      refine List.ext_getElem (by simp; omega) fun n hn1 hn2 ↦ ?_
      cases n with | zero => simp [i0] | succ m => simp
    have h2 : scalar (Fin 2) rhs_c =
        (scalar (Fin 2) (Units.map (e i0).symm.toMonoidHom (z i0)) * scalar (Fin 2) u_t) *
          (k₁ * TauCeti.diagGL ![New.uniformizer v₀ ^ M_v0, 1] * (k₂ * m_t)) := by
      rw [← hdiag_N, hofFn_split, List.prod_cons, hA0_eq, htail_eq]
      have hcomm1 : (k₁ * TauCeti.diagGL ![New.uniformizer v₀ ^ M_v0, 1] * k₂) * (scalar (Fin 2) u_t * m_t) =
          scalar (Fin 2) u_t * (k₁ * TauCeti.diagGL ![New.uniformizer v₀ ^ M_v0, 1] * (k₂ * m_t)) := by
        rw [← mul_assoc (k₁ * _ * k₂), ← scalar_commute, mul_assoc (scalar (Fin 2) u_t)]
        congr 1; simp only [mul_assoc]
      rw [mul_assoc (scalar (Fin 2) (Units.map (e i0).symm.toMonoidHom (z i0))), hcomm1, ← mul_assoc]
    have hsc_eq : scalar (Fin 2) ((Units.map (e i0).symm.toMonoidHom (z i0) * u_t)⁻¹ * rhs_c) =
        k₁ * TauCeti.diagGL ![New.uniformizer v₀ ^ M_v0, 1] * (k₂ * m_t) := by
      rw [map_mul, h2, ← mul_assoc, ← map_mul (scalar (Fin 2)), map_inv (scalar (Fin 2)),
        inv_mul_cancel, one_mul]
    exact scalar_not_mem_locMaxCompact_diag_doubleCoset hM_v0 (New.v_uniformizer v₀) _
      (testFnAux_mem_doubleCoset.mpr ⟨k₁, hk₁, k₂ * m_t, mul_mem hk₂ hm_t, hsc_eq⟩)
  · obtain ⟨z_v, hz_v⟩ := hy w_v
    have hgw_wv := heckeLocalMatL_v0_at_wv S v₀ w₁₀ hw₁₀
      (fun h ↦ hv₀_ne (hw₁₀.symm.trans ((congrArg (New.FinPlace.below F) h).trans hw_v)))
      M_v0 M M_aux T w_pick g_T
    dsimp only at hz_v; rw [hgw_wv, S.K_L_loc_wv] at hz_v
    obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := testFnAux_mem_doubleCoset.mp hz_v
    let A : GL (Fin 2) (New.LocField w_v) := k₁ * TauCeti.diagGL ![S.x_L ^ M, 1] * k₂
    have hA_dc : A ∈ (locK1 w_v S.r_w : Set (GL (Fin 2) (New.LocField w_v))) *
        {TauCeti.diagGL ![S.x_L ^ M, 1]} * (locK1 w_v S.r_w : Set (GL (Fin 2) (New.LocField w_v))) :=
      testFnAux_mem_doubleCoset.mpr ⟨k₁, hk₁, k₂, hk₂, rfl⟩
    have hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v :=
      hw_v_uniq _ ((charTrivAux_comap_below_eq σ w_v).trans hw_v)
    let σ_loc := New.locMap σ.toRingHom hw_fix
    have htr_ne := isUpperMod_locTwistedNorm_trace_ne_zero σ_loc (valued_locMap_sigma σ hw_fix)
      S.r_w_pos hMw hp.one_lt.le hxL_val hA_dc
    have hA_eq : Units.map (φ_L w_v).toMonoidHom
        (D_L.evalAt w_v (y⁻¹ * D_L.diagEmb δ * galoisAdelic Q.D σ y)) = scalar (Fin 2) z_v * A := by
      dsimp only [A]; rw [← heq, ← mul_assoc, mul_inv_cancel, one_mul]
    have hnorm_A := congrArg (locTwistedNorm σ_loc p) hA_eq
    rw [testFnAux_locTwistedNorm_scalar_mul] at hnorm_A
    let y_wv := Units.map (φ_L w_v).toMonoidHom (D_L.evalAt w_v y)
    let δ_wv := Units.map (φ_L w_v).toMonoidHom (D_L.evalAt w_v (D_L.diagEmb δ))
    have hgal_wv : Units.map (φ_L w_v).toMonoidHom (D_L.evalAt w_v (galoisAdelic Q.D σ y)) =
        Matrix.GeneralLinearGroup.map σ_loc y_wv := by
      have h0 (w' : New.FinPlace L) (hw' : New.FinPlace.comap σ.toRingHom w_v = w') :
          Units.map (φ_L w_v).toMonoidHom (D_L.evalAt w_v (galoisAdelic Q.D σ y)) =
            Matrix.GeneralLinearGroup.map (New.locMap σ.toRingHom hw')
              (Units.map (φ_L w').toMonoidHom (D_L.evalAt w' y)) := by
        have h1 := baseChangeFinSplit_evalAt_galoisAdelic Q.D Q.φ σ w_v y; cases hw'; exact h1
      exact h0 w_v hw_fix
    have hconj : locTwistedNorm σ_loc p (y_wv⁻¹ * δ_wv * Matrix.GeneralLinearGroup.map σ_loc y_wv) =
        y_wv⁻¹ * locTwistedNorm σ_loc p δ_wv * y_wv := by
      have hstep (n : ℕ) (a b : GL (Fin 2) (New.LocField w_v)) :
          locTwistedNorm σ_loc n (a⁻¹ * b * Matrix.GeneralLinearGroup.map σ_loc a) =
            a⁻¹ * locTwistedNorm σ_loc n b * Matrix.GeneralLinearGroup.map (σ_loc ^ n) a := by
        induction n with
        | zero =>
          simp only [locTwistedNorm, pow_zero, show Matrix.GeneralLinearGroup.map
            (1 : New.LocField w_v →+* New.LocField w_v) a = a from Units.ext (Matrix.ext fun r s ↦ rfl),
            mul_one, inv_mul_cancel]
        | succ m ih =>
          have hm : Matrix.GeneralLinearGroup.map σ_loc (Matrix.GeneralLinearGroup.map (σ_loc ^ m) a) =
              Matrix.GeneralLinearGroup.map (σ_loc ^ (m + 1)) a := by
            apply Units.ext; apply Matrix.ext; intro r s
            change σ_loc ((σ_loc ^ m) (a.val r s)) = (σ_loc ^ (m + 1)) (a.val r s)
            rw [pow_succ']; rfl
          rw [locTwistedNorm, ih, locTwistedNorm, map_mul, map_mul, map_inv, hm]
          simp only [mul_assoc, mul_inv_cancel_left]
      have h1 : Matrix.GeneralLinearGroup.map (σ_loc ^ p) y_wv = y_wv := by
        rw [locMap_sigma_pow_eq_one σ hσ_ord hw_fix]; ext r s; rfl
      rw [hstep, h1]
    have hN_wv : locTwistedNorm σ_loc p δ_wv = Units.map (φ_L w_v).toMonoidHom (D_L.evalAt w_v (D_L.diagEmb N)) := by
      have hstep (n : ℕ) : locTwistedNorm σ_loc n δ_wv =
          Units.map (φ_L w_v).toMonoidHom (D_L.evalAt w_v (D_L.diagEmb (globalTwistedNorm Q.D σ n δ))) := by
        induction n with
        | zero => simp [locTwistedNorm, globalTwistedNorm]
        | succ m ih =>
          rw [locTwistedNorm, globalTwistedNorm, map_mul, map_mul, map_mul, ih]
          congr 1; apply Units.ext
          have h1_fn (w' : New.FinPlace L) (hw' : New.FinPlace.comap σ.toRingHom w_v = w') :
              Units.map (φ_L w_v).toMonoidHom
                (D_L.evalAt w_v (galoisAdelic Q.D σ (D_L.diagEmb (globalTwistedNorm Q.D σ m δ)))) =
              Matrix.GeneralLinearGroup.map (New.locMap σ.toRingHom hw')
                (Units.map (φ_L w').toMonoidHom
                  (D_L.evalAt w' (D_L.diagEmb (globalTwistedNorm Q.D σ m δ)))) := by
            have hbase := baseChangeFinSplit_evalAt_galoisAdelic Q.D Q.φ σ w_v
              (D_L.diagEmb (globalTwistedNorm Q.D σ m δ))
            cases hw'; exact hbase
          have h1 := congrArg Units.val (h1_fn w_v hw_fix)
          have hdiag : galoisAdelic Q.D σ (D_L.diagEmb (globalTwistedNorm Q.D σ m δ)) =
              D_L.diagEmb (galoisCarrier Q.D σ (globalTwistedNorm Q.D σ m δ)) :=
            Units.ext <| QuaternionAlgebra.ext (New.adeleMap_algebraMap _ _) (New.adeleMap_algebraMap _ _)
              (New.adeleMap_algebraMap _ _) (New.adeleMap_algebraMap _ _)
          rw [← hdiag]; exact h1.symm
      exact hstep p
    have hlhs : (locTwistedNorm σ_loc p (Units.map (φ_L w_v).toMonoidHom
        (D_L.evalAt w_v (y⁻¹ * D_L.diagEmb δ * galoisAdelic Q.D σ y)))).val.trace =
        algebraMap L (New.LocField w_v) (2 * N.val.re) := by
      have hmul : Units.map (φ_L w_v).toMonoidHom (D_L.evalAt w_v (y⁻¹ * D_L.diagEmb δ * galoisAdelic Q.D σ y)) =
          y_wv⁻¹ * δ_wv * Matrix.GeneralLinearGroup.map σ_loc y_wv := by simp only [map_mul, map_inv, hgal_wv]; rfl
      rw [hmul, hconj, hN_wv, testFnAux_trace_conj_eq]
      have htd := testFnAux_algEquiv_trace_det_quat (φ_L w_v) (D_L.evalAt w_v (D_L.diagEmb N)).val
      have hev : (D_L.evalAt w_v (D_L.diagEmb N)).val = quatMap (algebraMap L (New.LocField w_v)) N.val :=
        QuaternionAlgebra.ext rfl rfl rfl rfl
      exact htd.1.trans (by rw [hev]; simp [quatTrd, quatMap, map_ofNat])
    intro hre0
    have htr0 := congrArg (fun m : GL (Fin 2) (New.LocField w_v) ↦ m.val.trace) hnorm_A
    rw [hlhs, hre0, mul_zero, map_zero] at htr0
    have hprod_tr : (scalar (Fin 2) (∏ i ∈ Finset.range p, Units.map (σ_loc ^ i).toMonoidHom z_v) *
        locTwistedNorm σ_loc p A).val.trace =
        (∏ i ∈ Finset.range p, Units.map (σ_loc ^ i).toMonoidHom z_v).val *
          (locTwistedNorm σ_loc p A).val.trace := by
      simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, coe_scalar, mul_add]
    rw [hprod_tr] at htr0
    exact htr_ne ((mul_eq_zero.mp htr0.symm).resolve_left (Units.ne_zero _))

end V0TestFnL
end Lib.HilbertGalois.BaseChange