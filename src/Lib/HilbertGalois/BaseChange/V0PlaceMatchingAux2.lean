module

public import Lib.HilbertGalois.BaseChange.V0OrbitalCompositeOpDefs
import Lib.HilbertGalois.BaseChange.LocalUnramHelpers
import Lib.HilbertGalois.BaseChange.LocalUnramSplitHelpers
import Lib.HilbertGalois.BaseChange.LocalUnramTestFn
import Lib.HilbertGalois.BaseChange.LocalWildOrbitalHelpers
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTriv
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalProd
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalSupport
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux2
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Inert split zero-orbital helper for `V0PlaceMatching`
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section V0PlaceMatchingAux2

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

omit [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L] in
lemma v0_inert_split_orbitalSum_zero_of_not_dvd
    {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u)
    {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p) (hw_inert : w.q = u.q ^ p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    (ω_u : (New.LocField u)ˣ →* ℂˣ)
    (γ_u : GL (Fin 2) (New.LocField u)) (δ_w : GL (Fin 2) (New.LocField w))
    (hloc : IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ_w γ_u)
    {h_u : GL (Fin 2) (New.LocField u)} {μ₁ μ₂ : (New.LocField u)ˣ}
    (hμ_ne : μ₁ ≠ μ₂) (hdiag : h_u⁻¹ * γ_u * h_u = TauCeti.diagGL ![μ₁, μ₂])
    (hdvd : ¬ (2 * (p : ℤ)) ∣ (Valued.v γ_u.val.det).log) :
    localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (locMaxCompact u)
      (localDoubleCosetTestFn ω_u (locMaxCompact u) 1) γ_u = 0 := by
  classical
  by_contra hO_ne
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : DoubleCoset.Quotient
      (locCentralizer γ_u : Set (GL (Fin 2) (New.LocField u)))
      ((locCenter u ⊔ locMaxCompact u : Subgroup (GL (Fin 2) (New.LocField u))) :
        Set (GL (Fin 2) (New.LocField u))),
      localDoubleCosetTestFn ω_u (locMaxCompact u) 1 (q₀.out⁻¹ * γ_u * q₀.out) ≠ 0 := by
    by_contra! h0; apply hO_ne; dsimp only [localOrbitalSum]
    exact finsum_eq_zero_of_forall_eq_zero fun q ↦ mul_eq_zero_of_right _ (h0 q)
  obtain ⟨z₀, hz₀⟩ := exists_of_localDoubleCosetTestFn_ne_zero hq₀
  have hk₀ : (Matrix.GeneralLinearGroup.scalar (Fin 2) z₀)⁻¹ *
      (q₀.out⁻¹ * γ_u * q₀.out) ∈ locMaxCompact u := by
    obtain ⟨_, ⟨k₁, hk₁, x2, hx2, h12⟩, k₂, hk₂, hg⟩ := hz₀
    obtain rfl := Set.mem_singleton_iff.mp hx2
    simp only [← h12, mul_one] at hg
    rw [← hg]
    exact mul_mem hk₁ hk₂
  obtain ⟨hent, hdet_k0⟩ := (locMaxCompact_mem_iff _).mp hk₀
  have hconj_z : (q₀.out⁻¹ * h_u)⁻¹ *
      ((Matrix.GeneralLinearGroup.scalar (Fin 2) z₀)⁻¹ * (q₀.out⁻¹ * γ_u * q₀.out)) *
      (q₀.out⁻¹ * h_u) = TauCeti.diagGL ![z₀⁻¹ * μ₁, z₀⁻¹ * μ₂] := by
    have hsc (g : GL (Fin 2) (New.LocField u)) :
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z₀)⁻¹ * g =
          g * (Matrix.GeneralLinearGroup.scalar (Fin 2) z₀)⁻¹ := Units.ext <| by
      rw [Units.val_mul, Units.val_mul, ← map_inv, Matrix.GeneralLinearGroup.coe_scalar]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    calc (q₀.out⁻¹ * h_u)⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) z₀)⁻¹ *
            (q₀.out⁻¹ * γ_u * q₀.out)) * (q₀.out⁻¹ * h_u)
        = ((q₀.out⁻¹ * h_u)⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) z₀)⁻¹) *
            (q₀.out⁻¹ * γ_u * q₀.out) * (q₀.out⁻¹ * h_u) := by simp only [mul_assoc]
      _ = ((Matrix.GeneralLinearGroup.scalar (Fin 2) z₀)⁻¹ * (q₀.out⁻¹ * h_u)⁻¹) *
            (q₀.out⁻¹ * γ_u * q₀.out) * (q₀.out⁻¹ * h_u) := by rw [← hsc]
      _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) z₀)⁻¹ *
            ((q₀.out⁻¹ * h_u)⁻¹ * (q₀.out⁻¹ * γ_u * q₀.out) * (q₀.out⁻¹ * h_u)) := by simp only [mul_assoc]
      _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) z₀)⁻¹ * (h_u⁻¹ * γ_u * h_u) := by
          congr 1; simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
      _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) z₀)⁻¹ * TauCeti.diagGL ![μ₁, μ₂] := by rw [hdiag]
      _ = TauCeti.diagGL ![z₀⁻¹ * μ₁, z₀⁻¹ * μ₂] := Units.ext <| by
          rw [Units.val_mul, ← map_inv, Matrix.GeneralLinearGroup.coe_scalar]
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have htr_le : Valued.v ((z₀⁻¹ * μ₁).val + (z₀⁻¹ * μ₂).val) ≤ 1 := by
    have htr_eq : (z₀⁻¹ * μ₁).val + (z₀⁻¹ * μ₂).val =
        ((Matrix.GeneralLinearGroup.scalar (Fin 2) z₀)⁻¹ *
          (q₀.out⁻¹ * γ_u * q₀.out)).val.trace := by
      have := congrArg (fun m : GL (Fin 2) (New.LocField u) ↦ m.val.trace) hconj_z
      rw [testFnAux_trace_conj_eq] at this
      simpa [Matrix.trace_fin_two, TauCeti.diagGL_apply] using this.symm
    rw [htr_eq, Matrix.trace_fin_two]
    exact (Valuation.map_add _ _ _).trans (max_le (hent 0 0) (hent 1 1))
  have hdet_conj (g x : GL (Fin 2) (New.LocField u)) : (x⁻¹ * g * x).val.det = g.val.det := by
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]
  have hdet_eq1 : Valued.v ((z₀⁻¹ * μ₁).val * (z₀⁻¹ * μ₂).val) = 1 := by
    have hdt_eq : (z₀⁻¹ * μ₁).val * (z₀⁻¹ * μ₂).val =
        ((Matrix.GeneralLinearGroup.scalar (Fin 2) z₀)⁻¹ *
          (q₀.out⁻¹ * γ_u * q₀.out)).val.det := by
      have hd1 := congrArg (fun m : GL (Fin 2) (New.LocField u) ↦ m.val.det) hconj_z
      rw [hdet_conj] at hd1
      simpa [Matrix.det_fin_two, TauCeti.diagGL_apply] using hd1.symm
    rw [hdt_eq]; exact hdet_k0
  have hv_zmu : Valued.v (z₀⁻¹ * μ₁).val = Valued.v (z₀⁻¹ * μ₂).val := by
    rcases lt_trichotomy (Valued.v (z₀⁻¹ * μ₁).val) (Valued.v (z₀⁻¹ * μ₂).val) with h | h | h
    · have hb : Valued.v (z₀⁻¹ * μ₂).val ≤ 1 := by
        rwa [Valuation.map_add_eq_of_lt_right Valued.v h] at htr_le
      have hm : Valued.v ((z₀⁻¹ * μ₁).val * (z₀⁻¹ * μ₂).val) < 1 := by
        rw [Valuation.map_mul]
        exact (mul_le_of_le_one_right zero_le hb).trans_lt (h.trans_le hb)
      exact absurd hdet_eq1 hm.ne
    · exact h
    · have ha : Valued.v (z₀⁻¹ * μ₁).val ≤ 1 := by
        rwa [Valuation.map_add_eq_of_lt_left Valued.v h] at htr_le
      have hm : Valued.v ((z₀⁻¹ * μ₁).val * (z₀⁻¹ * μ₂).val) < 1 := by
        rw [Valuation.map_mul]
        exact (mul_le_of_le_one_left zero_le ha).trans_lt (h.trans_le ha)
      exact absurd hdet_eq1 hm.ne
  have hv_mu : Valued.v μ₁.val = Valued.v μ₂.val := by
    simpa [Valuation.map_mul] using hv_zmu
  have hnorm₀ : IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ_w (TauCeti.diagGL ![μ₁, μ₂]) := by
    obtain ⟨y_w, hy_w⟩ := hloc
    refine ⟨y_w * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) h_u, ?_⟩
    rw [mul_inv_rev, show ((Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) h_u)⁻¹ *
        y_w⁻¹) * locTwistedNorm (New.locMap σ.toRingHom hw_fix) p δ_w *
        (y_w * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) h_u) =
      (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) h_u)⁻¹ *
        (y_w⁻¹ * locTwistedNorm (New.locMap σ.toRingHom hw_fix) p δ_w * y_w) *
        Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) h_u by group,
      hy_w, ← map_inv, ← map_mul, ← map_mul, hdiag]
  obtain ⟨_, α₁, _, hα₁, _, _⟩ :=
    unram_exists_diag_twisted_conj_of_split_norm hw hp hdeg σ hσ_ord hw_fix hμ_ne hnorm₀
  have hdet_γ : γ_u.val.det = μ₁.val * μ₂.val := by
    have hd := congrArg (fun m : GL (Fin 2) (New.LocField u) ↦ m.val.det) hdiag
    rw [hdet_conj] at hd
    simpa [Matrix.det_fin_two, TauCeti.diagGL_apply] using hd
  have hlog_v : Valued.v γ_u.val.det = (Valued.v α₁.val) ^ (2 * p) := by
    rw [hdet_γ, Valuation.map_mul, ← hv_mu, ← sq, ← hα₁, unram_v_localNormAt hw hw_inert,
      ← pow_mul, mul_comm p 2]
  have hlog_pow (z : WithZero (Multiplicative ℤ)) (hz : z ≠ 0) (m : ℕ) :
      (z ^ m).log = (m : ℤ) * z.log := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, WithZero.log_mul (pow_ne_zero _ hz) hz, ih]
      push_cast; ring
  apply hdvd
  rw [hlog_v, hlog_pow _ (Valued.v.ne_zero_iff.mpr α₁.ne_zero) (2 * p)]
  exact ⟨(Valued.v α₁.val).log, by push_cast; ring⟩

lemma v0_finite_mulSupport_OF {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v}
    {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (M_v0 M : ℕ) (M_aux : New.FinPlace F → ℕ)
    (T : List (New.FinPlace F)) (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    (γ : Q.D.Carrierˣ) (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val) :
    (Function.mulSupport fun u : New.FinPlace F ↦
      let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
      localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
        (localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u)
          (heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_T u)) γ_u).Finite := by
  classical
  let γ_of (u : New.FinPlace F) : GL (Fin 2) (New.LocField u) :=
    Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
  let Δ : F := (2 * γ.val.re) ^ 2 - 4 * quatNrd γ.val
  have hΔ0 : Δ ≠ 0 := sub_ne_zero.mpr hreg
  have h5 : ∀ᶠ u in Filter.cofinite, Valued.v (algebraMap F (New.LocField u) Δ) = 1 :=
    ((algebraMap F (New.𝔸f F) Δ).2.and (algebraMap F (New.𝔸f F) Δ⁻¹).2).mono fun u ⟨ha, hb⟩ ↦ by
      have ha' : Valued.v (algebraMap F (New.LocField u) Δ) ≤ 1 := New.mem_LocInt.mp ha
      have hb' : Valued.v (algebraMap F (New.LocField u) Δ⁻¹) ≤ 1 := New.mem_LocInt.mp hb
      have hmul : algebraMap F (New.LocField u) Δ * algebraMap F (New.LocField u) Δ⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hΔ0, map_one]
      refine le_antisymm ha' (le_of_not_gt fun hlt ↦ ?_)
      have hlt1 := mul_lt_one_of_lt_of_le hlt hb'
      rw [← Valuation.map_mul, hmul, Valuation.map_one] at hlt1; exact lt_irrefl 1 hlt1
  apply Filter.eventually_cofinite.mp
  refine ((Filter.eventually_cofinite.mpr (Q.S.finite_toSet.subset fun _ h ↦ not_not.mp h)).and
    ((Filter.eventually_cofinite.mpr (S.Ram_aux.toFinset.finite_toSet.subset fun _ h ↦
        List.mem_toFinset.mpr (not_not.mp h))).and
      ((Filter.eventually_cofinite.mpr ((heckeSupportF_v0 S v₀ T).finite_toSet.subset fun _ h ↦
          not_not.mp h)).and
        ((Filter.eventually_cofinite.mpr ((restricted_prod_K'_F S).1 (Q.D.diagEmb γ))).and h5)))).mono
    fun u ⟨huS, huR, hu3, huK, huΔ⟩ ↦ ?_
  have hgf : heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_T u = 1 := heckeLocalMatF_v0_eq_one_off S hu3
  have hdisc : Valued.v ((γ_of u).val.trace ^ 2 - 4 * (γ_of u).val.det) = 1 := by
    have htd := testFnAux_algEquiv_trace_det_quat (Q.φ u) (Q.D.evalAt u (Q.D.diagEmb γ)).val
    have hev : (Q.D.evalAt u (Q.D.diagEmb γ)).val = quatMap (algebraMap F (New.LocField u)) γ.val :=
      QuaternionAlgebra.ext rfl rfl rfl rfl
    have htr : (γ_of u).val.trace = 2 * algebraMap F (New.LocField u) γ.val.re := by
      calc (γ_of u).val.trace = quatTrd (Q.D.evalAt u (Q.D.diagEmb γ)).val := htd.1
        _ = 2 * algebraMap F (New.LocField u) γ.val.re := by rw [hev]; simp [quatTrd, quatMap]
    have hdt : (γ_of u).val.det = algebraMap F (New.LocField u) (quatNrd γ.val) := by
      calc (γ_of u).val.det = quatNrd (Q.D.evalAt u (Q.D.diagEmb γ)).val := htd.2
        _ = algebraMap F (New.LocField u) (quatNrd γ.val) := by rw [hev]; simp [quatNrd, quatMap]
    rw [htr, hdt]; simpa [Δ, map_sub, map_pow, map_mul, map_ofNat] using huΔ
  dsimp only; rw [(S.unram_off_SL u huS huR).1, hgf]
  exact localOrbitalSum_eq_one_of_unit_disc (Q.ω.comp (New.locIdele u)) (omega_unram_off_S Q huS)
    (γ_of u) ((S.unram_off_SL u huS huR).1 ▸ huK) hdisc

end V0PlaceMatchingAux2
end Lib.HilbertGalois.BaseChange
