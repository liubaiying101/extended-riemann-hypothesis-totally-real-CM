module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalCompositeOp
import Lib.HilbertGalois.BaseChange.LocalTameCosets
import Lib.HilbertGalois.BaseChange.LocalWildDoubleCosetDiag
import Lib.HilbertGalois.BaseChange.LocalWildNormHelpers
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTriv
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux1
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux2
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Auxiliary regularity/non-vanishing-trace lemma on the `L`-side for `QuatOrbitalTestFn`

Extracts the `L`-side regularity and trace-nonzero branch of `heckeLocalMat_scalar_and_regular`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
  Matrix.GeneralLinearGroup
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section TestFnAux3

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]
  {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
  {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
  {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ}

lemma testFnAux_heckeLocalMatL_regular (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (hσ_ord : orderOf σ = p) (hw_v_q : w_v.q = v.q)
    (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    (hx : Valued.v x.val = WithZero.exp (-1)) (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (q₀ : New.FinPlace F) (w_q₀ : New.FinPlace L) (hq₀_S : q₀ ∉ Q.S)
    (hq₀_SL : ∀ w : New.FinPlace L, w.below F = q₀ → w ∉ S.S_L ∧ w.q = q₀.q)
    (hq₀_split : ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = q₀ ∧ w₂.below F = q₀)
    (hw_q₀ : w_q₀.below F = q₀) (M : ℕ) (hM : S.r₀ ≤ M)
    (M_aux : New.FinPlace F → ℕ)
    (T : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L)
    (hT : ∀ u ∈ T, u ∉ Q.S ∧ u ≠ q₀ ∧ (w_pick u).below F = u ∧ (w_pick u).q = u.q ∧
      w_pick u ∉ S.S_L ∧ ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)
    (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    (δ : (baseChangeQuat Q.D L).Carrierˣ) (y : (baseChangeQuat Q.D L).QuatAdelic)
    (hy : ∀ w : New.FinPlace L, ∃ z : (New.LocField w)ˣ,
      let Kw : Set (GL (Fin 2) (New.LocField w)) := S.K_L_loc w
      (scalar (Fin 2) z)⁻¹ * Units.map (baseChangeFinSplit Q.D rfl (Q.φ (w.below F))).toMonoidHom
        ((baseChangeQuat Q.D L).evalAt w
          (y⁻¹ * (baseChangeQuat Q.D L).diagEmb δ * galoisAdelic Q.D σ y)) ∈
        Kw * {heckeLocalMatL S w_q₀ M M_aux T w_pick g_T w} * Kw) :
    let N := globalTwistedNorm Q.D σ p δ
    (2 * N.val.re) ^ 2 ≠ 4 * quatNrd N.val ∧ N.val.re ≠ 0 := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hq₀_ram : q₀ ∉ S.Ram_aux := fun h ↦
    (hq₀_SL (S.w_aux q₀) (S.Ram_aux_props q₀ h).2.1).1 (S.Ram_aux_props q₀ h).2.2.2.1
  have hq₀_unram := S.unram_off_SL q₀ hq₀_S hq₀_ram
  have hxL_val : Valued.v S.x_L.val = WithZero.exp (-1) := by
    rw [← valued_localNormAt_eq hw_v hw_v_q S.x_L, S.hx_L, hx]
  intro N
  let D_L := baseChangeQuat Q.D L
  let φ_L : ∀ w, D_L.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w) :=
    fun w ↦ baseChangeFinSplit Q.D rfl (Q.φ (w.below F))
  let projL : ∀ w, D_L.QuatAdelic →* GL (Fin 2) (New.LocField w) :=
    fun w ↦ (Units.map (φ_L w).toMonoidHom).comp (D_L.evalAt w)
  have hdet_nrd_L : ∀ w (q : D_L.Carrierˣ),
      (projL w (D_L.diagEmb q)).val.det = algebraMap L (New.LocField w) (quatNrd q.val) ∧
      (projL w (D_L.diagEmb q)).val.trace = algebraMap L (New.LocField w) (2 * q.val.re) := fun w q ↦ by
    have htd := testFnAux_algEquiv_trace_det_quat (φ_L w) (D_L.evalAt w (D_L.diagEmb q)).val
    have hev : (D_L.evalAt w (D_L.diagEmb q)).val = quatMap (algebraMap L (New.LocField w)) q.val :=
      QuaternionAlgebra.ext rfl rfl rfl rfl
    exact ⟨htd.2.trans (by rw [hev]; simp [quatNrd, quatMap]),
      htd.1.trans (by rw [hev]; simp [quatTrd, quatMap, map_ofNat])⟩
  constructor
  · intro hsing
    have hnrd : quatNrd N.val = N.val.re ^ 2 :=
      mul_left_cancel₀ (by norm_num) (by linear_combination -hsing : (4 : L) * quatNrd N.val = 4 * N.val.re ^ 2)
    obtain ⟨hbel, hinj, _, hbij, _⟩ := split_place_structure (S := S) hp hdeg hσ_ord hq₀_split hw_q₀
    let w_of : Fin p → New.FinPlace L := fun i ↦ (New.FinPlace.comap σ.toRingHom)^[i.1] w_q₀
    have hw_of_step : ∀ i : Fin p, (w_of i).comap σ.toRingHom = w_of (i + 1) := fun i ↦ by
      dsimp only [w_of]; rw [← Function.iterate_succ_apply' (New.FinPlace.comap σ.toRingHom) i.1 w_q₀]
      by_cases hlt : i.1 + 1 < p
      · rw [show i.1.succ = (i + 1 : Fin p).1 by
          change i.1 + 1 = (i.1 + 1 % p) % p; rw [Nat.mod_eq_of_lt hp.one_lt, Nat.mod_eq_of_lt hlt]]
      · have hi_eq : i.1 + 1 = p := by omega
        rw [show i.1.succ = p from hi_eq, show (i + 1 : Fin p).1 = 0 by
            change (i.1 + 1 % p) % p = 0; rw [Nat.mod_eq_of_lt hp.one_lt, hi_eq, Nat.mod_self],
          Function.iterate_zero, id_eq, ← testFnAux_comap_sigma_pow σ w_q₀ p,
          show σ ^ p = 1 from hσ_ord ▸ pow_orderOf_eq_one σ]
        ext (a : 𝓞 L); change RingOfIntegers.mapRingHom (RingHom.id L) a ∈ w_q₀.asIdeal ↔ _
        rw [show RingOfIntegers.mapRingHom (RingHom.id L) a = a from RingOfIntegers.ext rfl]
    have hterm : ∀ i : Fin p, ∃ z_i : (New.LocField (w_of i))ˣ,
        (Valued.v z_i.val)⁻¹ ^ 2 * (Valued.v (projL (w_of i) y).val.det)⁻¹ *
          Valued.v (projL (w_of i) (D_L.diagEmb δ)).val.det *
          Valued.v (projL (w_of (i + 1)) y).val.det =
          if i = ⟨0, hp.pos⟩ then WithZero.exp (-1) else 1 := fun i ↦ by
      obtain ⟨z_i, hz_i⟩ := hy (w_of i); refine ⟨z_i, ?_⟩
      have hw_bel : (w_of i).below F = q₀ := hbel i
      rw [(hq₀_unram.2.1 (w_of i) hw_bel).2] at hz_i
      obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := testFnAux_mem_doubleCoset.mp hz_i
      have hdet := congrArg (fun m : GL (Fin 2) (New.LocField (w_of i)) ↦ Valued.v m.val.det) heq
      have hgal_det : Valued.v (projL (w_of i) (galoisAdelic Q.D σ y)).val.det =
          Valued.v (projL (w_of (i + 1)) y).val.det := by
        let z' := (D_L.evalAt ((w_of i).comap σ.toRingHom) y).val
        have hz_eq : (D_L.evalAt (w_of i) (galoisAdelic Q.D σ y)).val =
            (⟨New.locMap σ.toRingHom rfl z'.re, New.locMap σ.toRingHom rfl z'.imI,
             New.locMap σ.toRingHom rfl z'.imJ, New.locMap σ.toRingHom rfl z'.imK⟩ :
              D_L.atFinPlace (w_of i)) :=
          QuaternionAlgebra.ext (New.adeleMap_apply σ.toRingHom rfl _)
            (New.adeleMap_apply σ.toRingHom rfl _) (New.adeleMap_apply σ.toRingHom rfl _)
            (New.adeleMap_apply σ.toRingHom rfl _)
        have ha : New.locMap σ.toRingHom rfl
            (algebraMap L (New.LocField ((w_of i).comap σ.toRingHom)) D_L.a) =
            algebraMap L (New.LocField (w_of i)) D_L.a := by
          rw [New.locMap_algebraMap]; exact congrArg (algebraMap L _) (σ.commutes Q.D.a)
        have hb : New.locMap σ.toRingHom rfl
            (algebraMap L (New.LocField ((w_of i).comap σ.toRingHom)) D_L.b) =
            algebraMap L (New.LocField (w_of i)) D_L.b := by
          rw [New.locMap_algebraMap]; exact congrArg (algebraMap L _) (σ.commutes Q.D.b)
        have hdet1 : (projL (w_of i) (galoisAdelic Q.D σ y)).val.det =
            New.locMap σ.toRingHom rfl (projL ((w_of i).comap σ.toRingHom) y).val.det := by
          change (φ_L (w_of i) (D_L.evalAt (w_of i) (galoisAdelic Q.D σ y)).val).det =
            New.locMap σ.toRingHom rfl
              (φ_L ((w_of i).comap σ.toRingHom) (D_L.evalAt ((w_of i).comap σ.toRingHom) y).val).det
          rw [(testFnAux_algEquiv_trace_det_quat (φ_L (w_of i)) _).2,
            (testFnAux_algEquiv_trace_det_quat (φ_L ((w_of i).comap σ.toRingHom)) _).2]
          change quatNrd (D_L.evalAt (w_of i) (galoisAdelic Q.D σ y)).val =
            New.locMap σ.toRingHom rfl (quatNrd z')
          rw [testFnAux_quatNrd_re_im, testFnAux_quatNrd_re_im, hz_eq]
          simp only [map_add, map_sub, map_mul, map_pow, ha, hb]
        rw [hdet1, New.v_locMap_eq_of_surjective σ.toRingHom rfl σ.surjective, hw_of_step i]
      have hy_inv_det : Valued.v (projL (w_of i) y⁻¹).val.det =
          (Valued.v (projL (w_of i) y).val.det)⁻¹ := by
        rw [map_inv, show ((projL (w_of i) y)⁻¹).val.det = ((projL (w_of i) y).val.det)⁻¹ from
          eq_inv_of_mul_eq_one_left (by rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, Matrix.det_one]), map_inv₀]
      have hdet_lhs : Valued.v ((scalar (Fin 2) z_i)⁻¹ *
          projL (w_of i) (y⁻¹ * D_L.diagEmb δ * galoisAdelic Q.D σ y)).val.det =
          (Valued.v z_i.val)⁻¹ ^ 2 * (Valued.v (projL (w_of i) y).val.det)⁻¹ *
            Valued.v (projL (w_of i) (D_L.diagEmb δ)).val.det *
            Valued.v (projL (w_of (i + 1)) y).val.det := by
        have hsc : ((scalar (Fin 2) z_i)⁻¹).val.det = (z_i.val⁻¹) ^ 2 := by
          rw [← map_inv]; simp [coe_scalar, sq]
        simp only [Units.val_mul, map_mul, Matrix.det_mul, hsc, map_pow, map_inv₀, hy_inv_det,
          hgal_det, mul_assoc]
      have hdet_rhs : Valued.v (k₁ * heckeLocalMatL S w_q₀ M M_aux T w_pick g_T (w_of i) * k₂).val.det =
          if i = ⟨0, hp.pos⟩ then WithZero.exp (-1) else 1 := by
        rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, Valuation.map_mul,
          Valuation.map_mul, (entries_of_mem_locMaxCompact hk₁).2,
          (entries_of_mem_locMaxCompact hk₂).2, one_mul, mul_one]
        by_cases hi0 : i = ⟨0, hp.pos⟩
        · have hw0 : w_of i = w_q₀ := by subst hi0; rfl
          have hmat : heckeLocalMatL S w_q₀ M M_aux T w_pick g_T (w_of i) =
              Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) rfl)
                (TauCeti.diagGL ![New.uniformizer ((w_of i).below F), 1]) := by
            dsimp only [heckeLocalMatL]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hw0 h]
          rw [hmat, show (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) rfl)
              (TauCeti.diagGL ![New.uniformizer ((w_of i).below F), 1])).val.det =
              New.locMap (algebraMap F L) rfl
                (TauCeti.diagGL ![New.uniformizer ((w_of i).below F), 1]).val.det by simp,
            testFnAux_v_locMap_of_bijective rfl hw_bel (hbij (w_of i) hw_bel),
            TauCeti.diagGL_coe, Matrix.det_diagonal, Fin.prod_univ_two]
          simp [hi0, New.v_uniformizer]
        · have hw0 : w_of i ≠ w_q₀ := fun h ↦ hi0 (hinj (h.trans rfl))
          have hwv : w_of i ≠ w_v := fun h ↦ hq₀_S (by rw [← hw_bel, h, hw_v]; exact Q.v_mem_S)
          have hram : ¬((w_of i).below F ∈ S.Ram_aux ∧ w_of i = S.w_aux ((w_of i).below F)) :=
            fun ⟨h, _⟩ ↦ hq₀_ram (hw_bel ▸ h)
          have hT_neg : ¬((w_of i).below F ∈ T ∧ w_of i = w_pick ((w_of i).below F)) :=
            fun ⟨h, _⟩ ↦ (hT q₀ (hw_bel ▸ h)).2.1 rfl
          simp only [heckeLocalMatL, hw0, hwv, hram, hT_neg, hi0, ↓reduceIte, ↓reduceDIte,
            Units.val_one, Matrix.det_one, map_one]
      exact hdet_lhs.symm.trans (hdet.trans hdet_rhs)
    choose z_i hz_i using hterm
    have hprod := congrArg (Finset.prod Finset.univ) (funext hz_i)
    have hrhs_prod : (∏ i : Fin p, if i = ⟨0, hp.pos⟩ then WithZero.exp (-1) else 1) =
        WithZero.exp (-1) := by
      rw [Finset.prod_eq_single ⟨0, hp.pos⟩ (fun i _ hi ↦ by rw [ite_eq_right_iff]; exact fun h ↦ absurd h hi)
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    have hy_prod : ∏ i : Fin p, Valued.v (projL (w_of (i + 1)) y).val.det =
        ∏ i : Fin p, Valued.v (projL (w_of i) y).val.det :=
      Equiv.prod_comp (Equiv.addRight (1 : Fin p)) (fun i ↦ Valued.v (projL (w_of i) y).val.det)
    have hnrd_prod : ∏ i : Fin p, Valued.v (projL (w_of i) (D_L.diagEmb δ)).val.det =
        Valued.v (algebraMap L (New.LocField w_q₀) (quatNrd N.val)) := by
      have heach : ∀ i : Fin p, Valued.v (projL (w_of i) (D_L.diagEmb δ)).val.det =
          Valued.v (algebraMap L (New.LocField w_q₀) ((σ ^ i.1) (quatNrd δ.val))) := fun i ↦ by
        rw [(hdet_nrd_L (w_of i) δ).1]
        have hcom : w_q₀.comap ((σ ^ i.1 : L ≃ₐ[F] L) : L →+* L) = w_of i := testFnAux_comap_sigma_pow σ w_q₀ i.1
        rw [← New.v_locMap_eq_of_surjective _ hcom (σ ^ i.1).surjective _, New.locMap_algebraMap]
        rfl
      rw [Finset.prod_congr rfl fun i _ ↦ heach i,
        ← map_prod (Valued.v : Valuation (New.LocField w_q₀) (WithZero (Multiplicative ℤ)))
          (fun i : Fin p ↦ algebraMap L (New.LocField w_q₀) ((σ ^ i.1) (quatNrd δ.val))) Finset.univ,
        ← map_prod (algebraMap L (New.LocField w_q₀))
          (fun i : Fin p ↦ (σ ^ i.1) (quatNrd δ.val)) Finset.univ,
        Fin.prod_univ_eq_prod_range (fun j ↦ (σ ^ j) (quatNrd δ.val)) p, testFnAux_quatNrd_globalTwistedNorm]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hy_prod] at hprod
    have hy_cancel : (∏ x : Fin p, (Valued.v (projL (w_of x) y).val.det)⁻¹) *
        (∏ i : Fin p, Valued.v (projL (w_of i) y).val.det) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦ inv_mul_cancel₀ ((Valuation.ne_zero_iff Valued.v).mpr fun h0 ↦ by
        have h1 := congrArg Matrix.det (show (projL (w_of i) y).val * ((projL (w_of i) y)⁻¹).val = 1 by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
        rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1; exact zero_ne_one h1)
    rw [mul_right_comm (∏ i : Fin p, (Valued.v (z_i i).val)⁻¹ ^ 2)
        (∏ x : Fin p, (Valued.v (projL (w_of x) y).val.det)⁻¹)
        (∏ i : Fin p, Valued.v (projL (w_of i) (D_L.diagEmb δ)).val.det),
      mul_assoc ((∏ i : Fin p, (Valued.v (z_i i).val)⁻¹ ^ 2) *
        ∏ i : Fin p, Valued.v (projL (w_of i) (D_L.diagEmb δ)).val.det),
      hy_cancel, mul_one, hnrd_prod, hnrd, map_pow, Valuation.map_pow, Finset.prod_pow,
      ← mul_pow, hrhs_prod] at hprod
    exact testFnAux_not_sq_eq_exp_neg_one hprod
  · intro hre0
    have hw_v_ne_q0 : w_v ≠ w_q₀ := fun h ↦ hq₀_S ((hw_v.symm.trans (h ▸ hw_q₀)) ▸ Q.v_mem_S)
    have hw_fix : w_v.comap σ.toRingHom = w_v := hw_v_uniq _ (by
      ext (a : 𝓞 F); simp only [New.FinPlace.mem_comap]
      have h1 : RingOfIntegers.mapRingHom σ.toRingHom (RingOfIntegers.mapRingHom (algebraMap F L) a) =
          RingOfIntegers.mapRingHom (algebraMap F L) a := Subtype.ext (σ.commutes (a : F))
      change RingOfIntegers.mapRingHom σ.toRingHom (RingOfIntegers.mapRingHom (algebraMap F L) a) ∈ w_v.asIdeal ↔
        a ∈ v.asIdeal
      rw [h1]; exact hw_v ▸ Iff.rfl)
    let σ_loc := New.locMap σ.toRingHom hw_fix
    have hσ_pow : σ_loc ^ p = 1 := locMap_sigma_pow_eq_one σ hσ_ord hw_fix
    have hσ_v : ∀ t : New.LocField w_v, Valued.v (σ_loc t) = Valued.v t := valued_locMap_sigma σ hw_fix
    have hGL_iter : ∀ M : GL (Fin 2) (New.LocField w_v),
        (Matrix.GeneralLinearGroup.map σ_loc)^[p] M = M := fun M ↦ by
      have hiter : ∀ k : ℕ, ∀ i j,
          (((Matrix.GeneralLinearGroup.map σ_loc)^[k]) M).val i j = (σ_loc^[k]) (M.val i j) := by
        intro k; induction k with | zero => intros; rfl | succ k ih =>
          intro i j; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          change σ_loc _ = _; rw [ih i j]
      have hσ_iter : ∀ t, (σ_loc^[p]) t = t := fun t ↦ by
        have : ∀ k, (σ_loc^[k]) t = (σ_loc ^ k) t := fun k ↦ by
          induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ']; rfl
        rw [this, hσ_pow]; rfl
      exact Units.ext (Matrix.ext fun i j ↦ (hiter p i j).trans (hσ_iter _))
    have hgal_wv : projL w_v (galoisAdelic Q.D σ y) = Matrix.GeneralLinearGroup.map σ_loc (projL w_v y) := by
      apply Units.ext
      change φ_L w_v (D_L.evalAt w_v (galoisAdelic Q.D σ y)).val = (φ_L w_v (D_L.evalAt w_v y).val).map σ_loc
      rw [testFnAux_baseChangeFinSplit_map_sigma Q.D rfl (Q.φ (w_v.below F)) σ hw_fix]
      congr 1; exact QuaternionAlgebra.ext (New.adeleMap_apply σ.toRingHom hw_fix _)
        (New.adeleMap_apply σ.toRingHom hw_fix _) (New.adeleMap_apply σ.toRingHom hw_fix _)
        (New.adeleMap_apply σ.toRingHom hw_fix _)
    obtain ⟨z, hz⟩ := hy w_v
    simp only [heckeLocalMatL, hw_v_ne_q0, ↓reduceIte, ↓reduceDIte, S.K_L_loc_wv] at hz
    have hMw : S.r_w ≤ M := le_trans (le_max_right _ _) (le_trans S.r₀_ge hM)
    let A := (scalar (Fin 2) z)⁻¹ * projL w_v (y⁻¹ * D_L.diagEmb δ * galoisAdelic Q.D σ y)
    obtain ⟨g, α₁, α₂, _, hα₁_v, hα₂_v, hconj⟩ :=
      exists_locK1_twisted_diag σ_loc hσ_v hp.pos hσ_pow S.r_w_pos hMw hxL_val hz
    change g⁻¹ * A * Matrix.GeneralLinearGroup.map σ_loc g = TauCeti.diagGL ![α₁, α₂] at hconj
    have hnorm_diag := congrArg (locTwistedNorm σ_loc p) hconj
    rw [testFnAux_twistedNorm_conj_loc (Matrix.GeneralLinearGroup.map σ_loc) (locTwistedNorm σ_loc)
        (fun _ ↦ rfl) (fun _ _ ↦ rfl) p g A, hGL_iter g, testFnAux_locTwistedNorm_diagGL] at hnorm_diag
    have hv_σ_pow : ∀ i (t : New.LocField w_v), Valued.v ((σ_loc ^ i) t) = Valued.v t := fun i t ↦ by
      induction i with | zero => rfl | succ i ih => rw [pow_succ']; exact (hσ_v _).trans ih
    have hv1 : Valued.v (∏ i ∈ Finset.range p, (σ_loc ^ i) α₁.val) < 1 := by
      rw [map_prod (Valued.v : Valuation (New.LocField w_v) (WithZero (Multiplicative ℤ)))
          (fun i ↦ (σ_loc ^ i) α₁.val) _, Finset.prod_congr rfl fun i _ ↦ hv_σ_pow i _,
          Finset.prod_const, Finset.card_range]
      exact pow_lt_one₀ zero_le (testFnAux_val_of_mul_inv_pow_eq_one hxL_val hα₁_v (le_trans S.r_w_pos hMw)) hp.ne_zero
    have hv2 : Valued.v (∏ i ∈ Finset.range p, (σ_loc ^ i) α₂.val) = 1 := by
      rw [map_prod (Valued.v : Valuation (New.LocField w_v) (WithZero (Multiplicative ℤ)))
          (fun i ↦ (σ_loc ^ i) α₂.val) _, Finset.prod_congr rfl fun i _ ↦ hv_σ_pow i _,
          Finset.prod_const, Finset.card_range, hα₂_v, one_pow]
    have hv_A : Valued.v (locTwistedNorm σ_loc p A).val.trace = 1 := by
      have htr : (locTwistedNorm σ_loc p A).val.trace =
          (∏ i ∈ Finset.range p, (σ_loc ^ i) α₁.val) + ∏ i ∈ Finset.range p, (σ_loc ^ i) α₂.val := by
        rw [← testFnAux_trace_conj_eq g _, hnorm_diag, TauCeti.trace_diagGL, Fin.sum_univ_two]
        simp [Units.coe_prod]
      rw [htr, Valuation.map_add_eq_of_lt_right Valued.v (hv1.trans_eq hv2.symm), hv2]
    have hN_wv : locTwistedNorm σ_loc p (projL w_v (D_L.diagEmb δ)) = projL w_v (D_L.diagEmb N) := by
      have hev_map : ∀ q : D_L.Carrierˣ, (D_L.evalAt w_v (D_L.diagEmb q)).val =
          quatMap (algebraMap L (New.LocField w_v)) q.val :=
        fun _ ↦ QuaternionAlgebra.ext rfl rfl rfl rfl
      have hstep : ∀ n : ℕ, locTwistedNorm σ_loc n (projL w_v (D_L.diagEmb δ)) =
          projL w_v (D_L.diagEmb (globalTwistedNorm Q.D σ n δ)) := fun n ↦ by
        induction n with
        | zero => simp [locTwistedNorm, globalTwistedNorm]
        | succ n ih =>
          rw [locTwistedNorm, globalTwistedNorm, map_mul, map_mul, ih]; congr 1
          apply Units.ext; change (φ_L w_v _).map σ_loc = φ_L w_v _
          rw [testFnAux_baseChangeFinSplit_map_sigma Q.D rfl (Q.φ (w_v.below F)) σ hw_fix]
          congr 1; rw [hev_map, hev_map]
          ext <;> simp [galoisCarrier, quatMap, New.locMap_algebraMap]
      exact hstep p
    have htr_A0 : (locTwistedNorm σ_loc p A).val.trace = 0 := by
      have hA' : A = scalar (Fin 2) z⁻¹ * ((projL w_v y)⁻¹ * projL w_v (D_L.diagEmb δ) *
          Matrix.GeneralLinearGroup.map σ_loc (projL w_v y)) := by simp only [A, map_mul, map_inv, hgal_wv]
      rw [hA', testFnAux_locTwistedNorm_scalar_mul, testFnAux_twistedNorm_conj_loc (Matrix.GeneralLinearGroup.map σ_loc)
          (locTwistedNorm σ_loc) (fun _ ↦ rfl) (fun _ _ ↦ rfl) p (projL w_v y) (projL w_v (D_L.diagEmb δ)),
        hN_wv, hGL_iter (projL w_v y), Units.val_mul]
      exact testFnAux_trace_scalar_mul_eq_zero _ _ (by
        rw [testFnAux_trace_conj_eq, (hdet_nrd_L w_v N).2, hre0, mul_zero, map_zero])
    rw [htr_A0, map_zero] at hv_A; exact zero_ne_one hv_A

end TestFnAux3
end Lib.HilbertGalois.BaseChange
