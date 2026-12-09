module

public import Lib.HilbertGalois.BaseChange.LocalTameHeckeRel
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit

/-!
# Auxiliary lemmas for `QuatOrderStabilization`
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section OrderStabilizationAux

variable {F : Type} [Field F] [NumberField F]

/-- For `Q : QuatOrdinaryData`, the central character `Q.ω` is unramified at every `u ∉ Q.S`. -/
theorem localUnitChar_eq_one_off_S [NumberField.IsTotallyReal F] {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v)
    {u : New.FinPlace F} (hu : u ∉ Q.S) :
    localUnitChar Q.ω u = 1 := by
  ext1 x
  let x_loc : (New.LocField u)ˣ := Units.map (New.LocInt u).subtype.toMonoidHom x
  have hmat : Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt u) (New.LocField u))
      (Matrix.GeneralLinearGroup.scalar (Fin 2) x) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) x_loc := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [x_loc]
  have hmem : Q.D.scalarAdelic (New.locIdele u x_loc) ∈ Q.K := by
    rw [← quatLocEmb_scalar (D := Q.D) (u := u) (φ_u := Q.φ u) x_loc, quatLocEmb, ← hmat]
    exact (Q.maxCompact_off u hu).1 _
  obtain ⟨g, hg⟩ := Function.ne_iff.mp Q.f_D_ne
  have hω_eq := Q.f_D_mem.2 (New.locIdele u x_loc) g
  rw [Q.f_D_mem.1.2.2 _ hmem g] at hω_eq
  have h1 : (Q.ω (New.locIdele u x_loc) : ℂ) = 1 :=
    smul_left_injective ℂ hg (by simpa [one_smul] using hω_eq.symm)
  exact Units.ext h1

lemma locWildLevel_le_locGamma0 {u : New.FinPlace F} {r' : ℕ} (hr' : 0 < r')
    {H U₂ : Subgroup (New.LocField u)ˣ}
    (h1 : ∀ z ∈ U₂, Valued.v (z : New.LocField u) = 1)
    (h2 : ∀ z : New.LocField u, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ a : (New.LocField u)ˣ, a ∈ U₂ ∧ (a : New.LocField u) = z) :
    locWildLevel u r' H U₂ h1 h2 ≤ locGamma0 u 1 := by
  rintro g ⟨⟨M, rfl, h10⟩, -, -⟩
  exact ⟨M, rfl, h10.trans (WithZero.exp_le_exp.mpr (by omega))⟩

lemma unip_mem_locWildLevel {u : New.FinPlace F} {r' : ℕ}
    {H U₂ : Subgroup (New.LocField u)ˣ}
    (h1 : ∀ z ∈ U₂, Valued.v (z : New.LocField u) = 1)
    (h2 : ∀ z : New.LocField u, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ a : (New.LocField u)ˣ, a ∈ U₂ ∧ (a : New.LocField u) = z)
    {g : GL (Fin 2) (New.LocField u)} (h00 : g.val 0 0 = 1) (h10 : g.val 1 0 = 0)
    (h11 : g.val 1 1 = 1) (h01 : Valued.v (g.val 0 1) ≤ 1) :
    g ∈ locWildLevel u r' H U₂ h1 h2 := by
  have hdet : g.val.det = 1 := by rw [Matrix.det_fin_two, h00, h10, h11]; ring
  obtain ⟨M, rfl⟩ := mem_locMaxCompact_of_entries g
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]) (by simp [hdet])
  exact ⟨⟨M, rfl, by simp [h10]⟩, by rw [show Matrix.GeneralLinearGroup.det _ = 1 from
    Units.ext (by simpa using hdet)]; exact one_mem _, 1, one_mem _, h11.symm⟩

lemma conj_diag_mem_locWildLevel {u : New.FinPlace F} {r' : ℕ}
    {H U₂ : Subgroup (New.LocField u)ˣ}
    (h1 : ∀ z ∈ U₂, Valued.v (z : New.LocField u) = 1)
    (h2 : ∀ z : New.LocField u, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ a : (New.LocField u)ˣ, a ∈ U₂ ∧ (a : New.LocField u) = z)
    {x_u : (New.LocField u)ˣ} (hx_u : Valued.v x_u.val = WithZero.exp (-1))
    {g : GL (Fin 2) (New.LocField u)} (hg : g ∈ locWildLevel u r' H U₂ h1 h2)
    (hg01 : Valued.v (g.val 0 1) ≤ WithZero.exp (-1)) :
    (TauCeti.diagGL ![x_u, 1])⁻¹ * g * TauCeti.diagGL ![x_u, 1] ∈
      locWildLevel u r' H U₂ h1 h2 := by
  rcases hg with ⟨⟨M, rfl, hg10⟩, hgdet, ua, hua, hua_eq⟩
  set g' := Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt u) (New.LocField u)) M
  have ⟨hg_ent, hg_det⟩ := entries_of_mem_locMaxCompact (g := g') ⟨M, rfl⟩
  set c := (TauCeti.diagGL ![x_u, (1 : (New.LocField u)ˣ)])⁻¹ * g' *
    TauCeti.diagGL ![x_u, (1 : (New.LocField u)ˣ)]
  have hinv : (TauCeti.diagGL ![x_u, (1 : (New.LocField u)ˣ)])⁻¹ =
      TauCeti.diagGL ![x_u⁻¹, (1 : (New.LocField u)ˣ)] := by
    rw [← map_inv]; congr 1; ext i; fin_cases i <;> simp
  have hc00 : c.val 0 0 = g'.val 0 0 := by simp [c, hinv, Matrix.mul_apply, Fin.sum_univ_two]; field_simp
  have hc01 : c.val 0 1 = x_u⁻¹.val * g'.val 0 1 := by simp [c, hinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hc10 : c.val 1 0 = x_u.val * g'.val 1 0 := by simp [c, hinv, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hc11 : c.val 1 1 = g'.val 1 1 := by simp [c, hinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hc01_v : Valued.v (c.val 0 1) ≤ 1 := by
    rw [hc01, Valuation.map_mul, Units.val_inv_eq_inv_val, map_inv₀, hx_u]
    exact (mul_le_mul_of_nonneg_left hg01 zero_le).trans_eq (inv_mul_cancel₀ WithZero.exp_ne_zero)
  have hc10_v : Valued.v (c.val 1 0) ≤ WithZero.exp (-(r' : ℤ)) := by
    rw [hc10, Valuation.map_mul, hx_u]
    exact (mul_le_mul_of_nonneg_left hg10 zero_le).trans
      (by rw [← WithZero.exp_add]; exact WithZero.exp_le_exp.mpr (by omega))
  have hc10_le1 : Valued.v (c.val 1 0) ≤ 1 :=
    hc10_v.trans (by rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega))
  have hcdet : c.det = g'.det := by
    simp only [c, map_mul, map_inv]; rw [mul_comm _ g'.det, mul_assoc, inv_mul_cancel, mul_one]
  obtain ⟨Mc, hMc⟩ := mem_locMaxCompact_of_entries c
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hc00, hc11, hc01_v, hc10_le1, hg_ent])
    (by rw [show c.val.det = g'.val.det from congrArg Units.val hcdet]; exact hg_det)
  exact ⟨⟨Mc, hMc, hc10_v⟩, hcdet ▸ hgdet, ua, hua, by rw [hc11]; exact hua_eq⟩

/-- On right-`K`-invariant functions where `K` has exact `u`-component `locWildLevel u r' H U₂`
(`r' > 0`), the Hecke operator of `diagAtPlace u φ_u x_u 1` equals `tameExplicitU`. -/
theorem quatHeckeOp_locWildLevel_eq_tameExplicitU {D : QuatAlg F} {u : New.FinPlace F}
    {φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)}
    {K : Subgroup D.QuatAdelic} {r' : ℕ} (hr' : 0 < r')
    {H U₂ : Subgroup (New.LocField u)ˣ}
    (hU₂_unit : ∀ z ∈ U₂, Valued.v (z : New.LocField u) = 1)
    (hU₂_cong : ∀ z : New.LocField u, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ a : (New.LocField u)ˣ, a ∈ U₂ ∧ (a : New.LocField u) = z)
    (hlev : IsLocalLevelAt D K u φ_u (locWildLevel u r' H U₂ hU₂_unit hU₂_cong))
    {x_u : (New.LocField u)ˣ} (hx_u : Valued.v x_u.val = WithZero.exp (-1))
    {V : Type*} [AddCommGroup V] [Module ℂ V] {f : D.QuatAdelic → V}
    (hf : ∀ w ∈ K, ∀ g : D.QuatAdelic, f (g * w) = f g) :
    quatHeckeOp (D.diagAtPlace u φ_u x_u 1) K f = tameExplicitU D u φ_u x_u f :=
  quatHeckeOp_eq_tameExplicitU hlev (locWildLevel_le_locGamma0 hr' hU₂_unit hU₂_cong)
    (fun _ h00 h10 h11 h01 ↦ unip_mem_locWildLevel hU₂_unit hU₂_cong h00 h10 h11 h01)
    hx_u (fun _ hg hg01 ↦ conj_diag_mem_locWildLevel hU₂_unit hU₂_cong hx_u hg hg01) hf

private lemma val_eq_one_of_sub_le {u : New.FinPlace F} {r : ℕ} (hr : 0 < r) {z : New.LocField u}
    (hz : Valued.v (z - 1) ≤ WithZero.exp (-(r : ℤ))) : Valued.v z = 1 := by
  have hlt : Valued.v (z - 1) < 1 :=
    hz.trans_lt (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega))
  rw [show z = 1 + (z - 1) by ring, Valuation.map_add_eq_of_lt_left Valued.v (by simpa using hlt), map_one]

private lemma locK1_eq_locWildLevel {u : New.FinPlace F} {r : ℕ} (hr : 0 < r) :
    locK1 u r = locWildLevel u r ⊤ (locUnitCong u r hr) (fun _ hz ↦ val_eq_one_of_sub_le hr hz)
      (fun z hz ↦ ⟨Units.mk0 z (fun h ↦ by have := val_eq_one_of_sub_le hr hz; simp [h] at this), hz, rfl⟩) := by
  ext g; exact ⟨fun ⟨hg0, hg11⟩ ↦ ⟨hg0, trivial, Units.mk0 (g.val 1 1)
    (fun h ↦ by have := val_eq_one_of_sub_le hr hg11; simp [h] at this), hg11, rfl⟩,
    fun ⟨hg0, _, _, ha, ha_eq⟩ ↦ ⟨hg0, ha_eq ▸ ha⟩⟩

/-- For any uniformizer `x` of `F_v`, `tameExplicitU Q.D v (Q.φ v) x Q.f_D = ι Q.α_v • Q.f_D`. -/
theorem tameExplicitU_v_f_D [NumberField.IsTotallyReal F] {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v)
    {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1)) :
    tameExplicitU Q.D v (Q.φ v) x Q.f_D = ι Q.α_v • Q.f_D := by
  have hlev_w := (locK1_eq_locWildLevel (F := F) Q.r_v_pos) ▸ Q.level_at_v
  have hU_varpi : tameExplicitU Q.D v (Q.φ v) (New.uniformizer v) Q.f_D = ι Q.α_v • Q.f_D := by
    rw [← quatHeckeOp_locWildLevel_eq_tameExplicitU Q.r_v_pos _ _ hlev_w (New.v_uniformizer v) Q.f_D_mem.1.2.2]
    exact Q.heckeU_v
  let u₀ : (New.LocField v)ˣ := (New.uniformizer v)⁻¹ * x
  have hu₀_val : Valued.v u₀.val = 1 := by simp [u₀, Units.val_inv_eq_inv_val, New.v_uniformizer, hx, ← WithZero.exp_add]
  obtain ⟨M, hM⟩ := mem_locMaxCompact_of_entries (TauCeti.diagGL ![u₀, (1 : (New.LocField v)ˣ)])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hu₀_val]) (by simp [hu₀_val])
  have hk_u₀ : quatLocEmb Q.D v (Q.φ v) (TauCeti.diagGL ![u₀, 1]) ∈ Q.K := Q.level_at_v.1 _ ⟨⟨M, hM, by simp⟩, by simp⟩
  have htame_eq : tameExplicitU Q.D v (Q.φ v) x Q.f_D = tameExplicitU Q.D v (Q.φ v) (New.uniformizer v) Q.f_D := by
    ext1 g; rw [tameExplicitU_apply, tameExplicitU_apply]; refine finsum_congr fun b ↦ ?_
    have hrep : tameUpperRep x b = tameUpperRep (New.uniformizer v) b * TauCeti.diagGL ![u₀, 1] := by
      rw [tameUpperRep, tameUpperRep, mul_assoc]; congr 1; rw [← map_mul]; congr 1; ext i; fin_cases i <;> simp [u₀]
    rw [hrep, map_mul, ← mul_assoc, Q.f_D_mem.1.2.2 _ hk_u₀]
  rw [htame_eq, hU_varpi]

lemma evalAt_singleQuatUnit_self' (D : QuatAlg F) (v : New.FinPlace F) (u : (D.atFinPlace v)ˣ) :
    D.evalAt v (D.singleQuatUnit v u) = u := Units.ext <| QuaternionAlgebra.ext
  (by change (1 + New.singleAdele v _) v = _; simp) (by change (New.singleAdele v _) v = _; simp)
  (by change (New.singleAdele v _) v = _; simp) (by change (New.singleAdele v _) v = _; simp)

lemma evalAt_singleQuatUnit_ne' (D : QuatAlg F) {v w : New.FinPlace F} (hw : w ≠ v)
    (u : (D.atFinPlace v)ˣ) : D.evalAt w (D.singleQuatUnit v u) = 1 := Units.ext <| QuaternionAlgebra.ext
  (by change (1 + New.singleAdele v _) w = 1; simp [hw]) (by change (New.singleAdele v _) w = 0; simp [hw])
  (by change (New.singleAdele v _) w = 0; simp [hw]) (by change (New.singleAdele v _) w = 0; simp [hw])

lemma commute_singleQuatUnit (D : QuatAlg F) {u w : New.FinPlace F} (huw : u ≠ w)
    (x₁ : (D.atFinPlace u)ˣ) (x₂ : (D.atFinPlace w)ˣ) :
    Commute (D.singleQuatUnit u x₁) (D.singleQuatUnit w x₂) := by
  have hev z : D.evalAt z (D.singleQuatUnit u x₁ * D.singleQuatUnit w x₂) =
      D.evalAt z (D.singleQuatUnit w x₂ * D.singleQuatUnit u x₁) := by
    simp only [map_mul]; by_cases hzu : z = u
    · subst hzu; simp [evalAt_singleQuatUnit_ne' D huw]
    · simp [evalAt_singleQuatUnit_ne' D hzu]
  exact Units.ext (QuaternionAlgebra.ext
    (by ext1 z; exact congrArg (fun a : (D.atFinPlace z)ˣ ↦ (a : D.atFinPlace z).re) (hev z))
    (by ext1 z; exact congrArg (fun a : (D.atFinPlace z)ˣ ↦ (a : D.atFinPlace z).imI) (hev z))
    (by ext1 z; exact congrArg (fun a : (D.atFinPlace z)ˣ ↦ (a : D.atFinPlace z).imJ) (hev z))
    (by ext1 z; exact congrArg (fun a : (D.atFinPlace z)ˣ ↦ (a : D.atFinPlace z).imK) (hev z)))

lemma tameExplicitU_rightTranslate_comm {D : QuatAlg F} {u w : New.FinPlace F} (huw : u ≠ w)
    {φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)}
    {φ_w : D.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {x_w : (New.LocField w)ˣ} {y_u : (New.LocField u)ˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : D.QuatAdelic → V) :
    tameExplicitU D w φ_w x_w (quatRightTranslate (D.diagAtPlace u φ_u 1 y_u) f) =
      quatRightTranslate (D.diagAtPlace u φ_u 1 y_u) (tameExplicitU D w φ_w x_w f) := by
  ext1 g; change tameExplicitU D w φ_w x_w (quatRightTranslate (D.diagAtPlace u φ_u 1 y_u) f) g =
    tameExplicitU D w φ_w x_w f (g * D.diagAtPlace u φ_u 1 y_u)
  rw [tameExplicitU_apply, tameExplicitU_apply]; refine finsum_congr fun b ↦ ?_
  have hc : Commute (quatLocEmb D w φ_w (tameUpperRep x_w b)) (D.diagAtPlace u φ_u 1 y_u) :=
    commute_singleQuatUnit D huw.symm _ _
  change f ((g * quatLocEmb D w φ_w (tameUpperRep x_w b)) * D.diagAtPlace u φ_u 1 y_u) = _
  rw [mul_assoc, hc.eq, ← mul_assoc]

lemma quatHeckeT_lincomb_comm {D : QuatAlg F} {u w : New.FinPlace F} (huw : u ≠ w)
    {φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)}
    {φ_w : D.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {y_u : (New.LocField u)ˣ} {K₁ K₂ : Subgroup D.QuatAdelic}
    (hK₁ : IsMaximalCompactAt D K₁ w φ_w) (hK₂ : IsMaximalCompactAt D K₂ w φ_w)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {c₁ c₂ a : ℂ} {f : D.QuatAdelic → V}
    (hf₁ : ∀ z ∈ K₁, ∀ g, f (g * z) = f g) (hT : quatHeckeT D w φ_w K₁ f = a • f)
    (hf₂ : ∀ z ∈ K₂, ∀ g, (c₁ • f + c₂ • quatRightTranslate (D.diagAtPlace u φ_u 1 y_u) f)
      (g * z) = (c₁ • f + c₂ • quatRightTranslate (D.diagAtPlace u φ_u 1 y_u) f) g) :
    quatHeckeT D w φ_w K₂ (c₁ • f + c₂ • quatRightTranslate (D.diagAtPlace u φ_u 1 y_u) f) =
      a • (c₁ • f + c₂ • quatRightTranslate (D.diagAtPlace u φ_u 1 y_u) f) := by
  set R_u := quatRightTranslate (V := V) (D.diagAtPlace u φ_u 1 y_u)
  set R_w := quatRightTranslate (V := V) (D.diagAtPlace w φ_w 1 (New.uniformizer w))
  have hc : Commute (D.diagAtPlace w φ_w 1 (New.uniformizer w)) (D.diagAtPlace u φ_u 1 y_u) :=
    commute_singleQuatUnit D huw.symm _ _
  have hR : R_w (R_u f) = R_u (R_w f) := by
    ext1 g; change f (g * _ * _) = f (g * _ * _); rw [mul_assoc, hc.eq, ← mul_assoc]
  rw [quatHeckeT_eq_tameExplicitU_add hK₁ (New.v_uniformizer w) hf₁] at hT
  rw [quatHeckeT_eq_tameExplicitU_add hK₂ (New.v_uniformizer w) hf₂, map_add, map_smul, map_smul,
    map_add, map_smul, map_smul, tameExplicitU_rightTranslate_comm huw f, hR, add_add_add_comm,
    ← smul_add, ← smul_add, ← map_add R_u, hT, map_smul, smul_comm c₁ a, smul_comm c₂ a, ← smul_add]

end OrderStabilizationAux

end Lib.HilbertGalois.BaseChange
