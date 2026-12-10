module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs

/-!
# Level-and-order setup structure for the twisted trace formula

Defines `TwistedTraceSetup`, packaging the `q₀`-independent level data
`(𝒪_L, K_L, S_L, r_w, r', r₀, K'_F, Ram_aux, w_aux, x_aux, x_L, η, f_aux, λ_aux)` constructed by
`QuatOrderLevelSetup` and consumed by `QuatOrbitalTraceFactorization` and `QuatTwistedTrace`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

/-- `q₀`-independent level, order, auxiliary-ramified-place, and class-field-character package for
the cyclic prime-degree twisted trace formula on `D ⊗_F L`. -/
structure TwistedTraceSetup {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]
    {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v)
    (p : ℕ) (σ : L ≃ₐ[F] L) (w_v : New.FinPlace L) (hw_v : w_v.below F = v)
    (x : (New.LocField v)ˣ) where
  𝒪_L : (baseChangeQuat Q.D L).QuatOrder
  K_L : Subgroup (baseChangeQuat Q.D L).QuatAdelic
  S_L : Finset (New.FinPlace L)
  r_w : ℕ
  r' : ℕ
  r₀ : ℕ
  K'_F : Subgroup Q.D.QuatAdelic
  K'_F_loc : ∀ u : New.FinPlace F, Subgroup (GL (Fin 2) (New.LocField u))
  K_L_loc : ∀ w : New.FinPlace L, Subgroup (GL (Fin 2) (New.LocField w))
  Ram_aux : List (New.FinPlace F)
  w_aux : New.FinPlace F → New.FinPlace L
  x_aux : ∀ u : New.FinPlace F, (New.LocField u)ˣ
  x_L : (New.LocField w_v)ˣ
  hx_L : localNormAt hw_v x_L = x
  η : (New.𝔸f F)ˣ →* ℂˣ
  η_open : IsOpen (η.ker : Set (New.𝔸f F)ˣ)
  η_pow : ∀ a : (New.𝔸f F)ˣ, η a ^ p = 1
  η_principal : ∀ z : Fˣ, η (New.principalIdele z) = 1
  η_localNorm : ∀ (u : New.FinPlace F) (w : New.FinPlace L) (hw : w.below F = u)
    (z : (New.LocField u)ˣ), η (New.locIdele u z) = 1 ↔ z ∈ (localNormAt hw).range
  K_L_open : IsOpen (K_L : Set (baseChangeQuat Q.D L).QuatAdelic)
  K_L_le : K_L ≤ (baseChangeQuat Q.D L).adelicOrderUnits 𝒪_L
  localOrder_at_wv : ∀ y : (baseChangeQuat Q.D L).atFinPlace w_v,
    y ∈ (baseChangeQuat Q.D L).localOrder 𝒪_L w_v ↔
      ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt w_v),
        M.map (algebraMap (New.LocInt w_v) (New.LocField w_v)) =
          baseChangeFinSplit Q.D (rfl : w_v.below F = w_v.below F) (Q.φ (w_v.below F)) y
  K_L_gal : ∀ g ∈ K_L, galoisAdelic Q.D σ g ∈ K_L
  wv_mem_SL : w_v ∈ S_L
  S_sub_SL : ∀ w : New.FinPlace L, w.below F ∈ Q.S → w ∈ S_L
  maxCompact_off_SL : ∀ w : New.FinPlace L, w ∉ S_L →
    IsMaximalCompactAt (baseChangeQuat Q.D L) K_L w
      (baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F)))
  r_w_pos : 0 < r_w
  r'_pos : 0 < r'
  r₀_ge : max r' r_w ≤ r₀
  level_at_wv : IsLocalLevelAt (baseChangeQuat Q.D L) K_L w_v
    (baseChangeFinSplit Q.D (rfl : w_v.below F = w_v.below F) (Q.φ (w_v.below F)))
    (locK1 w_v r_w)
  K_L_prod : ∀ g : (baseChangeQuat Q.D L).QuatAdelic,
    g ∈ K_L ↔ g ∈ (baseChangeQuat Q.D L).adelicOrderUnits 𝒪_L ∧
      ∀ w : New.FinPlace L,
        Units.map (baseChangeFinSplit Q.D (rfl : w.below F = w.below F)
          (Q.φ (w.below F))).toMonoidHom ((baseChangeQuat Q.D L).evalAt w g) ∈ K_L_loc w
  K_L_loc_wv : K_L_loc w_v = locK1 w_v r_w
  K_L_loc_order : ∀ (w : New.FinPlace L) (g : GL (Fin 2) (New.LocField w)), g ∈ K_L_loc w →
    (baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F))).symm g.val ∈
      (baseChangeQuat Q.D L).localOrder 𝒪_L w
  K'_F_open : IsOpen (K'_F : Set Q.D.QuatAdelic)
  K'_F_le : K'_F ≤ Q.K
  K'_F_prod : ∀ g : Q.D.QuatAdelic,
    g ∈ K'_F ↔ g ∈ Q.D.adelicOrderUnits Q.𝒪 ∧
      ∀ u : New.FinPlace F,
        Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u g) ∈ K'_F_loc u
  K'_F_loc_order : ∀ (u : New.FinPlace F) (g : GL (Fin 2) (New.LocField u)), g ∈ K'_F_loc u →
    (Q.φ u).symm g.val ∈ Q.D.localOrder Q.𝒪 u
  K'_F_loc_le_K_L_split : ∀ u : New.FinPlace F, u ∈ Q.S → u ≠ v →
    ∀ (w : New.FinPlace L) (hw : w.below F = u),
      (∀ z : (New.LocField u)ˣ, Matrix.GeneralLinearGroup.scalar (Fin 2) z ∈ K'_F_loc u →
        Q.ω (New.locIdele u z) = 1) ∧
      (∀ g : GL (Fin 2) (New.LocField u),
        g ∈ K'_F_loc u ↔ Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) g ∈ K_L_loc w)
  K'_F_loc_v : ∃ (hU₂_unit : ∀ u ∈ (locUnitCong w_v r_w r_w_pos).map (localNormAt hw_v),
      Valued.v (u : New.LocField v) = 1)
    (hU₂_cong : ∀ z : New.LocField v, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ u : (New.LocField v)ˣ, u ∈ (locUnitCong w_v r_w r_w_pos).map (localNormAt hw_v) ∧
        (u : New.LocField v) = z),
    (∀ u ∈ locUnitCong w_v r_w r_w_pos, Q.ω (New.locIdele v (localNormAt hw_v u)) = 1) ∧
    K'_F_loc v = locWildLevel v r' (localNormAt hw_v).range
      ((locUnitCong w_v r_w r_w_pos).map (localNormAt hw_v)) hU₂_unit hU₂_cong
  Ram_aux_nodup : Ram_aux.Nodup
  Ram_aux_props : ∀ u ∈ Ram_aux,
    u ∉ Q.S ∧ (w_aux u).below F = u ∧ (w_aux u).q = u.q ∧
    w_aux u ∈ S_L ∧ Valued.v (x_aux u).val = WithZero.exp (-1) ∧
    (∀ w : New.FinPlace L, w.below F = u → w = w_aux u) ∧
    K_L_loc (w_aux u) = locK1 (w_aux u) 1 ∧
    ∃ (hwu : (w_aux u).below F = u),
      x_aux u = localNormAt hwu (New.uniformizer (w_aux u)) ∧
      ∃ (hU₂_unit : ∀ z ∈ (locUnitCong (w_aux u) 1 one_pos).map (localNormAt hwu),
          Valued.v (z : New.LocField u) = 1)
        (hU₂_cong : ∀ z : New.LocField u, Valued.v (z - 1) ≤ WithZero.exp (-1) →
          ∃ a : (New.LocField u)ˣ, a ∈ (locUnitCong (w_aux u) 1 one_pos).map (localNormAt hwu) ∧
            (a : New.LocField u) = z),
        K'_F_loc u = locWildLevel u 1 (localNormAt hwu).range
          ((locUnitCong (w_aux u) 1 one_pos).map (localNormAt hwu)) hU₂_unit hU₂_cong
  unram_off_SL : ∀ u : New.FinPlace F, u ∉ Q.S → u ∉ Ram_aux →
    K'_F_loc u = locMaxCompact u ∧
    (∀ w : New.FinPlace L, w.below F = u → w ∉ S_L ∧ K_L_loc w = locMaxCompact w) ∧
    (((∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u) ∧
        ∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∨
      ∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p)
  maxCompact_F_off : ∀ u : New.FinPlace F, u ∉ Q.S →
    (∀ w : New.FinPlace L, w.below F = u → w ∉ S_L) →
    IsMaximalCompactAt Q.D K'_F u (Q.φ u)
  f_aux : DefiniteQuatFn Q.D (QuatWeight.parallel k)
  lam_aux : New.FinPlace F → ℂ
  f_aux_mem : f_aux ∈ DefiniteQuatFormsChar Q.D k K'_F Q.ω
  f_aux_ne : f_aux ≠ 0
  f_aux_U_v : quatHeckeOp (Q.D.diagAtPlace v (Q.φ v) x 1) K'_F f_aux = ι Q.α_v • f_aux
  f_aux_U_aux : ∀ u ∈ Ram_aux,
    lam_aux u ≠ 0 ∧ quatHeckeOp (Q.D.diagAtPlace u (Q.φ u) (x_aux u) 1) K'_F f_aux = lam_aux u • f_aux
  f_aux_T_off : ∀ u : New.FinPlace F, u ∉ Q.S →
    (∀ w : New.FinPlace L, w.below F = u → w ∉ S_L) →
    quatHeckeT Q.D u (Q.φ u) K'_F f_aux = Q.a_T u • f_aux

end Lib.HilbertGalois.BaseChange
