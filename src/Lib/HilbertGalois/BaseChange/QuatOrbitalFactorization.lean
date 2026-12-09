module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalSupport
public import Lib.HilbertGalois.BaseChange.QuatOrbitalVolume
public import Lib.HilbertGalois.BaseChange.QuatTraceSetupDef
import Lib.HilbertGalois.BaseChange.QuatOrbitalFactorizationF
import Lib.HilbertGalois.BaseChange.QuatOrbitalFactorizationL

/-! # Global-to-local factorization of definite (twisted) orbital sums -/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section OrbitalFactorization

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]
  {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
  {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
  {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ}

/-- **Global-to-local orbital factorization on `F`**: for regular `γ ∈ Q.Dˣ`, character
`χ = Q.ω * S.η^i`, and a pure restricted-product double-coset test function `g_F` (`g_F u = 1`
outside a finite set `s`), the global orbital sum factors as `quatOrbitalVol * ∏ᶠ u, O_{γ, u}`. -/
theorem globalOrbitalSum_eq_vol_mul_finprod_F (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (χ : (New.𝔸f F)ˣ →* ℂˣ)
    (hχ_unram : ∀ u : New.FinPlace F, u ∉ Q.S → u ∉ S.Ram_aux →
      ∀ z : (New.LocField u)ˣ, Valued.v z.val = 1 → χ (New.locIdele u z) = 1)
    (s : Finset (New.FinPlace F)) (g_F : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    (hsupp : ∀ u, u ∉ s → g_F u = 1) (γ : Q.D.Carrierˣ)
    (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val) :
    let ZK : Subgroup Q.D.QuatAdelic := Q.D.scalarAdelic.range ⊔ S.K'_F
    let H_γ : Subgroup Q.D.QuatAdelic :=
      (globalTwistedCent Q.D (MonoidHom.id _) γ).map Q.D.diagEmb
    let Z_γ : Subgroup Q.D.QuatAdelic :=
      (globalTwistedCent Q.D (MonoidHom.id _) γ ⊓ quatCenterSubgroup Q.D).map Q.D.diagEmb
    (∑ᶠ y : DoubleCoset.Quotient (H_γ : Set Q.D.QuatAdelic) (ZK : Set Q.D.QuatAdelic),
      ((Z_γ.relIndex (H_γ ⊓ (ConjAct.toConjAct y.out • ZK)) : ℂ)⁻¹) *
        ∏ᶠ u : New.FinPlace F, localDoubleCosetTestFn (χ.comp (New.locIdele u)) (S.K'_F_loc u)
          (g_F u) (Units.map (Q.φ u).toMonoidHom
            (Q.D.evalAt u (y.out⁻¹ * Q.D.diagEmb γ * y.out)))) =
    quatOrbitalVol Q.D Q.φ γ *
      ∏ᶠ u : New.FinPlace F,
        let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
        localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
          (localDoubleCosetTestFn (χ.comp (New.locIdele u)) (S.K'_F_loc u) (g_F u)) γ_u :=
  factF_globalOrbitalSum_eq_vol_mul_finprod_F S χ hχ_unram s g_F hsupp γ hreg

/-- **Global-to-local twisted orbital factorization on `L`** for `N_σ(δ) = γ`. -/
theorem globalTwistedOrbitalSum_eq_vol_mul_finprod_L (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (hσ_ord : orderOf σ = p)
    (hS_split : ∀ u ∈ Q.S, u ≠ v →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u))
    (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    (S : TwistedTraceSetup Q p σ w_v hw_v x) (s_L : Finset (New.FinPlace L))
    (g_L : ∀ w : New.FinPlace L, GL (Fin 2) (New.LocField w)) (hsupp : ∀ w, w ∉ s_L → g_L w = 1)
    (hscal : ∀ (w : New.FinPlace L) (z : (New.LocField w)ˣ),
      let Kw : Set (GL (Fin 2) (New.LocField w)) := S.K_L_loc w
      Matrix.GeneralLinearGroup.scalar (Fin 2) z * g_L w ∈ Kw * {g_L w} * Kw →
        Matrix.GeneralLinearGroup.scalar (Fin 2) z ∈ S.K_L_loc w)
    (γ : Q.D.Carrierˣ) (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val)
    (δ : (baseChangeQuat Q.D L).Carrierˣ)
    (hnorm : globalTwistedNorm Q.D σ p δ = Units.map (quatMap (algebraMap F L)).toMonoidHom γ)
    (f_loc : New.FinPlace F → ℂ)
    (h_nonsplit : ∀ (u : New.FinPlace F) (w : New.FinPlace L) (hw : w.below F = u)
      (hw_fix : New.FinPlace.comap σ.toRingHom w = w),
      let σ_loc := New.locMap σ.toRingHom hw_fix
      let δ_w := Units.map (baseChangeFinSplit Q.D (rfl : w.below F = w.below F)
        (Q.φ (w.below F))).toMonoidHom ((baseChangeQuat Q.D L).evalAt w
          ((baseChangeQuat Q.D L).diagEmb δ))
      f_loc u = localTwistedOrbitalSum σ_loc (locTwistedCentralizer σ_loc δ_w)
        (locTwistedCompactModCenter σ_loc δ_w) (S.K_L_loc w)
        (localDoubleCosetTestFn ((Q.ω.comp (New.locIdele u)).comp (localNormAt hw))
          (S.K_L_loc w) (g_L w)) δ_w)
    (h_split : ∀ u : New.FinPlace F,
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u) →
      ∃ (w₀ : New.FinPlace L)
        (hw_i : ∀ i : Fin p, ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀).below F = u)
        (e : ∀ i : Fin p, New.LocField u ≃+*
          New.LocField ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀)),
        (∀ i z, e i z = New.locMap (algebraMap F L) (hw_i i) z) ∧
        let δ_u : Fin p → GL (Fin 2) (New.LocField u) := fun i ↦
          Matrix.GeneralLinearGroup.map (e i).symm.toRingHom
            (Units.map (baseChangeFinSplit Q.D rfl (Q.φ _)).toMonoidHom
              ((baseChangeQuat Q.D L).evalAt ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀)
                ((baseChangeQuat Q.D L).diagEmb δ)))
        let Φ_u : (Fin p → GL (Fin 2) (New.LocField u)) → ℂ := fun g ↦
          ∏ i : Fin p, localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u)
            (Matrix.GeneralLinearGroup.map (e i).symm.toRingHom
              (g_L ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀))) (g i)
        f_loc u = splitTwistedOrbitalSum hp.pos (splitTwistedCentralizer hp.pos δ_u)
          (splitTwistedCompactModCenter hp.pos δ_u)
          (Subgroup.pi Set.univ fun _ : Fin p ↦ S.K'_F_loc u) Φ_u δ_u) :
    let D_L := baseChangeQuat Q.D L
    let ω_L := Q.ω.comp (Units.map (New.adeleNorm F L))
    let ZK : Subgroup D_L.QuatAdelic := D_L.scalarAdelic.range ⊔ S.K_L
    let H_δ : Subgroup D_L.QuatAdelic :=
      (globalTwistedCent D_L (galoisCarrier Q.D σ) δ).map D_L.diagEmb
    let Z_δ : Subgroup D_L.QuatAdelic :=
      (globalTwistedCent D_L (galoisCarrier Q.D σ) δ ⊓ quatCenterSubgroup D_L).map D_L.diagEmb
    (∑ᶠ y : DoubleCoset.Quotient (H_δ : Set D_L.QuatAdelic) (ZK : Set D_L.QuatAdelic),
      ((Z_δ.relIndex (H_δ ⊓ (ConjAct.toConjAct y.out • ZK)) : ℂ)⁻¹) *
        ∏ᶠ w : New.FinPlace L, localDoubleCosetTestFn (ω_L.comp (New.locIdele w)) (S.K_L_loc w)
          (g_L w) (Units.map (baseChangeFinSplit Q.D rfl (Q.φ (w.below F))).toMonoidHom
            (D_L.evalAt w (y.out⁻¹ * D_L.diagEmb δ * galoisAdelic Q.D σ y.out)))) =
    quatOrbitalVol Q.D Q.φ γ * ∏ᶠ u : New.FinPlace F, f_loc u :=
  factL_globalTwistedOrbitalSum_eq_vol_mul_finprod_L hp hdeg hσ_ord hS_split hw_v_uniq S s_L g_L
    hsupp hscal γ hreg δ hnorm f_loc h_nonsplit h_split

end OrbitalFactorization
end Lib.HilbertGalois.BaseChange
