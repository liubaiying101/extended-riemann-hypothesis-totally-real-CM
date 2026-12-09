module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalProd
public import Lib.HilbertGalois.BaseChange.QuatOrbitalTraceFormula
public import Lib.HilbertGalois.BaseChange.V0OrbitalCompositeOp
public import Lib.HilbertGalois.BaseChange.V0OrbitalCompositeOpDefs
import Lib.HilbertGalois.BaseChange.QuatFiniteDim
import Lib.HilbertGalois.BaseChange.QuatGlobalNormMatching
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTriv
import Lib.HilbertGalois.BaseChange.QuatOrbitalClassMatchingAux1
import Lib.HilbertGalois.BaseChange.QuatOrbitalClassMatchingAux2
import Lib.HilbertGalois.BaseChange.QuatOrbitalClassMatchingAux3
import Lib.HilbertGalois.BaseChange.QuatOrbitalClassMatchingAux4
import Lib.HilbertGalois.BaseChange.QuatOrbitalClassMatchingAux5
import Lib.HilbertGalois.BaseChange.QuatOrbitalFactorization
import Lib.HilbertGalois.BaseChange.QuatOrbitalNormKernel
import Lib.HilbertGalois.BaseChange.QuatOrbitalRegrouping
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFn
import Lib.HilbertGalois.BaseChange.QuatTraceExpansion
import Lib.HilbertGalois.BaseChange.V0EtaFactor
import Lib.HilbertGalois.BaseChange.V0OrbitalTestFn
import Lib.HilbertGalois.BaseChange.V0OrbitalTestFnL
import Lib.HilbertGalois.BaseChange.V0PlaceMatching
import Mathlib.Algebra.BigOperators.Finprod

/-! # Global class-sum comparison for a single pure double coset with `U_{v₀}^{M_{v₀}}` -/
@[expose] public section
noncomputable section
open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois
namespace Lib.HilbertGalois.BaseChange
section V0ClassMatching
variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

/-- **Single pure double-coset global class-sum matching (`U_{v₀}^{M_{v₀}}`-regularized)**. -/
theorem v0_single_doubleCoset_classSum_eq {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v)
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (w_v : New.FinPlace L) (hw_v : w_v.below F = v) (hw_v_q : w_v.q = v.q)
    (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    (x : (New.LocField v)ˣ) (hx : Valued.v x.val = WithZero.exp (-1))
    (hS_split : ∀ u ∈ Q.S, u ≠ v →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u))
    (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (hv₀_S : v₀ ∈ Q.S) (hv₀_ne : v₀ ≠ v)
    (r_v0 : ℕ) (hr_v0 : 0 < r_v0) (hKF_v0 : S.K'_F_loc v₀ = locK1 v₀ r_v0)
    (w₁₀ : New.FinPlace L) (hw₁₀ : w₁₀.below F = v₀)
    (hw₁₀_split : ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = v₀ ∧ w₂.below F = v₀)
    (hKL_v0 : ∀ w : New.FinPlace L, w.below F = v₀ → S.K_L_loc w = locK1 w r_v0)
    (M_v0 : ℕ) (hM_v0 : 1 ≤ M_v0) (M : ℕ) (hM : S.r₀ ≤ M)
    (M_aux : New.FinPlace F → ℕ) (hM_aux : ∀ u ∈ S.Ram_aux, 1 ≤ M_aux u)
    (T : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L)
    (hT : ∀ u ∈ T, u ∉ Q.S ∧ (w_pick u).below F = u ∧ w_pick u ∉ S.S_L ∧
      ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)
    (C_v : ℂ) (C_aux : New.FinPlace F → ℂ)
    (hC_v : ∀ (γ : GL (Fin 2) (New.LocField v)) (δ : GL (Fin 2) (New.LocField w_v))
      (hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v),
      IsLocalNormAt hw_v (New.locMap σ.toRingHom hw_fix) p δ γ → γ.val.trace ^ 2 ≠ 4 * γ.val.det →
      localTwistedOrbitalSum (New.locMap σ.toRingHom hw_fix)
        (locTwistedCentralizer (New.locMap σ.toRingHom hw_fix) δ)
        (locTwistedCompactModCenter (New.locMap σ.toRingHom hw_fix) δ) (locK1 w_v S.r_w)
        (localDoubleCosetTestFn ((Q.ω.comp (New.locIdele v)).comp (localNormAt hw_v))
          (locK1 w_v S.r_w) (TauCeti.diagGL ![S.x_L ^ M, 1])) δ =
      C_v * localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) (S.K'_F_loc v)
        (localDoubleCosetTestFn (Q.ω.comp (New.locIdele v)) (S.K'_F_loc v)
          (TauCeti.diagGL ![x ^ M, 1])) γ)
    (hC_aux : ∀ u ∈ S.Ram_aux, ∀ (hwu : (S.w_aux u).below F = u)
      (hwu_fix : New.FinPlace.comap σ.toRingHom (S.w_aux u) = S.w_aux u)
      (γ : GL (Fin 2) (New.LocField u)) (δ : GL (Fin 2) (New.LocField (S.w_aux u))),
      IsLocalNormAt hwu (New.locMap σ.toRingHom hwu_fix) p δ γ → γ.val.trace ^ 2 ≠ 4 * γ.val.det →
      localTwistedOrbitalSum (New.locMap σ.toRingHom hwu_fix)
        (locTwistedCentralizer (New.locMap σ.toRingHom hwu_fix) δ)
        (locTwistedCompactModCenter (New.locMap σ.toRingHom hwu_fix) δ) (locK1 (S.w_aux u) 1)
        (localDoubleCosetTestFn ((Q.ω.comp (New.locIdele u)).comp (localNormAt hwu))
          (locK1 (S.w_aux u) 1) (TauCeti.diagGL ![New.uniformizer (S.w_aux u) ^ M_aux u, 1])) δ =
      C_aux u * localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) (S.K'_F_loc u)
        (localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u)
          (TauCeti.diagGL ![S.x_aux u ^ M_aux u, 1])) γ)
    (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    (a_F : MonoidAlgebra ℂ Q.D.QuatAdelic)
    (a_L : MonoidAlgebra ℂ (baseChangeQuat Q.D L).QuatAdelic)
    (ha_F : ∀ q : Q.D.QuatAdelic ⧸ S.K'_F, New.Variety.cosetFn S.K'_F a_F q =
      open scoped Classical in
      let KF : Set Q.D.QuatAdelic := S.K'_F
      let gF0 := quatFinProd Q.D Q.φ (heckeSupportF_v0 S v₀ T)
        (heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_T)
      if q.out ∈ KF * {gF0} * KF then 1 else 0)
    (ha_L : ∀ q : (baseChangeQuat Q.D L).QuatAdelic ⧸ S.K_L, New.Variety.cosetFn S.K_L a_L q =
      open scoped Classical in
      let KL : Set (baseChangeQuat Q.D L).QuatAdelic := S.K_L
      let gL0 := quatFinProd (baseChangeQuat Q.D L)
        (fun w ↦ baseChangeFinSplit Q.D rfl (Q.φ (w.below F)))
        (heckeSupportL_v0 S w₁₀ T w_pick)
        (heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T)
      if q.out ∈ KL * {gL0} * KL then 1 else 0) :
    let D_L := baseChangeQuat Q.D L
    let ω_L := Q.ω.comp (Units.map (New.adeleNorm F L))
    let ZK_L : Subgroup D_L.QuatAdelic := D_L.scalarAdelic.range ⊔ S.K_L
    let ZK_F : Subgroup Q.D.QuatAdelic := Q.D.scalarAdelic.range ⊔ S.K'_F
    let QL := DoubleCoset.Quotient (D_L.diagEmb.range : Set D_L.QuatAdelic)
      (ZK_L : Set D_L.QuatAdelic)
    let QF := DoubleCoset.Quotient (Q.D.diagEmb.range : Set Q.D.QuatAdelic)
      (ZK_F : Set Q.D.QuatAdelic)
    (∑ᶠ c : QL, ((quatCenterSubgroup D_L).relIndex
        ((ConjAct.toConjAct c.out • ZK_L).comap D_L.diagEmb) : ℂ)⁻¹ *
        ∑ᶠ q : D_L.Carrierˣ ⧸ quatCenterSubgroup D_L,
          quatCentralTestFn D_L S.K_L ω_L a_L
            (c.out⁻¹ * D_L.diagEmb q.out * galoisAdelic Q.D σ c.out) *
          LinearMap.trace ℂ (QuatWeightSpace L (QuatWeight.parallel k))
            ((galoisWeightMap σ k).comp (D_L.weightRep (QuatWeight.parallel k) q.out))) =
    ((C_v * (S.Ram_aux.map C_aux).prod) / (p : ℂ)) * ∑ i : Fin p,
      ∑ᶠ c : QF, ((quatCenterSubgroup Q.D).relIndex
          ((ConjAct.toConjAct c.out • ZK_F).comap Q.D.diagEmb) : ℂ)⁻¹ *
          ∑ᶠ q : Q.D.Carrierˣ ⧸ quatCenterSubgroup Q.D,
            quatCentralTestFn Q.D S.K'_F (Q.ω * S.η ^ i.1) a_F
              (c.out⁻¹ * Q.D.diagEmb q.out * c.out) *
            LinearMap.trace ℂ (QuatWeightSpace F (QuatWeight.parallel k))
              (Q.D.weightRep (QuatWeight.parallel k) q.out) := by
  classical
  intro D_L ω_L ZK_L ZK_F QL QF
  let gF := heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_T
  let gL := heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T
  let sF := heckeSupportF_v0 S v₀ T
  let sL := heckeSupportL_v0 S w₁₀ T w_pick
  have hgF_supp : ∀ u, u ∉ sF → gF u = 1 := fun _ hu ↦ heckeLocalMatF_v0_eq_one_off S hu
  have hgL_supp : ∀ w, w ∉ sL → gL w = 1 := fun _ hw ↦ heckeLocalMatL_v0_eq_one_off S hw
  have hscal := v0_testFnAux_scalar_triv hp hdeg hσ_ord hw_v_q hx S v₀ r_v0 hr_v0 hKF_v0
    w₁₀ hw₁₀ hw₁₀_split hKL_v0 M_v0 M M_aux T w_pick hT g_T
  have hω_L_open : IsOpen (ω_L.ker : Set (New.𝔸f L)ˣ) :=
    Q.ω_open.preimage (New.continuous_adeleNorm F L).units_map
  have hω_L_K : ∀ z : (New.𝔸f L)ˣ, D_L.scalarAdelic z ∈ S.K_L → ω_L z = 1 :=
    fun z hz ↦ omega_L_triv_on_K_L S hp hdeg hσ_ord hS_split z hz
  have hχ_K (i : Fin p) : ∀ z : (New.𝔸f F)ˣ, Q.D.scalarAdelic z ∈ S.K'_F → (Q.ω * S.η ^ i.1) z = 1 :=
    fun z hz ↦ omega_eta_triv_on_K'_F S hp hdeg hσ_ord hS_split i z hz
  have hχ_open (i : Fin p) : IsOpen (((Q.ω * S.η ^ i.1).ker : Subgroup _) : Set (New.𝔸f F)ˣ) :=
    classMatchingAux_isOpen_ker_mul_pow Q.ω S.η Q.ω_open S.η_open i.1
  have hχ_unram (i : Fin p) := classMatchingAux_chi_unram S (Q.ω * S.η ^ i.1) (hχ_K i)
  have hω_L_unram := classMatchingAux_omega_L_unram S ω_L hω_L_K
  have hΦ_L_finprod := quatCentralTestFn_doubleCoset_eq_finprod_L S ω_L hω_L_open hω_L_K
    sL gL hgL_supp hscal.2 a_L ha_L
  have hΦ_F_finprod (i : Fin p) := quatCentralTestFn_doubleCoset_eq_finprod_F S (Q.ω * S.η ^ i.1)
    (hχ_open i) (hχ_K i) sF gF hgF_supp hscal.1 a_F ha_F
  have hL_reg_of_ne := classMatchingAux_L_reg_of_ne S ω_L hω_L_unram sL gL hgL_supp a_L hΦ_L_finprod
    (v0_testFnAux_L_regular hp hdeg hσ_ord hw_v_q hw_v_uniq hx S v₀ hv₀_S hv₀_ne r_v0 w₁₀ hw₁₀
      hw₁₀_split hKL_v0 M_v0 hM_v0 M hM M_aux T w_pick hT g_T)
  have hF_reg_of_ne (i : Fin p) :=
    classMatchingAux_F_reg_of_ne S (Q.ω * S.η ^ i.1) (hχ_unram i) sF gF hgF_supp a_F (hΦ_F_finprod i)
      (v0_testFnAux_F_regular hx S v₀ hv₀_ne r_v0 hKF_v0 M_v0 hM_v0 M hM M_aux T g_T)
  have hF_finprod_mulSupp (i : Fin p) :=
    classMatchingAux_F_finprod_mulSupp S (Q.ω * S.η ^ i.1) (hχ_unram i) sF gF hgF_supp
  let Φ_L := quatCentralTestFn D_L S.K_L ω_L a_L
  let w_L : D_L.Carrierˣ → ℂ := fun δ ↦ LinearMap.trace ℂ (QuatWeightSpace L (QuatWeight.parallel k))
    ((galoisWeightMap σ k).comp (D_L.weightRep (QuatWeight.parallel k) δ))
  let Φ_F (i : Fin p) := quatCentralTestFn Q.D S.K'_F (Q.ω * S.η ^ i.1) a_F
  let w_F : Q.D.Carrierˣ → ℂ := fun γ ↦ LinearMap.trace ℂ (QuatWeightSpace F (QuatWeight.parallel k))
    (Q.D.weightRep (QuatWeight.parallel k) γ)
  have hD_L : D_L.IsDefiniteQuat := isDefiniteQuat_baseChange Q.D Q.D_def
  have hτ_L_diag := classMatchingAux_galoisAdelic_diagEmb Q.D σ
  have hτ_L_ZK := classMatchingAux_galoisAdelic_mem_ZK Q.D σ S.K_L S.K_L_gal
  have hΦ_L_ZK := classMatchingAux_Phi_L_ZK Q.D σ S.K_L S.K_L_gal Q.ω hω_L_K a_L _ ha_L
  have hΦ_L_center := classMatchingAux_Phi_L_center Q.D σ k S.K_L Q.ω hω_L_K Q.ω_principal a_L _ ha_L
  have hw_L_conj := classMatchingAux_w_L_conj Q.D σ k
  have hL_regroup := classSum_eq_sum_twistedConj_orbital D_L S.K_L (galoisAdelic Q.D σ)
    (galoisCarrier Q.D σ) hτ_L_diag Φ_L w_L
    (definite_quat_finiteDimensional D_L hD_L S.𝒪_L S.K_L S.K_L_open S.K_L_le k ω_L).1
    (fun c ↦ relIndex_quatCenter_stab_pos D_L hD_L S.𝒪_L S.K_L S.K_L_le c.out)
    (fun c ↦ classMatchingAux_coset_supp D_L hD_L S.𝒪_L S.K_L S.K_L_le ω_L a_L c.out (galoisAdelic Q.D σ c.out))
    hτ_L_ZK hΦ_L_ZK hΦ_L_center hw_L_conj
    (fun δ g hne h hmk ↦ (twisted_stab_mod_center_eq_of_trd_ne_zero Q.D hp hdeg σ hσ_ord).2
      δ h (hL_reg_of_ne δ g hne).2 hmk)
  have hF_ZK (i : Fin p) := classMatchingAux_Phi_F_ZK Q.D S.K'_F (Q.ω * S.η ^ i.1) (hχ_K i) a_F _ ha_F
  have hF_center (i : Fin p) := classMatchingAux_Phi_F_center Q.D k S.K'_F (Q.ω * S.η ^ i.1) (hχ_K i)
    (fun a ↦ by simp [S.η_principal, Q.ω_principal]) a_F _ ha_F
  have hw_F_conj := classMatchingAux_w_F_conj Q.D k
  have hF_regroup (i : Fin p) := classSum_eq_sum_twistedConj_orbital Q.D S.K'_F (MulEquiv.refl _)
    (MonoidHom.id _) (fun _ ↦ rfl) (Φ_F i) w_F
    (definite_quat_finiteDimensional Q.D Q.D_def Q.𝒪 S.K'_F S.K'_F_open (S.K'_F_le.trans Q.K_le) k (Q.ω * S.η ^ i.1)).1
    (fun c ↦ relIndex_quatCenter_stab_pos Q.D Q.D_def Q.𝒪 S.K'_F (S.K'_F_le.trans Q.K_le) c.out)
    (fun c ↦ classMatchingAux_coset_supp Q.D Q.D_def Q.𝒪 S.K'_F (S.K'_F_le.trans Q.K_le) _ a_F c.out c.out)
    (fun _ hk ↦ hk) (hF_ZK i) (hF_center i) hw_F_conj
    (fun γ g hne h hmk ↦ ⟨1, (quatCenterSubgroup Q.D).one_mem, by
      simpa using (twisted_stab_mod_center_eq_of_trd_ne_zero Q.D hp hdeg σ hσ_ord).1
        γ h (hF_reg_of_ne i γ g hne).2 hmk⟩)
  let CL := Quotient (twistedConjSetoid D_L (galoisCarrier Q.D σ))
  let CF := Quotient (twistedConjSetoid Q.D (MonoidHom.id _))
  let orbL := classMatchingAux_orbTerm D_L S.K_L (galoisAdelic Q.D σ) (galoisCarrier Q.D σ) Φ_L w_L
  let orbF (i : Fin p) := classMatchingAux_orbTerm Q.D S.K'_F (MulEquiv.refl _) (MonoidHom.id _) (Φ_F i) w_F
  let termL (cl : CL) : ℂ := orbL cl.out.out
  let termF (i : Fin p) (cl : CF) : ℂ := orbF i cl.out.out
  let sumF (cl : CF) : ℂ := ((C_v * (S.Ram_aux.map C_aux).prod) / (p : ℂ)) * ∑ i : Fin p, termF i cl
  have horbL_congr {δ₁ δ₂} := classMatchingAux_orbTerm_congr D_L S.K_L (galoisAdelic Q.D σ)
    (galoisCarrier Q.D σ) hτ_L_diag Φ_L w_L hΦ_L_ZK hΦ_L_center hw_L_conj (δ₁ := δ₁) (δ₂ := δ₂)
  have horbF_congr (i : Fin p) {γ₁ γ₂} := classMatchingAux_orbTerm_congr Q.D S.K'_F (MulEquiv.refl _)
    (MonoidHom.id _) (fun _ ↦ rfl) (Φ_F i) w_F (hF_ZK i) (hF_center i) hw_F_conj (δ₁ := γ₁) (δ₂ := γ₂)
  have hL_fin : (Function.support termL).Finite :=
    classMatchingAux_supp_orb D_L S.K_L (galoisAdelic Q.D σ) (galoisCarrier Q.D σ) hτ_L_diag Φ_L w_L
      hΦ_L_ZK hΦ_L_center hw_L_conj
      (definite_quat_finiteDimensional D_L hD_L S.𝒪_L S.K_L S.K_L_open S.K_L_le k ω_L).1
      (fun c ↦ classMatchingAux_coset_supp D_L hD_L S.𝒪_L S.K_L S.K_L_le ω_L a_L c.out (galoisAdelic Q.D σ c.out))
  have hF_fin (i : Fin p) : (Function.support (termF i)).Finite :=
    classMatchingAux_supp_orb Q.D S.K'_F (MulEquiv.refl _) (MonoidHom.id _) (fun _ ↦ rfl) (Φ_F i) w_F
      (hF_ZK i) (hF_center i) hw_F_conj
      (definite_quat_finiteDimensional Q.D Q.D_def Q.𝒪 S.K'_F S.K'_F_open (S.K'_F_le.trans Q.K_le) k (Q.ω * S.η ^ i.1)).1
      (fun c ↦ classMatchingAux_coset_supp Q.D Q.D_def Q.𝒪 S.K'_F (S.K'_F_le.trans Q.K_le) _ a_F c.out c.out)
  have hsum_fin : (Function.support sumF).Finite := classMatchingAux_support_weighted_sum_finite _ termF hF_fin
  let A_L : Finset CL := hL_fin.toFinset
  let A_F : Finset CF := hsum_fin.toFinset
  have hF_vol (γ : Q.D.Carrierˣ) (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val) (i : Fin p) :
      orbF i γ = w_F γ * (quatOrbitalVol Q.D Q.φ γ * ∏ᶠ u : New.FinPlace F,
        let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
        localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
          (localDoubleCosetTestFn ((Q.ω * S.η ^ i.1).comp (New.locIdele u)) (S.K'_F_loc u) (gF u)) γ_u) := by
    dsimp only [orbF, classMatchingAux_orbTerm, Φ_F, MulEquiv.coe_refl, MulEquiv.refl_apply]
    rw [finsum_congr fun x ↦ congrArg _ (hΦ_F_finprod i _)]
    exact congrArg (w_F γ * ·)
      (globalOrbitalSum_eq_vol_mul_finprod_F S (Q.ω * S.η ^ i.1) (hχ_unram i) sF gF hgF_supp γ hreg)
  let inertCond (γ : Q.D.Carrierˣ) : Prop :=
    ∀ u : New.FinPlace F, u ∉ Q.S → u ∉ S.Ram_aux →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p) →
      (2 * (p : ℤ)) ∣ (Valued.v (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))).val.det).log
  let localNormCond (γ : Q.D.Carrierˣ) : Prop :=
    ∀ (u : New.FinPlace F) (w : New.FinPlace L) (hw : w.below F = u)
      (hw_fix : New.FinPlace.comap σ.toRingHom w = w),
      ∃ δ_w, IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ_w
        (Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ)))
  have hL_match (γ : Q.D.Carrierˣ) (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val) (δ : D_L.Carrierˣ)
      (hnorm : globalTwistedNorm Q.D σ p δ = Units.map (quatMap (algebraMap F L)).toMonoidHom γ) :
      orbL δ = open scoped Classical in
        if inertCond γ then (C_v * (S.Ram_aux.map C_aux).prod) * orbF ⟨0, hp.pos⟩ γ else 0 := by
    have hm := v0_single_doubleCoset_matched_orbital_eq hp hdeg hσ_ord hw_v_q hw_v_uniq hx
      hS_split S v₀ hv₀_S hv₀_ne r_v0 hr_v0 hKF_v0 w₁₀ hw₁₀ hw₁₀_split hKL_v0 M_v0 M M_aux
      T w_pick hT C_v C_aux hC_v hC_aux g_T γ hreg δ hnorm
    have hw_eq : w_L δ = w_F γ :=
      archimedean_twisted_weight_trace Q.D hp hdeg σ hσ_ord k γ δ ⟨1, by simpa using hnorm⟩
    conv_lhs => dsimp only [orbL, classMatchingAux_orbTerm, Φ_L]
    rw [finsum_congr fun x ↦ congrArg _ (hΦ_L_finprod _), hm, hw_eq]
    split_ifs with hinert
    · rw [hF_vol γ hreg ⟨0, hp.pos⟩]; simp only [pow_zero, mul_one]; dsimp only [gF]; ring
    · simp
  have hη_ker := eta_ker_eq_principal_sup_adeleNorm hp hdeg hσ_ord hw_v_q hw_v_uniq S
  by_cases hC0 : C_v * (S.Ram_aux.map C_aux).prod = 0
  · rw [show (∑ᶠ c : QL, ((quatCenterSubgroup D_L).relIndex
        ((ConjAct.toConjAct c.out • ZK_L).comap D_L.diagEmb) : ℂ)⁻¹ *
        ∑ᶠ q : D_L.Carrierˣ ⧸ quatCenterSubgroup D_L,
          Φ_L (c.out⁻¹ * D_L.diagEmb q.out * galoisAdelic Q.D σ c.out) * w_L q.out) =
        ∑ᶠ cl : CL, termL cl from hL_regroup]
    exact classMatchingAux_sum_zero_of_C_eq_zero Q.D Q.D_def Q.φ hp hdeg σ hσ_ord termL orbL
      (orbF ⟨0, hp.pos⟩) inertCond _ hC0 hL_fin
      (fun cl hne ↦ by
        obtain ⟨x_dc, hx_dc⟩ := classMatchingAux_finsum_exists_ne_zero _ (mul_ne_zero_iff.mp hne).2
        exact (hL_reg_of_ne cl.out.out x_dc.out (right_ne_zero_of_mul hx_dc)).1)
      (fun cl h ↦ horbL_congr ((congrArg (Quotient.mk _) (QuotientGroup.out_eq' cl.out)).trans (Quotient.sound ⟨h, rfl⟩)))
      hL_match _
  have hLHS_eq : (∑ᶠ c : QL, ((quatCenterSubgroup D_L).relIndex
      ((ConjAct.toConjAct c.out • ZK_L).comap D_L.diagEmb) : ℂ)⁻¹ *
      ∑ᶠ q : D_L.Carrierˣ ⧸ quatCenterSubgroup D_L,
        Φ_L (c.out⁻¹ * D_L.diagEmb q.out * galoisAdelic Q.D σ c.out) * w_L q.out) = ∑ cl ∈ A_L, termL cl := by
    rw [hL_regroup]; exact finsum_eq_sum _ hL_fin
  have hRHS_eq : ((C_v * (S.Ram_aux.map C_aux).prod) / (p : ℂ)) * ∑ i : Fin p,
      (∑ᶠ c : QF, ((quatCenterSubgroup Q.D).relIndex
          ((ConjAct.toConjAct c.out • ZK_F).comap Q.D.diagEmb) : ℂ)⁻¹ *
          ∑ᶠ q : Q.D.Carrierˣ ⧸ quatCenterSubgroup Q.D,
            Φ_F i (c.out⁻¹ * Q.D.diagEmb q.out * c.out) * w_F q.out) = ∑ cl ∈ A_F, sumF cl := by
    rw [Finset.sum_congr rfl fun i _ ↦ by
      have h := hF_regroup i; dsimp only [MulEquiv.coe_refl, MulEquiv.refl_apply] at h; exact h]
    exact classMatchingAux_finsum_swap_weighted _ termF hF_fin hsum_fin
  rw [hLHS_eq, hRHS_eq]
  have hF_crit (cl : CF) (hcl : cl ∈ A_F) :
      ∃ (γ : Q.D.Carrierˣ) (δ : D_L.Carrierˣ),
        Quotient.mk (twistedConjSetoid Q.D (MonoidHom.id _)) (QuotientGroup.mk γ) = cl ∧
        (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val ∧
        globalTwistedNorm Q.D σ p δ = Units.map (quatMap (algebraMap F L)).toMonoidHom γ ∧
        sumF cl = (C_v * (S.Ram_aux.map C_aux).prod) * orbF ⟨0, hp.pos⟩ γ ∧ inertCond γ := by
    have hsum_ne := hsum_fin.mem_toFinset.mp hcl
    have hne_i : ∃ i : Fin p, termF i cl ≠ 0 := by
      by_contra h0; push Not at h0; exact hsum_ne (by simp [sumF, h0])
    obtain ⟨i₀, hi₀⟩ := hne_i
    let γ₀ := cl.out.out
    obtain ⟨y₀, hy₀⟩ := classMatchingAux_finsum_exists_ne_zero _ (mul_ne_zero_iff.mp hi₀).2
    have hreg₀ := hF_reg_of_ne i₀ γ₀ y₀.out (right_ne_zero_of_mul hy₀)
    have hO_ne : ∀ u : New.FinPlace F, ∃ i : Fin p,
        let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ₀))
        localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
          (localDoubleCosetTestFn ((Q.ω * S.η ^ i.1).comp (New.locIdele u)) (S.K'_F_loc u) (gF u)) γ_u ≠ 0 := by
      have hterm0 := hF_vol γ₀ hreg₀.1 i₀; change termF i₀ cl = _ at hterm0; rw [hterm0] at hi₀
      exact fun u ↦ ⟨i₀, classMatchingAux_finprod_ne_zero_of_finite_mulSupport _
        (hF_finprod_mulSupp i₀ γ₀ hreg₀.1) (right_ne_zero_of_mul (right_ne_zero_of_mul hi₀)) u⟩
    obtain ⟨z, hz_fac, hz_crit⟩ := v0_localEtaFactor_main hp hdeg hσ_ord hw_v_q hw_v_uniq hx
      hS_split S v₀ hv₀_S hv₀_ne M_v0 M hM M_aux hM_aux T
      (fun u hu ↦ ⟨(hT u hu).1, (hT u hu).2.2.2⟩) g_T γ₀ hreg₀.1 hO_ne
    exact classMatchingAux_F_crit_core Q.D Q.D_def Q.φ hp hdeg σ hσ_ord S.η S.η_pow hη_ker
      (C_v * (S.Ram_aux.map C_aux).prod) (· ∉ Q.S) (· ∉ S.Ram_aux) termF (orbF ⟨0, hp.pos⟩)
      cl hreg₀.1 hsum_ne z (fun i ↦ by
        change orbF i γ₀ = _ * orbF ⟨0, hp.pos⟩ γ₀
        rw [hF_vol γ₀ hreg₀.1 i, hF_vol γ₀ hreg₀.1 ⟨0, hp.pos⟩, hz_fac i]; simp only [pow_zero, mul_one]; ring)
      hz_crit (fun γ hmk_γ ↦ horbF_congr ⟨0, hp.pos⟩
        ((congrArg (Quotient.mk _) (QuotientGroup.out_eq' cl.out)).trans ((Quotient.out_eq' cl).trans hmk_γ.symm)))
  let toF (cl : CL) : CF :=
    Quotient.mk (twistedConjSetoid Q.D (MonoidHom.id _))
      (QuotientGroup.mk (exists_base_conj_of_globalTwistedNorm Q.D Q.D_def Q.φ hp hdeg σ hσ_ord cl.out.out).choose)
  let toL (cl : CF) : CL :=
    if h : cl ∈ A_F then
      Quotient.mk (twistedConjSetoid D_L (galoisCarrier Q.D σ)) (QuotientGroup.mk (hF_crit cl h).choose_spec.choose)
    else Quotient.mk (twistedConjSetoid D_L (galoisCarrier Q.D σ)) (QuotientGroup.mk 1)
  have hL_crit (cl : CL) (hcl : cl ∈ A_L) :
      let hex := exists_base_conj_of_globalTwistedNorm Q.D Q.D_def Q.φ hp hdeg σ hσ_ord cl.out.out
      let γ := hex.choose
      let δ := hex.choose_spec.choose⁻¹ * cl.out.out * galoisCarrier Q.D σ hex.choose_spec.choose
      Quotient.mk (twistedConjSetoid D_L (galoisCarrier Q.D σ)) (QuotientGroup.mk δ) = cl ∧
      (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val ∧
      globalTwistedNorm Q.D σ p δ = Units.map (quatMap (algebraMap F L)).toMonoidHom γ ∧
      termL cl = sumF (toF cl) ∧
      ∃ z : (New.𝔸f F)ˣ, z ∈ (Units.map (New.adeleNorm F L)).range ∧
        ∀ a : Fˣ, New.principalIdele a * z ∈ (Units.map (New.adeleNorm F L)).range ↔
          (localNormCond (Units.map (algebraMap F Q.D.Carrier).toMonoidHom a * γ) ∧
            inertCond (Units.map (algebraMap F Q.D.Carrier).toMonoidHom a * γ)) := by
    have hcl_ne : termL cl ≠ 0 := hL_fin.mem_toFinset.mp hcl
    let hex := exists_base_conj_of_globalTwistedNorm Q.D Q.D_def Q.φ hp hdeg σ hσ_ord cl.out.out
    let γ := hex.choose; let h := hex.choose_spec.choose; let δ := h⁻¹ * cl.out.out * galoisCarrier Q.D σ h
    have hh := hex.choose_spec.choose_spec
    have hreg_N : (2 * (globalTwistedNorm Q.D σ p cl.out.out).val.re) ^ 2 ≠
        4 * quatNrd (globalTwistedNorm Q.D σ p cl.out.out).val := by
      obtain ⟨x_dc, hx_dc⟩ := classMatchingAux_finsum_exists_ne_zero _ (mul_ne_zero_iff.mp hcl_ne).2
      exact (hL_reg_of_ne cl.out.out x_dc.out (right_ne_zero_of_mul hx_dc)).1
    have hnorm := classMatchingAux_norm_of_conj Q.D σ hσ_ord cl.out.out γ h hh
    have hreg_γ := classMatchingAux_reg_of_conj Q.D σ cl.out.out γ h hh hreg_N
    have hmk_δ : Quotient.mk (twistedConjSetoid D_L (galoisCarrier Q.D σ)) (QuotientGroup.mk δ) = cl :=
      (classMatchingAux_twistedConj_mk_eq_of_conj D_L (galoisCarrier Q.D σ) rfl).symm.trans
        ((congrArg (Quotient.mk _) (QuotientGroup.out_eq' cl.out)).trans (Quotient.out_eq' cl))
    have hterm_eq : termL cl = orbL δ :=
      horbL_congr ((congrArg (Quotient.mk _) (QuotientGroup.out_eq' cl.out)).trans ((Quotient.out_eq' cl).trans hmk_δ.symm))
    rw [hterm_eq, hL_match γ hreg_γ δ hnorm] at hcl_ne
    split_ifs at hcl_ne with hinert
    · have hF0_ne := right_ne_zero_of_mul hcl_ne
      have hO_ne : ∀ u : New.FinPlace F, ∃ i : Fin p,
          let γ_u := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb γ))
          localOrbitalSum (locCentralizer γ_u) (locCompactModCenter γ_u) (S.K'_F_loc u)
            (localDoubleCosetTestFn ((Q.ω * S.η ^ i.1).comp (New.locIdele u)) (S.K'_F_loc u) (gF u)) γ_u ≠ 0 := by
        have h0' := hF0_ne; rw [hF_vol γ hreg_γ ⟨0, hp.pos⟩] at h0'
        exact fun u ↦ ⟨⟨0, hp.pos⟩, classMatchingAux_finprod_ne_zero_of_finite_mulSupport _
          (hF_finprod_mulSupp ⟨0, hp.pos⟩ γ hreg_γ) (right_ne_zero_of_mul (right_ne_zero_of_mul h0')) u⟩
      obtain ⟨z, hz_fac, hz_crit⟩ := v0_localEtaFactor_main hp hdeg hσ_ord hw_v_q hw_v_uniq hx
        hS_split S v₀ hv₀_S hv₀_ne M_v0 M hM M_aux hM_aux T
        (fun u hu ↦ ⟨(hT u hu).1, (hT u hu).2.2.2⟩) g_T γ hreg_γ hO_ne
      have hcongr (i : Fin p) : termF i (toF cl) = orbF i γ :=
        horbF_congr i ((congrArg (Quotient.mk _) (QuotientGroup.out_eq' (toF cl).out)).trans (Quotient.out_eq' (toF cl)))
      have hcore := classMatchingAux_L_crit_core Q.D Q.D_def Q.φ hp hdeg σ hσ_ord S.η hη_ker
        (C_v * (S.Ram_aux.map C_aux).prod) (· ∉ Q.S) (· ∉ S.Ram_aux) γ δ hreg_γ hnorm hinert z hz_crit
        (termL cl) (fun i ↦ termF i (toF cl)) (orbF ⟨0, hp.pos⟩ γ)
        (by rw [hterm_eq, hL_match γ hreg_γ δ hnorm, ite_eq_left_iff.mpr fun h ↦ absurd hinert h])
        (hcongr ⟨0, hp.pos⟩) (fun i ↦ by
          rw [hcongr i, hcongr ⟨0, hp.pos⟩, hF_vol γ hreg_γ i, hF_vol γ hreg_γ ⟨0, hp.pos⟩, hz_fac i]
          simp only [pow_zero, mul_one]; ring)
      exact ⟨hmk_δ, hreg_γ, hnorm, hcore.2, z, hcore.1, hz_crit⟩
    · exact absurd rfl hcl_ne
  refine Finset.sum_nbij' toF toL ?_ ?_ ?_ ?_ ?_
  · intro cl hcl; rw [hsum_fin.mem_toFinset]; change sumF (toF cl) ≠ 0
    rw [← (hL_crit cl hcl).2.2.2.1]; exact hL_fin.mem_toFinset.mp hcl
  · intro cl hcl; rw [hL_fin.mem_toFinset]
    obtain ⟨_, hreg_γ, hnorm, hsumF_eq, hinert⟩ := (hF_crit cl hcl).choose_spec.choose_spec
    dsimp only [toL]; simp only [hcl, ↓reduceDIte]
    have hterm_eq : termL (Quotient.mk (twistedConjSetoid D_L (galoisCarrier Q.D σ))
          (QuotientGroup.mk (hF_crit cl hcl).choose_spec.choose)) =
        orbL (hF_crit cl hcl).choose_spec.choose :=
      horbL_congr ((congrArg (Quotient.mk _) (QuotientGroup.out_eq' _)).trans (Quotient.out_eq' _))
    change termL _ ≠ 0
    rw [hterm_eq, hL_match _ hreg_γ _ hnorm, ite_eq_left_iff.mpr fun h ↦ absurd hinert h, ← hsumF_eq]
    exact hsum_fin.mem_toFinset.mp hcl
  · intro cl hcl
    have hmem : toF cl ∈ A_F := by
      rw [hsum_fin.mem_toFinset]; change sumF (toF cl) ≠ 0
      rw [← (hL_crit cl hcl).2.2.2.1]; exact hL_fin.mem_toFinset.mp hcl
    obtain ⟨hmk_δ, hreg_γ, hnorm, _, z, hz_range, hz_crit⟩ := hL_crit cl hcl
    have hF_sp := (hF_crit (toF cl) hmem).choose_spec.choose_spec
    dsimp only [toL]; simp only [hmem, ↓reduceDIte]
    exact (classMatchingAux_toL_toF_eq Q.D Q.D_def Q.φ hp hdeg σ hσ_ord (· ∉ Q.S) (· ∉ S.Ram_aux)
      _ _ _ _ hreg_γ hnorm hF_sp.1 hF_sp.2.1 hF_sp.2.2.1 hF_sp.2.2.2.2 z hz_range hz_crit).trans hmk_δ
  · intro cl hcl
    have hsp := (hF_crit cl hcl).choose_spec.choose_spec
    dsimp only [toF, toL]; simp only [hcl, ↓reduceDIte]
    exact (classMatchingAux_toF_toL_eq Q.D Q.D_def Q.φ hp hdeg σ hσ_ord _ _ hsp.2.1 hsp.2.2.1).trans hsp.1
  · intro cl hcl; exact (hL_crit cl hcl).2.2.2.1

end V0ClassMatching
end Lib.HilbertGalois.BaseChange
